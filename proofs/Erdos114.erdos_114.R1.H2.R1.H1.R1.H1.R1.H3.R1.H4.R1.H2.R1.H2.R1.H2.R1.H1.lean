import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Erdos114LocalModel
open Polynomial MeasureTheory Set Filter Topology Erdos114
open Erdos114 (lemniscate lemniscateLength)
open scoped ENNReal NNReal Real Pointwise Function
open ENNReal (ofReal)
open Metric (closedBall ball mem_closedBall mem_ball isOpen_ball)
open Polynomial (X C eval coeff natDegree Monic derivative IsRoot leadingCoeff)
open Real (sqrt cos sin arcsin)
open Complex (I exp)
open Finset (range univ Ico)
private lemma D0 {s:Set ℂ} (hs : s.Finite) :
   (μH[1] : Measure ℂ) s=0:=by
 have : NullSingletonClass (μH[1] : Measure ℂ):=Measure.nullSingletonClass_hausdorff ℂ one_pos
 exact hs.measure_zero _
private lemma D1 {f:ℝ→ℂ} {s:Set ℝ} {c:ℝ}
   (hc : 0≤c) (hf : ∀ x∈s,∀ y∈s,‖f x-f y‖≤c*‖x-y‖) :
   (μH[1] : Measure ℂ) (f '' s)≤ofReal c*volume s:=by
 have hlip : LipschitzOnWith (Real.toNNReal c) f s:=by
   refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_
   simpa [dist_eq_norm,Real.coe_toNNReal c hc] using hf x hx y hy
 have h:=hlip.hausdorffMeasure_image_le zero_le_one
 rw [ENNReal.rpow_one,hausdorffMeasure_real] at h
 exact h
private lemma D2 {f:ℝ→ℂ} {s:Set ℝ} {c:ℝ}
   (hc : 0≤c) (hf : ∀ x∈s,∀ y∈s,c*‖x-y‖≤‖f x-f y‖) :
   ofReal c*volume s≤(μH[1] : Measure ℂ) (f '' s):=by
 rcases eq_or_lt_of_le hc with rfl | hc_pos
 · simp
 · rcases s.eq_empty_or_nonempty with rfl | hs_ne
   · simp
   · let g:ℂ→ℝ:=Function.invFunOn f s
     have h2 : ∀ x∈s,g (f x)=x:=by
       intro x hx
       have hx' : f x∈f '' s:=⟨x,hx,rfl⟩
       have h3 : g (f x)∈s:=Function.invFunOn_mem hx'
       have h4 : f (g (f x))=f x:=Function.invFunOn_eq hx'
       have h5:=hf (g (f x)) h3 x hx
       rw [h4,sub_self,norm_zero] at h5
       have h0 : ‖g (f x)-x‖=0 :=
         le_antisymm (by nlinarith [norm_nonneg (g (f x)-x)]) (norm_nonneg _)
       exact sub_eq_zero.mp (norm_eq_zero.mp h0)
     have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s):=by
       refine LipschitzOnWith.of_dist_le_mul fun u hu v hv=>?_
       rcases hu with ⟨x,hx,rfl⟩
       rcases hv with ⟨y,hy,rfl⟩
       rw [h2 x hx,h2 y hy,dist_eq_norm,dist_eq_norm,
         Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
       have h1:=hf x hx y hy
       rw [inv_mul_eq_div,le_div_iff₀ hc_pos,mul_comm]
       exact h1
     have h1:=hlip.hausdorffMeasure_image_le zero_le_one
     rw [ENNReal.rpow_one,hausdorffMeasure_real] at h1
     have h6 : g '' (f '' s)=s:=by
       ext x
       constructor
       · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; rwa [h2 y hy]
       · intro hx; exact ⟨f x,⟨x,hx,rfl⟩,h2 x hx⟩
     rw [h6] at h1
     have h7 : ((Real.toNNReal c⁻¹:ℝ≥0):ℝ≥0∞)=(ofReal c)⁻¹ :=
       ENNReal.ofReal_inv_of_pos hc_pos
     rw [h7] at h1
     rename_bvar z→z
     have h8 : ofReal c≠0:=by
       simp [ENNReal.ofReal_eq_zero,not_le.mpr hc_pos]
     have h9 : ofReal c≠⊤:=ENNReal.ofReal_ne_top
     calc ofReal c*volume s
         ≤ ofReal c*((ofReal c)⁻¹*(μH[1] : Measure ℂ) (f '' s)):=by gcongr
       _=(ofReal c*(ofReal c)⁻¹)*(μH[1] : Measure ℂ) (f '' s):=by
           rw [mul_assoc]
       _=(μH[1] : Measure ℂ) (f '' s):=by
           rw [ENNReal.mul_inv_cancel h8 h9,one_mul]
private noncomputable def D3 (a b:ℝ) (M j:ℕ):ℝ :=
 a+(j:ℝ)*((b-a)/(M:ℝ))
private lemma D4 (a b:ℝ) (M:ℕ) : D3 a b M 0=a:=by
 simp [D3]
private lemma D5 (a b:ℝ) {M:ℕ} (hM : 0 < M) : D3 a b M M=b:=by
 unfold D3
 have h0 : (M:ℝ)≠0:=Nat.cast_ne_zero.mpr hM.ne'
 field_simp
 ring
private lemma D6 (a b:ℝ) (M j:ℕ) :
   D3 a b M (j+1)-D3 a b M j=(b-a)/(M:ℝ):=by
 unfold D3; push_cast; ring
private lemma D7 {a b:ℝ} (hab : a≤b) (M:ℕ) {i j:ℕ} (hij : i≤j) :
   D3 a b M i≤D3 a b M j:=by
 unfold D3
 have h0 : 0≤(b-a)/(M:ℝ):=div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
 have h1 : (i:ℝ)≤(j:ℝ):=Nat.cast_le.mpr hij
 nlinarith
private lemma D8 {a b:ℝ} (hab : a≤b) {M:ℕ} (hM : 0 < M)
   {j:ℕ} (hj : j < M) :
   Icc (D3 a b M j) (D3 a b M (j+1))⊆Icc a b:=by
 intro x hx
 have hlo : a≤D3 a b M j :=
   (D4 a b M).symm.trans_le (D7 hab M (Nat.zero_le j))
 have h0 : D3 a b M (j+1)≤b :=
   (D7 hab M (by omega : j+1≤M)).trans_eq (D5 a b hM)
 exact ⟨hlo.trans hx.1,hx.2.trans h0⟩
private lemma D9 {a b:ℝ} (hab : a≤b) {M:ℕ} (hM : 0 < M) :
   Icc a b=⋃ j∈range M,Icc (D3 a b M j) (D3 a b M (j+1)):=by
 ext x
 simp only [mem_Icc,mem_iUnion,Finset.mem_range]
 constructor
 · rintro ⟨hax,hxb⟩
   rcases eq_or_lt_of_le hab with rfl | hlt
   · refine ⟨0,hM,?_,?_⟩ <;> simp [D3,le_antisymm hxb hax]
   · have hstep_pos : 0 < (b-a)/(M:ℝ) :=
       div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
     let k:=min (M-1) (Nat.floor ((x-a)/((b-a)/(M:ℝ))))
     refine ⟨k,by omega,?_,?_⟩
     · unfold D3
       have hk : (k:ℝ)≤(x-a)/((b-a)/(M:ℝ)):=by
         have h1 : (k:ℝ)≤(Nat.floor ((x-a)/((b-a)/(M:ℝ))):ℝ) :=
           Nat.cast_le.mpr (min_le_right _ _)
         exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) hstep_pos.le))
       have h0:=(le_div_iff₀ hstep_pos).mp hk
       linarith
     · by_cases h3 : M-1≤Nat.floor ((x-a)/((b-a)/(M:ℝ)))
       · have hk : k=M-1:=min_eq_left h3
         rw [hk,show M-1+1=M by omega,D5 a b hM]
         exact hxb
       · have hk : k=Nat.floor ((x-a)/((b-a)/(M:ℝ))):=min_eq_right (by omega)
         rw [hk]
         unfold D3
         have h4 : (x-a)/((b-a)/(M:ℝ)) <
             (Nat.floor ((x-a)/((b-a)/(M:ℝ))):ℝ)+1 :=
           Nat.lt_floor_add_one _
         have h0:=(div_lt_iff₀ hstep_pos).mp h4
         push_cast
         linarith
 · rintro ⟨j,hj,h1,h2⟩
   exact D8 hab hM hj ⟨h1,h2⟩
private lemma D10 {a b:ℝ} (hab : a≤b) {M:ℕ} (hM : 0 < M)
   {γ:ℝ→ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
   (μH[1] : Measure ℂ) (γ '' Icc a b) =
     ∑ j∈range M,(μH[1] : Measure ℂ) (γ '' Icc (D3 a b M j) (D3 a b M (j+1))):=by
 let E:Set ℂ:=γ '' (Finset.image (D3 a b M) (range (M+1)):Set ℝ)
 have h0 : (μH[1] : Measure ℂ) E=0 :=
   D0 ((Finset.finite_toSet _).image γ)
 have h3 : ∀ j∈range M,
     (μH[1] : Measure ℂ) (γ '' Icc (D3 a b M j) (D3 a b M (j+1))) =
       (μH[1] : Measure ℂ) (γ '' Ioo (D3 a b M j) (D3 a b M (j+1))):=by
   intro j _
   have h4 : γ '' Icc (D3 a b M j) (D3 a b M (j+1)) ⊆
       γ '' Ioo (D3 a b M j) (D3 a b M (j+1)) ∪
         {γ (D3 a b M j),γ (D3 a b M (j+1))}:=by
     rintro _ ⟨x,hx,rfl⟩
     rcases eq_or_lt_of_le hx.1 with rfl | h1
     · exact Or.inr (Or.inl rfl)
     · rcases eq_or_lt_of_le hx.2 with rfl | h2
       · exact Or.inr (Or.inr rfl)
       · exact Or.inl ⟨x,⟨h1,h2⟩,rfl⟩
   have h5 : (μH[1] : Measure ℂ) {γ (D3 a b M j),γ (D3 a b M (j+1))}=0 :=
     D0 ((Set.finite_singleton _).insert _)
   refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
   calc (μH[1] : Measure ℂ) (γ '' Icc (D3 a b M j) (D3 a b M (j+1)))
       ≤ (μH[1] : Measure ℂ) (γ '' Ioo (D3 a b M j) (D3 a b M (j+1)) ∪
           {γ (D3 a b M j),γ (D3 a b M (j+1))}):=measure_mono h4
     _≤(μH[1] : Measure ℂ) (γ '' Ioo (D3 a b M j) (D3 a b M (j+1))) +
           (μH[1] : Measure ℂ) {γ (D3 a b M j),γ (D3 a b M (j+1))} :=
         measure_union_le _ _
     _=(μH[1] : Measure ℂ) (γ '' Ioo (D3 a b M j) (D3 a b M (j+1))):=by
         rw [h5,add_zero]
 have h6 : ∀ j∈range M,
     MeasurableSet (γ '' Ioo (D3 a b M j) (D3 a b M (j+1))):=by
   intro j hj
   have hj' : j < M:=Finset.mem_range.mp hj
   have h7 : D3 a b M j≤D3 a b M (j+1):=D7 hab M (Nat.le_succ j)
   have hkc : IsCompact (γ '' Icc (D3 a b M j) (D3 a b M (j+1))) :=
     isCompact_Icc.image_of_continuousOn (hcont.mono (D8 hab hM hj'))
   have h8 : γ '' Ioo (D3 a b M j) (D3 a b M (j+1)) =
       (γ '' Icc (D3 a b M j) (D3 a b M (j+1))) \
         {γ (D3 a b M j),γ (D3 a b M (j+1))}:=by
     ext z
     constructor
     · rintro ⟨x,hx,rfl⟩
       refine ⟨⟨x,Ioo_subset_Icc_self hx,rfl⟩,?_⟩
       rintro (h1 | h2)
       · have:=hinj (D8 hab hM hj' (Ioo_subset_Icc_self hx))
           (D8 hab hM hj' (left_mem_Icc.mpr h7)) h1
         linarith [hx.1]
       · have:=hinj (D8 hab hM hj' (Ioo_subset_Icc_self hx))
           (D8 hab hM hj' (right_mem_Icc.mpr h7)) h2
         linarith [hx.2]
     · rintro ⟨⟨x,hx,rfl⟩,hne⟩
       refine ⟨x,⟨?_,?_⟩,rfl⟩
       · exact lt_of_le_of_ne hx.1 fun h=>hne (Or.inl (by rw [h]))
       · exact lt_of_le_of_ne hx.2 fun h=>hne (Or.inr (by rw [h]; rfl))
   rw [h8]
   exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
 have h9 : PairwiseDisjoint (Finset.range M:Set ℕ)
     (fun j=>γ '' Ioo (D3 a b M j) (D3 a b M (j+1))):=by
   intro i hi j hj hij
   dsimp only [Function.onFun]
   rw [Set.disjoint_left]
   rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
   have hi' : i < M:=Finset.mem_range.mp hi
   have hj' : j < M:=Finset.mem_range.mp hj
   have hxe : x=y:=hinj (D8 hab hM hi' (Ioo_subset_Icc_self hx))
     (D8 hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
   subst hxe
   rcases lt_or_gt_of_ne hij with hlt | hgt
   · have:=D7 hab M (show i+1≤j by omega)
     linarith [hx.2,hy.1]
   · have:=D7 hab M (show j+1≤ i by omega)
     linarith [hy.2,hx.1]
 have h11 : γ '' Icc a b ⊆
     (⋃ j∈range M,γ '' Ioo (D3 a b M j) (D3 a b M (j+1)))∪E:=by
   rintro _ ⟨x,hx,rfl⟩
   rw [D9 hab hM] at hx
   rcases mem_iUnion₂.mp hx with ⟨j,hj,hxj⟩
   rw [Finset.mem_range] at hj
   rcases eq_or_lt_of_le hxj.1 with rfl | h1
   · exact Or.inr ⟨D3 a b M j,Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩),rfl⟩
   · rcases eq_or_lt_of_le hxj.2 with rfl | h2
     · exact Or.inr ⟨D3 a b M (j+1),Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr (by omega),rfl⟩),rfl⟩
     · exact Or.inl (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,⟨x,⟨h1,h2⟩,rfl⟩⟩)
 rename_bvar z→z
 have h12 : (⋃ j∈range M,γ '' Ioo (D3 a b M j) (D3 a b M (j+1)))⊆γ '' Icc a b :=
   iUnion₂_subset fun j hj=>image_mono (Ioo_subset_Icc_self.trans (D8 hab hM (Finset.mem_range.mp hj)))
 have h13 : (μH[1] : Measure ℂ) (γ '' Icc a b) =
     (μH[1] : Measure ℂ) (⋃ j∈range M,γ '' Ioo (D3 a b M j) (D3 a b M (j+1))):=by
   refine le_antisymm ?_ (measure_mono h12)
   calc (μH[1] : Measure ℂ) (γ '' Icc a b)
       ≤ (μH[1] : Measure ℂ) ((⋃ j∈range M,γ '' Ioo (D3 a b M j) (D3 a b M (j+1)))∪E) :=
         measure_mono h11
     _≤(μH[1] : Measure ℂ) (⋃ j∈range M,γ '' Ioo (D3 a b M j) (D3 a b M (j+1))) +
           (μH[1] : Measure ℂ) E:=measure_union_le _ _
     _=_:=by rw [h0,add_zero]
 rw [h13,measure_biUnion_finset h9 h6]
 exact Finset.sum_congr rfl fun j hj=>(h3 j hj).symm
private lemma D11 {E : Type*} [SeminormedAddCommGroup E] {x : E} {r:ℝ} :
   x∈closedBall (0 : E) r↔‖x‖≤ r:=by
 rw [mem_closedBall,dist_zero_right]
private lemma D12 {a b:ℝ≥0∞}
   (h : ∀ ε:ℝ,0 < ε→a≤b+ofReal ε) : a≤b:=by
 by_cases hb : b=⊤
 · rw [hb]; exact le_top
 · have ha : a≠⊤:=by
     intro h0
     have h1:=h 1 zero_lt_one
     rw [h0,top_le_iff,ENNReal.add_eq_top] at h1
     exact h1.elim hb ENNReal.ofReal_ne_top
   rw [← ENNReal.ofReal_toReal ha,← ENNReal.ofReal_toReal hb]
   refine ENNReal.ofReal_le_ofReal ?_
   by_contra hlt
   push_neg at hlt
   set ε:=(a.toReal-b.toReal)/2
   have hε : 0 < ε:=by dsimp [ε]; linarith
   have h1:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb,ENNReal.ofReal_ne_top⟩) (h ε hε)
   rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε.le] at h1
   dsimp [ε] at h1
   linarith
private lemma D13 {a b:ℝ} (hab : a≤b)
   {γ γ':ℝ→ℂ} (hderiv : ∀ t∈Icc a b,HasDerivAt γ (γ' t) t)
   (hcont' : ContinuousOn γ' (Icc a b)) :
   (μH[1] : Measure ℂ) (γ '' Icc a b)≤ofReal (∫ t in a..b,‖γ' t‖):=by
 have h0 : 0≤∫ t in a..b,‖γ' t‖ :=
   intervalIntegral.integral_nonneg hab fun t _=>norm_nonneg _
 rcases eq_or_lt_of_le hab with rfl | hlt
 · rw [Icc_self,image_singleton,D0 (Set.finite_singleton _)]
   simp
 · refine D12 fun ε hε=>?_
   have hε0 : 0 < ε/(2*(b-a)):=div_pos hε (by nlinarith)
   have h1 : UniformContinuousOn γ' (Icc a b):=isCompact_Icc.uniformContinuousOn_of_continuous hcont'
   rw [Metric.uniformContinuousOn_iff] at h1
   obtain ⟨δ,hδ_pos,hδ⟩:=h1 (ε/(2*(b-a))) hε0
   obtain ⟨M,h20⟩:=exists_nat_gt ((b-a)/δ)
   have hM_pos : 0 < M:=Nat.cast_pos.mp ((div_pos (sub_pos.mpr hlt) hδ_pos).trans h20)
   have h2 : (b-a)/(M:ℝ) < δ:=by
     rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
     have:=(div_lt_iff₀ hδ_pos).mp h20
     linarith
   rename_bvar z→z
   set η:=ε/(2*(b-a))
   have h3 : γ '' Icc a b⊆⋃ j∈range M,γ '' Icc (D3 a b M j) (D3 a b M (j+1)):=by
     intro z ⟨t,ht,htz⟩
     rw [D9 hab hM_pos] at ht
     rcases mem_iUnion₂.mp ht with ⟨j,hj,htj⟩
     exact mem_iUnion₂.mpr ⟨j,hj,⟨t,htj,htz⟩⟩
   have h4 : ∀ j∈range M,
       (μH[1] : Measure ℂ) (γ '' Icc (D3 a b M j) (D3 a b M (j+1))) ≤
         ofReal ((‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ))):=by
     intro j hj
     have hj':=Finset.mem_range.mp hj
     have h5:=D8 hab hM_pos hj'
     set t₀:=D3 a b M j
     set t₁:=D3 a b M (j+1)
     have h6 : t₁-t₀=(b-a)/(M:ℝ):=D6 a b M j
     rename_bvar z→z
     have h7:=D7 hab M (Nat.le_succ j)
     have h8 : t₀∈Icc a b:=h5 (left_mem_Icc.mpr h7)
     have h9:=D1 (f:=γ) (s:=Icc t₀ t₁)
       (c:=‖γ' t₀‖+η) (by positivity) fun x hx y hy=>by
         have hb : ∀ t∈Icc t₀ t₁,‖γ' t‖≤‖γ' t₀‖+η:=by
           intro t ht
           have hd : dist t t₀ < δ:=by
             rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
             linarith [ht.2,h6]
           have hn:=hδ t (h5 ht) t₀ h8 hd
           have:=norm_sub_norm_le (γ' t) (γ' t₀)
           linarith [show ‖γ' t-γ' t₀‖ < η from by simpa [dist_eq_norm] using hn]
         exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
           (fun t ht=>(hderiv t (h5 ht)).hasDerivWithinAt) hb hy hx
     rw [Real.volume_Icc,h6,← ENNReal.ofReal_mul (by positivity)] at h9
     exact h9
   have hsum_le : (μH[1] : Measure ℂ) (γ '' Icc a b) ≤
       ∑ j∈range M,ofReal ((‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ))) :=
     (measure_mono h3).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h4))
   have hint_norm : IntervalIntegrable (fun t=>‖γ' t‖) volume a b :=
     hcont'.norm.intervalIntegrable_of_Icc hab
   have h10 : ∑ j∈range M,(‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ)) ≤
       (∫ t in a..b,‖γ' t‖)+ε:=by
     have h11 : ∀ j∈range M,
         IntervalIntegrable (fun t=>‖γ' t‖) volume (D3 a b M j) (D3 a b M (j+1)):=by
       intro j hj
       exact hint_norm.mono_set (by
         rw [uIcc_of_le (D7 hab M (Nat.le_succ j)),uIcc_of_le hab]
         exact D8 hab hM_pos (Finset.mem_range.mp hj))
     have h12:=intervalIntegral.sum_integral_adjacent_intervals
       fun j hj=>h11 j (Finset.mem_range.mpr hj)
     rw [D4,D5 a b hM_pos] at h12
     rw [← h12]
     have h13 : ∀ j∈range M,
         (‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ)) ≤
           (∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖) +
             2*η*((b-a)/(M:ℝ)):=by
       intro j hj
       have hj':=Finset.mem_range.mp hj
       have h5:=D8 hab hM_pos hj'
       have h7:=D7 hab M (Nat.le_succ j)
       have h6:=D6 a b M j
       have ht0:=h5 (left_mem_Icc.mpr h7)
       rename_bvar z→z
       have h15 : ∫ _t in (D3 a b M j)..(D3 a b M (j+1)),(‖γ' (D3 a b M j)‖-η) =
           (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)):=by
         rw [intervalIntegral.integral_const,h6,smul_eq_mul,mul_comm]
       have h16 : (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)) ≤
           ∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖:=by
         rw [← h15]
         refine intervalIntegral.integral_mono_on h7 intervalIntegrable_const (h11 j hj) fun t ht=>?_
         have hd : dist t (D3 a b M j) < δ:=by
           rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
           linarith [ht.2,h6]
         have hn:=hδ t (h5 ht) (D3 a b M j) ht0 hd
         have:=norm_sub_norm_le (γ' (D3 a b M j)) (γ' t)
         rw [norm_sub_rev] at this
         linarith [show ‖γ' t-γ' (D3 a b M j)‖ < η from by simpa [dist_eq_norm] using hn]
       linarith
     calc ∑ j∈range M,(‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ))
         ≤ ∑ j∈range M,
             ((∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖) +
               2*η*((b-a)/(M:ℝ))):=Finset.sum_le_sum h13
       _=(∑ j∈range M,∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖) +
             (M:ℝ)*(2*η*((b-a)/(M:ℝ))):=by
           rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
       _=(∑ j∈range M,∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖)+ε:=by
           congr 1
           have hM0 : (M:ℝ)≠0:=Nat.cast_ne_zero.mpr hM_pos.ne'
           have h18 : b-a≠0:=(sub_pos.mpr hlt).ne'
           dsimp [η]
           field_simp
   rename_bvar z→z
   have hof : ∑ j∈range M,ofReal ((‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ))) =
       ofReal (∑ j∈range M,(‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ))):=by
     rw [ENNReal.ofReal_sum_of_nonneg]
     intro j _
     positivity
   calc (μH[1] : Measure ℂ) (γ '' Icc a b)
       ≤ ofReal (∑ j∈range M,(‖γ' (D3 a b M j)‖+η)*((b-a)/(M:ℝ))) :=
         hsum_le.trans_eq hof
     _≤ofReal ((∫ t in a..b,‖γ' t‖)+ε):=ENNReal.ofReal_le_ofReal h10
     _=ofReal (∫ t in a..b,‖γ' t‖)+ofReal ε :=
         ENNReal.ofReal_add h0 hε.le
private lemma D14 {a b:ℝ} (hab : a≤b)
   {γ γ':ℝ→ℂ} (hinj : InjOn γ (Icc a b))
   (hderiv : ∀ t∈Icc a b,HasDerivAt γ (γ' t) t)
   (hcont' : ContinuousOn γ' (Icc a b)) :
   (μH[1] : Measure ℂ) (γ '' Icc a b)=ofReal (∫ t in a..b,‖γ' t‖):=by
 refine le_antisymm (D13 hab hderiv hcont') ?_
 rcases eq_or_lt_of_le hab with rfl | hlt
 · simp
 · have hcont : ContinuousOn γ (Icc a b):=fun t ht=>(hderiv t ht).continuousAt.continuousWithinAt
   refine D12 fun ε hε=>?_
   have hε0 : 0 < ε/(2*(b-a)):=div_pos hε (by nlinarith)
   set η:=ε/(2*(b-a))
   have h0 : UniformContinuousOn γ' (Icc a b):=isCompact_Icc.uniformContinuousOn_of_continuous hcont'
   rw [Metric.uniformContinuousOn_iff] at h0
   obtain ⟨δ,hδ_pos,hδ⟩:=h0 η hε0
   obtain ⟨M,h26⟩:=exists_nat_gt ((b-a)/δ)
   rename_bvar z→z
   have hM_pos : 0 < M:=Nat.cast_pos.mp ((div_pos (sub_pos.mpr hlt) hδ_pos).trans h26)
   have h1 : (b-a)/(M:ℝ) < δ:=by
     rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
     have:=(div_lt_iff₀ hδ_pos).mp h26
     linarith
   have h2:=D10 hab hM_pos hcont hinj
   have h3 : ∀ j∈range M,
       ofReal (max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ))) ≤
         (μH[1] : Measure ℂ) (γ '' Icc (D3 a b M j) (D3 a b M (j+1))):=by
     intro j hj
     have hj':=Finset.mem_range.mp hj
     have h4:=D8 hab hM_pos hj'
     set t₀:=D3 a b M j
     set t₁:=D3 a b M (j+1)
     have h5 : t₁-t₀=(b-a)/(M:ℝ):=D6 a b M j
     rename_bvar z→z
     have h6:=D7 hab M (Nat.le_succ j)
     have h7 : t₀∈Icc a b:=h4 (left_mem_Icc.mpr h6)
     have h8:=D2 (f:=γ) (s:=Icc t₀ t₁)
       (c:=max 0 (‖γ' t₀‖-η)) (le_max_left _ _) fun x hx y hy=>by
         rcases le_or_gt (‖γ' t₀‖-η) 0 with hneg | hpos
         · rw [max_eq_left hneg,zero_mul]; exact norm_nonneg _
         · rw [max_eq_right hpos.le]
           let g:ℝ→ℂ:=fun t=>γ t-(t:ℂ)*γ' t₀
           have h9 : ∀ t∈Icc t₀ t₁,HasDerivAt g (γ' t-γ' t₀) t:=fun t ht =>
             (hderiv t (h4 ht)).sub (by
               simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (γ' t₀))
           have h10 : ∀ t∈Icc t₀ t₁,‖γ' t-γ' t₀‖≤η:=by
             intro t ht
             have hd : dist t t₀ < δ:=by
               rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
               linarith [ht.2,h5]
             exact (by simpa [dist_eq_norm] using hδ t (h4 ht) t₀ h7 hd : ‖γ' t-γ' t₀‖ < η).le
           have h11:=(convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
             (fun t ht=>(h9 t ht).hasDerivWithinAt) h10 hy hx
           have h12 : g x-g y=(γ x-γ y)-((x-y:ℝ):ℂ)*γ' t₀:=by
             simp only [g,Complex.ofReal_sub]; ring
           rw [h12] at h11
           have h13:=norm_sub_norm_le (((x-y:ℝ):ℂ)*γ' t₀) (γ x-γ y)
           rw [norm_sub_rev (_*_)] at h13
           rename_bvar z→z
           have h14 : ‖((x-y:ℝ):ℂ)*γ' t₀‖=‖x-y‖*‖γ' t₀‖:=by
             rw [norm_mul,Complex.norm_real]
           rw [h14] at h13
           nlinarith
     rw [Real.volume_Icc,h5,← ENNReal.ofReal_mul (le_max_left _ _)] at h8
     exact h8
   have h15 : ofReal (∑ j∈range M,
         max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ))) ≤
       (μH[1] : Measure ℂ) (γ '' Icc a b):=by
     rw [h2,ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
     exact Finset.sum_le_sum h3
   have hint_norm : IntervalIntegrable (fun t=>‖γ' t‖) volume a b :=
     hcont'.norm.intervalIntegrable_of_Icc hab
   rename_bvar z→z
   have h16 : ∀ j∈range M,
       IntervalIntegrable (fun t=>‖γ' t‖) volume (D3 a b M j) (D3 a b M (j+1)):=by
     intro j hj
     exact hint_norm.mono_set (by
       rw [uIcc_of_le (D7 hab M (Nat.le_succ j)),uIcc_of_le hab]
       exact D8 hab hM_pos (Finset.mem_range.mp hj))
   have h17:=intervalIntegral.sum_integral_adjacent_intervals
     fun j hj=>h16 j (Finset.mem_range.mpr hj)
   rw [D4,D5 a b hM_pos] at h17
   have h18 : ∫ t in a..b,‖γ' t‖ ≤
       (∑ j∈range M,max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)))+ε:=by
     rw [← h17]
     have h19 : ∀ j∈range M,
         ∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖ ≤
           max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)) +
             2*η*((b-a)/(M:ℝ)):=by
       intro j hj
       have hj':=Finset.mem_range.mp hj
       have h4:=D8 hab hM_pos hj'
       have h6:=D7 hab M (Nat.le_succ j)
       have h5:=D6 a b M j
       have ht0:=h4 (left_mem_Icc.mpr h6)
       rename_bvar z→z
       have h21:=intervalIntegral.integral_mono_on h6 (h16 j hj) intervalIntegrable_const
         fun t ht=>show ‖γ' t‖≤‖γ' (D3 a b M j)‖+η from by
           have hd : dist t (D3 a b M j) < δ:=by
             rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
             linarith [ht.2,h5]
           have hn:=hδ t (h4 ht) (D3 a b M j) ht0 hd
           have:=norm_sub_norm_le (γ' t) (γ' (D3 a b M j))
           linarith [show ‖γ' t-γ' (D3 a b M j)‖ < η from by simpa [dist_eq_norm] using hn]
       rw [intervalIntegral.integral_const,h5,smul_eq_mul,mul_comm] at h21
       have hm:=le_max_right 0 (‖γ' (D3 a b M j)‖-η)
       have h22 : 0≤(b-a)/(M:ℝ):=by positivity
       nlinarith
     calc ∑ j∈range M,∫ t in (D3 a b M j)..(D3 a b M (j+1)),‖γ' t‖
         ≤ ∑ j∈range M,
             (max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)) +
               2*η*((b-a)/(M:ℝ))):=Finset.sum_le_sum h19
       _=(∑ j∈range M,max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ))) +
             (M:ℝ)*(2*η*((b-a)/(M:ℝ))):=by
           rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
       _=_:=by
           congr 1
           have hM0 : (M:ℝ)≠0:=Nat.cast_ne_zero.mpr hM_pos.ne'
           have h24 : b-a≠0:=(sub_pos.mpr hlt).ne'
           dsimp [η]
           field_simp
   have h25 : 0≤∑ j∈range M,max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)) :=
     Finset.sum_nonneg fun _ _=>by positivity
   calc ofReal (∫ t in a..b,‖γ' t‖)
       ≤ ofReal ((∑ j∈range M,
           max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)))+ε) :=
         ENNReal.ofReal_le_ofReal h18
     _=ofReal (∑ j∈range M,
           max 0 (‖γ' (D3 a b M j)‖-η)*((b-a)/(M:ℝ)))+ofReal ε :=
         ENNReal.ofReal_add h25 hε.le
     _≤(μH[1] : Measure ℂ) (γ '' Icc a b)+ofReal ε:=add_le_add h15 le_rfl
private lemma D15 {c:ℝ} (hc : 0 < c) (S:Set ℂ) :
   (μH[1] : Measure ℂ) ((fun z:ℂ=>(c:ℂ)*z) '' S) =
     ofReal c*(μH[1] : Measure ℂ) S:=by
 have h0 : (fun z:ℂ=>(c:ℂ)*z) '' S=c • S:=by
   ext z
   simp [Set.mem_smul_set,Complex.real_smul]
 rw [h0,Measure.hausdorffMeasure_smul₀ zero_le_one hc.ne' S,ENNReal.smul_def,smul_eq_mul,
   ENNReal.coe_rpow_of_nonneg _ zero_le_one,ENNReal.rpow_one,
   Real.nnnorm_of_nonneg hc.le,← ENNReal.ofReal_eq_coe_nnreal hc.le]
private noncomputable def D16 (n:ℕ) (p:ℂ[X]) (β:ℂ):ℂ[X] :=
 C (β^n)*p.comp (C β⁻¹*X)
private lemma D17 (n:ℕ) (p:ℂ[X]) (β z:ℂ) :
   (D16 n p β).eval z=β^n*p.eval (β⁻¹*z):=by
 simp [D16,eval_mul,eval_C,eval_comp,eval_X]
private lemma D18 {n:ℕ} {p:ℂ[X]} (hm : p.Monic) (hd : p.natDegree=n)
   {β:ℂ} (hβ : β≠0) (k:ℕ) :
   (D16 n p β).coeff k=β^n*(β⁻¹)^k*p.coeff k:=by
 have h0:=hm.as_sum
 rw [hd] at h0
 have h1 : p.comp (C β⁻¹*X) =
     (C β⁻¹*X)^n+∑ j∈range n,C (p.coeff j)*(C β⁻¹*X)^j:=by
   conv_lhs=>rw [h0]
   simp [sum_comp,C_mul_X_pow_eq_monomial]
 have h2 : D16 n p β =
     X^n+∑ j∈range n,C (β^n*(β⁻¹)^j*p.coeff j)*X^j:=by
   rw [D16,h1,mul_add,Finset.mul_sum]
   congr 1
   · rw [mul_pow,← C_pow,← mul_assoc,← C_mul,inv_pow,mul_inv_cancel₀ (pow_ne_zero n hβ),C_1,one_mul]
   · refine Finset.sum_congr rfl fun j _=>?_
     rw [mul_pow,← C_pow,← mul_assoc,← mul_assoc,← C_mul,← C_mul]
     ring
 rw [h2,coeff_add,coeff_X_pow,finsetSum_coeff]
 by_cases h3 : k=n
 · subst h3
   rw [if_pos rfl,Finset.sum_eq_zero,add_zero,show p.coeff k=1 by rw [← hd]; exact hm.leadingCoeff,
     mul_one,inv_pow,mul_inv_cancel₀ (pow_ne_zero k hβ)]
   intro j hj
   rw [Finset.mem_range] at hj
   rw [coeff_C_mul_X_pow,if_neg (by omega)]
 · rw [if_neg h3,zero_add]
   by_cases hk : k < n
   · rw [Finset.sum_eq_single k]
     · rw [coeff_C_mul_X_pow,if_pos rfl]
     · intro j _ hjk
       rw [coeff_C_mul_X_pow,if_neg hjk.symm]
     · intro h4
       exfalso; exact h4 (Finset.mem_range.mpr hk)
   · rw [Finset.sum_eq_zero]
     · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),mul_zero]
     · intro j hj
       rw [Finset.mem_range] at hj
       rw [coeff_C_mul_X_pow,if_neg (by omega)]
private lemma D19 {n:ℕ} (hn : 2≤n) {p:ℂ[X]}
   (hm : p.Monic) (hd : p.natDegree=n) (hc : p.coeff (n-1)=0)
   (hcv : ∀ c:ℂ,p.derivative.IsRoot c→‖p.eval c‖≤1)
   {β:ℂ} (hβ : ‖β‖=1) :
   let q:=D16 n p β
   q.Monic∧q.natDegree=n∧q.coeff (n-1)=0 ∧
     (∀ c:ℂ,q.derivative.IsRoot c→‖q.eval c‖≤1) ∧
     lemniscateLength q=lemniscateLength p:=by
 have h0 : β≠0:=by intro h; rw [h,norm_zero] at hβ; norm_num at hβ
 have h1 : (C β⁻¹*X:ℂ[X]).natDegree=1:=by
   rw [natDegree_C_mul (inv_ne_zero h0),natDegree_X]
 have h2 : (C β⁻¹*X:ℂ[X]).leadingCoeff=β⁻¹:=leadingCoeff_C_mul_X _
 have h3 : (p.comp (C β⁻¹*X)).natDegree=n:=by
   rw [natDegree_comp,hd,h1,mul_one]
 have h4 : (p.comp (C β⁻¹*X)).leadingCoeff=β⁻¹^n:=by
   rw [leadingCoeff_comp (by rw [h1]; norm_num),hm.leadingCoeff,hd,h2,one_mul]
 have h5 : (D16 n p β).natDegree=n:=by
   rw [D16,natDegree_C_mul (pow_ne_zero n h0),h3]
 rename_bvar z→z
 have h6 : (D16 n p β).Monic:=by
   rw [Monic,D16,leadingCoeff_mul,leadingCoeff_C,h4,inv_pow,mul_inv_cancel₀ (pow_ne_zero n h0)]
 have h7 : (D16 n p β).coeff (n-1)=0:=by
   rw [D18 hm hd h0 (n-1),hc,mul_zero]
 have h8 : (D16 n p β).derivative =
     C (β^(n-1))*p.derivative.comp (C β⁻¹*X):=by
   rw [D16,derivative_C_mul,derivative_comp,derivative_mul,derivative_C,zero_mul,zero_add,
     derivative_X,mul_one]
   have h9 : β^n*β⁻¹=β^(n-1):=by
     rw [show β^n=β^(n-1)*β by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤n)],
       mul_assoc,mul_inv_cancel₀ h0,mul_one]
   rw [mul_left_comm,← mul_assoc,← C_mul,mul_comm β⁻¹,h9]
 have h10 : ∀ c:ℂ,(D16 n p β).derivative.IsRoot c→‖(D16 n p β).eval c‖≤1:=by
   intro c hc'
   rw [IsRoot,h8,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X] at hc'
   have h11 : p.derivative.IsRoot (β⁻¹*c) :=
     (mul_eq_zero.mp hc').resolve_left (pow_ne_zero (n-1) h0)
   rw [D17,norm_mul,norm_pow,hβ,one_pow,one_mul]
   exact hcv (β⁻¹*c) h11
 let e:ℂ ≃ᵢ ℂ :=
   { toFun:=fun z=>β⁻¹*z,
     invFun:=fun z=>β*z,
     left_inv:=fun z=>by simp [h0],
     right_inv:=fun z=>by simp [h0],
     isometry_toFun:=Isometry.of_dist_eq fun x y=>by
       simp [dist_eq_norm,← mul_sub,hβ] }
 have h12 : lemniscate (D16 n p β)=e ⁻¹' lemniscate p:=by
   ext z
   simp only [lemniscate,Set.mem_ofPred_eq,Set.mem_preimage,D17,
     norm_mul,norm_pow,hβ,one_pow,one_mul]
   rfl
 rename_bvar z→z
 have h13 : lemniscateLength (D16 n p β)=lemniscateLength p:=by
   rw [lemniscateLength,lemniscateLength,h12,
     IsometryEquiv.hausdorffMeasure_preimage]
 exact ⟨h6,h5,h7,h10,h13⟩
private lemma D20 {n:ℕ} (hn : 2≤n) {p:ℂ[X]}
   (hm : p.Monic) (hd : p.natDegree=n) (hc0 : p.eval 0≠0) {r:ℝ} (hr : 0 < r) :
   {z:ℂ | ‖z‖=r∧‖p.eval z‖=1}.Finite:=by
 let q:ℂ[X]:=∑ j∈range (n+1),
   C (starRingEnd ℂ (p.coeff j)*((r^2:ℝ):ℂ)^j)*X^(n-j)
 let P:ℂ[X]:=p*q-X^n
 have h3 : ∀ z:ℂ,‖z‖=r→z≠0 →
     (P.eval z=0↔‖p.eval z‖=1):=by
   intro z hzr hz0
   have h4 : starRingEnd ℂ z=((r^2:ℝ):ℂ)*z⁻¹:=by
     have h1 : z*starRingEnd ℂ z=((r^2:ℝ):ℂ):=by
       rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hzr,Complex.ofReal_pow]
     rw [eq_mul_inv_iff_mul_eq₀ hz0,mul_comm]
     exact h1
   have h5 : q.eval z=z^n*starRingEnd ℂ (p.eval z):=by
     have h6:=hm.as_sum
     rw [hd] at h6
     have h7 : p.eval z=∑ j∈range (n+1),p.coeff j*z^j:=by
       conv_lhs=>rw [h6]
       rw [Finset.sum_range_succ,eval_add,eval_finsetSum,eval_pow,eval_X,
         show p.coeff n=1 by rw [← hd]; exact hm.leadingCoeff,one_mul,add_comm]
       simp only [eval_mul,eval_C,eval_pow,eval_X]
     rw [h7,map_sum]
     simp only [q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_mul,map_pow,h4,
       Finset.mul_sum]
     refine Finset.sum_congr rfl fun j hj=>?_
     have hj' : j≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
     have hzpow : z^n*(starRingEnd ℂ (p.coeff j)*(((r^2:ℝ):ℂ)*z⁻¹)^j) =
         starRingEnd ℂ (p.coeff j)*((r^2:ℝ):ℂ)^j*z^(n-j):=by
       have h8 : z^n*(z⁻¹)^j=z^(n-j):=by
         nth_rw 1 [← Nat.sub_add_cancel hj'];rw [pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero j hz0),
           mul_one]
       rw [mul_pow,← h8]
       ring
     exact hzpow.symm
   simp only [P,eval_sub,eval_mul,eval_pow,eval_X,h5]
   have h9 : p.eval z*(z^n*starRingEnd ℂ (p.eval z))-z^n =
       z^n*((‖p.eval z‖:ℂ)^2-1):=by
     have h10 : p.eval z*starRingEnd ℂ (p.eval z)=(‖p.eval z‖:ℂ)^2:=by
       rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
     linear_combination z^n*h10
   rw [h9,mul_eq_zero,or_iff_right (pow_ne_zero n hz0),sub_eq_zero,sq_eq_one_iff]
   constructor
   · intro h
     rcases h with h1 | h1
     · exact Complex.ofReal_injective h1
     · exfalso
       have hre:=congrArg Complex.re h1
       simp only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] at hre
       linarith [norm_nonneg (p.eval z)]
   · intro h; left; simp [h]
 have h12 : P≠0:=by
   intro h0
   have hc:=congrArg (fun f:ℂ[X]=>f.coeff (2*n)) h0
   simp only [coeff_zero] at hc
   have h13 : q.coeff n=starRingEnd ℂ (p.coeff 0):=by
     simp only [q,finsetSum_coeff,coeff_C_mul_X_pow]
     refine (Finset.sum_eq_single 0 ?_ ?_).trans (by simp)
     · intro j hj hj0
       rw [Finset.mem_range] at hj
       exact if_neg (by omega)
     · intro h14; exfalso; exact h14 (Finset.mem_range.mpr (by omega))
   have hq_deg : q.natDegree≤n:=by
     refine natDegree_sum_le_of_forall_le _ _ fun j _=>?_
     exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n j)
   have h15 : (X^n:ℂ[X]).natDegree < 2*n:=by
     rw [natDegree_X_pow]; omega
   have h16 : (p*q).coeff (2*n)=p.coeff n*q.coeff n:=by
     rw [coeff_mul]
     refine (Finset.sum_eq_single (n,n) ?_ ?_).trans rfl
     · intro ab hab hne
       rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
       rcases lt_trichotomy ab.1 n with h1 | h1 | h1
       · have h2 : n < ab.2:=by omega
         rw [coeff_eq_zero_of_natDegree_lt (hq_deg.trans_lt h2),mul_zero]
       · exfalso; exact hne (Prod.ext h1 (by omega))
       · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < ab.1),zero_mul]
     · intro h14
       exfalso; exact h14 (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))
   rename_bvar z→z
   have h17 : P.coeff (2*n)=starRingEnd ℂ (p.coeff 0):=by
     rw [show P=p*q-X^n from rfl,coeff_sub,h16,h13,
       show p.coeff n=1 by rw [← hd]; exact hm.leadingCoeff,one_mul,
       coeff_eq_zero_of_natDegree_lt h15,sub_zero]
   rw [h17] at hc
   have hc0' : p.coeff 0=0:=(map_eq_zero (starRingEnd ℂ)).mp hc
   rw [coeff_zero_eq_eval_zero] at hc0'
   exact hc0 hc0'
 refine (P.roots.toFinset.finite_toSet).subset ?_
 intro z ⟨hzr,hzp⟩
 have hz0 : z≠0:=by intro h; rw [h,norm_zero] at hzr; linarith
 rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots h12,IsRoot]
 exact (h3 z hzr hz0).mpr hzp
private lemma D21 {t:ℝ} (ht : t∈Ioo (-π) π) :
   (1:ℂ)+exp ((t:ℂ)*I)∈Complex.slitPlane:=by
 rw [Complex.mem_slitPlane_iff]
 simp only [Complex.add_re,Complex.one_re,Complex.exp_ofReal_mul_I_re,
   Complex.add_im,Complex.one_im,zero_add,Complex.exp_ofReal_mul_I_im]
 by_cases h0 : sin t=0
 · left
   have h1 : t=0 :=
     (Real.sin_eq_zero_iff_of_lt_of_lt ht.1 ht.2).mp h0
   simp [h1]
 · exact Or.inr h0
private lemma D22 {t:ℝ} (ht : t∈Icc (-π) π) :
   ‖(1:ℂ)+exp ((t:ℂ)*I)‖=2*cos (t/2):=by
 have h0 : 0≤cos (t/2) :=
   Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1],by linarith [ht.2]⟩
 have h1 : ‖(1:ℂ)+exp ((t:ℂ)*I)‖^2=(2*cos (t/2))^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply]
   simp only [Complex.add_re,Complex.one_re,Complex.exp_ofReal_mul_I_re,
     Complex.add_im,Complex.one_im,zero_add,Complex.exp_ofReal_mul_I_im]
   have h2 : cos t=2*cos (t/2)^2-1:=by
     have:=Real.cos_two_mul (t/2)
     rw [show 2*(t/2)=t by ring] at this
     exact this
   nlinarith [Real.sin_sq_add_cos_sq t]
 have h3 : 0≤‖(1:ℂ)+exp ((t:ℂ)*I)‖:=norm_nonneg _
 nlinarith
private noncomputable def D23 (n:ℕ) (k:Fin n) (t:ℝ):ℂ :=
 exp (((2*(k:ℝ)*π/(n:ℝ):ℝ):ℂ)*I) *
   exp ((1/(n:ℂ))*Complex.log (1+exp ((t:ℂ)*I)))
private lemma D24 {n:ℕ} (hn : 1≤n) (k:Fin n) {t:ℝ} (ht : t∈Ioo (-π) π) :
   (D23 n k t)^n=1+exp ((t:ℂ)*I):=by
 have h0 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have h3 : (1:ℂ)+exp ((t:ℂ)*I)≠0 :=
   Complex.slitPlane_ne_zero (D21 ht)
 unfold D23
 rw [mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
 have h1 : (n:ℂ)*(((2*(k:ℝ)*π/(n:ℝ):ℝ):ℂ)*I) =
     ((((k:ℕ):ℤ):ℂ)*(2*π*I)):=by
   push_cast
   field_simp [h0]
 have h2 : (n:ℂ)*(1/(n:ℂ)*Complex.log (1+exp ((t:ℂ)*I))) =
     Complex.log (1+exp ((t:ℂ)*I)):=by
   field_simp [h0]
 rw [h1,h2,Complex.exp_int_mul_two_pi_mul_I,one_mul,Complex.exp_log h3]
private lemma D25 {n:ℕ} (hn : 1≤n) (k:Fin n) {t:ℝ} (ht : t∈Ioo (-π) π) :
   ‖D23 n k t‖=(2*cos (t/2))^(1/(n:ℝ)):=by
 have hn_pos : (0:ℝ) < n:=Nat.cast_pos.mpr (by omega)
 have h0 : 0 < 2*cos (t/2):=by
   have:=Real.cos_pos_of_mem_Ioo (⟨by linarith [ht.1],by linarith [ht.2]⟩ : t/2∈Ioo (-(π/2)) (π/2))
   linarith
 have h1 : ‖D23 n k t‖^n=2*cos (t/2):=by
   rw [← norm_pow,D24 hn k ht,D22 (Ioo_subset_Icc_self ht)]
 rw [← h1,← Real.rpow_natCast ‖D23 n k t‖ n,one_div,Real.rpow_rpow_inv (norm_nonneg _) hn_pos.ne']
private lemma D26 {n:ℕ} (hn : 1≤n) :
   ∀ k₁ k₂:Fin n,∀ t₁∈Ioo (-π) π,∀ t₂∈Ioo (-π) π,
     D23 n k₁ t₁=D23 n k₂ t₂→k₁=k₂∧t₁=t₂:=by
 intro k₁ k₂ t₁ ht₁ t₂ ht₂ heq
 have h0 : exp ((t₁:ℂ)*I)=exp ((t₂:ℂ)*I):=by
   have h:=congrArg (fun z:ℂ=>z^n) heq
   rw [D24 hn k₁ ht₁,D24 hn k₂ ht₂] at h
   exact add_left_cancel h
 rw [Complex.exp_eq_exp_iff_exists_int] at h0
 obtain ⟨m,hm⟩:=h0
 have h3 : t₁=t₂:=by
   have h4 : (t₁:ℝ)=t₂+m*(2*π):=by
     simpa using congrArg Complex.im hm
   have h6 : m=0:=by
     by_contra hmne
     rcases lt_or_gt_of_ne hmne with h1 | h1
     · have : (m:ℝ)≤-1:=by exact_mod_cast (by omega : m≤-1)
       nlinarith [ht₁.1,ht₂.2,Real.pi_pos]
     · have : (1:ℝ)≤ m:=by exact_mod_cast (by omega : 1≤ m)
       nlinarith [ht₁.2,ht₂.1,Real.pi_pos]
   rw [h6,Int.cast_zero,zero_mul,add_zero] at h4
   exact h4
 subst h3
 refine ⟨?_,rfl⟩
 have h7 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have h8 : exp ((1/(n:ℂ))*Complex.log (1+exp ((t₁:ℂ)*I)))≠0 :=
   Complex.exp_ne_zero _
 rename_bvar z→z
 have h9 : exp (((2*(k₁:ℝ)*π/(n:ℝ):ℝ):ℂ)*I) =
     exp (((2*(k₂:ℝ)*π/(n:ℝ):ℝ):ℂ)*I) :=
   mul_right_cancel₀ h8 heq
 rw [Complex.exp_eq_exp_iff_exists_int] at h9
 obtain ⟨q,hq⟩:=h9
 have h5 : 2*(k₁:ℝ)*π/n=2*(k₂:ℝ)*π/n+(q:ℝ)*(2*π):=by
   simpa using congrArg Complex.im hq
 have h10 : ((k₁:ℝ)-(k₂:ℝ))=(q:ℝ)*(n:ℝ):=by
   have h11 : (2*π)≠0:=by positivity
   rw [div_add' _ _ _ h7,div_left_inj' h7] at h5
   exact mul_left_cancel₀ h11 (by linarith)
 have hq0 : q=0:=by
   by_contra hqne
   have hk1 : (k₁:ℝ) < n:=Nat.cast_lt.mpr k₁.isLt
   have hk2 : (k₂:ℝ) < n:=Nat.cast_lt.mpr k₂.isLt
   have h15 : (0:ℝ)≤k₁:=Nat.cast_nonneg _
   have h16 : (0:ℝ)≤k₂:=Nat.cast_nonneg _
   rcases lt_or_gt_of_ne hqne with hneg | hpos
   · have : (q:ℝ)≤-1:=by exact_mod_cast (by omega : q≤-1)
     nlinarith
   · have : (1:ℝ)≤q:=by exact_mod_cast (by omega : 1≤q)
     nlinarith
 rw [hq0,Int.cast_zero,zero_mul,sub_eq_zero] at h10
 exact Fin.ext (Nat.cast_injective h10)
private lemma D27 {n:ℕ} (hn : 1≤n) (k:Fin n) {t:ℝ} (ht : t∈Ioo (-π) π) :
   HasDerivAt (D23 n k)
     (D23 n k t*((1/(n:ℂ))*(I * exp ((t:ℂ)*I) /
       (1+exp ((t:ℂ)*I))))) t:=by
 have h0 : HasDerivAt (fun s:ℝ=>(1:ℂ)+exp ((s:ℂ)*I))
     (I * exp ((t:ℂ)*I)) t:=by
   have h1 : HasDerivAt (fun s:ℝ=>(s:ℂ)*I) I t:=by
     simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const I
   exact (h1.cexp.const_add (1:ℂ)).congr_deriv (by ring)
 have hlog : HasDerivAt (fun s:ℝ=>Complex.log (1+exp ((s:ℂ)*I)))
     ((I * exp ((t:ℂ)*I))/(1+exp ((t:ℂ)*I))) t :=
   h0.clog_real (D21 ht)
 have hexp : HasDerivAt (fun s:ℝ=>exp ((1/(n:ℂ)) *
     Complex.log (1+exp ((s:ℂ)*I))))
     (exp ((1/(n:ℂ))*Complex.log (1+exp ((t:ℂ)*I))) *
       ((1/(n:ℂ))*((I * exp ((t:ℂ)*I)) /
         (1+exp ((t:ℂ)*I))))) t :=
   (hlog.const_mul (1/(n:ℂ))).cexp
 exact (hexp.const_mul _).congr_deriv (by unfold D23; ring)
private lemma D28 {n:ℕ} (hn : 1≤n) (k:Fin n) {t:ℝ} (ht : t∈Ioo (-π) π) :
   ‖D23 n k t*((1/(n:ℂ))*(I * exp ((t:ℂ)*I) /
     (1+exp ((t:ℂ)*I))))‖ =
     (1/(n:ℝ))*‖(1:ℂ)+exp ((t:ℂ)*I)‖^(1/(n:ℝ)-1):=by
 have h0 : ‖I * exp ((t:ℂ)*I)‖=1:=by
   rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_exp_ofReal_mul_I]
 have h1 : 0 < ‖(1:ℂ)+exp ((t:ℂ)*I)‖ :=
   norm_pos_iff.mpr (Complex.slitPlane_ne_zero (D21 ht))
 have h2 : ‖D23 n k t‖=‖(1:ℂ)+exp ((t:ℂ)*I)‖^(1/(n:ℝ)):=by
   rw [D25 hn k ht,D22 (Ioo_subset_Icc_self ht)]
 rw [norm_mul,norm_mul,norm_div,norm_div,h0,h2,show ‖(1:ℂ)‖/‖(n:ℂ)‖=1/(n:ℝ) by simp]
 rw [show (1/(n:ℝ)-1:ℝ)=1/(n:ℝ)+(-1:ℝ) by ring,Real.rpow_add h1,
   Real.rpow_neg_one]
 ring
private lemma D29 {n:ℕ} (hn : 1≤n) :
   lemniscate (X^n-1:ℂ[X])={0}∪⋃ k:Fin n,D23 n k '' Ioo (-π) π:=by
 ext z
 simp only [lemniscate,Set.mem_ofPred_eq,eval_sub,eval_pow,eval_X,eval_one,
   Set.mem_union,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_image]
 constructor
 · intro hz
   by_cases h0 : z=0
   · exact Or.inl h0
   · right
     have hw : z^n-1≠0:=by
       intro h; rw [h,norm_zero] at hz; norm_num at hz
     set w:=z^n-1
     have harg:=w.arg_mem_Ioc
     have h2 : w=exp ((w.arg:ℂ)*I):=by
       simpa [hz,one_mul] using (Complex.norm_mul_exp_arg_mul_I w).symm
     have h3 : w.arg≠π:=by
       intro h4
       rw [h4,Complex.exp_pi_mul_I] at h2
       have : z^n=0:=by linear_combination h2
       exact pow_ne_zero n h0 this
     have h5 : w.arg∈Ioo (-π) π:=⟨harg.1,lt_of_le_of_ne harg.2 h3⟩
     rename_bvar z→z
     have hp0:=D24 hn ⟨0,hn⟩ h5
     set u:=z/D23 n ⟨0,hn⟩ w.arg
     have h6 : u^n=1:=by
       have h7 : z^n=1+exp ((w.arg:ℂ)*I):=by
         dsimp [w] at h2; linear_combination h2
       rw [div_pow,h7,hp0,div_self (Complex.slitPlane_ne_zero (D21 h5))]
     have h8 : ‖u‖=1:=by
       have h9 : ‖u‖^n=1:=by rw [← norm_pow,h6,norm_one]
       by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt
       · exact (pow_lt_one₀ (norm_nonneg u) hlt (by omega : n≠0)).ne h9
       · exact (one_lt_pow₀ hgt (by omega : n≠0)).ne' h9
     have h10 : exp ((n:ℂ)*((u.arg:ℂ)*I))=exp 0:=by
       have h11 : exp ((u.arg:ℂ)*I)=u:=by
         simpa [h8,one_mul] using Complex.norm_mul_exp_arg_mul_I u
       rw [Complex.exp_nat_mul,h11,h6,Complex.exp_zero]
     rw [Complex.exp_eq_exp_iff_exists_int] at h10
     obtain ⟨m,hm⟩:=h10
     rename_bvar z→z
     have hnZ : (0:ℤ) < n:=by exact_mod_cast (by omega : 0 < n)
     let k:ℕ:=(m % (n:ℤ)).toNat
     let q:ℤ:=m/(n:ℤ)
     have h12 : 0≤ m % (n:ℤ):=Int.emod_nonneg m hnZ.ne'
     have h13 : (k:ℤ)=m % (n:ℤ):=Int.toNat_of_nonneg h12
     have hkn : k < n:=by
       have:=Int.emod_lt_of_pos m hnZ
       omega
     rename_bvar z→z
     have h15 : m=(k:ℤ)+(n:ℤ)*q:=by
       rw [h13]; dsimp only [q]; linarith [Int.mul_ediv_add_emod m (n:ℤ)]
     have him : (n:ℝ)*u.arg=(m:ℝ)*(2*π):=by
       simpa using congrArg Complex.im hm
     have h17 : u.arg=2*π*(k:ℝ)/(n:ℝ)+(q:ℝ)*(2*π):=by
       have hmR : (m:ℝ)=(k:ℝ)+(n:ℝ)*(q:ℝ):=by exact_mod_cast h15
       have hnR : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
       rw [hmR] at him
       field_simp [hnR]
       linarith
     have hk : u=exp ((2*π*I * (k:ℂ))/(n:ℂ)):=by
       have h11 : u=exp ((u.arg:ℂ)*I):=by
         simpa [h8,one_mul] using (Complex.norm_mul_exp_arg_mul_I u).symm
       rw [h11,h17]
       have h20 : (((2*π*(k:ℝ)/(n:ℝ)+(q:ℝ)*(2*π):ℝ):ℂ)*I) =
           (2*π*I * (k:ℂ))/(n:ℂ)+(q:ℂ)*(2*π*I):=by
         push_cast; ring
       rw [h20,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
     refine ⟨⟨k,hkn⟩,w.arg,h5,?_⟩
     have hpe : D23 n ⟨0,hn⟩ w.arg≠0:=fun h=>by
       rw [h,zero_pow (by omega : n≠0)] at hp0
       exact Complex.slitPlane_ne_zero (D21 h5) hp0.symm
     have h22 : z=exp ((2*π*I * (k:ℂ))/(n:ℂ))*D23 n ⟨0,hn⟩ w.arg:=by
       rw [← hk]; exact (div_mul_cancel₀ z hpe).symm
     rw [h22]
     unfold D23
     simp only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_mul,zero_div,Complex.ofReal_zero,
       Complex.exp_zero,one_mul]
     congr 2
     push_cast
     ring
 · rintro (rfl | ⟨k,t,ht,rfl⟩)
   · rw [zero_pow (by omega : n≠0),zero_sub,norm_neg,norm_one]
   · rw [D24 hn k ht,add_sub_cancel_left,Complex.norm_exp_ofReal_mul_I]
private lemma D30 {n:ℕ} (hn : 2≤n) {r:ℝ} (hr0 : 0 < r)
   (hrn : r^n < 2) :
   let α₀:=2*arcsin (r^n/2)
   let T:=π-α₀
   T∈Ioo 0 π ∧
   ofReal (2*(n:ℝ)*r) ≤
     (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X])∩closedBall 0 r) ∧
   (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 r) =
     ofReal (∫ t in (-T)..T,‖(1:ℂ)+exp ((t:ℂ)*I)‖^(1/(n:ℝ)-1)):=by
 intro α₀ T
 have h0 : 0 < r^n/2:=by positivity
 have h3 : r^n/2 < 1:=by linarith
 have h4 : 0 < arcsin (r^n/2):=Real.arcsin_pos.mpr h0
 have h5 : arcsin (r^n/2) < π/2 :=
   (Real.arcsin_lt_pi_div_two).mpr h3
 have hT_mem : T∈Ioo 0 π:=⟨by dsimp [T,α₀]; linarith,by dsimp [T,α₀]; linarith⟩
 rename_bvar z→z
 have h6 : 2*cos (T/2)=r^n:=by
   have h1 : T/2=π/2-arcsin (r^n/2):=by dsimp [T,α₀]; ring
   rw [h1,Real.cos_pi_div_two_sub,Real.sin_arcsin (by linarith) (by linarith)]
   ring
 have h7 : ∀ k:Fin n,‖D23 n k T‖=r:=by
   intro k
   rw [D25 (by omega) k ⟨by linarith [hT_mem.1,Real.pi_pos],hT_mem.2⟩,h6,
     ← Real.rpow_natCast r n,one_div,Real.rpow_rpow_inv hr0.le (by positivity)]
 have h8 : ∀ k:Fin n,‖D23 n k (-T)‖=r:=by
   intro k
   rw [D25 (by omega) k ⟨neg_lt_neg hT_mem.2,by linarith [hT_mem.1,Real.pi_pos]⟩,
     neg_div,Real.cos_neg,h6,← Real.rpow_natCast r n,one_div,
     Real.rpow_rpow_inv hr0.le (by positivity)]
 have h9 : ∀ k:Fin n,∀ t∈Ioo (-π) π,(r < ‖D23 n k t‖↔t∈Ioo (-T) T):=by
   intro k t ht
   rw [D25 (by omega) k ht]
   have hcos_pos : 0 < 2*cos (t/2):=by
     have:=Real.cos_pos_of_mem_Ioo (⟨by linarith [ht.1],by linarith [ht.2]⟩ : t/2∈Ioo (-(π/2)) (π/2))
     linarith
   have hn_pos : (0:ℝ) < n:=by positivity
   have h10 : r < (2*cos (t/2))^(1/(n:ℝ))↔r^n < 2*cos (t/2):=by
     constructor
     · intro h
       have:=Real.rpow_lt_rpow hr0.le h hn_pos
       rw [Real.rpow_natCast,one_div,Real.rpow_inv_rpow hcos_pos.le hn_pos.ne'] at this
       exact this
     · intro h
       have:=Real.rpow_lt_rpow (pow_nonneg hr0.le n) h (one_div_pos.mpr hn_pos)
       rw [← Real.rpow_natCast r n,one_div,Real.rpow_rpow_inv hr0.le hn_pos.ne'] at this
       rwa [one_div]
   rw [h10,← h6]
   constructor
   · intro h
     have hlt : cos (T/2) < cos (t/2):=by linarith
     have h12 : |t/2| < T/2:=by
       by_contra hge
       rw [not_lt] at hge
       have h13 : cos (t/2)≤cos (T/2):=by
         rw [← Real.cos_abs (t/2)]
         exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hT_mem.1],by linarith [hT_mem.2]⟩
           ⟨abs_nonneg _,by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]⟩ hge
       linarith
     rw [abs_lt] at h12
     exact ⟨by linarith,by linarith⟩
   · intro htT
     have h12 : |t/2| < T/2:=abs_lt.mpr ⟨by linarith [htT.1],by linarith [htT.2]⟩
     have h14 : cos (T/2) < cos (t/2):=by
       rw [← Real.cos_abs (t/2)]
       exact Real.strictAntiOn_cos ⟨abs_nonneg _,by linarith [h12,hT_mem.2]⟩
         ⟨by linarith [hT_mem.1],by linarith [hT_mem.2]⟩ h12
     linarith
 have h15 : ∀ k:Fin n,∀ a b:ℝ,-π≤a→a≤b→b≤π →
     MeasurableSet (D23 n k '' Ioo a b):=by
   intro k a b ha hab hb
   rcases eq_or_lt_of_le hab with rfl | hlt
   · simp
   · have h16 : Ioo a b=⋃ m:ℕ,Icc (a+(b-a)/(m+3:ℝ)) (b-(b-a)/(m+3:ℝ)):=by
       ext x
       simp only [mem_Ioo,mem_iUnion,mem_Icc]
       constructor
       · rintro ⟨hax,hxb⟩
         obtain ⟨m,hm⟩:=exists_nat_gt ((b-a)/min (x-a) (b-x))
         have h17 : 0 < min (x-a) (b-x):=lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb)
         refine ⟨m,?_,?_⟩
         · have hm3 : (b-a)/((m:ℝ)+3) < x-a:=by
             rw [div_lt_iff₀ (by positivity)]
             have:=(div_lt_iff₀ h17).mp hm
             nlinarith [min_le_left (x-a) (b-x),sub_pos.mpr hlt]
           linarith
         · have hm3 : (b-a)/((m:ℝ)+3) < b-x:=by
             rw [div_lt_iff₀ (by positivity)]
             have:=(div_lt_iff₀ h17).mp hm
             nlinarith [min_le_right (x-a) (b-x),sub_pos.mpr hlt]
           linarith
       · rintro ⟨m,h1,h2⟩
         have : 0 < (b-a)/((m:ℝ)+3):=div_pos (sub_pos.mpr hlt) (by positivity)
         exact ⟨by linarith,by linarith⟩
     rw [h16,image_iUnion]
     refine MeasurableSet.iUnion fun m=>?_
     refine (isCompact_Icc.image_of_continuousOn ?_).measurableSet
     intro t ht
     have : 0 < (b-a)/((m:ℝ)+3):=div_pos (sub_pos.mpr hlt) (by positivity)
     exact (D27 (by omega) k ⟨by linarith [ht.1],by linarith [ht.2]⟩).continuousAt.continuousWithinAt
 have h19 : ∀ k:Fin n,Ioo 0 r⊆(fun z:ℂ=>‖z‖) '' (D23 n k '' Ioo T π):=fun k y hy=>by
   have hlim_pi : Tendsto (fun t=>‖D23 n k t‖) (𝓝[<] π) (𝓝 0):=by
     have h20 : Tendsto (fun t:ℝ=>2*cos (t/2)) (𝓝[<] π) (𝓝 0):=by
       have h1 : Tendsto (fun t:ℝ=>2*cos (t/2)) (𝓝 π) (𝓝 (2*cos (π/2))) :=
         ((Real.continuous_cos.comp (continuous_id.div_const 2)).const_mul 2).continuousAt
       rw [Real.cos_pi_div_two,mul_zero] at h1
       exact h1.mono_left nhdsWithin_le_nhds
     have h_eq : ∀ᶠ t in 𝓝[<] π,‖D23 n k t‖=(2*cos (t/2))^(1/(n:ℝ)):=by
       filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -π < π)] with t ht; exact D25 (by omega) k ht
     have hrpow0 : Tendsto (fun x:ℝ=>x^(1/(n:ℝ))) (𝓝 0) (𝓝 (0^(1/(n:ℝ)))) :=
       (Real.continuous_rpow_const (by positivity : (0:ℝ)≤1/n)).continuousAt
     rw [Real.zero_rpow (by positivity)] at hrpow0
     exact (hrpow0.comp h20).congr' (h_eq.mono fun t ht=>ht.symm)
   have hlim_T : Tendsto (fun t=>‖D23 n k t‖) (𝓝[>] T) (𝓝 r):=by
     have hcont : ContinuousAt (fun t=>‖D23 n k t‖) T :=
       (D27 (by omega) k ⟨by linarith [hT_mem.1,Real.pi_pos],hT_mem.2⟩).continuousAt.norm
     simpa [h7 k] using (hcont.continuousWithinAt (s:=Ioi T)).tendsto
   obtain ⟨t₁,h51,ht₁_mem⟩:=((hlim_pi.eventually (gt_mem_nhds hy.1)).and (Ioo_mem_nhdsLT hT_mem.2)).exists
   obtain ⟨t₂,h52,ht₂_mem⟩:=((hlim_T.eventually (lt_mem_nhds hy.2)).and
     (Ioo_mem_nhdsGT (lt_min ht₁_mem.1 hT_mem.2))).exists
   have h21 : ContinuousOn (fun t=>‖D23 n k t‖) (Icc t₂ t₁):=fun t ht =>
     (D27 (by omega) k ⟨by linarith [ht.1,hT_mem.1,Real.pi_pos],
       by linarith [ht.2,ht₁_mem.2]⟩).continuousAt.norm.continuousWithinAt
   obtain ⟨t,ht_oo,hty⟩:=intermediate_value_Ioo' (lt_of_lt_of_le ht₂_mem.2 (min_le_left _ _)).le h21 ⟨h51,h52⟩
   exact ⟨D23 n k t,⟨t,⟨by linarith [ht_oo.1,ht₂_mem.1],by linarith [ht_oo.2,ht₁_mem.2]⟩,rfl⟩,hty⟩
 rename_bvar z→z
 have h22 : ∀ (k:Fin n) (S:Set ℂ),Ioo 0 r⊆(fun z:ℂ=>‖z‖) '' S →
     ofReal r≤(μH[1] : Measure ℂ) S:=fun k S hsub=>by
   have h23:=(lipschitzWith_one_norm : LipschitzWith 1 (norm:ℂ→ℝ)).hausdorffMeasure_image_le zero_le_one S
   simp only [ENNReal.rpow_one,NNReal.coe_one,ENNReal.coe_one,ENNReal.ofReal_one,one_mul,hausdorffMeasure_real] at h23
   have h24 : volume (Ioo (0:ℝ) r)=ofReal r:=by rw [Real.volume_Ioo,sub_zero]
   exact h24 ▸ (measure_mono hsub).trans h23
 have h25 : ∀ k:Fin n,ofReal r≤(μH[1] : Measure ℂ) (D23 n k '' Ioo T π):=fun k =>
   h22 k _ (h19 k)
 have h26 : ∀ k:Fin n,ofReal r≤(μH[1] : Measure ℂ) (D23 n k '' Ioo (-π) (-T)):=fun k=>by
   refine h22 k _ fun y hy=>?_
   obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩:=h19 k hy
   have hpi : t∈Ioo (-π) π:=⟨by linarith [ht.1,hT_mem.1,Real.pi_pos],ht.2⟩
   have h28 : -t∈Ioo (-π) π:=⟨by linarith [ht.2],by linarith [ht.1,hT_mem.1,Real.pi_pos]⟩
   refine ⟨D23 n k (-t),⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,?_⟩
   dsimp only
   rw [D25 (by omega) k h28,D25 (by omega) k hpi,neg_div,Real.cos_neg]
 have h29 : (⋃ k:Fin n,D23 n k '' Ioo T π)∪(⋃ k:Fin n,D23 n k '' Ioo (-π) (-T)) ⊆
     lemniscate (X^n-1:ℂ[X])∩closedBall 0 r:=by
   intro z hz
   have h30 : ∀ t,(t∈Ioo T π ∨ t∈Ioo (-π) (-T))→t∈Ioo (-π) π∧¬ t∈Ioo (-T) T:=by
     rintro t (ht | ht)
     · exact ⟨⟨by linarith [ht.1,hT_mem.1,Real.pi_pos],ht.2⟩,fun h=>by linarith [ht.1,h.2]⟩
     · exact ⟨⟨ht.1,by linarith [ht.2,hT_mem.1,Real.pi_pos]⟩,fun h=>by linarith [ht.2,h.1]⟩
   rcases hz with hz | hz
   · rcases mem_iUnion.mp hz with ⟨k,t,ht,rfl⟩
     obtain ⟨h40,h54⟩:=h30 t (Or.inl ht)
     refine ⟨?_,?_⟩
     · rw [D29 (by omega)]; exact Or.inr (mem_iUnion.mpr ⟨k,t,h40,rfl⟩)
     · rw [mem_closedBall,dist_zero_right,← not_lt]
       exact fun hgt=>h54 ((h9 k t h40).mp hgt)
   · rcases mem_iUnion.mp hz with ⟨k,t,ht,rfl⟩
     obtain ⟨h40,h54⟩:=h30 t (Or.inr ht)
     refine ⟨?_,?_⟩
     · rw [D29 (by omega)]; exact Or.inr (mem_iUnion.mpr ⟨k,t,h40,rfl⟩)
     · rw [mem_closedBall,dist_zero_right,← not_lt]
       exact fun hgt=>h54 ((h9 k t h40).mp hgt)
 have h31 : PairwiseDisjoint ((univ:Finset (Fin n)):Set (Fin n)) (fun k=>D23 n k '' Ioo T π):=by
   intro k₁ _ k₂ _ hk
   rw [Function.onFun,Set.disjoint_left]
   rintro z ⟨t₁,ht₁,h1⟩ ⟨t₂,ht₂,h2⟩
   exact hk (D26 (by omega) k₁ k₂ t₁ ⟨by linarith [ht₁.1,hT_mem.1,Real.pi_pos],ht₁.2⟩
     t₂ ⟨by linarith [ht₂.1,hT_mem.1,Real.pi_pos],ht₂.2⟩ (h1.trans h2.symm)).1
 have h32 : PairwiseDisjoint ((univ:Finset (Fin n)):Set (Fin n)) (fun k=>D23 n k '' Ioo (-π) (-T)):=by
   intro k₁ _ k₂ _ hk
   rw [Function.onFun,Set.disjoint_left]
   rintro z ⟨t₁,ht₁,h1⟩ ⟨t₂,ht₂,h2⟩
   exact hk (D26 (by omega) k₁ k₂ t₁ ⟨ht₁.1,by linarith [ht₁.2,hT_mem.1,Real.pi_pos]⟩
     t₂ ⟨ht₂.1,by linarith [ht₂.2,hT_mem.1,Real.pi_pos]⟩ (h1.trans h2.symm)).1
 rename_bvar z→z
 have h33 : Disjoint (⋃ k:Fin n,D23 n k '' Ioo T π) (⋃ k:Fin n,D23 n k '' Ioo (-π) (-T)):=by
   rw [Set.disjoint_left]
   rintro z hz1 hz2
   rcases mem_iUnion.mp hz1 with ⟨k₁,t₁,ht₁,rfl⟩
   rcases mem_iUnion.mp hz2 with ⟨k₂,t₂,ht₂,h2⟩
   have ht:=(D26 (by omega) k₁ k₂ t₁ ⟨by linarith [ht₁.1,hT_mem.1,Real.pi_pos],ht₁.2⟩
     t₂ ⟨ht₂.1,by linarith [ht₂.2,hT_mem.1,Real.pi_pos]⟩ h2.symm).2
   linarith [ht₁.1,ht₂.2,hT_mem.1]
 have h34 : ofReal (2*(n:ℝ)*r) ≤
     (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X])∩closedBall 0 r):=by
   have h35 : ∀ a b:ℝ,-π≤a→a≤b→b≤π →
       (∀ k:Fin n,ofReal r≤(μH[1] : Measure ℂ) (D23 n k '' Ioo a b)) →
       PairwiseDisjoint ((univ:Finset (Fin n)):Set (Fin n)) (fun k=>D23 n k '' Ioo a b) →
       ofReal ((n:ℝ)*r)≤(μH[1] : Measure ℂ) (⋃ k:Fin n,D23 n k '' Ioo a b) :=
     fun a b ha hab hb hlb hdj=>by
       rw [show (⋃ k:Fin n,D23 n k '' Ioo a b)=⋃ k∈(univ:Finset (Fin n)),D23 n k '' Ioo a b by simp,
         measure_biUnion_finset hdj fun k _=>h15 k a b ha hab hb]
       calc ofReal ((n:ℝ)*r)=∑ _k:Fin n,ofReal r:=by
             rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
         _≤∑ k:Fin n,(μH[1] : Measure ℂ) (D23 n k '' Ioo a b):=Finset.sum_le_sum fun k _=>hlb k
   have h36:=h35 T π (by linarith [hT_mem.1,Real.pi_pos]) hT_mem.2.le le_rfl h25 h31
   have h37:=h35 (-π) (-T) le_rfl (neg_le_neg hT_mem.2.le) (by linarith [hT_mem.1,Real.pi_pos]) h26 h32
   have hm2 : MeasurableSet (⋃ k:Fin n,D23 n k '' Ioo (-π) (-T)) :=
     MeasurableSet.iUnion fun k=>h15 k (-π) (-T) le_rfl (neg_le_neg hT_mem.2.le) (by linarith [hT_mem.1,Real.pi_pos])
   calc ofReal (2*(n:ℝ)*r)
       = ofReal ((n:ℝ)*r)+ofReal ((n:ℝ)*r):=by
         rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
         congr 1; ring
     _≤(μH[1] : Measure ℂ) (⋃ k:Fin n,D23 n k '' Ioo T π) +
           (μH[1] : Measure ℂ) (⋃ k:Fin n,D23 n k '' Ioo (-π) (-T)):=add_le_add h36 h37
     _=(μH[1] : Measure ℂ) ((⋃ k:Fin n,D23 n k '' Ioo T π) ∪
           (⋃ k:Fin n,D23 n k '' Ioo (-π) (-T))):=(measure_union h33 hm2).symm
     _≤(μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X])∩closedBall 0 r) :=
         measure_mono h29
 have h39 : lemniscate (X^n-1:ℂ[X]) \ closedBall 0 r =
     ⋃ k:Fin n,D23 n k '' Ioo (-T) T:=by
   ext z
   simp only [Set.mem_diff,mem_closedBall,dist_zero_right,not_le,Set.mem_iUnion,Set.mem_image]
   constructor
   · rintro ⟨hz,hz_gt⟩
     rw [D29 (by omega)] at hz
     rcases hz with rfl | hz_mem
     · rw [norm_zero] at hz_gt; linarith
     · rcases mem_iUnion.mp hz_mem with ⟨k,t,ht,rfl⟩
       exact ⟨k,t,(h9 k t ht).mp hz_gt,rfl⟩
   · rintro ⟨k,t,ht,rfl⟩
     have h40 : t∈Ioo (-π) π:=⟨by linarith [ht.1,hT_mem.2],by linarith [ht.2,hT_mem.2]⟩
     refine ⟨?_,(h9 k t h40).mpr ht⟩
     rw [D29 (by omega)]; exact Or.inr (mem_iUnion.mpr ⟨k,t,h40,rfl⟩)
 have h41 : PairwiseDisjoint ((univ:Finset (Fin n)):Set (Fin n)) (fun k=>D23 n k '' Ioo (-T) T):=by
   intro k₁ _ k₂ _ hk
   rw [Function.onFun,Set.disjoint_left]
   rintro z ⟨t₁,ht₁,h1⟩ ⟨t₂,ht₂,h2⟩
   exact hk (D26 (by omega) k₁ k₂ t₁ ⟨by linarith [ht₁.1,hT_mem.2],by linarith [ht₁.2,hT_mem.2]⟩
     t₂ ⟨by linarith [ht₂.1,hT_mem.2],by linarith [ht₂.2,hT_mem.2]⟩ (h1.trans h2.symm)).1
 have h42 : ∀ k:Fin n,(μH[1] : Measure ℂ) (D23 n k '' Ioo (-T) T) =
     ofReal ((1/(n:ℝ)) * ∫ t in (-T)..T,‖(1:ℂ)+exp ((t:ℂ)*I)‖^(1/(n:ℝ)-1)):=by
   intro k
   have h43 : D23 n k '' Icc (-T) T⊆D23 n k '' Ioo (-T) T∪{D23 n k (-T),D23 n k T}:=by
     rintro z ⟨t,ht,rfl⟩
     rcases eq_or_lt_of_le ht.1 with rfl | h1
     · exact Or.inr (Or.inl rfl)
     · rcases eq_or_lt_of_le ht.2 with rfl | h2
       · exact Or.inr (Or.inr rfl)
       · exact Or.inl ⟨t,⟨h1,h2⟩,rfl⟩
   have h44 : (μH[1] : Measure ℂ) (D23 n k '' Ioo (-T) T) =
       (μH[1] : Measure ℂ) (D23 n k '' Icc (-T) T):=by
     refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
     calc (μH[1] : Measure ℂ) (D23 n k '' Icc (-T) T)
         ≤ (μH[1] : Measure ℂ) (D23 n k '' Ioo (-T) T∪{D23 n k (-T),D23 n k T}) :=
           measure_mono h43
       _≤(μH[1] : Measure ℂ) (D23 n k '' Ioo (-T) T) +
             (μH[1] : Measure ℂ) {D23 n k (-T),D23 n k T}:=measure_union_le _ _
       _=(μH[1] : Measure ℂ) (D23 n k '' Ioo (-T) T):=by
           rw [D0 ((Set.finite_singleton _).insert _),add_zero]
   rw [h44]
   have h45 : InjOn (D23 n k) (Icc (-T) T):=by
     intro t₁ ht₁ t₂ ht₂ heq
     have ht₁' : t₁∈Ioo (-π) π:=⟨by linarith [ht₁.1,hT_mem.2],by linarith [ht₁.2,hT_mem.2]⟩
     have ht₂' : t₂∈Ioo (-π) π:=⟨by linarith [ht₂.1,hT_mem.2],by linarith [ht₂.2,hT_mem.2]⟩
     exact (D26 (by omega) k k t₁ ht₁' t₂ ht₂' heq).2
   let h46:=fun t:ℝ=>D23 n k t*((1/(n:ℂ))*(I * exp ((t:ℂ)*I) /
     (1+exp ((t:ℂ)*I))))
   have h47 : ∀ t∈Icc (-T) T,HasDerivAt (D23 n k) (h46 t) t:=fun t ht =>
     D27 (by omega) k ⟨by linarith [ht.1,hT_mem.2],by linarith [ht.2,hT_mem.2]⟩
   rename_bvar z→z
   have hcont' : ContinuousOn h46 (Icc (-T) T):=by
     intro t ht
     have ht' : t∈Ioo (-π) π:=⟨by linarith [ht.1,hT_mem.2],by linarith [ht.2,hT_mem.2]⟩
     have hne : (1:ℂ)+exp ((t:ℂ)*I)≠0 :=
       Complex.slitPlane_ne_zero (D21 ht')
     have hce : Continuous fun t:ℝ=>exp ((t:ℂ)*I):=Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
     exact ((D27 (by omega) k ht').continuousAt.mul
       (continuousAt_const.mul ((continuousAt_const.mul hce.continuousAt).div (continuous_const.add hce).continuousAt hne))).continuousWithinAt
   rw [D14 (by linarith [hT_mem.1]) h45 h47 hcont']
   congr 1
   rw [← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw [uIcc_of_le (by linarith [hT_mem.1])] at ht
   exact D28 (by omega) k ⟨by linarith [ht.1,hT_mem.2],by linarith [ht.2,hT_mem.2]⟩
 have h49 : (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 r) =
     ofReal (∫ t in (-T)..T,‖(1:ℂ)+exp ((t:ℂ)*I)‖^(1/(n:ℝ)-1)):=by
   rw [h39,
     show (⋃ k:Fin n,D23 n k '' Ioo (-T) T)=⋃ k∈(univ:Finset (Fin n)),D23 n k '' Ioo (-T) T by simp,
     measure_biUnion_finset h41 fun k _=>h15 k (-T) T (by linarith [hT_mem.2]) (by linarith [hT_mem.1]) hT_mem.2.le]
   simp_rw [h42]
   rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,
     show (n:ℝ≥0∞)=ofReal (n:ℝ) from (ENNReal.ofReal_natCast n).symm,
     ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
   congr 1
   have hn0 : (n:ℝ)≠0:=by positivity
   rw [← mul_assoc,mul_one_div_cancel hn0,one_mul]
 exact ⟨hT_mem,h34,h49⟩
private lemma D31 {α : Type*} [Preorder α] {l:List α} (h : l.SortedLT)
   {i j:Fin l.length} (hij : i < j) : l[i.1] < l[j.1]:=@h i j hij
private lemma D32 {α : Type*} [Preorder α] {a : α} {l:List α} (h : (a :: l).SortedLT) :
   l.SortedLT:=fun i j hij =>
 @h ⟨i.1+1,Nat.succ_lt_succ i.2⟩ ⟨j.1+1,Nat.succ_lt_succ j.2⟩
   (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))
private noncomputable def D33 (α s:ℝ):Set ℂ :=
 {z:ℂ | (z*exp (-((α:ℂ)*I))).re=s}
private noncomputable def D34 (E:Set ℂ) (α s:ℝ):ℝ≥0∞ :=
 ((E∩D33 α s).encard).toENNReal
private lemma D35 (α s:ℝ) (z:ℂ) :
   z∈D33 α s↔∃ t:ℝ,z=((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I):=by
 constructor
 · intro hz
   change (z*exp (-((α:ℂ)*I))).re=s at hz
   set w:=z*exp (-((α:ℂ)*I))
   refine ⟨w.im,?_⟩
   have hw : ((s:ℂ)+(w.im:ℂ)*I)=w:=by
     apply Complex.ext<;>simp [hz]
   rw [hw]
   dsimp [w]
   rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
 · rintro ⟨t,rfl⟩
   change (((((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)) *
     exp (-((α:ℂ)*I))).re=s)
   rw [mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
   simp
private lemma D36 (α s:ℝ) :
   Function.Injective (fun t:ℝ=>((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)):=by
 intro t₁ t₂ h
 have h1:=mul_right_cancel₀ (Complex.exp_ne_zero _) h
 have h0:=congrArg Complex.im h1
 simpa using h0
private lemma D37 (E:Set ℂ) (α s:ℝ) :
   (E∩D33 α s).encard =
     {t:ℝ | ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)∈E}.encard:=by
 let f:ℝ→ℂ:=fun t=>((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)
 have h0 : f '' {t:ℝ | f t∈E}=E∩D33 α s:=by
   ext z
   constructor
   · rintro ⟨t,ht,rfl⟩
     exact ⟨ht,(D35 α s (f t)).mpr ⟨t,rfl⟩⟩
   · rintro ⟨hzE,hzL⟩
     obtain ⟨t,rfl⟩:=(D35 α s z).mp hzL
     exact ⟨t,hzE,rfl⟩
 rw [← h0,(D36 α s).injOn.encard_image]
private lemma D38 :
   ∀ (xs:List ℝ) (l:ℝ),xs.SortedLT→(∀ x∈xs,l < x) →
     ∃ F:Finset (ℚ × ℚ),
       (∀ ab∈F,(ab.1:ℝ) < (ab.2:ℝ)) ∧
       (F:Set (ℚ × ℚ)).PairwiseDisjoint (fun ab=>Icc (ab.1:ℝ) (ab.2:ℝ)) ∧
       (∀ ab∈F,l < (ab.1:ℝ)) ∧
       F.card=xs.length ∧
       ∀ ab∈F,∃ x∈xs,x∈Icc (ab.1:ℝ) (ab.2:ℝ):=by
 intro xs
 induction xs with
 | nil =>
   intro l _ _
   exact ⟨∅,by simp,by simp,by simp,rfl,by simp⟩
 | cons x rest ih =>
   intro l hsort hgt
   have hlx : l < x:=hgt x (by simp)
   obtain ⟨p₀,h5,hp₀_hi⟩:=exists_rat_btwn hlx
   cases rest with
   | nil =>
     obtain ⟨q₀,hq₀_lo,_⟩:=exists_rat_btwn (lt_add_one x)
     refine ⟨{(p₀,q₀)},?_,?_,?_,?_,?_⟩
     · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab; linarith
     · simp
     · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab; exact h5
     · simp
     · intro ab hab; rw [Finset.mem_singleton] at hab; subst hab
       exact ⟨x,by simp,hp₀_hi.le,hq₀_lo.le⟩
   | cons y rest' =>
     have h0 : x < y:=(D31 hsort (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩) (by simp [Fin.lt_def]))
     obtain ⟨q₀,hq₀_lo,hq₀_hi⟩:=exists_rat_btwn h0
     have h1 : (y :: rest').SortedLT:=(D32 hsort)
     have h2 : ∀ z∈y :: rest',(q₀:ℝ) < z:=by
       intro z hz
       rcases List.mem_cons.mp hz with rfl | hz'
       · exact hq₀_hi
       · obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hz'
         have hj : y < (y :: rest')[j.1+1] :=
           (D31 h1 (i:=⟨0,by simp⟩) (j:=⟨j.1+1,by simp⟩)
             (by simp [Fin.lt_def]))
         exact hq₀_hi.trans hj
     obtain ⟨F',h6,hF'_disj,h7,h8,h9⟩:=ih (q₀:ℝ) h1 h2
     have h3 : (p₀,q₀)∉F':=by
       intro h4
       have:=h7 (p₀,q₀) h4
       linarith
     refine ⟨insert (p₀,q₀) F',?_,?_,?_,?_,?_⟩
     · intro ab hab
       rcases Finset.mem_insert.mp hab with rfl | h4
       · linarith
       · exact h6 ab h4
     · rw [Finset.coe_insert]
       refine hF'_disj.insert fun ab hab _=>?_
       rw [Set.disjoint_left]
       intro t ht1 ht2
       have:=h7 ab (Finset.mem_coe.mp hab)
       linarith [ht1.2,ht2.1]
     · intro ab hab
       rcases Finset.mem_insert.mp hab with rfl | h4
       · exact h5
       · exact hlx.trans (hq₀_lo.trans (h7 ab h4))
     · rw [Finset.card_insert_of_notMem h3,h8]; simp
     · intro ab hab
       rcases Finset.mem_insert.mp hab with rfl | h4
       · exact ⟨x,by simp,hp₀_hi.le,hq₀_lo.le⟩
       · obtain ⟨z,hz,hzc⟩:=h9 ab h4
         exact ⟨z,List.mem_cons_of_mem x hz,hzc⟩
private lemma D39 {K:Set ℂ} (hK : IsCompact K) {R:ℝ} (hR : 0≤R) :
   Measurable ((Icc (0:ℝ) π ×ˢ Icc (-R) R).indicator (fun p:ℝ × ℝ=>D34 K p.1 p.2)):=by
 let B:Set (ℝ × ℝ):=Icc (0:ℝ) π ×ˢ Icc (-R) R
 have h0 : MeasurableSet B:=measurableSet_Icc.prod measurableSet_Icc
 let h4:Finset (ℚ × ℚ)→Prop:=fun F =>
   (∀ ab∈F,(ab.1:ℝ) < (ab.2:ℝ)) ∧
   (F:Set (ℚ × ℚ)).PairwiseDisjoint (fun ab=>Icc (ab.1:ℝ) (ab.2:ℝ))
 let h5:ℚ × ℚ→Set ((ℝ × ℝ) × ℝ):=fun ab =>
   {qt | qt.1∈B∧qt.2∈Icc (ab.1:ℝ) (ab.2:ℝ) ∧
     ((qt.1.2:ℂ)+(qt.2:ℂ)*I)*exp ((qt.1.1:ℂ)*I)∈K}
 let h6:ℚ × ℚ→Set (ℝ × ℝ):=fun ab=>Prod.fst '' h5 ab
 have h7 : ∀ ab:ℚ × ℚ,MeasurableSet (h6 ab):=by
   intro ab
   have hcomp_box : IsCompact (B ×ˢ Icc (ab.1:ℝ) (ab.2:ℝ)) :=
     (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
   have h8 : IsClosed (h5 ab):=by
     have h1 : IsClosed {qt : (ℝ × ℝ) × ℝ | qt.1∈B} :=
       (isClosed_Icc.prod isClosed_Icc).preimage continuous_fst
     have h2 : IsClosed {qt : (ℝ × ℝ) × ℝ | qt.2∈Icc (ab.1:ℝ) (ab.2:ℝ)} :=
       isClosed_Icc.preimage continuous_snd
     have h9 : Continuous (fun qt : (ℝ × ℝ) × ℝ =>
         ((qt.1.2:ℂ)+(qt.2:ℂ)*I)*exp ((qt.1.1:ℂ)*I)):=by
       fun_prop
     have h3 : IsClosed {qt : (ℝ × ℝ) × ℝ |
         ((qt.1.2:ℂ)+(qt.2:ℂ)*I)*exp ((qt.1.1:ℂ)*I)∈K} :=
       hK.isClosed.preimage h9
     simpa [h5,Set.setOf_and] using h1.inter (h2.inter h3)
   have h10 : h5 ab⊆B ×ˢ Icc (ab.1:ℝ) (ab.2:ℝ):=fun qt hqt=>⟨hqt.1,hqt.2.1⟩
   have hS_comp : IsCompact (h5 ab):=hcomp_box.of_isClosed_subset h8 h10
   exact (hS_comp.image continuous_fst).isClosed.measurableSet
 rename_bvar z→z
 let approx:Finset (ℚ × ℚ)→(ℝ × ℝ)→ℝ≥0∞:=fun F p=>by
   classical
   exact if h4 F then B.indicator (fun q=>∑ ab∈F,(h6 ab).indicator (fun _=>(1:ℝ≥0∞)) q) p else 0
 have h11 : ∀ F,Measurable (approx F):=by
   intro F
   classical
   dsimp only [approx]
   split_ifs
   · refine Measurable.indicator ?_ h0
     exact Finset.measurable_sum F fun ab _=>measurable_const.indicator (h7 ab)
   · exact measurable_const
 have heq : (B.indicator (fun p:ℝ × ℝ=>D34 K p.1 p.2))=fun p=>⨆ F:Finset (ℚ × ℚ),approx F p:=by
   classical
   ext p
   rcases p with ⟨α,s⟩
   by_cases hp : (α,s)∈B
   · rw [Set.indicator_of_mem hp]
     let T:Set ℝ:={t:ℝ | ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)∈K}
     have hlc : D34 K α s=(T.encard).toENNReal:=by
       simp [D34,D37,T]
     rw [hlc]
     apply le_antisymm
     · have h14 : ∀ S:Finset ℝ,(S:Set ℝ)⊆T →
           (S.card:ℝ≥0∞)≤⨆ F:Finset (ℚ × ℚ),approx F (α,s):=by
         intro S hST
         rcases S.eq_empty_or_nonempty with rfl | hSne
         · simp
         · let l:=S.min' hSne-1
           have hgt : ∀ x∈S.sort (·≤·),l < x:=by
             intro x hx
             have hxS : x∈S:=(Finset.mem_sort (r:=(·≤·))).mp hx
             linarith [S.min'_le x hxS]
           obtain ⟨F,h29,h30,_,h31,h32⟩ :=
             D38 (S.sort (·≤·)) l S.sortedLT_sort hgt
           have h17 : h4 F:=⟨h29,h30⟩
           have hle_approx : (S.card:ℝ≥0∞)≤approx F (α,s):=by
             rw [show approx F (α,s)=∑ ab∈F,(h6 ab).indicator (fun _=>(1:ℝ≥0∞)) (α,s) by
               simp [approx,h17,hp]]
             have h18 : ∀ ab∈F,(α,s)∈h6 ab:=by
               intro ab hab
               obtain ⟨x,h33,h34⟩:=h32 ab hab
               have hxT : x∈T:=hST ((Finset.mem_sort (r:=(·≤·))).mp h33)
               exact ⟨((α,s),x),⟨hp,h34,hxT⟩,rfl⟩
             have h20 : ∑ ab∈F,(h6 ab).indicator (fun _=>(1:ℝ≥0∞)) (α,s)=(F.card:ℝ≥0∞):=by
               rw [Finset.sum_congr rfl fun ab hab=>Set.indicator_of_mem (h18 ab hab) _]
               simp
             rw [h20,h31,Finset.length_sort]
           exact hle_approx.trans (le_iSup (fun G=>approx G (α,s)) F)
       by_cases hTf : T.Finite
       · have:=h14 hTf.toFinset (by simp)
         rwa [hTf.encard_eq_coe_toFinset_card,ENat.toENNReal_coe]
       · have hTinf : T.Infinite:=hTf
         rw [Set.encard_eq_top_iff.mpr hTinf,ENat.toENNReal_top,top_le_iff]
         refine ENNReal.eq_top_of_forall_nnreal_le fun r=>?_
         obtain ⟨m,hm⟩:=exists_nat_gt r
         obtain ⟨S,hST,h36⟩:=hTinf.exists_subset_card_eq m
         have h1:=h14 S hST
         rw [h36] at h1
         exact (lt_of_lt_of_le (by exact_mod_cast hm) h1).le
     · refine iSup_le fun F=>?_
       dsimp only [approx]
       split_ifs with hval
       · rw [Set.indicator_of_mem hp]
         let G:=F.filter (fun ab=>(α,s)∈h6 ab)
         have h21 : ∑ ab∈F,(h6 ab).indicator (fun _=>(1:ℝ≥0∞)) (α,s)=(G.card:ℝ≥0∞):=by
           simp only [G,Set.indicator_apply,Finset.sum_boole]
         rw [h21]
         have hex : ∀ ab∈G,∃ t:ℝ,t∈T∧t∈Icc (ab.1:ℝ) (ab.2:ℝ):=by
           intro ab hab
           have hpA : (α,s)∈h6 ab:=(Finset.mem_filter.mp hab).2
           rcases hpA with ⟨⟨_,t⟩,⟨_,hticc,htK⟩,rfl⟩
           exact ⟨t,htK,hticc⟩
         choose t htT htIcc using fun ab : {ab:ℚ × ℚ // ab∈G}=>hex ab.1 ab.2
         have h24 : Function.Injective t:=by
           intro a b heq
           by_contra hne
           have hne' : a.1≠b.1:=fun h=>hne (Subtype.ext h)
           have h26:=hval.2 (Finset.filter_subset _ _ a.2) (Finset.filter_subset _ _ b.2) hne'
           exact (Set.disjoint_left.mp h26) (htIcc a) (heq ▸ htIcc b)
         have h27 : (G.card:ℕ∞)≤T.encard:=by
           have h1 : (univ:Finset {ab:ℚ × ℚ // ab∈G}).card=G.card:=by simp
           rw [← h1]
           have h28 : (Finset.univ.image t:Set ℝ)⊆T:=by
             intro x hx
             rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a,_,rfl⟩
             exact htT a
           calc ((univ:Finset {ab:ℚ × ℚ // ab∈G}).card:ℕ∞)
               = ((Finset.univ.image t).card:ℕ∞):=by rw [Finset.card_image_of_injective _ h24]
             _=((Finset.univ.image t:Set ℝ).encard):=(Set.encard_coe_eq_coe_finsetCard _).symm
             _≤T.encard:=Set.encard_le_encard h28
         simpa [ENat.toENNReal_coe] using ENat.toENNReal_mono h27
       · exact zero_le
   · rw [Set.indicator_of_notMem hp]
     refine symm (ENNReal.iSup_eq_zero.mpr fun F=>?_)
     dsimp only [approx]
     split_ifs <;> simp [Set.indicator_of_notMem hp]
 rw [heq]
 exact Measurable.iSup h11
private lemma D40 (v:ℂ) :
   ∫ α in (0:ℝ)..π,|(v*exp (-((α:ℂ)*I))).re|=2*‖v‖:=by
 by_cases hv : v=0
 · subst hv; simp
 · have h0 : v=(‖v‖:ℂ)*exp ((v.arg:ℂ)*I) :=
     (Complex.norm_mul_exp_arg_mul_I v).symm
   have h1 : ∀ α:ℝ,|(v*exp (-((α:ℂ)*I))).re| =
       ‖v‖ * |cos (α-v.arg)|:=by
     intro α
     conv_lhs=>rw [h0,mul_assoc,← Complex.exp_add]
     have h2 : ((v.arg:ℂ)*I+-((α:ℂ)*I)) =
         (((v.arg-α:ℝ):ℂ)*I):=by push_cast; ring
     rw [h2,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
       Complex.exp_ofReal_mul_I_re,abs_mul,abs_of_nonneg (norm_nonneg v),
       ← Real.cos_neg (v.arg-α),neg_sub]
   simp_rw [h1,intervalIntegral.integral_const_mul]
   have hper : Function.Periodic (fun α:ℝ=>|cos (α-v.arg)|) π:=by
     intro α; dsimp only
     rw [show α+π-v.arg=(α-v.arg)+π by ring,Real.cos_add_pi,abs_neg]
   have h3:=hper.intervalIntegral_add_eq (0:ℝ) (v.arg-π/2)
   rw [zero_add] at h3
   rw [h3]
   have h4 : ∫ x in (v.arg-π/2)..(v.arg-π/2+π),|cos (x-v.arg)| =
       ∫ u in (-(π/2))..(π/2),|cos u|:=by
     have:=intervalIntegral.integral_comp_sub_right (fun u:ℝ=>|cos u|) v.arg
       (a:=v.arg-π/2) (b:=v.arg-π/2+π)
     simpa [sub_sub_cancel_left,show v.arg-π/2+π-v.arg=π/2 by ring] using this
   rw [h4]
   have h5 : ∫ u in (-(π/2))..(π/2),|cos u|=∫ u in (-(π/2))..(π/2),cos u:=by
     refine intervalIntegral.integral_congr fun u hu=>?_
     rw [uIcc_of_le (by linarith [Real.pi_pos])] at hu
     exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hu)
   rw [h5,integral_cos,Real.sin_pi_div_two,Real.sin_neg,Real.sin_pi_div_two]
   ring
private lemma D41 {a b R:ℝ} (hab : a≤b) (hR : 0≤R)
   {γ γ':ℝ→ℂ} (hinj : InjOn γ (Icc a b))
   (hderiv : ∀ t∈Icc a b,HasDerivAt γ (γ' t) t)
   (hcont' : ContinuousOn γ' (Icc a b))
   (hball : γ '' Icc a b⊆closedBall 0 R) :
   2*(μH[1] : Measure ℂ) (γ '' Icc a b) ≤
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-R) R,D34 (γ '' Ioo a b) α s:=by
 rw [D14 hab hinj hderiv hcont']
 rcases eq_or_lt_of_le hab with rfl | hlt
 · simp
 · have hcont : ContinuousOn γ (Icc a b):=fun t ht=>(hderiv t ht).continuousAt.continuousWithinAt
   rw [show (2:ℝ≥0∞)*ofReal (∫ t in a..b,‖γ' t‖)=ofReal (2 * ∫ t in a..b,‖γ' t‖) by
     rw [show (2:ℝ≥0∞)=ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]]
   refine D12 fun ε hε=>?_
   set η:=ε/(4*(b-a))
   have hη : 0 < η:=div_pos hε (by nlinarith)
   have h0 : UniformContinuousOn γ' (Icc a b):=isCompact_Icc.uniformContinuousOn_of_continuous hcont'
   rw [Metric.uniformContinuousOn_iff] at h0
   obtain ⟨δ,hδ_pos,hδ⟩:=h0 η hη
   obtain ⟨M,h40⟩:=exists_nat_gt ((b-a)/δ)
   rename_bvar z→z
   have hM_pos : 0 < M:=Nat.cast_pos.mp ((div_pos (sub_pos.mpr hlt) hδ_pos).trans h40)
   have h2 : (b-a)/(M:ℝ) < δ:=by
     rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]; linarith [(div_lt_iff₀ hδ_pos).mp h40]
   let gp:=D3 a b M
   let eα:ℝ→ℂ:=fun α=>exp (-((α:ℂ)*I))
   let dγ:ℕ→ℂ:=fun j=>γ (gp (j+1))-γ (gp j)
   have h3 : 2 * ∫ t in a..b,‖γ' t‖≤2 * ∑ j∈range M,‖dγ j‖+ε:=by
     have hint_norm : IntervalIntegrable (fun t=>‖γ' t‖) volume a b:=hcont'.norm.intervalIntegrable_of_Icc hab
     have h5 : ∀ j∈range M,IntervalIntegrable (fun t=>‖γ' t‖) volume (gp j) (gp (j+1)):=fun j hj =>
       hint_norm.mono_set (by
         rw [uIcc_of_le (D7 hab M (Nat.le_succ j)),uIcc_of_le hab]
         exact D8 hab hM_pos (Finset.mem_range.mp hj))
     have h6:=intervalIntegral.sum_integral_adjacent_intervals
       fun j hj=>h5 j (Finset.mem_range.mpr hj)
     simp only [gp,D4,D5 a b hM_pos] at h6
     have h7 : ∫ t in a..b,‖γ' t‖≤∑ j∈range M,‖dγ j‖+2*η*(b-a):=by
       rw [← h6]
       have h8 : ∀ j∈range M,
           ∫ t in (gp j)..(gp (j+1)),‖γ' t‖≤‖dγ j‖+2*η*((b-a)/(M:ℝ)):=fun j hj=>by
         have h9:=D8 hab hM_pos (Finset.mem_range.mp hj)
         set t₀:=gp j; set t₁:=gp (j+1)
         have hle:=D7 hab M (Nat.le_succ j)
         have h11:=D6 a b M j
         have h12 : t₀∈Icc a b:=h9 (left_mem_Icc.mpr hle)
         have h13 : ∫ t in t₀..t₁,‖γ' t‖≤(‖γ' t₀‖+η)*((b-a)/(M:ℝ)):=by
           have:=intervalIntegral.integral_mono_on hle (h5 j hj) intervalIntegrable_const
             fun t ht=>show ‖γ' t‖≤‖γ' t₀‖+η from by
               have hn:=hδ t (h9 ht) t₀ h12 (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2,h11])
               have:=norm_sub_norm_le (γ' t) (γ' t₀)
               linarith [show ‖γ' t-γ' t₀‖ < η from by simpa [dist_eq_norm] using hn]
           rwa [intervalIntegral.integral_const,h11,smul_eq_mul,mul_comm] at this
         rename_bvar z→z
         have h14 : ‖dγ j-((t₁-t₀:ℝ):ℂ)*γ' t₀‖≤η*((b-a)/(M:ℝ)):=by
           let g:ℝ→ℂ:=fun t=>γ t-(t:ℂ)*γ' t₀
           have h15 : ∀ t∈Icc t₀ t₁,HasDerivAt g (γ' t-γ' t₀) t:=fun t ht =>
             (hderiv t (h9 ht)).sub (by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (γ' t₀))
           have h16 : ∀ t∈Icc t₀ t₁,‖γ' t-γ' t₀‖≤η:=fun t ht =>
             (by simpa [dist_eq_norm] using hδ t (h9 ht) t₀ h12 (by
               rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2,h11]) : ‖γ' t-γ' t₀‖ < η).le
           have hc:=(convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
             (fun t ht=>(h15 t ht).hasDerivWithinAt) h16 (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
           rw [show g t₁-g t₀=dγ j-((t₁-t₀:ℝ):ℂ)*γ' t₀ by simp only [g,dγ,Complex.ofReal_sub]; ring,
             Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle),h11] at hc
           rwa [h11]
         have h17:=norm_sub_norm_le (((t₁-t₀:ℝ):ℂ)*γ' t₀) (dγ j)
         rw [norm_sub_rev (((t₁-t₀:ℝ):ℂ)*γ' t₀) (dγ j)] at h17
         have h18 : ‖((t₁-t₀:ℝ):ℂ)*γ' t₀‖=((b-a)/(M:ℝ))*‖γ' t₀‖:=by
           rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle),h11]
         rw [h18] at h17
         nlinarith
       calc ∑ j∈range M,∫ t in (gp j)..(gp (j+1)),‖γ' t‖
           ≤ ∑ j∈range M,(‖dγ j‖+2*η*((b-a)/(M:ℝ))):=Finset.sum_le_sum h8
         _=(∑ j∈range M,‖dγ j‖)+(M:ℝ)*(2*η*((b-a)/(M:ℝ))):=by
             rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
         _=_:=by congr 1; have hM0 : (M:ℝ)≠0:=Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp
     have h4 : 4*η*(b-a)=ε:=by have h20 : b-a≠0:=(sub_pos.mpr hlt).ne'; dsimp [η]; field_simp
     linarith
   rename_bvar z→z
   have h21 : ∀ α s:ℝ,
       ∑ j∈range M,
         (Ioo (min ((γ (gp j)*eα α).re) ((γ (gp (j+1))*eα α).re))
           (max ((γ (gp j)*eα α).re) ((γ (gp (j+1))*eα α).re))).indicator (fun _=>(1:ℝ≥0∞)) s ≤
         D34 (γ '' Ioo a b) α s:=by
     intro α s
     let s_α:ℝ→ℝ:=fun t=>(γ t*eα α).re
     let J:=(range M).filter fun j=>s∈Ioo (min (s_α (gp j)) (s_α (gp (j+1)))) (max (s_α (gp j)) (s_α (gp (j+1))))
     have h22 : ∑ j∈range M,
         (Ioo (min (s_α (gp j)) (s_α (gp (j+1)))) (max (s_α (gp j)) (s_α (gp (j+1))))).indicator (fun _=>(1:ℝ≥0∞)) s =
         (J.card:ℝ≥0∞):=by
       rw [Finset.card_filter,Nat.cast_sum]
       refine Finset.sum_congr rfl fun j _=>?_
       by_cases h : s∈Ioo (min (s_α (gp j)) (s_α (gp (j+1)))) (max (s_α (gp j)) (s_α (gp (j+1))))
       · simp [Set.indicator_of_mem h,h]
       · simp [Set.indicator_of_notMem h,h]
     rw [h22]
     have h23 : ∀ j∈J,∃ u:ℝ,u∈Ioo (gp j) (gp (j+1))∧s_α u=s:=fun j hj=>by
       have h24 : j < M:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
       have h25:=(Finset.mem_filter.mp hj).2
       have hle:=D7 hab M (Nat.le_succ j)
       have h26 : ContinuousOn s_α (Icc (gp j) (gp (j+1))) :=
         Complex.continuous_re.comp_continuousOn ((hcont.mono (D8 hab hM_pos h24)).mul continuousOn_const)
       rcases le_total (s_α (gp j)) (s_α (gp (j+1))) with hle_s | hge_s
       · rw [min_eq_left hle_s,max_eq_right hle_s] at h25; exact intermediate_value_Ioo hle h26 h25
       · rw [min_eq_right hge_s,max_eq_left hge_s] at h25; exact intermediate_value_Ioo' hle h26 h25
     choose u hu_oo hu_s using fun j : {j:ℕ // j∈J}=>h23 j.1 j.2
     rename_bvar z→z
     have h27 : Function.Injective (fun j : {j:ℕ // j∈J}=>γ (u j)):=fun j₁ j₂ heq=>by
       by_contra hne
       have h28 : j₁.1 < M:=Finset.mem_range.mp (Finset.mem_filter.mp j₁.2).1
       have h29 : j₂.1 < M:=Finset.mem_range.mp (Finset.mem_filter.mp j₂.2).1
       have h30:=hinj (D8 hab hM_pos h28 (Ioo_subset_Icc_self (hu_oo j₁)))
         (D8 hab hM_pos h29 (Ioo_subset_Icc_self (hu_oo j₂))) heq
       rcases lt_or_gt_of_ne (fun h=>hne (Subtype.ext h)) with hlt_j | hgt_j
       · have:=D7 hab M (show j₁.1+1≤j₂.1 by omega); linarith [(hu_oo j₁).2,(hu_oo j₂).1]
       · have:=D7 hab M (show j₂.1+1≤j₁.1 by omega); linarith [(hu_oo j₂).2,(hu_oo j₁).1]
     have h31 : (J.card:ℕ∞)≤(γ '' Ioo a b∩D33 α s).encard:=by
       rw [← show (univ:Finset {j:ℕ // j∈J}).card=J.card by simp]
       have h32 : (Finset.univ.image (fun j=>γ (u j)):Set ℂ)⊆γ '' Ioo a b∩D33 α s:=by
         intro z hz; rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j,_,rfl⟩
         have h24 : j.1 < M:=Finset.mem_range.mp (Finset.mem_filter.mp j.2).1
         have h33 : Ioo (gp j.1) (gp (j.1+1))⊆Ioo a b:=fun t ht =>
           ⟨lt_of_le_of_lt ((D4 a b M).symm.trans_le (D7 hab M (Nat.zero_le j.1))) ht.1,
            lt_of_lt_of_le ht.2 ((D7 hab M (by omega : j.1+1≤M)).trans_eq (D5 a b hM_pos))⟩
         exact ⟨⟨u j,h33 (hu_oo j),rfl⟩,hu_s j⟩
       calc ((univ:Finset {j:ℕ // j∈J}).card:ℕ∞)
           = ((Finset.univ.image (fun j=>γ (u j))).card:ℕ∞):=by rw [Finset.card_image_of_injective _ h27]
         _=((Finset.univ.image (fun j=>γ (u j)):Set ℂ).encard):=(Set.encard_coe_eq_coe_finsetCard _).symm
         _≤(γ '' Ioo a b∩D33 α s).encard:=Set.encard_le_encard h32
     simpa [D34,ENat.toENNReal_coe] using ENat.toENNReal_mono h31
   have h34 : ∀ α:ℝ,
       ∑ j∈range M,ofReal |(dγ j*eα α).re| ≤
         ∫⁻ s in Icc (-R) R,D34 (γ '' Ioo a b) α s:=fun α=>by
     let s_α:ℝ→ℝ:=fun t=>(γ t*eα α).re
     have h35 : ∀ j∈range M,ofReal |s_α (gp (j+1))-s_α (gp j)| =
         ∫⁻ s in Icc (-R) R,(Ioo (min (s_α (gp j)) (s_α (gp (j+1)))) (max (s_α (gp j)) (s_α (gp (j+1))))).indicator (fun _=>(1:ℝ≥0∞)) s:=by
       intro j hj
       have h9:=D8 hab hM_pos (Finset.mem_range.mp hj)
       have hle:=D7 hab M (Nat.le_succ j)
       have hbd : ∀ t∈Icc a b,s_α t∈Icc (-R) R:=fun t ht=>abs_le.mp <| by
         have h37:=hball ⟨t,ht,rfl⟩; rw [mem_closedBall,dist_zero_right] at h37
         calc |s_α t|≤‖γ t*eα α‖:=Complex.abs_re_le_norm _
           _=‖γ t‖:=by rw [norm_mul,show eα α=exp (((-α:ℝ):ℂ)*I) by dsimp [eα]; push_cast; ring,Complex.norm_exp_ofReal_mul_I,mul_one]
           _≤R:=h37
       have h33 : Ioo (min (s_α (gp j)) (s_α (gp (j+1)))) (max (s_α (gp j)) (s_α (gp (j+1))))⊆Icc (-R) R:=fun s hs=>by
         have h1:=hbd _ (h9 (left_mem_Icc.mpr hle))
         have h1':=hbd _ (h9 (right_mem_Icc.mpr hle))
         exact ⟨(le_min h1.1 h1'.1).trans hs.1.le,hs.2.le.trans (max_le h1.2 h1'.2)⟩
       rw [setLIntegral_indicator measurableSet_Ioo,setLIntegral_one,
         Set.inter_eq_left.mpr h33,Real.volume_Ioo,max_sub_min_eq_abs]
     have h22 : ∑ j∈range M,ofReal |(dγ j*eα α).re| =
         ∫⁻ s in Icc (-R) R,∑ j∈range M,
           (Ioo (min (s_α (gp j)) (s_α (gp (j+1)))) (max (s_α (gp j)) (s_α (gp (j+1))))).indicator (fun _=>(1:ℝ≥0∞)) s:=by
       rw [lintegral_finset_sum _ fun j _=>measurable_const.indicator measurableSet_Ioo]
       refine Finset.sum_congr rfl fun j hj=>?_
       rw [show (dγ j*eα α).re=s_α (gp (j+1))-s_α (gp j) by simp [s_α,dγ,sub_mul,Complex.sub_re],h35 j hj]
     rw [h22]; exact setLIntegral_mono' measurableSet_Icc fun s _=>h21 α s
   have h38 : ofReal (2 * ∑ j∈range M,‖dγ j‖) ≤
       ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-R) R,D34 (γ '' Ioo a b) α s:=by
     have h39 : ∀ j∈range M,
         ofReal (2*‖dγ j‖)=∫⁻ α in Icc (0:ℝ) π,ofReal |(dγ j*eα α).re|:=fun j _=>by
       have hcont_e : Continuous (fun α:ℝ=>|(dγ j*eα α).re|):=by
         simp only [eα]; fun_prop
       have hint_v:=hcont_e.intervalIntegrable (μ:=volume) (0:ℝ) π
       rw [← D40 (dγ j),intervalIntegral.integral_of_le Real.pi_pos.le,
         ofReal_integral_eq_lintegral_ofReal hint_v.1 (ae_of_all _ fun _=>abs_nonneg _),
         MeasureTheory.restrict_Ioc_eq_restrict_Icc]
     calc ofReal (2 * ∑ j∈range M,‖dγ j‖)
         = ∑ j∈range M,ofReal (2*‖dγ j‖):=by rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun _ _=>by positivity]
       _=∑ j∈range M,∫⁻ α in Icc (0:ℝ) π,ofReal |(dγ j*eα α).re|:=Finset.sum_congr rfl h39
       _=∫⁻ α in Icc (0:ℝ) π,∑ j∈range M,ofReal |(dγ j*eα α).re|:=by
           rw [lintegral_finset_sum]; intro j _
           exact (by simp only [eα]; fun_prop : Continuous fun α:ℝ=>|(dγ j*eα α).re|).measurable.ennreal_ofReal
       _≤∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-R) R,D34 (γ '' Ioo a b) α s :=
           setLIntegral_mono' measurableSet_Icc fun α _=>h34 α
   calc ofReal (2 * ∫ t in a..b,‖γ' t‖)
       ≤ ofReal (2 * ∑ j∈range M,‖γ (D3 a b M (j+1))-γ (D3 a b M j)‖+ε) :=
         ENNReal.ofReal_le_ofReal h3
     _=ofReal (2 * ∑ j∈range M,‖γ (D3 a b M (j+1))-γ (D3 a b M j)‖) +
           ofReal ε :=
         ENNReal.ofReal_add (by positivity) hε.le
     _≤(∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-R) R,D34 (γ '' Ioo a b) α s)+ofReal ε :=
         add_le_add h38 le_rfl
private lemma D42: InjOn (fun θ:ℝ=>exp ((θ:ℂ)*I))
   (Ioo (0:ℝ) (2*π)):=by
 intro θ₁ h₁ θ₂ h₂ heq
 rw [Complex.exp_eq_exp_iff_exists_int] at heq
 rcases heq with ⟨k,hk⟩
 have h0 : θ₁=θ₂+(k:ℝ)*(2*π):=by
   simpa using congrArg Complex.im hk
 have h2 : k=0:=by
   by_contra hne
   rcases lt_or_gt_of_ne hne with hneg | hpos
   · have : (k:ℝ)≤-1:=by exact_mod_cast (by omega : k≤-1)
     nlinarith [h₁.1,h₂.2,Real.pi_pos]
   · have : (1:ℝ)≤k:=by exact_mod_cast (by omega : 1≤k)
     nlinarith [h₁.2,h₂.1,Real.pi_pos]
 rw [h2,Int.cast_zero,zero_mul,add_zero] at h0
 exact h0
private lemma D43 :
   ∀ (L:List ℝ) (t:ℝ),L.SortedLT→∀ h0 : 0 < L.length,
     L[0] < t→t < L[L.length-1]'(Nat.sub_lt h0 one_pos)→t∉L →
     ∃ i:Fin (L.length-1),L[i.1] < t∧t < L[i.1+1]:=by
 intro L
 induction L with
 | nil=>intro _ _ h0; simp at h0
 | cons a rest ih =>
   intro t h2 h0 ha hb h3
   cases rest with
   | nil=>simp at ha hb; linarith
   | cons b rest' =>
     have h1 : t≠b:=fun h=>h3 (by simp [h])
     rcases lt_or_gt_of_ne h1 with hlt | hgt
     · exact ⟨⟨0,by simp⟩,by simpa using ha,by simpa using hlt⟩
     · have hsort' : (b :: rest').SortedLT:=(D32 h2)
       have hnot' : t∉b :: rest':=fun h=>h3 (List.mem_cons_of_mem a h)
       have hb' : t < (b :: rest')[(b :: rest').length-1]'(by simp):=by
         simpa using hb
       obtain ⟨j,h4,h5⟩:=ih t hsort' (by simp) (by simpa using hgt) hb' hnot'
       exact ⟨⟨j.1+1,by simp⟩,h4,h5⟩
private lemma D44 {n:ℕ} (hn : 1≤n) {p:ℂ[X]}
   (hm : p.Monic) (hd : p.natDegree=n) (θ₀:ℝ)
   (hreg : ∀ c:ℂ,p.derivative.IsRoot c→p.eval c≠exp ((θ₀:ℂ)*I)) :
   ∃ (δ:ℝ) (g:Fin n→ℝ→ℂ),0 < δ ∧
     (∀ m,ContinuousOn (g m) (ball θ₀ δ)) ∧
     (∀ m,∀ t∈ball θ₀ δ,p.eval (g m t)=exp ((t:ℂ)*I)) ∧
     (∀ m,∀ t∈ball θ₀ δ,p.derivative.eval (g m t)≠0) ∧
     (∀ m,∀ t∈ball θ₀ δ,
       HasDerivAt (g m) (I * exp ((t:ℂ)*I)/p.derivative.eval (g m t)) t) ∧
     (∀ t∈ball θ₀ δ,Function.Injective (fun m=>g m t)) ∧
     (∀ t∈ball θ₀ δ,∀ z:ℂ,p.eval z=exp ((t:ℂ)*I) →
       ∃ m:Fin n,z=g m t):=by
 set w₀:=exp ((θ₀:ℂ)*I)
 let q₀:=p-C w₀
 have h0 : q₀.natDegree=n:=by rw [Polynomial.natDegree_sub_C,hd]
 have hq0_monic : q₀.Monic :=
   hm.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
     rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast hn
 have h2 : q₀.roots.card=n:=by rw [IsAlgClosed.card_roots_eq_natDegree,h0]
 have h3 : q₀.roots.Nodup:=by
   rw [Multiset.nodup_iff_count_le_one]
   intro ζ
   by_cases h4 : ζ∈q₀.roots
   · have h5 : p.eval ζ=w₀:=by
       simpa [q₀,sub_eq_zero] using (Polynomial.mem_roots hq0_monic.ne_zero).mp h4
     have h6 : p.derivative.eval ζ≠0:=fun hd0=>hreg ζ hd0 h5
     have h7 : q₀.derivative=p.derivative:=by simp [q₀]
     have h8 : q₀.rootMultiplicity ζ=1:=by
       have h9 : 1≤q₀.rootMultiplicity ζ :=
         Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hq0_monic.ne_zero).mpr
           ((Polynomial.mem_roots hq0_monic.ne_zero).mp h4))
       have hd0 : q₀.derivative.rootMultiplicity ζ=0 :=
         Polynomial.rootMultiplicity_eq_zero (by simpa [h7,IsRoot] using h6)
       have h11:=Polynomial.derivative_rootMultiplicity_of_root ((Polynomial.mem_roots hq0_monic.ne_zero).mp h4)
       omega
     rw [Polynomial.count_roots,h8]
   · rw [Multiset.count_eq_zero.mpr h4]; exact Nat.zero_le 1
 rename_bvar z→z
 have h12 : q₀.roots.toFinset.card=n:=by
   rw [Multiset.toFinset_card_of_nodup h3,h2]
 let zEquiv:Fin n ≃ q₀.roots.toFinset:=(Fintype.equivFinOfCardEq (by simpa using h12)).symm
 let z:Fin n→ℂ:=fun m=>(zEquiv m).1
 have h13 : Function.Injective z:=fun i j hij=>zEquiv.injective (Subtype.ext hij)
 have h14 : ∀ m,p.eval (z m)=w₀:=fun m=>by
   have:=(Polynomial.mem_roots hq0_monic.ne_zero).mp (Multiset.mem_toFinset.mp (zEquiv m).2)
   simpa [q₀,sub_eq_zero] using this
 have h15 : ∀ m,p.derivative.eval (z m)≠0:=fun m hd0=>hreg (z m) hd0 (h14 m)
 rename_bvar z→z
 have h16 : ∃ r:ℝ,0 < r∧∀ i j:Fin n,i≠j→2*r≤dist (z i) (z j):=by
   let pairs:=(Finset.univ ×ˢ Finset.univ).filter (fun pr:Fin n × Fin n=>pr.1≠pr.2)
   by_cases hpe : pairs.Nonempty
   · let h18:=pairs.inf' hpe fun pr=>dist (z pr.1) (z pr.2)
     have h19 : 0 < h18:=by
       rw [Finset.lt_inf'_iff]; intro pr hp
       exact dist_pos.mpr fun h=>(Finset.mem_filter.mp hp).2 (h13 h)
     refine ⟨h18/2,half_pos h19,fun i j hij=>?_⟩
     have hmem : (i,j)∈pairs:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,hij⟩
     have:=Finset.inf'_le (fun pr:Fin n × Fin n=>dist (z pr.1) (z pr.2)) hmem
     linarith
   · refine ⟨1,one_pos,fun i j hij=>?_⟩
     exfalso; exact hpe ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,hij⟩⟩
 obtain ⟨r,h40,h41⟩:=h16
 have hpoly_cd : ContDiff ℂ ⊤ (fun ζ:ℂ=>p.eval ζ):=by
   simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜:=ℂ) p ⊤
 have h22 : ∀ m:Fin n,∃ (V:Set ℂ) (φ:ℂ→ℂ),
     IsOpen V∧w₀∈V ∧
     (∀ w∈V,ContDiffAt ℂ 1 φ w) ∧
     (∀ w∈V,φ w∈ball (z m) r) ∧
     (∀ w∈V,p.eval (φ w)=w) ∧
     (∀ w∈V,p.derivative.eval (φ w)≠0):=by
   intro m
   have hcd : ContDiffAt ℂ 1 (fun ζ:ℂ=>p.eval ζ) (z m):=(hpoly_cd.of_le le_top).contDiffAt
   have hf':=((p.hasStrictDerivAt (z m)).hasStrictFDerivAt_equiv (h15 m)).hasFDerivAt
   have h23 : (1 : WithTop ℕ∞)≠0:=by simp
   let e:=hcd.toOpenPartialHomeomorph (fun ζ=>p.eval ζ) hf' h23
   have h24 : w₀∈e.target:=by
     rw [← h14 m]; exact hcd.image_mem_toOpenPartialHomeomorph_target hf' h23
   rename_bvar z→z
   have hsymm_cd : ContDiffAt ℂ 1 e.symm w₀:=by
     rw [← h14 m]; exact hcd.to_localInverse hf' h23
   have h25 : e.symm w₀=z m:=by
     rw [← h14 m]; exact hcd.localInverse_apply_image hf' h23
   have hev_cd : ∀ᶠ w in 𝓝 w₀,ContDiffAt ℂ 1 e.symm w:=hsymm_cd.eventually (by simp)
   have hev_tgt : ∀ᶠ w in 𝓝 w₀,w∈e.target:=e.open_target.mem_nhds h24
   have hev_ball : ∀ᶠ w in 𝓝 w₀,e.symm w∈ball (z m) r :=
     hsymm_cd.continuousAt.preimage_mem_nhds
       (isOpen_ball.mem_nhds (by rw [h25]; exact Metric.mem_ball_self h40))
   have h26 : ∀ᶠ w in 𝓝 w₀,p.derivative.eval (e.symm w)≠0 :=
     (p.derivative.continuous.continuousAt.comp hsymm_cd.continuousAt).eventually_ne
       (by show p.derivative.eval (e.symm w₀)≠0; rw [h25]; exact h15 m)
   rename_bvar z→z
   obtain ⟨V,h42,h43,h27⟩:=mem_nhds_iff.mp (hev_cd.and (hev_tgt.and (hev_ball.and h26)))
   exact ⟨V,e.symm,h43,h27,
     fun w hw=>(h42 hw).1,
     fun w hw=>(h42 hw).2.2.1,
     fun w hw=>e.right_inv (h42 hw).2.1,
     fun w hw=>(h42 hw).2.2.2⟩
 choose V_m φ_m h43 h27 hφ_cd hφ_ball hφ_ev hφ_dne using h22
 let V:Set ℂ:=⋂ m:Fin n,V_m m
 rename_bvar z→z
 have hV_op : IsOpen V:=isOpen_iInter_of_finite h43
 have hw₀_V' : w₀∈V:=mem_iInter.mpr h27
 have hcont_exp : Continuous (fun t:ℝ=>exp ((t:ℂ)*I)) :=
   (Complex.continuous_ofReal.mul continuous_const).cexp
 obtain ⟨δ,hδ_pos,h44⟩:=Metric.isOpen_iff.mp (hV_op.preimage hcont_exp) θ₀ hw₀_V'
 let g:Fin n→ℝ→ℂ:=fun m t=>φ_m m (exp ((t:ℂ)*I))
 refine ⟨δ,g,hδ_pos,?_,?_,?_,?_,?_,?_⟩
 · intro m t ht
   have hw:=mem_iInter.mp (h44 ht) m
   exact (ContinuousAt.comp (f:=fun t:ℝ=>exp ((t:ℂ)*I)) (hφ_cd m _ hw).continuousAt hcont_exp.continuousAt).continuousWithinAt
 · intro m t ht
   exact hφ_ev m _ (mem_iInter.mp (h44 ht) m)
 · intro m t ht
   exact hφ_dne m _ (mem_iInter.mp (h44 ht) m)
 · intro m t ht
   have h28 : V∈𝓝 (exp ((t:ℂ)*I)):=hV_op.mem_nhds (h44 ht)
   have hcd_w:=hφ_cd m _ (mem_iInter.mp (h44 ht) m)
   have hdiff_φ : DifferentiableAt ℂ (φ_m m) (exp ((t:ℂ)*I)) :=
     hcd_w.differentiableAt (by simp)
   have hcomp : HasDerivAt (fun w=>p.eval (φ_m m w))
       (p.derivative.eval (g m t)*deriv (φ_m m) (exp ((t:ℂ)*I)))
       (exp ((t:ℂ)*I)) :=
     (p.hasDerivAt (φ_m m (exp ((t:ℂ)*I)))).comp (exp ((t:ℂ)*I)) hdiff_φ.hasDerivAt
   have h29 : (fun w=>p.eval (φ_m m w)) =ᶠ[𝓝 (exp ((t:ℂ)*I))] id:=by
     filter_upwards [h28] with w hw
     exact hφ_ev m w (mem_iInter.mp hw m)
   rename_bvar z→z
   have hid:=(hasDerivAt_id (exp ((t:ℂ)*I))).congr_of_eventuallyEq h29
   have h31:=hcomp.unique hid
   have hderiv_φ : HasDerivAt (φ_m m) ((p.derivative.eval (g m t))⁻¹) (exp ((t:ℂ)*I)):=by
     rw [← eq_inv_of_mul_eq_one_right h31]; exact hdiff_φ.hasDerivAt
   have h32 : HasDerivAt (fun s:ℝ=>exp ((s:ℂ)*I))
       (I * exp ((t:ℂ)*I)) t:=by
     have h1 : HasDerivAt (fun s:ℝ=>(s:ℂ)*I) I t:=by
       simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const I
     exact h1.cexp.congr_deriv (by ring)
   exact (hderiv_φ.comp t h32).congr_deriv (by ring)
 · intro t ht i j hij
   by_contra hne
   have hi:=mem_ball.mp (hφ_ball i _ (mem_iInter.mp (h44 ht) i))
   have hj:=mem_ball.mp (hφ_ball j _ (mem_iInter.mp (h44 ht) j))
   have h33:=dist_triangle (z i) (g i t) (z j)
   rw [dist_comm (z i) (g i t)] at h33
   dsimp only [g] at hij h33
   rw [hij] at hi h33
   linarith [h41 i j hne]
 · intro t ht ζ hζ
   have h34 : Function.Injective (fun m=>g m t):=by
     intro i j hij
     by_contra hne
     have hi:=mem_ball.mp (hφ_ball i _ (mem_iInter.mp (h44 ht) i))
     have hj:=mem_ball.mp (hφ_ball j _ (mem_iInter.mp (h44 ht) j))
     have h33:=dist_triangle (z i) (g i t) (z j)
     rw [dist_comm (z i) (g i t)] at h33
     dsimp only [g] at hij h33
     rw [hij] at hi h33
     linarith [h41 i j hne]
   let qt:=p-C (exp ((t:ℂ)*I))
   have h35 : qt.natDegree=n:=by rw [Polynomial.natDegree_sub_C,hd]
   have hqt_monic : qt.Monic :=
     hm.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
       rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast hn
   have h36 : qt.roots.card=n:=by rw [IsAlgClosed.card_roots_eq_natDegree,h35]
   rename_bvar z→z
   let h37 : Multiset ℂ:=univ.val.map (fun m=>g m t)
   have h38 : h37≤qt.roots:=by
     rw [Multiset.le_iff_subset (Multiset.Nodup.map h34 univ.nodup)]
     intro ξ hξ
     rcases Multiset.mem_map.mp hξ with ⟨m,_,rfl⟩
     exact (Polynomial.mem_roots hqt_monic.ne_zero).mpr (by
       simp [qt,g,hφ_ev m _ (mem_iInter.mp (h44 ht) m)])
   have h39 : qt.roots=h37 :=
     (Multiset.eq_of_le_of_card_le h38 (by simp [h37,h36])).symm
   have h4 : ζ∈h37:=by
     rw [← h39]
     exact (Polynomial.mem_roots hqt_monic.ne_zero).mpr (by simp [qt,hζ])
   rcases Multiset.mem_map.mp h4 with ⟨m,_,rfl⟩
   exact ⟨m,rfl⟩
private lemma D45 {α : Type*} {S:ℕ→Set α} (hS : Monotone S) :
   (⋃ m,S m).encard=⨆ m,(S m).encard:=by
 apply le_antisymm
 · have h0 : ∀ T:Finset α,(T:Set α)⊆⋃ m,S m →
       (T.card:ℕ∞)≤⨆ m,(S m).encard:=by
     intro T hT
     have h1 : ∀ x : α,x∈T→∃ m,x∈S m:=fun x hx=>mem_iUnion.mp (hT hx)
     choose m_of hm_of using fun x:{x : α // x∈T}=>h1 x.1 x.2
     let M:=T.attach.sup m_of
     have h2 : (T:Set α)⊆S M:=fun x hx =>
       hS (Finset.le_sup (f:=m_of) (Finset.mem_attach T ⟨x,hx⟩)) (hm_of ⟨x,hx⟩)
     rw [← Set.encard_coe_eq_coe_finsetCard T]
     exact (Set.encard_mono h2).trans (le_iSup (fun m=>(S m).encard) M)
   by_cases hU : (⋃ m,S m).Finite
   · have:=h0 hU.toFinset (by simp)
     rwa [← Set.encard_coe_eq_coe_finsetCard,hU.coe_toFinset] at this
   · have hU_inf : (⋃ m,S m).Infinite:=hU
     by_cases h3 : (⨆ m,(S m).encard)=⊤
     · rw [h3]; exact le_top
     · obtain ⟨C,hC⟩:=WithTop.ne_top_iff_exists.mp h3
       obtain ⟨T,h5,h6⟩:=hU_inf.exists_subset_card_eq (C+1)
       have h4:=h0 T h5
       rw [h6,← hC] at h4
       exfalso
       exact Nat.not_succ_le_self C (by first | exact ENat.coe_le_coe.mp h4 | exact WithTop.coe_le_coe.mp h4 | simpa using h4)
 · exact iSup_le fun m=>Set.encard_mono (Set.subset_iUnion S m)
private lemma D46 {a b R:ℝ} (hab : a < b) (hR : 0≤R)
   {γ:ℝ→ℂ} (hcont : ContinuousOn γ (Icc a b)) :
   Measurable ((Icc (0:ℝ) π ×ˢ Icc (-R) R).indicator (fun p:ℝ × ℝ=>D34 (γ '' Ioo a b) p.1 p.2)):=by
 let B:Set (ℝ × ℝ):=Icc (0:ℝ) π ×ˢ Icc (-R) R
 let a_m:ℕ→ℝ:=fun m=>a+(b-a)/((m:ℝ)+3)
 let b_m:ℕ→ℝ:=fun m=>b-(b-a)/((m:ℝ)+3)
 have h0 : ∀ m:ℕ,Icc (a_m m) (b_m m)⊆Ioo a b:=fun m t ht=>by
   have h4 : 0 < (b-a)/((m:ℝ)+3):=div_pos (sub_pos.mpr hab) (by positivity)
   exact ⟨by dsimp [a_m] at ht; linarith [ht.1],by dsimp [b_m] at ht; linarith [ht.2]⟩
 have h5 : Monotone (fun m:ℕ=>γ '' Icc (a_m m) (b_m m)):=by
   intro m₁ m₂ hm
   refine Set.image_mono (Icc_subset_Icc ?_ ?_)
   · dsimp [a_m]
     have h6 : (b-a)/((m₂:ℝ)+3)≤(b-a)/((m₁:ℝ)+3) :=
       div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) (by exact_mod_cast (by omega : m₁+3≤ m₂+3))
     linarith
   · dsimp [b_m]
     have h6 : (b-a)/((m₂:ℝ)+3)≤(b-a)/((m₁:ℝ)+3) :=
       div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) (by exact_mod_cast (by omega : m₁+3≤ m₂+3))
     linarith
 have h7 : (⋃ m:ℕ,γ '' Icc (a_m m) (b_m m))=γ '' Ioo a b:=by
   ext z
   constructor
   · rintro ⟨_,⟨m,rfl⟩,⟨t,ht,rfl⟩⟩
     exact ⟨t,h0 m ht,rfl⟩
   · rintro ⟨t,ht,rfl⟩
     have h8 : 0 < min (t-a) (b-t):=lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
     obtain ⟨m,hm⟩:=exists_nat_gt ((b-a)/min (t-a) (b-t))
     have h9 : (b-a)/((m:ℝ)+3) < t-a:=by
       rw [div_lt_iff₀ (by positivity)]
       have:=(div_lt_iff₀ h8).mp hm
       nlinarith [min_le_left (t-a) (b-t),sub_pos.mpr hab]
     have h10 : (b-a)/((m:ℝ)+3) < b-t:=by
       rw [div_lt_iff₀ (by positivity)]
       have:=(div_lt_iff₀ h8).mp hm
       nlinarith [min_le_right (t-a) (b-t),sub_pos.mpr hab]
     exact mem_iUnion.mpr ⟨m,t,⟨by dsimp [a_m]; linarith,by dsimp [b_m]; linarith⟩,rfl⟩
 rename_bvar z→z
 have h11 : ∀ α s:ℝ,D34 (γ '' Ioo a b) α s =
     ⨆ m:ℕ,D34 (γ '' Icc (a_m m) (b_m m)) α s:=by
   intro α s
   have h12 : Monotone (fun m:ℕ=>(γ '' Icc (a_m m) (b_m m))∩D33 α s) :=
     fun _ _ hm=>Set.inter_subset_inter_left _ (h5 hm)
   have hU : (γ '' Ioo a b)∩D33 α s=⋃ m:ℕ,(γ '' Icc (a_m m) (b_m m))∩D33 α s:=by
     rw [← h7,Set.iUnion_inter]
   dsimp [D34]
   rw [hU,D45 h12]
   exact ENat.toENNReal_iSup _
 have heq : (B.indicator (fun p:ℝ × ℝ=>D34 (γ '' Ioo a b) p.1 p.2)) =
     fun p=>⨆ m:ℕ,B.indicator (fun q:ℝ × ℝ=>D34 (γ '' Icc (a_m m) (b_m m)) q.1 q.2) p:=by
   ext p
   by_cases hp : p∈B
   · simp [Set.indicator_of_mem hp,h11 p.1 p.2]
   · simp [Set.indicator_of_notMem hp,ciSup_const]
 rw [heq]
 refine Measurable.iSup fun m=>?_
 have h17 : IsCompact (γ '' Icc (a_m m) (b_m m)) :=
   isCompact_Icc.image_of_continuousOn (hcont.mono (fun _ ht=>Ioo_subset_Icc_self (h0 m ht)))
 exact D39 h17 hR
set_option maxHeartbeats 1600000 in
private lemma D47 {n:ℕ} (hn : 2≤n) {p:ℂ[X]}
   (hm : p.Monic) (hd : p.natDegree=n) (hc0 : p.eval 0≠0) {δ Λ:ℝ} (hδ : 0 < δ) (hΛ : 0 < Λ) :
   let Γ:Set ℂ:={u∈closedBall 0 Λ | ‖p.eval ((δ:ℂ)*u)‖=1}
   2*(μH[1] : Measure ℂ) Γ ≤
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s:=by
 intro Γ
 have h3 : p.derivative≠0:=by
   intro h0
   have hc:=congrArg (fun f:ℂ[X]=>f.coeff (n-1)) h0
   simp only [coeff_derivative,coeff_zero] at hc
   have h1 : n-1+1=n:=by omega
   rw [h1,← hd,hm.coeff_natDegree,one_mul] at hc
   have h4 : ((n-1:ℕ):ℂ)+1=(n:ℂ):=by exact_mod_cast h1
   rw [hd,h4] at hc
   exact (Nat.cast_ne_zero.mpr (by omega) : (n:ℂ)≠0) hc
 let h5:ℂ→ℝ:=fun w=>if 0≤w.arg then w.arg else w.arg+2*π
 have h6 : ∀ w:ℂ,h5 w∈Icc (0:ℝ) (2*π):=fun w=>by
   have ha:=w.arg_mem_Ioc
   dsimp [h5]
   split_ifs with h
   · exact ⟨h,ha.2.trans (by linarith [Real.pi_pos])⟩
   · exact ⟨by linarith [ha.1,Real.pi_pos],by linarith [Real.pi_pos]⟩
 have h7 : ∀ t∈Ioo (0:ℝ) (2*π),h5 (exp ((t:ℂ)*I))=t:=by
   intro t ht
   dsimp [h5]
   rcases le_or_gt t π with hle | hgt
   · have ha : (exp ((t:ℂ)*I)).arg=t:=by
       rw [Complex.exp_mul_I]
       exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [ht.1,Real.pi_pos],hle⟩
     rw [ha,if_pos ht.1.le]
   · have h8 : exp ((t:ℂ)*I)=exp (((t-2*π:ℝ):ℂ)*I):=by
       rw [show ((t-2*π:ℝ):ℂ)*I=(t:ℂ)*I - 2*π*I by push_cast; ring,
         Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
     have ha : (exp ((t:ℂ)*I)).arg=t-2*π:=by
       rw [h8,Complex.exp_mul_I]
       exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩
     rw [ha,if_neg (by linarith [ht.2,Real.pi_pos])]
     ring
 let badAngs:Finset ℝ:={0,2*π}∪p.derivative.roots.toFinset.image (fun c=>h5 (p.eval c))
 rename_bvar z→z
 have h9 : ∀ t∈badAngs,t∈Icc (0:ℝ) (2*π):=by
   intro t ht
   rcases Finset.mem_union.mp ht with h02 | hcv
   · rcases Finset.mem_insert.mp h02 with rfl | h2pi
     · exact ⟨le_rfl,by positivity⟩
     · rw [Finset.mem_singleton] at h2pi; subst h2pi; exact ⟨by positivity,le_rfl⟩
   · rcases Finset.mem_image.mp hcv with ⟨c,_,rfl⟩
     exact h6 _
 have h10 : ∀ t∈Ioo (0:ℝ) (2*π),t∉badAngs →
     ∀ c:ℂ,p.derivative.IsRoot c→p.eval c≠exp ((t:ℂ)*I):=by
   intro t ht hnot c hc hev
   apply hnot
   refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,?_,?_⟩)
   · rw [Multiset.mem_toFinset,mem_roots h3]; exact hc
   · rw [hev,h7 t ht]
 let L:List ℝ:=badAngs.sort (·≤·)
 have h11 : L.SortedLT:=badAngs.sortedLT_sort
 have h12 : (0:ℝ)∈badAngs:=Finset.mem_union_left _ (Finset.mem_insert_self _ _)
 have h13 : (2*π:ℝ)∈badAngs :=
   Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
 rename_bvar z→z
 have h14 : 0 < L.length:=by
   rw [Finset.length_sort]
   exact Finset.card_pos.mpr ⟨0,h12⟩
 have h15 : 2≤L.length:=by
   rw [Finset.length_sort]
   have h16 : ({0,2*π}:Finset ℝ)⊆badAngs:=Finset.subset_union_left
   have h17 : ({0,2*π}:Finset ℝ).card=2:=Finset.card_pair (by positivity)
   exact h17 ▸ Finset.card_le_card h16
 have h18 : L[0]=0:=by
   rw [Finset.sorted_zero_eq_min']
   exact le_antisymm (Finset.min'_le _ 0 h12)
     ((Finset.le_min'_iff _ _).mpr fun x hx=>(h9 x hx).1)
 have h19 : L[L.length-1]=2*π:=by
   rw [Finset.sorted_last_eq_max']
   exact le_antisymm ((Finset.max'_le_iff _ _).mpr fun x hx=>(h9 x hx).2)
     (Finset.le_max' _ (2*π) h13)
 have hbadPts_fin : {u∈Γ |
     (∃ t∈(badAngs:Set ℝ),p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)) ∨
     ‖u‖=Λ}.Finite:=by
   have h1 : {u:ℂ | ∃ t∈(badAngs:Set ℝ),p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)}.Finite:=by
     rw [show {u:ℂ | ∃ t∈(badAngs:Set ℝ),p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)} =
         ⋃ t∈badAngs,{u:ℂ | p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)} by ext; simp]
     refine badAngs.finite_toSet.biUnion fun t _=>?_
     let q:=p-C (exp ((t:ℂ)*I))
     have h20 : q≠0:=by
       intro h0
       have hd0:=congrArg natDegree h0
       rw [natDegree_sub_C,hd,natDegree_zero] at hd0
       omega
     have h16 : {u:ℂ | p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)} ⊆
         (fun z=>z/(δ:ℂ)) '' (q.roots.toFinset:Set ℂ):=by
       intro u hu
       refine ⟨(δ:ℂ)*u,?_,by field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']⟩
       rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots h20,IsRoot]
       simpa [q,sub_eq_zero] using hu
     exact ((q.roots.toFinset.finite_toSet).image _).subset h16
   have h2 : {u:ℂ | ‖u‖=Λ∧‖p.eval ((δ:ℂ)*u)‖=1}.Finite:=by
     have hcirc:=D20 hn hm hd hc0 (mul_pos hδ hΛ)
     have h16 : {u:ℂ | ‖u‖=Λ∧‖p.eval ((δ:ℂ)*u)‖=1} ⊆
         (fun z:ℂ=>z/(δ:ℂ)) '' {z:ℂ | ‖z‖=δ*Λ∧‖p.eval z‖=1}:=by
       rintro u ⟨huΛ,hpu⟩
       refine ⟨(δ:ℂ)*u,⟨?_,hpu⟩,by field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']⟩
       rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le,huΛ]
     exact (hcirc.image _).subset h16
   refine (h1.union h2).subset ?_
   rintro u ⟨huΓ,(hbad | huΛ)⟩
   · exact Or.inl hbad
   · exact Or.inr ⟨huΛ,huΓ.2⟩
 let h22:Set ℂ:={u∈Γ |
   (∃ t∈(badAngs:Set ℝ),p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)) ∨
   ‖u‖=Λ}
 rename_bvar z→z
 let cPt:Fin (L.length-1)→ℕ→ℝ:=fun i N =>
   L[i.1]+(L[i.1+1]-L[i.1])/((N:ℝ)+3)
 let dPt:Fin (L.length-1)→ℕ→ℝ:=fun i N =>
   L[i.1+1]-(L[i.1+1]-L[i.1])/((N:ℝ)+3)
 have h23 : ∀ (i:Fin (L.length-1)) (N:ℕ),
     L[i.1] < cPt i N∧cPt i N < dPt i N∧dPt i N < L[i.1+1] ∧
     Icc (cPt i N) (dPt i N)⊆Ioo (0:ℝ) (2*π) ∧
     (∀ t∈Icc (cPt i N) (dPt i N),
       ∀ c:ℂ,p.derivative.IsRoot c→p.eval c≠exp ((t:ℂ)*I)):=by
   intro i N
   have hiL:=i.2
   have h24 : L[i.1] < L[i.1+1] :=
     (D31 h11 (i:=⟨i.1,by omega⟩) (j:=⟨i.1+1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))
   have h25 : 0 < (L[i.1+1]-L[i.1])/((N:ℝ)+3) :=
     div_pos (sub_pos.mpr h24) (by positivity)
   have h26 : 2*((L[i.1+1]-L[i.1])/((N:ℝ)+3)) < L[i.1+1]-L[i.1]:=by
     rw [show 2*((L[i.1+1]-L[i.1])/((N:ℝ)+3))=(L[i.1+1]-L[i.1])*(2/((N:ℝ)+3)) by ring]
     exact mul_lt_of_lt_one_right (sub_pos.mpr h24) ((div_lt_one (by positivity)).mpr (by linarith))
   have h27 : L[i.1] < cPt i N:=by dsimp [cPt]; linarith
   rename_bvar z→z
   have hcd_lt : cPt i N < dPt i N:=by dsimp [cPt,dPt]; linarith
   have h28 : dPt i N < L[i.1+1]:=by dsimp [dPt]; linarith
   have h29 : (0:ℝ)≤L[i.1]:=by
     by_cases hi0 : i.1=0
     · simp [hi0,h18]
     · have:=D31 h11 (i:=⟨0,h14⟩) (j:=⟨i.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
       dsimp only at this; rw [h18] at this; exact this.le
   have h31 : L[i.1+1]≤2*π:=by
     by_cases hil : i.1+1=L.length-1
     · simp [hil,h19]
     · have:=D31 h11 (i:=⟨i.1+1,by omega⟩) (j:=⟨L.length-1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
       dsimp only at this; rw [h19] at this; exact this.le
   have h33 : Icc (cPt i N) (dPt i N)⊆Ioo (0:ℝ) (2*π):=fun t ht =>
     ⟨by linarith [ht.1,h27,h29],by linarith [ht.2,h28,h31]⟩
   have h34 : ∀ t∈Icc (cPt i N) (dPt i N),
       ∀ c:ℂ,p.derivative.IsRoot c→p.eval c≠exp ((t:ℂ)*I):=by
     intro t ht
     have h35 : t∉L:=by
       intro h36
       obtain ⟨k,hkt⟩:=List.mem_iff_get.mp h36
       have hkt' : L[k.1]=t:=hkt
       rcases lt_trichotomy k.1 i.1 with hk | hk | hk
       · have:=(D31 h11 (i:=k) (j:=⟨i.1,by omega⟩) hk)
         rw [hkt'] at this; linarith [ht.1,h27]
       · have : L[i.1]=t:=by simp only [← hk]; exact hkt'
         linarith [ht.1,h27]
       · have hge : i.1+1≤k.1:=by omega
         rcases eq_or_lt_of_le hge with heq | hgt
         · have : L[i.1+1]=t:=by simp only [heq]; exact hkt'
           linarith [ht.2,h28]
         · have:=(D31 h11 (i:=⟨i.1+1,by omega⟩) (j:=k) hgt)
           rw [hkt'] at this; linarith [ht.2,h28]
     have h38 : t∉badAngs:=fun h=>h35 ((Finset.mem_sort (r:=(·≤·))).mpr h)
     exact h10 t (h33 ht) h38
   exact ⟨h27,hcd_lt,h28,h33,h34⟩
 let Γ_set:ℕ→Set ℂ:=fun N =>
   {u∈Γ | ∃ i:Fin (L.length-1),∃ t∈Icc (cPt i N) (dPt i N),
     p.eval ((δ:ℂ)*u)=exp ((t:ℂ)*I)}
 have hΓ_mono : Monotone Γ_set:=by
   intro N₁ N₂ hN u ⟨huΓ,i,t,ht,hpe⟩
   have hiL:=i.2
   have h24 : L[i.1] < L[i.1+1] :=
     (D31 h11 (i:=⟨i.1,by omega⟩) (j:=⟨i.1+1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))
   have h39 : (L[i.1+1]-L[i.1])/((N₂:ℝ)+3)≤(L[i.1+1]-L[i.1])/((N₁:ℝ)+3) :=
     div_le_div_of_nonneg_left (sub_pos.mpr h24).le (by positivity) (by exact_mod_cast (by omega : N₁+3≤N₂+3))
   exact ⟨huΓ,i,t,⟨by dsimp [cPt] at *; linarith [ht.1],by dsimp [dPt] at *; linarith [ht.2]⟩,hpe⟩
 have hΓ_cov : Γ \ h22⊆⋃ N:ℕ,Γ_set N:=by
   intro u ⟨huΓ,h38⟩
   have h40 : ‖p.eval ((δ:ℂ)*u)‖=1:=huΓ.2
   set w:=p.eval ((δ:ℂ)*u)
   have h41 : w≠0:=by intro h; rw [h,norm_zero] at h40; norm_num at h40
   set t:=h5 w
   have ht_mem : t∈Icc (0:ℝ) (2*π):=h6 w
   rename_bvar z→z
   have hwt : exp ((t:ℂ)*I)=w:=by
     have h42 : (‖w‖:ℂ)*exp ((w.arg:ℂ)*I)=w:=Complex.norm_mul_exp_arg_mul_I w
     rw [h40,Complex.ofReal_one,one_mul] at h42
     dsimp [t,h5]
     split_ifs
     · exact h42
     · rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
         show (2:ℂ)*(π:ℂ)*I=2*π*I by ring,Complex.exp_two_pi_mul_I,
         mul_one]
       exact h42
   have h43 : t∉badAngs:=fun h=>h38 ⟨huΓ,Or.inl ⟨t,h,hwt.symm⟩⟩
   have h44 : t∉L:=fun h=>h43 ((Finset.mem_sort (r:=(·≤·))).mp h)
   have h45 : 0 < t:=lt_of_le_of_ne ht_mem.1 fun h=>h43 (h ▸ h12)
   have h46 : t < 2*π:=lt_of_le_of_ne ht_mem.2 fun h=>h43 (h ▸ h13)
   obtain ⟨i,hi1,hi2⟩:=D43 L t h11 h14 (h18 ▸ h45) (h19 ▸ h46) h44
   rename_bvar z→z
   obtain ⟨N,hN⟩:=exists_nat_gt ((L[i.1+1]-L[i.1])/min (t-L[i.1]) (L[i.1+1]-t))
   have h47 : 0 < min (t-L[i.1]) (L[i.1+1]-t):=lt_min (sub_pos.mpr hi1) (sub_pos.mpr hi2)
   have h48 : (L[i.1+1]-L[i.1])/((N:ℝ)+3) < t-L[i.1]:=by
     rw [div_lt_iff₀ (by positivity)]
     have:=(div_lt_iff₀ h47).mp hN
     nlinarith [min_le_left (t-L[i.1]) (L[i.1+1]-t),show L[i.1] < L[i.1+1] from hi1.trans hi2]
   have h49 : (L[i.1+1]-L[i.1])/((N:ℝ)+3) < L[i.1+1]-t:=by
     rw [div_lt_iff₀ (by positivity)]
     have:=(div_lt_iff₀ h47).mp hN
     nlinarith [min_le_right (t-L[i.1]) (L[i.1+1]-t),show L[i.1] < L[i.1+1] from hi1.trans hi2]
   refine mem_iUnion.mpr ⟨N,huΓ,i,t,⟨by dsimp [cPt]; linarith,by dsimp [dPt]; linarith⟩,hwt.symm⟩
 rename_bvar z→z
 have h50 : ∀ N:ℕ,2*(μH[1] : Measure ℂ) (Γ_set N) ≤
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s:=by
   intro N
   have h51 : ∀ i:Fin (L.length-1),
       ∃ (M:ℕ) (g:Fin M→Fin n→ℝ→ℂ),0 < M ∧
         ∀ j:Fin M,
           let t₀:=D3 (cPt i N) (dPt i N) M j.1
           let t₁:=D3 (cPt i N) (dPt i N) M (j.1+1)
           (∀ m:Fin n,∀ t∈Icc t₀ t₁,p.eval (g j m t)=exp ((t:ℂ)*I)) ∧
           (∀ m:Fin n,∀ t∈Icc t₀ t₁,p.derivative.eval (g j m t)≠0) ∧
           (∀ m:Fin n,∀ t∈Icc t₀ t₁,
             HasDerivAt (g j m) (I * exp ((t:ℂ)*I)/p.derivative.eval (g j m t)) t) ∧
           (∀ m:Fin n,ContinuousOn (fun t:ℝ=>I * exp ((t:ℂ)*I)/p.derivative.eval (g j m t)) (Icc t₀ t₁)) ∧
           (∀ t∈Icc t₀ t₁,Function.Injective (fun m=>g j m t)) ∧
           (∀ t∈Icc t₀ t₁,∀ z:ℂ,p.eval z=exp ((t:ℂ)*I)→∃ m:Fin n,z=g j m t):=by
     intro i
     obtain ⟨_,hcd_lt,_,_,h34⟩:=h23 i N
     let a:=cPt i N
     let b:=dPt i N
     have h52 : ∀ θ : Icc a b,∃ (δθ:ℝ) (gθ:Fin n→ℝ→ℂ),0 < δθ ∧
         (∀ m,ContinuousOn (gθ m) (ball θ.1 δθ)) ∧
         (∀ m,∀ t∈ball θ.1 δθ,p.eval (gθ m t)=exp ((t:ℂ)*I)) ∧
         (∀ m,∀ t∈ball θ.1 δθ,p.derivative.eval (gθ m t)≠0) ∧
         (∀ m,∀ t∈ball θ.1 δθ,
           HasDerivAt (gθ m) (I * exp ((t:ℂ)*I)/p.derivative.eval (gθ m t)) t) ∧
         (∀ t∈ball θ.1 δθ,Function.Injective (fun m=>gθ m t)) ∧
         (∀ t∈ball θ.1 δθ,∀ z:ℂ,p.eval z=exp ((t:ℂ)*I) →
           ∃ m:Fin n,z=gθ m t):=fun θ =>
       D44 (by omega) hm hd θ.1 (h34 θ.1 θ.2)
     choose δθ gθ hδθ_pos hgθ_cont hgθ_ev hgθ_dne hgθ_der hgθ_inj hgθ_surj using h52
     rename_bvar z→z
     have h53 : Icc a b⊆⋃ θ : Icc a b,ball θ.1 (δθ θ/2):=fun t ht =>
       mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball_self (half_pos (hδθ_pos ⟨t,ht⟩))⟩
     obtain ⟨s,h134⟩:=isCompact_Icc.elim_finite_subcover
       (fun θ : Icc a b=>ball θ.1 (δθ θ/2)) (fun _=>isOpen_ball) h53
     have h54 : s.Nonempty:=by
       obtain ⟨θ,hθs,_⟩:=mem_iUnion₂.mp (h134 (left_mem_Icc.mpr hcd_lt.le))
       exact ⟨θ,hθs⟩
     let δmin:ℝ:=s.inf' h54 fun θ=>δθ θ/2
     have hδmin_pos : 0 < δmin:=(Finset.lt_inf'_iff h54).mpr fun θ _=>half_pos (hδθ_pos θ)
     obtain ⟨M,h135⟩:=exists_nat_gt ((b-a)/δmin+1)
     rename_bvar z→z
     have h55 : 0 < M:=Nat.cast_pos.mp ((by positivity : (0:ℝ) < (b-a)/δmin+1).trans h135)
     have h26 : (b-a)/(M:ℝ) < δmin:=by
       rw [div_lt_iff₀ (Nat.cast_pos.mpr h55)]
       have:=(div_lt_iff₀ hδmin_pos).mp (show (b-a)/δmin < (M:ℝ) by linarith)
       linarith
     have hpick_θ : ∀ j:Fin M,∃ θ∈s,
         Icc (D3 a b M j.1) (D3 a b M (j.1+1))⊆ball θ.1 (δθ θ):=by
       intro j
       have h16:=D8 hcd_lt.le h55 j.isLt
       have hle:=D7 hcd_lt.le M (Nat.le_succ j.1)
       obtain ⟨θ,hθs,h136⟩:=mem_iUnion₂.mp (h134 (h16 (left_mem_Icc.mpr hle)))
       refine ⟨θ,hθs,fun t ht=>?_⟩
       have hd0 : dist t (D3 a b M j.1) < δmin:=by
         rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
         linarith [ht.2,D6 a b M j.1]
       have hdm : δmin≤δθ θ/2:=Finset.inf'_le _ hθs
       exact (dist_triangle t (D3 a b M j.1) θ.1).trans_lt (by linarith [mem_ball.mp h136])
     choose θ_of hθ_s hθ_ball using hpick_θ
     refine ⟨M,fun j=>gθ (θ_of j),h55,fun j=>?_⟩
     refine ⟨fun m t ht=>hgθ_ev (θ_of j) m t (hθ_ball j ht),
       fun m t ht=>hgθ_dne (θ_of j) m t (hθ_ball j ht),
       fun m t ht=>hgθ_der (θ_of j) m t (hθ_ball j ht),
       ?_,
       fun t ht=>hgθ_inj (θ_of j) t (hθ_ball j ht),
       fun t ht=>hgθ_surj (θ_of j) t (hθ_ball j ht)⟩
     intro m t ht
     have h58:=hθ_ball j ht
     rename_bvar z→z
     have hc1 : ContinuousAt (fun τ:ℝ=>I * exp ((τ:ℂ)*I)) t:=(continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousAt
     have hc2 : ContinuousWithinAt (fun τ:ℝ=>p.derivative.eval (gθ (θ_of j) m τ))
         (Icc (D3 a b M j.1) (D3 a b M (j.1+1))) t :=
       p.derivative.continuous.continuousAt.comp_continuousWithinAt
         ((hgθ_cont (θ_of j) m).mono (hθ_ball j) t ht)
     exact (hc1.continuousWithinAt.div hc2 (hgθ_dne (θ_of j) m t h58))
   choose M_of g_of h55 hgrid_prop using h51
   let S_circ:Set ℂ:={z:ℂ | ‖z‖=Λ*δ∧‖p.eval z‖=1}
   have hS_circ_fin : S_circ.Finite:=D20 hn hm hd hc0 (mul_pos hΛ hδ)
   let h60:=Σ (i:Fin (L.length-1)),Fin (M_of i) × Fin n
   rename_bvar z→z
   have h61 : ∀ idx : h60,
       ∃ (τ:List ℝ) (_:2≤τ.length),τ.SortedLT ∧
         τ[0]'(by omega)=D3 (cPt idx.1 N) (dPt idx.1 N) (M_of idx.1) idx.2.1.1 ∧
         τ[τ.length-1]'(by omega)=D3 (cPt idx.1 N) (dPt idx.1 N) (M_of idx.1) (idx.2.1.1+1) ∧
         (∀ k:Fin (τ.length-1),∀ t∈Ioo (τ[k.1]) (τ[k.1+1]),
           ‖g_of idx.1 idx.2.1 idx.2.2 t/(δ:ℂ)‖≠Λ):=by
     rintro ⟨i,j,m⟩
     let a:=cPt i N
     let b:=dPt i N
     let M:=M_of i
     let t₀:=D3 a b M j.1
     let t₁:=D3 a b M (j.1+1)
     rename_bvar z→z
     have hcd:=(h23 i N).2.1
     have h25 : 0 < (b-a)/(M:ℝ):=div_pos (sub_pos.mpr hcd) (Nat.cast_pos.mpr (h55 i))
     have hlt_t : t₀ < t₁:=by dsimp [t₀,t₁]; linarith [D6 a b M j.1]
     have h33:=(h23 i N).2.2.2.1
     have h62:=D8 hcd.le (h55 i) j.isLt
     have hinj_g : InjOn (g_of i j m) (Icc t₀ t₁):=by
       intro s₁ hs₁ s₂ hs₂ heq
       have hev1:=(hgrid_prop i j).1 m s₁ hs₁
       have h63:=(hgrid_prop i j).1 m s₂ hs₂
       rw [heq,h63] at hev1
       exact D42 (h33 (h62 hs₁)) (h33 (h62 hs₂)) hev1.symm
     rename_bvar z→z
     have hfin_t : {t∈Icc t₀ t₁ | ‖g_of i j m t/(δ:ℂ)‖=Λ}.Finite:=by
       refine Set.Finite.of_finite_image (hS_circ_fin.subset ?_) (hinj_g.mono (fun _ ht=>ht.1))
       rintro _ ⟨t,⟨h72,hnorm⟩,rfl⟩
       refine ⟨?_,?_⟩
       · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hδ.le,div_eq_iff hδ.ne'] at hnorm
         exact hnorm
       · rw [(hgrid_prop i j).1 m t h72,Complex.norm_exp_ofReal_mul_I]
     let pts:Finset ℝ:=insert t₀ (insert t₁ hfin_t.toFinset)
     let τ:=pts.sort (·≤·)
     have h64 : τ.SortedLT:=pts.sortedLT_sort
     have h65 : t₀∈pts:=Finset.mem_insert_self _ _
     have h66 : t₁∈pts:=Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
     rename_bvar z→z
     have h67 : 2≤τ.length:=by
       rw [Finset.length_sort]
       have h68 : ({t₀,t₁}:Finset ℝ)⊆pts:=fun x hx=>by
         rcases Finset.mem_insert.mp hx with rfl | hx1
         · exact h65
         · rw [Finset.mem_singleton.mp hx1]; exact h66
       simpa [Finset.card_pair hlt_t.ne] using Finset.card_le_card h68
     have h69 : ∀ t∈pts,t∈Icc t₀ t₁:=by
       intro t ht
       rcases Finset.mem_insert.mp ht with rfl | ht1
       · exact left_mem_Icc.mpr hlt_t.le
       · rcases Finset.mem_insert.mp ht1 with rfl | ht2
         · exact right_mem_Icc.mpr hlt_t.le
         · exact ((Set.Finite.mem_toFinset hfin_t).mp ht2).1
     have hτ0 : τ[0]'(by omega)=t₀:=by
       rw [Finset.sorted_zero_eq_min']
       exact le_antisymm (Finset.min'_le _ t₀ h65) ((Finset.le_min'_iff _ _).mpr fun x hx=>(h69 x hx).1)
     have hτ1 : τ[τ.length-1]'(by omega)=t₁:=by
       rw [Finset.sorted_last_eq_max']
       exact le_antisymm ((Finset.max'_le_iff _ _).mpr fun x hx=>(h69 x hx).2) (Finset.le_max' _ t₁ h66)
     refine ⟨τ,h67,h64,hτ0,hτ1,fun k t ht hnorm=>?_⟩
     have h72 : t∈Icc t₀ t₁:=by
       have hlo : τ[0]≤τ[k.1] :=
         if hk0 : k.1=0 then by simp [hk0] else
           (D31 h64 (i:=⟨0,by omega⟩) (j:=⟨k.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega))).le
       have hhi : τ[k.1+1]≤τ[τ.length-1] :=
         if hkl : k.1+1=τ.length-1 then by simp [hkl] else
           (D31 h64 (i:=⟨k.1+1,by omega⟩) (j:=⟨τ.length-1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega))).le
       exact ⟨by linarith [ht.1,hlo,hτ0],by linarith [ht.2,hhi,hτ1]⟩
     have h75 : t∈pts :=
       Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hfin_t).mpr ⟨h72,hnorm⟩))
     rename_bvar z→z
     obtain ⟨r,hrt⟩:=List.mem_iff_get.mp ((Finset.mem_sort (r:=(·≤·))).mpr h75)
     have hrt' : τ[r.1]=t:=hrt
     rcases lt_trichotomy r.1 k.1 with hr1 | hr1 | hr1
     · have:=D31 h64 (i:=r) (j:=⟨k.1,by omega⟩) hr1
       rw [hrt'] at this; linarith [ht.1]
     · have : τ[k.1]=t:=by simp only [← hr1]; exact hrt'
       linarith [ht.1]
     · have hge : k.1+1≤ r.1:=by omega
       rcases eq_or_lt_of_le hge with heq | hgt
       · have : τ[k.1+1]=t:=by simp only [heq]; exact hrt'
         linarith [ht.2]
       · have:=D31 h64 (i:=⟨k.1+1,by omega⟩) (j:=r) hgt
         rw [hrt'] at this; linarith [ht.2]
   choose τ_of h67 h64 hτ0 hτ1 hτ_ne using h61
   let h76:=Σ idx : h60,Fin ((τ_of idx).length-1)
   let u_arc : h60→ℝ→ℂ:=fun idx t=>g_of idx.1 idx.2.1 idx.2.2 t/(δ:ℂ)
   let h77 : h76→Prop:=fun ⟨idx,k⟩ =>
     ‖u_arc idx (((τ_of idx)[k.1]+(τ_of idx)[k.1+1])/2)‖ < Λ
   have h78 : ∀ (idx : h60) (k:Fin ((τ_of idx).length-1)),
       Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]) ⊆
         Icc (D3 (cPt idx.1 N) (dPt idx.1 N) (M_of idx.1) idx.2.1.1)
             (D3 (cPt idx.1 N) (dPt idx.1 N) (M_of idx.1) (idx.2.1.1+1)):=by
     intro idx k t ht
     have hlo : (τ_of idx)[0]'(by have:=h67 idx; omega)≤(τ_of idx)[k.1] :=
       if hk0 : k.1=0 then by simp [hk0] else
         ((D31 (h64 idx) (i:=⟨0,by have:=h67 idx; omega⟩)
           (j:=⟨k.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
     have hhi : (τ_of idx)[k.1+1]≤(τ_of idx)[(τ_of idx).length-1]'(by have:=h67 idx; omega) :=
       if hkl : k.1+1=(τ_of idx).length-1 then by simp [hkl] else
         ((D31 (h64 idx) (i:=⟨k.1+1,by omega⟩)
           (j:=⟨(τ_of idx).length-1,by have:=h67 idx; omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
     exact ⟨by linarith [ht.1,hlo,hτ0 idx],by linarith [ht.2,hhi,hτ1 idx]⟩
   rename_bvar z→z
   have h79 : ∀ a : h76,h77 a →
       u_arc a.1 '' Icc ((τ_of a.1)[a.2.1]) ((τ_of a.1)[a.2.1+1])⊆Γ:=by
     rintro ⟨idx,k⟩ hact _ ⟨t,ht,rfl⟩
     have h16:=h78 idx k ht
     have hlt_k : (τ_of idx)[k.1] < (τ_of idx)[k.1+1] :=
       (D31 (h64 idx) (i:=⟨k.1,by omega⟩) (j:=⟨k.1+1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))
     have hcont_u : ContinuousOn (fun s=>‖u_arc idx s‖) (Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1])):=by
       intro s hs
       have hder:=(hgrid_prop idx.1 idx.2.1).2.2.1 idx.2.2 s (h78 idx k hs)
       exact ((hder.continuousAt.div_const (δ:ℂ)).norm).continuousWithinAt
     have h80 : ∀ s∈Ioo ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]),‖u_arc idx s‖ < Λ:=by
       intro s hs
       by_contra hge
       rw [not_lt] at hge
       have hgt : Λ < ‖u_arc idx s‖:=lt_of_le_of_ne hge (hτ_ne idx k s hs).symm
       set mid:=((τ_of idx)[k.1]+(τ_of idx)[k.1+1])/2 with hmd
       have hmid : mid∈Ioo ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]):=⟨by linarith,by linarith⟩
       rcases le_total s mid with hsm | hms
       · obtain ⟨r,hr_oo,h138⟩:=intermediate_value_Ioo' hsm
           (hcont_u.mono (Icc_subset_Icc (Ioo_subset_Icc_self hs).1 (Ioo_subset_Icc_self hmid).2))
           ⟨hact,hgt⟩
         exact hτ_ne idx k r ⟨by linarith [hs.1,hr_oo.1],by linarith [hmid.2,hr_oo.2]⟩ h138
       · obtain ⟨r,hr_oo,h138⟩:=intermediate_value_Ioo hms
           (hcont_u.mono (Icc_subset_Icc (Ioo_subset_Icc_self hmid).1 (Ioo_subset_Icc_self hs).2))
           ⟨hact,hgt⟩
         exact hτ_ne idx k r ⟨by linarith [hmid.1,hr_oo.1],by linarith [hs.2,hr_oo.2]⟩ h138
     have hle_Λ : ‖u_arc idx t‖≤Λ:=by
       by_cases htl : t=(τ_of idx)[k.1]
       · subst htl
         have h83 : Tendsto (fun s=>‖u_arc idx s‖) (𝓝[>] (τ_of idx)[k.1]) (𝓝 ‖u_arc idx (τ_of idx)[k.1]‖) :=
           (hcont_u _ (left_mem_Icc.mpr hlt_k.le)).mono_left
             (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hlt_k) Ioo_subset_Icc_self))
         exact le_of_tendsto h83 (mem_of_superset (Ioo_mem_nhdsGT hlt_k) fun s hs=>(h80 s hs).le)
       · by_cases htr : t=(τ_of idx)[k.1+1]
         · subst htr
           have h83 : Tendsto (fun s=>‖u_arc idx s‖) (𝓝[<] (τ_of idx)[k.1+1])
               (𝓝 ‖u_arc idx (τ_of idx)[k.1+1]‖) :=
             (hcont_u _ (right_mem_Icc.mpr hlt_k.le)).mono_left
               (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hlt_k) Ioo_subset_Icc_self))
           exact le_of_tendsto h83 (mem_of_superset (Ioo_mem_nhdsLT hlt_k) fun s hs=>(h80 s hs).le)
         · exact (h80 t ⟨lt_of_le_of_ne ht.1 (Ne.symm htl),lt_of_le_of_ne ht.2 htr⟩).le
     refine ⟨D11.mpr hle_Λ,?_⟩
     rename_bvar z→z
     have h85 : (δ:ℂ)*u_arc idx t=g_of idx.1 idx.2.1 idx.2.2 t:=by
       dsimp [u_arc]
       field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
     rw [h85,(hgrid_prop idx.1 idx.2.1).1 idx.2.2 t h16,Complex.norm_exp_ofReal_mul_I]
   have h86 : ∀ a : h76,InjOn (u_arc a.1) (Icc ((τ_of a.1)[a.2.1]) ((τ_of a.1)[a.2.1+1])):=by
     rintro ⟨idx,k⟩ s₁ hs₁ s₂ hs₂ heq
     have h1:=h78 idx k hs₁
     have h2:=h78 idx k hs₂
     have hcd:=(h23 idx.1 N).2.1
     have h87:=D8 hcd.le (h55 idx.1) idx.2.1.isLt h1
     have h88:=D8 hcd.le (h55 idx.1) idx.2.1.isLt h2
     rename_bvar z→z
     have h33:=(h23 idx.1 N).2.2.2.1
     have h89 : g_of idx.1 idx.2.1 idx.2.2 s₁=g_of idx.1 idx.2.1 idx.2.2 s₂:=by
       have:=congrArg ((δ:ℂ) * ·) heq
       simpa [u_arc,Complex.ofReal_ne_zero.mpr hδ.ne'] using this
     have hev1:=(hgrid_prop idx.1 idx.2.1).1 idx.2.2 s₁ h1
     have h63:=(hgrid_prop idx.1 idx.2.1).1 idx.2.2 s₂ h2
     rw [h89,h63] at hev1
     exact D42 (h33 h87) (h33 h88) hev1.symm
   let h90 : h76→Set ℂ:=fun ⟨idx,k⟩ =>
     u_arc idx '' Ioo ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1])
   have h91 : Pairwise (Disjoint on h90):=by
     have h92 : ∀ idx (k:Fin ((τ_of idx).length-1)) t,
         t∈Ioo ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]) →
         t∈Ioo (D3 (cPt idx.1 N) (dPt idx.1 N) (M_of idx.1) idx.2.1.1)
           (D3 (cPt idx.1 N) (dPt idx.1 N) (M_of idx.1) (idx.2.1.1+1)):=fun idx k t ht=>by
       have hlo : (τ_of idx)[0]'(by have:=h67 idx; omega)≤(τ_of idx)[k.1] :=
         if hk0 : k.1=0 then by simp [hk0] else
           ((D31 (h64 idx) (i:=⟨0,by have:=h67 idx; omega⟩) (j:=⟨k.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
       have hhi : (τ_of idx)[k.1+1]≤(τ_of idx)[(τ_of idx).length-1]'(by have:=h67 idx; omega) :=
         if hkl : k.1+1=(τ_of idx).length-1 then by simp [hkl] else
           ((D31 (h64 idx) (i:=⟨k.1+1,by omega⟩)
             (j:=⟨(τ_of idx).length-1,by have:=h67 idx; omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
       exact ⟨by linarith [ht.1,hlo,hτ0 idx],by linarith [ht.2,hhi,hτ1 idx]⟩
     rintro ⟨⟨i₁,j₁,m₁⟩,k₁⟩ ⟨⟨i₂,j₂,m₂⟩,k₂⟩ hne
     rw [Function.onFun,Set.disjoint_left]
     rintro z ⟨t₁,ht₁,rfl⟩ ⟨t₂,ht₂,heq⟩
     have h93:=h78 ⟨i₁,j₁,m₁⟩ k₁ (Ioo_subset_Icc_self ht₁)
     have h68:=h78 ⟨i₂,j₂,m₂⟩ k₂ (Ioo_subset_Icc_self ht₂)
     have ht1_oo_grid:=h92 ⟨i₁,j₁,m₁⟩ k₁ t₁ ht₁
     rename_bvar z→z
     have ht2_oo_grid:=h92 ⟨i₂,j₂,m₂⟩ k₂ t₂ ht₂
     have hcd1:=(h23 i₁ N).2.1
     have hcd2:=(h23 i₂ N).2.1
     have ht1_ab:=D8 hcd1.le (h55 i₁) j₁.isLt h93
     have ht2_ab:=D8 hcd2.le (h55 i₂) j₂.isLt h68
     have hmul_eq : g_of i₁ j₁ m₁ t₁=g_of i₂ j₂ m₂ t₂:=by
       simpa [u_arc,Complex.ofReal_ne_zero.mpr hδ.ne'] using congrArg ((δ:ℂ) * ·) heq.symm
     rename_bvar z→z
     have hev1:=(hgrid_prop i₁ j₁).1 m₁ t₁ h93
     rw [hmul_eq,(hgrid_prop i₂ j₂).1 m₂ t₂ h68] at hev1
     have h94 : t₁=t₂:=D42 ((h23 i₁ N).2.2.2.1 ht1_ab) ((h23 i₂ N).2.2.2.1 ht2_ab) hev1.symm
     subst h94
     have h95 : i₁=i₂:=by
       by_contra hni
       rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hni) with hlt | hlt
       · have hle : L[i₁.1+1]≤L[i₂.1]:=if heq_idx : i₁.1+1=i₂.1 then by simp [heq_idx] else
           ((D31 h11 (i:=⟨i₁.1+1,by omega⟩) (j:=⟨i₂.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
         linarith [ht1_ab.2,(h23 i₁ N).2.2.1,(h23 i₂ N).1,ht2_ab.1]
       · have hle : L[i₂.1+1]≤L[i₁.1]:=if heq_idx : i₂.1+1=i₁.1 then by simp [heq_idx] else
           ((D31 h11 (i:=⟨i₂.1+1,by omega⟩) (j:=⟨i₁.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
         linarith [ht2_ab.2,(h23 i₂ N).2.2.1,(h23 i₁ N).1,ht1_ab.1]
     subst h95
     have h96 : j₁=j₂:=by
       by_contra hnj
       rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hnj) with hlt | hlt
       · have:=D7 hcd1.le (M_of i₁) (show j₁.1+1≤j₂.1 by omega); linarith [ht1_oo_grid.2,ht2_oo_grid.1]
       · have:=D7 hcd1.le (M_of i₁) (show j₂.1+1≤j₁.1 by omega); linarith [ht2_oo_grid.2,ht1_oo_grid.1]
     subst h96
     have h97 : m₁=m₂:=(hgrid_prop i₁ j₁).2.2.2.2.1 t₁ h93 hmul_eq
     subst h97
     have h98 : k₁=k₂:=by
       by_contra hnk
       rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hnk) with hlt | hlt
       · have hle : (τ_of ⟨i₁,j₁,m₁⟩)[k₁.1+1]≤(τ_of ⟨i₁,j₁,m₁⟩)[k₂.1] :=
           if heq_k : k₁.1+1=k₂.1 then by simp [heq_k] else
             ((D31 (h64 ⟨i₁,j₁,m₁⟩) (i:=⟨k₁.1+1,by omega⟩) (j:=⟨k₂.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
         linarith [ht₁.2,ht₂.1]
       · have hle : (τ_of ⟨i₁,j₁,m₁⟩)[k₂.1+1]≤(τ_of ⟨i₁,j₁,m₁⟩)[k₁.1] :=
           if heq_k : k₂.1+1=k₁.1 then by simp [heq_k] else
             ((D31 (h64 ⟨i₁,j₁,m₁⟩) (i:=⟨k₂.1+1,by omega⟩) (j:=⟨k₁.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
         linarith [ht₂.2,ht₁.1]
     exact hne (by subst h98; rfl)
   let endPts:Set ℂ :=
     ⋃ (idx : h60) (r:Fin (τ_of idx).length),{u_arc idx ((τ_of idx)[r.1])}
   have h99 : endPts.Finite :=
     Set.finite_iUnion fun idx=>Set.finite_iUnion fun _=>Set.finite_singleton _
   classical
   rename_bvar z→z
   let h100:Finset h76:=univ.filter h77
   have hΓN_cov : Γ_set N⊆(⋃ a∈h100,h90 a)∪(h22∪endPts):=by
     intro u huN
     by_cases hbad : u∈h22
     · exact Or.inr (Or.inl hbad)
     · rcases huN with ⟨huΓ,i,t,ht_cd,hpu⟩
       have h102 : ‖u‖ < Λ :=
         lt_of_le_of_ne (D11.mp huΓ.1) fun h=>hbad ⟨huΓ,Or.inr h⟩
       have hcd:=(h23 i N).2.1
       have h103:=ht_cd
       rw [D9 hcd.le (h55 i)] at h103
       obtain ⟨j_nat,h139,ht_j⟩:=mem_iUnion₂.mp h103
       let j:Fin (M_of i):=⟨j_nat,Finset.mem_range.mp h139⟩
       rename_bvar z→z
       obtain ⟨m,h97⟩:=(hgrid_prop i j).2.2.2.2.2 t ht_j ((δ:ℂ)*u) hpu
       let idx : h60:=⟨i,j,m⟩
       have hu_arc : u=u_arc idx t:=by
         show u=g_of i j m t/(δ:ℂ)
         rw [← h97,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hδ.ne')]
       by_cases h104 : t∈τ_of idx
       · obtain ⟨r,h138⟩:=List.mem_iff_get.mp h104
         exact Or.inr (Or.inr (mem_iUnion.mpr ⟨idx,mem_iUnion.mpr ⟨r,by subst h138; exact hu_arc⟩⟩))
       · have ht_ne0 : t≠(τ_of idx)[0]'(by have:=h67 idx; omega) :=
           fun h=>h104 (h ▸ List.getElem_mem _)
         have h105 : t≠(τ_of idx)[(τ_of idx).length-1]'(by have:=h67 idx; omega) :=
           fun h=>h104 (h ▸ List.getElem_mem _)
         have h106 : (τ_of idx)[0]'(by have:=h67 idx; omega) < t :=
           lt_of_le_of_ne (by linarith [ht_j.1,hτ0 idx]) ht_ne0.symm
         have h107 : t < (τ_of idx)[(τ_of idx).length-1]'(by have:=h67 idx; omega) :=
           lt_of_le_of_ne (by linarith [ht_j.2,hτ1 idx]) h105
         obtain ⟨k,hk1,hk2⟩:=D43 (τ_of idx) t (h64 idx)
           (by have:=h67 idx; omega) h106 h107 h104
         have hact : h77 ⟨idx,k⟩:=by
           by_contra hna
           replace hna:=not_lt.mp hna
           set mid:=((τ_of idx)[k.1]+(τ_of idx)[k.1+1])/2 with hmd
           have hlt_k : (τ_of idx)[k.1] < (τ_of idx)[k.1+1]:=hk1.trans hk2
           have hmid : mid∈Ioo ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]):=⟨by linarith,by linarith⟩
           have h109 : Λ < ‖u_arc idx mid‖ :=
             lt_of_le_of_ne hna (hτ_ne idx k mid hmid).symm
           have hcont_u : ContinuousOn (fun s=>‖u_arc idx s‖) (Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1])):=by
             intro s hs
             have hder:=(hgrid_prop idx.1 idx.2.1).2.2.1 idx.2.2 s (h78 idx k hs)
             exact ((hder.continuousAt.div_const (δ:ℂ)).norm).continuousWithinAt
           rename_bvar z→z
           have h110 : ‖u_arc idx t‖ < Λ:=by simpa [← hu_arc] using h102
           rcases le_total t mid with htm | hmt
           · obtain ⟨r,hr_oo,h138⟩:=intermediate_value_Ioo htm
               (hcont_u.mono (Icc_subset_Icc hk1.le hmid.2.le)) ⟨h110,h109⟩
             exact hτ_ne idx k r ⟨by linarith [hk1,hr_oo.1],by linarith [hmid.2,hr_oo.2]⟩ h138
           · obtain ⟨r,hr_oo,h138⟩:=intermediate_value_Ioo' hmt
               (hcont_u.mono (Icc_subset_Icc hmid.1.le hk2.le)) ⟨h110,h109⟩
             exact hτ_ne idx k r ⟨by linarith [hmid.1,hr_oo.1],by linarith [hk2,hr_oo.2]⟩ h138
         exact Or.inl (mem_iUnion₂.mpr ⟨⟨idx,k⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hact⟩,
           t,⟨hk1,hk2⟩,hu_arc.symm⟩)
   have h111 : (μH[1] : Measure ℂ) (h22∪endPts)=0 :=
     D0 (hbadPts_fin.union h99)
   have h112 : ∀ a∈h100,
       2*(μH[1] : Measure ℂ) (h90 a) ≤
         ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 (h90 a) α s:=by
     intro a ha
     have hact : h77 a:=(Finset.mem_filter.mp ha).2
     rcases a with ⟨idx,k⟩
     have h113 : (τ_of idx)[k.1]≤(τ_of idx)[k.1+1] :=
       ((D31 (h64 idx) (i:=⟨k.1,by omega⟩) (j:=⟨k.1+1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
     have h114 : ∀ t∈Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]),
         HasDerivAt (u_arc idx)
           (I * exp ((t:ℂ)*I) /
             p.derivative.eval (g_of idx.1 idx.2.1 idx.2.2 t)/(δ:ℂ)) t :=
       fun t ht=>((hgrid_prop idx.1 idx.2.1).2.2.1 idx.2.2 t (h78 idx k ht)).div_const (δ:ℂ)
     have hcont_u' : ContinuousOn
         (fun t:ℝ=>I * exp ((t:ℂ)*I) /
           p.derivative.eval (g_of idx.1 idx.2.1 idx.2.2 t)/(δ:ℂ))
         (Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1])) :=
       ((hgrid_prop idx.1 idx.2.1).2.2.2.1 idx.2.2).mono (h78 idx k) |>.div_const (δ:ℂ)
     rename_bvar z→z
     have h115 : u_arc idx '' Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1])⊆closedBall 0 Λ :=
       (h79 ⟨idx,k⟩ hact).trans fun _ hz=>hz.1
     have h116 : h90 ⟨idx,k⟩⊆u_arc idx '' Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1]) :=
       Set.image_mono Ioo_subset_Icc_self
     exact (mul_le_mul_right (measure_mono h116) 2).trans
       (D41 h113 hΛ.le (h86 ⟨idx,k⟩) h114 hcont_u' h115)
   let B:Set (ℝ × ℝ):=Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ
   let μB : Measure (ℝ × ℝ):=(volume.restrict (Icc (0:ℝ) π)).prod (volume.restrict (Icc (-Λ) Λ))
   rename_bvar z→z
   have hΓ_comp : IsCompact Γ:=by
     have hc : IsClosed {u:ℂ | ‖p.eval ((δ:ℂ)*u)‖=1}:=by
       have h117 : Continuous (fun u:ℂ=>‖p.eval ((δ:ℂ)*u)‖):=by fun_prop
       exact isClosed_singleton.preimage h117
     exact (isCompact_closedBall 0 Λ).of_isClosed_subset
       (Metric.isClosed_closedBall.inter hc) fun u hu=>hu.1
   have hmeas_Γ : Measurable (B.indicator (fun q:ℝ × ℝ=>D34 Γ q.1 q.2)) :=
     D39 hΓ_comp hΛ.le
   have h118 : ∀ a : h76,
       Measurable (B.indicator (fun q:ℝ × ℝ=>D34 (h90 a) q.1 q.2)):=by
     rintro ⟨idx,k⟩
     have hlt_k : (τ_of idx)[k.1] < (τ_of idx)[k.1+1] :=
       (D31 (h64 idx) (i:=⟨k.1,by omega⟩) (j:=⟨k.1+1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))
     have hcont_u : ContinuousOn (u_arc idx) (Icc ((τ_of idx)[k.1]) ((τ_of idx)[k.1+1])):=fun t ht =>
       (((hgrid_prop idx.1 idx.2.1).2.2.1 idx.2.2 t (h78 idx k ht)).div_const (δ:ℂ)).continuousAt.continuousWithinAt
     exact D46 hlt_k hΛ.le hcont_u
   have h119 : ∀ S:Set ℂ,Measurable (B.indicator (fun q:ℝ × ℝ=>D34 S q.1 q.2)) →
       ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 S α s =
         ∫⁻ q,B.indicator (fun q:ℝ × ℝ=>D34 S q.1 q.2) q ∂μB:=fun S hm=>by
     rw [lintegral_prod _ hm.aemeasurable]
     exact setLIntegral_congr_fun measurableSet_Icc fun α hα =>
       setLIntegral_congr_fun measurableSet_Icc fun s hs=>(Set.indicator_of_mem (Set.mk_mem_prod hα hs) fun q:ℝ × ℝ=>D34 S q.1 q.2).symm
   have hswap_Γ:=h119 Γ hmeas_Γ
   have h120 : ∀ a : h76,
       ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 (h90 a) α s =
         ∫⁻ q,B.indicator (fun q:ℝ × ℝ=>D34 (h90 a) q.1 q.2) q ∂μB:=fun a=>h119 _ (h118 a)
   rename_bvar z→z
   have h121 : ∀ q:ℝ × ℝ,
       ∑ a∈h100,B.indicator (fun q:ℝ × ℝ=>D34 (h90 a) q.1 q.2) q ≤
         B.indicator (fun q:ℝ × ℝ=>D34 Γ q.1 q.2) q:=by
     rintro ⟨α,s⟩
     by_cases hq : (α,s)∈B
     · simp only [Set.indicator_of_mem hq]
       let h122:=D33 α s
       have h123 : Pairwise (Disjoint on fun a : h100=>h90 a.1∩h122):=fun a₁ a₂ hne =>
         Disjoint.mono Set.inter_subset_left Set.inter_subset_left (h91 (Subtype.coe_ne_coe.mpr hne))
       have h124 : (⋃ a : h100,h90 a.1∩h122)⊆Γ∩h122:=by
         refine Set.iUnion_subset fun a=>Set.inter_subset_inter_left _ ?_
         have hact : h77 a.1:=(Finset.mem_filter.mp a.2).2
         exact Set.Subset.trans (Set.image_mono Ioo_subset_Icc_self) (h79 a.1 hact)
       have h125:=Set.encard_iUnion_of_finite h123
       rw [finsum_eq_sum_of_fintype] at h125
       have h126 : (∑ a : h100,(h90 a.1∩h122).encard)≤(Γ∩h122).encard :=
         h125 ▸ Set.encard_mono h124
       have h127 : ∀ (S:Finset h100) (f : h100→ℕ∞),
           (∑ x∈S,f x).toENNReal=∑ x∈S,(f x).toENNReal:=by
         intro S f
         induction S using Finset.induction_on with
         | empty=>simp [ENat.toENNReal_zero]
         | @insert x S hx ih=>rw [Finset.sum_insert hx,Finset.sum_insert hx,ENat.toENNReal_add,ih]
       rename_bvar z→z
       have h128 : ∑ a : h100,D34 (h90 a.1) α s≤D34 Γ α s :=
         (h127 univ fun a : h100=>(h90 a.1∩h122).encard).symm.trans_le (ENat.toENNReal_mono h126)
       exact (Finset.sum_coe_sort h100 fun a=>D34 (h90 a) α s).ge.trans h128
     · simp [Set.indicator_of_notMem hq]
   calc 2*(μH[1] : Measure ℂ) (Γ_set N)
       ≤ 2*(μH[1] : Measure ℂ) ((⋃ a∈h100,h90 a)∪(h22∪endPts)) :=
         mul_le_mul_right (measure_mono hΓN_cov) 2
     _≤2*((μH[1] : Measure ℂ) (⋃ a∈h100,h90 a)+(μH[1] : Measure ℂ) (h22∪endPts)) :=
         mul_le_mul_right (measure_union_le _ _) 2
     _=2*(μH[1] : Measure ℂ) (⋃ a∈h100,h90 a):=by rw [h111,add_zero]
     _≤2 * ∑ a∈h100,(μH[1] : Measure ℂ) (h90 a) :=
         mul_le_mul_right (measure_biUnion_finset_le _ _) 2
     _=∑ a∈h100,2*(μH[1] : Measure ℂ) (h90 a):=Finset.mul_sum _ _ _
     _≤∑ a∈h100,∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 (h90 a) α s :=
         Finset.sum_le_sum h112
     _=∑ a∈h100,∫⁻ q,B.indicator (fun q:ℝ × ℝ=>D34 (h90 a) q.1 q.2) q ∂μB :=
         Finset.sum_congr rfl fun a _=>h120 a
     _=∫⁻ q,∑ a∈h100,B.indicator (fun q:ℝ × ℝ=>D34 (h90 a) q.1 q.2) q ∂μB :=
         (lintegral_finset_sum h100 fun a _=>h118 a).symm
     _≤∫⁻ q,B.indicator (fun q:ℝ × ℝ=>D34 Γ q.1 q.2) q ∂μB :=
         lintegral_mono h121
     _=∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s:=hswap_Γ.symm
 have h129 : (μH[1] : Measure ℂ) h22=0:=D0 hbadPts_fin
 have hΓ_sub : Γ⊆(⋃ N:ℕ,Γ_set N)∪h22:=fun u hu=>by
   by_cases h : u∈h22
   · exact Or.inr h
   · exact Or.inl (hΓ_cov ⟨hu,h⟩)
 have h130 : Tendsto (fun N:ℕ=>2*(μH[1] : Measure ℂ) (Γ_set N)) atTop
     (𝓝 (2*(μH[1] : Measure ℂ) (⋃ N:ℕ,Γ_set N))) :=
   ENNReal.Tendsto.const_mul (tendsto_measure_iUnion_atTop hΓ_mono) (Or.inr ENNReal.ofNat_ne_top)
 have h131 : 2*(μH[1] : Measure ℂ) (⋃ N:ℕ,Γ_set N) ≤
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s :=
   le_of_tendsto h130 (Eventually.of_forall h50)
 calc 2*(μH[1] : Measure ℂ) Γ
     ≤ 2*(μH[1] : Measure ℂ) ((⋃ N:ℕ,Γ_set N)∪h22) :=
       mul_le_mul_right (measure_mono hΓ_sub) 2
   _≤2*((μH[1] : Measure ℂ) (⋃ N:ℕ,Γ_set N)+(μH[1] : Measure ℂ) h22) :=
       mul_le_mul_right (measure_union_le _ _) 2
   _=2*(μH[1] : Measure ℂ) (⋃ N:ℕ,Γ_set N):=by rw [h129,add_zero]
   _≤∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s:=h131
private noncomputable def D48 (c:ℂ) (j:ℕ) (α s:ℝ):ℝ[X] :=
 ∑ m∈range (j+1),
   C (c*exp ((α:ℂ)*I)^j*I ^ m *
     (s:ℂ)^(j-m)*((Nat.choose j m:ℕ):ℂ)).re*X^m
private lemma D49 (c:ℂ) (j:ℕ) (α s t:ℝ) :
   (D48 c j α s).eval t =
     (c*(((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))^j).re:=by
 dsimp [D48]
 rw [eval_finsetSum]
 simp_rw [eval_mul,eval_C,eval_pow,eval_X]
 have h0 : (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))^j =
     ∑ m∈range (j+1),
       (exp ((α:ℂ)*I)^j*I ^ m*(s:ℂ)^(j-m) *
         ((Nat.choose j m:ℕ):ℂ))*((t^m:ℝ):ℂ):=by
   rw [mul_pow,add_comm (s:ℂ) ((t:ℂ)*I),add_pow,Finset.sum_mul]
   refine Finset.sum_congr rfl fun m _=>?_
   rw [mul_pow,Complex.ofReal_pow]
   ring
 rw [h0,Finset.mul_sum,Complex.re_sum]
 refine Finset.sum_congr rfl fun m _=>?_
 have h1 : ∀ z:ℂ,(z*((t^m:ℝ):ℂ)).re=z.re*t^m:=fun z=>by
   rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
 rw [← h1]
 congr 1
 ring
private lemma D50 (c:ℂ) (j:ℕ) (α s:ℝ) :
   (D48 c j α s).natDegree≤j:=by
 refine (natDegree_sum_le _ _).trans ?_
 rw [Finset.fold_max_le]
 refine ⟨Nat.zero_le j,fun m hm=>?_⟩
 have h0 : m < j+1:=Finset.mem_range.mp hm
 exact (natDegree_C_mul_X_pow_le _ m).trans (Nat.lt_succ_iff.mp h0)
private lemma D51 (c:ℂ) (j:ℕ) (α s:ℝ) {m:ℕ} (hm : m≤j) :
   (D48 c j α s).coeff m =
     (c*exp ((α:ℂ)*I)^j*I ^ m *
       (s:ℂ)^(j-m)*((Nat.choose j m:ℕ):ℂ)).re:=by
 dsimp [D48]
 rw [finsetSum_coeff]
 have h0 : m∈range (j+1):=Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
 rw [Finset.sum_eq_single m]
 · rw [coeff_C_mul_X_pow,if_pos rfl]
 · intro r _ hrm
   rw [coeff_C_mul_X_pow,if_neg hrm.symm]
 · intro h1; exact absurd h0 h1
private lemma D52 (c:ℂ) (j:ℕ) (α s:ℝ) :
   (D48 c j α s).coeff j =
     (c*exp ((α:ℂ)*I)^j*I ^ j).re:=by
 rw [D51 c j α s le_rfl]
 simp
private noncomputable def D53 (Q:ℂ[X]) (μ α s:ℝ):ℝ[X] :=
 (∑ j∈range (Q.natDegree+1),D48 (Q.coeff j) j α s)-C μ
private lemma D54 (Q:ℂ[X]) (μ α s t:ℝ) :
   (D53 Q μ α s).eval t =
     (Q.eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))).re-μ:=by
 dsimp [D53]
 rw [eval_sub,eval_C,eval_finsetSum]
 simp_rw [D49]
 rw [← Complex.re_sum]
 congr 2
 rw [Polynomial.eval_eq_sum_range]
private lemma D55 (n:ℕ) (α:ℝ) :
   (exp ((α:ℂ)*I)^n*I ^ n).re =
     cos ((n:ℝ)*(α+π/2)):=by
 have hI : I=exp (((π/2:ℝ):ℂ)*I):=by
   rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
     Real.cos_pi_div_two,Real.sin_pi_div_two]
   simp
 nth_rw 2 [hI]
 rw [← mul_pow,← Complex.exp_add,← Complex.exp_nat_mul]
 have h0 : (n:ℂ)*((α:ℂ)*I+((π/2:ℝ):ℂ)*I) =
     (((n:ℝ)*(α+π/2):ℝ):ℂ)*I:=by
   push_cast; ring
 rw [h0,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_re,Complex.ofReal_re,
   Complex.re_ofReal_mul,Complex.I_re,mul_zero,add_zero]
private lemma D56 {Q:ℂ[X]} {n:ℕ} (hn : 1≤n)
   (hQm : Q.Monic) (hQd : Q.natDegree=n) (μ α s:ℝ) :
   (D53 Q μ α s).coeff n=cos ((n:ℝ)*(α+π/2)):=by
 dsimp [D53]
 rw [coeff_sub,finsetSum_coeff,hQd]
 have h0 : ∑ j∈range (n+1),(D48 (Q.coeff j) j α s).coeff n =
     (D48 (Q.coeff n) n α s).coeff n:=by
   refine Finset.sum_eq_single n ?_ ?_
   · intro j hj hjn
     have h1 : j < n:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
     exact Polynomial.coeff_eq_zero_of_natDegree_lt ((D50 _ _ _ _).trans_lt h1)
   · intro h2; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h2
 have h3 : n≠0:=by omega
 rw [h0,← hQd,hQm.coeff_natDegree,D52,one_mul,hQd,
   D55,Polynomial.coeff_C_ne_zero h3,sub_zero]
private lemma D57 {Q:ℂ[X]} {n:ℕ} (hQd : Q.natDegree=n)
   (μ α s:ℝ) : (D53 Q μ α s).natDegree≤n:=by
 dsimp [D53]
 refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
 refine (natDegree_sum_le _ _).trans ?_
 rw [Finset.fold_max_le,hQd]
 refine ⟨Nat.zero_le n,fun j hj=>?_⟩
 exact (D50 _ _ _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
private lemma D58 {Q:ℂ[X]} {n:ℕ} (hn : 1≤n)
   (hQm : Q.Monic) (hQd : Q.natDegree=n) (μ α s:ℝ)
   (hcos : cos ((n:ℝ)*(α+π/2))≠0) :
   D53 Q μ α s≠0:=by
 intro h0
 have hc:=congrArg (fun f:ℝ[X]=>f.coeff n) h0
 rw [D56 hn hQm hQd,coeff_zero] at hc
 exact hcos hc
private lemma D59 {Q:ℂ[X]} {n:ℕ} (hn : 1≤n)
   (hQm : Q.Monic) (hQd : Q.natDegree=n) {μ α s:ℝ}
   (hcos : cos ((n:ℝ)*(α+π/2))≠0) :
   D34 {u:ℂ | (Q.eval u).re=μ} α s≤(n:ℝ≥0∞):=by
 dsimp [D34]
 rw [D37]
 let P:=D53 Q μ α s
 have h0 : P≠0:=D58 hn hQm hQd μ α s hcos
 have h3 : P.natDegree≤n:=D57 hQd μ α s
 have h4 : {t:ℝ | ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I) ∈
     {u:ℂ | (Q.eval u).re=μ}}⊆(P.roots.toFinset:Set ℝ):=by
   intro t ht
   rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots h0,IsRoot]
   change P.eval t=0
   rw [D54,sub_eq_zero]
   exact ht
 have h5 : {t:ℝ | ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I) ∈
     {u:ℂ | (Q.eval u).re=μ}}.encard≤(n:ℕ∞):=by
   refine (Set.encard_mono h4).trans ?_
   rw [Set.encard_coe_eq_coe_finsetCard]
   have h1 : P.roots.toFinset.card≤P.roots.card:=Multiset.toFinset_card_le _
   have h2 : P.roots.card≤P.natDegree:=Polynomial.card_roots' P
   exact_mod_cast (h1.trans (h2.trans h3))
 simpa using ENat.toENNReal_mono h5
private lemma D60 (n:ℕ) (hn : 1≤n) (a b:ℝ) :
   {α∈Icc a b | cos ((n:ℝ)*(α+π/2))=0}.Finite:=by
 have h0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 let h3:ℤ:=⌊((n:ℝ)*(a+π/2))/π-1⌋
 let h4:ℤ:=⌈((n:ℝ)*(b+π/2))/π+1⌉
 let F:Finset ℝ:=(Finset.Icc h3 h4).image
   fun k:ℤ=>((2*(k:ℝ)+1)*π/2)/(n:ℝ)-π/2
 refine F.finite_toSet.subset fun α ⟨hα,hcos⟩=>?_
 rw [Real.cos_eq_zero_iff] at hcos
 rcases hcos with ⟨k,hk⟩
 have hα_eq : α=((2*(k:ℝ)+1)*π/2)/(n:ℝ)-π/2:=by
   field_simp [h0]; linarith
 rename_bvar z→z
 have h5 : h3≤k:=by
   refine Int.floor_le_iff.mpr ?_
   have h1 : (n:ℝ)*(a+π/2)≤(2*(k:ℝ)+1)*π/2:=by
     rw [← hk]; exact mul_le_mul_of_nonneg_left (by linarith [hα.1]) (by positivity)
   have h2 : ((n:ℝ)*(a+π/2))/π-1≤(k:ℝ):=by
     rw [sub_le_iff_le_add,div_le_iff₀ Real.pi_pos]
     linarith [Real.pi_pos]
   exact_mod_cast h2.trans_lt (lt_add_one _)
 have h6 : k≤h4:=by
   refine Int.le_ceil_iff.mpr ?_
   have h1 : (2*(k:ℝ)+1)*π/2≤(n:ℝ)*(b+π/2):=by
     rw [← hk]; exact mul_le_mul_of_nonneg_left (by linarith [hα.2]) (by positivity)
   have h2 : (k:ℝ)≤((n:ℝ)*(b+π/2))/π+1:=by
     rw [← sub_le_iff_le_add,le_div_iff₀ Real.pi_pos]
     linarith [Real.pi_pos]
   exact_mod_cast (sub_one_lt _).trans_le h2
 rw [Finset.mem_coe,Finset.mem_image]
 exact ⟨k,Finset.mem_Icc.mpr ⟨h5,h6⟩,hα_eq.symm⟩
private lemma D61 {P:ℝ[X]} (hP : P≠0) :
   {t:ℝ | P.IsRoot t}.encard≤{t:ℝ | P.derivative.IsRoot t}.encard+1:=by
 classical
 have hfin_P : {t:ℝ | P.IsRoot t}.Finite:=P.roots.toFinset.finite_toSet.subset fun t ht=>by
   rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hP]; exact ht
 let S:=hfin_P.toFinset
 by_cases h0 : S.card≤1
 · have h1 : {t:ℝ | P.IsRoot t}.encard≤1:=by
     rw [← hfin_P.coe_toFinset,Set.encard_coe_eq_coe_finsetCard]
     exact_mod_cast h0
   exact h1.trans le_add_self
 · have h2 : 2≤S.card:=by omega
   let xs:=S.sort (·≤·)
   have h3 : xs.SortedLT:=S.sortedLT_sort
   have h4 : 2≤xs.length:=by simpa [xs,Finset.length_sort] using h2
   have h5 : ∀ i:Fin (xs.length-1),∃ c∈Ioo (xs[i.1]) (xs[i.1+1]),
       P.derivative.IsRoot c:=by
     intro i
     have h6 : xs[i.1] < xs[i.1+1] :=
       (D31 h3 (i:=⟨i.1,by omega⟩) (j:=⟨i.1+1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))
     have hr1 : P.IsRoot xs[i.1] :=
       (hfin_P.mem_toFinset.mp ((Finset.mem_sort (r:=(·≤·))).mp (List.get_mem xs ⟨i.1,by omega⟩)))
     have hr2 : P.IsRoot xs[i.1+1] :=
       (hfin_P.mem_toFinset.mp ((Finset.mem_sort (r:=(·≤·))).mp (List.get_mem xs ⟨i.1+1,by omega⟩)))
     obtain ⟨c,h14,h15⟩:=exists_deriv_eq_zero h6 P.continuous.continuousOn
       (by simpa [IsRoot] using hr1.trans hr2.symm)
     refine ⟨c,h14,?_⟩
     change P.derivative.eval c=0
     rw [← P.deriv]
     exact h15
   choose c h14 hc_root using h5
   rename_bvar z→z
   have h7 : Function.Injective c:=by
     intro i j hij
     by_contra hne
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h6 | h6
     · have h8 : xs[i.1+1]≤xs[j.1] :=
         if heq : i.1+1=j.1 then by simp [heq] else
           ((D31 h3 (i:=⟨i.1+1,by omega⟩) (j:=⟨j.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
       have hci:=h14 i
       have hcj:=h14 j
       rw [hij] at hci
       linarith [hci.2,hcj.1]
     · have h8 : xs[j.1+1]≤xs[i.1] :=
         if heq : j.1+1=i.1 then by simp [heq] else
           ((D31 h3 (i:=⟨j.1+1,by omega⟩) (j:=⟨i.1,by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))).le
       have hci:=h14 i
       have hcj:=h14 j
       rw [hij] at hci
       linarith [hci.1,hcj.2]
   have h9 : (Finset.univ.image c:Set ℝ)⊆{t:ℝ | P.derivative.IsRoot t}:=by
     intro t ht
     rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨i,_,rfl⟩
     exact hc_root i
   have h10 : ((xs.length-1:ℕ):ℕ∞)≤{t:ℝ | P.derivative.IsRoot t}.encard:=by
     have h11 : (Finset.univ.image c).card=xs.length-1:=by
       rw [Finset.card_image_of_injective _ h7,Finset.card_univ,Fintype.card_fin]
     rw [← h11,← Set.encard_coe_eq_coe_finsetCard]
     exact Set.encard_mono h9
   have h12 : S.card=xs.length:=by simp [xs]
   rw [← hfin_P.coe_toFinset,Set.encard_coe_eq_coe_finsetCard]
   change (S.card:ℕ∞)≤_
   rw [h12]
   have h13 : ((xs.length:ℕ):ℕ∞)=((xs.length-1:ℕ):ℕ∞)+1:=by
     exact_mod_cast (by omega : xs.length=xs.length-1+1)
   rw [h13]
   exact add_le_add_left h10 1
private lemma D62 {P:ℝ[X]} :
   ∀ k:ℕ,derivative^[k] P≠0 →
     {t:ℝ | P.IsRoot t}.encard≤{t:ℝ | (derivative^[k] P).IsRoot t}.encard+k:=by
 intro k hk
 induction k generalizing P with
 | zero=>simp
 | succ k ih =>
   have h1 : P≠0:=by
     intro h0
     rw [h0] at hk
     simp at hk
   have h2:=D61 h1
   have h3 : derivative^[k] P.derivative≠0:=by
     simpa [Function.iterate_succ_apply] using hk
   have h4:=ih h3
   calc {t:ℝ | P.IsRoot t}.encard
       ≤ {t:ℝ | P.derivative.IsRoot t}.encard+1:=h2
     _≤({t:ℝ | (derivative^[k] P.derivative).IsRoot t}.encard+k)+1 :=
         add_le_add_left h4 1
     _={t:ℝ | (derivative^[k+1] P).IsRoot t}.encard+(k+1:ℕ):=by
         rw [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_assoc]
private lemma D63 {ι : Type*} (S:Finset ι) (f : ι→ℝ[X]) (k:ℕ) :
   derivative^[k] (∑ i∈S,f i)=∑ i∈S,derivative^[k] (f i):=by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [Function.iterate_succ_apply',ih,Polynomial.derivative_sum]
   refine Finset.sum_congr rfl fun i _=>?_
   rw [Function.iterate_succ_apply']
private lemma D64 (P R:ℝ[X]) (k:ℕ) :
   derivative^[k] (P-R)=derivative^[k] P-derivative^[k] R:=by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [Function.iterate_succ_apply',ih,Polynomial.derivative_sub,
     Function.iterate_succ_apply',Function.iterate_succ_apply']
private lemma D65 (a:ℝ) (P:ℝ[X]) (k:ℕ) :
   derivative^[k] (C a*P)=C a*derivative^[k] P:=by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [Function.iterate_succ_apply',ih,Polynomial.derivative_C_mul,Function.iterate_succ_apply']
private lemma D66 (c:ℂ) {j k:ℕ} (hjk : j < k) (α s:ℝ) :
   derivative^[k] (D48 c j α s)=0 :=
 Polynomial.iterate_derivative_eq_zero ((D50 c j α s).trans_lt hjk)
private lemma D67 (c:ℂ) (k:ℕ) (α s:ℝ) :
   derivative^[k] (D48 c k α s) =
     C ((k.factorial:ℝ)*(c*exp ((α:ℂ)*I)^k*I ^ k).re):=by
 dsimp [D48]
 rw [D63]
 rw [Finset.sum_eq_single k]
 · rw [D65,Polynomial.iterate_derivative_X_pow_eq_C_mul,
     Nat.sub_self,pow_zero,mul_one,pow_zero,mul_one,Nat.descFactorial_self,← Polynomial.C_mul]
   congr 1
   simp [mul_comm]
 · intro m hm hmk
   have h0 : m < k:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmk
   rw [D65,Polynomial.iterate_derivative_X_pow_eq_C_mul,
     Nat.descFactorial_eq_zero_iff_lt.mpr h0]
   simp
 · intro h1; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h1
private lemma D68 (c:ℂ) (j k:ℕ) (α s t:ℝ) :
   (derivative^[k] (D48 c j α s)).eval t =
     ∑ r∈range (j+1-k),
       ((Nat.descFactorial (r+k) k:ℝ) *
         (c*exp ((α:ℂ)*I)^j*I ^ (r+k) *
           (s:ℂ)^(j-(r+k))*((Nat.choose j (r+k):ℕ):ℂ)).re)*t^r:=by
 dsimp [D48]
 rw [D63,eval_finsetSum]
 by_cases h1 : j < k
 · have h0 : j+1-k=0:=by omega
   rw [h0,Finset.sum_range_zero]
   refine Finset.sum_eq_zero fun m hm=>?_
   have h2 : m < k:=(Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans_lt h1
   rw [D65,Polynomial.iterate_derivative_X_pow_eq_C_mul,
     Nat.descFactorial_eq_zero_iff_lt.mpr h2]
   simp
 · have h3 : k≤j:=Nat.le_of_not_lt h1
   have h4 : range (j+1) =
       range k∪(range (j+1-k)).image (fun r=>r+k):=by
     ext m
     simp only [Finset.mem_union,Finset.mem_range,Finset.mem_image]
     constructor
     · intro hm
       by_cases h5 : m < k
       · exact Or.inl h5
       · refine Or.inr ⟨m-k,by omega,by omega⟩
     · rintro (hm | ⟨r,hr,rfl⟩) <;> omega
   have h6 : Disjoint (range k) ((range (j+1-k)).image (fun r=>r+k)):=by
     rw [Finset.disjoint_left]
     intro m hm1 hm2
     rw [Finset.mem_range] at hm1
     rcases Finset.mem_image.mp hm2 with ⟨r,_,rfl⟩
     omega
   rw [h4,Finset.sum_union h6]
   have h7 : ∑ m∈range k,
       (derivative^[k] (C (c*exp ((α:ℂ)*I)^j*I ^ m *
         (s:ℂ)^(j-m)*((Nat.choose j m:ℕ):ℂ)).re*X^m)).eval t=0:=by
     refine Finset.sum_eq_zero fun m hm=>?_
     rw [Finset.mem_range] at hm
     rw [D65,Polynomial.iterate_derivative_X_pow_eq_C_mul,
       Nat.descFactorial_eq_zero_iff_lt.mpr hm]
     simp
   rw [h7,zero_add,Finset.sum_image (fun r₁ _ r₂ _ h=>by omega)]
   refine Finset.sum_congr rfl fun r _=>?_
   rw [D65,Polynomial.iterate_derivative_X_pow_eq_C_mul,
     Nat.add_sub_cancel]
   simp only [eval_mul,eval_C,eval_pow,eval_X]; ring
private lemma D69 (z₀:ℂ) (hz : z₀≠0) (k:ℕ) (hk : 1≤k) (a b:ℝ) :
   {α∈Icc a b | (z₀*exp ((k:ℂ)*(α:ℂ)*I)).re=0}.Finite:=by
 have h0 : (k:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 let θ:=z₀.arg
 have h3 : z₀=(‖z₀‖:ℂ)*exp ((θ:ℂ)*I) :=
   (Complex.norm_mul_exp_arg_mul_I z₀).symm
 have hnorm_pos : 0 < ‖z₀‖:=norm_pos_iff.mpr hz
 have h4 : ∀ α:ℝ,(z₀*exp ((k:ℂ)*(α:ℂ)*I)).re =
     ‖z₀‖*cos (θ+(k:ℝ)*α):=by
   intro α
   conv_lhs=>rw [h3,mul_assoc,← Complex.exp_add]
   have h5 : (θ:ℂ)*I+(k:ℂ)*(α:ℂ)*I =
       (((θ+(k:ℝ)*α:ℝ):ℂ))*I:=by push_cast; ring
   rw [h5,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.re_ofReal_mul,Complex.add_re,
     Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,add_zero]
 let h6:ℤ:=⌊(θ+(k:ℝ)*a)/π-1⌋
 rename_bvar z→z
 let h7:ℤ:=⌈(θ+(k:ℝ)*b)/π+1⌉
 let F:Finset ℝ:=(Finset.Icc h6 h7).image
   fun m:ℤ=>((2*(m:ℝ)+1)*π/2-θ)/(k:ℝ)
 refine F.finite_toSet.subset fun α ⟨hα,hre⟩=>?_
 rw [h4,mul_eq_zero,or_iff_right hnorm_pos.ne',Real.cos_eq_zero_iff] at hre
 rcases hre with ⟨m,hm⟩
 have hα_eq : α=((2*(m:ℝ)+1)*π/2-θ)/(k:ℝ):=by
   field_simp [h0]; linarith
 have h8 : h6≤ m:=by
   refine Int.floor_le_iff.mpr ?_
   have h1 : θ+(k:ℝ)*a≤(2*(m:ℝ)+1)*π/2:=by
     rw [← hm]; linarith [mul_le_mul_of_nonneg_left hα.1 (by positivity : (0:ℝ)≤k)]
   have h2 : (θ+(k:ℝ)*a)/π-1≤(m:ℝ):=by
     rw [sub_le_iff_le_add,div_le_iff₀ Real.pi_pos]
     linarith [Real.pi_pos]
   exact_mod_cast h2.trans_lt (lt_add_one _)
 have h9 : m≤h7:=by
   refine Int.le_ceil_iff.mpr ?_
   have h1 : (2*(m:ℝ)+1)*π/2≤θ+(k:ℝ)*b:=by
     rw [← hm]; linarith [mul_le_mul_of_nonneg_left hα.2 (by positivity : (0:ℝ)≤k)]
   have h2 : (m:ℝ)≤(θ+(k:ℝ)*b)/π+1:=by
     rw [← sub_le_iff_le_add,le_div_iff₀ Real.pi_pos]
     linarith [Real.pi_pos]
   exact_mod_cast (sub_one_lt _).trans_le h2
 rw [Finset.mem_coe,Finset.mem_image]
 exact ⟨m,Finset.mem_Icc.mpr ⟨h8,h9⟩,hα_eq.symm⟩
private lemma D70 {m:ℕ} (hm0 : 0 < m) (hme : Even m) (θ:ℝ) :
   ∫ α in (0:ℝ)..π,cos ((m:ℝ)*α+θ)=0:=by
 have h0 : (m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm0.ne'
 rw [intervalIntegral.integral_comp_mul_add (fun x=>cos x) h0 θ,
   mul_zero,zero_add,integral_cos]
 rcases hme with ⟨r,rfl⟩
 have h1 : (↑(r+r):ℝ)*π+θ=θ+((2*(r:ℤ):ℤ):ℝ)*π:=by
   push_cast; ring
 rw [h1,Real.sin_add_int_mul_pi]
 have h2 : (-1:ℝ)^(2*(r:ℤ))=1:=by
   rw [zpow_mul]; simp
 rw [h2,one_mul,sub_self,smul_zero]
set_option maxHeartbeats 6400000 in
private lemma D71{n:ℕ} (hn : 3≤n) {Q:ℂ[X]}
   (hQm : Q.Monic) (hQd : Q.natDegree=n) (hQ0 : Q.coeff 0=0)
   (hQn1 : Q.coeff (n-1)=0) (hQne : Q≠X^n) (μ:ℝ) :
   ∃ α₁ α₂ s₀:ℝ,0 < α₁∧α₁ < α₂∧α₂ < π∧0 < s₀ ∧
     (∀ α∈Icc α₁ α₂,cos ((n:ℝ)*(α+π/2))≠0) ∧
     (∀ α∈Icc α₁ α₂,∀ s∈Icc (-s₀) s₀,
       D34 {u:ℂ | (Q.eval u).re=μ} α s≤((n-1:ℕ):ℝ≥0∞)):=by
 have h5 : ∃ j∈range (n-1),Q.coeff j≠0:=by
   by_contra hall
   push_neg at hall
   apply hQne
   ext j
   rw [Polynomial.coeff_X_pow]
   rcases lt_trichotomy j n with hj | rfl | hj
   · rw [if_neg hj.ne]
     by_cases h6 : j=n-1
     · exact h6 ▸ hQn1
     · exact hall j (Finset.mem_range.mpr (by omega))
   · rw [if_pos rfl,← hQd,hQm.coeff_natDegree]
   · rw [if_neg hj.ne',Polynomial.coeff_eq_zero_of_natDegree_lt (hQd ▸ hj)]
 let nz:=(range (n-1)).filter (fun j=>Q.coeff j≠0)
 have h7 : nz.Nonempty:=by
   rcases h5 with ⟨j,hj,hcj⟩
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,hcj⟩⟩
 let k:=nz.max' h7
 have h8 : k∈nz:=Finset.max'_mem nz h7
 have h9 : k < n-1:=Finset.mem_range.mp (Finset.mem_filter.mp h8).1
 rename_bvar z→z
 have h10 : Q.coeff k≠0:=(Finset.mem_filter.mp h8).2
 have h11 : 1≤k:=by
   by_contra hk0
   have : k=0:=by omega
   rw [this] at h10
   exact h10 hQ0
 have h12 : ∀ j,k < j→j < n→Q.coeff j=0:=by
   intro j hkj hjn
   by_cases h6 : j=n-1
   · exact h6 ▸ hQn1
   · by_contra hne
     have h13 : j∈nz:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hne⟩
     have hle:=Finset.le_max' nz j h13
     omega
 let h15:ℝ→ℝ:=fun α=>(Nat.descFactorial n k:ℝ)*cos ((n:ℝ)*(α+π/2))
 let h16:ℝ→ℝ:=fun α=>(k.factorial:ℝ)*(Q.coeff k*I ^ k*exp ((k:ℂ)*(α:ℂ)*I)).re
 have h17 : ∀ α s:ℝ,derivative^[k] (D53 Q μ α s) =
     derivative^[k] (D48 1 n α s)+C (h16 α):=by
   intro α s
   dsimp [D53]
   rw [D64,D63]
   have h18 : 1≤k:=h11
   have hC0 : derivative^[k] (C μ)=0:=by
     have hk1 : k=(k-1)+1:=by omega
     rw [hk1,Function.iterate_succ_apply,Polynomial.derivative_C,iterate_derivative_zero]
   rw [hC0,sub_zero,hQd]
   have h21 : range (n+1)=insert n (insert k ((range (n+1)).filter fun j=>j≠n∧j≠k)):=by
     ext j
     simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_range]
     constructor
     · intro hj; by_cases h1 : j=n <;> by_cases h2 : j=k <;> tauto
     · rintro (rfl | rfl | ⟨hj,_⟩) <;> omega
   have hkn : n≠k:=by omega
   rw [h21,Finset.sum_insert (by simp [hkn]),Finset.sum_insert (by simp),← hQd,hQm.coeff_natDegree,
     hQd,D67]
   have h23 : ∑ j∈(range (n+1)).filter (fun j=>j≠n∧j≠k),
       derivative^[k] (D48 (Q.coeff j) j α s)=0:=by
     refine Finset.sum_eq_zero fun j hj=>?_
     have hj':=Finset.mem_filter.mp hj
     have h24 : j < n+1:=Finset.mem_range.mp hj'.1
     rcases lt_or_gt_of_ne hj'.2.2 with hjk | hkj
     · exact D66 (Q.coeff j) hjk α s
     · have h25 : j < n:=by omega
       rw [h12 j hkj h25]
       simp [D48]
   rw [h23,add_zero]
   congr 1
   dsimp [h16]
   rw [← Complex.exp_nat_mul,← mul_assoc]
   congr 3; ring
 rename_bvar z→z
 have h26 : ∀ α:ℝ,h16 α=(k.factorial:ℝ)*‖Q.coeff k*I ^ k‖ *
     cos ((k:ℝ)*α+(Q.coeff k*I ^ k).arg):=by
   intro α
   dsimp [h16]
   set z₀:=Q.coeff k*I ^ k
   have hz₀ : z₀=(‖z₀‖:ℂ)*exp ((z₀.arg:ℂ)*I) :=
     (Complex.norm_mul_exp_arg_mul_I z₀).symm
   conv_lhs=>rw [hz₀,mul_assoc,← Complex.exp_add]
   have h28 : (z₀.arg:ℂ)*I+(k:ℂ)*(α:ℂ)*I =
       (((k:ℝ)*α+z₀.arg:ℝ):ℂ)*I:=by push_cast; ring
   rw [h28,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.re_ofReal_mul,Complex.add_re,
     Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,add_zero]; ring
 have h29 : {α∈Icc (0:ℝ) π | h15 α=0 ∨ h16 α=0}.Finite:=by
   have h1 : {α∈Icc (0:ℝ) π | h15 α=0}.Finite:=by
     have h30 : (Nat.descFactorial n k:ℝ)≠0 :=
       Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
     simpa [h15,h30] using D60 n (by omega) 0 π
   have h2 : {α∈Icc (0:ℝ) π | h16 α=0}.Finite:=by
     have h31 : (k.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
     have hz₀ : Q.coeff k*I ^ k≠0:=mul_ne_zero h10 (pow_ne_zero _ Complex.I_ne_zero)
     simpa [h16,h31] using D69 (Q.coeff k*I ^ k) hz₀ k h11 0 π
   exact (h1.union h2).subset fun α ⟨hα,h⟩=>h.elim (fun ha=>Or.inl ⟨hα,ha⟩) (fun hb=>Or.inr ⟨hα,hb⟩)
 have hcont_A : Continuous h15:=by
   dsimp [h15]
   exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const)))
 have hcont_B : Continuous h16:=by
   rw [funext h26]
   exact continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
 have hex_α0 : ∃ α₀∈Ioo (0:ℝ) π,h15 α₀≠0∧h16 α₀≠0 ∧
     (Even (n-k)→0 < h15 α₀*h16 α₀):=by
   by_cases hev : Even (n-k)
   · have h33 : ∫ α in (0:ℝ)..π,h15 α*h16 α=0:=by
       have h34 : ∀ α:ℝ,h15 α*h16 α =
           ((Nat.descFactorial n k:ℝ)*(k.factorial:ℝ)*‖Q.coeff k*I ^ k‖/2) *
             (cos (((n+k:ℕ):ℝ)*α+((n:ℝ)*(π/2)+(Q.coeff k*I ^ k).arg)) +
              cos (((n-k:ℕ):ℝ)*α+((n:ℝ)*(π/2)-(Q.coeff k*I ^ k).arg))):=fun α=>by
         rw [h26 α]; dsimp [h15]
         set a:=(n:ℝ)*(α+π/2); set b:=(k:ℝ)*α+(Q.coeff k*I ^ k).arg
         have h35 : 2*cos a*cos b=cos (a+b)+cos (a-b):=by rw [Real.cos_add a b,Real.cos_sub a b]; ring
         have h36 : a+b=((n+k:ℕ):ℝ)*α+((n:ℝ)*(π/2)+(Q.coeff k*I ^ k).arg):=by dsimp [a,b]; push_cast; ring
         have h37 : a-b=((n-k:ℕ):ℝ)*α+((n:ℝ)*(π/2)-(Q.coeff k*I ^ k).arg):=by
           dsimp [a,b]; rw [Nat.cast_sub (by omega)]; ring
         rw [← h36,← h37,← h35]; ring
       simp_rw [h34]
       have hi : ∀ c d:ℝ,IntervalIntegrable (fun x=>cos (c*x+d)) volume 0 π:=fun c d=>Continuous.intervalIntegrable (by fun_prop) _ _
       rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi _ _) (hi _ _)]
       have h38 : Even (n+k):=by rcases hev with ⟨r,hr⟩; exact ⟨r+k,by omega⟩
       rw [D70 (by omega) h38,D70 (by omega) hev]; simp
     have h39 : ∃ α₀∈Ioo (0:ℝ) π,0 < h15 α₀*h16 α₀:=by
       by_contra hle; push_neg at hle
       have hcont_AB : Continuous (fun α:ℝ=>h15 α*h16 α):=hcont_A.mul hcont_B
       have h40 : ∀ α∈Icc (0:ℝ) π,h15 α*h16 α≤0:=fun α hα=>by
         by_cases h0 : α=0
         · subst h0; exact le_of_tendsto (hcont_AB.continuousAt.mono_left nhdsWithin_le_nhds)
             (mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun t ht=>hle t ht)
         · by_cases hpi : α=π
           · subst hpi; exact le_of_tendsto (hcont_AB.continuousAt.mono_left nhdsWithin_le_nhds)
               (mem_of_superset (Ioo_mem_nhdsLT Real.pi_pos) fun t ht=>hle t ht)
           · exact hle α ⟨lt_of_le_of_ne hα.1 (Ne.symm h0),lt_of_le_of_ne hα.2 hpi⟩
       have h42 : ∫ α in (0:ℝ)..π,(- (h15 α*h16 α))=0:=by
         rw [intervalIntegral.integral_neg,h33,neg_zero]
       have h43 : ∀ α∈Ioc (0:ℝ) π,- (h15 α*h16 α)=0 :=
         Measure.eqOn_Ioc_of_ae_eq _ ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae Real.pi_pos.le
           (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>neg_nonneg.mpr (h40 t (Ioc_subset_Icc_self ht)))
           (hcont_AB.neg.intervalIntegrable _ _)).mp h42) hcont_AB.neg.continuousOn continuous_zero.continuousOn
       obtain ⟨α₁,hα₁_oo,hα₁_not⟩:=(Set.Ioo_infinite Real.pi_pos |>.diff h29).nonempty
       exact (fun hmul : h15 α₁*h16 α₁=0=>hα₁_not ⟨Ioo_subset_Icc_self hα₁_oo,mul_eq_zero.mp hmul⟩)
         (neg_eq_zero.mp (h43 α₁ (Ioo_subset_Ioc_self hα₁_oo)))
     obtain ⟨α₀,hα₀_oo,hpos⟩:=h39
     exact ⟨α₀,hα₀_oo,left_ne_zero_of_mul hpos.ne',right_ne_zero_of_mul hpos.ne',fun _=>hpos⟩
   · obtain ⟨α₀,hα₀_oo,hα₀_not⟩:=((Set.Ioo_infinite Real.pi_pos).diff h29).nonempty
     have hne_AB : h15 α₀≠0∧h16 α₀≠0:=by
       constructor <;> intro h <;> apply hα₀_not <;> exact ⟨Ioo_subset_Icc_self hα₀_oo,by simp [h]⟩
     exact ⟨α₀,hα₀_oo,hne_AB.1,hne_AB.2,fun h=>absurd h hev⟩
 obtain ⟨α₀,hα₀_oo,hA0,hB0,h124⟩:=hex_α0
 rename_bvar z→z
 have hex_δα : ∃ δα > 0,α₀-δα > 0∧α₀+δα < π ∧
     (∀ α∈Icc (α₀-δα) (α₀+δα),|h15 α₀| / 2≤|h15 α|∧0 < h15 α*h15 α₀) ∧
     (∀ α∈Icc (α₀-δα) (α₀+δα),|h16 α₀| / 2≤|h16 α|∧0 < h16 α*h16 α₀):=by
   have hev1 : ∀ᶠ α in 𝓝 α₀,α∈Ioo (0:ℝ) π:=IsOpen.mem_nhds isOpen_Ioo hα₀_oo
   have hev2 : ∀ᶠ α in 𝓝 α₀,|h15 α₀| / 2 < |h15 α|∧0 < h15 α*h15 α₀:=by
     have ha1 : Tendsto (fun α=>|h15 α|) (𝓝 α₀) (𝓝 |h15 α₀|):=hcont_A.norm.continuousAt
     have ha2 : Tendsto (fun α=>h15 α*h15 α₀) (𝓝 α₀) (𝓝 (h15 α₀*h15 α₀)) :=
       (hcont_A.mul continuous_const).continuousAt
     exact (ha1.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hA0)))).and
       (ha2.eventually (lt_mem_nhds (mul_self_pos.mpr hA0)))
   have h44 : ∀ᶠ α in 𝓝 α₀,|h16 α₀| / 2 < |h16 α|∧0 < h16 α*h16 α₀:=by
     have hb1 : Tendsto (fun α=>|h16 α|) (𝓝 α₀) (𝓝 |h16 α₀|):=hcont_B.norm.continuousAt
     have hb2 : Tendsto (fun α=>h16 α*h16 α₀) (𝓝 α₀) (𝓝 (h16 α₀*h16 α₀)) :=
       (hcont_B.mul continuous_const).continuousAt
     exact (hb1.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hB0)))).and
       (hb2.eventually (lt_mem_nhds (mul_self_pos.mpr hB0)))
   obtain ⟨δα,hδα_pos,h125⟩:=Metric.mem_nhds_iff.mp (hev1.and (hev2.and h44))
   refine ⟨δα/2,half_pos hδα_pos,?_,?_,?_,?_⟩
   · have:=(@h125 (α₀-δα/2) (mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith))).1
     exact this.1
   · have:=(@h125 (α₀+δα/2) (mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith))).1
     exact this.2
   · intro α hα
     have h45 : α∈ball α₀ δα:=mem_ball.mpr (by
       rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hα.1,hα.2])
     have h:=(h125 h45).2.1
     exact ⟨h.1.le,h.2⟩
   · intro α hα
     have h45 : α∈ball α₀ δα:=mem_ball.mpr (by
       rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hα.1,hα.2])
     have h:=(h125 h45).2.2
     exact ⟨h.1.le,h.2⟩
 obtain ⟨δα,hδα_pos,hα1_pos,hα2_pi,h126,h127⟩:=hex_δα
 let α₁:=α₀-δα
 let α₂:=α₀+δα
 let c_n:ℝ:=∑ r∈range (n-k),
   (Nat.descFactorial (r+k) k:ℝ)*(Nat.choose n (r+k):ℝ)+1
 have h46 : 0 < c_n:=add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _=>mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) one_pos
 rename_bvar z→z
 let h47:ℝ:=∑ r∈range (n-k-1),
   (Nat.descFactorial (r+(k+1)) (k+1):ℝ)*(Nat.choose n (r+(k+1)):ℝ)+1
 have h48 : 0 < h47:=add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _=>mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) one_pos
 let h49:ℝ:=(Nat.descFactorial n k:ℝ)+1
 have h50 : ∀ α:ℝ,|h15 α|≤h49:=fun α=>by
   dsimp [h15,h49]
   rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
   have hc : |cos ((n:ℝ)*(α+π/2))|≤1:=Real.abs_cos_le_one _
   linarith [mul_le_of_le_one_right (Nat.cast_nonneg (Nat.descFactorial n k)) hc]
 let δ₀:ℝ:=min 1 ((|h16 α₀| / (8*h49))^((1:ℝ)/((n-k:ℕ):ℝ)))
 have hδ₀_pos : 0 < δ₀:=lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
 rename_bvar z→z
 have hδ₀_le1 : δ₀≤1:=min_le_left _ _
 have hδ₀_pow : h49*δ₀^(n-k)≤|h16 α₀| / 8:=by
   have hle : δ₀≤(|h16 α₀| / (8*h49))^((1:ℝ)/((n-k:ℕ):ℝ)):=min_le_right _ _
   have hnk : ((n-k:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have hX : 0≤|h16 α₀| / (8*h49):=by positivity
   have h51 : δ₀^(n-k)≤|h16 α₀| / (8*h49):=(pow_le_pow_left₀ hδ₀_pos.le hle (n-k)).trans_eq (by
     rw [← Real.rpow_natCast,← Real.rpow_mul hX,one_div_mul_cancel hnk,Real.rpow_one])
   calc h49*δ₀^(n-k)≤h49*(|h16 α₀| / (8*h49)) :=
         mul_le_mul_of_nonneg_left h51 (by positivity)
     _=|h16 α₀| / 8:=by have : h49≠0:=(by positivity); field_simp
 let s₀:ℝ:=min (min (δ₀/2) 1)
   (min (|h16 α₀| / (8*(c_n+1)))
     (min (|h15 α₀| * δ₀^(n-k)/(8*(c_n+1)))
       (((n-k:ℕ):ℝ) * |h15 α₀| * δ₀^(n-k-1)/(8*(h47+1)))))
 have h52 : 0 < s₀:=lt_min (lt_min (half_pos hδ₀_pos) one_pos) (lt_min (div_pos (abs_pos.mpr hB0) (by linarith))
   (lt_min (div_pos (mul_pos (abs_pos.mpr hA0) (pow_pos hδ₀_pos _)) (by linarith))
     (div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (abs_pos.mpr hA0)) (pow_pos hδ₀_pos _)) (by linarith))))
 have h53 : s₀≤1:=(min_le_left _ _).trans (min_le_right _ _)
 have hs₀_le_δ : s₀≤δ₀/2:=(min_le_left _ _).trans (min_le_left _ _)
 rename_bvar z→z
 have h54 : ∀ α s t:ℝ,
     (derivative^[k] (D48 1 n α s)).eval t =
       h15 α*t^(n-k) +
       ∑ r∈range (n-k),
         ((Nat.descFactorial (r+k) k:ℝ) *
           (exp ((α:ℂ)*I)^n*I ^ (r+k) *
             (s:ℂ)^(n-(r+k))*((Nat.choose n (r+k):ℕ):ℂ)).re)*t^r:=by
   intro α s t
   rw [D68,show n+1-k=(n-k)+1 by omega,
     Finset.sum_range_succ,add_comm]
   congr 1
   · rw [show n-k+k=n by omega,Nat.sub_self,pow_zero,mul_one,
       Nat.choose_self,Nat.cast_one,mul_one,one_mul,D55]
   · refine Finset.sum_congr rfl fun r _=>by simp
 have h55 : ∀ (m:ℕ) (C_m:ℝ),k≤ m→m < n →
     (∑ r∈range (n-m),(Nat.descFactorial (r+m) m:ℝ)*(Nat.choose n (r+m):ℝ))+1≤C_m →
     ∀ α s t:ℝ, |s| ≤ s₀ →
       |∑ r∈range (n-m),((Nat.descFactorial (r+m) m:ℝ) *
           (exp ((α:ℂ)*I)^n*I ^ (r+m) *
             (s:ℂ)^(n-(r+m))*((Nat.choose n (r+m):ℕ):ℂ)).re)*t^r| ≤
         |s| * C_m*(max 1 |t|)^(n-m-1):=fun m C_m hkm hmn hCm α s t hs=>by
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   have h56 : ∀ r∈range (n-m),
       |((Nat.descFactorial (r+m) m:ℝ) *
         (exp ((α:ℂ)*I)^n*I ^ (r+m) *
           (s:ℂ)^(n-(r+m))*((Nat.choose n (r+m):ℕ):ℂ)).re)*t^r| ≤
         ((Nat.descFactorial (r+m) m:ℝ)*(Nat.choose n (r+m):ℝ))*(|s| * (max 1 |t|)^(n-m-1)):=fun r hr=>by
     have h57 : r < n-m:=Finset.mem_range.mp hr
     have h58:=Complex.abs_re_le_norm (exp ((α:ℂ)*I)^n*I ^ (r+m) *
       (s:ℂ)^(n-(r+m))*((Nat.choose n (r+m):ℕ):ℂ))
     simp only [norm_mul,norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow,Complex.norm_I,
       Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,one_mul] at h58
     have h59 : |s| ^ (n-(r+m))≤|s| :=
       (pow_le_pow_of_le_one (abs_nonneg s) (hs.trans h53) (by omega : 1≤n-(r+m))).trans (pow_one _).le
     have h60 : |t| ^ r≤(max 1 |t|)^(n-m-1) :=
       (pow_le_pow_left₀ (abs_nonneg t) (le_max_right _ _) r).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))
     rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
     calc _≤(Nat.descFactorial (r+m) m:ℝ)*(|s| ^ (n-(r+m))*(Nat.choose n (r+m):ℝ)) * |t| ^ r:=by gcongr
       _≤(Nat.descFactorial (r+m) m:ℝ)*(|s| * (Nat.choose n (r+m):ℝ))*(max 1 |t|)^(n-m-1):=by gcongr
       _=_:=by ring
   calc ∑ r∈range (n-m),_≤∑ r∈range (n-m),
           ((Nat.descFactorial (r+m) m:ℝ)*(Nat.choose n (r+m):ℝ))*(|s| * (max 1 |t|)^(n-m-1)) :=
         Finset.sum_le_sum h56
     _=(∑ r∈range (n-m),(Nat.descFactorial (r+m) m:ℝ)*(Nat.choose n (r+m):ℝ)) *
           (|s| * (max 1 |t|)^(n-m-1)):=by rw [← Finset.sum_mul]
     _≤C_m*(|s| * (max 1 |t|)^(n-m-1)):=by gcongr; linarith
     _=|s| * C_m*(max 1 |t|)^(n-m-1):=by ring
 have h61 : ∀ m:ℕ,1≤ m→∀ t:ℝ,δ₀≤|t|→(max 1 |t|)^(m-1)≤|t| ^ m/δ₀^m:=fun m hm t ht=>by
   by_cases ht1 : |t|≤1
   · rw [max_eq_left ht1,one_pow,le_div_iff₀ (pow_pos hδ₀_pos _),one_mul]; exact pow_le_pow_left₀ hδ₀_pos.le ht _
   · rw [not_le] at ht1; rw [max_eq_right ht1.le,le_div_iff₀ (pow_pos hδ₀_pos _)]
     calc |t| ^ (m-1)*δ₀^m≤|t| ^ (m-1)*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hδ₀_pos.le hδ₀_le1) (pow_nonneg (abs_nonneg t) _)
       _≤|t| ^ (m-1) * |t|:=mul_le_mul_of_nonneg_left ht1.le (pow_nonneg (abs_nonneg t) _)
       _=|t| ^ m:=by rw [← pow_succ,show m-1+1=m by omega]
 have h62 : ∀ α s t:ℝ, |s| ≤ s₀ →
     |(derivative^[k] (D48 1 n α s)).eval t-h15 α*t^(n-k)| ≤
       |s| * c_n*(max 1 |t|)^(n-k-1):=fun α s t hs=>by
   rw [h54,add_sub_cancel_left]
   exact h55 k c_n le_rfl (by omega) le_rfl α s t hs
 refine ⟨α₁,α₂,s₀,hα1_pos,by dsimp [α₁,α₂]; linarith,hα2_pi,h52,?_,?_⟩
 · intro α hα
   have h63 : h15 α≠0:=fun h0=>by
     have:=(h126 α hα).1
     rw [h0,abs_zero] at this
     have : 0 < |h15 α₀| / 2:=by positivity
     linarith
   intro h64
   apply h63
   simp [h15,h64]
 · intro α hα s hs
   have h65 : cos ((n:ℝ)*(α+π/2))≠0:=fun h64=>by
     have h0:=(h126 α hα).1
     have h1 : h15 α=0:=by simp [h15,h64]
     rw [h1,abs_zero] at h0
     have hpos : 0 < |h15 α₀| / 2:=by positivity
     linarith
   dsimp [D34]
   rw [D37]
   let P:=D53 Q μ α s
   have h66 : P≠0:=D58 (by omega) hQm hQd μ α s h65
   have h67 : {t:ℝ | ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I) ∈
       {u:ℂ | (Q.eval u).re=μ}}={t:ℝ | P.IsRoot t}:=by
     ext t; change _↔P.eval t=0; rw [D54,sub_eq_zero]; rfl
   rw [h67]
   have h68 : |s| ≤ s₀:=abs_le.mpr hs
   rename_bvar z→z
   have h69 : |h16 α₀| / 2≤|h16 α|:=(h127 α hα).1
   have h70 : |h15 α₀| / 2≤|h15 α|:=(h126 α hα).1
   have h71 : ∀ t∈Icc (-δ₀) δ₀,
       |(derivative^[k] P).eval t-h16 α|≤|h16 α₀| / 4:=by
     intro t ht
     rw [show derivative^[k] P =
         derivative^[k] (D48 1 n α s)+C (h16 α) from h17 α s,
       eval_add,eval_C,add_sub_cancel_right]
     have ht_abs : |t|≤δ₀:=abs_le.mpr ht
     have h72 : max 1 |t|=1:=max_eq_left (ht_abs.trans hδ₀_le1)
     have herr:=h62 α s t h68
     rw [h72,one_pow,mul_one] at herr
     have h1 : |h15 α*t^(n-k)|≤|h16 α₀| / 8:=by
       rw [abs_mul,abs_pow]
       calc |h15 α| * |t| ^ (n-k)≤h49*δ₀^(n-k):=by
             gcongr; exact h50 α
         _≤|h16 α₀| / 8:=hδ₀_pow
     have h2 : |s| * c_n≤|h16 α₀| / 8:=by
       have h73 : s₀≤|h16 α₀| / (8*(c_n+1)) :=
         (min_le_right _ _).trans (min_le_left _ _)
       calc |s| * c_n ≤ s₀*(c_n+1):=mul_le_mul h68 (le_add_of_nonneg_right zero_le_one) h46.le h52.le
         _≤(|h16 α₀| / (8*(c_n+1)))*(c_n+1):=mul_le_mul_of_nonneg_right h73 (add_pos h46 one_pos).le
         _=|h16 α₀| / 8:=by have : c_n+1≠0:=ne_of_gt (by linarith); field_simp
     calc |(derivative^[k] (D48 1 n α s)).eval t|
         ≤ |(derivative^[k] (D48 1 n α s)).eval t-h15 α*t^(n-k)| +
             |h15 α*t^(n-k)|:=by
           simpa using abs_sub_le _ (h15 α*t^(n-k)) 0
       _≤|s| * c_n+|h16 α₀| / 8:=add_le_add herr h1
       _≤|h16 α₀| / 4:=by linarith
   have h74 : ∀ t∈Icc (-δ₀) δ₀,
       (derivative^[k] P).eval t*h16 α > 0:=by
     intro t ht
     have h75:=h71 t ht
     have heq : (derivative^[k] P).eval t*h16 α =
         h16 α*h16 α+((derivative^[k] P).eval t-h16 α)*h16 α:=by ring
     rw [heq]
     have h1 : h16 α*h16 α=|h16 α| ^ 2:=by rw [sq_abs,sq]
     have h2 : |((derivative^[k] P).eval t-h16 α)*h16 α|≤(|h16 α₀| / 4) * |h16 α|:=by
       rw [abs_mul]; exact mul_le_mul_of_nonneg_right h75 (abs_nonneg _)
     have h3 : (|h16 α₀| / 4) * |h16 α|≤(|h16 α| / 2) * |h16 α|:=mul_le_mul_of_nonneg_right (by linarith [(h127 α hα).1]) (abs_nonneg _)
     rename_bvar z→z
     have h4 : |h16 α| ^ 2-(|h16 α| / 2) * |h16 α|=|h16 α| ^ 2/2:=by ring
     have hpos : 0 < |h16 α|:=by
       have h77 : 0 < |h16 α₀| / 2:=by positivity
       linarith
     nlinarith [abs_le.mp h2]
   by_cases hev : Even (n-k)
   · -- Even (n-k): derivative^[k] P has ZERO real roots everywhere!
     have hAB:=h124 hev
     have h78 : 0 < h15 α*h16 α:=by
       have h1:=(h126 α hα).2
       have h2:=(h127 α hα).2
       have h3 : (h15 α*h15 α₀)*(h16 α*h16 α₀) > 0:=mul_pos h1 h2
       have h4 : (h15 α*h16 α)*(h15 α₀*h16 α₀) > 0:=by linarith
       exact pos_of_mul_pos_left h4 hAB.le
     have h79 : ∀ t:ℝ,(derivative^[k] P).eval t≠0:=by
       intro t
       by_cases ht_sm : |t|≤δ₀
       · have hpos:=h74 t (abs_le.mp ht_sm)
         exact left_ne_zero_of_mul hpos.ne'
       · rw [not_le] at ht_sm
         have h80 : t^(n-k)=|t| ^ (n-k):=by
           rcases hev with ⟨m,hm⟩
           rw [hm,← two_mul,pow_mul,pow_mul,sq_abs]
         have herr:=h62 α s t h68
         have h81:=h61 (n-k) (by omega) t ht_sm.le
         have h73 : s₀≤|h15 α₀| * δ₀^(n-k)/(8*(c_n+1)) :=
           (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
         have h82 : |s| * c_n*(max 1 |t|)^(n-k-1)≤(|h15 α₀| / 8) * |t| ^ (n-k):=by
           calc |s| * c_n*(max 1 |t|)^(n-k-1)
               ≤ (s₀*(c_n+1))*(|t| ^ (n-k)/δ₀^(n-k)):=
               mul_le_mul (mul_le_mul h68 (le_add_of_nonneg_right zero_le_one) h46.le h52.le) h81 (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (mul_pos h52 (by linarith)).le
             _≤((|h15 α₀| * δ₀^(n-k)/(8*(c_n+1)))*(c_n+1)) *
                   (|t| ^ (n-k)/δ₀^(n-k)):=
               mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h73 (by linarith)) (div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_pos hδ₀_pos _).le)
             _=(|h15 α₀| / 8) * |t| ^ (n-k):=by
                 have h83 : c_n+1≠0:=(add_pos h46 one_pos).ne'
                 have hδp0 : δ₀^(n-k)≠0:=(pow_pos hδ₀_pos _).ne'
                 field_simp
         have h84 : (h15 α*t^(n-k))*h15 α≥(|h15 α₀| / 2)^2 * |t| ^ (n-k):=by
           rw [show h15 α*t^(n-k)*h15 α=|h15 α| ^ 2 * |t| ^ (n-k) by
             rw [h80,sq_abs]; ring]
           gcongr
         rename_bvar z→z
         have hsign_val : (derivative^[k] P).eval t*h15 α > 0:=by
           rw [show derivative^[k] P =
               derivative^[k] (D48 1 n α s)+C (h16 α) from h17 α s,
             eval_add,eval_C,add_mul]
           have h1 : ((derivative^[k] (D48 1 n α s)).eval t)*h15 α =
               (h15 α*t^(n-k))*h15 α +
                 ((derivative^[k] (D48 1 n α s)).eval t-h15 α*t^(n-k))*h15 α:=by
             ring
           have h85 : |((derivative^[k] (D48 1 n α s)).eval t-h15 α*t^(n-k))*h15 α| ≤
               (|h15 α₀| / 8) * |t| ^ (n-k) * |h15 α|:=by
             rw [abs_mul]; exact mul_le_mul_of_nonneg_right (herr.trans h82) (abs_nonneg _)
           have h86 : (|h15 α₀| / 8) * |t| ^ (n-k) * |h15 α|≤(|h15 α| / 4) * |t| ^ (n-k) * |h15 α|:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [(h126 α hα).1]) (pow_nonneg (abs_nonneg _) _)) (abs_nonneg _)
           have h87 : 0 < |t| ^ (n-k):=pow_pos (by linarith) _
           have h88 : 0 < |h15 α|:=by
             have h89 : 0 < |h15 α₀| / 2:=by positivity
             linarith
           have h90 : h15 α*t^(n-k)*h15 α=|h15 α| ^ 2 * |t| ^ (n-k):=by
             rw [h80,sq_abs]; ring
           nlinarith [abs_le.mp h85,h78]
         exact left_ne_zero_of_mul hsign_val.ne'
     have h91 : derivative^[k] P≠0:=fun h0=>by
       have:=h79 0; rw [h0,Polynomial.eval_zero] at this; exact this rfl
     have h92 : {t:ℝ | (derivative^[k] P).IsRoot t}=∅:=by
       ext t; simp [IsRoot,h79 t]
     have hcard:=D62 k h91
     rw [h92,Set.encard_empty,zero_add] at hcard
     exact (ENat.toENNReal_mono hcard).trans (by
       rw [ENat.toENNReal_coe]; exact_mod_cast (by omega : k≤n-1))
   · -- Odd (n-k): derivative^[k+1] P has strict sign on |t|≥δ₀,and derivative^[k] P nonzero on [-δ₀,δ₀]
     have h93 : Odd (n-k):=Nat.not_even_iff_odd.mp hev
     have h94 : Even (n-k-1):=by
       rcases h93 with ⟨m,hm⟩
       have hm1 : 1≤ m:=by omega
       exact ⟨m,by omega⟩
     have h96 : derivative^[k+1] P =
         derivative^[k+1] (D48 1 n α s):=by
       rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h17 α s,Polynomial.derivative_add,
         Polynomial.derivative_C,add_zero]
     have h97 : ∀ t:ℝ,
         (derivative^[k+1] (D48 1 n α s)).eval t =
           ((n-k:ℕ):ℝ)*h15 α*t^(n-k-1) +
           ∑ r∈range (n-k-1),
             ((Nat.descFactorial (r+(k+1)) (k+1):ℝ) *
               (exp ((α:ℂ)*I)^n*I ^ (r+(k+1)) *
                 (s:ℂ)^(n-(r+(k+1)))*((Nat.choose n (r+(k+1)):ℕ):ℂ)).re)*t^r:=by
       intro t
       rw [D68,show n+1-(k+1)=(n-k-1)+1 by omega,
         Finset.sum_range_succ,add_comm]
       congr 1
       · rw [show n-k-1+(k+1)=n by omega,Nat.sub_self,pow_zero,mul_one,
           Nat.choose_self,Nat.cast_one,mul_one,one_mul,D55]
         have h30 : Nat.descFactorial n (k+1)=(n-k)*Nat.descFactorial n k:=by
           rw [Nat.descFactorial_succ,mul_comm]
         rw [h30,Nat.cast_mul]
         dsimp [h15]
         ring
       · refine Finset.sum_congr rfl fun r _=>by simp
     have h98 : ∀ t:ℝ,
         |(derivative^[k+1] (D48 1 n α s)).eval t -
             ((n-k:ℕ):ℝ)*h15 α*t^(n-k-1)| ≤
           |s| * h47*(max 1 |t|)^(n-k-2):=fun t=>by
       rw [h97,add_sub_cancel_left]
       exact h55 (k+1) h47 (by omega) (by omega) le_rfl α s t h68
     have h99 : ∀ t:ℝ,δ₀≤|t| →
         (derivative^[k+1] P).eval t*h15 α > 0:=fun t ht=>by
       rw [h96]
       have h100 : t^(n-k-1)=|t| ^ (n-k-1):=by
         rcases h94 with ⟨m,hm⟩; rw [hm,← two_mul,pow_mul,pow_mul,sq_abs]
       have h101 : 3≤n-k:=by
         rcases h93 with ⟨m,hm⟩; have : m≠0:=fun hm0=>by subst hm0; omega
         omega
       have h81:=h61 (n-k-1) (by omega) t ht
       have h73 : s₀≤((n-k:ℕ):ℝ) * |h15 α₀| * δ₀^(n-k-1)/(8*(h47+1)) :=
         (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
       have h82 : |s| * h47*(max 1 |t|)^(n-k-2) ≤
           (((n-k:ℕ):ℝ) * |h15 α₀| / 8) * |t| ^ (n-k-1):=by
         calc |s| * h47*(max 1 |t|)^(n-k-2)
             ≤ (s₀*(h47+1))*(|t| ^ (n-k-1)/δ₀^(n-k-1)):=
               mul_le_mul (mul_le_mul h68 (le_add_of_nonneg_right zero_le_one) h48.le h52.le) (by rw [show n-k-2=n-k-1-1 by omega]; exact h81) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (mul_pos h52 (by linarith)).le
           _≤((((n-k:ℕ):ℝ) * |h15 α₀| * δ₀^(n-k-1)/(8*(h47+1)))*(h47+1)) *
                 (|t| ^ (n-k-1)/δ₀^(n-k-1)):=
               mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h73 (by linarith)) (div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_pos hδ₀_pos _).le)
           _=(((n-k:ℕ):ℝ) * |h15 α₀| / 8) * |t| ^ (n-k-1):=by
               have h83 : h47+1≠0:=(add_pos h48 one_pos).ne'
               have hδp0 : δ₀^(n-k-1)≠0:=(pow_pos hδ₀_pos _).ne'
               field_simp
       have herr_t:=h98 t
       rename_bvar z→z
       have h85 : |((derivative^[k+1] (D48 1 n α s)).eval t -
           ((n-k:ℕ):ℝ)*h15 α*t^(n-k-1))*h15 α| ≤
           (((n-k:ℕ):ℝ) * |h15 α₀| / 8) * |t| ^ (n-k-1) * |h15 α|:=by
         rw [abs_mul]; exact mul_le_mul_of_nonneg_right (herr_t.trans h82) (abs_nonneg _)
       have h90 : (((n-k:ℕ):ℝ)*h15 α*t^(n-k-1))*h15 α =
           ((n-k:ℕ):ℝ) * |h15 α| ^ 2 * |t| ^ (n-k-1):=by
         rw [h100,sq_abs]; ring
       have h102 : (derivative^[k+1] (D48 1 n α s)).eval t*h15 α =
           (((n-k:ℕ):ℝ)*h15 α*t^(n-k-1))*h15 α +
           ((derivative^[k+1] (D48 1 n α s)).eval t -
             ((n-k:ℕ):ℝ)*h15 α*t^(n-k-1))*h15 α:=by ring
       rw [h102,h90]
       have h87 : 0 < |t| ^ (n-k-1):=pow_pos (by linarith) _
       have h88 : 0 < |h15 α|:=by
         have h89 : 0 < |h15 α₀| / 2:=by positivity
         linarith
       have h103 : (0:ℝ) < (n-k:ℕ):=by exact_mod_cast (by omega : 0 < n-k)
       rename_bvar z→z
       have h86 : (((n-k:ℕ):ℝ) * |h15 α₀| / 8) * |t| ^ (n-k-1) * |h15 α| ≤
           (((n-k:ℕ):ℝ) * |h15 α| / 4) * |t| ^ (n-k-1) * |h15 α|:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left (h126 α hα).1 h103.le]) (pow_nonneg (abs_nonneg _) _)) (abs_nonneg _)
       nlinarith [abs_le.mp h85,h86,mul_pos (mul_pos h103 (pow_pos h88 2)) h87]
     rename_bvar z→z
     let Q_k:=derivative^[k] P
     have h104 : Q_k≠0:=fun h0=>by
       have hpos:=h74 0 ⟨by linarith,by linarith⟩
       rw [show derivative^[k] P=Q_k from rfl,h0,Polynomial.eval_zero,zero_mul] at hpos
       exact lt_irrefl _ hpos
     have h105 : {t:ℝ | Q_k.IsRoot t}.Subsingleton:=by
       intro t₁ ht₁ t₂ ht₂
       by_contra hne
       wlog hlt : t₁ < t₂ generalizing t₁ t₂
       · exact this ht₂ ht₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
       have h106 : δ₀ < |t₁|:=by
         by_contra hle; rw [not_lt] at hle
         have hpos:=h74 t₁ (abs_le.mp hle)
         change Q_k.eval t₁=0 at ht₁
         rw [show derivative^[k] P=Q_k from rfl,ht₁,zero_mul] at hpos
         exact lt_irrefl _ hpos
       have h107 : δ₀ < |t₂|:=by
         by_contra hle; rw [not_lt] at hle
         have hpos:=h74 t₂ (abs_le.mp hle)
         change Q_k.eval t₂=0 at ht₂
         rw [show derivative^[k] P=Q_k from rfl,ht₂,zero_mul] at hpos
         exact lt_irrefl _ hpos
       have h108 : Q_k.derivative=derivative^[k+1] P :=
         (Function.iterate_succ_apply' derivative k P).symm
       have h109 : ∀ x y:ℝ,x < y→(∀ z∈Icc x y,δ₀≤|z|)→¬ (Q_k.IsRoot x∧Q_k.IsRoot y) :=
         fun x y hxy hz ⟨hx,hy⟩=>by
           obtain ⟨c,h128,h129⟩:=exists_deriv_eq_zero hxy Q_k.continuous.continuousOn
             (by simpa [IsRoot] using hx.trans hy.symm)
           have h110:=h99 c (hz c (Ioo_subset_Icc_self h128))
           rw [Q_k.deriv] at h129
           rw [← h108,h129,zero_mul] at h110
           exact lt_irrefl _ h110
       rcases lt_or_gt_of_ne (show t₁≠-δ₀ by intro h; rw [h,abs_neg,abs_of_pos hδ₀_pos] at h106; linarith) with ht1_neg | ht1_pos
       · rcases lt_or_gt_of_ne (show t₂≠δ₀ by intro h; rw [h,abs_of_pos hδ₀_pos] at h107; linarith) with ht2_lt | ht2_pos
         · have h111 : t₂ < -δ₀:=by rcases lt_or_gt_of_ne (show t₂≠-δ₀ by intro h; rw [h,abs_neg,abs_of_pos hδ₀_pos] at h107; linarith) with h | h <;> first | exact h | (exfalso; linarith [abs_lt.mpr ⟨h,ht2_lt⟩])
           exact h109 t₁ t₂ hlt (fun z hz=>by rw [abs_of_neg (by linarith [hz.2,h111])]; linarith [hz.2,h111]) ⟨ht₁,ht₂⟩
         · -- t₁ < -δ₀ and δ₀ < t₂: MVT contradiction on Q_k(-δ₀) and Q_k(δ₀)!
           obtain ⟨c₁,hc1_oo,h130⟩:=exists_hasDerivAt_eq_slope (fun t=>Q_k.eval t)
             (fun t=>Q_k.derivative.eval t) ht1_neg
             (fun t _=>Q_k.continuousAt.continuousWithinAt) (fun t _=>Q_k.hasDerivAt t)
           obtain ⟨c₂,hc2_oo,h131⟩:=exists_hasDerivAt_eq_slope (fun t=>Q_k.eval t)
             (fun t=>Q_k.derivative.eval t) ht2_pos
             (fun t _=>Q_k.continuousAt.continuousWithinAt) (fun t _=>Q_k.hasDerivAt t)
           have hs1:=h99 c₁ (by rw [abs_of_neg (by linarith [hc1_oo.2,hδ₀_pos])]; linarith [hc1_oo.2])
           have hs2:=h99 c₂ (by rw [abs_of_pos (by linarith [hc2_oo.1,hδ₀_pos])]; linarith [hc2_oo.1])
           rw [← h108,h130,show Q_k.eval t₁=0 from ht₁,sub_zero] at hs1
           rw [← h108,h131,show Q_k.eval t₂=0 from ht₂,zero_sub] at hs2
           have hd1 : 0 < -δ₀-t₁:=sub_pos.mpr ht1_neg
           have hd2 : 0 < t₂-δ₀:=sub_pos.mpr ht2_pos
           rename_bvar z→z
           have h114 : Q_k.eval (-δ₀)*h15 α > 0:=lt_of_lt_of_eq (mul_pos hs1 hd1) (by rw [mul_right_comm,div_mul_cancel₀ _ hd1.ne'])
           have hA_pos' : (-Q_k.eval δ₀)*h15 α > 0:=lt_of_lt_of_eq (mul_pos hs2 hd2) (by rw [mul_right_comm,div_mul_cancel₀ _ hd2.ne'])
           have hB1 : Q_k.eval (-δ₀)*h16 α > 0:=h74 (-δ₀) ⟨le_rfl,by linarith⟩
           have hB2 : Q_k.eval δ₀*h16 α > 0:=h74 δ₀ ⟨by linarith,le_rfl⟩
           have h117:=mul_pos h114 hA_pos'
           have h118:=mul_pos hB1 hB2
           rw [show (Q_k.eval (-δ₀)*h15 α)*((-Q_k.eval δ₀)*h15 α)=-(Q_k.eval (-δ₀)*Q_k.eval δ₀)*(h15 α)^2 by ring] at h117
           rw [show (Q_k.eval (-δ₀)*h16 α)*(Q_k.eval δ₀*h16 α)=(Q_k.eval (-δ₀)*Q_k.eval δ₀)*(h16 α)^2 by ring] at h118
           nlinarith [sq_nonneg (h15 α),sq_nonneg (h16 α)]
       · have h119 : δ₀ < t₁:=by rcases lt_or_gt_of_ne (show t₁≠δ₀ by intro h; rw [h,abs_of_pos hδ₀_pos] at h106; linarith) with h | h <;> first | exact h | (exfalso; linarith [abs_lt.mpr ⟨ht1_pos,h⟩])
         exact h109 t₁ t₂ hlt (fun z hz=>by rw [abs_of_pos (by linarith [hz.1,h119,hδ₀_pos])]; linarith [hz.1,h119]) ⟨ht₁,ht₂⟩
     have hcard:=D62 k h104
     have h120 : {t:ℝ | Q_k.IsRoot t}.encard≤1 :=
       Set.encard_le_one_iff_subsingleton.mpr h105
     have h121 : {t:ℝ | P.IsRoot t}.encard≤(1:ℕ∞)+k :=
       hcard.trans (add_le_add_left h120 k)
     exact (ENat.toENNReal_mono h121).trans (by
       rw [show (1:ℕ∞)+(k:ℕ∞)=((1+k:ℕ):ℕ∞) by push_cast; rfl,ENat.toENNReal_coe]
       exact_mod_cast (by omega : 1+k≤n-1))
private lemma D72 (a b:ℂ) :
   ∀ k:ℕ,‖a^k-b^k‖≤(k:ℝ)*(max ‖a‖ ‖b‖)^(k-1)*‖a-b‖:=by
 intro k
 induction k with
 | zero=>simp
 | succ k ih =>
   have h0 : a^(k+1)-b^(k+1)=(a-b)*a^k+b*(a^k-b^k):=by ring
   rw [h0]
   have hM : 0≤ max ‖a‖ ‖b‖:=le_max_of_le_left (norm_nonneg a)
   have h3 : ‖a‖≤ max ‖a‖ ‖b‖:=le_max_left _ _
   have h4 : ‖b‖≤ max ‖a‖ ‖b‖:=le_max_right _ _
   have h1 : ‖(a-b)*a^k‖≤(max ‖a‖ ‖b‖)^k*‖a-b‖:=by
     rw [norm_mul,norm_pow,mul_comm]
     exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg a) h3 k) (norm_nonneg _)
   have h2 : ‖b*(a^k-b^k)‖≤(k:ℝ)*(max ‖a‖ ‖b‖)^k*‖a-b‖:=by
     rw [norm_mul]
     calc ‖b‖*‖a^k-b^k‖
         ≤ max ‖a‖ ‖b‖*((k:ℝ)*(max ‖a‖ ‖b‖)^(k-1)*‖a-b‖) :=
           mul_le_mul h4 ih (norm_nonneg _) hM
       _=(k:ℝ)*(max ‖a‖ ‖b‖*(max ‖a‖ ‖b‖)^(k-1))*‖a-b‖:=by ring
       _≤(k:ℝ)*(max ‖a‖ ‖b‖)^k*‖a-b‖:=by
           rcases eq_or_ne k 0 with rfl | hk0
           · simp
           · rw [← pow_succ',show k-1+1=k by omega]
   calc ‖(a-b)*a^k+b*(a^k-b^k)‖
       ≤ ‖(a-b)*a^k‖+‖b*(a^k-b^k)‖:=norm_add_le _ _
     _≤(max ‖a‖ ‖b‖)^k*‖a-b‖+(k:ℝ)*(max ‖a‖ ‖b‖)^k*‖a-b‖:=add_le_add h1 h2
     _=((k+1:ℕ):ℝ)*(max ‖a‖ ‖b‖)^(k+1-1)*‖a-b‖:=by
         push_cast; try simp only [Nat.add_sub_cancel]
         ring
private lemma D73 {Q:ℂ[X]} {n:ℕ} (hn : 2≤n) (hQd : Q.natDegree≤n) :
   ∃ C_rem:ℝ,0≤C_rem∧∀ u₁ u₂:ℂ,∀ R:ℝ,1≤R→‖u₁‖≤R→‖u₂‖≤R →
     ‖Q.eval u₂-Q.eval u₁-Q.derivative.eval u₁*(u₂-u₁)‖ ≤
       C_rem*R^(n-2)*‖u₂-u₁‖^2:=by
 let C_rem:ℝ:=∑ i∈range n,((i+1:ℕ):ℝ)*(i:ℝ)*‖Q.coeff (i+1)‖
 refine ⟨C_rem,Finset.sum_nonneg fun i _=>by positivity,fun u₁ u₂ R hR hu1 hu2=>?_⟩
 let γ:ℝ→ℂ:=fun t=>u₁+(t:ℂ)*(u₂-u₁)
 let g:ℝ→ℂ:=fun t=>Q.eval (γ t)-Q.eval u₁-Q.derivative.eval u₁*((t:ℂ)*(u₂-u₁))
 have hγ_norm : ∀ t∈Icc (0:ℝ) 1,‖γ t‖≤R:=fun t ht=>by
   have h3 : γ t=((1-t:ℝ):ℂ)*u₁+(t:ℂ)*u₂:=by
     dsimp [γ]; push_cast; ring
   rw [h3]
   calc ‖((1-t:ℝ):ℂ)*u₁+(t:ℂ)*u₂‖
       ≤ ‖((1-t:ℝ):ℂ)*u₁‖+‖(t:ℂ)*u₂‖:=norm_add_le _ _
     _=(1-t)*‖u₁‖+t*‖u₂‖:=by
         rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
           Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
     _≤(1-t)*R+t*R :=
         add_le_add (mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr ht.2))
           (mul_le_mul_of_nonneg_left hu2 ht.1)
     _=R:=by ring
 have hγ_deriv : ∀ t:ℝ,HasDerivAt γ (u₂-u₁) t:=fun t=>by
   have h1 : HasDerivAt (fun s:ℝ=>(s:ℂ)*(u₂-u₁)) (u₂-u₁) t:=by
     simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (u₂-u₁)
   simpa [γ] using h1.const_add u₁
 have h4 : ∀ t∈Icc (0:ℝ) 1,
     HasDerivAt g ((Q.derivative.eval (γ t)-Q.derivative.eval u₁)*(u₂-u₁)) t:=by
   intro t _
   have h1 : HasDerivAt (fun s=>Q.eval (γ s)) (Q.derivative.eval (γ t)*(u₂-u₁)) t :=
     (Q.hasDerivAt (γ t)).comp t (hγ_deriv t)
   have h2 : HasDerivAt (fun s:ℝ=>Q.derivative.eval u₁*((s:ℂ)*(u₂-u₁)))
       (Q.derivative.eval u₁*(u₂-u₁)) t:=by
     have hlin : HasDerivAt (fun s:ℝ=>(s:ℂ)*(u₂-u₁)) (u₂-u₁) t:=by
       simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (u₂-u₁)
     exact hlin.const_mul (Q.derivative.eval u₁)
   exact ((h1.sub_const (Q.eval u₁)).sub h2).congr_deriv (by ring)
 rename_bvar z→z
 have h5 : ∀ t∈Icc (0:ℝ) 1,
     ‖(Q.derivative.eval (γ t)-Q.derivative.eval u₁)*(u₂-u₁)‖ ≤
       C_rem*R^(n-2)*‖u₂-u₁‖^2:=by
   intro t ht
   have h6 : Q.derivative.natDegree < n:=by
     have := Polynomial.natDegree_derivative_le Q
     omega
   have h8 : Q.derivative.eval (γ t)-Q.derivative.eval u₁ =
       ∑ i∈range n,((i+1:ℕ):ℂ)*Q.coeff (i+1)*((γ t)^i-u₁^i):=by
     rw [Polynomial.eval_eq_sum_range' h6 (γ t),Polynomial.eval_eq_sum_range' h6 u₁,
       ← Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun i _=>?_
     rw [coeff_derivative]
     push_cast
     ring
   rw [norm_mul,h8]
   have h9 : ‖∑ i∈range n,((i+1:ℕ):ℂ)*Q.coeff (i+1)*((γ t)^i-u₁^i)‖ ≤
       C_rem*R^(n-2)*‖u₂-u₁‖:=by
     refine (norm_sum_le _ _).trans ?_
     have h10 : ∀ i∈range n,
         ‖((i+1:ℕ):ℂ)*Q.coeff (i+1)*((γ t)^i-u₁^i)‖ ≤
           ((i+1:ℕ):ℝ)*(i:ℝ)*‖Q.coeff (i+1)‖*(R^(n-2)*‖u₂-u₁‖):=by
       intro i hi
       have h11 : i < n:=Finset.mem_range.mp hi
       rw [norm_mul,norm_mul,Complex.norm_natCast]
       have hp:=D72 (γ t) u₁ i
       have h12 : max ‖γ t‖ ‖u₁‖≤R:=max_le (hγ_norm t ht) hu1
       have h13 : ‖γ t-u₁‖≤‖u₂-u₁‖:=by
         have h3 : γ t-u₁=(t:ℂ)*(u₂-u₁):=by dsimp [γ]; ring
         rw [h3,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
         exact mul_le_of_le_one_left (norm_nonneg _) ht.2
       have h14 : (max ‖γ t‖ ‖u₁‖)^(i-1)≤R^(n-2):=by
         have hm0 : 0≤ max ‖γ t‖ ‖u₁‖:=le_max_of_le_left (norm_nonneg _)
         exact (pow_le_pow_left₀ hm0 h12 (i-1)).trans (pow_le_pow_right₀ hR (by omega : i-1≤n-2))
       calc ((i+1:ℕ):ℝ)*‖Q.coeff (i+1)‖*‖(γ t)^i-u₁^i‖
           ≤ ((i+1:ℕ):ℝ)*‖Q.coeff (i+1)‖*((i:ℝ)*(max ‖γ t‖ ‖u₁‖)^(i-1)*‖γ t-u₁‖):=by
             gcongr
         _≤((i+1:ℕ):ℝ)*‖Q.coeff (i+1)‖*((i:ℝ)*R^(n-2)*‖u₂-u₁‖):=by
             gcongr
         _=_:=by ring
     calc ∑ i∈range n,_≤∑ i∈range n,
             ((i+1:ℕ):ℝ)*(i:ℝ)*‖Q.coeff (i+1)‖*(R^(n-2)*‖u₂-u₁‖) :=
           Finset.sum_le_sum h10
       _=C_rem*(R^(n-2)*‖u₂-u₁‖):=by rw [← Finset.sum_mul]
       _=C_rem*R^(n-2)*‖u₂-u₁‖:=by ring
   calc ‖∑ i∈range n,((i+1:ℕ):ℂ)*Q.coeff (i+1)*((γ t)^i-u₁^i)‖*‖u₂-u₁‖
       ≤ (C_rem*R^(n-2)*‖u₂-u₁‖)*‖u₂-u₁‖:=mul_le_mul_of_nonneg_right h9 (norm_nonneg _)
     _=C_rem*R^(n-2)*‖u₂-u₁‖^2:=by ring
 have hc:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun t ht=>(h4 t ht).hasDerivWithinAt) h5 (left_mem_Icc.mpr zero_le_one)
   (right_mem_Icc.mpr zero_le_one)
 have h16 : g 1-g 0=Q.eval u₂-Q.eval u₁-Q.derivative.eval u₁*(u₂-u₁):=by
   dsimp [g,γ]; simp
 rw [h16,sub_zero,norm_one,mul_one] at hc
 exact hc
private noncomputable def D74 (n:ℕ) (m:Fin (2*n)):ℝ :=
 π/(2*(n:ℝ))+(m.1:ℝ)*π/(n:ℝ)
private lemma D75 {n:ℕ} (hn : 1≤n) (m:Fin (2*n)) :
   exp ((D74 n m:ℂ)*I)^n=((-1:ℂ)^m.1)*I:=by
 rw [← Complex.exp_nat_mul]
 have h0 : (n:ℂ)*((D74 n m:ℂ)*I) =
     (((π/2:ℝ):ℂ)*I)+(((m.1:ℕ):ℝ)*π:ℂ)*I:=by
   dsimp [D74]
   push_cast
   have h1 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   field_simp [h1]
 rw [h0,Complex.exp_add]
 have hI : exp (((π/2:ℝ):ℂ)*I)=I:=by
   rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
     Real.cos_pi_div_two,Real.sin_pi_div_two]
   simp
 have h2 : exp ((((m.1:ℕ):ℝ)*π:ℂ)*I)=(-1:ℂ)^m.1:=by
   rw [show (((m.1:ℕ):ℝ)*π:ℂ)*I=(m.1:ℂ)*((π:ℂ)*I) by
     push_cast; ring,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
 rw [hI,h2,mul_comm]
set_option maxHeartbeats 1600000 in
private lemma D76 {n:ℕ} (hn : 3≤n) {Q:ℂ[X]}
   (hQm : Q.Monic) (hQd : Q.natDegree=n) (hQ0 : Q.coeff 0=0) (hQn1 : Q.coeff (n-1)=0)
   (μ:ℝ) :
   ∃ (R_tail C_y C_d:ℝ) (y_tail:Fin (2*n)→ℝ→ℝ),
     4≤R_tail∧0 < C_y∧0 < C_d ∧
     (∀ m:Fin (2*n),∀ r:ℝ,R_tail/2≤ r →
       |y_tail m r|≤C_y/r∧|y_tail m r|≤1/2 ∧
       (Q.eval (exp ((D74 n m:ℂ)*I)*((r:ℂ)+(y_tail m r:ℂ)*I))).re=μ) ∧
     (∀ m:Fin (2*n),∀ r:ℝ,R_tail≤ r →
       let Qz:=Q.derivative.eval (exp ((D74 n m:ℂ)*I) *
         ((r:ℂ)+(y_tail m r:ℂ)*I))*exp ((D74 n m:ℂ)*I)
       Qz.im≠0∧HasDerivAt (y_tail m) (Qz.re/Qz.im) r∧|Qz.re/Qz.im|≤C_d/r^2) ∧
     (∀ u:ℂ,R_tail≤‖u‖→(Q.eval u).re=μ →
       ∃ m:Fin (2*n),∃ r:ℝ,R_tail/2≤ r ∧
         u=exp ((D74 n m:ℂ)*I)*((r:ℂ)+(y_tail m r:ℂ)*I) ∧
         ‖u‖-1≤ r∧r≤‖u‖):=by
 let ζ:Fin (2*n)→ℂ:=fun m=>exp ((D74 n m:ℂ)*I)
 have hζ_norm : ∀ m,‖ζ m‖=1:=fun m=>Complex.norm_exp_ofReal_mul_I _
 have hζ_pow : ∀ m,ζ m^n=((-1:ℂ)^m.1)*I:=D75 (by omega)
 have h4 : ∀ u:ℂ,Q.eval u =
     u^n+∑ j∈range (n-1),Q.coeff j*u^j:=by
   intro u
   rw [Polynomial.eval_eq_sum_range' (hQd ▸ Nat.lt_succ_self n),
     Finset.sum_range_succ,← hQd,hQm.coeff_natDegree,one_mul,hQd,
     show n=(n-1)+1 by omega,Finset.sum_range_succ,hQn1,zero_mul,add_zero,add_comm]
   simp only [Nat.sub_add_cancel (by omega : 1≤n)]
 have h5 : ∀ u:ℂ,Q.derivative.eval u =
     (n:ℂ)*u^(n-1) +
     ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*u^(j-1):=by
   intro u
   have h6 : Q.derivative.natDegree < n:=by
     have : 0 < Q.natDegree:=by omega
     exact (Polynomial.natDegree_derivative_lt this.ne').trans_le hQd.le
   rw [Polynomial.eval_eq_sum_range' h6 u]
   simp_rw [coeff_derivative]
   obtain ⟨p,rfl⟩ : ∃ p,n=p+2:=⟨n-2,by omega⟩
   have hc : Q.coeff (p+2)=1:=by rw [← hQd]; exact hQm.coeff_natDegree
   have e : p+2-1=p+1:=rfl
   rw [e] at hQn1 ⊢
   rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ' _ p,hc,hQn1]
   simp [hQ0]
   push_cast
   have hS : ∑ x∈range p,Q.coeff (x+1)*((x:ℂ)+1)*u^x=∑ x∈range p,((x:ℂ)+1)*Q.coeff (x+1)*u^x:=
     Finset.sum_congr rfl fun x _=>by ring
   rw [hS]; ring
 let M_Q:ℝ:=∑ j∈range (n-1),‖Q.coeff j‖+1
 rename_bvar z→z
 have h7 : 0 < M_Q:=by positivity
 let C_0:ℝ:=(M_Q+|μ|)/(n:ℝ)
 let h9:ℝ:=(n:ℝ)*(n-1:ℝ)*(2:ℝ)^(n-2)+(n:ℝ)*M_Q*(2:ℝ)^(n-3)
 let C_y:ℝ:=2*C_0+1
 obtain ⟨C_rem,h138,hRem⟩:=D73 (by omega : 2≤n) hQd.le
 let C_r:ℝ:=(n:ℝ)*((n-1:ℕ):ℝ)*C_y +
   (n:ℝ)*((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ)*(2:ℝ)^(n-3) +
   (n:ℝ)*M_Q*(2:ℝ)^(n-3)+1
 rename_bvar z→z
 let C_d:ℝ:=2*C_r/(n:ℝ)+1
 let h10:ℝ:=M_Q+|μ|
 let R_0:ℝ:=max 8 (max (8*C_0+4) (max (8*h9/(n:ℝ)+4)
   (max (8*C_y) (max (8*C_rem*(3:ℝ)^(n-2)/(n:ℝ)+4)
     (4*π*h10+4)))))
 let R_tail:ℝ:=2*R_0
 have h11 : 8≤R_0:=le_max_left _ _
 have h12 : 4≤R_tail:=by dsimp [R_tail]; linarith
 rename_bvar z→z
 let h13:Fin (2*n)→ℝ→ℝ→ℝ:=fun m r y =>
   (Q.eval (ζ m*((r:ℂ)+(y:ℂ)*I))).re-μ
 let h14:Fin (2*n)→ℝ:=fun m=>(-1:ℝ)^(m.1+1)/(n:ℝ)
 let h15:Fin (2*n)→ℝ→ℝ→ℝ:=fun m r y =>
   y-(h14 m/r^(n-1))*h13 m r y
 have h16 : ∀ m r,R_0≤ r→|h15 m r 0|≤C_0/r∧|h15 m r 0|≤1/4:=by
   intro m r hr
   have hr1 : 1≤ r:=by linarith
   have h18 : (ζ m*(r:ℂ))^n=(-1:ℂ)^m.1*I * (r:ℂ)^n:=by
     rw [mul_pow,hζ_pow m]
   have h19 : ((ζ m*(r:ℂ))^n).re=0:=by
     rw [h18]
     have h1 : (-1:ℂ)^m.1*I * (r:ℂ)^n =
         (((-1:ℝ)^m.1*r^n:ℝ):ℂ)*I:=by push_cast; ring
     rw [h1,Complex.mul_I_re,Complex.ofReal_im,neg_zero]
   have h20 : h13 m r 0 =
       (∑ j∈range (n-1),Q.coeff j*(ζ m*(r:ℂ))^j).re-μ:=by
     dsimp [h13]
     simp only [Complex.ofReal_zero,zero_mul,add_zero]
     rw [h4,Complex.add_re,h19,zero_add]
   have h21 : |h13 m r 0|≤(M_Q+|μ|)*r^(n-2):=by
     rw [h20]
     have h22 : |(∑ j∈range (n-1),Q.coeff j*(ζ m*(r:ℂ))^j).re| ≤
         M_Q*r^(n-2):=by
       refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
       have h23 : ∀ j∈range (n-1),
           ‖Q.coeff j*(ζ m*(r:ℂ))^j‖≤‖Q.coeff j‖*r^(n-2):=by
         intro j hj
         have h24 : j < n-1:=Finset.mem_range.mp hj
         rw [norm_mul,norm_pow,norm_mul,hζ_norm m,one_mul,Complex.norm_real,
           Real.norm_of_nonneg (by linarith)]
         exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : j≤n-2)) (norm_nonneg _)
       calc ∑ j∈range (n-1),_≤∑ j∈range (n-1),‖Q.coeff j‖*r^(n-2) :=
             Finset.sum_le_sum h23
         _=(∑ j∈range (n-1),‖Q.coeff j‖)*r^(n-2):=by rw [← Finset.sum_mul]
         _≤M_Q*r^(n-2):=by gcongr; dsimp [M_Q]; linarith
     have hμ_bd : |μ|≤|μ| * r^(n-2) :=
       le_mul_of_one_le_right (abs_nonneg μ) (one_le_pow₀ hr1)
     calc |(∑ j∈range (n-1),Q.coeff j*(ζ m*(r:ℂ))^j).re-μ|
         ≤ |(∑ j∈range (n-1),Q.coeff j*(ζ m*(r:ℂ))^j).re|+|μ|:=abs_sub _ _
       _≤M_Q*r^(n-2)+|μ| * r^(n-2):=add_le_add h22 hμ_bd
       _=(M_Q+|μ|)*r^(n-2):=by ring
   rename_bvar z→z
   have h25 : |h15 m r 0|=(1/((n:ℝ)*r^(n-1))) * |h13 m r 0|:=by
     dsimp [h15,h14]
     rw [zero_sub,abs_neg]
     simp only [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,Nat.abs_cast,abs_of_nonneg (by linarith : (0:ℝ)≤ r)]
     ring
   have h26 : |h15 m r 0|≤C_0/r:=by
     rw [h25]
     calc (1/((n:ℝ)*r^(n-1))) * |h13 m r 0|
         ≤ (1/((n:ℝ)*r^(n-1)))*((M_Q+|μ|)*r^(n-2)):=by gcongr
       _=((M_Q+|μ|)/(n:ℝ))/r:=by
           have hr0 : r≠0:=by linarith
           have hn0 : (n:ℝ)≠0:=by positivity
           rw [show n-1=(n-2)+1 by omega,pow_succ]
           field_simp
   have h29 : |h15 m r 0|≤1/4:=by
     have hC0 : 8*C_0≤ r:=le_trans (by
       have h1 : 8*C_0+4≤R_0:=by dsimp [R_0]; exact le_trans (le_max_left _ _) (le_max_right _ _)
       linarith) hr
     have : C_0/r≤1/8:=(div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
     linarith
   exact ⟨h26,h29⟩
 have h31 : ∀ (m:Fin (2*n)) (r y:ℝ),R_0≤ r→|y|≤1 →
     ‖∑ j∈range (n-1),(j:ℂ)*Q.coeff j*ζ m^j*((r:ℂ)+(y:ℂ)*I)^(j-1)‖ ≤
       (n:ℝ)*M_Q*(2:ℝ)^(n-3)*r^(n-3):=fun m r y hr hy=>by
   have hr1 : 1≤ r:=by linarith
   have h32 : ‖(r:ℂ)+(y:ℂ)*I‖≤2*r:=by
     calc ‖(r:ℂ)+(y:ℂ)*I‖≤ r+|y|:=by
           simpa [Complex.norm_real,abs_of_nonneg (by linarith : (0:ℝ)≤ r)] using norm_add_le (r:ℂ) ((y:ℂ)*I)
       _≤2*r:=by linarith
   refine (norm_sum_le _ _).trans ?_
   have h23 : ∀ j∈range (n-1),
       ‖(j:ℂ)*Q.coeff j*ζ m^j*((r:ℂ)+(y:ℂ)*I)^(j-1)‖ ≤
         (n:ℝ)*‖Q.coeff j‖*(2:ℝ)^(n-3)*r^(n-3):=fun j hj=>by
     have h24:=Finset.mem_range.mp hj
     rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_pow,hζ_norm m,one_pow,mul_one,norm_pow]
     have hp1 : ‖(r:ℂ)+(y:ℂ)*I‖^(j-1)≤(2*r)^(n-3) :=
       (pow_le_pow_left₀ (norm_nonneg _) h32 _).trans (pow_le_pow_right₀ (by linarith) (by omega : j-1≤n-3))
     calc (j:ℝ)*‖Q.coeff j‖*‖(r:ℂ)+(y:ℂ)*I‖^(j-1)
         ≤ (n:ℝ)*‖Q.coeff j‖*(2*r)^(n-3):=by gcongr; exact_mod_cast (by omega : j≤n)
       _=(n:ℝ)*‖Q.coeff j‖*(2:ℝ)^(n-3)*r^(n-3):=by rw [mul_pow]; ring
   calc ∑ j∈range (n-1),_≤∑ j∈range (n-1),
           (n:ℝ)*‖Q.coeff j‖*(2:ℝ)^(n-3)*r^(n-3):=Finset.sum_le_sum h23
     _=(n:ℝ)*(∑ j∈range (n-1),‖Q.coeff j‖)*(2:ℝ)^(n-3)*r^(n-3):=by
         simp_rw [← Finset.sum_mul,← Finset.mul_sum]
     _≤(n:ℝ)*M_Q*(2:ℝ)^(n-3)*r^(n-3):=by gcongr; dsimp [M_Q]; linarith
 have h34 : ∀ (m:Fin (2*n)) (r y:ℝ),
     Q.derivative.eval (ζ m*((r:ℂ)+(y:ℂ)*I))*ζ m -
         (n:ℂ)*ζ m^n*(r:ℂ)^(n-1) =
       (n:ℂ)*ζ m^n*(((r:ℂ)+(y:ℂ)*I)^(n-1)-(r:ℂ)^(n-1)) +
       ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*ζ m^j*((r:ℂ)+(y:ℂ)*I)^(j-1):=fun m r y=>by
   rw [h5 (ζ m*((r:ℂ)+(y:ℂ)*I)),add_mul,Finset.sum_mul]
   have h35 : (n:ℂ)*(ζ m*((r:ℂ)+(y:ℂ)*I))^(n-1)*ζ m =
       (n:ℂ)*ζ m^n*((r:ℂ)+(y:ℂ)*I)^(n-1):=by
     have e : ζ m^n=ζ m^(n-1)*ζ m:=by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]
     rw [mul_pow,e]; ring
   have h36 : ∑ j∈range (n-1),
         (j:ℂ)*Q.coeff j*(ζ m*((r:ℂ)+(y:ℂ)*I))^(j-1)*ζ m =
       ∑ j∈range (n-1),
         (j:ℂ)*Q.coeff j*ζ m^j*((r:ℂ)+(y:ℂ)*I)^(j-1):=by
     refine Finset.sum_congr rfl fun j _=>?_
     rcases eq_or_ne j 0 with rfl | hj0 <;> [simp; (rw [mul_pow,show ζ m^j=ζ m^(j-1)*ζ m from by rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)]]; ring)]
   rw [h35,h36]; ring
 rename_bvar z→z
 have h37 : ∀ (m:Fin (2*n)) (r y:ℝ),R_0≤ r→|y|≤1 →
     ‖Q.derivative.eval (ζ m*((r:ℂ)+(y:ℂ)*I))*ζ m -
         (n:ℂ)*ζ m^n*(r:ℂ)^(n-1)‖≤h9*r^(n-2):=fun m r y hr hy=>by
   have hr1 : 1≤ r:=by linarith
   let u:=(r:ℂ)+(y:ℂ)*I
   have h38 : ‖u‖≤2*r:=by
     calc ‖u‖≤ r+|y|:=by
           simpa [u,Complex.norm_real,abs_of_nonneg (by linarith : (0:ℝ)≤ r)] using norm_add_le (r:ℂ) ((y:ℂ)*I)
       _≤2*r:=by linarith
   have h39 : ‖u^(n-1)-(r:ℂ)^(n-1)‖≤(n-1:ℝ)*(2:ℝ)^(n-2)*r^(n-2):=by
     have hp:=D72 u (r:ℂ) (n-1)
     have h40 : ‖(r:ℂ)‖≤2*r:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : (0:ℝ)≤ r)]; linarith
     have h41 : max ‖u‖ ‖(r:ℂ)‖≤2*r:=max_le h38 h40
     have h42 : ‖u-(r:ℂ)‖≤1:=by
       dsimp [u]; rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact hy
     calc ‖u^(n-1)-(r:ℂ)^(n-1)‖
         ≤ ((n-1:ℕ):ℝ)*(max ‖u‖ ‖(r:ℂ)‖)^(n-1-1)*‖u-(r:ℂ)‖:=hp
       _≤(n-1:ℝ)*(2*r)^(n-2)*1:=by
         have hn1 : (1:ℝ)≤ n:=by exact_mod_cast (by omega : 1≤n)
         rw [show n-1-1=n-2 by omega,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
         exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) h41 _) (by linarith)) h42 (norm_nonneg _) (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
       _=(n-1:ℝ)*(2:ℝ)^(n-2)*r^(n-2):=by rw [mul_pow,mul_one]; ring
   rw [h34 m r y]
   have h1 : ‖(n:ℂ)*ζ m^n*(u^(n-1)-(r:ℂ)^(n-1))‖ ≤
       (n:ℝ)*(n-1:ℝ)*(2:ℝ)^(n-2)*r^(n-2):=by
     rw [norm_mul,norm_mul,norm_pow,hζ_norm m,one_pow,mul_one,Complex.norm_natCast]
     exact (mul_le_mul_of_nonneg_left h39 (Nat.cast_nonneg n)).trans_eq (by ring)
   have h2 : ‖∑ j∈range (n-1),(j:ℂ)*Q.coeff j*ζ m^j*u^(j-1)‖ ≤
       (n:ℝ)*M_Q*(2:ℝ)^(n-3)*r^(n-2) :=
     (h31 m r y hr hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by positivity))
   exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [h9]; ring))
 let h43:Fin (2*n)→ℝ→ℝ→ℝ:=fun m r y =>
   1+(h14 m/r^(n-1))*(Q.derivative.eval (ζ m*((r:ℂ)+(y:ℂ)*I))*ζ m).im
 have hT_deriv' : ∀ m r,R_0≤ r→∀ y∈Icc (-1:ℝ) 1,
     HasDerivAt (h15 m r) (h43 m r y) y ∧
     |h43 m r y|≤(h9/(n:ℝ))/r∧|h43 m r y|≤1/4:=by
   intro m r hr y hy
   let u:=(r:ℂ)+(y:ℂ)*I
   let dF:=-(Q.derivative.eval (ζ m*u)*ζ m).im
   have hF_deriv : HasDerivAt (h13 m r) dF y:=by
     have h45 : HasDerivAt (fun t:ℝ=>ζ m*((r:ℂ)+(t:ℂ)*I)) (ζ m*I) y :=
       by simpa using (((Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const I).const_add (r:ℂ)).const_mul (ζ m)
     have h46:=(Q.hasDerivAt (ζ m*u)).comp y h45
     have hre_d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h46
     have h47 : Complex.reCLM (Q.derivative.eval (ζ m*u)*(ζ m*I))=dF:=by
       dsimp [dF]; rw [← mul_assoc]; simp [Complex.mul_im]
     exact (hre_d.sub_const μ).congr_deriv h47
   have h48 : HasDerivAt (h15 m r) (h43 m r y) y :=
     ((hasDerivAt_id y).sub (hF_deriv.const_mul (h14 m/r^(n-1)))).congr_deriv (by dsimp [h43,dF]; ring)
   have h49:=h37 m r y hr (abs_le.mpr hy)
   rename_bvar z→z
   have h50 : -((n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im=(-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1):=by
     rw [hζ_pow m,show (n:ℂ)*(((-1:ℂ)^m.1)*I)*(r:ℂ)^(n-1) =
       (((n:ℝ)*(-1:ℝ)^m.1*r^(n-1):ℝ):ℂ)*I by push_cast; ring]
     rw [Complex.mul_I_im,Complex.ofReal_re,pow_succ]; ring
   have h47 : h43 m r y =
       (h14 m/r^(n-1))*(Q.derivative.eval (ζ m*u)*ζ m-(n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im:=by
     have h51 : -(Q.derivative.eval (ζ m*u)*ζ m).im=-((n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im -
         (Q.derivative.eval (ζ m*u)*ζ m-(n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im:=by simp [Complex.sub_im]; ring
     have h52 : (h14 m/r^(n-1))*((-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1))=1:=by
       dsimp [h14]
       have hr0 : r^(n-1)≠0:=(pow_pos (by linarith) _).ne'
       have hn0 : (n:ℝ)≠0:=by positivity
       have h53 : ((-1:ℝ)^(m.1+1))*((-1:ℝ)^(m.1+1))=1:=by rw [← pow_add,← two_mul,pow_mul]; norm_num
       field_simp; nlinarith [h53]
     have h54 : h43 m r y=1-(h14 m/r^(n-1))*(-(Q.derivative.eval (ζ m*u)*ζ m).im):=by
       dsimp [h43,u]; ring
     rw [h54,h51,h50]; linear_combination -h52
   have h26 : |h43 m r y|≤(h9/(n:ℝ))/r:=by
     rw [h47,abs_mul,abs_div,abs_of_nonneg (pow_nonneg (by linarith : (0:ℝ)≤ r) _),
       show |h14 m|=1/(n:ℝ) by dsimp [h14]; rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg n)]]
     calc (1/(n:ℝ)/r^(n-1)) *
           |(Q.derivative.eval (ζ m*u)*ζ m-(n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im|
         ≤ (1/(n:ℝ)/r^(n-1))*(h9*r^(n-2)):=by
           exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans h49) (div_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n)) (pow_nonneg (by linarith : (0:ℝ)≤ r) _))
       _=(h9/(n:ℝ))/r:=by
           have hr0 : r≠0:=by linarith
           have hn0 : (n:ℝ)≠0:=by positivity
           rw [show n-1=(n-2)+1 by omega,pow_succ]; field_simp
   have h29 : |h43 m r y|≤1/4:=by
     have hCe : 8*h9/(n:ℝ)≤ r:=le_trans (by
       have h1 : 8*h9/(n:ℝ)+4≤R_0:=by
         dsimp [R_0]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
       linarith) hr
     have : (h9/(n:ℝ))/r≤1/8:=by
       rw [div_le_div_iff₀ (by linarith) (by norm_num)]
       have h8 : 8*(h9/(n:ℝ))=8*h9/(n:ℝ):=by ring
       have h56:=(div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hCe
       linarith
     linarith
   exact ⟨h48,h26,h29⟩
 let h57:Set ℝ:=Icc (-1:ℝ) 1
 have h58 : IsComplete h57:=isClosed_Icc.isComplete
 have h59 : ∀ m r,R_0≤ r→∀ y₁∈h57,∀ y₂∈h57,
     |h15 m r y₁-h15 m r y₂|≤(1/4) * |y₁-y₂|:=by
   intro m r hr y₁ hy1 y₂ hy2
   have hbd:=(convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun t ht=>(hT_deriv' m r hr t ht).1.hasDerivWithinAt)
     (fun t ht=>(hT_deriv' m r hr t ht).2.2) hy2 hy1
   simpa [Real.norm_eq_abs] using hbd
 rename_bvar z→z
 have h61 : ∀ m r,R_0≤ r→MapsTo (h15 m r) h57 h57:=by
   intro m r hr y hy
   have h1:=h59 m r hr y hy 0 ⟨by norm_num,by norm_num⟩
   have h0:=(h16 m r hr).2
   have hle : |h15 m r y|≤1/2:=by
     have h62 : |h15 m r y|≤|h15 m r y-h15 m r 0|+|h15 m r 0|:=by
       simpa using abs_sub_le (h15 m r y) (h15 m r 0) 0
     have hy1 : |y|≤1:=abs_le.mpr hy
     linarith [show |y-0|=|y| by simp]
   exact abs_le.mp (hle.trans (by norm_num))
 have h64 : ∀ (m:Fin (2*n)) (r:ℝ) (hr : R_0≤ r),
     ContractingWith (1/2:ℝ≥0) ((h61 m r hr).restrict (h15 m r) h57 h57):=by
   intro m r hr
   refine ⟨by norm_num,fun y₁ y₂=>?_⟩
   rw [edist_dist,edist_dist]
   change ofReal (dist (h15 m r y₁.1) (h15 m r y₂.1)) ≤
     ((1/2:ℝ≥0):ℝ≥0∞)*ofReal (dist y₁.1 y₂.1)
   rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by norm_num)]
   refine ENNReal.ofReal_le_ofReal ?_
   rw [Real.dist_eq,Real.dist_eq]
   have h:=h59 m r hr y₁.1 y₁.2 y₂.1 y₂.2
   have : (0:ℝ)≤|y₁.1-y₂.1|:=abs_nonneg _
   have h65 : ((1/2:ℝ≥0):ℝ)=1/2:=by norm_num
   rw [h65]
   linarith
 let y_tail:Fin (2*n)→ℝ→ℝ:=fun m r =>
   if hr : R_0≤ r then
     ContractingWith.efixedPoint' (h15 m r) h58 (h61 m r hr) (h64 m r hr)
       0 ⟨by norm_num,by norm_num⟩ (edist_ne_top _ _)
   else 0
 have h66 : ∀ m r,R_tail/2≤ r →
     |y_tail m r|≤C_y/r∧|y_tail m r|≤1/2 ∧
     h13 m r (y_tail m r)=0:=by
   intro m r hr
   have hr0 : R_0≤ r:=by dsimp [R_tail] at hr; linarith
   have h67 : y_tail m r=ContractingWith.efixedPoint' (h15 m r) h58 (h61 m r hr0)
       (h64 m r hr0) 0 ⟨by norm_num,by norm_num⟩ (edist_ne_top _ _):=by
     simp [y_tail,hr0]
   have h68 : y_tail m r∈h57:=by
     rw [h67]; exact ContractingWith.efixedPoint_mem' h58 (h61 m r hr0) (h64 m r hr0) _ _
   have hy_fix : Function.IsFixedPt (h15 m r) (y_tail m r):=by
     rw [h67]; exact ContractingWith.efixedPoint_isFixedPt' h58 (h61 m r hr0) (h64 m r hr0) _ _
   have h69 : h13 m r (y_tail m r)=0:=by
     have hfix:=hy_fix.eq
     dsimp [h15] at hfix
     have hcs : h14 m/r^(n-1)≠0:=by
       dsimp [h14]
       exact div_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
         (pow_ne_zero _ (by linarith))
     exact (mul_eq_zero.mp (sub_eq_self.mp hfix)).resolve_left hcs
   rename_bvar z→z
   have hy_bd : |y_tail m r|≤C_y/r:=by
     have hd:=(h64 m r hr0).dist_le_of_fixedPoint ⟨0,⟨by norm_num,by norm_num⟩⟩
       (y:=⟨y_tail m r,h68⟩) (Subtype.ext hy_fix.eq)
     change dist (0:ℝ) (y_tail m r)≤dist (0:ℝ) (h15 m r 0)/(1-(1/2:ℝ≥0)) at hd
     rw [Real.dist_eq,zero_sub,abs_neg,Real.dist_eq,zero_sub,abs_neg,
       show (1-((1/2:ℝ≥0):ℝ))=1/2 by norm_num,div_div_eq_mul_div,mul_comm,div_one] at hd
     calc |y_tail m r|≤|h15 m r 0| * 2:=by linarith
       _≤(C_0/r)*2:=mul_le_mul_of_nonneg_right (h16 m r hr0).1 (by norm_num)
       _≤(2*C_0+1)/r:=by
           rw [div_mul_eq_mul_div]
           exact div_le_div_of_nonneg_right (by linarith) (by linarith)
   have h71 : |y_tail m r|≤1/2:=by
     have hCy : 8*C_y≤ r:=le_trans (by
       have h1 : 8*C_y≤R_0:=by
         dsimp [R_0]
         exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
           (le_trans (le_max_right _ _) (le_max_right _ _)))
       linarith) hr0
     have : C_y/r≤1/8:=(div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
     linarith
   exact ⟨hy_bd,h71,h69⟩
 have h73 : ∀ m:Fin (2*n),∀ r:ℝ,R_tail≤ r →
     let Qz:=Q.derivative.eval (ζ m*((r:ℂ)+(y_tail m r:ℂ)*I))*ζ m
     Qz.im≠0∧HasDerivAt (y_tail m) (Qz.re/Qz.im) r∧|Qz.re/Qz.im|≤C_d/r^2:=by
   intro m r hr
   dsimp only
   have hr0 : R_0≤ r:=by dsimp [R_tail] at hr; linarith
   have hr1 : 1≤ r:=by linarith
   let y₁:=y_tail m r
   let u₁:=ζ m*((r:ℂ)+(y₁:ℂ)*I)
   have hy1_props:=h66 m r (by dsimp [R_tail] at hr ⊢; linarith)
   rename_bvar z→z
   have h74 : |y₁|≤C_y/r:=hy1_props.1
   have h75 : |y₁|≤1/2:=hy1_props.2.1
   have h76 : h13 m r y₁=0:=hy1_props.2.2
   let Qz:=Q.derivative.eval u₁*ζ m
   let A_r:ℝ:=Qz.re
   let A_y:ℝ:=-Qz.im
   rename_bvar z→z
   have hu1_norm : ‖u₁‖≤2*r:=by
     rw [norm_mul,hζ_norm m,one_mul]
     calc ‖(r:ℂ)+(y₁:ℂ)*I‖≤ r+|y₁|:=by
           have:=norm_add_le (r:ℂ) ((y₁:ℂ)*I)
           simpa [Complex.norm_real,abs_of_nonneg (by linarith : (0:ℝ)≤ r)] using this
       _≤ r+1:=by linarith
       _≤2*r:=by linarith
   have h77 : ‖Qz-(n:ℂ)*ζ m^n*(r:ℂ)^(n-1)‖≤h9*r^(n-2) :=
     h37 m r y₁ hr0 (by linarith)
   have h78 : -((n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im=(-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1):=by
     rw [hζ_pow m]
     have heq : (n:ℂ)*(((-1:ℂ)^m.1)*I)*(r:ℂ)^(n-1) =
         (((n:ℝ)*(-1:ℝ)^m.1*r^(n-1):ℝ):ℂ)*I:=by push_cast; ring
     rw [heq,Complex.mul_I_im,Complex.ofReal_re,pow_succ]; ring
   have h80 : (n:ℝ)/2*r^(n-1)≤|A_y|:=by
     have h81 : |A_y-(-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1)|≤h9*r^(n-2):=by
       have hid : A_y-(-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1) =
           -(Qz-(n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).im:=by
         dsimp [A_y]; rw [← h78]; simp [Complex.sub_im]; ring
       rw [hid,abs_neg]
       exact (Complex.abs_im_le_norm _).trans h77
     have h83 : h9*r^(n-2)≤((n:ℝ)/4)*r^(n-1):=by
       have hCe : 8*h9/(n:ℝ)≤ r:=le_trans (by
         have h1 : 8*h9/(n:ℝ)+4≤R_0:=by
           dsimp [R_0]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
         linarith) hr0
       have h1 : h9≤((n:ℝ)/8)*r:=by
         rw [div_le_iff₀ (by positivity : (0:ℝ) < n)] at hCe
         linarith
       calc h9*r^(n-2)≤((n:ℝ)/8*r)*r^(n-2):=by gcongr
         _=(n:ℝ)/8*r^(n-1):=by
             rw [mul_assoc,mul_comm r _,← pow_succ,show n-2+1=n-1 by omega]
         _≤(n:ℝ)/4*r^(n-1):=by gcongr; norm_num
     have h84 : |(-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1)|=(n:ℝ)*r^(n-1):=by
       rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
         abs_of_nonneg (Nat.cast_nonneg n),abs_of_nonneg (pow_nonneg (by linarith : (0:ℝ)≤ r) _)]
     have:=abs_sub_abs_le_abs_sub ((-1:ℝ)^(m.1+1)*(n:ℝ)*r^(n-1)) A_y
     rw [abs_sub_comm,h84] at this
     linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤ n) (pow_nonneg (by linarith : (0:ℝ)≤ r) (n-1))]
   have h85 : A_y≠0:=fun h0=>by
     have h86 : 0 < (n:ℝ)/2*r^(n-1):=by positivity
     rw [h0,abs_zero] at h80
     linarith
   have h87 : |A_r|≤C_r*r^(n-3):=by
     have h88 : ((n:ℂ)*ζ m^n*(r:ℂ)^(n-1)).re=0:=by
       rw [hζ_pow m,show (n:ℂ)*(((-1:ℂ)^m.1)*I)*(r:ℂ)^(n-1) =
         (((n:ℝ)*(-1:ℝ)^m.1*r^(n-1):ℝ):ℂ)*I by push_cast; ring,Complex.mul_I_re,Complex.ofReal_im,neg_zero]
     have h89 : ‖(n:ℂ)*ζ m^n*(((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I))‖ ≤
         (n:ℝ)*((n-1:ℕ):ℝ)*C_y*r^(n-3):=by
       simp only [norm_mul,norm_pow,hζ_norm m,one_pow,mul_one,Complex.norm_natCast,Complex.norm_real,
         Real.norm_eq_abs,Complex.norm_I,abs_of_nonneg (by linarith : (0:ℝ)≤ r)]
       rw [← mul_assoc,← mul_assoc]
       calc (n:ℝ)*((n-1:ℕ):ℝ)*r^(n-2) * |y₁|
           ≤ (n:ℝ)*((n-1:ℕ):ℝ)*r^(n-2)*(C_y/r):=by gcongr
         _=_:=by have hr0 : r≠0:=(by linarith); rw [show n-2=(n-3)+1 by omega,pow_succ]; field_simp
     have h90 : ‖((r:ℂ)+(y₁:ℂ)*I)^(n-1)-(r:ℂ)^(n-1) -
           ((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I)‖ ≤
         ((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ)*(2:ℝ)^(n-3)*r^(n-3):=by
       let ψ:ℂ→ℂ:=fun x=>((r:ℂ)+x)^(n-1)-(r:ℂ)^(n-1)-((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*x
       have hmvt : ‖ψ ((y₁:ℂ)*I)-ψ 0‖ ≤ ((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ)*(2:ℝ)^(n-3)*r^(n-3)*‖(y₁:ℂ)*I - 0‖:=(convex_closedBall (0:ℂ) |y₁|).norm_image_sub_le_of_norm_hasDerivWithin_le
         (f':=fun x=>((n-1:ℕ):ℂ)*(((r:ℂ)+x)^(n-2)-(r:ℂ)^(n-2)))
         (fun x _=>((((hasDerivAt_id x).const_add (r:ℂ)).pow (n-1) |>.sub_const ((r:ℂ)^(n-1)) |>.sub
           ((hasDerivAt_id x).const_mul (((n-1:ℕ):ℂ)*(r:ℂ)^(n-2))))).hasDerivWithinAt.congr_deriv (by rw [show n-1-1=n-2 by omega]; simp only [id]; ring))
         (fun x hx=>by
           have h91 : ‖x‖≤1:=(D11.mp hx).trans (by linarith)
           have hp:=D72 ((r:ℂ)+x) (r:ℂ) (n-2)
           rw [add_sub_cancel_left] at hp
           have hrx : ‖(r:ℂ)+x‖≤2*r:=(norm_add_le _ _).trans (by
             rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : (0:ℝ)≤ r)]; linarith)
           have hrn : ‖(r:ℂ)‖≤2*r:=by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : (0:ℝ)≤ r)]; linarith
           have h41 : max ‖(r:ℂ)+x‖ ‖(r:ℂ)‖≤2*r:=max_le hrx hrn
           rw [norm_mul,Complex.norm_natCast]
           calc ((n-1:ℕ):ℝ)*‖((r:ℂ)+x)^(n-2)-(r:ℂ)^(n-2)‖
               ≤ ((n-1:ℕ):ℝ)*(((n-2:ℕ):ℝ)*(max ‖(r:ℂ)+x‖ ‖(r:ℂ)‖)^(n-2-1)*‖x‖):=by gcongr
             _≤((n-1:ℕ):ℝ)*(((n-2:ℕ):ℝ)*(2*r)^(n-3)*1):=by
                 rw [show n-2-1=n-3 by omega]; gcongr
             _=((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ)*(2:ℝ)^(n-3)*r^(n-3):=by rw [mul_pow,mul_one]; ring)
         (Metric.mem_closedBall_self (abs_nonneg _) : (0:ℂ)∈ closedBall (0:ℂ) |y₁|)
         (mem_closedBall_zero_iff.mpr (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]) : ((y₁:ℂ)*I)∈ closedBall (0:ℂ) |y₁|)
       rw [show ψ 0=0 by dsimp [ψ]; simp,sub_zero,sub_zero,
         norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at hmvt
       exact hmvt.trans (mul_le_of_le_one_right (by positivity) (by linarith))
     have h94:=h31 m r y₁ hr0 (by linarith)
     have h95 : A_r =
         ((n:ℂ)*ζ m^n*(((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I))).re +
         ((n:ℂ)*ζ m^n*(((r:ℂ)+(y₁:ℂ)*I)^(n-1)-(r:ℂ)^(n-1) -
           ((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I))).re +
         (∑ j∈range (n-1),(j:ℂ)*Q.coeff j*ζ m^j*((r:ℂ)+(y₁:ℂ)*I)^(j-1)).re:=by
       have hsp:=congrArg Complex.re (h34 m r y₁)
       simp only [Complex.sub_re,h88,sub_zero] at hsp
       change A_r=_ at hsp
       rw [hsp,show ((n:ℂ)*ζ m^n*(((r:ℂ)+(y₁:ℂ)*I)^(n-1)-(r:ℂ)^(n-1))) =
         (n:ℂ)*ζ m^n*(((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I)) +
         (n:ℂ)*ζ m^n*(((r:ℂ)+(y₁:ℂ)*I)^(n-1)-(r:ℂ)^(n-1) -
           ((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I)) by ring,Complex.add_re,Complex.add_re]
     rw [h95]
     have h1:=(Complex.abs_re_le_norm _).trans h89
     rename_bvar z→z
     have h2 : |((n:ℂ)*ζ m^n*(((r:ℂ)+(y₁:ℂ)*I)^(n-1)-(r:ℂ)^(n-1) -
           ((n-1:ℕ):ℂ)*(r:ℂ)^(n-2)*((y₁:ℂ)*I))).re| ≤
         (n:ℝ)*(((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ)*(2:ℝ)^(n-3)*r^(n-3)):=(Complex.abs_re_le_norm _).trans (by
       rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,hζ_norm m,one_pow,mul_one]
       exact mul_le_mul_of_nonneg_left h90 (Nat.cast_nonneg n))
     have h3:=(Complex.abs_re_le_norm _).trans h94
     calc |_|≤|_|+|_|+|_|:=(abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
       _≤_:=add_le_add (add_le_add h1 h2) h3
       _≤C_r*r^(n-3):=by dsimp [C_r]; linarith [pow_nonneg (by linarith : 0≤ r) (n-3)]
   rename_bvar z→z
   have h97 : |-A_r/A_y|≤C_d/r^2:=by
     rw [abs_div,abs_neg]
     calc |A_r| / |A_y|≤(C_r*r^(n-3))/((n:ℝ)/2*r^(n-1)):=by gcongr
       _=(2*C_r/(n:ℝ))/r^2:=by
           have hr0 : r≠0:=by linarith
           have hn0 : (n:ℝ)≠0:=by positivity
           rw [show n-1=(n-3)+2 by omega,pow_add]; field_simp
       _≤C_d/r^2:=by gcongr; dsimp [C_d]; linarith
   refine ⟨neg_ne_zero.mp h85,?_,by rw [show Qz.re/Qz.im=-A_r/A_y by dsimp [A_r,A_y]; ring]; exact h97⟩
   rw [show Qz.re/Qz.im=-A_r/A_y by dsimp [A_r,A_y]; ring,hasDerivAt_iff_tendsto_slope_zero]
   have h98 : ∀ h:ℝ,|h|≤1 →
       let y₂:=y_tail m (r+h)
       |A_r*h+A_y*(y₂-y₁)|≤C_rem*(3*r)^(n-2)*(|h|+|y₂-y₁|)^2:=fun h hh1=>by
     have hy2_props:=h66 m (r+h) (by dsimp [R_tail] at hr ⊢; linarith [abs_le.mp hh1])
     intro y₂; let u₂:=ζ m*(((r+h:ℝ):ℂ)+(y₂:ℂ)*I)
     have h99 : ‖u₂‖≤3*r:=by
       rw [norm_mul,hζ_norm m,one_mul]
       calc ‖(((r+h:ℝ):ℂ)+(y₂:ℂ)*I)‖≤|r+h|+|y₂|:=
             (norm_add_le _ _).trans (le_of_eq (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]))
         _≤(r+1)+1/2:=by linarith [abs_add_le r h,abs_of_nonneg (by linarith : (0:ℝ)≤ r),hh1,hy2_props.2.1]
         _≤3*r:=by linarith
     have hRem_u:=hRem u₁ u₂ (3*r) (by linarith) (hu1_norm.trans (by linarith)) h99
     have h100 : u₂-u₁=ζ m*((h:ℂ)+((y₂-y₁:ℝ):ℂ)*I):=by dsimp [u₁,u₂]; push_cast; ring
     have h101 : ‖u₂-u₁‖≤|h|+|y₂-y₁|:=by
       rw [h100,norm_mul,hζ_norm m,one_mul]
       exact (norm_add_le _ _).trans (le_of_eq (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]))
     rename_bvar z→z
     have h102 : (Q.eval u₂-Q.eval u₁).re=0:=by
       rw [Complex.sub_re]; exact sub_eq_zero.mpr ((sub_eq_zero.mp hy2_props.2.2).trans (sub_eq_zero.mp h76).symm)
     have h89 : (Q.derivative.eval u₁*(u₂-u₁)).re=A_r*h+A_y*(y₂-y₁):=by
       rw [h100,← mul_assoc]; dsimp [A_r,A_y,Qz]; simp [Complex.mul_re,Complex.mul_im]; ring
     rw [show A_r*h+A_y*(y₂-y₁)=-(Q.eval u₂-Q.eval u₁-Q.derivative.eval u₁*(u₂-u₁)).re by
       rw [← h89]; simp [Complex.sub_re,h102],abs_neg]
     exact (Complex.abs_re_le_norm _).trans (hRem_u.trans (by gcongr))
   let L:ℝ:=4*(|A_r| / ((n:ℝ)*r^(n-1))+1)
   have hLip : ∀ h:ℝ,|h|≤1→|y_tail m (r+h)-y₁|≤L * |h|:=fun h hh1=>by
     let y₂:=y_tail m (r+h)
     have hy2_props:=h66 m (r+h) (by dsimp [R_tail] at hr ⊢; linarith [abs_le.mp hh1])
     have h104 : |A_r*h+A_y*(y₂-y₁)|≤C_rem*(3*r)^(n-2)*(2*(|h|+|y₂-y₁|)):=by
       refine (h98 h hh1).trans ?_
       have hb : |h|+|y₂-y₁|≤2:=by linarith [abs_sub y₂ y₁,hy2_props.2.1,h75,hh1]
       rw [sq]
       exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (add_nonneg (abs_nonneg _) (abs_nonneg _))) (mul_nonneg h138 (pow_nonneg (by linarith) _))
     have h105 : C_rem*(3*r)^(n-2)*2≤(n:ℝ)/4*r^(n-1):=by
       have hCr : 8*C_rem*(3:ℝ)^(n-2)/(n:ℝ)≤ r:=le_trans (by
         have h1 : 8*C_rem*(3:ℝ)^(n-2)/(n:ℝ)+4≤R_0:=by
           dsimp [R_0]
           exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
             (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
         linarith) hr0
       have h1 : C_rem*(3:ℝ)^(n-2)*2≤(n:ℝ)/4*r:=by
         have:=(div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hCr; linarith
       calc C_rem*(3*r)^(n-2)*2=(C_rem*(3:ℝ)^(n-2)*2)*r^(n-2):=by rw [mul_pow]; ring
         _≤((n:ℝ)/4*r)*r^(n-2):=by gcongr
         _=(n:ℝ)/4*r^(n-1):=by rw [mul_assoc,mul_comm r _,← pow_succ,show n-2+1=n-1 by omega]
     have h62 : |A_y| * |y₂-y₁|≤|A_r| * |h|+C_rem*(3*r)^(n-2)*2*(|h|+|y₂-y₁|):=by
       have h1:=abs_sub_le (A_r*h+A_y*(y₂-y₁)) 0 (A_r*h)
       simp only [add_sub_cancel_left,sub_zero,zero_sub,abs_neg,abs_mul] at h1; linarith
     have hAy_diff : ((n:ℝ)/4*r^(n-1)) * |y₂-y₁|≤(|A_r|+(n:ℝ)/4*r^(n-1)) * |h|:=by
       have : ((n:ℝ)/2*r^(n-1)) * |y₂-y₁|≤|A_y| * |y₂-y₁|:=by gcongr
       linarith [h62,h105,mul_le_mul_of_nonneg_right h105 (add_nonneg (abs_nonneg h) (abs_nonneg (y₂-y₁)))]
     rw [← le_div_iff₀' (by positivity : 0 < (n:ℝ)/4*r^(n-1))] at hAy_diff
     refine hAy_diff.trans ?_; dsimp [L]
     rename_bvar z→z
     have hn0 : (n:ℝ)≠0:=by positivity
     have hr0' : r^(n-1)≠0:=by positivity
     have e : (|A_r|+(n:ℝ)/4*r^(n-1)) * |h| / ((n:ℝ)/4*r^(n-1))=(4*(|A_r| / ((n:ℝ)*r^(n-1)))+1) * |h|:=by
       field_simp <;> ring
     rw [e]
     exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg (abs_nonneg A_r) (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith : (0:ℝ)≤ r) (n-1)))]) (abs_nonneg _)
   rw [Metric.tendsto_nhdsWithin_nhds]
   intro ε hε
   let h107:=C_rem*(3*r)^(n-2)*(1+L)^2 / |A_y|+1
   refine ⟨min 1 (ε/h107),lt_min one_pos (div_pos hε (by positivity)),fun h hh_ne hh_ball=>?_⟩
   rw [Real.dist_eq,sub_zero] at hh_ball
   rename_bvar z→z
   have hh1 : |h|≤1:=(hh_ball.trans_le (min_le_left _ _)).le
   let y₂:=y_tail m (r+h)
   have h104:=(h98 h hh1).trans (by
     have h1 : |h|+|y₂-y₁|≤(1+L) * |h|:=by linarith [hLip h hh1]
     calc C_rem*(3*r)^(n-2)*(|h|+|y₂-y₁|)^2
         ≤ C_rem*(3*r)^(n-2)*((1+L) * |h|)^2:=by gcongr
       _=C_rem*(3*r)^(n-2)*(1+L)^2 * |h| ^ 2:=by ring)
   rw [Real.dist_eq,smul_eq_mul,show h⁻¹*(y_tail m (r+h)-y₁)-(-A_r/A_y) =
       (A_r*h+A_y*(y₂-y₁))/(A_y*h) by
         have hh0 : h≠0:=hh_ne
         have hA : A_y≠0:=h85
         dsimp only [y₂]; field_simp; ring,abs_div,abs_mul]
   calc |A_r*h+A_y*(y₂-y₁)| / (|A_y| * |h|)
       ≤ (C_rem*(3*r)^(n-2)*(1+L)^2 * |h| ^ 2)/(|A_y| * |h|):=by gcongr
     _=(C_rem*(3*r)^(n-2)*(1+L)^2 / |A_y|) * |h|:=by
         have h109 : |h|≠0:=abs_ne_zero.mpr hh_ne; rw [sq]; field_simp
     _ < h107*(ε/h107):=by
         have h1 : C_rem*(3*r)^(n-2)*(1+L)^2 / |A_y| < h107:=by dsimp [h107]; linarith
         have h2 : |h| < ε/h107:=hh_ball.trans_le (min_le_right _ _)
         have h110 : 0≤C_rem*(3*r)^(n-2)*(1+L)^2 / |A_y|:=by positivity
         exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le h110) (mul_lt_mul_of_pos_right h1 (div_pos hε (by positivity)))
     _=ε:=by
         have hK0 : h107≠0:=by positivity
         field_simp [hK0]
 have h112 : ∀ u:ℂ,R_tail≤‖u‖→(Q.eval u).re=μ →
     ∃ m:Fin (2*n),∃ r:ℝ,R_tail/2≤ r ∧
       u=ζ m*((r:ℂ)+(y_tail m r:ℂ)*I) ∧
       ‖u‖-1≤ r∧r≤‖u‖:=by
   intro u hu hu_re
   have hu_pos : 0 < ‖u‖:=by linarith
   have hu1 : 1≤‖u‖:=by linarith
   let θ:=u.arg
   have h114 : u=(‖u‖:ℂ)*exp ((θ:ℂ)*I) :=
     (Complex.norm_mul_exp_arg_mul_I u).symm
   have h115 : |cos ((n:ℝ)*θ)|≤h10/‖u‖^2:=by
     have h116 : (u^n).re=‖u‖^n*cos ((n:ℝ)*θ):=by
       conv_lhs=>rw [h114,mul_pow,← Complex.exp_nat_mul]
       have hexp : (n:ℂ)*((θ:ℂ)*I)=(((n:ℝ)*θ:ℝ):ℂ)*I:=by
         push_cast; ring
       rw [hexp,Complex.exp_mul_I,← Complex.ofReal_pow,← Complex.ofReal_cos,← Complex.ofReal_sin]
       simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
         Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero]
     have h94 : |(u^n).re|≤h10*‖u‖^(n-2):=by
       have heq : (u^n).re=μ-(∑ j∈range (n-1),Q.coeff j*u^j).re:=by
         have:=h4 u
         rw [this,Complex.add_re] at hu_re
         linarith
       rw [heq]
       have h22 : |(∑ j∈range (n-1),Q.coeff j*u^j).re|≤M_Q*‖u‖^(n-2):=by
         refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
         have h23 : ∀ j∈range (n-1),‖Q.coeff j*u^j‖≤‖Q.coeff j‖*‖u‖^(n-2):=by
           intro j hj
           have h24 : j < n-1:=Finset.mem_range.mp hj
           rw [norm_mul,norm_pow]
           exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega : j≤n-2)) (norm_nonneg _)
         calc ∑ j∈range (n-1),_≤∑ j∈range (n-1),‖Q.coeff j‖*‖u‖^(n-2) :=
               Finset.sum_le_sum h23
           _=(∑ j∈range (n-1),‖Q.coeff j‖)*‖u‖^(n-2):=by rw [← Finset.sum_mul]
           _≤M_Q*‖u‖^(n-2):=by gcongr; dsimp [M_Q]; linarith
       have hμ_bd : |μ|≤|μ| * ‖u‖^(n-2):=le_mul_of_one_le_right (abs_nonneg μ) (one_le_pow₀ hu1)
       calc |μ-(∑ j∈range (n-1),Q.coeff j*u^j).re|
           ≤ |μ|+|(∑ j∈range (n-1),Q.coeff j*u^j).re|:=abs_sub _ _
         _≤(M_Q+|μ|)*‖u‖^(n-2):=by linarith
     rw [h116,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg u)] at h94
     rw [le_div_iff₀ (pow_pos hu_pos 2)]
     calc |cos ((n:ℝ)*θ)| * ‖u‖^2
         = (‖u‖^n * |cos ((n:ℝ)*θ)|)/‖u‖^(n-2):=by
           have e : ‖u‖^n=‖u‖^(n-2)*‖u‖^2:=by rw [← pow_add,Nat.sub_add_cancel (by omega)]
           rw [e]; field_simp [hu_pos.ne']
       _≤(h10*‖u‖^(n-2))/‖u‖^(n-2):=by gcongr
       _=h10:=by field_simp [(pow_pos hu_pos (n-2)).ne']
   rename_bvar z→z
   let h118:ℤ:=round (((n:ℝ)*θ-π/2)/π)
   let δ:ℝ:=(n:ℝ)*θ-(π/2+(h118:ℝ)*π)
   have hδ_bd : |δ|≤π/2:=by
     have hrnd : |((n:ℝ)*θ-π/2)/π-(h118:ℝ)|≤1/2:=abs_sub_round _
     rw [show δ=(((n:ℝ)*θ-π/2)/π-(h118:ℝ))*π by
       dsimp [δ,h118]; field_simp [Real.pi_pos.ne']; ring,
       abs_mul,abs_of_pos Real.pi_pos]
     linarith [mul_le_mul_of_nonneg_right hrnd Real.pi_pos.le]
   have h120 : |cos ((n:ℝ)*θ)|=|sin δ|:=by
     rw [show (n:ℝ)*θ=δ+π/2+(h118:ℝ)*π by dsimp [δ]; ring,
       Real.cos_add_int_mul_pi (δ+π/2) h118,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,
       one_mul,Real.cos_add_pi_div_two,abs_neg]
   have hsin_lb : 2/π * |δ|≤|sin δ|:=by
     rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [hδ_bd,Real.pi_pos])]
     have h0 : 0≤|δ|:=abs_nonneg δ
     rcases eq_or_lt_of_le h0 with h | h86
     · simp [← h]
     · rcases eq_or_lt_of_le hδ_bd with hpi | hlt
       · rw [hpi,Real.sin_pi_div_two]; exact le_of_eq (by field_simp)
       · exact (Real.mul_lt_sin h86 hlt).le
   have hδ_le : |δ|≤(π/2)*h10/‖u‖^2:=by
     have : 2/π * |δ|≤h10/‖u‖^2:=hsin_lb.trans (h120 ▸ h115)
     calc |δ|=π/2*(2/π * |δ|):=by field_simp
       _≤π/2*(h10/‖u‖^2):=mul_le_mul_of_nonneg_left this (by positivity)
       _=(π/2)*h10/‖u‖^2:=by ring
   rename_bvar z→z
   let m:Fin (2*n):=⟨Int.natMod h118 (2*n),by
     have h : Int.natMod h118 ((2*n:ℕ):ℤ) < 2*n:=Int.natMod_lt (by omega)
     push_cast at h; exact h⟩
   have h121 : (h118:ℝ)=(m.1:ℝ)+((h118/(2*n:ℤ):ℤ):ℝ)*(2*n:ℝ):=by
     have hdiv:=Int.mul_ediv_add_emod h118 (2*n:ℤ)
     have h123 : (m.1:ℤ)=h118 % (2*n:ℤ):=by
       dsimp [m]; rw [Int.natMod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
     have hdiv' : (h118:ℝ)=((h118/(2*n:ℤ):ℤ):ℝ)*(2*n:ℝ)+(m.1:ℝ):=by
       exact_mod_cast (by linarith [hdiv,h123] : h118=(h118/(2*n:ℤ))*(2*n:ℤ)+(m.1:ℤ))
     linarith
   have hθ_sub : θ-D74 n m=δ/(n:ℝ)+((h118/(2*n:ℤ):ℤ):ℝ)*(2*π):=by
     have hn0 : (n:ℝ)≠0:=by positivity
     dsimp [D74]
     have h1 : (n:ℝ)*θ=δ+π/2+(h118:ℝ)*π:=by dsimp [δ]; ring
     rw [h121] at h1
     field_simp [hn0]
     linarith
   have h124 : exp (((θ-D74 n m:ℝ):ℂ)*I) =
       exp (((δ/(n:ℝ):ℝ):ℂ)*I):=by
     rw [hθ_sub]
     push_cast
     rw [add_mul,Complex.exp_add,show (((h118/(2*n:ℤ):ℤ):ℂ))*(2*(π:ℂ))*I =
         ((h118/(2*n:ℤ):ℤ):ℂ)*(2*π*I) by ring,
       Complex.exp_int_mul_two_pi_mul_I,mul_one]
   let r:=‖u‖*cos (δ/(n:ℝ))
   let y:=‖u‖*sin (δ/(n:ℝ))
   rename_bvar z→z
   have hu_eq : u=ζ m*((r:ℂ)+(y:ℂ)*I):=by
     have h56 : u=ζ m*((‖u‖:ℂ)*exp (((θ-D74 n m:ℝ):ℂ)*I)):=by
       dsimp [ζ]
       rw [mul_left_comm,← Complex.exp_add]
       have he : ((D74 n m:ℂ)*I)+(((θ-D74 n m:ℝ):ℂ)*I) =
           (θ:ℂ)*I:=by push_cast; ring
       rw [he,← h114]
     rw [h56,h124,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
     dsimp [r,y]; push_cast; ring
   have hδn_bd : |δ/(n:ℝ)|≤(π/2)*h10/((n:ℝ)*‖u‖^2):=by
     rw [abs_div,Nat.abs_cast]
     exact div_le_div_of_nonneg_right hδ_le (Nat.cast_nonneg n) |>.trans (le_of_eq (by ring))
   have hy_bd : |y|≤1/4:=by
     dsimp [y]
     rw [abs_mul,abs_of_nonneg (norm_nonneg u)]
     have hsin_a : |sin (δ/(n:ℝ))|≤|δ/(n:ℝ)|:=Real.abs_sin_le_abs
     have h125 : 4*π*h10≤‖u‖:=le_trans (by
       have h1 : 4*π*h10+4≤R_0:=by
         dsimp [R_0]
         exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
           (le_trans (le_max_right _ _) (le_max_right _ _))))
       dsimp [R_tail] at hu; linarith) hu
     calc ‖u‖ * |sin (δ/(n:ℝ))|
         ≤ ‖u‖*((π/2)*h10/((n:ℝ)*‖u‖^2)):=mul_le_mul_of_nonneg_left (hsin_a.trans hδn_bd) (norm_nonneg u)
       _=(π/2*h10)/((n:ℝ)*‖u‖):=by rw [sq]; field_simp [hu_pos.ne']
       _≤1/4:=by
           have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
           rw [div_le_iff₀ (mul_pos (by exact_mod_cast (by omega : 0 < n)) hu_pos)]
           nlinarith [mul_le_mul_of_nonneg_right hn1 hu_pos.le,h125]
   have h126 : r^2+y^2=‖u‖^2:=by
     dsimp [r,y]
     have hcs:=Real.cos_sq_add_sin_sq (δ/(n:ℝ))
     nlinarith
   have h127 : R_tail/2≤ r:=by
     have h128 : 1/2≤cos (δ/(n:ℝ)):=by
       have h129 : (sin (δ/(n:ℝ)))^2≤(1/4)^2:=by
         have : |sin (δ/(n:ℝ))|≤1/4:=by
           have:=hy_bd; dsimp [y] at this; rw [abs_mul,abs_of_nonneg (norm_nonneg u)] at this
           have h1 : |sin (δ/(n:ℝ))|≤‖u‖ * |sin (δ/(n:ℝ))|:=le_mul_of_one_le_left (abs_nonneg _) hu1
           linarith
         have h2:=pow_le_pow_left₀ (abs_nonneg (sin (δ/(n:ℝ)))) this 2
         rwa [sq_abs] at h2
       have h130 : 3/4≤(cos (δ/(n:ℝ)))^2:=by linarith [Real.cos_sq_add_sin_sq (δ/(n:ℝ))]
       have harg : |δ/(n:ℝ)|≤π/2:=by
         have h1 : (π/2)*h10/((n:ℝ)*‖u‖^2)≤1/4:=by
           have : ‖u‖*((π/2)*h10/((n:ℝ)*‖u‖^2))≤1/4:=by
             have h125 : 4*π*h10≤‖u‖:=le_trans (by
               have h1 : 4*π*h10+4≤R_0:=by
                 dsimp [R_0]
                 exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                   (le_trans (le_max_right _ _) (le_max_right _ _))))
               dsimp [R_tail] at hu; linarith) hu
             rw [show ‖u‖*((π/2)*h10/((n:ℝ)*‖u‖^2))=(π/2*h10)/((n:ℝ)*‖u‖) by
               rw [sq]; field_simp [hu_pos.ne']]
             rw [div_le_iff₀ (by positivity)]
             have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
             nlinarith [Real.pi_pos,show 0≤h10 by dsimp [h10]; positivity]
           calc (π/2)*h10/((n:ℝ)*‖u‖^2)≤‖u‖*((π/2)*h10/((n:ℝ)*‖u‖^2)) :=
                 le_mul_of_one_le_left (by positivity) hu1
             _≤1/4:=this
         linarith [hδn_bd,Real.pi_gt_three,h1]
       have h133 : 0≤cos (δ/(n:ℝ)):=Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
       nlinarith
     dsimp [r]
     linarith [mul_le_mul_of_nonneg_left h128 (norm_nonneg u)]
   have h134 : r≤‖u‖:=by
     dsimp [r]
     exact mul_le_of_le_one_right (norm_nonneg u) (Real.cos_le_one _)
   rename_bvar z→z
   have h135 : ‖u‖-1≤ r:=by
     have hy2 : y^2≤1/16:=by
       have h2:=pow_le_pow_left₀ (abs_nonneg y) hy_bd 2
       rw [sq_abs] at h2; linarith
     by_contra hlt; push_neg at hlt
     nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < ‖u‖-1+r)]
   have hr0 : R_0≤ r:=by dsimp [R_tail] at h127; linarith
   have h68 : y∈h57:=abs_le.mp (hy_bd.trans (by norm_num))
   have hy_fix : Function.IsFixedPt (h15 m r) y:=by
     have hF : h13 m r y=0:=by dsimp [h13]; rw [← hu_eq,hu_re,sub_self]
     dsimp [Function.IsFixedPt,h15]; rw [hF,mul_zero,sub_zero]
   have h67 : y=y_tail m r:=by
     have hfix2 : Function.IsFixedPt (h15 m r) (y_tail m r):=by
       simp only [y_tail,hr0,↓reduceDIte]
       exact ContractingWith.efixedPoint_isFixedPt' h58 (h61 m r hr0) (h64 m r hr0) _ _
     have h136 : y_tail m r∈h57:=by
       simp only [y_tail,hr0,↓reduceDIte]
       exact ContractingWith.efixedPoint_mem' h58 (h61 m r hr0) (h64 m r hr0) _ _
     have h137:=(h64 m r hr0).fixedPoint_unique' (x:=⟨y,h68⟩)
       (y:=⟨y_tail m r,h136⟩) (Subtype.ext hy_fix.eq) (Subtype.ext hfix2.eq)
     exact congrArg Subtype.val h137
   exact ⟨m,r,h127,hu_eq.trans (by rw [h67]),h135,h134⟩
 exact ⟨R_tail,C_y,C_d,y_tail,h12,by positivity,by positivity,
   (fun m r hr=>⟨(h66 m r hr).1,(h66 m r hr).2.1,sub_eq_zero.mp (h66 m r hr).2.2⟩),h73,h112⟩
private lemma D77 {a b R α:ℝ} (hab : a≤b) (hR : 0≤R)
   (hα : α∈Icc (0:ℝ) π) {γ γ':ℝ→ℂ} (hderiv : ∀ t∈Icc a b,HasDerivAt γ (γ' t) t)
   (hcont' : ContinuousOn γ' (Icc a b))
   (hfin : ∀ᵐ s ∂(volume.restrict (Icc (-R) R)),(γ '' Icc a b∩D33 α s).Finite) :
   ∫⁻ s in Icc (-R) R,D34 (γ '' Icc a b) α s ≤
     ofReal (∫ t in a..b,|(γ' t*exp (-((α:ℂ)*I))).re|):=by
 let eα:ℂ:=exp (-((α:ℂ)*I))
 have h0 : ‖eα‖=1:=by
   rw [show eα=Complex.exp (((-α:ℝ):ℂ)*I) by dsimp [eα]; push_cast; rw [neg_mul],Complex.norm_exp_ofReal_mul_I]
 let f_α:ℝ→ℝ:=fun t=>|(γ' t*eα).re|
 change _≤ofReal (∫ t in a..b,f_α t)
 have hcont : ContinuousOn γ (Icc a b):=fun t ht=>(hderiv t ht).continuousAt.continuousWithinAt
 rcases eq_or_lt_of_le hab with rfl | hlt
 · set s₀:=(γ a*eα).re
   have h4 : ∀ s:ℝ,s≠s₀→D34 (γ '' Icc a a) α s=0:=fun s hs=>by
     have h5 : (γ '' Icc a a∩D33 α s)=∅:=by
       rw [Set.eq_empty_iff_forall_notMem,Icc_self,image_singleton]; rintro z ⟨rfl,hzL⟩
       exact hs (by simpa [s₀,eα,D33] using hzL.symm)
     simp [D34,h5]
     intro hz; exact hs (by simpa [s₀,eα,D33] using hz.symm)
   have h6 : ∫⁻ s in Icc (-R) R,D34 (γ '' Icc a a) α s=0:=by
     refine le_antisymm ?_ zero_le
     calc ∫⁻ s in Icc (-R) R,D34 (γ '' Icc a a) α s
         ≤ ∫⁻ s in Icc (-R) R,({s₀}:Set ℝ).indicator (fun _=>⊤) s :=
           setLIntegral_mono' measurableSet_Icc fun s _=>by
             by_cases hs : s=s₀
             · subst hs; simp
             · rw [h4 s hs]; exact zero_le
       _≤∫⁻ s,({s₀}:Set ℝ).indicator (fun _=>⊤) s:=setLIntegral_le_lintegral _ _
       _=0:=by rw [lintegral_indicator (measurableSet_singleton s₀),lintegral_const,
           Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,measure_singleton,mul_zero]
   rw [h6]; exact zero_le
 · let B_s:=Icc (-R) R
   rw [← lintegral_indicator measurableSet_Icc]
   refine D12 fun ε hε=>?_
   set η:=ε/(8*(b-a))
   have hη : 0 < η:=div_pos hε (by nlinarith)
   have h7 : UniformContinuousOn γ' (Icc a b):=isCompact_Icc.uniformContinuousOn_of_continuous hcont'
   rw [Metric.uniformContinuousOn_iff] at h7
   obtain ⟨δ,hδ_pos,hδ⟩:=h7 η hη
   obtain ⟨M₀,h59⟩:=exists_nat_gt ((b-a)/δ)
   rename_bvar z→z
   have h8 : 0 < M₀:=Nat.cast_pos.mp ((div_pos (sub_pos.mpr hlt) hδ_pos).trans h59)
   let γext:ℝ→ℂ:=fun t=>γ (max a (min b t))
   let h9:ℕ→ℕ→Set ℝ:=fun m j =>
     Prod.fst '' {st:ℝ × ℝ | st.1∈B_s ∧
       st.2∈Icc (D3 a b (m+M₀) j) (D3 a b (m+M₀) (j+1))∧(γext st.2*eα).re=st.1}
   have hγext_eq : ∀ t∈Icc a b,γext t=γ t:=fun t ht=>by
     simp [γext,min_eq_right ht.2,max_eq_right ht.1]
   have hγext_cont : Continuous γext :=
     hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
       fun t=>⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
   have h10 : ∀ m j,MeasurableSet (h9 m j):=fun m j=>by
     let J_m:=Icc (D3 a b (m+M₀) j) (D3 a b (m+M₀) (j+1))
     have h11 : IsClosed {st:ℝ × ℝ | st.1∈B_s∧st.2∈J_m∧(γext st.2*eα).re=st.1}:=by
       have h1 : IsClosed {st:ℝ × ℝ | st.1∈B_s}:=isClosed_Icc.preimage continuous_fst
       have h2 : IsClosed {st:ℝ × ℝ | st.2∈J_m}:=isClosed_Icc.preimage continuous_snd
       have h12 : Continuous (fun st:ℝ × ℝ=>(γext st.2*eα).re-st.1) :=
         (Complex.continuous_re.comp ((hγext_cont.comp continuous_snd).mul continuous_const)).sub continuous_fst
       have h3 : IsClosed {st:ℝ × ℝ | (γext st.2*eα).re=st.1}:=by
         convert (isClosed_singleton (x:=(0:ℝ))).preimage h12 using 1; ext st; simp [sub_eq_zero]
       simpa [Set.setOf_and] using h1.inter (h2.inter h3)
     have h13 : {st:ℝ × ℝ | st.1∈B_s∧st.2∈J_m∧(γext st.2*eα).re=st.1}⊆B_s ×ˢ J_m :=
       fun st h=>⟨h.1,h.2.1⟩
     exact (((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset h11 h13).image
       continuous_fst).isClosed.measurableSet
   rename_bvar z→z
   let F_m:ℕ→ℝ→ℝ≥0∞:=fun m s =>
     ∑ j∈range (m+M₀),(h9 m j).indicator (fun _=>(1:ℝ≥0∞)) s
   have h14 : ∀ m,Measurable (F_m m):=fun m =>
     Finset.measurable_sum _ fun j _=>measurable_const.indicator (h10 m j)
   have hfin' : ∀ᵐ s ∂volume,s∈B_s→(γ '' Icc a b∩D33 α s).Finite :=
     (ae_restrict_iff' measurableSet_Icc).mp hfin
   have h15 : ∀ᵐ s ∂volume,B_s.indicator (fun s=>D34 (γ '' Icc a b) α s) s ≤
       liminf (fun m=>F_m m s) atTop:=by
     filter_upwards [hfin'] with s hs_imp
     by_cases hsB : s∈B_s
     · have hs_fin:=hs_imp hsB
       rw [Set.indicator_of_mem hsB]
       let Z:=hs_fin.toFinset
       rw [show D34 (γ '' Icc a b) α s=(Z.card:ℝ≥0∞) by
         simp only [D34]; rw [hs_fin.encard_eq_coe_toFinset_card,ENat.toENNReal_coe]]
       choose t ht_icc ht_eq using fun z : {z:ℂ // z∈Z}=>((Set.Finite.mem_toFinset hs_fin).mp z.2).1
       have h17 : Function.Injective t:=fun z₁ z₂ h=>Subtype.ext (by rw [← ht_eq z₁,← ht_eq z₂,h])
       have h18 : ∃ m₁:ℕ,∀ z₁ z₂ : {z:ℂ // z∈Z},z₁≠z₂ →
           (b-a)/((m₁+M₀:ℕ):ℝ) < |t z₁-t z₂|:=by
         let pairs:=(Finset.univ ×ˢ Finset.univ).filter fun pr : {z:ℂ // z∈Z} × {z:ℂ // z∈Z}=>pr.1≠pr.2
         by_cases hne : pairs.Nonempty
         · let h20:=pairs.inf' hne fun pr=>|t pr.1-t pr.2|
           have h21 : 0 < h20:=(Finset.lt_inf'_iff hne).mpr fun pr hpr =>
             abs_pos.mpr (sub_ne_zero.mpr fun h=>(Finset.mem_filter.mp hpr).2 (h17 h))
           obtain ⟨m₁,hm₁⟩:=exists_nat_gt ((b-a)/h20)
           refine ⟨m₁+1,fun z₁ z₂ hz=>?_⟩
           have h22 : h20≤|t z₁-t z₂| :=
             Finset.inf'_le (fun pr:{z:ℂ // z∈Z} × {z:ℂ // z∈Z}=>|t pr.1-t pr.2|) (show (z₁,z₂)∈pairs from Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,hz⟩)
           have hm_lt : (b-a)/((m₁+1+M₀:ℕ):ℝ) < h20:=by
             have h23 : (0:ℝ) < (m₁+1+M₀:ℕ):=by exact_mod_cast (by omega : 0 < m₁+1+M₀)
             rw [div_lt_iff₀ h23]
             have h1:=(div_lt_iff₀ h21).mp hm₁
             have h2 : (m₁:ℝ) < ((m₁+1+M₀:ℕ):ℝ):=by exact_mod_cast (by omega : m₁ < m₁+1+M₀)
             nlinarith
           exact hm_lt.trans_le h22
         · refine ⟨0,fun z₁ z₂ hz=>?_⟩
           exfalso; exact hne ⟨(z₁,z₂),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,hz⟩⟩
       obtain ⟨m₁,h61⟩:=h18
       rename_bvar z→z
       have h24 : ∀ᶠ m in atTop,(Z.card:ℝ≥0∞)≤F_m m s:=by
         rw [eventually_atTop]; refine ⟨m₁,fun m hm=>?_⟩
         set M:=m+M₀
         have hM_pos : 0 < M:=by omega
         have h25 : ∀ z : {z:ℂ // z∈Z},∃ j∈range M,
             t z∈Icc (D3 a b M j) (D3 a b M (j+1)):=fun z=>by
           have:=ht_icc z; rw [D9 hab hM_pos] at this; obtain ⟨j,hj,h⟩:=mem_iUnion₂.mp this; exact ⟨j,hj,h⟩
         choose j_of hj_range hj_icc using h25
         have h26 : Function.Injective j_of:=fun z₁ z₂ heq=>by
           by_contra hne
           have h1:=hj_icc z₁; have h2:=hj_icc z₂; rw [heq] at h1
           have h27 : |t z₁-t z₂|≤(b-a)/(M:ℝ):=by
             rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,D6 a b M (j_of z₂)]
           have h28:=h61 z₁ z₂ hne
           have h29 : (b-a)/(M:ℝ)≤(b-a)/((m₁+M₀:ℕ):ℝ) :=
             div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by exact_mod_cast (by omega : 0 < m₁+M₀))
               (by exact_mod_cast (by omega : m₁+M₀≤M))
           linarith
         have h30 : ∀ z : {z:ℂ // z∈Z},s∈h9 m (j_of z):=fun z =>
           ⟨(s,t z),⟨hsB,hj_icc z,by rw [hγext_eq _ (ht_icc z),ht_eq z]; exact ((Set.Finite.mem_toFinset hs_fin).mp z.2).2⟩,rfl⟩
         rw [show (Z.card:ℝ≥0∞)=∑ _j∈Finset.univ.image j_of,(1:ℝ≥0∞) by
           rw [Finset.sum_const,Finset.card_image_of_injective _ h26,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]]
         refine (Finset.sum_le_sum fun j hj=>?_ : ∑ _j∈Finset.univ.image j_of,(1:ℝ≥0∞) ≤ ∑ j∈Finset.univ.image j_of,(h9 m j).indicator (fun _=>(1:ℝ≥0∞)) s).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj=>by
           rcases Finset.mem_image.mp hj with ⟨z,_,rfl⟩; exact hj_range z) (fun _ _ _=>zero_le))
         rcases Finset.mem_image.mp hj with ⟨z,_,rfl⟩; rw [Set.indicator_of_mem (h30 z)]
       exact le_liminf_of_le (by isBoundedDefault) h24
     · rw [Set.indicator_of_notMem hsB]; exact zero_le
   have h32 : ∀ m:ℕ,∫⁻ s,F_m m s ∂volume≤ofReal ((∫ t in a..b,f_α t)+2*η*(b-a)):=by
     intro m
     set M:=m+M₀
     have hM_pos : 0 < M:=by omega
     let gp:=D3 a b M
     have h33 : (b-a)/(M:ℝ) < δ:=by
       have h1 : (b-a)/(M₀:ℝ) < δ:=by rw [div_lt_iff₀ (Nat.cast_pos.mpr h8)]; linarith [(div_lt_iff₀ hδ_pos).mp h59]
       exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (Nat.cast_pos.mpr h8) (by exact_mod_cast (by omega : M₀≤M))).trans_lt h1
     rw [lintegral_finset_sum _ fun j _=>measurable_const.indicator (h10 m j)]
     have h34 : ∀ j∈range M,
         ∫⁻ s,(h9 m j).indicator (fun _=>(1:ℝ≥0∞)) s ∂volume ≤
           ofReal ((f_α (gp j)+η)*((b-a)/(M:ℝ))):=by
       intro j hj
       have h13:=D8 hab hM_pos (Finset.mem_range.mp hj)
       set t₀:=gp j
       set t₁:=gp (j+1)
       have hle:=D7 hab M (Nat.le_succ j)
       have h36:=D6 a b M j
       rename_bvar z→z
       have h37 : t₀∈Icc a b:=h13 (left_mem_Icc.mpr hle)
       let s_α:ℝ→ℝ:=fun t=>(γ t*eα).re
       have h38 : ContinuousOn s_α (Icc t₀ t₁) :=
         Complex.continuous_re.comp_continuousOn ((hcont.mono h13).mul continuousOn_const)
       obtain ⟨t_min,h62,h63⟩:=isCompact_Icc.exists_isMinOn ⟨t₀,left_mem_Icc.mpr hle⟩ h38
       have h39 : ∀ x∈Icc t₀ t₁,∀ y∈Icc t₀ t₁,
           |s_α x-s_α y|≤(f_α t₀+η)*((b-a)/(M:ℝ)):=fun x hx y hy=>by
         let g:ℝ→ℂ:=fun t=>γ t-(t:ℂ)*γ' t₀
         have h40 : ∀ t∈Icc t₀ t₁,HasDerivAt g (γ' t-γ' t₀) t:=fun t ht =>
           (hderiv t (h13 ht)).sub (by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (γ' t₀))
         have h41 : ∀ t∈Icc t₀ t₁,‖γ' t-γ' t₀‖≤η:=fun t ht =>
           (by simpa [dist_eq_norm] using hδ t (h13 ht) t₀ h37 (by
             rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2,h36]) : ‖γ' t-γ' t₀‖ < η).le
         have hc:=(convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
           (fun t ht=>(h40 t ht).hasDerivWithinAt) h41 hy hx
         have h42 : g x-g y=(γ x-γ y)-((x-y:ℝ):ℂ)*γ' t₀:=by
           simp only [g,Complex.ofReal_sub]; ring
         rw [h42] at hc
         have h43 : s_α x-s_α y=((x-y:ℝ)*(γ' t₀*eα).re) +
             (((γ x-γ y)-((x-y:ℝ):ℂ)*γ' t₀)*eα).re:=by
           simp only [s_α,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
             sub_mul,add_mul,mul_assoc]; ring
         rename_bvar z→z
         have h1:=Complex.abs_re_le_norm (((γ x-γ y)-((x-y:ℝ):ℂ)*γ' t₀)*eα)
         rw [norm_mul,h0,mul_one] at h1
         have h44 : ‖x-y‖≤(b-a)/(M:ℝ):=by
           rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,h36]
         have h45 : |s_α x-s_α y|≤|x-y| * f_α t₀+η*‖x-y‖:=by
           rw [h43,← abs_mul]
           exact (abs_add_le _ _).trans (add_le_add_right (h1.trans hc) _)
         have hnn : 0≤f_α t₀+η:=by positivity
         nlinarith [show |x-y|=‖x-y‖ from rfl]
       let r_α:=(f_α t₀+η)*((b-a)/(M:ℝ))
       rename_bvar z→z
       have h47 : h9 m j⊆Icc (s_α t_min) (s_α t_min+r_α):=by
         rintro s ⟨⟨s',t⟩,⟨_,ht_icc,hteq⟩,hs'⟩
         rw [← show s_α t=s by rw [← hs']; simpa [s_α,hγext_eq t (h13 ht_icc)] using hteq]
         exact ⟨h63 ht_icc,by linarith [(abs_le.mp (h39 t ht_icc t_min h62)).2]⟩
       calc ∫⁻ s,(h9 m j).indicator (fun _=>(1:ℝ≥0∞)) s ∂volume
           ≤ ∫⁻ s,(Icc (s_α t_min) (s_α t_min+r_α)).indicator (fun _=>(1:ℝ≥0∞)) s ∂volume :=
             lintegral_mono fun s=>by
               by_cases hs : s∈h9 m j
               · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (h47 hs)]
               · rw [Set.indicator_of_notMem hs]; exact zero_le
         _=ofReal r_α:=by
             rw [lintegral_indicator measurableSet_Icc,lintegral_const,
               Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,add_sub_cancel_left,one_mul]
     rename_bvar z→z
     have hint_f : IntervalIntegrable f_α volume a b :=
       (Complex.continuous_re.comp_continuousOn (hcont'.mul continuousOn_const)).abs.intervalIntegrable_of_Icc hab
     have h48 : ∀ j∈range M,IntervalIntegrable f_α volume (gp j) (gp (j+1)):=fun j hj =>
       hint_f.mono_set (by
         rw [uIcc_of_le (D7 hab M (Nat.le_succ j)),uIcc_of_le hab]
         exact D8 hab hM_pos (Finset.mem_range.mp hj))
     have h49:=intervalIntegral.sum_integral_adjacent_intervals
       fun j hj=>h48 j (Finset.mem_range.mpr hj)
     rw [show gp 0=a from D4 a b M,show gp M=b from D5 a b hM_pos] at h49
     have h50 : ∑ j∈range M,(f_α (gp j)+η)*((b-a)/(M:ℝ)) ≤
         (∫ t in a..b,f_α t)+2*η*(b-a):=by
       have h51 : ∀ j∈range M,
           (f_α (gp j)+η)*((b-a)/(M:ℝ)) ≤
             (∫ t in (gp j)..(gp (j+1)),f_α t)+2*η*((b-a)/(M:ℝ)):=fun j hj=>by
         have h13:=D8 hab hM_pos (Finset.mem_range.mp hj)
         have hle:=D7 hab M (Nat.le_succ j)
         have h36:=D6 a b M j
         have ht0:=h13 (left_mem_Icc.mpr hle)
         have h53:=intervalIntegral.integral_mono_on hle intervalIntegrable_const (h48 j hj)
           fun t ht=>show f_α (gp j)-η≤f_α t from by
             have hn:=hδ t (h13 ht) (gp j) ht0 (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2,h36])
             have h3:=Complex.abs_re_le_norm ((γ' (gp j)-γ' t)*eα)
             rw [norm_mul,h0,mul_one,norm_sub_rev] at h3
             have h54 : (γ' (gp j)*eα).re-(γ' t*eα).re=((γ' (gp j)-γ' t)*eα).re:=by simp [sub_mul]
             linarith [abs_sub_abs_le_abs_sub (γ' (gp j)*eα).re (γ' t*eα).re,
               h54 ▸ h3.trans (by simpa [dist_eq_norm] using hn.le)]
         rw [intervalIntegral.integral_const,h36,smul_eq_mul,mul_comm] at h53
         have h55 : 0≤(b-a)/(M:ℝ):=div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
         nlinarith
       calc ∑ j∈range M,_≤∑ j∈range M,((∫ t in (gp j)..(gp (j+1)),f_α t)+2*η*((b-a)/(M:ℝ))) :=
             Finset.sum_le_sum h51
         _=(∑ j∈range M,∫ t in (gp j)..(gp (j+1)),f_α t)+(M:ℝ)*(2*η*((b-a)/(M:ℝ))):=by
             rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
         _=_:=by rw [h49]; have hM0 : (M:ℝ)≠0:=Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp
     calc ∑ j∈range M,∫⁻ s,(h9 m j).indicator (fun _=>(1:ℝ≥0∞)) s ∂volume
         ≤ ∑ j∈range M,ofReal ((f_α (gp j)+η)*((b-a)/(M:ℝ))):=Finset.sum_le_sum h34
       _=ofReal (∑ j∈range M,(f_α (gp j)+η)*((b-a)/(M:ℝ))) :=
           (ENNReal.ofReal_sum_of_nonneg fun _ _=>by positivity).symm
       _≤ofReal _:=ENNReal.ofReal_le_ofReal h50
   have h2 : 2*η*(b-a)≤ε:=by
     have h57 : 0 < b-a:=sub_pos.mpr hlt
     dsimp [η]; have : 2*(ε/(8*(b-a)))*(b-a)=1/4*ε:=by field_simp; ring
     linarith
   rename_bvar z→z
   have h58 : 0≤∫ t in a..b,f_α t:=intervalIntegral.integral_nonneg hab fun _ _=>abs_nonneg _
   calc ∫⁻ s,B_s.indicator (fun s=>D34 (γ '' Icc a b) α s) s ∂volume
       ≤ ∫⁻ s,liminf (fun m=>F_m m s) atTop ∂volume:=lintegral_mono_ae h15
     _≤liminf (fun m=>∫⁻ s,F_m m s ∂volume) atTop:=lintegral_liminf_le h14
     _≤ofReal ((∫ t in a..b,f_α t)+2*η*(b-a)) :=
         liminf_le_of_frequently_le' (Eventually.of_forall h32).frequently
     _≤ofReal ((∫ t in a..b,f_α t)+ε):=ENNReal.ofReal_le_ofReal (by linarith)
     _=ofReal (∫ t in a..b,f_α t)+ofReal ε:=ENNReal.ofReal_add h58 hε.le
private lemma D78 (φ ε:ℝ) (hε : 0≤ε) :
   volume {α∈Icc (0:ℝ) π | |cos (φ-α)|≤ε}≤ofReal (2*π*ε):=by
 let k₀:ℤ:=⌊(φ-π/2)/π⌋
 let I_k:ℤ→Set ℝ:=fun k =>
   Icc (φ-(k:ℝ)*π-π/2) (φ-(k:ℝ)*π-π/2+(π/2)*ε) ∪
   Icc (φ-(k:ℝ)*π+π/2-(π/2)*ε) (φ-(k:ℝ)*π+π/2)
 have h2 : {α∈Icc (0:ℝ) π | |cos (φ-α)|≤ε}⊆I_k k₀∪I_k (k₀+1):=by
   intro α ⟨hα,hcos⟩
   have h3 : (k₀:ℝ)*π≤φ-π/2:=by
     have:=Int.floor_le ((φ-π/2)/π)
     rwa [le_div_iff₀ Real.pi_pos] at this
   have h4 : φ-π/2 < ((k₀+1:ℤ):ℝ)*π:=by
     have:=Int.lt_floor_add_one ((φ-π/2)/π)
     rw [div_lt_iff₀ Real.pi_pos] at this
     exact_mod_cast (by push_cast; linarith : φ-π/2 < ((k₀:ℝ)+1)*π)
   let x:=φ-α
   have hx_icc : x∈Icc (φ-π) φ:=⟨by linarith [hα.2],by linarith [hα.1]⟩
   have h5 : ∃ k:ℤ,(k=k₀ ∨ k=k₀+1)∧x-(k:ℝ)*π∈Icc (-π/2) (π/2):=by
     by_cases h6 : x≤(k₀:ℝ)*π+π/2
     · refine ⟨k₀,Or.inl rfl,?_,?_⟩ <;> linarith [hx_icc.1,h3]
     · refine ⟨k₀+1,Or.inr rfl,?_,?_⟩
       · push_cast; linarith [not_le.mp h6]
       · push_cast at h4 ⊢; linarith [hx_icc.2,h4]
   rcases h5 with ⟨k,hk_or,ht_icc⟩
   rename_bvar z→z
   set t:=x-(k:ℝ)*π
   have h7 : |cos (φ-α)|=sin (π/2 - |t|):=by
     rw [show φ-α=t+(k:ℝ)*π by dsimp [t,x]; ring,
       Real.cos_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,
       ← Real.cos_abs t,← Real.sin_pi_div_two_sub,abs_of_nonneg]
     have harg : π/2 - |t|∈Icc (0:ℝ) (π/2) :=
       ⟨by linarith [abs_le.mpr ⟨by linarith [ht_icc.1],ht_icc.2⟩],by linarith [abs_nonneg t]⟩
     exact Real.sin_nonneg_of_mem_Icc ⟨harg.1,harg.2.trans (by linarith [Real.pi_pos])⟩
   have hsin_lb : 2/π*(π/2 - |t|)≤ sin (π/2 - |t|):=by
     have harg : π/2 - |t|∈Icc (0:ℝ) (π/2) :=
       ⟨by linarith [abs_le.mpr ⟨by linarith [ht_icc.1],ht_icc.2⟩],by linarith [abs_nonneg t]⟩
     rcases eq_or_lt_of_le harg.1 with h0 | hpos
     · rw [← h0]; simp
     · rcases eq_or_lt_of_le harg.2 with hpi | hlt
       · rw [hpi,Real.sin_pi_div_two]; exact le_of_eq (by field_simp)
       · exact (Real.mul_lt_sin hpos hlt).le
   have h8 : π/2-(π/2)*ε≤|t|:=by
     have h1 : 2/π*(π/2 - |t|)≤ε:=hsin_lb.trans (h7 ▸ hcos)
     have h2 : π/2*(2/π*(π/2 - |t|))=π/2 - |t|:=by field_simp
     linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ)≤ π/2)]
   have h9 : α∈I_k k:=by
     have hα_eq : α=φ-(k:ℝ)*π-t:=by dsimp [t,x]; ring
     rw [hα_eq]
     rcases le_total t 0 with ht0 | ht0
     · rw [abs_of_nonpos ht0] at h8
       exact Or.inr ⟨by linarith,by linarith [ht_icc.1]⟩
     · rw [abs_of_nonneg ht0] at h8
       exact Or.inl ⟨by linarith [ht_icc.2],by linarith⟩
   rcases hk_or with rfl | rfl
   · exact Or.inl h9
   · exact Or.inr h9
 have h10 : ∀ k:ℤ,volume (I_k k)≤ofReal (π*ε):=fun k=>by
   calc volume (I_k k)
       ≤ volume (Icc (φ-(k:ℝ)*π-π/2) (φ-(k:ℝ)*π-π/2+(π/2)*ε)) +
         volume (Icc (φ-(k:ℝ)*π+π/2-(π/2)*ε) (φ-(k:ℝ)*π+π/2)) :=
         measure_union_le _ _
     _=ofReal ((π/2)*ε)+ofReal ((π/2)*ε):=by
         rw [Real.volume_Icc,Real.volume_Icc]
         congr 2 <;> ring
     _=ofReal (π*ε):=by
         rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
         congr 1; ring
 calc volume {α∈Icc (0:ℝ) π | |cos (φ-α)|≤ε}
     ≤ volume (I_k k₀∪I_k (k₀+1)):=measure_mono h2
   _≤volume (I_k k₀)+volume (I_k (k₀+1)):=measure_union_le _ _
   _≤ofReal (π*ε)+ofReal (π*ε):=add_le_add (h10 k₀) (h10 (k₀+1))
   _=ofReal (2*π*ε):=by
       rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
       congr 1; ring
private lemma D79 (z:ℂ) (k n:ℕ) (hkn : k≤n) (hn : 1≤n)
   (hz : ‖z‖≤1/(8*(n:ℝ))) :
   ‖(1+z)^k-1‖≤2*(k:ℝ)*‖z‖:=by
 induction k with
 | zero=>simp
 | succ k ih =>
   have h1:=ih (by omega)
   have hn_pos : (0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega : 0 < n)
   have h0 : 2*(k:ℝ)*‖z‖≤1/4:=by
     have h2 : (k:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega : k≤n)
     calc 2*(k:ℝ)*‖z‖≤2*(n:ℝ)*(1/(8*(n:ℝ))):=by gcongr
       _=1/4:=by field_simp [hn_pos.ne'] <;> ring
   have h3 : ‖(1+z)^k‖≤5/4:=by
     calc ‖(1+z)^k‖=‖1+((1+z)^k-1)‖:=by congr 1; ring
       _≤‖(1:ℂ)‖+‖(1+z)^k-1‖:=norm_add_le _ _
       _≤1+2*(k:ℝ)*‖z‖:=by rw [norm_one]; exact add_le_add_right h1 1
       _≤5/4:=by linarith
   have h4 : (1+z)^(k+1)-1=(1+z)^k*z+((1+z)^k-1):=by ring
   rw [h4]
   calc ‖(1+z)^k*z+((1+z)^k-1)‖
       ≤ ‖(1+z)^k*z‖+‖(1+z)^k-1‖:=norm_add_le _ _
     _=‖(1+z)^k‖*‖z‖+‖(1+z)^k-1‖:=by rw [norm_mul]
     _≤(5/4)*‖z‖+2*(k:ℝ)*‖z‖ :=
         add_le_add (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) h1
     _≤2*((k+1:ℕ):ℝ)*‖z‖:=by push_cast; linarith [norm_nonneg z]
private lemma D80 {n:ℕ} (hn : 3≤n) :
   ∃ α₁ α₂ s₀:ℝ,0 < α₁∧α₁ < α₂∧α₂ < π∧0 < s₀ ∧
     (∀ α∈Icc α₁ α₂,cos ((n:ℝ)*(α+π/2))≠0) ∧
     (∀ α∈Icc α₁ α₂,∀ s∈Icc (-s₀) s₀,
       D34 {u:ℂ | ((X^n:ℂ[X]).eval u).re=-1} α s≤((n-1:ℕ):ℝ≥0∞)):=by
 have h2 : 1≤n:=by omega
 have hn_pos : (0:ℝ) < (n:ℝ):=by exact_mod_cast h2
 have h3 : (3:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 let α₀:ℝ:=if Even n then π/2 else π/2-π/(n:ℝ)
 let α₁:ℝ:=α₀-π/(8*(n:ℝ))
 let α₂:ℝ:=α₀+π/(8*(n:ℝ))
 rename_bvar z→z
 let s₀:ℝ:=1/(16*(n:ℝ))
 have hα₀_lo : π/6≤α₀:=by
   dsimp [α₀]; split_ifs
   · linarith [Real.pi_pos]
   · have h1 : π/(n:ℝ)≤π/3:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
     linarith
 have hα₀_hi : α₀≤π/2:=by
   dsimp [α₀]; split_ifs
   · exact le_rfl
   · have : 0≤π/(n:ℝ):=div_nonneg Real.pi_pos.le hn_pos.le
     linarith
 have h4 : π/(8*(n:ℝ))≤π/24 :=
   div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
 have h5 : 0 < s₀:=by dsimp [s₀]; positivity
 let k₀:ℕ:=if Even n then n/2 else (n-1)/2
 rename_bvar z→z
 have h6 : (n:ℝ)*(α₀+π/2)=((2*k₀:ℤ):ℝ)*π:=by
   by_cases he : Even n
   · obtain ⟨r,hr⟩:=he
     have hk : k₀=r:=by dsimp [k₀]; rw [if_pos ⟨r,hr⟩]; omega
     rw [hk]; dsimp [α₀]; rw [if_pos ⟨r,hr⟩]
     have h7 : (n:ℝ)=2*(r:ℝ):=by exact_mod_cast (by omega : n=2*r)
     rw [h7]; push_cast; ring
   · have h8 : Odd n:=Nat.not_even_iff_odd.mp he
     obtain ⟨r,hr⟩:=h8
     have hk : k₀=r:=by dsimp [k₀]; rw [if_neg he]; omega
     rw [hk]; dsimp [α₀]; rw [if_neg he]
     have h7 : (n:ℝ)=2*(r:ℝ)+1:=by exact_mod_cast (by omega : n=2*r+1)
     field_simp [hn_pos.ne']
     rw [h7]; push_cast; ring
 have h9 : ∀ α∈Icc α₁ α₂,1/2≤cos ((n:ℝ)*(α+π/2)):=by
   intro α hα
   let δ:ℝ:=(n:ℝ)*(α-α₀)
   have hδ_abs : |δ|≤π/8:=by
     have h10 : |α-α₀|≤π/(8*(n:ℝ)):=by
       rw [abs_le]; dsimp [α₁,α₂] at hα; constructor <;> linarith [hα.1,hα.2]
     dsimp [δ]; rw [abs_mul,abs_of_pos hn_pos]
     calc (n:ℝ) * |α-α₀|≤(n:ℝ)*(π/(8*(n:ℝ))) :=
           mul_le_mul_of_nonneg_left h10 hn_pos.le
       _=π/8:=by field_simp [hn_pos.ne'] <;> ring
   have h11 : (n:ℝ)*(α+π/2)=δ+((2*k₀:ℤ):ℝ)*π:=by
     dsimp [δ]; linarith [h6]
   rw [h11,Real.cos_add_int_mul_pi,show (-1:ℝ)^(2*k₀:ℤ)=1 by
     rw [show (2*k₀:ℤ)=2*(k₀:ℤ) by ring,zpow_mul]; norm_num,one_mul,← Real.cos_abs δ]
   rw [← Real.cos_pi_div_three]
   exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) (by linarith [Real.pi_pos])
     (hδ_abs.trans (by linarith [Real.pi_pos]))
 have h4p : 0 < π/(8*(n:ℝ)):=div_pos Real.pi_pos (by linarith)
 refine ⟨α₁,α₂,s₀,by dsimp [α₁]; linarith [Real.pi_pos],by dsimp [α₁,α₂]; linarith [Real.pi_pos],
   by dsimp [α₂]; linarith [Real.pi_pos],h5,fun α hα=>(lt_of_lt_of_le (by norm_num) (h9 α hα)).ne',
   fun α hα s hs=>?_⟩
 let E:Set ℂ:={u:ℂ | ((X^n:ℂ[X]).eval u).re=-1}
 let φ:ℝ→ℂ:=fun t=>((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)
 let f:ℝ→ℝ:=fun t=>((φ t)^n).re
 rename_bvar z→z
 have h12 : E∩D33 α s⊆φ '' {t:ℝ | f t=-1}:=by
   intro u ⟨huE,huL⟩
   obtain ⟨t,rfl⟩:=(D35 α s u).mp huL
   refine ⟨t,?_,rfl⟩
   simpa [E,f,φ,eval_pow,eval_X] using huE
 have henc_le : (E∩D33 α s).encard≤{t:ℝ | f t=-1}.encard :=
   (Set.encard_mono h12).trans (Set.encard_image_le _ _)
 have h13 : {t:ℝ | f t=-1}.encard≤1:=by
   rw [Set.encard_le_one_iff]
   have h14 : ∀ t:ℝ,f t=-1→1/2≤|t|:=by
     intro t ht
     by_contra hlt
     rw [not_le] at hlt
     have hs_abs : |s|≤1/(16*(n:ℝ)):=abs_le.mpr hs
     have h15 : ‖φ t‖^2 < 1:=by
       have h16 : ‖φ t‖=‖(s:ℂ)+(t:ℂ)*I‖:=by
         dsimp [φ]; rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
       rw [h16,Complex.sq_norm,Complex.normSq_apply]
       simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
         Complex.I_im,mul_zero,sub_zero,add_zero,Complex.add_im,Complex.mul_im,mul_one,zero_add]
       have hs2 : s^2≤(1/48:ℝ)^2:=by
         rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) (hs_abs.trans (by
           exact one_div_le_one_div_of_le (by norm_num) (by linarith))) 2
       have ht2 : t^2≤(1/2:ℝ)^2:=by
         rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
       linarith
     have h19 : ‖φ t‖ < 1:=by
       have hnn : 0≤‖φ t‖:=norm_nonneg _
       nlinarith
     have h21 : ‖(φ t)^n‖ < 1:=by
       rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h19 (by omega)
     have h22 : |f t| < 1:=(Complex.abs_re_le_norm _).trans_lt h21
     rw [ht] at h22; norm_num at h22
   have h23 : I * exp ((α:ℂ)*I) =
       exp (((α+π/2:ℝ):ℂ)*I):=by
     have hI : exp (((π/2:ℝ):ℂ)*I)=I:=by
       rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_two,Real.sin_pi_div_two]; simp
     rw [show (((α+π/2:ℝ):ℂ))*I=((π/2:ℝ):ℂ)*I+(α:ℂ)*I by push_cast; ring,Complex.exp_add,hI]
   let e_n:ℂ:=exp ((((n:ℝ)*(α+π/2):ℝ):ℂ)*I)
   have h24 : (exp (((α+π/2:ℝ):ℂ)*I))^n=e_n:=by
     dsimp [e_n]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
   have h25 : 1/2≤e_n.re:=by
     dsimp [e_n]; rw [Complex.exp_ofReal_mul_I_re]; exact h9 α hα
   have h26 : ∀ t:ℝ,1/2≤|t|→∀ k≤n,
       1/4≤(e_n*(1-((s/t:ℝ):ℂ)*I)^k).re:=by
     intro t ht k hk
     have ht0 : t≠0:=by intro h0; rw [h0,abs_zero] at ht; norm_num at ht
     have h28 : ‖-((s/t:ℝ):ℂ)*I‖≤1/(8*(n:ℝ)):=by
       rw [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
         abs_div]
       have hs_abs : |s|≤1/(16*(n:ℝ)):=abs_le.mpr hs
       calc |s| / |t|≤(1/(16*(n:ℝ)))/(1/2) :=
             div_le_div₀ (by positivity) hs_abs (by norm_num) ht
         _=1/(8*(n:ℝ)):=by field_simp [hn_pos.ne'] <;> ring
     have h29 : ‖(1-((s/t:ℝ):ℂ)*I)^k-1‖≤1/4:=by
       have h1:=D79 (-((s/t:ℝ):ℂ)*I) k n hk h2 h28
       rw [show (1:ℂ)+-((s/t:ℝ):ℂ)*I=1-((s/t:ℝ):ℂ)*I by ring] at h1
       have h30 : (k:ℝ)≤(n:ℝ):=by exact_mod_cast hk
       calc ‖(1-((s/t:ℝ):ℂ)*I)^k-1‖
           ≤ 2*(k:ℝ)*‖-((s/t:ℝ):ℂ)*I‖:=h1
         _≤2*(n:ℝ)*(1/(8*(n:ℝ))):=by gcongr
         _=1/4:=by field_simp [hn_pos.ne'] <;> ring
     have h31 : ‖e_n*(1-((s/t:ℝ):ℂ)*I)^k-e_n‖≤1/4:=by
       rw [show e_n*(1-((s/t:ℝ):ℂ)*I)^k-e_n =
           e_n*((1-((s/t:ℝ):ℂ)*I)^k-1) by ring,
         norm_mul,(Complex.norm_exp_ofReal_mul_I _ : ‖e_n‖=1),one_mul]
       exact h29
     have h32:=(Complex.abs_re_le_norm _).trans h31
     rw [Complex.sub_re] at h32
     linarith [(abs_le.mp h32).1]
   rename_bvar z→z
   have h33 : ∀ t:ℝ,t≠0 →
       φ t=(t:ℂ)*exp (((α+π/2:ℝ):ℂ)*I) *
         (1-((s/t:ℝ):ℂ)*I):=fun t ht0=>by
     dsimp [φ]
     have htc : (t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ht0
     calc ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)
         = (t:ℂ)*(1-((s/t:ℝ):ℂ)*I) *
             (I * exp ((α:ℂ)*I)):=by
           have hq : ((s/t:ℝ):ℂ)*(t:ℂ)=(s:ℂ):=by push_cast; exact div_mul_cancel₀ _ htc
           linear_combination (-(exp ((α:ℂ)*I)))*hq+((t:ℂ)*((s/t:ℝ):ℂ)*exp ((α:ℂ)*I))*Complex.I_mul_I
       _=(t:ℂ)*exp (((α+π/2:ℝ):ℂ)*I) *
             (1-((s/t:ℝ):ℂ)*I):=by rw [h23]; ring
   have h35 : ∀ t:ℝ,f t=-1→t≤-1/2:=fun t ht=>by
     have h36:=h14 t ht
     by_contra hgt
     have h37 : 1/2≤t:=by
       rcases le_or_gt 0 t with h0 | h0
       · rwa [abs_of_nonneg h0] at h36
       · rw [abs_of_neg h0] at h36; linarith
     have ht0 : t≠0:=(by linarith : (0:ℝ) < t).ne'
     have h38 : (φ t)^n=((t^n:ℝ):ℂ) *
         (e_n*(1-((s/t:ℝ):ℂ)*I)^n):=by
       rw [h33 t ht0,mul_pow,mul_pow,h24,Complex.ofReal_pow]; ring
     have h39 : 0 < f t:=by
       dsimp [f]; rw [h38,Complex.re_ofReal_mul]
       exact mul_pos (pow_pos (by linarith) n) (by linarith [h26 t h36 n le_rfl])
     linarith
   intro t₁ t₂ ht₁ ht₂
   have h40:=h35 t₁ ht₁
   have h41:=h35 t₂ ht₂
   by_cases he : Even n
   · exfalso
     have ht0 : t₁≠0:=(by linarith : t₁ < 0).ne
     have h38 : (φ t₁)^n=((t₁^n:ℝ):ℂ) *
         (e_n*(1-((s/t₁:ℝ):ℂ)*I)^n):=by
       rw [h33 t₁ ht0,mul_pow,mul_pow,h24,Complex.ofReal_pow]; ring
     have h42 : 0≤t₁^n:=he.pow_nonneg t₁
     have h43 : 0≤f t₁:=by
       dsimp [f]; rw [h38,Complex.re_ofReal_mul]
       exact mul_nonneg h42 (by linarith [h26 t₁ (h14 t₁ ht₁) n le_rfl])
     have : f t₁=-1:=ht₁
     linarith
   · have h8 : Odd n:=Nat.not_even_iff_odd.mp he
     have h44 : Even (n-1):=by obtain ⟨r,hr⟩:=h8; exact ⟨r,by omega⟩
     have h45 : ∀ x∈interior (Iic (-1/2:ℝ)),0 < deriv f x:=fun x hx=>by
       have h46 : x≤-1/2:=Set.mem_Iic.mp (interior_subset hx)
       have hx0 : x≠0:=(by linarith : x < 0).ne
       have h48 : 1/2≤|x|:=by rw [abs_of_neg (by linarith)]; linarith
       have hφ_der : HasDerivAt φ (exp (((α+π/2:ℝ):ℂ)*I)) x:=by
         have hd0 : HasDerivAt (fun t:ℝ=>((s:ℂ)+(t:ℂ)*I) *
             exp ((α:ℂ)*I))
             (I * exp ((α:ℂ)*I)) x:=by
           have h0 : HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
           have h1:=((h0.mul_const I).const_add (s:ℂ)).mul_const (exp ((α:ℂ)*I))
           first | (rwa [one_mul] at h1) | (simpa using h1) | (convert h1 using 1 <;> first | simp | (ext; simp))
         rwa [h23] at hd0
       have h50 : HasDerivAt (fun t=>(φ t)^n)
           ((n:ℂ)*(φ x)^(n-1)*exp (((α+π/2:ℝ):ℂ)*I)) x:=by
         first | exact hφ_der.fun_pow n | exact hφ_der.pow n | simpa [Pi.pow_def] using hφ_der.pow n
       have hf_der : HasDerivAt f
           (((n:ℂ)*(φ x)^(n-1)*exp (((α+π/2:ℝ):ℂ)*I)).re) x:=by
         first | exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h50 | simpa [f] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h50
       rename_bvar z→z
       have h51 : (n:ℂ)*(φ x)^(n-1)*exp (((α+π/2:ℝ):ℂ)*I) =
           (((n:ℝ)*x^(n-1):ℝ):ℂ) *
             (e_n*(1-((s/x:ℝ):ℂ)*I)^(n-1)):=by
         rw [h33 x hx0,mul_pow,mul_pow]
         have h52 : (exp (((α+π/2:ℝ):ℂ)*I))^(n-1) *
             exp (((α+π/2:ℝ):ℂ)*I)=e_n:=by
           rw [← pow_succ,Nat.sub_add_cancel h2,h24]
         push_cast at h52 ⊢
         linear_combination ((n:ℂ)*(x:ℂ)^(n-1) *
           (1-((s:ℂ)/(x:ℂ))*I)^(n-1))*h52
       rw [hf_der.deriv,h51,Complex.re_ofReal_mul]
       have h53 : 0 < x^(n-1):=by
         obtain ⟨r,hr⟩:=h44
         have h54 : 0 < x^2:=sq_pos_of_ne_zero hx0
         rw [hr,show r+r=2*r by ring,pow_mul]
         exact pow_pos h54 r
       exact mul_pos (mul_pos hn_pos h53) (by linarith [h26 x h48 (n-1) (Nat.sub_le n 1)])
     have hf_cont : Continuous f:=by
       have hφ_c : Continuous φ :=
         (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
       exact Complex.continuous_re.comp (hφ_c.pow n)
     have hstrict : StrictMonoOn f (Iic (-1/2:ℝ)) :=
       strictMonoOn_of_deriv_pos (convex_Iic _) hf_cont.continuousOn h45
     exact hstrict.injOn h40 h41 ((show f t₁=-1 from ht₁).trans (show f t₂=-1 from ht₂).symm)
 have h55 : (E∩D33 α s).encard≤((n-1:ℕ):ℕ∞):=by
   have h1 : (1:ℕ∞)≤((n-1:ℕ):ℕ∞):=by exact_mod_cast (by omega : 1≤n-1)
   exact (henc_le.trans h13).trans h1
 simpa [D34,E] using ENat.toENNReal_mono h55
set_option maxHeartbeats 1600000 in
private lemma D81 {n:ℕ} (hn : 3≤n) {Q:ℂ[X]}
   (hQm : Q.Monic) (hQd : Q.natDegree=n) (hQ0 : Q.coeff 0=0)
   (hQn1 : Q.coeff (n-1)=0) (μ:ℝ) (hQne : Q≠X^n ∨ μ=-1) :
   ∃ c₀ > 0,∃ Λ₀ > 0,∀ Λ≥Λ₀,
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,
       D34 ({u:ℂ | (Q.eval u).re=μ}∩closedBall 0 Λ) α s ≤
         ofReal (4*(n:ℝ)*Λ-c₀):=by
 let Γ_Q:Set ℂ:={u:ℂ | (Q.eval u).re=μ}
 obtain ⟨α₁,α₂,s₀,hα1_pos,hα12,hα2_pi,hs₀_pos,h150,h151⟩ : ∃ α₁ α₂ s₀:ℝ,0 < α₁∧α₁ < α₂∧α₂ < π∧0 < s₀ ∧
     (∀ α∈Icc α₁ α₂,cos ((n:ℝ)*(α+π/2))≠0) ∧
     (∀ α∈Icc α₁ α₂,∀ s∈Icc (-s₀) s₀,D34 {u:ℂ | (Q.eval u).re=μ} α s≤((n-1:ℕ):ℝ≥0∞)):=by
   by_cases hq : Q=X^n
   · have h0 : μ=-1:=hQne.resolve_left (not_not.mpr hq)
     subst hq h0
     exact D80 hn
   · exact D71 hn hQm hQd hQ0 hQn1 hq μ
 have h5 : {α∈Icc α₁ α₂ | ∃ m:Fin (2*n),cos (D74 n m-α)=0}.Finite:=by
   rw [show {α∈Icc α₁ α₂ | ∃ m:Fin (2*n),cos (D74 n m-α)=0} =
       ⋃ m:Fin (2*n),{α∈Icc α₁ α₂ | cos (D74 n m-α)=0} by ext; simp]
   refine Set.finite_iUnion fun m=>?_
   have h1 : ∀ α:ℝ,cos (D74 n m-α)=0 ↔
       cos ((1:ℝ)*(α+(-D74 n m)))=0:=fun α=>by
     rw [one_mul,← Real.cos_neg]; congr 2; ring
   let h6:ℤ:=⌊(α₁-D74 n m)/π-1⌋
   let h7:ℤ:=⌈(α₂-D74 n m)/π+1⌉
   let F:Finset ℝ:=(Finset.Icc h6 h7).image
     fun k:ℤ=>D74 n m+(2*(k:ℝ)+1)*π/2
   refine F.finite_toSet.subset fun α ⟨hα,hcos⟩=>?_
   rw [Real.cos_eq_zero_iff] at hcos
   rcases hcos with ⟨k,hk⟩
   have h8 : α-D74 n m=(2*((-k-1:ℤ):ℝ)+1)*π/2:=by
     push_cast; linarith
   rename_bvar z→z
   let k':ℤ:=-k-1
   have h9 : h6≤k':=by
     refine Int.floor_le_iff.mpr ?_
     have h1' : α₁-D74 n m≤(2*(k':ℝ)+1)*π/2:=by linarith [hα.1]
     have h2' : (α₁-D74 n m)/π-1≤(k':ℝ):=by
       rw [sub_le_iff_le_add,div_le_iff₀ Real.pi_pos]; linarith
     push_cast; linarith
   have h10 : k'≤h7:=by
     refine Int.le_ceil_iff.mpr ?_
     have h1' : (2*(k':ℝ)+1)*π/2≤α₂-D74 n m:=by linarith [hα.2]
     have h2' : (k':ℝ)≤(α₂-D74 n m)/π+1:=by
       rw [← sub_le_iff_le_add,le_div_iff₀ Real.pi_pos]; linarith [Real.pi_pos]
     push_cast; linarith
   rw [Finset.mem_coe,Finset.mem_image]
   refine ⟨k',Finset.mem_Icc.mpr ⟨h9,h10⟩,?_⟩
   push_cast; linarith
 obtain ⟨α₀',hα₀'_oo,hα₀'_not⟩:=((Set.Ioo_infinite hα12).diff h5).nonempty
 have h12 : ∀ m:Fin (2*n),cos (D74 n m-α₀')≠0:=fun m h =>
   hα₀'_not ⟨Ioo_subset_Icc_self hα₀'_oo,m,h⟩
 have h13 : ∃ (α₁' α₂' δ_α:ℝ),α₁≤α₁'∧α₁' < α₂'∧α₂'≤α₂∧0 < δ_α ∧
     ∀ α∈Icc α₁' α₂',∀ m:Fin (2*n),δ_α≤|cos (D74 n m-α)|:=by
   haveI : NeZero (2*n):=⟨by omega⟩
   let δ_0:ℝ:=(univ:Finset (Fin (2*n))).inf' Finset.univ_nonempty
     fun m=>|cos (D74 n m-α₀')| / 2
   have hδ0_pos : 0 < δ_0:=(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ =>
     half_pos (abs_pos.mpr (h12 m))
   have hev1 : ∀ᶠ α in 𝓝 α₀',α∈Ioo α₁ α₂:=IsOpen.mem_nhds isOpen_Ioo hα₀'_oo
   have h15 : ∀ᶠ α in 𝓝 α₀',∀ m:Fin (2*n),δ_0 < |cos (D74 n m-α)|:=by
     rw [eventually_all]
     intro m
     have hc : Tendsto (fun α:ℝ=>|cos (D74 n m-α)|) (𝓝 α₀')
         (𝓝 |cos (D74 n m-α₀')|):=by
       exact (Real.continuous_cos.comp (continuous_const.sub continuous_id)).abs.continuousAt
     have hlt : δ_0 < |cos (D74 n m-α₀')|:=by
       have:=Finset.inf'_le (fun m=>|cos (D74 n m-α₀')| / 2) (Finset.mem_univ m)
       have h16 : 0 < |cos (D74 n m-α₀')|:=abs_pos.mpr (h12 m)
       linarith
     exact hc.eventually (lt_mem_nhds hlt)
   obtain ⟨r,h152,h153⟩:=Metric.mem_nhds_iff.mp (hev1.and h15)
   refine ⟨α₀'-r/2,α₀'+r/2,δ_0,?_,by linarith,?_,hδ0_pos,fun α hα m=>?_⟩
   · exact (h153 (mem_ball.mpr (show dist (α₀'-r/2) α₀' < r by rw [Real.dist_eq,abs_lt]; constructor <;> linarith))).1.1.le
   · exact (h153 (mem_ball.mpr (show dist (α₀'+r/2) α₀' < r by rw [Real.dist_eq,abs_lt]; constructor <;> linarith))).1.2.le
   · have h17 : α∈ball α₀' r:=mem_ball.mpr (by
       rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hα.1,hα.2])
     exact ((h153 h17).2 m).le
 rename_bvar z→z
 obtain ⟨α₁',α₂',δ_α,hα1_le,hα12',hα2_le,hδα_pos,h154⟩:=h13
 let h18:ℝ:=(α₂'-α₁')*(2*s₀)
 have h19 : 0 < h18:=by positivity
 obtain ⟨R_tail,C_y,C_d,y_tail,h155,hCy_pos,hCd_pos,h156,h157,h158⟩ :=
   D76 hn hQm hQd hQ0 hQn1 μ
 let h20:ℝ:=max (max (R_tail+1) (s₀+1))
   (max (4*C_y+4) (128*(n:ℝ)*π*(C_y+1+4*C_d*(1+C_d))/h18+8))
 have h21 : R_tail+1≤h20:=(le_max_left _ _).trans (le_max_left _ _)
 rename_bvar z→z
 have h22 : s₀+1≤h20:=(le_max_right _ _).trans (le_max_left _ _)
 have h23 : 4*C_y+4≤h20:=(le_max_left _ _).trans (le_max_right _ _)
 have h24 : 128*(n:ℝ)*π*(C_y+1+4*C_d*(1+C_d))/h18+8≤h20 :=
   (le_max_right _ _).trans (le_max_right _ _)
 have h25 : 8≤h20:=by linarith [show 0≤128*(n:ℝ)*π*(C_y+1+4*C_d*(1+C_d))/h18 by positivity]
 have h26 : R_tail/2≤h20-1:=by linarith
 have h27 : h20/2≤h20-1:=by linarith
 rename_bvar z→z
 let Λ₀:ℝ:=max (h20+1) (max (h20/δ_α) (16*(n:ℝ)^2*π*h20^2/h18+2))
 have hΛ₀_pos : 0 < Λ₀:=by positivity
 refine ⟨h18/2,half_pos h19,Λ₀,hΛ₀_pos,fun Λ hΛ=>?_⟩
 have hΛ_R : h20+1≤Λ:=(le_max_left _ _).trans hΛ
 have hΛ_δ : h20/δ_α≤Λ:=((le_max_left _ _).trans (le_max_right _ _)).trans hΛ
 have hΛ_err : 16*(n:ℝ)^2*π*h20^2/h18+2≤Λ :=
   ((le_max_right _ _).trans (le_max_right _ _)).trans hΛ
 have hΛ_pos : 0 < Λ:=by linarith
 rename_bvar z→z
 let Γ_Λ:Set ℂ:=Γ_Q∩closedBall 0 Λ
 have hΓΛ_comp : IsCompact Γ_Λ:=by
   have hc : IsClosed Γ_Q:=by
     have h28 : Continuous (fun u:ℂ=>(Q.eval u).re):=by fun_prop
     exact isClosed_singleton.preimage h28
   exact (isCompact_closedBall 0 Λ).of_isClosed_subset (hc.inter Metric.isClosed_closedBall) fun u hu=>hu.2
 have hmeas_2d:=D39 hΓΛ_comp hΛ_pos.le
 let h29:Set ℝ:=Icc (-h20) h20
 let h30:Set ℝ:=Icc (-Λ) Λ \ h29
 have h31 : Icc (-Λ) Λ=h29∪h30 :=
   (Set.union_diff_cancel (Icc_subset_Icc (by linarith) (by linarith))).symm
 rename_bvar z→z
 have h32 : Disjoint h29 h30:=disjoint_sdiff_self_right
 have h33 : MeasurableSet h30:=measurableSet_Icc.diff measurableSet_Icc
 let h34:ℝ × ℝ→ℝ≥0∞:=fun p =>
   (Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 Γ_Λ q.1 q.2) p
 have h35 :
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ_Λ α s =
       (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h29,h34 (α,s)) +
       (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h30,h34 (α,s)):=by
   have h36 : ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ_Λ α s =
       ∫⁻ α in Icc (0:ℝ) π,((∫⁻ s in h29,h34 (α,s))+(∫⁻ s in h30,h34 (α,s))):=by
     refine setLIntegral_congr_fun measurableSet_Icc (fun α hα=>?_)
     rw [h31,Measure.restrict_union h32 h33,lintegral_add_measure]
     congr 1
     · refine setLIntegral_congr_fun measurableSet_Icc (fun s hs=>?_)
       exact (Set.indicator_of_mem (show (α,s)∈Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ from ⟨hα,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩) (fun q:ℝ × ℝ=>D34 Γ_Λ q.1 q.2)).symm
     · refine setLIntegral_congr_fun h33 (fun s hs=>?_)
       exact (Set.indicator_of_mem (show (α,s)∈Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ from ⟨hα,hs.1⟩) (fun q:ℝ × ℝ=>D34 Γ_Λ q.1 q.2)).symm
   rw [h36,lintegral_add_left (hmeas_2d.lintegral_prod_right')]
 have hcos_fin:=D60 n (by omega) 0 π
 have h37 : ∀ᵐ α ∂(volume.restrict (Icc (0:ℝ) π)),
     cos ((n:ℝ)*(α+π/2))≠0:=by
   rw [ae_restrict_iff' measurableSet_Icc]
   have h38 : volume {α∈Icc (0:ℝ) π | cos ((n:ℝ)*(α+π/2))=0}=0 :=
     hcos_fin.measure_zero volume
   have h38' : ∀ᵐ α ∂volume,¬(α∈Icc (0:ℝ) π∧cos ((n:ℝ)*(α+π/2))=0):=by
     rw [MeasureTheory.ae_iff]; simpa only [not_not] using h38
   filter_upwards [h38'] with α hα_not hα_icc hcos
   exact hα_not ⟨hα_icc,hcos⟩
 rename_bvar z→z
 let φ_k:Fin n→ℝ:=fun k=>D74 n ⟨k.1,by omega⟩
 have h39 : ∀ (k:Fin n) (α:ℝ),
     |cos (D74 n ⟨k.1+n,by omega⟩ - α)|=|cos (φ_k k-α)|:=fun k α=>by
   have h40 : D74 n ⟨k.1+n,by omega⟩ - α=(φ_k k-α)+π:=by
     dsimp [φ_k,D74]
     push_cast
     have hn0 : (n:ℝ)≠0:=by positivity
     field_simp [hn0]; ring
   rw [h40,Real.cos_add_pi,abs_neg]
 let N₀:ℝ→ℝ→ℝ≥0∞:=fun α s =>
   ∑ k:Fin n,if |s|≤Λ * |cos (φ_k k-α)| then (1:ℝ≥0∞) else 0
 have h42 : ∀ α:ℝ,Measurable (N₀ α):=fun α=>by
   refine Finset.measurable_sum _ fun k _=>?_
   exact Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
     measurable_const measurable_const
 let E_in_bad:Set ℝ:=⋃ k:Fin n,{α∈Icc (0:ℝ) π | |cos (φ_k k-α)| < h20/Λ}
 have h43 : MeasurableSet E_in_bad:=by
   refine MeasurableSet.iUnion fun k=>measurableSet_Icc.inter ?_
   exact (isOpen_lt (by fun_prop : Continuous fun α:ℝ=>|cos (φ_k k-α)|) continuous_const).measurableSet
 rename_bvar z→z
 have h44 : volume E_in_bad≤ofReal ((n:ℝ)*(2*π*(h20/Λ))):=by
   calc volume E_in_bad
       ≤ ∑ k:Fin n,volume {α∈Icc (0:ℝ) π | |cos (φ_k k-α)| < h20/Λ}:=by
         have h:=measure_biUnion_finset_le (μ:=volume) univ
           fun k:Fin n=>{α∈Icc (0:ℝ) π | |cos (φ_k k-α)| < h20/Λ}
         simp only [Finset.mem_univ,Set.iUnion_true] at h; exact h
     _≤∑ k:Fin n,volume {α∈Icc (0:ℝ) π | |cos (φ_k k-α)|≤h20/Λ} :=
         Finset.sum_le_sum fun k _=>measure_mono fun α h=>⟨h.1,h.2.le⟩
     _≤∑ _k:Fin n,ofReal (2*π*(h20/Λ)) :=
         Finset.sum_le_sum fun k _=>D78 (φ_k k) (h20/Λ) (by positivity)
     _=ofReal ((n:ℝ)*(2*π*(h20/Λ))):=by
         rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,
           show (n:ℝ≥0∞)=ofReal (n:ℝ) from (ENNReal.ofReal_natCast n).symm,
           ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
 have h45 : ∀ᵐ α ∂(volume.restrict (Icc (0:ℝ) π)),
     (∫⁻ s in h29,h34 (α,s))+(Icc α₁' α₂').indicator (fun _=>ofReal (2*s₀)) α ≤
       (∫⁻ s in h29,N₀ α s)+E_in_bad.indicator (fun _=>ofReal ((n:ℝ)*(2*h20))) α:=by
   filter_upwards [ae_restrict_mem measurableSet_Icc,h37] with α hα hcos_ne
   have h46 : ∀ s:ℝ,D34 Γ_Λ α s≤(n:ℝ≥0∞):=fun s =>
     (ENat.toENNReal_mono (Set.encard_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))).trans
       (D59 (by omega) hQm hQd hcos_ne)
   have h47 : ∀ s∈h29,h34 (α,s)=D34 Γ_Λ α s:=fun s hs =>
     Set.indicator_of_mem (show (α,s)∈Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ from ⟨hα,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩) _
   by_cases h48 : α∈E_in_bad
   · have h49 : α∉Icc α₁' α₂':=fun hbox=>by
       rcases mem_iUnion.mp h48 with ⟨k,_,hcos_lt⟩
       have h1:=h154 α hbox ⟨k.1,by omega⟩
       change δ_α≤|cos (φ_k k-α)| at h1
       have h2 : h20/Λ≤δ_α:=(div_le_iff₀ hΛ_pos).mpr ((div_le_iff₀ hδα_pos).mp hΛ_δ |>.trans_eq (mul_comm _ _))
       linarith
     rw [Set.indicator_of_notMem h49,add_zero,Set.indicator_of_mem h48]
     have hle_n : ∫⁻ s in h29,h34 (α,s)≤∫⁻ _s in h29,(n:ℝ≥0∞) :=
       setLIntegral_mono' measurableSet_Icc fun s hs=>by rw [h47 s hs]; exact h46 s
     have hconst : ∫⁻ _s in h29,(n:ℝ≥0∞)=ofReal ((n:ℝ)*(2*h20)):=by
       rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,
         show h20 - -h20=2*h20 by ring,
         show (n:ℝ≥0∞)=ofReal (n:ℝ) from (ENNReal.ofReal_natCast n).symm,
         ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
     exact (hle_n.trans hconst.le).trans le_add_self
   · rw [Set.indicator_of_notMem h48,add_zero]
     have h50 : ∀ s∈h29,N₀ α s=(n:ℝ≥0∞):=fun s hs=>by
       have h51 : ∀ k:Fin n,|s|≤Λ * |cos (φ_k k-α)|:=fun k=>by
         have hge : h20/Λ≤|cos (φ_k k-α)|:=by
           by_contra hlt; apply h48; exact mem_iUnion.mpr ⟨k,hα,not_le.mp hlt⟩
         have h53 : |s|≤h20:=abs_le.mpr hs
         calc |s|≤h20:=h53
           _=Λ*(h20/Λ):=by field_simp [hΛ_pos.ne']
           _≤Λ * |cos (φ_k k-α)|:=by gcongr
       dsimp [N₀]
       simp [h51]
     by_cases hbox : α∈Icc α₁' α₂'
     · rw [Set.indicator_of_mem hbox]
       let h54:=Icc (-s₀) s₀
       let h55:=h29 \ h54
       have h56 : h54⊆h29:=Icc_subset_Icc (by linarith) (by linarith)
       have h57 : h29=h54∪h55:=(Set.union_diff_cancel h56).symm
       have h58 : Disjoint h54 h55:=disjoint_sdiff_self_right
       have h59 : MeasurableSet h55:=measurableSet_Icc.diff measurableSet_Icc
       rw [h57,Measure.restrict_union h58 h59,lintegral_add_measure,lintegral_add_measure]
       rename_bvar z→z
       have h60 : (∫⁻ s in h54,h34 (α,s))+ofReal (2*s₀)≤∫⁻ s in h54,N₀ α s:=by
         have h61 : ofReal (2*s₀)=∫⁻ _s in h54,(1:ℝ≥0∞):=by
           rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,
             show s₀ - -s₀=2*s₀ by ring,one_mul]
         rw [h61,← lintegral_add_right _ measurable_const]
         refine setLIntegral_mono' measurableSet_Icc fun s hs=>?_
         rw [h47 s (h56 hs),h50 s (h56 hs)]
         have h62:=h151 α ⟨hα1_le.trans hbox.1,hbox.2.trans hα2_le⟩ s hs
         have h63 : D34 Γ_Λ α s≤((n-1:ℕ):ℝ≥0∞) :=
           (ENat.toENNReal_mono (Set.encard_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))).trans h62
         have h64 : ((n-1:ℕ):ℝ≥0∞)+1=(n:ℝ≥0∞):=by
           norm_cast; omega
         exact (add_le_add_left h63 1).trans_eq h64
       have h65 : ∫⁻ s in h55,h34 (α,s)≤∫⁻ s in h55,N₀ α s:=by
         refine setLIntegral_mono' h59 fun s hs=>?_
         rw [h47 s hs.1,h50 s hs.1]
         exact h46 s
       calc (∫⁻ s in h54,h34 (α,s))+(∫⁻ s in h55,h34 (α,s))+ofReal (2*s₀)
           = ((∫⁻ s in h54,h34 (α,s))+ofReal (2*s₀))+(∫⁻ s in h55,h34 (α,s)):=by
             ring
         _≤(∫⁻ s in h54,N₀ α s)+(∫⁻ s in h55,N₀ α s):=add_le_add h60 h65
     · rw [Set.indicator_of_notMem hbox,add_zero]
       refine setLIntegral_mono' measurableSet_Icc fun s hs=>?_
       rw [h47 s hs,h50 s hs]
       exact h46 s
 have h66 : ∫⁻ α in Icc (0:ℝ) π,(Icc α₁' α₂').indicator (fun _=>ofReal (2*s₀)) α =
     ofReal h18:=by
   have h67 : Icc α₁' α₂'⊆Icc (0:ℝ) π :=
     Icc_subset_Icc (hα1_pos.le.trans hα1_le) (hα2_le.trans hα2_pi.le)
   rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
     Set.inter_eq_left.mpr h67,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
     Set.univ_inter,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith [hs₀_pos] : (0:ℝ)≤2*s₀)]
   congr 1; dsimp [h18]; ring
 have h68 : ∫⁻ α in Icc (0:ℝ) π,E_in_bad.indicator (fun _=>ofReal ((n:ℝ)*(2*h20))) α ≤
     ofReal (h18/4):=by
   rw [lintegral_indicator h43,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
   calc ofReal ((n:ℝ)*(2*h20))*(volume.restrict (Icc (0:ℝ) π)) E_in_bad
       ≤ ofReal ((n:ℝ)*(2*h20))*volume E_in_bad:=by
         gcongr; exact Measure.restrict_le_self
     _≤ofReal ((n:ℝ)*(2*h20))*ofReal ((n:ℝ)*(2*π*(h20/Λ))):=by
         gcongr
     _=ofReal (((n:ℝ)*(2*h20))*((n:ℝ)*(2*π*(h20/Λ)))) :=
         (ENNReal.ofReal_mul (by positivity)).symm
     _≤ofReal (h18/4):=by
         refine ENNReal.ofReal_le_ofReal ?_
         rw [show ((n:ℝ)*(2*h20))*((n:ℝ)*(2*π*(h20/Λ))) =
             (4*(n:ℝ)^2*π*h20^2)/Λ by ring,
           div_le_div_iff₀ hΛ_pos (by norm_num)]
         have h1 : 16*(n:ℝ)^2*π*h20^2≤h18*Λ:=by
           have:=(div_le_iff₀ h19).mp (show 16*(n:ℝ)^2*π*h20^2/h18≤Λ by linarith)
           linarith
         linarith
 have h69 : ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h29,N₀ α s =
     ∑ k:Fin n,∫⁻ α in Icc (0:ℝ) π,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|)):=by
   have h70 : ∀ α:ℝ,∫⁻ s in h29,N₀ α s =
       ∑ k:Fin n,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|)):=by
     intro α
     dsimp [N₀]
     rw [lintegral_finset_sum _ fun k _=>Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
       measurable_const measurable_const]
     refine Finset.sum_congr rfl fun k _=>?_
     set M_k:=min h20 (Λ * |cos (φ_k k-α)|)
     have h71 : 0≤M_k:=le_min (by linarith) (by positivity)
     have h72 : M_k≤h20:=min_le_left _ _
     have h73 : (fun s:ℝ=>if |s|≤Λ * |cos (φ_k k-α)| then (1:ℝ≥0∞) else 0) =
         (Icc (-(Λ * |cos (φ_k k-α)|)) (Λ * |cos (φ_k k-α)|)).indicator (fun _=>(1:ℝ≥0∞)):=by
       ext s; simp only [Set.indicator,mem_Icc,abs_le]
     rw [h73,lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
       show Icc (-(Λ * |cos (φ_k k-α)|)) (Λ * |cos (φ_k k-α)|)∩h29=Icc (-M_k) M_k by
         ext s; simp only [Set.mem_inter_iff,mem_Icc,h29,M_k]
         constructor
         · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
           exact ⟨neg_le.mp (le_min (neg_le.mp h3) (neg_le.mp h1)),le_min h4 h2⟩
         · intro ⟨h1,h2⟩
           exact ⟨⟨by linarith [min_le_right h20 (Λ * |cos (φ_k k-α)|)],
               by linarith [min_le_right h20 (Λ * |cos (φ_k k-α)|)]⟩,
             ⟨by linarith [min_le_left h20 (Λ * |cos (φ_k k-α)|)],
               by linarith [min_le_left h20 (Λ * |cos (φ_k k-α)|)]⟩⟩,
       lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,
       one_mul]
     congr 1; ring
   simp_rw [h70]
   rw [lintegral_finset_sum _ fun k _=>(by fun_prop : Continuous fun α:ℝ=>2*min h20 (Λ * |cos (φ_k k-α)|)).measurable.ennreal_ofReal]
 have h74 : (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h29,h34 (α,s))+ofReal h18 ≤
     (∑ k:Fin n,∫⁻ α in Icc (0:ℝ) π,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|))) +
       ofReal (h18/4):=by
   have hl:=lintegral_mono_ae h45
   rw [lintegral_add_right _ (Measurable.indicator measurable_const measurableSet_Icc),
     lintegral_add_right _ (Measurable.indicator measurable_const h43),
     h66,h69] at hl
   exact hl.trans (add_le_add_right h68 _)
 rename_bvar z→z
 let γ_tail:Fin (2*n)→ℝ→ℂ:=fun m r =>
   exp ((D74 n m:ℂ)*I)*((r:ℂ)+(y_tail m r:ℂ)*I)
 let K_m:Fin (2*n)→Set ℂ:=fun m=>γ_tail m '' Icc (h20-1) Λ
 have h75 : ∀ m,ContinuousOn (γ_tail m) (Icc (h20-1) Λ):=fun m r hr=>by
   have hy':=(h157 m r (by linarith [hr.1])).2.1
   exact (((Complex.ofRealCLM.hasDerivAt (x:=r)).add
     (hy'.ofReal_comp.mul_const I)).const_mul _).continuousAt.continuousWithinAt
 have h76 : ∀ m,IsCompact (K_m m):=fun m =>
   isCompact_Icc.image_of_continuousOn (h75 m)
 have hKm_sub_Γ : ∀ m,K_m m⊆Γ_Q:=by
   rintro m _ ⟨r,hr,rfl⟩
   exact (h156 m r (by linarith [hr.1])).2.2
 have h77 : ∀ α s:ℝ,s∈h30 →
     Γ_Λ∩D33 α s⊆⋃ m:Fin (2*n),K_m m∩D33 α s:=by
   intro α s hs u ⟨huΓΛ,huL⟩
   have h78 : h20≤‖u‖:=by
     have h53 : h20 < |s|:=by
       by_contra hle; rw [not_lt] at hle
       exact hs.2 (abs_le.mp hle)
     have hre:=Complex.abs_re_le_norm (u*exp (-((α:ℂ)*I)))
     have h80 : ‖exp (-((α:ℂ)*I))‖=1:=by
       rw [show -((α:ℂ)*I)=((-α:ℝ):ℂ)*I by push_cast; ring,
         Complex.norm_exp_ofReal_mul_I]
     rw [norm_mul,h80,mul_one] at hre
     change (u*exp (-((α:ℂ)*I))).re=s at huL
     rw [huL] at hre; linarith
   obtain ⟨m,r,_,hu_eq,h159,h160⟩:=h158 u (by linarith : R_tail≤‖u‖) huΓΛ.1
   have h81 : ‖u‖≤Λ:=D11.mp huΓΛ.2
   exact mem_iUnion.mpr ⟨m,⟨r,⟨by linarith,by linarith⟩,hu_eq.symm⟩,huL⟩
 rename_bvar z→z
 have h82 : ∀ (α:ℝ) (s:ℝ),α∈Icc (0:ℝ) π→s∈h30 →
     h34 (α,s)≤∑ m:Fin (2*n),
       (Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 (K_m m) q.1 q.2) (α,s):=by
   intro α s hα hs
   have hmem : (α,s)∈Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ:=⟨hα,hs.1⟩
   have e : ∀ m:Fin (2*n),(Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q:ℝ × ℝ=>D34 (K_m m) q.1 q.2) (α,s)=D34 (K_m m) α s:=fun m=>Set.indicator_of_mem hmem _
   rw [show h34 (α,s)=D34 Γ_Λ α s from Set.indicator_of_mem hmem _]
   simp_rw [e]
   have h83 : (Γ_Λ∩D33 α s).encard≤∑ m:Fin (2*n),(K_m m∩D33 α s).encard :=
     (Set.encard_mono (h77 α s hs)).trans (by
       simpa using Finset.set_encard_biUnion_le (univ:Finset (Fin (2*n)))
         fun m=>K_m m∩D33 α s)
   have h84 : ∀ (S:Finset (Fin (2*n))) (f:Fin (2*n)→ℕ∞),
       (∑ x∈S,f x).toENNReal=∑ x∈S,(f x).toENNReal:=fun S f=>by
     induction S using Finset.induction_on with
     | empty=>simp [ENat.toENNReal_zero]
     | @insert x S hx ih=>rw [Finset.sum_insert hx,Finset.sum_insert hx,ENat.toENNReal_add,ih]
   dsimp [D34]
   rw [← h84 univ fun m=>(K_m m∩D33 α s).encard]
   exact ENat.toENNReal_mono h83
 have h85 : ∀ m,Measurable (fun α:ℝ =>
     ∫⁻ s in h30,(Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 (K_m m) q.1 q.2) (α,s)) :=
   fun m=>(D39 (h76 m) hΛ_pos.le).lintegral_prod_right'
 have hI_out_split : ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h30,h34 (α,s) ≤
     ∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,
       ∫⁻ s in h30,(Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 (K_m m) q.1 q.2) (α,s):=by
   rw [← lintegral_finset_sum _ fun m _=>h85 m]
   refine setLIntegral_mono' measurableSet_Icc fun α hα=>?_
   rw [← lintegral_finset_sum _ fun m _ =>
     (show Measurable fun s:ℝ=>(Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q:ℝ × ℝ=>D34 (K_m m) q.1 q.2) (α,s) from (D39 (h76 m) hΛ_pos.le).comp (measurable_prodMk_left (x:=α)))]
   exact setLIntegral_mono' h33 fun s hs=>h82 α s hα hs
 have h86 : ∀ m:Fin (2*n),
     ∫⁻ α in Icc (0:ℝ) π,
       ∫⁻ s in h30,(Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 (K_m m) q.1 q.2) (α,s) ≤
     (∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) +
       ofReal (16*π*(C_y+1+4*C_d*(1+C_d))/h20):=by
   intro m
   let R₁:=h20-1
   have hR₁0 : 0 < R₁:=show 0 < h20-1 by linarith
   let ε_m:=2*C_d/R₁^2
   let E_bad_m:Set ℝ:={α∈Icc (0:ℝ) π | |cos (D74 n m-α)|≤ε_m}
   have h87 : MeasurableSet E_bad_m :=
     measurableSet_Icc.inter ((isClosed_le (by fun_prop : Continuous fun α:ℝ=>|cos (D74 n m-α)|) continuous_const).measurableSet)
   rename_bvar z→z
   have h88 : volume E_bad_m≤ofReal (2*π*ε_m) :=
     D78 (D74 n m) ε_m (by positivity)
   have h89 : ∀ᵐ α ∂(volume.restrict (Icc (0:ℝ) π)),
       (∫⁻ s in h30,(Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 (K_m m) q.1 q.2) (α,s)) ≤
         ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20)+C_y/R₁) +
         E_bad_m.indicator (fun _=>ofReal (h20+C_d/R₁)) α:=by
     filter_upwards [ae_restrict_mem measurableSet_Icc,h37] with α hα hcos_ne
     let θm:=D74 n m-α
     let c_m:=cos θm
     let h90:=sin θm
     have h91 : ∫⁻ s in h30,
         (Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ).indicator (fun q=>D34 (K_m m) q.1 q.2) (α,s) =
         ∫⁻ s in h30,D34 (K_m m) α s :=
       setLIntegral_congr_fun h33 (fun s hs=>Set.indicator_of_mem (show (α,s)∈Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ from ⟨hα,hs.1⟩) (fun q:ℝ × ℝ=>D34 (K_m m) q.1 q.2))
     rw [h91]
     let ζm:=exp ((D74 n m:ℂ)*I)
     let y':ℝ→ℝ:=fun r=>(Q.derivative.eval (γ_tail m r)*ζm).re/(Q.derivative.eval (γ_tail m r)*ζm).im
     rename_bvar z→z
     have h92 : ∀ r∈Icc R₁ Λ,
         (Q.derivative.eval (γ_tail m r)*ζm).im≠0∧HasDerivAt (y_tail m) (y' r) r∧|y' r|≤C_d/r^2 :=
       fun r hr=>h157 m r (by linarith [hr.1])
     let γ':ℝ→ℂ:=fun r=>ζm*((1:ℂ)+(y' r:ℂ)*I)
     have hγ_deriv : ∀ r∈Icc R₁ Λ,HasDerivAt (γ_tail m) (γ' r) r:=fun r hr =>
       (Complex.ofRealCLM.hasDerivAt.add ((h92 r hr).2.1.ofReal_comp.mul_const I)).const_mul ζm
     have hγ_cont' : ContinuousOn γ' (Icc R₁ Λ):=fun r hr=>by
       have h93 : ContinuousWithinAt (fun t=>Q.derivative.eval (γ_tail m t)*ζm) (Icc R₁ Λ) r :=
         (Q.derivative.continuous.continuousAt.comp_continuousWithinAt (h75 m r hr)).mul continuousWithinAt_const
       have hc_y' : ContinuousWithinAt y' (Icc R₁ Λ) r :=
         (Complex.continuous_re.continuousAt.comp_continuousWithinAt h93).div
           (Complex.continuous_im.continuousAt.comp_continuousWithinAt h93) (h92 r hr).1
       exact continuousWithinAt_const.mul (continuousWithinAt_const.add
         ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hc_y').mul continuousWithinAt_const))
     have h95 : ∀ r∈Icc R₁ Λ,
         (γ' r*exp (-((α:ℂ)*I))).re=c_m-y' r*h90:=fun r _=>by
       have h96 : γ' r*exp (-((α:ℂ)*I)) =
           exp ((θm:ℂ)*I)*((1:ℂ)+(y' r:ℂ)*I):=by
         dsimp [γ',ζm,θm]; rw [mul_right_comm,← Complex.exp_add]; congr 2; push_cast; ring
       rw [h96,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]; simp [-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.mul_re,c_m,h90] <;> ring
     by_cases h48 : α∈E_bad_m
     · rw [Set.indicator_of_mem h48]
       have h97 : ∀ᵐ s ∂(volume.restrict (Icc (-Λ) Λ)),(K_m m∩D33 α s).Finite:=ae_of_all _ fun s=>by
         have hlc : D34 Γ_Q α s≤(n:ℝ≥0∞):=D59 (by omega) hQm hQd hcos_ne
         have h98 : (Γ_Q∩D33 α s).encard < ⊤:=by
           by_contra htop; rw [not_lt,top_le_iff] at htop; dsimp [D34] at hlc
           rw [htop,ENat.toENNReal_top,top_le_iff] at hlc; exact ENNReal.natCast_ne_top n hlc
         exact Set.encard_lt_top_iff.mp ((Set.encard_mono (Set.inter_subset_inter_left _ (hKm_sub_Γ m))).trans_lt h98)
       have h99:=D77 (by linarith : R₁≤Λ) hΛ_pos.le hα hγ_deriv hγ_cont' h97
       have h100 : ∫ r in R₁..Λ,|(γ' r*exp (-((α:ℂ)*I))).re| ≤
           max 0 (Λ * |c_m| - h20)+(h20+C_d/R₁):=by
         have h101 : ∀ r∈Icc R₁ Λ,|(γ' r*exp (-((α:ℂ)*I))).re| ≤
             |c_m|+C_d*r^(-2:ℤ):=fun r hr=>by
           rw [h95 r hr]
           have h102 : |y' r*h90|≤C_d/r^2:=by
             rw [abs_mul]; exact (mul_le_mul (h92 r hr).2.2 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
           have h103 : C_d/r^2=C_d*r^(-2:ℤ):=by rw [zpow_neg,div_eq_mul_inv]; norm_num
           linarith [abs_sub c_m (y' r*h90)]
         have hi1 : IntervalIntegrable (fun r=>|(γ' r*exp (-((α:ℂ)*I))).re|) volume R₁ Λ :=
           (Complex.continuous_re.comp_continuousOn (hγ_cont'.mul continuousOn_const)).abs.intervalIntegrable_of_Icc (by linarith)
         have hzp_int : IntervalIntegrable (fun r:ℝ=>r^(-2:ℤ)) volume R₁ Λ :=
           intervalIntegral.intervalIntegrable_zpow (Or.inr fun hx=>by
             rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1])
         have h105:=intervalIntegral.integral_mono_on (by linarith : R₁≤Λ) hi1 (intervalIntegrable_const.add (hzp_int.const_mul C_d)) h101
         have h106 : ∫ r in R₁..Λ,(|c_m|+C_d*r^(-2:ℤ))≤(Λ-R₁) * |c_m|+C_d/R₁:=by
           rw [intervalIntegral.integral_add intervalIntegrable_const (hzp_int.const_mul C_d),
             intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
             integral_zpow (Or.inr ⟨(by omega : (-2:ℤ)≠-1),fun hx=>by rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1]⟩),
             show (Λ^(-2+1:ℤ)-R₁^(-2+1:ℤ))/(((-2:ℤ):ℝ)+1)=1/R₁-1/Λ by
               rw [show (-2+1:ℤ)=-1 by norm_num,zpow_neg_one,zpow_neg_one]; push_cast; ring]
           have : C_d*(1/R₁-1/Λ)≤C_d/R₁:=by
             calc C_d*(1/R₁-1/Λ)≤C_d*(1/R₁):=by gcongr; linarith [show 0 < 1/Λ by positivity]
               _=C_d/R₁:=by ring
           linarith
         have h107 : (Λ-R₁) * |c_m|≤ max 0 (Λ * |c_m| - h20)+h20:=by
           have h1 : (Λ-R₁) * |c_m|≤Λ * |c_m|:=mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
           rcases le_total (Λ * |c_m|) h20 with hle | hge
           · linarith [le_max_left 0 (Λ * |c_m| - h20)]
           · linarith [le_max_right 0 (Λ * |c_m| - h20)]
         linarith
       calc ∫⁻ s in h30,D34 (K_m m) α s
           ≤ ∫⁻ s in Icc (-Λ) Λ,D34 (K_m m) α s:=lintegral_mono_set Set.diff_subset
         _≤ofReal (∫ r in R₁..Λ,|(γ' r*exp (-((α:ℂ)*I))).re|):=h99
         _≤ofReal ((max 0 (Λ * |c_m| - h20)+C_y/R₁)+(h20+C_d/R₁)) :=
             ENNReal.ofReal_le_ofReal (by linarith [show 0≤C_y/R₁ by positivity])
         _=ofReal (max 0 (Λ * |c_m| - h20)+C_y/R₁)+ofReal (h20+C_d/R₁) :=
             ENNReal.ofReal_add (by positivity) (by positivity)
     · rw [Set.indicator_of_notMem h48,add_zero]
       have h108 : ε_m < |c_m|:=not_le.mp fun h=>h48 ⟨hα,h⟩
       let s_m:ℝ→ℝ:=fun r=>(γ_tail m r*exp (-((α:ℂ)*I))).re
       have h109 : ∀ r∈Icc R₁ Λ,HasDerivAt s_m (c_m-y' r*h90) r:=fun r hr =>
         (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((hγ_deriv r hr).mul_const _)).congr_deriv
           (by simpa [Complex.reCLM_apply] using h95 r hr)
       have h110 : ∀ r∈Icc R₁ Λ,0 < (c_m-y' r*h90)*c_m:=fun r hr=>by
         have h111 : |y' r*h90|≤C_d/R₁^2:=by
           rw [abs_mul]
           calc |y' r| * |h90|≤(C_d/r^2)*1 :=
               mul_le_mul (h92 r hr).2.2 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
             _≤C_d/R₁^2:=by rw [mul_one]; gcongr; linarith [hr.1]
         have h112 : C_d/R₁^2 < |c_m| / 2:=by dsimp [ε_m] at h108; rw [mul_div_assoc] at h108; linarith
         have hprod_le : |y' r*h90*c_m| < |c_m| ^ 2/2:=by
           rw [abs_mul]; have h113 : 0 < |c_m|:=by linarith [(abs_nonneg (y' r*h90)).trans h111]
           nlinarith
         rw [show (c_m-y' r*h90)*c_m=|c_m| ^ 2-y' r*h90*c_m by rw [sq_abs]; ring]
         linarith [(abs_lt.mp hprod_le).2,sq_nonneg |c_m|]
       have h114 : InjOn s_m (Icc R₁ Λ):=fun r₁ hr1 r₂ hr2 heq=>by
         by_contra hne
         wlog hlt : r₁ < r₂ generalizing r₁ r₂
         · exact this r₂ hr2 r₁ hr1 heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
         obtain ⟨c,hc_oo,h161⟩:=exists_hasDerivAt_eq_slope s_m (fun r=>c_m-y' r*h90) hlt
           (fun r hr=>(h109 r ⟨by linarith [hr1.1,hr.1],by linarith [hr2.2,hr.2]⟩).continuousAt.continuousWithinAt)
           (fun r hr=>h109 r ⟨by linarith [hr1.1,hr.1],by linarith [hr2.2,hr.2]⟩)
         have h115:=h110 c ⟨by linarith [hr1.1,hc_oo.1],by linarith [hr2.2,hc_oo.2]⟩
         rw [h161,heq,sub_self,zero_div,zero_mul] at h115
         exact lt_irrefl _ h115
       have h116 : ∀ s:ℝ,D34 (K_m m) α s≤1:=fun s=>by
         dsimp [D34]; rw [D37]
         have h117 : {t:ℝ | ((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)∈K_m m}.Subsingleton:=by
           rintro t₁ ⟨r₁,hr1,hr1_eq⟩ t₂ ⟨r₂,hr2,hr2_eq⟩
           have hs1 : s_m r₁=s:=by dsimp [s_m]; rw [hr1_eq,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]; simp
           have hs2 : s_m r₂=s:=by dsimp [s_m]; rw [hr2_eq,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]; simp
           rw [h114 hr1 hr2 (hs1.trans hs2.symm),hr2_eq] at hr1_eq
           exact D36 α s hr1_eq.symm
         exact (ENat.toENNReal_mono (Set.encard_le_one_iff_subsingleton.mpr h117)).trans (by simp)
       rename_bvar z→z
       have h118 : ∀ r∈Icc R₁ Λ,s_m r=r*c_m-y_tail m r*h90:=fun r _=>by
         dsimp [s_m,γ_tail]
         rw [mul_right_comm,← Complex.exp_add,show ((D74 n m:ℂ)*I+-((α:ℂ)*I)) =
           ((θm:ℂ)*I) by dsimp [θm]; push_cast; ring,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
         simp [-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.mul_re,c_m,h90] <;> ring
       have h119 : ∀ r∈Icc R₁ Λ,|y_tail m r|≤C_y/R₁∧|y_tail m r|≤1/4:=fun r hr=>by
         have hp:=(h156 m r (by linarith [hr.1])).1
         have h1 : C_y/r≤C_y/R₁:=div_le_div_of_nonneg_left hCy_pos.le (by linarith) hr.1
         have h2 : C_y/R₁≤1/4:=(div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
         exact ⟨hp.trans h1,(hp.trans h1).trans h2⟩
       let M_s:=Λ * |c_m|+C_y/R₁
       let hit_S:={s∈h30 | ∃ r∈Icc R₁ Λ,s_m r=s}
       let I_hit:=if 0≤c_m then Icc h20 (max h20 M_s) else Icc (-max h20 M_s) (-h20)
       have h120 : hit_S⊆I_hit:=fun s ⟨hs_out,r,hr,hsr⟩=>by
         have hs_abs_gt : h20 < |s|:=by by_contra hle; rw [not_lt] at hle; exact hs_out.2 (abs_le.mp hle)
         have hsm_bd : |s|≤M_s:=by
           rw [← hsr,h118 r hr]
           have h1 : |r*c_m|≤Λ * |c_m|:=by rw [abs_mul,abs_of_nonneg (by linarith [hr.1])]; exact mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)
           have h2 : |y_tail m r*h90|≤C_y/R₁:=by rw [abs_mul]; exact (mul_le_mul (h119 r hr).1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
           linarith [abs_sub (r*c_m) (y_tail m r*h90)]
         have h121 : 0 < s*c_m:=by
           have h1 : s=r*c_m-y_tail m r*h90:=by rw [← hsr,h118 r hr]
           have h122 : |y_tail m r*h90|≤1/4:=by rw [abs_mul]; exact (mul_le_mul (h119 r hr).2 (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by rw [mul_one])
           have h123 : 0 < s*(r*c_m):=by
             rw [show s*(r*c_m)=s^2+s*(y_tail m r*h90) by rw [h1]; ring]
             have : |s*(y_tail m r*h90)|≤(1/4) * |s|:=by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h122 (abs_nonneg s)).trans_eq (mul_comm _ _)
             nlinarith [sq_abs s,abs_le.mp this]
           exact pos_of_mul_pos_left (by linarith : 0 < (s*c_m)*r) (by linarith [hr.1])
         dsimp [I_hit]; split_ifs with hcos_nn
         · have h124 : 0 < s:=by
             by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
             · simp at h121
             · have:=mul_nonpos_of_nonpos_of_nonneg hlt.le hcos_nn; linarith
           rw [abs_of_pos h124] at hs_abs_gt hsm_bd
           exact ⟨hs_abs_gt.le,hsm_bd.trans (le_max_right _ _)⟩
         · have h125 : s < 0:=by
             by_contra hge; have:=mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) (not_le.mp hcos_nn).le; linarith
           rw [abs_of_neg h125] at hs_abs_gt hsm_bd
           exact ⟨by linarith [le_max_right h20 M_s],by linarith⟩
       rename_bvar z→z
       have h126 : ∀ s∈h30,D34 (K_m m) α s≤hit_S.indicator (fun _=>(1:ℝ≥0∞)) s:=fun s hs=>by
         by_cases hhit : s∈hit_S
         · rw [Set.indicator_of_mem hhit]; exact h116 s
         · rw [Set.indicator_of_notMem hhit]
           have hemp : K_m m∩D33 α s=∅:=by
             rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨r,hr,rfl⟩,hzL⟩
             exact hhit ⟨hs,r,hr,hzL⟩
           simp [D34,hemp]
       have h129 : volume I_hit≤
           ofReal (max 0 (Λ * |c_m| - h20)+C_y/R₁):=by
         have h130 : max h20 M_s-h20 ≤ max 0 (Λ * |c_m| - h20)+C_y/R₁:=by
           have h5 : 0≤C_y/R₁:=by positivity
           have hm : max h20 M_s≤h20+(max 0 (Λ * |c_m| - h20)+C_y/R₁) :=
             max_le (by linarith [le_max_left 0 (Λ * |c_m| - h20)])
               (show Λ * |c_m|+C_y/R₁≤_ by linarith [le_max_right 0 (Λ * |c_m| - h20)])
           linarith
         dsimp [I_hit]; split_ifs
         · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal h130
         · rw [Real.volume_Icc,show -h20 - -max h20 M_s=max h20 M_s-h20 by ring]; exact ENNReal.ofReal_le_ofReal h130
       calc ∫⁻ s in h30,D34 (K_m m) α s
           ≤ ∫⁻ s in h30,hit_S.indicator (fun _=>(1:ℝ≥0∞)) s:=setLIntegral_mono' h33 h126
         _≤∫⁻ s,hit_S.indicator (fun _=>(1:ℝ≥0∞)) s:=setLIntegral_le_lintegral _ _
         _≤∫⁻ s,I_hit.indicator (fun _=>(1:ℝ≥0∞)) s :=
             lintegral_mono fun s=>Set.indicator_le_indicator_of_subset h120 (fun _=>zero_le) s
         _≤ofReal (max 0 (Λ * |c_m| - h20)+C_y/R₁):=by
             refine le_trans (le_of_eq ?_) h129
             dsimp [I_hit]; split_ifs <;>
               rw [lintegral_indicator measurableSet_Icc,lintegral_const,
                 Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,one_mul]
   have h131:=lintegral_mono_ae h89
   rw [lintegral_add_right _ (Measurable.indicator measurable_const h87)] at h131
   have h132 : ∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20)+C_y/R₁) =
       (∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20)))+ofReal (π*(C_y/R₁)):=by
     have h133 : (fun α:ℝ=>ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20)+C_y/R₁)) =
         fun α=>ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))+ofReal (C_y/R₁):=by
       ext α; exact ENNReal.ofReal_add (le_max_left _ _) (by positivity)
     rw [h133,lintegral_add_right _ measurable_const,lintegral_const,
       Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,sub_zero,
       ← ENNReal.ofReal_mul (by positivity),mul_comm (C_y/R₁) π]
   have h134 : ∫⁻ α in Icc (0:ℝ) π,E_bad_m.indicator (fun _=>ofReal (h20+C_d/R₁)) α ≤
       ofReal (16*π*C_d*(1+C_d)/h20):=by
     rw [lintegral_indicator h87,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
     calc ofReal (h20+C_d/R₁)*(volume.restrict (Icc (0:ℝ) π)) E_bad_m
         ≤ ofReal (h20+C_d/R₁)*volume E_bad_m:=by gcongr; exact Measure.restrict_le_self
       _≤ofReal (h20+C_d/R₁)*ofReal (2*π*ε_m):=by gcongr
       _=ofReal ((h20+C_d/R₁)*(2*π*ε_m)):=(ENNReal.ofReal_mul (by positivity)).symm
       _≤ofReal (16*π*C_d*(1+C_d)/h20):=by
           refine ENNReal.ofReal_le_ofReal ?_
           have hR1 : h20/2≤R₁:=h27
           have h136 : h20^2/4≤R₁^2:=by nlinarith
           have hRc : h20+C_d/R₁≤h20*(1+C_d):=by
             have : C_d/R₁≤C_d:=div_le_self hCd_pos.le (by linarith)
             nlinarith
           have hεm : 2*π*ε_m≤16*π*C_d/h20^2:=by
             dsimp [ε_m]
             calc 2*π*(2*C_d/R₁^2)=4*π*C_d/R₁^2:=by ring
               _≤4*π*C_d/(h20^2/4):=by gcongr
               _=16*π*C_d/h20^2:=by ring
           calc (h20+C_d/R₁)*(2*π*ε_m)≤(h20*(1+C_d))*(16*π*C_d/h20^2) :=
                 mul_le_mul hRc hεm (by positivity) (by positivity)
             _=16*π*C_d*(1+C_d)/h20:=by rw [sq]; field_simp [show h20≠0 by linarith]
   have h138 : ofReal (π*(C_y/R₁))+ofReal (16*π*C_d*(1+C_d)/h20) ≤
       ofReal (16*π*(C_y+1+4*C_d*(1+C_d))/h20):=by
     rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
     refine ENNReal.ofReal_le_ofReal ?_
     have hR1 : h20/2≤R₁:=h27
     have h1 : π*(C_y/R₁)≤2*π*C_y/h20:=by
       calc π*(C_y/R₁)≤π*(C_y/(h20/2)):=by gcongr
         _=2*π*C_y/h20:=by ring
     have h2 : 2*π*C_y/h20+16*π*C_d*(1+C_d)/h20 ≤
         16*π*(C_y+1+4*C_d*(1+C_d))/h20:=by
       rw [← add_div,div_le_div_iff_of_pos_right (by linarith)]
       nlinarith [Real.pi_pos,show 0≤C_y by positivity,show 0≤C_d*(1+C_d) by positivity]
     linarith
   calc _≤_:=h131
     _=_:=by rw [h132]
     _≤_:=by rw [add_assoc]; exact add_le_add_right ((add_le_add_right h134 _).trans h138) _
 have h139 : ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h30,h34 (α,s) ≤
     (∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) +
       ofReal (h18/4):=by
   calc ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h30,h34 (α,s)
       ≤ ∑ m:Fin (2*n),((∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) +
           ofReal (16*π*(C_y+1+4*C_d*(1+C_d))/h20)) :=
         hI_out_split.trans (Finset.sum_le_sum fun m _=>h86 m)
     _=(∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) +
           ∑ _m:Fin (2*n),ofReal (16*π*(C_y+1+4*C_d*(1+C_d))/h20) :=
         Finset.sum_add_distrib
     _≤(∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) +
           ofReal (h18/4):=by
         gcongr
         rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,
           show ((2*n:ℕ):ℝ≥0∞)=ofReal ((2*n:ℕ):ℝ) from (ENNReal.ofReal_natCast _).symm,
           ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
         refine ENNReal.ofReal_le_ofReal ?_
         push_cast
         have h140 : 128*(n:ℝ)*π*(C_y+1+4*C_d*(1+C_d))/h18≤h20:=by
           linarith
         have h96:=(div_le_iff₀ h19).mp h140
         rw [show (2:ℝ)*(n:ℝ)*(16*π*(C_y+1+4*C_d*(1+C_d))/h20) =
             32*(n:ℝ)*π*(C_y+1+4*C_d*(1+C_d))/h20 by ring,
           div_le_div_iff₀ (by linarith) (by norm_num)]
         nlinarith
 have h141 :
     ∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20)) =
       ∑ k:Fin n,∫⁻ α in Icc (0:ℝ) π,ofReal (2*max 0 (Λ * |cos (φ_k k-α)| - h20)):=by
   let e:Fin n ⊕ Fin n ≃ Fin (2*n) :=
     { toFun:=Sum.elim (fun k=>⟨k.1,by omega⟩) (fun k=>⟨k.1+n,by omega⟩),
       invFun:=fun m=>if h : m.1 < n then Sum.inl ⟨m.1,h⟩ else Sum.inr ⟨m.1-n,by omega⟩,
       left_inv:=fun s=>by cases s with | inl k=>simp [k.2] | inr k=>simp [Nat.not_lt.mpr (Nat.le_add_left n k.1)],
       right_inv:=fun m=>by
         by_cases h : m.1 < n
         · simp [h]
         · simp [h,Nat.sub_add_cancel (Nat.not_lt.mp h)] }
   rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
   simp only [e,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr]
   have h142 : ∀ k:Fin n,
       ∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n ⟨k.1+n,by omega⟩ - α)| - h20)) =
       ∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (φ_k k-α)| - h20)):=fun k=>by
     congr 1; ext α; rw [h39 k α]
   simp_rw [h142]
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun k _=>?_
   have h131 : Measurable (fun α:ℝ=>ofReal (max 0 (Λ * |cos (φ_k k-α)| - h20))) :=
     ((continuous_const.max ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.sub continuous_id)).abs).sub continuous_const)).measurable).ennreal_ofReal
   rw [← lintegral_add_left h131]
   refine setLIntegral_congr_fun measurableSet_Icc (fun α _=>?_)
   rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
   congr 1; ring
 rename_bvar z→z
 have h143 :
     (∑ k:Fin n,∫⁻ α in Icc (0:ℝ) π,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|))) +
     (∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) =
       ofReal (4*(n:ℝ)*Λ):=by
   rw [h141,← Finset.sum_add_distrib]
   have h144 : ∀ k:Fin n,
       (∫⁻ α in Icc (0:ℝ) π,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|))) +
       (∫⁻ α in Icc (0:ℝ) π,ofReal (2*max 0 (Λ * |cos (φ_k k-α)| - h20))) =
         ofReal (4*Λ):=fun k=>by
     have hm1 : Measurable (fun α:ℝ=>ofReal (2*min h20 (Λ * |cos (φ_k k-α)|))) :=
       ((continuous_const.mul (continuous_const.min (continuous_const.mul (Real.continuous_cos.comp (continuous_const.sub continuous_id)).abs))).measurable).ennreal_ofReal
     rw [← lintegral_add_left hm1]
     have h146 : ∀ α:ℝ,
         ofReal (2*min h20 (Λ * |cos (φ_k k-α)|)) +
         ofReal (2*max 0 (Λ * |cos (φ_k k-α)| - h20)) =
           ofReal (2*Λ * |((exp ((φ_k k:ℂ)*I)*exp (-((α:ℂ)*I))).re)|):=by
       intro α
       have hre : (exp ((φ_k k:ℂ)*I)*exp (-((α:ℂ)*I))).re =
           cos (φ_k k-α):=by
         rw [← Complex.exp_add,show (φ_k k:ℂ)*I+-((α:ℂ)*I) =
           (((φ_k k-α:ℝ):ℂ)*I) by push_cast; ring,Complex.exp_mul_I,← Complex.ofReal_cos,
           ← Complex.ofReal_sin]
         simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
       rw [hre,← ENNReal.ofReal_add (mul_nonneg (by norm_num) (le_min (by linarith) (by positivity)))
         (mul_nonneg (by norm_num) (le_max_left _ _))]
       congr 1
       rcases le_total h20 (Λ * |cos (φ_k k-α)|) with hle | hge
       · rw [min_eq_left hle,max_eq_right (sub_nonneg.mpr hle)]; ring
       · rw [min_eq_right hge,max_eq_left (sub_nonpos.mpr hge)]; ring
     simp_rw [h146]
     have hint_c : IntervalIntegrable (fun α:ℝ =>
         2*Λ * |(exp ((φ_k k:ℂ)*I)*exp (-((α:ℂ)*I))).re|) volume (0:ℝ) π :=
       (Continuous.intervalIntegrable (by fun_prop) _ _)
     rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
       ← ofReal_integral_eq_lintegral_ofReal hint_c.1 (ae_of_all _ fun _=>by positivity),
       ← intervalIntegral.integral_of_le Real.pi_pos.le,
       intervalIntegral.integral_const_mul,
       D40 (exp ((φ_k k:ℂ)*I)),
       Complex.norm_exp_ofReal_mul_I,mul_one]
     congr 1; ring
   simp_rw [h144,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,
     show (n:ℝ≥0∞)=ofReal (n:ℝ) from (ENNReal.ofReal_natCast n).symm,
     ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
   congr 1; ring
 have h147 :
     (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ_Λ α s)+ofReal h18 ≤
       ofReal (4*(n:ℝ)*Λ)+ofReal (h18/2):=by
   rw [h35]
   calc (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h29,h34 (α,s)) +
         (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h30,h34 (α,s))+ofReal h18
       = ((∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h29,h34 (α,s))+ofReal h18) +
           (∫⁻ α in Icc (0:ℝ) π,∫⁻ s in h30,h34 (α,s)):=by ring
     _≤((∑ k:Fin n,∫⁻ α in Icc (0:ℝ) π,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|))) +
           ofReal (h18/4)) +
         ((∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20))) +
           ofReal (h18/4)):=add_le_add h74 h139
     _=((∑ k:Fin n,∫⁻ α in Icc (0:ℝ) π,ofReal (2*min h20 (Λ * |cos (φ_k k-α)|))) +
           (∑ m:Fin (2*n),∫⁻ α in Icc (0:ℝ) π,ofReal (max 0 (Λ * |cos (D74 n m-α)| - h20)))) +
           (ofReal (h18/4)+ofReal (h18/4)):=by ring
     _=ofReal (4*(n:ℝ)*Λ)+ofReal (h18/2):=by
         rw [h143,← ENNReal.ofReal_add (by positivity) (by positivity)]
         congr 2; ring
 have h148 : ofReal h18=ofReal (h18/2)+ofReal (h18/2):=by
   rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
   congr 1; ring
 rw [h148,← add_assoc] at h147
 have h149:=(ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h147
 rw [ENNReal.ofReal_sub _ (half_pos h19).le]
 exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h149
private noncomputable def D82 (Q:ℂ[X]) (α s:ℝ):ℝ[X] :=
 ∑ j∈range (Q.natDegree+1),D48 (Q.coeff j) j α s
private noncomputable def D83 (Q:ℂ[X]) (α s:ℝ):ℝ[X] :=
 ∑ j∈range (Q.natDegree+1),D48 ((-I)*Q.coeff j) j α s
private lemma D84 (Q:ℂ[X]) (α s t:ℝ) :
   (D82 Q α s).eval t =
     (Q.eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))).re:=by
 have h:=D54 Q 0 α s t
 simpa [D53,D82] using h
private lemma D85 (Q:ℂ[X]) (α s t:ℝ) :
   (D83 Q α s).eval t =
     (Q.eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))).im:=by
 dsimp [D83]
 rw [eval_finsetSum]
 simp_rw [D49]
 rw [← Complex.re_sum]
 have h0 : ∑ x∈range (Q.natDegree+1),
     (-I * Q.coeff x*(((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))^x) =
     (-I)*Q.eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)):=by
   rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
   exact Finset.sum_congr rfl fun j _=>mul_assoc _ _ _
 rw [h0]
 simp
private lemma D86 (Q:ℂ[X]) (α s:ℝ) : (D82 Q α s).natDegree≤Q.natDegree:=by
 refine (natDegree_sum_le _ _).trans ?_
 rw [Finset.fold_max_le]
 refine ⟨Nat.zero_le _,fun j hj=>(D50 _ _ _ _).trans
   (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
private lemma D87 (Q:ℂ[X]) (α s:ℝ) : (D83 Q α s).natDegree≤Q.natDegree:=by
 refine (natDegree_sum_le _ _).trans ?_
 rw [Finset.fold_max_le]
 refine ⟨Nat.zero_le _,fun j hj=>(D50 _ _ _ _).trans
   (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
private lemma D88 {Q:ℂ[X]} {n:ℕ} (hQm : Q.Monic) (hQd : Q.natDegree=n)
   (α s:ℝ) : (D82 Q α s).coeff n=cos ((n:ℝ)*(α+π/2)):=by
 dsimp [D82]
 rw [finsetSum_coeff,hQd,Finset.sum_eq_single n]
 · rw [← hQd,hQm.coeff_natDegree,D52,one_mul,hQd,D55]
 · intro j hj hjn
   have h0 : j < n:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
   exact Polynomial.coeff_eq_zero_of_natDegree_lt ((D50 _ _ _ _).trans_lt h0)
 · intro h1; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h1
private lemma D89 {Q:ℂ[X]} {n:ℕ} (hQm : Q.Monic) (hQd : Q.natDegree=n)
   (α s:ℝ) : (D83 Q α s).coeff n=sin ((n:ℝ)*(α+π/2)):=by
 dsimp [D83]
 rw [finsetSum_coeff,hQd,Finset.sum_eq_single n]
 · rw [← hQd,hQm.coeff_natDegree,mul_one,D52,hQd]
   have h0 : exp ((α:ℂ)*I)^n*I ^ n =
       exp ((((n:ℝ)*(α+π/2):ℝ):ℂ)*I):=by
     have hI : exp ((π:ℂ)/2*I)=I:=Complex.exp_pi_div_two_mul_I
     have e : ((((n:ℝ)*(α+π/2):ℝ):ℂ)*I)=(n:ℂ)*((α:ℂ)*I+(π:ℂ)/2*I):=by
       push_cast; ring
     rw [e,Complex.exp_nat_mul,Complex.exp_add,hI,mul_pow]
   rw [mul_assoc,h0,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
   simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
 · intro j hj hjn
   have h1 : j < n:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
   exact Polynomial.coeff_eq_zero_of_natDegree_lt ((D50 _ _ _ _).trans_lt h1)
 · intro h2; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h2
private noncomputable def D90 (Q:ℂ[X]) (c_2 μ α s:ℝ):ℝ[X] :=
 D82 Q α s-C μ-C c_2*((D82 Q α s)^2+(D83 Q α s)^2)
private lemma D91 (Q:ℂ[X]) (c_2 μ α s t:ℝ) :
   (D90 Q c_2 μ α s).eval t =
     (Q.eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))).re-μ -
     c_2*‖Q.eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I))‖^2:=by
 dsimp [D90]
 rw [eval_sub,eval_sub,eval_C,eval_mul,
   eval_C,eval_add,eval_pow,eval_pow,
   D84,D85]
 have h0 : ∀ w:ℂ,‖w‖^2=w.re^2+w.im^2:=fun w=>by
   rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
 rw [h0]
private lemma D92 {Q:ℂ[X]} {n:ℕ} (hn : 1≤n)
   (hQm : Q.Monic) (hQd : Q.natDegree=n) {c_2:ℝ} (hc2 : c_2≠0) (μ α s:ℝ) :
   D90 Q c_2 μ α s≠0∧(D90 Q c_2 μ α s).natDegree≤2*n:=by
 have h1 : (D82 Q α s).natDegree≤n:=hQd ▸ D86 Q α s
 have h2 : (D83 Q α s).natDegree≤n:=hQd ▸ D87 Q α s
 have h3 : ((D82 Q α s)^2).natDegree≤2*n :=
   (Polynomial.natDegree_pow_le).trans (by omega)
 have h4 : ((D83 Q α s)^2).natDegree≤2*n :=
   (Polynomial.natDegree_pow_le).trans (by omega)
 have h5 : ((D82 Q α s)^2+(D83 Q α s)^2).natDegree≤2*n :=
   (natDegree_add_le _ _).trans (max_le h3 h4)
 have hdeg_lin : (D82 Q α s-C μ).natDegree < 2*n :=
   (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by simp; omega))
 rename_bvar z→z
 have h6 : (D90 Q c_2 μ α s).natDegree≤2*n:=by
   dsimp [D90]
   exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_lin.le
     ((Polynomial.natDegree_C_mul_le _ _).trans h5))
 have h7 : ∀ f:ℝ[X],f.natDegree≤n→(f^2).coeff (2*n)=(f.coeff n)^2:=by
   intro f hf
   rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   rw [Finset.sum_eq_single n]
   · simp [sq,show 2*n-n=n by omega]
   · intro k hk hkn
     have h8 : k≤2*n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
     rcases lt_or_gt_of_ne hkn with hlt | hgt
     · have h9 : n < 2*n-k:=by omega
       rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt h9),mul_zero]
     · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt),zero_mul]
   · intro h10; exact absurd (Finset.mem_range.mpr (by omega)) h10
 have h11 : (D90 Q c_2 μ α s).coeff (2*n)=-c_2:=by
   dsimp [D90]
   rw [coeff_sub,Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lin,zero_sub,
     Polynomial.coeff_C_mul,coeff_add,h7 _ h1,h7 _ h2,
     D88 hQm hQd α s,D89 hQm hQd α s,Real.cos_sq_add_sin_sq,mul_one]
 refine ⟨fun h0=>?_,h6⟩
 have hc:=congrArg (fun f:ℝ[X]=>f.coeff (2*n)) h0
 rw [h11,coeff_zero] at hc
 exact hc2 (neg_eq_zero.mp hc)
private lemma D93 (R δ_n w:ℂ) (R_real δ_n_real:ℝ)
   (hR_eq : R=(R_real:ℂ)) (hδ_eq : δ_n=(δ_n_real:ℂ)) (hR_pos : 0 < R_real)
   (hδ_pos : 0 < δ_n_real) :
   ‖-R+δ_n*w‖=1 ↔
     w.re-(δ_n_real/(2*R_real))*‖w‖^2=(R_real^2-1)/(2*R_real*δ_n_real):=by
 subst hR_eq; subst hδ_eq
 rw [show ‖-(R_real:ℂ)+(δ_n_real:ℂ)*w‖=1↔‖-(R_real:ℂ)+(δ_n_real:ℂ)*w‖^2=1 by
   constructor
   · intro h; rw [h,one_pow]
   · intro h; exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (-(R_real:ℂ)+(δ_n_real:ℂ)*w)])]
 rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
 simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
   zero_mul,sub_zero,Complex.add_im,Complex.neg_im,Complex.mul_im,add_zero,neg_zero]
 have h0 : 2*R_real*δ_n_real≠0:=by positivity
 have h2R' : 2*R_real≠0:=by positivity
 constructor
 · intro h
   have h1 : 2*R_real*δ_n_real*w.re-δ_n_real^2*(w.re*w.re+w.im*w.im)=R_real^2-1:=by
     nlinarith
   field_simp [h0,h2R']
   nlinarith
 · intro h
   field_simp [h0,h2R'] at h
   nlinarith
private noncomputable def D94 (c:ℂ) (j:ℕ) (α:ℝ) : (ℝ[X])[X] :=
 ∑ m∈range (j+1),
   C (C ((c*exp ((α:ℂ)*I)^j*I ^ m *
     ((Nat.choose j m:ℕ):ℂ)).re)*X^(j-m))*X^m
private noncomputable def D95 (Q:ℂ[X]) (μ α:ℝ) : (ℝ[X])[X] :=
 (∑ j∈range (Q.natDegree+1),D94 (Q.coeff j) j α) -
   C (C μ)
private lemma D96 (c:ℂ) (j:ℕ) (α s:ℝ) :
   (D94 c j α).map (Polynomial.evalRingHom s)=D48 c j α s:=by
 dsimp [D94,D48]
 rw [Polynomial.map_sum]
 refine Finset.sum_congr rfl fun m _=>?_
 rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   Polynomial.coe_evalRingHom,eval_mul,eval_C,eval_pow,
   eval_X]
 congr 2
 have h0 : ∀ (z:ℂ) (r:ℝ),(z*(r:ℂ)).re=z.re*r:=fun z r=>by simp [Complex.mul_re]
 rw [← Complex.ofReal_pow,← h0]
 congr 1; ring
private lemma D97 (Q:ℂ[X]) (μ α s:ℝ) :
   (D95 Q μ α).map (Polynomial.evalRingHom s)=D53 Q μ α s:=by
 dsimp [D95,D53]
 rw [Polynomial.map_sub,Polynomial.map_sum,Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C]
 congr 1
 exact Finset.sum_congr rfl fun j _=>D96 (Q.coeff j) j α s
private noncomputable def D98 (Q:ℂ[X]) (μ α:ℝ):ℝ[X] :=
 Polynomial.resultant (D95 Q μ α) (D95 Q μ α).derivative
   Q.natDegree (Q.natDegree-1)
private lemma D99 (Q:ℂ[X]) (μ α s:ℝ) :
   (D98 Q μ α).eval s =
     Polynomial.resultant (D53 Q μ α s) (D53 Q μ α s).derivative
       Q.natDegree (Q.natDegree-1):=by
 dsimp [D98]
 rw [← Polynomial.coe_evalRingHom s,← Polynomial.resultant_map_map,
   D97,← Polynomial.derivative_map,D97]
private lemma D100 {Q:ℂ[X]} {n:ℕ} (hn : 2≤n)
   (hQm : Q.Monic) (hQd : Q.natDegree=n) (μ α:ℝ)
   (hcos : cos ((n:ℝ)*(α+π/2))≠0) :
   D98 Q μ α≠0:=by
 haveI : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
 have hI : ∀ {x:ℝ},x∈Ioo (-π/2) (π/2)→x∈Ioo (-(π/2)) (π/2):=fun h=>⟨by linarith [h.1],h.2⟩
 let m₀:ℤ:=⌈(n:ℝ)*(α-π/2)/π-1/2⌉
 let h0:Fin n→ℝ:=fun k=>(2*((m₀+(k.1:ℤ):ℤ):ℝ)+1)*π/(2*(n:ℝ))
 let θ_k:Fin n→ℝ:=fun k=>h0 k-α
 have h3 : cos ((n:ℝ)*(α-π/2))≠0:=by
   rw [show (n:ℝ)*(α-π/2)=(n:ℝ)*(α+π/2)+((-n:ℤ):ℝ)*π by push_cast; ring,
     Real.cos_add_int_mul_pi]
   exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hcos
 have hθ_mem : ∀ k:Fin n,θ_k k∈Ioo (-π/2) (π/2):=fun k=>by
   have hn0 : (0:ℝ) < n:=by exact_mod_cast (by omega : 0 < n)
   have h4:=Int.le_ceil ((n:ℝ)*(α-π/2)/π-1/2)
   have h5:=Int.ceil_lt_add_one ((n:ℝ)*(α-π/2)/π-1/2)
   have h6 : (0:ℝ)≤(k.1:ℝ):=Nat.cast_nonneg _
   have h7 : (k.1:ℝ)≤(n:ℝ)-1:=by have : (k.1:ℝ)+1≤n:=(by exact_mod_cast k.isLt); linarith
   have h8 : α-π/2≤h0 k:=by
     dsimp [h0]; push_cast
     have h2:=mul_le_mul_of_nonneg_right h4 Real.pi_pos.le
     rw [sub_mul,div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
     have : 0≤(k.1:ℝ)*π:=mul_nonneg h6 Real.pi_pos.le
     exact (le_div_iff₀ (by positivity : (0:ℝ) < 2*n)).mpr (by linarith)
   rename_bvar z→z
   have h9 : α-π/2≠h0 k:=fun heq=>by
     apply h3; rw [heq]
     rw [show (n:ℝ)*h0 k=(2*((m₀+(k.1:ℤ):ℤ):ℝ)+1)*π/2 by dsimp [h0]; field_simp [hn0.ne']]
     exact Real.cos_eq_zero_iff.mpr ⟨m₀+(k.1:ℤ),by ring⟩
   have h10 : h0 k < α+π/2:=by
     dsimp [h0]; push_cast
     have h2:=mul_lt_mul_of_pos_right h5 Real.pi_pos
     rw [add_mul,sub_mul,div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
     have hkp : (k.1:ℝ)*π≤((n:ℝ)-1)*π:=mul_le_mul_of_nonneg_right h7 Real.pi_pos.le
     rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2*n)]
     nlinarith [Real.pi_pos]
   dsimp [θ_k]; exact ⟨by linarith [lt_of_le_of_ne h8 h9],by linarith⟩
 rename_bvar z→z
 let h12:ℝ:=(univ:Finset (Fin n)).inf' Finset.univ_nonempty
   fun k=>min (θ_k k-(-π/2)) (π/2-θ_k k)
 have h13 : 0 < h12:=(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ =>
   lt_min (sub_pos.mpr (hθ_mem k).1) (sub_pos.mpr (hθ_mem k).2)
 let δ_θ:ℝ:=min (h12/2) (π/(4*(n:ℝ)))
 have hδθ_pos : 0 < δ_θ:=lt_min (half_pos h13) (div_pos Real.pi_pos (by positivity))
 have h14 : ∀ k:Fin n,Icc (θ_k k-δ_θ) (θ_k k+δ_θ)⊆Ioo (-π/2) (π/2):=fun k θ hθ=>by
   have hm:=Finset.inf'_le (fun j:Fin n=>min (θ_k j-(-π/2)) (π/2-θ_k j)) (Finset.mem_univ k)
   have hm1 : h12≤θ_k k-(-π/2):=hm.trans (min_le_left _ _)
   have hm2 : h12≤π/2-θ_k k:=hm.trans (min_le_right _ _)
   have hδm : δ_θ≤h12/2:=min_le_left _ _
   exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
 let p₀:ℝ→ℝ:=fun v =>
   ((((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^n).re
 rename_bvar z→z
 have h17 : ∀ θ∈Ioo (-π/2) (π/2),
     p₀ (Real.tan θ)=(cos θ)⁻¹^n*cos ((n:ℝ)*(θ+α)):=by
   intro θ hθ
   have hcos_pos : 0 < cos θ:=Real.cos_pos_of_mem_Ioo (hI hθ)
   have h18 : ((1:ℂ)+(Real.tan θ:ℂ)*I) =
       ((cos θ)⁻¹:ℂ)*exp ((θ:ℂ)*I):=by
     have hc : ((cos θ:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hcos_pos.ne'
     rw [Real.tan_eq_sin_div_cos,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_div,mul_add,inv_mul_cancel₀ hc]
     ring
   dsimp [p₀]
   rw [h18,mul_assoc,← Complex.exp_add,mul_pow,← Complex.exp_nat_mul]
   have h19 : (n:ℂ)*((θ:ℂ)*I+(α:ℂ)*I) =
       (((n:ℝ)*(θ+α):ℝ):ℂ)*I:=by push_cast; ring
   rw [h19,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
     ← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.re_ofReal_mul]
   simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
 have h20 : ∀ k:Fin n,
     p₀ (Real.tan (θ_k k-δ_θ))*p₀ (Real.tan (θ_k k+δ_θ)) < 0:=by
   intro k
   have hm1:=h14 k (left_mem_Icc.mpr (by linarith))
   have hm2:=h14 k (right_mem_Icc.mpr (by linarith))
   rw [h17 _ hm1,h17 _ hm2]
   have h21 : 0 < (cos (θ_k k-δ_θ))⁻¹^n:=pow_pos (inv_pos.mpr (Real.cos_pos_of_mem_Ioo (hI hm1))) n
   have h22 : 0 < (cos (θ_k k+δ_θ))⁻¹^n:=pow_pos (inv_pos.mpr (Real.cos_pos_of_mem_Ioo (hI hm2))) n
   have h23 : (n:ℝ)*(θ_k k-δ_θ+α)=(π/2-(n:ℝ)*δ_θ)+((m₀+(k.1:ℤ):ℤ):ℝ)*π:=by
     dsimp [θ_k,h0]; push_cast; have hn0 : (n:ℝ)≠0:=(by positivity); field_simp [hn0] <;> ring
   rename_bvar z→z
   have h24 : (n:ℝ)*(θ_k k+δ_θ+α)=(π/2+(n:ℝ)*δ_θ)+((m₀+(k.1:ℤ):ℤ):ℝ)*π:=by
     dsimp [θ_k,h0]; push_cast; have hn0 : (n:ℝ)≠0:=(by positivity); field_simp [hn0] <;> ring
   rw [h23,h24,Real.cos_add_int_mul_pi,Real.cos_add_int_mul_pi,
     Real.cos_pi_div_two_sub,add_comm (π/2),Real.cos_add_pi_div_two]
   have h25 : 0 < sin ((n:ℝ)*δ_θ):=by
     refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
     have hδ_le : δ_θ≤π/(4*(n:ℝ)):=min_le_right _ _
     have hn_pos : (0:ℝ) < n:=by exact_mod_cast (by omega : 0 < n)
     calc (n:ℝ)*δ_θ≤(n:ℝ)*(π/(4*(n:ℝ))):=mul_le_mul_of_nonneg_left hδ_le hn_pos.le
       _=π/4:=by field_simp [hn_pos.ne']
       _ < π:=by linarith [Real.pi_pos]
   set sg:ℝ:=(-1:ℝ)^(m₀+(k.1:ℤ))
   have h26 : sg*sg=1:=by
     dsimp [sg]; rw [← zpow_add₀ (by norm_num),← two_mul,zpow_mul]; simp
   have h27 : ((cos (θ_k k-δ_θ))⁻¹^n*(sg*sin ((n:ℝ)*δ_θ))) *
       ((cos (θ_k k+δ_θ))⁻¹^n*(sg * -sin ((n:ℝ)*δ_θ))) =
       -((cos (θ_k k-δ_θ))⁻¹^n*(cos (θ_k k+δ_θ))⁻¹^n*(sg*sg) *
         (sin ((n:ℝ)*δ_θ)*sin ((n:ℝ)*δ_θ))):=by ring
   rw [h27,h26,mul_one]
   have : 0 < (cos (θ_k k-δ_θ))⁻¹^n*(cos (θ_k k+δ_θ))⁻¹^n *
       (sin ((n:ℝ)*δ_θ)*sin ((n:ℝ)*δ_θ)):=by positivity
   linarith
 let h28:ℝ:=(univ:Finset (Fin n)).sup' Finset.univ_nonempty
   (fun k=>max |Real.tan (θ_k k-δ_θ)| |Real.tan (θ_k k+δ_θ)|)+1
 have h29 : 1≤h28:=by
   have : 0≤(univ:Finset (Fin n)).sup' Finset.univ_nonempty
       (fun k=>max |Real.tan (θ_k k-δ_θ)| |Real.tan (θ_k k+δ_θ)|) :=
     Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0,by omega⟩) (le_max_of_le_left (abs_nonneg _))
   linarith
 let h30:ℝ:=(univ:Finset (Fin n)).inf' Finset.univ_nonempty
   fun k=>min |p₀ (Real.tan (θ_k k-δ_θ))| |p₀ (Real.tan (θ_k k+δ_θ))|
 have h31 : 0 < h30:=(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _=>by
   have hs:=h20 k
   have h1 : p₀ (Real.tan (θ_k k-δ_θ))≠0:=fun h=>by rw [h,zero_mul] at hs; exact lt_irrefl _ hs
   have h2 : p₀ (Real.tan (θ_k k+δ_θ))≠0:=fun h=>by rw [h,mul_zero] at hs; exact lt_irrefl _ hs
   exact lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)
 rename_bvar z→z
 let C_Q:ℝ:=(∑ j∈range n,‖Q.coeff j‖*(1+h28)^j)+|μ|+1
 let h32:ℝ:=max 1 (2*C_Q/h30)
 have hS_pos : 0 < h32:=by positivity
 have h33 : ∀ v:ℝ,|v|≤h28 →
     |(D53 Q μ α h32).eval (h32*v)/h32^n-p₀ v|≤h30/2:=by
   intro v hv
   rw [D54]
   have h34 : Q.eval (((h32:ℂ)+(h32*v:ℝ)*I)*exp ((α:ℂ)*I)) =
       (h32:ℂ)^n*(((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^n +
       ∑ j∈range n,Q.coeff j*(h32:ℂ)^j *
         (((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^j:=by
     rw [Polynomial.eval_eq_sum_range' (hQd ▸ Nat.lt_succ_self n),
       Finset.sum_range_succ,← hQd,hQm.coeff_natDegree,one_mul,hQd,add_comm]
     have h35 : (((h32:ℂ)+((h32*v:ℝ):ℂ)*I)*exp ((α:ℂ)*I)) =
         (h32:ℂ)*(((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I)):=by
       push_cast; ring
     rw [h35,mul_pow]
     congr 1
     refine Finset.sum_congr rfl fun j _=>?_
     rw [mul_pow]; ring
   have h36 : (((h32:ℂ)^n*(((1:ℂ)+(v:ℂ)*I) *
       exp ((α:ℂ)*I))^n)).re=h32^n*p₀ v:=by
     rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
   have h37 : (Q.eval (((h32:ℂ)+(h32*v:ℝ)*I) *
         exp ((α:ℂ)*I))).re-μ-h32^n*p₀ v =
       (∑ j∈range n,Q.coeff j*(h32:ℂ)^j *
         (((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^j).re-μ:=by
     rw [h34,Complex.add_re,h36]; ring
   have hS1 : 1≤h32:=le_max_left _ _
   have hS0 : h32^n≠0:=pow_ne_zero _ (by linarith)
   rw [show (Q.eval (((h32:ℂ)+((h32*v:ℝ):ℂ)*I)*exp ((α:ℂ)*I))).re-μ =
       ((Q.eval (((h32:ℂ)+((h32*v:ℝ):ℂ)*I)*exp ((α:ℂ)*I))).re-μ-h32^n*p₀ v) +
       h32^n*p₀ v by ring,
     add_div,mul_div_cancel_left₀ _ hS0,add_sub_cancel_right,h37,abs_div,
     abs_of_nonneg (pow_nonneg hS_pos.le n)]
   rename_bvar z→z
   have h40 : |(∑ j∈range n,Q.coeff j*(h32:ℂ)^j *
         (((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^j).re-μ| ≤
       C_Q*h32^(n-1):=by
     have h1v : ‖((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I)‖≤1+h28:=by
       rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
       calc ‖(1:ℂ)+(v:ℂ)*I‖≤‖(1:ℂ)‖+‖(v:ℂ)*I‖:=norm_add_le _ _
         _=1+|v|:=by simp [Complex.norm_real]
         _≤1+h28:=by linarith
     have h42 : |(∑ j∈range n,Q.coeff j*(h32:ℂ)^j *
           (((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^j).re| ≤
         (∑ j∈range n,‖Q.coeff j‖*(1+h28)^j)*h32^(n-1):=by
       refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
       have h43 : ∀ j∈range n,
           ‖Q.coeff j*(h32:ℂ)^j*(((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I))^j‖ ≤
             (‖Q.coeff j‖*(1+h28)^j)*h32^(n-1):=by
         intro j hj
         have h44 : j < n:=Finset.mem_range.mp hj
         rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg hS_pos.le]
         have hSp : h32^j≤h32^(n-1):=pow_le_pow_right₀ hS1 (by omega : j≤n-1)
         have hVp : ‖((1:ℂ)+(v:ℂ)*I)*exp ((α:ℂ)*I)‖^j≤(1+h28)^j :=
           pow_le_pow_left₀ (norm_nonneg _) h1v j
         calc ‖Q.coeff j‖*h32^j*_≤‖Q.coeff j‖*h32^(n-1)*(1+h28)^j:=by gcongr
           _=_:=by ring
       calc ∑ j∈range n,_≤∑ j∈range n,(‖Q.coeff j‖*(1+h28)^j)*h32^(n-1) :=
             Finset.sum_le_sum h43
         _=_:=(Finset.sum_mul _ _ _).symm
     have hμ_bd : |μ|≤|μ| * h32^(n-1):=le_mul_of_one_le_right (abs_nonneg μ) (one_le_pow₀ hS1)
     calc |_|≤|_|+|μ|:=abs_sub _ _
       _≤(∑ j∈range n,‖Q.coeff j‖*(1+h28)^j)*h32^(n-1)+|μ| * h32^(n-1) :=
           add_le_add h42 hμ_bd
       _≤C_Q*h32^(n-1):=by
           dsimp [C_Q]; nlinarith [pow_nonneg hS_pos.le (n-1)]
   calc |_| / h32^n≤(C_Q*h32^(n-1))/h32^n:=by gcongr
     _=C_Q/h32:=by
         have hn1 : h32^n=h32*h32^(n-1):=by rw [← pow_succ']; congr 1; omega
         rw [hn1,mul_div_mul_right _ _ (pow_ne_zero _ hS_pos.ne')]
     _≤h30/2:=by
         have hS2 : 2*C_Q/h30≤h32:=le_max_right _ _
         rw [div_le_div_iff₀ hS_pos (by norm_num)]
         have h1:=(div_le_iff₀ h31).mp hS2
         linarith
 let P_s:=D53 Q μ α h32
 have h48 : ∀ k:Fin n,∃ r∈Ioo (h32*Real.tan (θ_k k-δ_θ))
     (h32*Real.tan (θ_k k+δ_θ)),P_s.IsRoot r:=fun k=>by
   have hv1 : |Real.tan (θ_k k-δ_θ)|≤h28:=by
     have:=Finset.le_sup'_of_le (fun j:Fin n=>max |Real.tan (θ_k j-δ_θ)| |Real.tan (θ_k j+δ_θ)|)
       (Finset.mem_univ k) (le_max_left _ _); dsimp [h28]; linarith
   have hv2 : |Real.tan (θ_k k+δ_θ)|≤h28:=by
     have:=Finset.le_sup'_of_le (fun j:Fin n=>max |Real.tan (θ_k j-δ_θ)| |Real.tan (θ_k j+δ_θ)|)
       (Finset.mem_univ k) (le_max_right _ _); dsimp [h28]; linarith
   have hm_eps : h30≤ min |p₀ (Real.tan (θ_k k-δ_θ))| |p₀ (Real.tan (θ_k k+δ_θ))| :=
     Finset.inf'_le (fun j:Fin n=>min |p₀ (Real.tan (θ_k j-δ_θ))| |p₀ (Real.tan (θ_k j+δ_θ))|) (Finset.mem_univ k)
   have h51 : ∀ θ:ℝ,|Real.tan θ|≤h28→h30≤|p₀ (Real.tan θ)| →
       0 < (P_s.eval (h32*Real.tan θ)/h32^n)*p₀ (Real.tan θ):=fun θ hv heps_t=>by
     set a:=p₀ (Real.tan θ); set b:=P_s.eval (h32*Real.tan θ)/h32^n
     have hbd : |(b-a)*a|≤(h30/2) * |a|:=by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h33 _ hv) (abs_nonneg _)
     rw [show b*a=a^2+(b-a)*a by ring,← sq_abs a]; nlinarith [abs_le.mp hbd]
   have h53:=h51 (θ_k k-δ_θ) hv1 (hm_eps.trans (min_le_left _ _))
   have h54:=h51 (θ_k k+δ_θ) hv2 (hm_eps.trans (min_le_right _ _))
   rename_bvar z→z
   have h55 : 0 < h32^n:=pow_pos hS_pos n
   have htan_lt : h32*Real.tan (θ_k k-δ_θ) < h32*Real.tan (θ_k k+δ_θ) :=
     mul_lt_mul_of_pos_left (Real.strictMonoOn_tan (hI (h14 k (left_mem_Icc.mpr (by linarith))))
       (hI (h14 k (right_mem_Icc.mpr (by linarith)))) (by linarith)) hS_pos
   have hopp_p : P_s.eval (h32*Real.tan (θ_k k-δ_θ)) *
       P_s.eval (h32*Real.tan (θ_k k+δ_θ)) < 0:=by
     have h27:=mul_pos h53 h54
     have hs:=h20 k
     have heq : ((P_s.eval (h32*Real.tan (θ_k k-δ_θ))/h32^n)*p₀ (Real.tan (θ_k k-δ_θ))) *
         ((P_s.eval (h32*Real.tan (θ_k k+δ_θ))/h32^n)*p₀ (Real.tan (θ_k k+δ_θ))) =
         (P_s.eval (h32*Real.tan (θ_k k-δ_θ))*P_s.eval (h32*Real.tan (θ_k k+δ_θ))) *
         ((p₀ (Real.tan (θ_k k-δ_θ))*p₀ (Real.tan (θ_k k+δ_θ)))/(h32^n*h32^n)):=by ring
     rw [heq] at h27
     have hneg_fac : (p₀ (Real.tan (θ_k k-δ_θ))*p₀ (Real.tan (θ_k k+δ_θ))) /
         (h32^n*h32^n) < 0:=div_neg_of_neg_of_pos hs (by positivity)
     exact neg_of_mul_pos_left h27 hneg_fac.le
   rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp_p.ne) with hneg | hpos
   · have h56 : 0 < P_s.eval (h32*Real.tan (θ_k k+δ_θ)):=((mul_neg_iff.mp hopp_p).resolve_left fun h=>(lt_asymm h.1 hneg).elim).2
     obtain ⟨r,h81,h82⟩:=intermediate_value_Ioo htan_lt.le P_s.continuous.continuousOn ⟨hneg,h56⟩
     exact ⟨r,h81,h82⟩
   · have h57 : P_s.eval (h32*Real.tan (θ_k k+δ_θ)) < 0:=neg_of_mul_neg_right hopp_p hpos.le
     obtain ⟨r,h81,h82⟩:=intermediate_value_Ioo' htan_lt.le P_s.continuous.continuousOn ⟨h57,hpos⟩
     exact ⟨r,h81,h82⟩
 choose r_k h81 hr_root using h48
 rename_bvar z→z
 have h58 : Function.Injective r_k:=by
   intro k₁ k₂ heq
   by_contra hne
   wlog hlt : k₁ < k₂ generalizing k₁ k₂
   · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
   have hθ_gap : θ_k k₁+δ_θ < θ_k k₂-δ_θ:=by
     have h59 : (1:ℝ)≤(k₂.1:ℝ)-(k₁.1:ℝ):=by have h : (k₁.1:ℝ)+1≤(k₂.1:ℝ):=(by exact_mod_cast (by omega : k₁.1+1≤k₂.1)); linarith
     have h60 : θ_k k₂-θ_k k₁=((k₂.1:ℝ)-(k₁.1:ℝ))*π/(n:ℝ):=by
       dsimp [θ_k,h0]; push_cast
       have hn0 : (n:ℝ)≠0:=by positivity
       field_simp [hn0] <;> ring
     have h61 : π/(n:ℝ)≤θ_k k₂-θ_k k₁:=by
       rw [h60,show ((k₂.1:ℝ)-(k₁.1:ℝ))*π/(n:ℝ)=((k₂.1:ℝ)-(k₁.1:ℝ))*(π/(n:ℝ)) by ring]
       exact le_mul_of_one_le_left (by positivity) h59
     have hδ2 : 2*δ_θ≤π/(2*(n:ℝ)):=by
       have:=(min_le_right (h12/2) (π/(4*(n:ℝ))) : δ_θ≤_)
       rw [show π/(2*(n:ℝ))=2*(π/(4*(n:ℝ))) by ring]; linarith
     have hpn : π/(2*(n:ℝ)) < π/(n:ℝ):=by
       have h:=div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega) : (0:ℝ) < n)
       rw [show π/(2*(n:ℝ))=(π/(n:ℝ))/2 by ring]; linarith
     linarith
   have h62 : h32*Real.tan (θ_k k₁+δ_θ) < h32*Real.tan (θ_k k₂-δ_θ):=by
     refine mul_lt_mul_of_pos_left ?_ hS_pos
     exact Real.strictMonoOn_tan (hI (h14 k₁ (right_mem_Icc.mpr (by linarith))))
       (hI (h14 k₂ (left_mem_Icc.mpr (by linarith)))) hθ_gap
   have h1:=h81 k₁; have h2:=h81 k₂; rw [heq] at h1
   linarith [h1.2,h2.1]
 have h63 : P_s≠0:=D58 (by omega) hQm hQd μ α h32 hcos
 have hPs_deg : P_s.natDegree=n :=
   Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (D57 hQd μ α h32)
     (by rw [D56 (by omega) hQm hQd]; exact hcos)
 have h64 : n≤P_s.roots.card:=by
   let h65 : Multiset ℝ:=univ.val.map r_k
   have h66 : h65≤P_s.roots:=by
     rw [Multiset.le_iff_subset (Multiset.Nodup.map h58 univ.nodup)]
     rintro r hr; rcases Multiset.mem_map.mp hr with ⟨k,_,rfl⟩
     exact (Polynomial.mem_roots h63).mpr (hr_root k)
   simpa [h65] using Multiset.card_le_card h66
 have h67 : P_s.roots.Nodup:=by
   let h65 : Multiset ℝ:=univ.val.map r_k
   have h66 : h65≤P_s.roots:=by
     rw [Multiset.le_iff_subset (Multiset.Nodup.map h58 univ.nodup)]
     rintro r hr; rcases Multiset.mem_map.mp hr with ⟨k,_,rfl⟩
     exact (Polynomial.mem_roots h63).mpr (hr_root k)
   have h68 : P_s.roots.card=n:=le_antisymm ((Polynomial.card_roots' P_s).trans hPs_deg.le) h64
   rw [← Multiset.eq_of_le_of_card_le h66 (by simp [h65,h68])]
   exact Multiset.Nodup.map h58 univ.nodup
 have h69 : P_s.Splits:=Polynomial.splits_iff_card_roots.mpr
   (by rw [le_antisymm ((Polynomial.card_roots' P_s).trans hPs_deg.le) h64,hPs_deg])
 rename_bvar z→z
 have h70 : P_s.derivative.natDegree≤n-1 :=
   (Polynomial.natDegree_derivative_le _).trans (by rw [hPs_deg])
 have h71:=Polynomial.resultant_eq_prod_eval P_s P_s.derivative (n-1) h70 h69
 rw [hPs_deg] at h71
 intro h72
 have h73 : (D98 Q μ α).eval h32=0:=by rw [h72,Polynomial.eval_zero]
 rw [D99,hQd] at h73
 change Polynomial.resultant P_s P_s.derivative n (n-1)=0 at h73
 rw [h71,mul_eq_zero] at h73
 rcases h73 with hlead | hprod0
 · exact pow_ne_zero _ (P_s.leadingCoeff_ne_zero.mpr h63) hlead
 · rw [Multiset.prod_eq_zero_iff,Multiset.mem_map] at hprod0
   rcases hprod0 with ⟨r,hr_mem,hder_r⟩
   have h74 : 2≤P_s.rootMultiplicity r:=by
     have h1 : 1≤P_s.rootMultiplicity r:=(Polynomial.rootMultiplicity_pos h63).mpr ((Polynomial.mem_roots h63).mp hr_mem)
     have hd1 : 1≤P_s.derivative.rootMultiplicity r:=by
       by_cases hd0 : P_s.derivative=0
       · have:=congrArg natDegree hd0
         have h77 : 0 < P_s.natDegree:=by omega
         have hlc : P_s.derivative.coeff (n-1)≠0:=by
           rw [coeff_derivative,show n-1+1=n by omega,
             D56 (by omega) hQm hQd]
           exact mul_ne_zero hcos (by positivity)
         exfalso; apply hlc; rw [hd0,coeff_zero]
       · exact (Polynomial.rootMultiplicity_pos hd0).mpr hder_r
     have h79:=Polynomial.derivative_rootMultiplicity_of_root ((Polynomial.mem_roots h63).mp hr_mem)
     omega
   have h80:=(Multiset.nodup_iff_count_le_one.mp h67) r
   rw [Polynomial.count_roots] at h80
   omega
private lemma D101 {Q:ℂ[X]} {n:ℕ} (hn : 2≤n)
   (hQm : Q.Monic) (hQd : Q.natDegree=n) {μ α s:ℝ}
   (hcos : cos ((n:ℝ)*(α+π/2))≠0)
   (hres : (D98 Q μ α).eval s≠0) :
   ∀ t:ℝ,(D53 Q μ α s).eval t=0→(D53 Q μ α s).derivative.eval t≠0:=by
 let P:=D53 Q μ α s
 let P_c:=P.map (algebraMap ℝ ℂ)
 have h0 : P≠0:=D58 (by omega) hQm hQd μ α s hcos
 have h1 : P.natDegree=n :=
   Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (D57 hQd μ α s)
     (by rw [D56 (by omega) hQm hQd]; exact hcos)
 have h2 : P_c≠0:=Polynomial.map_ne_zero h0
 have h3 : P_c.natDegree=n:=by rw [Polynomial.natDegree_map,h1]
 rename_bvar z→z
 have h4 : P_c.Splits:=IsAlgClosed.splits P_c
 have h5 : P_c.derivative.natDegree≤n-1 :=
   (Polynomial.natDegree_derivative_le _).trans (by rw [h3])
 have h6 : Polynomial.resultant P_c P_c.derivative n (n-1)≠0:=by
   have h7:=Polynomial.resultant_map_map (f:=P) (g:=P.derivative) (m:=n) (n:=n-1)
     (algebraMap ℝ ℂ)
   rw [← Polynomial.derivative_map] at h7
   change Polynomial.resultant P_c P_c.derivative n (n-1) =
     algebraMap ℝ ℂ (Polynomial.resultant P P.derivative n (n-1)) at h7
   rw [h7]
   have h8:=D99 Q μ α s
   rw [hQd] at h8
   rw [← h8]
   exact Complex.ofReal_ne_zero.mpr hres
 have h9:=Polynomial.resultant_eq_prod_eval P_c P_c.derivative (n-1) h5 h4
 rw [h3] at h9
 intro t ht hder
 apply h6
 rw [h9,mul_eq_zero]
 refine Or.inr (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨(t:ℂ),?_,?_⟩))
 · rw [Polynomial.mem_roots h2,IsRoot]
   change (P.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) t)=0
   rw [Polynomial.eval_map_apply]
   exact (congrArg (algebraMap ℝ ℂ) ht).trans (map_zero _)
 · change (P.map (algebraMap ℝ ℂ)).derivative.eval ((algebraMap ℝ ℂ) t)=0
   rw [Polynomial.derivative_map,Polynomial.eval_map_apply]
   exact (congrArg (algebraMap ℝ ℂ) hder).trans (map_zero _)
set_option maxHeartbeats 1600000 in
private lemma D102 {n:ℕ} (hn : 3≤n)
   {Q_k:ℕ→ℂ[X]} {Q:ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree=n)
   (hQk_monic : ∀ k,(Q_k k).Monic) (hQk_deg : ∀ k,(Q_k k).natDegree=n)
   (hQk_lim : ∀ j:ℕ,Tendsto (fun k=>(Q_k k).coeff j) atTop (𝓝 (Q.coeff j)))
   {μ_k:ℕ→ℝ} {μ:ℝ} (hμ_lim : Tendsto μ_k atTop (𝓝 μ))
   {R_k δ_k:ℕ→ℝ} (hR_pos : ∀ k,0 < R_k k) (hδ_pos : ∀ k,0 < δ_k k)
   (hR_lim : Tendsto R_k atTop (𝓝 1)) (hδ_lim : Tendsto δ_k atTop (𝓝 0))
   (hμ_eq : ∀ k,(R_k k^2-1)/(2*R_k k*δ_k k^n)=μ_k k)
   {Λ:ℝ} (hΛ : 0 < Λ) :
   let Γ_k:ℕ→Set ℂ:=fun k =>
     {u∈closedBall 0 Λ | ‖-(R_k k:ℂ)+((δ_k k:ℂ)^n)*(Q_k k).eval u‖=1}
   let Γ:Set ℂ:={u∈closedBall 0 Λ | (Q.eval u).re=μ}
   limsup (fun k=>∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 (Γ_k k) α s) atTop ≤
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s:=by
 intro Γ_k Γ
 let B:Set (ℝ × ℝ):=Icc (0:ℝ) π ×ˢ Icc (-Λ) Λ
 let μB : Measure (ℝ × ℝ):=(volume.restrict (Icc (0:ℝ) π)).prod (volume.restrict (Icc (-Λ) Λ))
 let F_k:ℕ→(ℝ × ℝ)→ℝ≥0∞:=fun k p=>B.indicator (fun q=>D34 (Γ_k k) q.1 q.2) p
 let F : (ℝ × ℝ)→ℝ≥0∞:=fun p=>B.indicator (fun q=>D34 Γ q.1 q.2) p
 have hΓk_comp : ∀ k,IsCompact (Γ_k k):=fun k=>by
   have hc : IsClosed {u:ℂ | ‖-(R_k k:ℂ)+((δ_k k:ℂ)^n)*(Q_k k).eval u‖=1} :=
     isClosed_singleton.preimage (by fun_prop)
   exact (isCompact_closedBall 0 Λ).of_isClosed_subset (Metric.isClosed_closedBall.inter hc) fun _ h=>h.1
 rename_bvar z→z
 have hΓ_comp : IsCompact Γ:=by
   have hc : IsClosed {u:ℂ | (Q.eval u).re=μ}:=isClosed_singleton.preimage (by fun_prop)
   exact (isCompact_closedBall 0 Λ).of_isClosed_subset (Metric.isClosed_closedBall.inter hc) fun _ h=>h.1
 have h3 : ∀ k,Measurable (F_k k):=fun k=>D39 (hΓk_comp k) hΛ.le
 have h4 : Measurable F:=D39 hΓ_comp hΛ.le
 have h5 : ∀ S:Set ℂ,Measurable (B.indicator fun q=>D34 S q.1 q.2) →
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 S α s =
       ∫⁻ p,B.indicator (fun q=>D34 S q.1 q.2) p ∂μB:=fun S hm=>by
   rw [lintegral_prod _ hm.aemeasurable]
   exact setLIntegral_congr_fun measurableSet_Icc (fun α hα =>
     setLIntegral_congr_fun measurableSet_Icc (fun s hs =>
       (Set.indicator_of_mem (show (α,s)∈B from ⟨hα,hs⟩) (fun q:ℝ × ℝ=>D34 S q.1 q.2)).symm))
 have h6 : ∀ k,∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 (Γ_k k) α s =
     ∫⁻ p,F_k k p ∂μB:=fun k=>h5 _ (h3 k)
 have h7 : ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 Γ α s =
     ∫⁻ p,F p ∂μB:=h5 _ h4
 simp_rw [h6,h7]
 rename_bvar z→z
 have h8 : ∀ k,F_k k ≤ᵐ[μB] (fun _=>((2*n:ℕ):ℝ≥0∞)):=fun k=>ae_of_all _ fun p=>by
   by_cases hp : p∈B
   · rw [show F_k k p=D34 (Γ_k k) p.1 p.2 from Set.indicator_of_mem hp _]
     let c_2:=δ_k k^n/(2*R_k k)
     have h9 : c_2≠0:=div_ne_zero (pow_ne_zero _ (hδ_pos k).ne') (mul_ne_zero (by norm_num) (hR_pos k).ne')
     obtain ⟨h63,hP_deg⟩:=D92 (by omega) (hQk_monic k) (hQk_deg k) h9 (μ_k k) p.1 p.2
     dsimp [D34]
     rw [D37]
     have h10 : {t:ℝ | ((p.2:ℂ)+(t:ℂ)*I)*exp ((p.1:ℂ)*I)∈Γ_k k} ⊆
         ((D90 (Q_k k) c_2 (μ_k k) p.1 p.2).roots.toFinset:Set ℝ):=by
       intro t ht
       rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots h63,IsRoot,
         D91]
       have h11:=ht.2
       have h12:=(D93 (R_k k:ℂ) ((δ_k k:ℂ)^n)
         ((Q_k k).eval (((p.2:ℂ)+(t:ℂ)*I)*exp ((p.1:ℂ)*I)))
         (R_k k) (δ_k k^n) rfl (by push_cast; rfl) (hR_pos k) (pow_pos (hδ_pos k) n)).mp h11
       rw [hμ_eq k] at h12
       change _-c_2*_=_ at h12; linarith
     have h13 : {t:ℝ | ((p.2:ℂ)+(t:ℂ)*I)*exp ((p.1:ℂ)*I)∈Γ_k k}.encard ≤
         ((2*n:ℕ):ℕ∞):=by
       refine (Set.encard_mono h10).trans ?_
       rw [Set.encard_coe_eq_coe_finsetCard]
       exact_mod_cast ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans hP_deg
     simpa using ENat.toENNReal_mono h13
   · rw [show F_k k p=0 from Set.indicator_of_notMem hp _]; exact zero_le
 have h14 : ∫⁻ _p,((2*n:ℕ):ℝ≥0∞) ∂μB≠⊤:=by
   rw [lintegral_const]
   have hvol : μB Set.univ < ⊤:=by
     dsimp [μB]
     rw [Measure.prod_apply MeasurableSet.univ]
     simp [Measure.restrict_apply,Real.volume_Icc]
     exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
   exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hvol.ne
 have hlimsup_swap:=limsup_lintegral_le (fun _:ℝ × ℝ=>((2*n:ℕ):ℝ≥0∞)) h3 h8 h14
 have h15 : Continuous (fun p:ℝ × ℝ=>(D98 Q μ p.1).eval p.2):=by
   have h16 : ∀ r:ℕ,Continuous (fun p:ℝ × ℝ=>(D53 Q μ p.1 p.2).coeff r):=fun r=>by
     dsimp [D53]
     simp_rw [coeff_sub,finsetSum_coeff,Polynomial.coeff_C]
     refine Continuous.sub (continuous_finset_sum _ fun j _=>?_) continuous_const
     by_cases hrj : r≤j
     · simp_rw [D51 _ j _ _ hrj]
       refine Complex.continuous_re.comp ?_
       fun_prop
     · have h18 : ∀ p:ℝ × ℝ,(D48 (Q.coeff j) j p.1 p.2).coeff r=0:=fun p =>
         Polynomial.coeff_eq_zero_of_natDegree_lt ((D50 _ _ _ _).trans_lt (Nat.lt_of_not_le hrj))
       simp_rw [h18]; exact continuous_const
   have h19 : ∀ r:ℕ,Continuous (fun p:ℝ × ℝ=>(D53 Q μ p.1 p.2).derivative.coeff r):=fun r=>by
     simp_rw [coeff_derivative]
     exact (h16 (r+1)).mul continuous_const
   have h20 : (fun p:ℝ × ℝ=>(D98 Q μ p.1).eval p.2) =
       fun p=>∑ σ : Equiv.Perm (Fin (Q.natDegree+(Q.natDegree-1))),
         (Equiv.Perm.sign σ:ℤ) • ∏ i:Fin (Q.natDegree+(Q.natDegree-1)),
           ((D53 Q μ p.1 p.2).sylvester (D53 Q μ p.1 p.2).derivative
             Q.natDegree (Q.natDegree-1)) (σ i) i:=by
     ext p
     rw [D99,Polynomial.resultant,Matrix.det_apply]; rfl
   rw [h20]
   refine continuous_finset_sum _ fun σ _=>Continuous.zsmul (continuous_finset_prod _ fun i _=>?_) _
   dsimp [Polynomial.sylvester]
   refine (σ i).2 |> fun _=>?_
   induction i using Fin.addCases with
   | left j₁ =>
     simp only [Fin.addCases_left]
     split_ifs <;> [exact h19 _; exact continuous_const]
   | right j₁ =>
     simp only [Fin.addCases_right]
     split_ifs <;> [exact h16 _; exact continuous_const]
 have h21 : ∀ᵐ p ∂μB,
     cos ((n:ℝ)*(p.1+π/2))≠0∧(D98 Q μ p.1).eval p.2≠0:=by
   let G:Set (ℝ × ℝ):={p:ℝ × ℝ | cos ((n:ℝ)*(p.1+π/2))≠0∧(D98 Q μ p.1).eval p.2≠0}
   have hG_open : IsOpen G :=
     (isOpen_ne.preimage (by fun_prop : Continuous (fun p:ℝ × ℝ=>cos ((n:ℝ)*(p.1+π/2))))).inter
       (isOpen_ne.preimage h15)
   rw [show (∀ᵐ p ∂μB,cos ((n:ℝ)*(p.1+π/2))≠0∧(D98 Q μ p.1).eval p.2≠0) ↔
       ∀ᵐ p ∂μB,p∈G by rfl,Measure.ae_prod_mem_iff_ae_ae_mem hG_open.measurableSet]
   have hcos_fin:=D60 n (by omega) 0 π
   have h22 : ∀ᵐ α ∂(volume.restrict (Icc (0:ℝ) π)),cos ((n:ℝ)*(α+π/2))≠0:=by
     rw [ae_restrict_iff' measurableSet_Icc]
     have h23 : volume {α∈Icc (0:ℝ) π | cos ((n:ℝ)*(α+π/2))=0}=0 :=
       hcos_fin.measure_zero volume
     have h23' : ∀ᵐ α ∂volume,¬(α∈Icc (0:ℝ) π∧cos ((n:ℝ)*(α+π/2))=0):=by
       rw [MeasureTheory.ae_iff]; simpa only [not_not] using h23
     filter_upwards [h23'] with α hα_not hα_icc hcos
     exact hα_not ⟨hα_icc,hcos⟩
   filter_upwards [h22] with α hcos_ne
   have h24 : D98 Q μ α≠0:=D100 (by omega) hQm hQd μ α hcos_ne
   have hres_fin : {s:ℝ | (D98 Q μ α).eval s=0}.Finite :=
     (D98 Q μ α).roots.toFinset.finite_toSet.subset fun s hs=>by
       rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots h24]; exact hs
   rename_bvar z→z
   have h25 : ∀ᵐ s ∂(volume.restrict (Icc (-Λ) Λ)),(D98 Q μ α).eval s≠0:=by
     refine ae_restrict_of_ae ?_
     have h23 : volume {s:ℝ | (D98 Q μ α).eval s=0}=0:=hres_fin.measure_zero volume
     rw [MeasureTheory.ae_iff]; simpa only [ne_eq,not_not] using h23
   filter_upwards [h25] with s hs_ne
   exact ⟨hcos_ne,hs_ne⟩
 have h26 : ∀ᵐ p ∂μB,limsup (fun k=>F_k k p) atTop≤F p:=by
   filter_upwards [h21] with p ⟨hcos_ne,h24⟩
   rcases p with ⟨α,s⟩
   by_cases hp : (α,s)∈B
   · simp only [F_k,F,Set.indicator_of_mem hp]
     have h27:=D101 (by omega) hQm hQd hcos_ne h24
     have hΓ_fin : (Γ∩D33 α s).Finite:=by
       have hlc:=D59 (by omega) hQm hQd (μ:=μ) (s:=s) hcos_ne
       have h10 : Γ∩D33 α s⊆{u:ℂ | (Q.eval u).re=μ}∩D33 α s :=
         Set.inter_subset_inter_left _ (fun u (hu : u∈closedBall (0:ℂ) Λ∧(Q.eval u).re=μ)=>hu.2)
       have h28 : ({u:ℂ | (Q.eval u).re=μ}∩D33 α s).encard < ⊤:=by
         by_contra htop
         rw [not_lt,top_le_iff] at htop; dsimp [D34] at hlc
         rw [htop,ENat.toENNReal_top,top_le_iff] at hlc; exact ENNReal.natCast_ne_top n hlc
       exact Set.encard_lt_top_iff.mp ((Set.encard_mono h10).trans_lt h28)
     let M:=hΓ_fin.toFinset.card
     have h29 : D34 Γ α s=(M:ℝ≥0∞):=by
       simp only [D34,hΓ_fin.encard_eq_coe_toFinset_card,ENat.toENNReal_coe,M]
     rw [h29]
     by_contra hgt
     rw [not_le] at hgt
     have h30 : ∃ᶠ k in atTop,(M:ℝ≥0∞) < D34 (Γ_k k) α s:=by
       by_contra hnot
       rw [Filter.not_frequently] at hnot
       have hle : limsup (fun k=>D34 (Γ_k k) α s) atTop≤(M:ℝ≥0∞) :=
         limsup_le_of_le (by isBoundedDefault) (hnot.mono fun k hk=>not_lt.mp hk)
       exact lt_irrefl _ (hgt.trans_le hle)
     have h32 : ∀ N:ℕ,∃ k≥N,
         ∃ (t:Fin (M+1)→ℝ),Function.Injective t ∧
           ∀ i:Fin (M+1),t i∈Icc (-Λ) Λ ∧
             ((s:ℂ)+(t i:ℂ)*I)*exp ((α:ℂ)*I)∈Γ_k k:=by
       intro N
       obtain ⟨k,hkN,h65⟩:=Filter.frequently_atTop.mp h30 N
       have hfin_k : (Γ_k k∩D33 α s).Finite:=by
         have h9 : δ_k k^n/(2*R_k k)≠0 :=
           div_ne_zero (pow_ne_zero _ (hδ_pos k).ne') (mul_ne_zero (by norm_num) (hR_pos k).ne')
         obtain ⟨h63,_⟩:=D92 (by omega) (hQk_monic k) (hQk_deg k) h9 (μ_k k) α s
         have h10 : Γ_k k∩D33 α s ⊆
             (fun t:ℝ=>((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)) ''
               ((D90 (Q_k k) (δ_k k^n/(2*R_k k)) (μ_k k) α s).roots.toFinset:Set ℝ):=by
           rintro z ⟨hzΓ,hzL⟩
           obtain ⟨t,rfl⟩:=(D35 α s z).mp hzL
           refine ⟨t,?_,rfl⟩
           rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots h63,IsRoot,
             D91]
           have heq:=(D93 (R_k k:ℂ) ((δ_k k:ℂ)^n)
             ((Q_k k).eval (((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I)))
             (R_k k) (δ_k k^n) rfl (by push_cast; rfl) (hR_pos k) (pow_pos (hδ_pos k) n)).mp hzΓ.2
           rw [hμ_eq k] at heq
           linarith
         exact ((D90 _ _ _ _ _).roots.toFinset.finite_toSet.image _).subset h10
       have h34 : M < hfin_k.toFinset.card:=by
         have hlc : D34 (Γ_k k) α s=(hfin_k.toFinset.card:ℝ≥0∞):=by
           simp only [D34,hfin_k.encard_eq_coe_toFinset_card,ENat.toENNReal_coe]
         rw [hlc] at h65
         exact_mod_cast h65
       have h35 : M+1≤hfin_k.toFinset.card:=h34
       let equivFin:Fin hfin_k.toFinset.card ≃ hfin_k.toFinset:=(Fintype.equivFinOfCardEq (by simp)).symm
       rename_bvar z→z
       let u:Fin (M+1)→ℂ:=fun i=>(equivFin ⟨i.1,by omega⟩).1
       have h36 : Function.Injective u:=fun i₁ i₂ heq=>by
         have h1:=equivFin.injective (Subtype.ext heq)
         exact Fin.ext (by simpa using congrArg Fin.val h1)
       have h37 : ∀ i,u i∈Γ_k k∩D33 α s:=fun i =>
         hfin_k.mem_toFinset.mp (equivFin ⟨i.1,by omega⟩).2
       have h38 : ∀ i,∃ t:ℝ,u i=((s:ℂ)+(t:ℂ)*I)*exp ((α:ℂ)*I) :=
         fun i=>(D35 α s (u i)).mp (h37 i).2
       choose t h56 using h38
       refine ⟨k,hkN,t,fun i₁ i₂ heq=>h36 (by rw [h56 i₁,h56 i₂,heq]),fun i=>?_⟩
       have hui:=(h37 i).1
       rename_bvar z→z
       have h39 : |t i|≤Λ:=by
         have h40:=D11.mp hui.1
         have him:=Complex.abs_im_le_norm (u i*exp (-((α:ℂ)*I)))
         have h1 : (u i*exp (-((α:ℂ)*I))).im=t i:=by
           rw [h56 i,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]; simp
         have h2 : ‖u i*exp (-((α:ℂ)*I))‖=‖u i‖:=by
           rw [norm_mul,show -((α:ℂ)*I)=((-α:ℝ):ℂ)*I by push_cast; ring,
             Complex.norm_exp_ofReal_mul_I,mul_one]
         rw [h1,h2] at him
         linarith
       exact ⟨abs_le.mp h39,h56 i ▸ hui⟩
     rename_bvar z→z
     let seq:ℕ→Σ k:ℕ,{t:Fin (M+1)→ℝ // Function.Injective t ∧
         ∀ i:Fin (M+1),t i∈Icc (-Λ) Λ ∧
           ((s:ℂ)+(t i:ℂ)*I)*exp ((α:ℂ)*I)∈Γ_k k} :=
       Nat.rec
         (let h0:=h32 0
          ⟨h0.choose,h0.choose_spec.2.choose,h0.choose_spec.2.choose_spec⟩)
         (fun j prev =>
           let hj:=h32 (prev.1+1)
           ⟨hj.choose,hj.choose_spec.2.choose,hj.choose_spec.2.choose_spec⟩)
     have hseq_mono : StrictMono (fun j=>(seq j).1) :=
       strictMono_nat_of_lt_succ fun j=>(h32 ((seq j).1+1)).choose_spec.1
     have hcomp_pi : IsCompact (Set.univ.pi (fun _:Fin (M+1)=>Icc (-Λ) Λ)) :=
       isCompact_univ_pi fun _=>isCompact_Icc
     obtain ⟨t_lim,h66,ψ,hψ_mono,h67⟩ :=
       hcomp_pi.tendsto_subseq fun j=>fun i _=>((seq j).2.2.2 i).1
     let κ:ℕ→ℕ:=fun j=>(seq (ψ j)).1
     have hκ_mono : StrictMono κ:=hseq_mono.comp hψ_mono
     rename_bvar z→z
     have hκ_top : Tendsto κ atTop atTop:=hκ_mono.tendsto_atTop
     let c_2:ℕ→ℝ:=fun k=>δ_k k^n/(2*R_k k)
     let P_k:ℕ→ℝ[X]:=fun k=>D90 (Q_k k) (c_2 k) (μ_k k) α s
     have hc2_lim : Tendsto c_2 atTop (𝓝 0):=by
       have h1 : Tendsto (fun k=>δ_k k^n) atTop (𝓝 (0^n)):=hδ_lim.pow n
       rw [zero_pow (by omega : n≠0)] at h1
       have h2 : Tendsto (fun k=>2*R_k k) atTop (𝓝 (2*1)):=hR_lim.const_mul 2
       have h3:=h1.div h2 (by norm_num)
       rw [zero_div] at h3; exact h3
     have h42 : ∀ (c_k:ℕ→ℕ→ℂ) (c₀:ℕ→ℂ),
         (∀ j,Tendsto (fun k=>c_k k j) atTop (𝓝 (c₀ j))) →
         ∀ r:ℕ,Tendsto (fun k=>(∑ j∈range (n+1),D48 (c_k k j) j α s).coeff r) atTop
           (𝓝 ((∑ j∈range (n+1),D48 (c₀ j) j α s).coeff r)):=fun c_k c₀ hc r=>by
       simp_rw [finsetSum_coeff]
       refine tendsto_finset_sum _ fun j _=>?_
       by_cases hrj : r≤j
       · simp_rw [D51 _ j _ _ hrj]
         exact Complex.continuous_re.continuousAt.tendsto.comp (((((hc j).mul_const _).mul_const _).mul_const _).mul_const _)
       · have h0 : ∀ c:ℂ,(D48 c j α s).coeff r=0:=fun c =>
           Polynomial.coeff_eq_zero_of_natDegree_lt ((D50 _ _ _ _).trans_lt (Nat.lt_of_not_le hrj))
         simp_rw [h0]; exact tendsto_const_nhds
     have h43 : ∀ r:ℕ,Tendsto (fun k=>(D82 (Q_k k) α s).coeff r) atTop (𝓝 ((D82 Q α s).coeff r)):=fun r=>by
       simpa [D82,hQk_deg,hQd] using h42 (fun k j=>(Q_k k).coeff j) (fun j=>Q.coeff j) hQk_lim r
     rename_bvar z→z
     have h44 : ∀ r:ℕ,Tendsto (fun k=>(D83 (Q_k k) α s).coeff r) atTop (𝓝 ((D83 Q α s).coeff r)):=fun r=>by
       simpa [D83,hQk_deg,hQd] using h42 (fun k j=>(-I)*(Q_k k).coeff j)
         (fun j=>(-I)*Q.coeff j) (fun j=>tendsto_const_nhds.mul (hQk_lim j)) r
     have h45 : ∀ (f g:ℕ→ℝ[X]) (f₀ g₀:ℝ[X]),
         (∀ r,Tendsto (fun k=>(f k).coeff r) atTop (𝓝 (f₀.coeff r))) →
         (∀ r,Tendsto (fun k=>(g k).coeff r) atTop (𝓝 (g₀.coeff r))) →
         ∀ r,Tendsto (fun k=>(f k*g k).coeff r) atTop (𝓝 ((f₀*g₀).coeff r)):=fun f g f₀ g₀ hf hg r=>by
       simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
       exact tendsto_finset_sum _ fun i _=>(hf i).mul (hg (r-i))
     have h46 : ∀ r:ℕ,
         Tendsto (fun k=>(P_k k).coeff r) atTop (𝓝 ((D53 Q μ α s).coeff r)):=fun r=>by
       dsimp [P_k,D90,D53,D82]
       simp_rw [hQd,coeff_sub,Polynomial.coeff_C_mul,coeff_add,Polynomial.coeff_C]
       have hlin : Tendsto (fun k=>(D82 (Q_k k) α s).coeff r-if r=0 then μ_k k else 0) atTop
           (𝓝 ((D82 Q α s).coeff r-if r=0 then μ else 0)):=by
         refine (h43 r).sub ?_
         split_ifs
         · exact hμ_lim
         · exact tendsto_const_nhds
       have h47 : Tendsto (fun k=>c_2 k*(((D82 (Q_k k) α s)^2).coeff r +
           ((D83 (Q_k k) α s)^2).coeff r)) atTop (𝓝 0):=by
         rw [show (0:ℝ)=0*(((D82 Q α s)^2).coeff r+((D83 Q α s)^2).coeff r) by ring]
         simp only [pow_two]
         refine hc2_lim.mul ((h45 _ _ _ _ h43 h43 r).add
           (h45 _ _ _ _ h44 h44 r))
       simpa [D82,hQd] using hlin.sub h47
     have h48 : ∀ k,(P_k k).natDegree≤2*n:=fun k=>by
       have h9 : c_2 k≠0:=div_ne_zero (pow_ne_zero _ (hδ_pos k).ne') (mul_ne_zero (by norm_num) (hR_pos k).ne')
       exact (D92 (by omega) (hQk_monic k) (hQk_deg k) h9 (μ_k k) α s).2
     have hP_deg : (D53 Q μ α s).natDegree≤2*n :=
       (D57 hQd μ α s).trans (by omega)
     have h49 : ∀ {a_seq:ℕ→ℝ} {a₀:ℝ},Tendsto a_seq atTop (𝓝 a₀) →
         Tendsto (fun j=>(P_k (κ j)).eval (a_seq j)) atTop (𝓝 ((D53 Q μ α s).eval a₀)):=by
       intro a_seq a₀ ha
       have h1 : ∀ j,(P_k (κ j)).eval (a_seq j) =
           ∑ r∈range (2*n+1),(P_k (κ j)).coeff r*(a_seq j)^r:=fun j =>
         Polynomial.eval_eq_sum_range' ((h48 (κ j)).trans_lt (Nat.lt_succ_self _)) _
       have h2 : (D53 Q μ α s).eval a₀ =
           ∑ r∈range (2*n+1),(D53 Q μ α s).coeff r*a₀^r :=
         Polynomial.eval_eq_sum_range' (hP_deg.trans_lt (Nat.lt_succ_self _)) _
       simp_rw [h1,h2]
       exact tendsto_finset_sum _ fun r _=>((h46 r).comp hκ_top).mul (ha.pow r)
     rename_bvar z→z
     have h50 : ∀ {a_seq:ℕ→ℝ} {a₀:ℝ},Tendsto a_seq atTop (𝓝 a₀) →
         Tendsto (fun j=>(P_k (κ j)).derivative.eval (a_seq j)) atTop
           (𝓝 ((D53 Q μ α s).derivative.eval a₀)):=by
       intro a_seq a₀ ha
       have h1 : ∀ j,(P_k (κ j)).derivative.eval (a_seq j) =
           ∑ r∈range (2*n+1),((r+1:ℕ):ℝ)*(P_k (κ j)).coeff (r+1)*(a_seq j)^r:=fun j=>by
         rw [Polynomial.eval_eq_sum_range' (((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h48 (κ j)))).trans_lt (Nat.lt_succ_self _))]
         refine Finset.sum_congr rfl fun r _=>?_
         rw [coeff_derivative]; push_cast; ring
       have h2 : (D53 Q μ α s).derivative.eval a₀ =
           ∑ r∈range (2*n+1),((r+1:ℕ):ℝ)*(D53 Q μ α s).coeff (r+1)*a₀^r:=by
         rw [Polynomial.eval_eq_sum_range' (((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hP_deg)).trans_lt (Nat.lt_succ_self _))]
         refine Finset.sum_congr rfl fun r _=>?_
         rw [coeff_derivative]; push_cast; ring
       simp_rw [h1,h2]
       exact tendsto_finset_sum _ fun r _ =>
         ((((h46 (r+1)).comp hκ_top).const_mul ((r+1:ℕ):ℝ))).mul (ha.pow r)
     have h51 : ∀ j (i:Fin (M+1)),(P_k (κ j)).eval ((seq (ψ j)).2.1 i)=0:=fun j i=>by
       have hui:=((seq (ψ j)).2.2.2 i).2
       rw [D91]
       have heq:=(D93 (R_k (κ j):ℂ) ((δ_k (κ j):ℂ)^n)
         ((Q_k (κ j)).eval (((s:ℂ)+((seq (ψ j)).2.1 i:ℂ)*I)*exp ((α:ℂ)*I)))
         (R_k (κ j)) (δ_k (κ j)^n) rfl (by push_cast; rfl) (hR_pos (κ j)) (pow_pos (hδ_pos (κ j)) n)).mp hui.2
       rw [hμ_eq (κ j)] at heq; change _-c_2 (κ j)*_=_ at heq; linarith
     have ht_lim_mem_Γ : ∀ i:Fin (M+1),
         ((s:ℂ)+(t_lim i:ℂ)*I)*exp ((α:ℂ)*I)∈Γ∩D33 α s:=fun i=>by
       have h52 : Tendsto (fun j=>(seq (ψ j)).2.1 i) atTop (𝓝 (t_lim i)):=(tendsto_pi_nhds.mp h67) i
       have h53 : (D53 Q μ α s).eval (t_lim i)=0 :=
         tendsto_nhds_unique (h49 h52) (by simpa [fun j=>h51 j i] using tendsto_const_nhds)
       have hu_lim : Tendsto (fun j=>((s:ℂ)+((seq (ψ j)).2.1 i:ℂ)*I)*exp ((α:ℂ)*I))
           atTop (𝓝 (((s:ℂ)+(t_lim i:ℂ)*I)*exp ((α:ℂ)*I))) :=
         ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).continuousAt.tendsto.comp h52
       have h54 : ‖((s:ℂ)+(t_lim i:ℂ)*I)*exp ((α:ℂ)*I)‖≤Λ :=
         le_of_tendsto hu_lim.norm (Eventually.of_forall fun j=>D11.mp ((seq (ψ j)).2.2.2 i).2.1)
       exact ⟨⟨D11.mpr h54,sub_eq_zero.mp (D54 Q μ α s (t_lim i) ▸ h53)⟩,
         (D35 α s _).mpr ⟨t_lim i,rfl⟩⟩
     let h55:Fin (M+1)→hΓ_fin.toFinset:=fun i =>
       ⟨((s:ℂ)+(t_lim i:ℂ)*I)*exp ((α:ℂ)*I),hΓ_fin.mem_toFinset.mpr (ht_lim_mem_Γ i)⟩
     obtain ⟨i₁,i₂,h68,h69⟩:=Function.not_injective_iff.mp fun hinj=>by
       have hle:=Fintype.card_le_of_injective h55 hinj; simp [M] at hle
     have h56 : t_lim i₁=t_lim i₂:=D36 α s (congrArg Subtype.val h68)
     rename_bvar z→z
     have h57 : ∀ j:ℕ,∃ c∈Icc (min ((seq (ψ j)).2.1 i₁) ((seq (ψ j)).2.1 i₂))
         (max ((seq (ψ j)).2.1 i₁) ((seq (ψ j)).2.1 i₂)),(P_k (κ j)).derivative.eval c=0:=fun j=>by
       have h58 : (seq (ψ j)).2.1 i₁≠(seq (ψ j)).2.1 i₂:=fun h=>h69 ((seq (ψ j)).2.2.1 h)
       rcases lt_or_gt_of_ne h58 with hlt | hgt
       · obtain ⟨c,h70,h71⟩:=exists_deriv_eq_zero hlt (P_k (κ j)).continuous.continuousOn
           ((h51 j i₁).trans (h51 j i₂).symm)
         rw [min_eq_left hlt.le,max_eq_right hlt.le]
         exact ⟨c,Ioo_subset_Icc_self h70,by rw [← Polynomial.deriv]; exact h71⟩
       · obtain ⟨c,h70,h71⟩:=exists_deriv_eq_zero hgt (P_k (κ j)).continuous.continuousOn
           ((h51 j i₂).trans (h51 j i₁).symm)
         rw [min_eq_right hgt.le,max_eq_left hgt.le]
         exact ⟨c,Ioo_subset_Icc_self h70,by rw [← Polynomial.deriv]; exact h71⟩
     choose c_seq hc_mem hc_der0 using h57
     have h59 : Tendsto c_seq atTop (𝓝 (t_lim i₁)):=by
       have ht1 : Tendsto (fun j=>(seq (ψ j)).2.1 i₁) atTop (𝓝 (t_lim i₁)) :=
         (tendsto_pi_nhds.mp h67) i₁
       have ht2 : Tendsto (fun j=>(seq (ψ j)).2.1 i₂) atTop (𝓝 (t_lim i₁)) :=
         h56 ▸ (tendsto_pi_nhds.mp h67) i₂
       have hmn:=ht1.min ht2
       have hmx:=ht1.max ht2
       rw [min_self] at hmn; rw [max_self] at hmx
       exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmn hmx
         (fun j=>(hc_mem j).1) (fun j=>(hc_mem j).2)
     have h61 : (D53 Q μ α s).derivative.eval (t_lim i₁)=0 :=
       tendsto_nhds_unique (h50 h59) (by simpa [hc_der0] using tendsto_const_nhds)
     have h62 : (D53 Q μ α s).eval (t_lim i₁)=0:=by
       have hm:=(ht_lim_mem_Γ i₁).1.2
       change (Q.eval _).re=μ at hm
       rw [D54,sub_eq_zero]
       exact hm
     exact h27 (t_lim i₁) h62 h61
   · simp only [F_k,F,Set.indicator_of_notMem hp,limsup_const]; exact le_rfl
 exact hlimsup_swap.trans (lintegral_mono_ae h26)
private lemma D103 {n:ℕ} (hn : 1≤n) {k:ℕ} (hk1 : 1≤k) (hkn : k < n) :
   ∑ m:Fin n,exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I)^k=0:=by
 let ω:ℂ:=exp (((2*π/(n:ℝ):ℝ):ℂ)*I)
 have hω_pow : ∀ m:Fin n,
     exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I)^k=(ω^k)^m.1:=fun m=>by
   dsimp [ω]; rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
   congr 1; push_cast; ring
 simp_rw [hω_pow]; rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>(ω^k)^m) n]
 have h0 : ω^k≠1:=fun heq=>by
   dsimp [ω] at heq; rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff] at heq
   rcases heq with ⟨j,hj⟩
   have h2:=congrArg Complex.im hj
   have e1 : ((k:ℂ)*(((2*π/(n:ℝ):ℝ):ℂ)*I)).im=(k:ℝ)*(2*π/(n:ℝ)):=by simp
   have e2 : ((j:ℂ)*(2*(π:ℂ)*I)).im=(j:ℝ)*(2*π):=by simp
   rw [e1,e2] at h2
   have h4 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   have h1 : (k:ℝ)=(j:ℝ)*(n:ℝ):=by
     have h7 : (k:ℝ)*(2*π)=((j:ℝ)*(n:ℝ))*(2*π):=by
       calc (k:ℝ)*(2*π)=(k:ℝ)*(2*π/(n:ℝ))*(n:ℝ):=by
             rw [mul_assoc,div_mul_cancel₀ _ h4]
         _ = (j:ℝ)*(2*π)*(n:ℝ):=by rw [h2]
         _ = _:=by ring
     exact mul_right_cancel₀ (by positivity) h7
   rename_bvar z→z
   have h3 : (k:ℤ)=j*(n:ℤ):=by exact_mod_cast h1
   rcases le_or_gt j 0 with hj0 | hj1
   · have : j*(n:ℤ)≤0:=mul_nonpos_of_nonpos_of_nonneg hj0 (by omega); omega
   · have : (n:ℤ)≤j*(n:ℤ):=le_mul_of_one_le_left (by omega) hj1; omega
 rw [geom_sum_eq h0 n]
 have hωkn : (ω^k)^n=1:=by
   dsimp [ω]; rw [← pow_mul,mul_comm k n,← Complex.exp_nat_mul]
   have h5 : ((n*k:ℕ):ℂ)*(((2*π/(n:ℝ):ℝ):ℂ)*I) =
       (k:ℂ)*(2*π*I):=by
     push_cast; have h4 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega); field_simp [h4]
   rw [h5,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
 rw [hωkn,sub_self,zero_div]
private lemma D104 {n:ℕ} (hn : 1≤n) {k:ℕ} (hk1 : 1≤k) (hkn : k < n) :
   ∑ m:Fin n,(exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I))⁻¹^k=0:=by
 have h0 : ∀ m:Fin n,
     (exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I))⁻¹ =
       starRingEnd ℂ (exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I)):=fun m=>by
   have h1 : Complex.normSq (exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I))=1:=by
     rw [← Complex.sq_norm,Complex.norm_exp_ofReal_mul_I,one_pow]
   rw [Complex.inv_def,h1,inv_one,Complex.ofReal_one,mul_one]
 simp_rw [h0,← map_pow,← map_sum,D103 hn hk1 hkn,map_zero]
private lemma D105 {u:ℂ} (hu : ‖u‖≤1/2) :
   ‖1+u‖≤1+u.re+2*‖u‖^2:=by
 have h0 : ‖1+u‖^2=1+2*u.re+‖u‖^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
   simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]; ring
 have h3 : 0≤1+u.re+2*‖u‖^2:=by
   have:=(Complex.abs_re_le_norm u).trans hu; linarith [abs_le.mp this,sq_nonneg ‖u‖]
 have h4 : (1+u.re+2*‖u‖^2)^2-‖1+u‖^2≥0:=by
   rw [h0,show (1+u.re+2*‖u‖^2)^2-(1+2*u.re+‖u‖^2) =
     u.re^2+3*‖u‖^2+4*u.re*‖u‖^2+4*‖u‖^4 by ring]
   have h5 : -‖u‖≤u.re:=(abs_le.mp (Complex.abs_re_le_norm u)).1
   have h1 : -(4*‖u‖*‖u‖^2)≤4*u.re*‖u‖^2:=by nlinarith [sq_nonneg ‖u‖]
   have h2 : 4*‖u‖*‖u‖^2≤2*‖u‖^2:=by nlinarith [norm_nonneg u]
   nlinarith [sq_nonneg u.re,sq_nonneg (‖u‖^2)]
 nlinarith
private lemma D106 {T a:ℝ} (hT0 : 0≤T) (hTpi : T < π) (ha : 0 < a) :
   ∫ t in (-T)..T,(π - |t|)^(-1-a)≤2*(π-T)^(-a)/a:=by
 have h0 : 0 < π-T:=sub_pos.mpr hTpi
 have hint_pos : IntervalIntegrable (fun t:ℝ=>(π-t)^(-1-a)) volume 0 T :=
   ContinuousOn.intervalIntegrable_of_Icc hT0 (fun t ht=>((Real.continuousAt_rpow_const (π-t) (-1-a) (Or.inl (ne_of_gt (by linarith [ht.2])))).comp
     (continuous_const.sub continuous_id).continuousAt).continuousWithinAt)
 have hint_neg : IntervalIntegrable (fun t:ℝ=>(π+t)^(-1-a)) volume (-T) 0 :=
   ContinuousOn.intervalIntegrable_of_Icc (by linarith) (fun t ht=>((Real.continuousAt_rpow_const (π+t) (-1-a) (Or.inl (ne_of_gt (by linarith [ht.1])))).comp
     (continuous_const.add continuous_id).continuousAt).continuousWithinAt)
 have h1 : ∫ t in (0:ℝ)..T,(π - |t|)^(-1-a)=∫ t in (0:ℝ)..T,(π-t)^(-1-a) :=
   intervalIntegral.integral_congr fun t ht=>by rw [uIcc_of_le hT0] at ht; rw [abs_of_nonneg ht.1]
 have h2 : ∫ t in (-T)..0,(π - |t|)^(-1-a)=∫ t in (-T)..0,(π+t)^(-1-a) :=
   intervalIntegral.integral_congr fun t ht=>by rw [uIcc_of_le (by linarith)] at ht; rw [abs_of_nonpos ht.2]; ring_nf
 have h3 : ∫ t in (-T)..0,(π+t)^(-1-a)=∫ t in (0:ℝ)..T,(π-t)^(-1-a):=by
   have h : (∫ x in (0:ℝ)..T,(π+(-x))^(-1-a))=∫ x in (-T)..(-0),(π+x)^(-1-a) :=
     intervalIntegral.integral_comp_neg (fun t:ℝ=>(π+t)^(-1-a))
   rw [neg_zero] at h
   rw [← h]
   exact intervalIntegral.integral_congr fun t _=>by ring_nf
 rename_bvar z→z
 have h4 : ∫ t in (-T)..T,(π - |t|)^(-1-a) =
     (∫ t in (-T)..0,(π - |t|)^(-1-a))+(∫ t in (0:ℝ)..T,(π - |t|)^(-1-a)) :=
   (intervalIntegral.integral_add_adjacent_intervals
     (hint_neg.congr fun t ht=>by rw [uIoc_of_le (by linarith)] at ht; rw [abs_of_nonpos ht.2]; ring_nf)
     (hint_pos.congr fun t ht=>by rw [uIoc_of_le hT0] at ht; rw [abs_of_nonneg ht.1.le])).symm
 rw [h4,h1,h2,h3,← two_mul]
 have h5 : ∫ t in (0:ℝ)..T,(π-t)^(-1-a)=((π-T)^(-a)-π^(-a))/a:=by
   let F:ℝ→ℝ:=fun t=>(π-t)^(-a)/a
   have h6 : ∀ t∈uIcc (0:ℝ) T,HasDerivAt F ((π-t)^(-1-a)) t:=fun t ht=>by
     rw [uIcc_of_le hT0] at ht
     have hpos : 0 < π-t:=by linarith [ht.2]
     refine (((Real.hasDerivAt_rpow_const (p:=-a) (Or.inl hpos.ne')).comp t
       ((hasDerivAt_const t π).sub (hasDerivAt_id t))).div_const a).congr_deriv ?_
     rw [show -a-1=-1-a by ring]; field_simp [ha.ne']; ring
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h6 hint_pos]
   dsimp [F]; rw [sub_zero,sub_div]
 rw [h5]
 have h7 : ((π-T)^(-a)-π^(-a))/a≤(π-T)^(-a)/a :=
   div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg Real.pi_pos.le (-a)]) ha.le
 rw [mul_div_assoc]; linarith
set_option maxHeartbeats 6400000 in
private lemma D107 {n:ℕ} (hn : 3≤n) {M_Q M_μ:ℝ}
   (hMQ_nn : 0≤M_Q) (hMμ_nn : 0≤M_μ) :
   ∃ (Λ_min C_out:ℝ),4≤Λ_min∧0 < C_out ∧
     ∀ {Q p:ℂ[X]} {R δ:ℝ},
       Q.Monic→Q.natDegree=n→Q.coeff 0=0→Q.coeff (n-1)=0 →
       1/2≤R→R≤2→0 < δ →
       (∑ j∈range (n-1),‖Q.coeff j‖≤M_Q) →
       |R-1|≤M_μ*δ^n →
       (∀ z:ℂ,p.eval z=-(R:ℂ)+(δ:ℂ)^n*Q.eval (z/(δ:ℂ))) →
       ∀ Λ:ℝ,Λ_min≤Λ→(Λ*δ)^n≤1/4 →
         (μH[1] : Measure ℂ) (lemniscate p \ closedBall 0 (Λ*δ)) ≤
           (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)) +
             ofReal ((C_out/Λ)*δ):=by
 let h4:ℝ:=M_Q+M_μ+1
 let r_η:ℝ:=min (1/4) (1/(8*(n:ℝ)*(2:ℝ)^n))
 have hrη_pos : 0 < r_η:=by positivity
 have hrη_le : r_η≤1/4:=min_le_left _ _
 have hrη_n : r_η≤1/(8*(n:ℝ)*(2:ℝ)^n):=min_le_right _ _
 let h5:ℝ:=8*(M_Q+1)/(n:ℝ)
 rename_bvar z→z
 let h6:ℝ:=(n:ℝ)*(n-1:ℝ)*(2:ℝ)^(n-2)*h5^2 +
   (n:ℝ)*M_Q*(2:ℝ)^(n-2)*h5+1
 let h7:ℝ:=h6
 let h8:ℝ:=h6+h7+1
 let C_D:ℝ:=(n:ℝ)*M_Q+1
 let h9:ℝ:=4*h8+2*C_D^2+1
 let C_L:ℝ:=5*h9+4*C_D^2+1
 rename_bvar z→z
 let h10:ℝ:=2*M_μ*π^2+1
 let h11:ℝ:=8*(n:ℝ)*C_L*π^(1+3/(n:ℝ))/(3/(n:ℝ))*(4/3:ℝ)^(3/(n:ℝ))
 let Λ_min:ℝ:=max 16 (max (4*h4+4) (max (64*(M_Q+1)+4)
   (max (64*(n:ℝ)*(2:ℝ)^n*(M_Q+1)+4)
     (max (64*h5+4) (max (64*C_D+4) (max (64*h9+4) (64*M_μ+4)))))))
 let C_out:ℝ:=8*h4+h11+h10+64
 have hn1r : (0:ℝ)≤(n:ℝ)-1:=by have h3 : (3:ℝ)≤n:=(by exact_mod_cast hn); linarith
 have hh5 : 0≤h5:=show 0≤8*(M_Q+1)/(n:ℝ) by positivity
 rename_bvar z→z
 have hh6 : 0≤h6:=show 0≤(n:ℝ)*(n-1:ℝ)*(2:ℝ)^(n-2)*h5^2+(n:ℝ)*M_Q*(2:ℝ)^(n-2)*h5+1 from
   add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hn1r) (by positivity)) (sq_nonneg h5))
     (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hMQ_nn) (by positivity)) hh5)) zero_le_one
 have hh8 : 0≤h8:=show 0≤h6+h6+1 by linarith
 have hCD : 0≤C_D:=show 0≤(n:ℝ)*M_Q+1 by positivity
 have hh9 : 0≤h9:=show 0≤4*h8+2*C_D^2+1 by positivity
 have hCL : 0≤C_L:=show 0≤5*h9+4*C_D^2+1 by positivity
 have hh11 : 0≤h11:=show 0≤8*(n:ℝ)*C_L*π^(1+3/(n:ℝ))/(3/(n:ℝ))*(4/3:ℝ)^(3/(n:ℝ)) by positivity
 rename_bvar z→z
 have hCout : 0 < C_out:=show 0 < 8*(M_Q+M_μ+1)+h11+(2*M_μ*π^2+1)+64 by positivity
 have hΛmin_ge : 4≤Λ_min:=le_trans (by norm_num) (le_max_left 16 _)
 refine ⟨Λ_min,C_out,hΛmin_ge,hCout,
   fun {Q p} {R δ} hQm hQd hQ0 hQn1 hR_lo hR_hi hδ hMQ hR_diff hp_eq Λ hΛ hΛδ=>?_⟩
 have hΛ_ge16 : 16≤Λ:=le_trans (le_max_left _ _) hΛ
 have hΛ_cut : 4*h4+4≤Λ:=le_trans (le_max_of_le_right (le_max_left _ _)) hΛ
 have hΛ_MQ : 64*(M_Q+1)+4≤Λ:=le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hΛ
 have hΛ_nMQ : 64*(n:ℝ)*(2:ℝ)^n*(M_Q+1)+4≤Λ :=
   le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hΛ
 rename_bvar z→z
 have hΛ_eta : 64*h5+4≤Λ :=
   le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))) hΛ
 have hΛ_CD : 64*C_D+4≤Λ :=
   le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))) hΛ
 have hΛ_CE3 : 64*h9+4≤Λ :=
   le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))) hΛ
 have hΛ_Mμ : 64*M_μ+4≤Λ :=
   le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))) hΛ
 have hΛ_pos : 0 < Λ:=by linarith
 have hΛδ_pos : 0 < Λ*δ:=by positivity
 rename_bvar z→z
 have hΛδ_lt1 : Λ*δ < 1:=by
   by_contra hge; rw [not_lt] at hge
   have : 1≤(Λ*δ)^n:=one_le_pow₀ hge
   linarith
 have h12 : ∀ (f:ℕ→ℂ) (B:ℝ),0≤B →
     (∀ j∈range (n-1),‖f j‖≤B) →
     ‖∑ j∈range (n-1),Q.coeff j*f j‖≤M_Q*B:=fun f B hB hf=>by
   refine (norm_sum_le _ _).trans ?_
   calc ∑ j∈range (n-1),‖Q.coeff j*f j‖
       ≤ ∑ j∈range (n-1),‖Q.coeff j‖*B:=Finset.sum_le_sum fun j hj=>by
         rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf j hj) (norm_nonneg _)
     _=(∑ j∈range (n-1),‖Q.coeff j‖)*B:=(Finset.sum_mul _ _ _).symm
     _≤M_Q*B:=mul_le_mul_of_nonneg_right hMQ hB
 have h1η_sub_bd : ∀ η_v∈closedBall (0:ℂ) r_η,∀ k≤n,
     ‖(1+η_v)^k-1‖≤(k:ℝ)*(2:ℝ)^(n-2)*‖η_v‖:=fun η_v hηv k hk=>by
   have hηn : ‖η_v‖≤1/4:=(D11.mp hηv).trans hrη_le
   have h13 : max ‖1+η_v‖ ‖(1:ℂ)‖≤2 :=
     max_le ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (by norm_num)
   have hp:=D72 (1+η_v) 1 k
   rw [one_pow,add_sub_cancel_left] at hp
   have h13' : max ‖1+η_v‖ ‖(1:ℂ)‖≤5/4 :=
     max_le ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (by rw [norm_one]; norm_num)
   have h54 : (5/4:ℝ)^(n-1)≤2^(n-2):=by
     have e1 : (5/4:ℝ)^(n-1)=(5/4)^(n-2)*(5/4):=by rw [← pow_succ]; congr 1; omega
     have e2 : (2:ℝ)^(n-2)=(5/4)^(n-2)*(8/5)^(n-2):=by rw [← mul_pow]; norm_num
     have e3 : (5/4:ℝ)≤(8/5)^(n-2) :=
       le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1:ℝ)≤8/5) (by omega))
     rw [e1,e2]; exact mul_le_mul_of_nonneg_left e3 (by positivity)
   have h14 : (max ‖1+η_v‖ ‖(1:ℂ)‖)^(k-1)≤(2:ℝ)^(n-2) :=
     ((pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) h13' _).trans
       (pow_le_pow_right₀ (by norm_num) (by omega : k-1≤n-1))).trans h54
   exact hp.trans (by gcongr)
 have h15 : ∀ z:ℂ,p.eval z =
     -(R:ℂ)+z^n+∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j:=fun z=>by
   rw [hp_eq z]
   have h16 : Q.eval (z/(δ:ℂ)) =
       (z/(δ:ℂ))^n+∑ j∈range (n-1),Q.coeff j*(z/(δ:ℂ))^j:=by
     rw [Polynomial.eval_eq_sum_range' (hQd ▸ Nat.lt_succ_self n),
       Finset.sum_range_succ,← hQd,hQm.coeff_natDegree,one_mul,hQd,
       show n=(n-1)+1 by omega,Finset.sum_range_succ,hQn1,zero_mul,add_zero,add_comm]
     simp only [Nat.sub_add_cancel (by omega : 1≤n)]
   rw [h16,mul_add,Finset.mul_sum]
   have hδc : (δ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hδ.ne'
   have h17 : (δ:ℂ)^n*(z/(δ:ℂ))^n=z^n:=by rw [div_pow]; field_simp [hδc]
   rw [h17,show ∑ j∈range (n-1),(δ:ℂ)^n*(Q.coeff j*(z/(δ:ℂ))^j) =
       ∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j from
     Finset.sum_congr rfl fun j hj=>by
       have:=Finset.mem_range.mp hj
       rw [div_pow,show n=(n-j)+j by omega,pow_add]; field_simp [hδc] <;> (try rw [Nat.add_sub_cancel]) <;> ring]; ring
 have h18 : p=C (-(R:ℂ))+X^n +
     ∑ j∈range (n-1),C (Q.coeff j*(δ:ℂ)^(n-j))*X^j:=by
   apply Polynomial.funext; intro z; rw [h15 z]
   simp [eval_add,eval_finsetSum,eval_mul,eval_C,
     eval_pow,eval_X]
 have h19 : p.natDegree≤n:=by
   rw [h18]
   refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
     (max_le (by simp) (Polynomial.natDegree_X_pow_le n))) ((natDegree_sum_le _ _).trans ?_))
   rw [Finset.fold_max_le]
   exact ⟨by omega,fun j hj=>(natDegree_C_mul_X_pow_le _ j).trans
     (by have:=Finset.mem_range.mp hj; omega)⟩
 rename_bvar z→z
 have h20 : ∀ z:ℂ,p.derivative.eval z =
     (n:ℂ)*z^(n-1) +
       ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(δ:ℂ)^(n-j)*z^(j-1):=fun z=>by
   conv_lhs=>rw [h18,Polynomial.derivative_add,Polynomial.derivative_add,Polynomial.derivative_C,
     zero_add,derivative_X_pow,Polynomial.derivative_sum]
   simp only [eval_add,eval_mul,eval_C,eval_pow,
     eval_X,eval_finsetSum]
   congr 1; refine Finset.sum_congr rfl fun j _=>?_
   rw [Polynomial.derivative_C_mul,derivative_X_pow]; simp [mul_assoc,mul_left_comm]
 let h21:ℝ:=(1-h4/Λ^2)*(Λ*δ)^n
 have h22 : h4/Λ^2≤1/4 :=
   (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
 have h23 : (3/4)*(Λ*δ)^n≤h21:=by dsimp [h21]; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hΛδ_pos.le n)
 have h24 : 0 < h21:=lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hΛδ_pos n)) h23
 have h25 : h21≤(Λ*δ)^n :=
   mul_le_of_le_one_left (by positivity) (sub_le_self 1 (by positivity))
 rename_bvar z→z
 let T_0:ℝ:=π-2*arcsin ((Λ*δ)^n/2)
 let T_cut:ℝ:=π-2*arcsin (h21/2)
 have hT0_pos : 0 < T_0:=by
   have has : arcsin ((Λ*δ)^n/2)≤π/6:=by
     have h26 : arcsin (1/2)=π/6:=by
       rw [show (1/2:ℝ)=sin (π/6) by rw [Real.sin_pi_div_six],
         Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
     rw [← h26]; exact Real.arcsin_le_arcsin (by linarith)
   dsimp [T_0]; linarith [Real.pi_pos]
 have hT0_le_Tcut : T_0≤T_cut:=by
   dsimp [T_0,T_cut]; linarith [Real.arcsin_le_arcsin (show h21/2≤(Λ*δ)^n/2 by linarith)]
 have hTcut_lt_pi : T_cut < π:=by
   have has : 0 < arcsin (h21/2):=Real.arcsin_pos.mpr (by positivity)
   dsimp [T_cut]; linarith
 have hTcut_pos : 0 < T_cut:=hT0_pos.trans_le hT0_le_Tcut
 rename_bvar z→z
 let ei:ℝ→ℂ:=fun t=>exp ((t:ℂ)*I)
 let w₀:ℝ→ℂ:=fun t=>(R:ℂ)+ei t
 have h27 : ∀ t:ℝ,|t|≤π→‖(1:ℂ)+ei t‖=2*sin ((π - |t|)/2):=fun t ht=>by
   dsimp [ei]
   rw [D22 (abs_le.mp ht),← Real.cos_abs (t/2),abs_div,abs_two,
     show |t| / 2=π/2-(π - |t|)/2 by ring,Real.cos_pi_div_two_sub]
 have h28 : ∀ t:ℝ,|t|≤T_cut→h21≤‖(1:ℂ)+ei t‖:=fun t ht=>by
   rw [h27 t (ht.trans hTcut_lt_pi.le)]
   have h29:=Real.strictMonoOn_sin.monotoneOn
     (show (π-T_cut)/2∈Icc (-(π/2)) (π/2) from ⟨by linarith [hTcut_lt_pi],by linarith [hTcut_pos]⟩)
     (show (π - |t|)/2∈Icc (-(π/2)) (π/2) from ⟨by linarith [hTcut_lt_pi],by linarith [abs_nonneg t]⟩)
     (by linarith)
   have h30 : sin ((π-T_cut)/2)=h21/2:=by
     dsimp [T_cut]
     rw [show (π-(π-2*arcsin (h21/2)))/2=arcsin (h21/2) by ring,
       Real.sin_arcsin (by linarith) (by linarith)]
   linarith
 have h31 : ∀ t:ℝ,‖w₀ t-((1:ℂ)+ei t)‖≤M_μ*δ^n:=fun t=>by
   dsimp [w₀]
   rw [show (R:ℂ)+ei t-((1:ℂ)+ei t)=((R-1:ℝ):ℂ) by push_cast; ring,
     Complex.norm_real,Real.norm_eq_abs]; exact hR_diff
 have hMμ_14 : M_μ*δ^n≤(1/4)*(Λ*δ)^n:=by
   have : M_μ≤(1/4)*Λ^n:=by
     have h1 : 4*M_μ≤Λ:=by linarith
     have h2 : Λ≤Λ^n:=le_self_pow₀ (by linarith) (by omega); linarith
   rw [mul_pow]; exact (mul_le_mul_of_nonneg_right this (pow_nonneg hδ.le n)).trans_eq (mul_assoc _ _ _)
 rename_bvar z→z
 have h32 : ∀ t:ℝ,|t|≤T_cut→(1/2)*(Λ*δ)^n≤‖w₀ t‖:=fun t ht=>by
   have h1:=h28 t ht
   have h33:=norm_sub_norm_le ((1:ℂ)+ei t) (w₀ t)
   rw [norm_sub_rev] at h33
   linarith [h31 t]
 have h34 : ∀ z:ℂ,Λ*δ≤‖z‖ →
     ‖∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j‖≤(M_Q/Λ^2)*‖z‖^n:=fun z h155=>by
   have hzn_pos : 0 < ‖z‖:=by linarith
   have h35 : ∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j =
       ∑ j∈range (n-1),Q.coeff j*((δ:ℂ)^(n-j)*z^j) :=
     Finset.sum_congr rfl fun _ _=>by ring
   rw [h35]
   have h36 : ∀ j∈range (n-1),‖(δ:ℂ)^(n-j)*z^j‖≤(1/Λ^2)*‖z‖^n:=fun j hj=>by
     have:=Finset.mem_range.mp hj
     rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg hδ.le]
     have hδz : δ/‖z‖≤1/Λ:=(div_le_div_iff₀ hzn_pos hΛ_pos).mpr (by linarith)
     have h37 : (δ/‖z‖)^(n-j)≤(1/Λ)^2 :=
       (pow_le_pow_left₀ (by positivity) hδz _).trans
         (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hΛ_pos]; linarith) (by omega : 2≤n-j))
     rw [show δ^(n-j)*‖z‖^j=(δ/‖z‖)^(n-j)*‖z‖^n by
       rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hzn_pos.ne'),mul_assoc,← pow_add]; congr 2; omega]
     calc (δ/‖z‖)^(n-j)*‖z‖^n≤(1/Λ)^2*‖z‖^n:=by gcongr
       _=(1/Λ^2)*‖z‖^n:=by ring
   exact (h12 _ ((1/Λ^2)*‖z‖^n) (by positivity) h36).trans_eq (by ring)
 have h38 : M_Q/Λ^2≤1/4 :=
   (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by have:=le_self_pow₀ (by linarith : 1≤Λ) two_ne_zero; nlinarith)
 have h39 : ∀ z:ℂ,p.eval z∈Metric.sphere (0:ℂ) 1→Λ*δ≤‖z‖ →
     ∃ t∈Ioo (-T_cut) T_cut,p.eval z=ei t:=fun z hzp h155=>by
   rw [Metric.mem_sphere,dist_zero_right] at hzp
   have h40:=h34 z h155
   have h41 : (1-M_Q/Λ^2)*(Λ*δ)^n≤‖(R:ℂ)+p.eval z‖:=by
     have heq : (R:ℂ)+p.eval z=z^n+∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j:=by
       rw [h15 z]; ring
     rw [heq]
     have h33:=norm_sub_norm_le (z^n) (-∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j)
     rw [sub_neg_eq_add,norm_neg,norm_pow] at h33
     have h43 : (1-M_Q/Λ^2)*(Λ*δ)^n≤(1-M_Q/Λ^2)*‖z‖^n :=
       mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛδ_pos.le h155 n) (by linarith)
     first | linarith | nlinarith
   have h44 : p.eval z≠-1:=fun hneg=>by
     rw [hneg,show (R:ℂ)+(-1:ℂ)=((R-1:ℝ):ℂ) by push_cast; ring,Complex.norm_real,
       Real.norm_eq_abs] at h41
     have hMμ_lt : M_μ*δ^n < (1-M_Q/Λ^2)*(Λ*δ)^n:=by
       have hMμ_lt' : M_μ < (3/4)*Λ^n:=by
         have:=le_self_pow₀ (by linarith : 1≤Λ) (by omega : n≠0); first | linarith | nlinarith
       rw [mul_pow,← mul_assoc]; exact mul_lt_mul_of_pos_right (hMμ_lt'.trans_le (by gcongr; linarith)) (pow_pos hδ n)
     linarith [hR_diff]
   let t:=(p.eval z).arg
   have hpt : p.eval z=ei t:=by
     have h46:=Complex.norm_mul_exp_arg_mul_I (p.eval z)
     rw [hzp,Complex.ofReal_one,one_mul] at h46; exact h46.symm
   have h47 : t∈Ioo (-π) π:=⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) fun h =>
     h44 (by rw [hpt]; dsimp [ei]; rw [h,Complex.exp_pi_mul_I])⟩
   refine ⟨t,?_,hpt⟩
   rename_bvar z→z
   have h48 : ‖w₀ t‖≤M_μ*δ^n+2*sin ((π - |t|)/2):=by
     have h33:=norm_add_le ((R-1:ℝ):ℂ) ((1:ℂ)+ei t)
     rw [show ((R-1:ℝ):ℂ)+((1:ℂ)+ei t)=w₀ t by dsimp [w₀]; push_cast; ring,
       Complex.norm_real,Real.norm_eq_abs,h27 t (abs_le.mpr ⟨h47.1.le,h47.2.le⟩)] at h33
     linarith [hR_diff]
   rw [hpt] at h41
   have hMμ_le : M_μ*δ^n≤(M_μ/Λ^2)*(Λ*δ)^n:=by
     have hΛ_pow : Λ^2≤Λ^n:=pow_le_pow_right₀ (by linarith) (by omega : 2≤n)
     rw [show δ^n=(1/Λ^n)*(Λ*δ)^n by rw [mul_pow]; field_simp [hΛ_pos.ne']]
     have : 1/Λ^n≤1/Λ^2:=div_le_div_of_nonneg_left zero_le_one (by positivity) hΛ_pow
     have h0:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hMμ_nn) (pow_nonneg hΛδ_pos.le n)
     refine le_trans (le_of_eq ?_) (h0.trans_eq ?_) <;> ring
   have h30 : sin ((π-T_cut)/2)=h21/2:=by
     dsimp [T_cut]
     rw [show (π-(π-2*arcsin (h21/2)))/2=arcsin (h21/2) by ring,
       Real.sin_arcsin (by linarith) (by linarith)]
   have h49 : h21 < (1-M_Q/Λ^2)*(Λ*δ)^n-M_μ*δ^n:=by
     dsimp [h21,h4]
     have h1 : (1-(M_Q+M_μ+1)/Λ^2)*(Λ*δ)^n < (1-(M_Q+M_μ)/Λ^2)*(Λ*δ)^n :=
       mul_lt_mul_of_pos_right (by
         have h1L : 0 < 1/Λ^2:=by positivity
         have e1 : (M_Q+M_μ+1)/Λ^2=(M_Q+M_μ)/Λ^2+1/Λ^2:=by ring
         linarith) (pow_pos hΛδ_pos n)
     linarith [show (1-(M_Q+M_μ)/Λ^2)*(Λ*δ)^n =
       (1-M_Q/Λ^2)*(Λ*δ)^n-(M_μ/Λ^2)*(Λ*δ)^n by ring]
   have h51 : (π-T_cut)/2 < (π - |t|)/2 :=
     Real.strictMonoOn_sin.lt_iff_lt
       (⟨by linarith [hTcut_lt_pi],by linarith [hTcut_pos]⟩)
       (⟨by linarith [abs_lt.mpr ⟨h47.1,h47.2⟩],by linarith [abs_nonneg t]⟩) |>.mp (by dsimp [w₀] at h48; linarith)
   exact abs_lt.mp (by linarith)
 have h52 : ∀ t∈Ioo (-π) π,w₀ t∈Complex.slitPlane:=fun t ht=>by
   rw [Complex.mem_slitPlane_iff]
   by_cases ht0 : t=0
   · left; subst ht0; simp [w₀,ei]; linarith
   · right; dsimp [w₀,ei]
     simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.exp_mul_I,← Complex.ofReal_cos,
       ← Complex.ofReal_sin,Complex.mul_im,Complex.I_re,Complex.I_im,mul_one,Complex.ofReal_re,mul_zero]
     suffices hs : Real.sin t≠0 by simpa using hs
     exact Real.sin_ne_zero_iff.mpr fun k hk=>by
       rcases le_or_gt k 0 with hk0 | hk1
       · rcases eq_or_lt_of_le (by exact_mod_cast hk0 : (k:ℝ)≤0) with h0 | hneg
         · have : k=0:=by exact_mod_cast h0
           subst this; simp at hk; exact ht0 hk.symm
         · have : (k:ℝ)≤-1:=by have hk' : k < 0:=(by exact_mod_cast hneg); exact_mod_cast (by omega : k≤-1)
           linarith [ht.1,mul_le_mul_of_nonneg_right this Real.pi_pos.le]
       · have : (1:ℝ)≤k:=by exact_mod_cast hk1
         linarith [ht.2,mul_le_mul_of_nonneg_right this Real.pi_pos.le]
 let ω_m:Fin n→ℂ:=fun m=>exp (((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I)
 rename_bvar z→z
 have hωm_norm : ∀ m,‖ω_m m‖=1:=fun m=>Complex.norm_exp_ofReal_mul_I _
 have hωm_pow : ∀ m,(ω_m m)^n=1:=fun m=>by
   dsimp [ω_m]; rw [← Complex.exp_nat_mul]
   rw [show (n:ℂ)*(((2*π*(m.1:ℝ)/(n:ℝ):ℝ):ℂ)*I) =
     (m.1:ℂ)*(2*π*I) by
     push_cast; have hn0 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega); field_simp [hn0] <;> ring,
     Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
 let z₀:Fin n→ℝ→ℂ:=fun m t=>ω_m m*(w₀ t)^((n:ℂ)⁻¹)
 have h55 : ∀ m t,(z₀ m t)^n=w₀ t:=fun m t=>by
   dsimp [z₀]; rw [mul_pow,hωm_pow m,one_mul,Complex.cpow_nat_inv_pow _ (by omega : n≠0)]
 have h56 : ∀ m t,‖z₀ m t‖=‖w₀ t‖^(1/(n:ℝ)):=fun m t=>by
   dsimp [z₀]; rw [norm_mul,hωm_norm m,one_mul]
   exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) (by omega : n≠0)).mp (by
     rw [← norm_pow,Complex.cpow_nat_inv_pow _ (by omega : n≠0),← Real.rpow_natCast,
       ← Real.rpow_mul (norm_nonneg _),one_div_mul_cancel (by positivity),Real.rpow_one])
 have h57 : ∀ m,ContinuousOn (z₀ m) (Icc (-T_cut) T_cut):=fun m t ht=>by
   have h47 : t∈Ioo (-π) π:=⟨by linarith [ht.1,hTcut_lt_pi],by linarith [ht.2,hTcut_lt_pi]⟩
   have hcp : ContinuousAt (fun w:ℂ=>w^((n:ℂ)⁻¹)) (w₀ t) :=
     Complex.continuousAt_cpow_const_of_re_pos
       ((Complex.mem_slitPlane_iff.mp (h52 t h47)).elim (fun h=>Or.inl h.le) Or.inr) (by simp; positivity)
   exact (continuousAt_const.mul (hcp.comp (by dsimp [w₀,ei]; fun_prop : Continuous w₀).continuousAt)).continuousWithinAt
 rename_bvar z→z
 have h58 : ∀ m,∀ t∈Icc (-T_cut) T_cut,2^(-(1/(n:ℝ)))*(Λ*δ)≤‖z₀ m t‖:=fun m t ht=>by
   rw [h56 m t]
   calc 2^(-(1/(n:ℝ)))*(Λ*δ)
       = ((1/2:ℝ)*(Λ*δ)^n)^(1/(n:ℝ)):=by
         rw [Real.mul_rpow (by norm_num) (pow_nonneg hΛδ_pos.le n),← Real.rpow_natCast (Λ*δ) n,← Real.rpow_mul hΛδ_pos.le,
           mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega) : (n:ℝ)≠0),Real.rpow_one,show (1/2:ℝ)=2⁻¹ by norm_num,
           Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num)]
     _≤‖w₀ t‖^(1/(n:ℝ)):=Real.rpow_le_rpow (by positivity) (h32 t (abs_le.mpr ht)) (by positivity)
 have hδz₀_bd : ∀ m,∀ t∈Icc (-T_cut) T_cut,δ/‖z₀ m t‖≤2/Λ:=fun m t ht=>by
   have h1 : δ/‖z₀ m t‖≤δ/(2^(-(1/(n:ℝ)))*(Λ*δ)) :=
     div_le_div_of_nonneg_left hδ.le (by positivity) (h58 m t ht)
   have h2 : δ/(2^(-(1/(n:ℝ)))*(Λ*δ))=2^(1/(n:ℝ))/Λ:=by
     rw [Real.rpow_neg (by norm_num)]; field_simp [hδ.ne',hΛ_pos.ne']
   have h59 : (2:ℝ)^(1/(n:ℝ))≤2 :=
     (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1≤n)) (by positivity))).trans (by simp)
   exact (h1.trans_eq h2).trans (div_le_div_of_nonneg_right h59 hΛ_pos.le)
 let h60:Fin n→ℝ→ℂ:=fun m t=>(δ:ℂ)/z₀ m t
 have h61 : ∀ m,∀ t∈Icc (-T_cut) T_cut,‖h60 m t‖=δ/‖z₀ m t‖∧‖h60 m t‖≤2/Λ∧‖h60 m t‖≤1:=fun m t ht=>by
   have h62 : ‖h60 m t‖=δ/‖z₀ m t‖:=by
     dsimp [h60]; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hδ.le]
   have hbd:=hδz₀_bd m t ht
   exact ⟨h62,h62 ▸ hbd,h62 ▸ hbd.trans (by rw [div_le_one hΛ_pos]; linarith)⟩
 let Φ:Fin n→ℝ→ℂ→ℂ:=fun m t η =>
   -(1/(n:ℂ))*((1+η)^n-1-(n:ℂ)*η) -
   (1/(n:ℂ)) * ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η)^j
 have h63 : ∀ m,∀ t∈Icc (-T_cut) T_cut,z₀ m t≠0:=fun m t ht h0=>by
   have:=h58 m t ht; rw [h0,norm_zero] at this
   linarith [show 0 < 2^(-(1/(n:ℝ)))*(Λ*δ) by positivity]
 rename_bvar z→z
 have hΦ_fix : ∀ m t η,t∈Icc (-T_cut) T_cut →
     (Function.IsFixedPt (Φ m t) η↔p.eval (z₀ m t*(1+η))=ei t):=fun m t η ht=>by
   have h64:=h63 m t ht
   have h65 : (z₀ m t)^n≠0:=pow_ne_zero n h64
   have h66 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   dsimp [Function.IsFixedPt,Φ]; rw [h15 (z₀ m t*(1+η))]
   have h67 : -(R:ℂ)+(z₀ m t*(1+η))^n=ei t+(z₀ m t)^n*((1+η)^n-1):=by
     rw [mul_pow,h55 m t]; dsimp [w₀]; ring
   have h35 : ∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*(z₀ m t*(1+η))^j =
       (z₀ m t)^n * ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η)^j:=by
     rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj=>?_
     have:=Finset.mem_range.mp hj; dsimp [h60]
     have hzn' : (z₀ m t)^n=(z₀ m t)^(n-j)*(z₀ m t)^j:=by rw [← pow_add]; congr 1; omega
     have hz' : (z₀ m t)^(n-j)≠0:=pow_ne_zero _ h64
     rw [mul_pow,div_pow,hzn',div_eq_mul_inv]
     first
       | linear_combination (-(Q.coeff j*(δ:ℂ)^(n-j)*(z₀ m t)^j*(1+η)^j))*(mul_inv_cancel₀ hz')
       | (field_simp [h64] <;> ring)
   rw [h67,h35,add_assoc]
   have h66' : (n:ℂ)*(1/(n:ℂ))=1:=mul_one_div_cancel h66
   constructor
   · intro hfix
     have h68 : ((1+η)^n-1) +
         ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η)^j=0:=by
       linear_combination (-(n:ℂ))*hfix-(((1+η)^n-1-(n:ℂ)*η) + ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η)^j)*h66'
     rw [← mul_add,h68,mul_zero,add_zero]
   · intro hev
     have h70 : (z₀ m t)^n*(((1+η)^n-1) +
         ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η)^j)=0:=by
       linear_combination hev
     have h68:=(mul_eq_zero.mp h70).resolve_left h65
     linear_combination (-(1/(n:ℂ)))*h68 + η*h66'
 let h71:Set ℂ:=closedBall 0 r_η
 have h72 : IsComplete h71:=Metric.isClosed_closedBall.isComplete
 have hΦ_0 : ∀ m,∀ t∈Icc (-T_cut) T_cut,
     ‖Φ m t 0‖≤(M_Q/(n:ℝ))*(δ/‖z₀ m t‖)^2∧‖Φ m t 0‖≤ r_η/2:=fun m t ht=>by
   obtain ⟨hgn,hbd2,hbd1⟩:=h61 m t ht
   dsimp [Φ]
   simp only [add_zero,mul_zero,sub_zero,sub_self,one_pow,zero_sub,mul_one,norm_neg,norm_mul,
     norm_div,norm_one,Complex.norm_natCast]
   have h73:=h12 (fun j=>(h60 m t)^(n-j)) ((δ/‖z₀ m t‖)^2) (by positivity) fun j hj=>by
     have:=Finset.mem_range.mp hj
     rw [norm_pow,hgn]; exact pow_le_pow_of_le_one (by positivity) (hgn.symm.le.trans hbd1) (by omega)
   have h74 : (1/(n:ℝ))*‖∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)‖ ≤
       (M_Q/(n:ℝ))*(δ/‖z₀ m t‖)^2:=by
     calc _≤(1/(n:ℝ))*(M_Q*(δ/‖z₀ m t‖)^2):=by gcongr
       _=(M_Q/(n:ℝ))*(δ/‖z₀ m t‖)^2:=by ring
   have hΛ2 : 64*(n:ℝ)*(2:ℝ)^n*(M_Q+1)≤Λ^2:=by
     have:=le_self_pow₀ (by linarith : 1≤Λ) two_ne_zero; linarith [hΛ_nMQ]
   have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
   have h76 : (1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
   rename_bvar z→z
   have hb1 : (M_Q/(n:ℝ))*(4/Λ^2)≤1/8:=by
     rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
     have hA : (1:ℝ)≤(n:ℝ)*(2:ℝ)^n:=by have:=mul_le_mul hn1 h76 zero_le_one (by linarith); linarith
     have hB : 1*(M_Q+1)≤(n:ℝ)*(2:ℝ)^n*(M_Q+1):=mul_le_mul_of_nonneg_right hA (by linarith)
     have : 32*(M_Q+1)≤Λ^2:=by first | linarith | nlinarith
     first | linarith [mul_le_mul_of_nonneg_right hn1 (sq_nonneg Λ)] | nlinarith
   have hb2 : (M_Q/(n:ℝ))*(4/Λ^2)≤(1/(8*(n:ℝ)*(2:ℝ)^n))/2:=by
     rw [div_mul_div_comm,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
     first | linarith [mul_le_mul_of_nonneg_right hn1 (sq_nonneg Λ),(by positivity : (0:ℝ)≤(n:ℝ)*(2:ℝ)^n)] | nlinarith
   have h79 : (M_Q/(n:ℝ))*(δ/‖z₀ m t‖)^2≤ r_η/2 :=
     (mul_le_mul_of_nonneg_left (by
       calc (δ/‖z₀ m t‖)^2≤(2/Λ)^2:=pow_le_pow_left₀ (by positivity) (hδz₀_bd m t ht) 2
         _=4/Λ^2:=by ring) (by positivity)).trans
       ((le_min hb1 hb2).trans_eq (by dsimp [r_η]; rw [← min_div_div_right (by norm_num : (0:ℝ)≤2)]; congr 1; norm_num))
   exact ⟨h74,h74.trans h79⟩
 have hΦ_lip : ∀ m,∀ t∈Icc (-T_cut) T_cut,∀ η₁∈h71,∀ η₂∈h71,
     ‖Φ m t η₁-Φ m t η₂‖≤(1/2)*‖η₁-η₂‖:=fun m t ht η₁ h1 η₂ h2=>by
   obtain ⟨hgn,hbd2,hbd1⟩:=h61 m t ht
   let f1:ℂ→ℂ:=fun η=>-(1/(n:ℂ))*((1+η)^n-1-(n:ℂ)*η)
   let f2:ℂ→ℂ:=fun η=>-(1/(n:ℂ)) * ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η)^j
   have h80 : ‖f1 η₁-f1 η₂‖≤(1/4)*‖η₁-η₂‖:=by
     have hmvt:=(convex_closedBall (0:ℂ) r_η).norm_image_sub_le_of_norm_hasDerivWithin_le
       (f:=f1) (f':=fun η=>-((1+η)^(n-1)-1)) (C:=1/4)
       (fun η _=>by
         have hn0 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
         refine ((((hasDerivAt_id η).const_add 1).pow n |>.sub_const 1 |>.sub
           ((hasDerivAt_id η).const_mul (n:ℂ))).const_mul (-(1/(n:ℂ)))).hasDerivWithinAt.congr_deriv ?_
         (try simp only [id])
         field_simp [hn0] <;> ring)
       (fun η hη=>by
         show ‖-((1+η)^(n-1)-1)‖≤1/4
         rw [norm_neg]
         have hηn : ‖η‖≤ r_η:=D11.mp hη
         have h1:=h1η_sub_bd η hη (n-1) (Nat.sub_le n 1)
         have hn1 : ((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
         have h81 : (n:ℝ)*(2:ℝ)^n≠0:=by positivity
         have h14 : (2:ℝ)^(n-2)≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) (by omega)
         calc ‖(1+η)^(n-1)-1‖≤((n-1:ℕ):ℝ)*(2:ℝ)^(n-2)*‖η‖:=h1
           _≤(n:ℝ)*(2:ℝ)^n*r_η:=by gcongr
           _≤(n:ℝ)*(2:ℝ)^n*(1/(8*(n:ℝ)*(2:ℝ)^n)):=by gcongr
           _=1/8:=by field_simp [h81] <;> ring
           _≤1/4:=by norm_num) h2 h1
     exact hmvt.trans_eq (by ring)
   have h82 : ‖f2 η₁-f2 η₂‖≤(1/4)*‖η₁-η₂‖:=by
     have heq : f2 η₁-f2 η₂=-(1/(n:ℂ)) *
         ∑ j∈range (n-1),Q.coeff j*((h60 m t)^(n-j)*((1+η₁)^j-(1+η₂)^j)):=by
       dsimp [f2]; rw [← mul_sub,← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun j _=>by ring
     rw [heq,norm_mul,norm_neg,norm_div,norm_one,Complex.norm_natCast]
     have hη1 : ‖η₁‖≤1/4:=(D11.mp h1).trans hrη_le
     have hη2 : ‖η₂‖≤1/4:=(D11.mp h2).trans hrη_le
     have h13 : max ‖1+η₁‖ ‖1+η₂‖≤2:=max_le ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
       ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
     have hsum:=h12 (fun j=>(h60 m t)^(n-j)*((1+η₁)^j-(1+η₂)^j))
       ((n:ℝ)*(2:ℝ)^(n-2)*(4/Λ^2)*‖η₁-η₂‖) (by positivity) fun j hj=>by
       have:=Finset.mem_range.mp hj; rw [norm_mul,norm_pow,hgn]
       have h83 : (δ/‖z₀ m t‖)^(n-j)≤4/Λ^2:=by
         calc (δ/‖z₀ m t‖)^(n-j)≤(δ/‖z₀ m t‖)^2:=pow_le_pow_of_le_one (by positivity) (hgn.symm.le.trans hbd1) (by omega)
           _≤(2/Λ)^2:=pow_le_pow_left₀ (by positivity) (hδz₀_bd m t ht) 2
           _=4/Λ^2:=by ring
       have hp:=D72 (1+η₁) (1+η₂) j
       rw [show (1+η₁)-(1+η₂)=η₁-η₂ by ring] at hp
       have h84 : (j:ℝ)≤n:=by exact_mod_cast (by omega : j≤n)
       have h85 : (max ‖1+η₁‖ ‖1+η₂‖)^(j-1)≤(2:ℝ)^(n-2) :=
         (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) h13 _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
       have h14 : ‖(1+η₁)^j-(1+η₂)^j‖≤(n:ℝ)*(2:ℝ)^(n-2)*‖η₁-η₂‖ :=
         hp.trans (by gcongr)
       calc (δ/‖z₀ m t‖)^(n-j)*‖(1+η₁)^j-(1+η₂)^j‖
           ≤ (4/Λ^2)*((n:ℝ)*(2:ℝ)^(n-2)*‖η₁-η₂‖):=by gcongr
         _=(n:ℝ)*(2:ℝ)^(n-2)*(4/Λ^2)*‖η₁-η₂‖:=by ring
     have h86 : (1/(n:ℝ))*(M_Q*((n:ℝ)*(2:ℝ)^(n-2)*(4/Λ^2)))≤1/4:=by
       have hΛ2 : 64*(n:ℝ)*(2:ℝ)^n*(M_Q+1)≤Λ^2:=by
         have:=le_self_pow₀ (by linarith : 1≤Λ) two_ne_zero; linarith [hΛ_nMQ]
       have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
       rw [show (1/(n:ℝ))*(M_Q*((n:ℝ)*(2:ℝ)^(n-2)*(4/Λ^2))) =
           (4*M_Q*(2:ℝ)^(n-2))/Λ^2 by field_simp [hn0] <;> ring,
         div_le_div_iff₀ (by positivity) (by norm_num)]
       have h59 : (2:ℝ)^(n-2)≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) (by omega)
       have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
       have h2n : (0:ℝ)≤(2:ℝ)^n:=by positivity
       have e1 : M_Q*(2:ℝ)^(n-2)≤M_Q*(2:ℝ)^n:=mul_le_mul_of_nonneg_left h59 hMQ_nn
       rename_bvar z→z
       have e4 : 1*((2:ℝ)^n*(M_Q+1))≤(n:ℝ)*((2:ℝ)^n*(M_Q+1)):=mul_le_mul_of_nonneg_right hn1 (mul_nonneg h2n (by linarith))
       linarith [mul_nonneg hMQ_nn h2n]
     calc (1/(n:ℝ))*‖∑ j∈range (n-1),_‖
         ≤ (1/(n:ℝ))*(M_Q*((n:ℝ)*(2:ℝ)^(n-2)*(4/Λ^2)*‖η₁-η₂‖)):=by gcongr
       _=((1/(n:ℝ))*(M_Q*((n:ℝ)*(2:ℝ)^(n-2)*(4/Λ^2))))*‖η₁-η₂‖:=by ring
       _≤(1/4)*‖η₁-η₂‖:=by gcongr
   rw [show Φ m t η₁-Φ m t η₂=(f1 η₁-f1 η₂)+(f2 η₁-f2 η₂) by dsimp [Φ,f1,f2]; ring]
   exact (norm_add_le _ _).trans (by linarith [h80,h82])
 have hΦ_maps : ∀ m,∀ t∈Icc (-T_cut) T_cut,MapsTo (Φ m t) h71 h71:=fun m t ht η hη=>by
   rw [mem_closedBall,dist_zero_right]
   have h33 : ‖Φ m t η‖≤‖Φ m t η-Φ m t 0‖+‖Φ m t 0‖:=by
     linarith [norm_sub_norm_le (Φ m t η) (Φ m t 0)]
   have h87:=hΦ_lip m t ht η hη 0 (D11.mpr ((norm_zero (E:=ℂ)).le.trans hrη_pos.le))
   linarith [(hΦ_0 m t ht).2,D11.mp hη,show ‖η-0‖=‖η‖ by simp]
 rename_bvar z→z
 have hΦ_contr : ∀ (m:Fin n) (t:ℝ) (ht : t∈Icc (-T_cut) T_cut),
     ContractingWith (1/2:ℝ≥0) ((hΦ_maps m t ht).restrict (Φ m t) h71 h71):=fun m t ht =>
   ⟨by norm_num,fun η₁ η₂=>by
     rw [edist_dist,edist_dist]
     change ofReal (dist (Φ m t η₁.1) (Φ m t η₂.1))≤((1/2:ℝ≥0):ℝ≥0∞)*ofReal (dist η₁.1 η₂.1)
     rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by norm_num)]
     refine ENNReal.ofReal_le_ofReal ?_
     rw [dist_eq_norm,dist_eq_norm,show ((1/2:ℝ≥0):ℝ)=1/2 by norm_num]
     exact hΦ_lip m t ht η₁.1 η₁.2 η₂.1 η₂.2⟩
 let η:Fin n→ℝ→ℂ:=fun m t =>
   if ht : t∈Icc (-T_cut) T_cut then
     ContractingWith.efixedPoint' (Φ m t) h72 (hΦ_maps m t ht) (hΦ_contr m t ht)
       0 (D11.mpr ((norm_zero (E:=ℂ)).le.trans hrη_pos.le)) (edist_ne_top _ _)
   else 0
 let h88:Fin n→ℝ→ℂ:=fun m t=>z₀ m t*(1+η m t)
 have hη_props : ∀ m,∀ t∈Icc (-T_cut) T_cut,
     η m t∈h71∧p.eval (h88 m t)=ei t∧‖η m t‖≤h5*(δ/‖z₀ m t‖)^2:=fun m t ht=>by
   have hη_eq : η m t=ContractingWith.efixedPoint' (Φ m t) h72 (hΦ_maps m t ht)
       (hΦ_contr m t ht) 0 (D11.mpr ((norm_zero (E:=ℂ)).le.trans hrη_pos.le)) (edist_ne_top _ _):=by first | exact dif_pos ht | simp [η,ht]
   have h89 : η m t∈h71 :=
     (by rw [hη_eq]; exact ContractingWith.efixedPoint_mem' h72 (hΦ_maps m t ht) (hΦ_contr m t ht) _ _)
   have hfix : Function.IsFixedPt (Φ m t) (η m t) :=
     (by rw [hη_eq]; exact ContractingWith.efixedPoint_isFixedPt' h72 (hΦ_maps m t ht) (hΦ_contr m t ht) _ _)
   have hbd : ‖η m t‖≤h5*(δ/‖z₀ m t‖)^2:=by
     have hd:=(hΦ_contr m t ht).dist_le_of_fixedPoint
       ⟨0,D11.mpr ((norm_zero (E:=ℂ)).le.trans hrη_pos.le)⟩ (y:=⟨η m t,h89⟩) (Subtype.ext hfix.eq)
     change dist (0:ℂ) (η m t)≤dist (0:ℂ) (Φ m t 0)/(1-(1/2:ℝ≥0)) at hd
     rw [dist_zero_left,dist_zero_left,show (1-((1/2:ℝ≥0):ℝ))=1/2 by norm_num,
       div_div_eq_mul_div,mul_comm,div_one] at hd
     have h1 : 2*M_Q/(n:ℝ)≤h5:=show 2*M_Q/(n:ℝ)≤8*(M_Q+1)/(n:ℝ) from div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
     calc ‖η m t‖≤‖Φ m t 0‖*2:=hd.trans_eq (mul_comm _ _)
       _≤((M_Q/(n:ℝ))*(δ/‖z₀ m t‖)^2)*2:=mul_le_mul_of_nonneg_right (hΦ_0 m t ht).1 (by norm_num)
       _=(2*M_Q/(n:ℝ))*(δ/‖z₀ m t‖)^2:=by ring
       _≤h5*(δ/‖z₀ m t‖)^2:=mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
   exact ⟨h89,(hΦ_fix m t (η m t) ht).mp hfix,hbd⟩
 have h90 : ∀ m,ContinuousOn (h60 m) (Icc (-T_cut) T_cut):=fun m =>
   continuousOn_const.div (h57 m) (h63 m)
 have h91 : ∀ m,ContinuousOn (h88 m) (Icc (-T_cut) T_cut):=fun m=>by
   refine (h57 m).mul (continuousOn_const.add ?_)
   rw [Metric.continuousOn_iff]
   intro t₀ ht₀ ε hε
   have hK_pos : 0 < 2*(M_Q+1)*(2:ℝ)^n:=by positivity
   obtain ⟨δ_c,hδc_pos,hδc⟩:=(Metric.continuousOn_iff.mp (h90 m)) t₀ ht₀
     (ε/(2*(M_Q+1)*(2:ℝ)^n)) (div_pos hε hK_pos)
   refine ⟨δ_c,hδc_pos,fun t ht hdt=>?_⟩
   have hdiff_Φ : ∀ η_v : h71,
       dist ((hΦ_maps m t ht).restrict (Φ m t) h71 h71 η_v)
         ((hΦ_maps m t₀ ht₀).restrict (Φ m t₀) h71 h71 η_v) ≤
         M_Q*(2:ℝ)^n*dist (h60 m t) (h60 m t₀):=fun ⟨η_v,hηv⟩=>by
     change dist (Φ m t η_v) (Φ m t₀ η_v)≤_
     rw [dist_eq_norm,dist_eq_norm,show Φ m t η_v-Φ m t₀ η_v=-(1/(n:ℂ)) *
         ∑ j∈range (n-1),Q.coeff j*(((h60 m t)^(n-j)-(h60 m t₀)^(n-j))*(1+η_v)^j) by
       dsimp [Φ]
       have hs : (∑ j∈range (n-1),Q.coeff j*(((h60 m t)^(n-j)-(h60 m t₀)^(n-j))*(1+η_v)^j)) =
           (∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η_v)^j) -
             ∑ j∈range (n-1),Q.coeff j*(h60 m t₀)^(n-j)*(1+η_v)^j:=by
         rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _=>by ring
       linear_combination (1/(n:ℂ))*hs]
     rw [norm_mul,norm_neg,norm_div,norm_one,Complex.norm_natCast]
     have h92 : max ‖h60 m t‖ ‖h60 m t₀‖≤1:=max_le (h61 m t ht).2.2 (h61 m t₀ ht₀).2.2
     have h1η_le : ‖1+η_v‖≤2:=(norm_add_le _ _).trans (by
       rw [norm_one]; linarith [(D11.mp hηv).trans hrη_le])
     have hsum:=h12 (fun j=>((h60 m t)^(n-j)-(h60 m t₀)^(n-j))*(1+η_v)^j)
       ((n:ℝ)*(2:ℝ)^n*‖h60 m t-h60 m t₀‖) (by positivity) fun j hj=>by
       have:=Finset.mem_range.mp hj; rw [norm_mul,norm_pow]
       have hp:=D72 (h60 m t) (h60 m t₀) (n-j)
       have hnj : ((n-j:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n j
       have h83 : (max ‖h60 m t‖ ‖h60 m t₀‖)^(n-j-1)≤1:=pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) h92
       have hp_η : ‖1+η_v‖^j≤(2:ℝ)^n :=
         (pow_le_pow_left₀ (norm_nonneg _) h1η_le j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
       calc ‖(h60 m t)^(n-j)-(h60 m t₀)^(n-j)‖*‖1+η_v‖^j
           ≤ (((n-j:ℕ):ℝ)*(max ‖h60 m t‖ ‖h60 m t₀‖)^(n-j-1)*‖h60 m t-h60 m t₀‖)*(2:ℝ)^n:=by gcongr
         _≤(n:ℝ)*1*‖h60 m t-h60 m t₀‖*(2:ℝ)^n:=by gcongr
         _=(n:ℝ)*(2:ℝ)^n*‖h60 m t-h60 m t₀‖:=by ring
     have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     calc (1/(n:ℝ))*‖∑ j∈range (n-1),_‖≤(1/(n:ℝ))*(M_Q*((n:ℝ)*(2:ℝ)^n*‖h60 m t-h60 m t₀‖)):=by gcongr
       _=M_Q*(2:ℝ)^n*‖h60 m t-h60 m t₀‖:=by field_simp [hn0] <;> ring
   have hfx : Function.IsFixedPt ((hΦ_maps m t ht).restrict (Φ m t) h71 h71) ⟨η m t,(hη_props m t ht).1⟩ :=
     Subtype.ext ((hΦ_fix m t (η m t) ht).mpr (hη_props m t ht).2.1)
   have hfy : Function.IsFixedPt ((hΦ_maps m t₀ ht₀).restrict (Φ m t₀) h71 h71) ⟨η m t₀,(hη_props m t₀ ht₀).1⟩ :=
     Subtype.ext ((hΦ_fix m t₀ (η m t₀) ht₀).mpr (hη_props m t₀ ht₀).2.1)
   rename_bvar z→z
   have h94:=(hΦ_contr m t ht).dist_fixedPoint_fixedPoint_of_dist_le'
     ((hΦ_maps m t₀ ht₀).restrict (Φ m t₀) h71 h71) hfx hfy hdiff_Φ
   change dist (η m t) (η m t₀)≤M_Q*(2:ℝ)^n*dist (h60 m t) (h60 m t₀)/(1-((1/2:ℝ≥0):ℝ)) at h94
   rw [show (1-((1/2:ℝ≥0):ℝ))=1/2 by norm_num,div_div_eq_mul_div,div_one] at h94
   have h95:=hδc t ht hdt
   have h96 : 2*M_Q*(2:ℝ)^n*dist (h60 m t) (h60 m t₀) <
       2*(M_Q+1)*(2:ℝ)^n*(ε/(2*(M_Q+1)*(2:ℝ)^n)):=by
     have h2n : (0:ℝ)≤(2:ℝ)^n:=by positivity
     have e1 : 2*M_Q*(2:ℝ)^n*dist (h60 m t) (h60 m t₀)≤2*(M_Q+1)*(2:ℝ)^n*dist (h60 m t) (h60 m t₀) :=
       mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
     exact e1.trans_lt (mul_lt_mul_of_pos_left h95 hK_pos)
   have hKε : 2*(M_Q+1)*(2:ℝ)^n*(ε/(2*(M_Q+1)*(2:ℝ)^n))=ε:=(mul_comm _ _).trans (div_mul_cancel₀ ε hK_pos.ne')
   linarith
 rename_bvar z→z
 let h97:Fin n→ℝ→ℂ:=fun m t =>
   ∑ j∈range (n-1),(((j:ℂ)-((n-1:ℕ):ℂ))/(n:ℂ))*Q.coeff j*(h60 m t)^(n-j)
 let h98:Fin n→ℝ→ℂ:=fun m t =>
   ((1+η m t)^n-1-(n:ℂ)*η m t) +
     ∑ j∈range (n-1),Q.coeff j*((h60 m t)^(n-j)*((1+η m t)^j-1))
 let h99:Fin n→ℝ→ℂ:=fun m t=>(1+η m t)^(n-1)-1-((n-1:ℕ):ℂ)*η m t
 let h100:Fin n→ℝ→ℂ:=fun m t =>
   -(((n-1:ℕ):ℂ)/(n:ℂ))*h98 m t+h99 m t +
     (1/(n:ℂ)) * ∑ j∈range (n-1),Q.coeff j*((j:ℂ)*(h60 m t)^(n-j)*((1+η m t)^(j-1)-1))
 have h101 : ∀ m,∀ t∈Icc (-T_cut) T_cut,
     p.derivative.eval (h88 m t)=(n:ℂ)*(z₀ m t)^(n-1)*(1+h97 m t+h100 m t):=fun m t ht=>by
   have hz₀n:=h63 m t ht
   have hn0 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   rw [h20 (h88 m t),show h88 m t=z₀ m t*(1+η m t) by rfl,mul_pow]
   have h103 : ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(δ:ℂ)^(n-j)*(z₀ m t*(1+η m t))^(j-1) =
       (z₀ m t)^(n-1) * ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(h60 m t)^(n-j)*(1+η m t)^(j-1):=by
     rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj=>?_
     rcases eq_or_ne j 0 with rfl | hj0
     · simp
     · have:=Finset.mem_range.mp hj; dsimp [h60]
       rw [mul_pow,div_pow,show n-1=(n-j)+(j-1) by omega,pow_add]; field_simp [hz₀n] <;> ring
   rw [h103,show (n:ℂ)*((z₀ m t)^(n-1)*(1+η m t)^(n-1)) +
       (z₀ m t)^(n-1) * ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(h60 m t)^(n-j)*(1+η m t)^(j-1) =
       (n:ℂ)*(z₀ m t)^(n-1)*((1+η m t)^(n-1)+(1/(n:ℂ)) *
         ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(h60 m t)^(n-j)*(1+η m t)^(j-1)) by
       field_simp [hn0] <;> ring]
   congr 1
   have hfix:=(hΦ_fix m t (η m t) ht).mpr (hη_props m t ht).2.1
   have hη_eq : (n:ℂ)*η m t =
       -∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)-h98 m t:=by
     have hmul:=congrArg ((n:ℂ) * ·) hfix; dsimp [Φ] at hmul; field_simp [hn0] at hmul
     have hsp : ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j)*(1+η m t)^j =
         ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j) +
         ∑ j∈range (n-1),Q.coeff j*((h60 m t)^(n-j)*((1+η m t)^j-1)):=by
       rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _=>by ring
     dsimp [h98]; linear_combination -hmul-hsp
   have hη_div : η m t=-(1/(n:ℂ)) * ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j) -
       (1/(n:ℂ))*h98 m t:=by field_simp [hn0]; linear_combination hη_eq
   rename_bvar z→z
   have h105 : ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(h60 m t)^(n-j)*(1+η m t)^(j-1) =
       ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(h60 m t)^(n-j) +
       ∑ j∈range (n-1),Q.coeff j*((j:ℂ)*(h60 m t)^(n-j)*((1+η m t)^(j-1)-1)):=by
     rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _=>by ring
   have h106 : -(1/(n:ℂ))*((n-1:ℕ):ℂ) *
         ∑ j∈range (n-1),Q.coeff j*(h60 m t)^(n-j) +
       (1/(n:ℂ)) * ∑ j∈range (n-1),(j:ℂ)*Q.coeff j*(h60 m t)^(n-j)=h97 m t:=by
     dsimp [h97]; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun j _=>by field_simp [hn0] <;> ring
   dsimp [h99,h100] at *; rw [h105,mul_add]
   have h1 : (1+η m t)^(n-1)=1+((n-1:ℕ):ℂ)*η m t+((1+η m t)^(n-1)-1-((n-1:ℕ):ℂ)*η m t):=by ring
   rw [h1,hη_div]
   linear_combination h106
 have h107 : ∀ m,∀ t∈Icc (-T_cut) T_cut,
     ‖h97 m t‖≤C_D*(δ/‖z₀ m t‖)^2∧‖h97 m t‖≤1/4 ∧
     ‖h100 m t‖≤h8*(δ/‖z₀ m t‖)^4∧‖h100 m t‖≤1/4:=fun m t ht=>by
   obtain ⟨hgn,hbd2,hbd1⟩:=h61 m t ht
   obtain ⟨hη_mem,_,hη_n⟩:=hη_props m t ht
   have hη_le14 : ‖η m t‖≤1/4:=(D11.mp hη_mem).trans hrη_le
   have hH1 : ‖h97 m t‖≤C_D*(δ/‖z₀ m t‖)^2:=by
     dsimp [h97]
     rw [show ∑ j∈range (n-1),(((j:ℂ)-((n-1:ℕ):ℂ))/(n:ℂ))*Q.coeff j*(h60 m t)^(n-j) =
         ∑ j∈range (n-1),Q.coeff j*((((j:ℂ)-((n-1:ℕ):ℂ))/(n:ℂ))*(h60 m t)^(n-j)) by
       exact Finset.sum_congr rfl fun _ _=>by ring]
     have hsum:=h12 (fun j=>(((j:ℂ)-((n-1:ℕ):ℂ))/(n:ℂ))*(h60 m t)^(n-j)) ((δ/‖z₀ m t‖)^2) (by positivity) fun j hj=>by
       have hj_lt:=Finset.mem_range.mp hj
       rw [norm_mul,norm_div,Complex.norm_natCast,norm_pow,hgn]
       have h109 : ‖(j:ℂ)-((n-1:ℕ):ℂ)‖≤(n:ℝ):=by
         rw [show (j:ℂ)-((n-1:ℕ):ℂ)=(((j:ℝ)-((n-1:ℕ):ℝ):ℝ):ℂ) by push_cast; ring,
           Complex.norm_real,Real.norm_eq_abs,abs_le]
         have : (0:ℝ)≤j:=Nat.cast_nonneg j
         have : ((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
         have : (j:ℝ)≤((n-1:ℕ):ℝ):=by exact_mod_cast hj_lt.le
         exact ⟨by linarith,by linarith⟩
       exact (mul_le_of_le_one_left (by positivity) ((div_le_one (Nat.cast_pos.mpr (by omega) : (0:ℝ) < n)).mpr h109)).trans
         (pow_le_pow_of_le_one (by positivity) (hgn.symm.le.trans hbd1) (by omega))
     have h110 : M_Q≤C_D:=by
       dsimp [C_D]
       have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
       linarith [mul_le_mul_of_nonneg_right hn1 hMQ_nn]
     exact hsum.trans (mul_le_mul_of_nonneg_right h110 (by positivity))
   have hH2 : ‖h97 m t‖≤1/4:=by
     have hΛ2 : 16*C_D≤Λ^2:=by
       have:=le_self_pow₀ (by linarith : 1≤Λ) two_ne_zero; linarith [hΛ_CD]
     calc ‖h97 m t‖≤C_D*(δ/‖z₀ m t‖)^2:=hH1
       _≤C_D*(4/Λ^2):=by
         gcongr
         calc (δ/‖z₀ m t‖)^2≤(2/Λ)^2:=pow_le_pow_left₀ (by positivity) (hδz₀_bd m t ht) 2
         _=4/Λ^2:=by ring
       _=(4*C_D)/Λ^2:=by ring
       _≤1/4:=(div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
   have h112 : ∀ k:ℕ,2≤k→k≤n →
       ‖(1+η m t)^k-1-(k:ℂ)*η m t‖ ≤
         (k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*h5^2*(δ/‖z₀ m t‖)^4:=fun k hk2 hkn=>by
     let ψ:ℂ→ℂ:=fun x=>(1+x)^k-1-(k:ℂ)*x
     have hmvt:=(convex_closedBall (0:ℂ) ‖η m t‖).norm_image_sub_le_of_norm_hasDerivWithin_le
       (f:=ψ) (f':=fun x=>(k:ℂ)*((1+x)^(k-1)-1)) (C:=(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*‖η m t‖)
       (fun x _=>((((hasDerivAt_id x).const_add 1).pow k |>.sub_const 1 |>.sub
         ((hasDerivAt_id x).const_mul (k:ℂ)))).hasDerivWithinAt.congr_deriv (by first | (simp only [id]; ring) | ring))
       (fun x hx=>by
         show ‖(k:ℂ)*((1+x)^(k-1)-1)‖≤(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*‖η m t‖
         have hx_le:=D11.mp hx
         have h1:=h1η_sub_bd x (D11.mpr (hx_le.trans (D11.mp hη_mem)))
           (k-1) (by omega)
         rw [norm_mul,Complex.norm_natCast]
         calc (k:ℝ)*‖(1+x)^(k-1)-1‖≤(k:ℝ)*(((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*‖x‖):=by gcongr
           _≤(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*‖η m t‖:=by
               have:=mul_le_mul_of_nonneg_left hx_le (by positivity : 0≤(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2))
               linarith)
       (D11.mpr ((norm_zero (E:=ℂ)).le.trans (norm_nonneg _))) (D11.mpr le_rfl)
     rw [show ψ 0=0 by dsimp [ψ]; simp,sub_zero,sub_zero] at hmvt
     calc ‖ψ (η m t)‖≤(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*‖η m t‖^2:=hmvt.trans_eq (by ring)
       _≤(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*(h5*(δ/‖z₀ m t‖)^2)^2:=by gcongr
       _=(k:ℝ)*((k-1:ℕ):ℝ)*(2:ℝ)^(n-2)*h5^2*(δ/‖z₀ m t‖)^4:=by ring
   rename_bvar z→z
   have h113 : ‖h98 m t‖≤h6*(δ/‖z₀ m t‖)^4:=by
     have h1:=h112 n (by omega) le_rfl
     have h2:=h12 (fun j=>(h60 m t)^(n-j)*((1+η m t)^j-1))
       ((n:ℝ)*(2:ℝ)^(n-2)*h5*(δ/‖z₀ m t‖)^4) (by positivity) fun j hj=>by
       have hj_lt:=Finset.mem_range.mp hj; rw [norm_mul,norm_pow,hgn]
       have h114 : (δ/‖z₀ m t‖)^(n-j)≤(δ/‖z₀ m t‖)^2:=pow_le_pow_of_le_one (by positivity) (hgn.symm.le.trans hbd1) (by omega)
       have h84 : (j:ℝ)≤n:=by exact_mod_cast (by omega : j≤n)
       have h1η : ‖(1+η m t)^j-1‖≤(n:ℝ)*(2:ℝ)^(n-2)*(h5*(δ/‖z₀ m t‖)^2) :=
         (h1η_sub_bd (η m t) hη_mem j (by omega)).trans (mul_le_mul (mul_le_mul_of_nonneg_right h84 (by positivity)) hη_n (norm_nonneg _) (by positivity))
       calc (δ/‖z₀ m t‖)^(n-j)*‖(1+η m t)^j-1‖
           ≤ (δ/‖z₀ m t‖)^2*((n:ℝ)*(2:ℝ)^(n-2)*(h5*(δ/‖z₀ m t‖)^2)):=by gcongr
         _=_:=by ring
     dsimp [h98]; refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
     rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]; dsimp [h6]
     linarith [pow_nonneg (div_nonneg hδ.le (norm_nonneg (z₀ m t))) 4]
   have h115 : ‖h99 m t‖≤(n:ℝ)*(n-1:ℝ)*(2:ℝ)^(n-2)*h5^2*(δ/‖z₀ m t‖)^4:=by
     dsimp [h99]
     have h1:=h112 (n-1) (by omega) (Nat.sub_le n 1)
     have h74 : ((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.sub_le n 1
     have h79 : ((n-1-1:ℕ):ℝ)≤n-1:=by
       rw [Nat.cast_sub (by omega : 1≤n-1),Nat.cast_sub (by omega : 1≤n),Nat.cast_one]; linarith
     exact h1.trans (by gcongr)
   have h116 : ‖(1/(n:ℂ)) * ∑ j∈range (n-1),
         Q.coeff j*((j:ℂ)*(h60 m t)^(n-j)*((1+η m t)^(j-1)-1))‖ ≤
       (n:ℝ)*M_Q*(2:ℝ)^(n-2)*h5*(δ/‖z₀ m t‖)^4:=by
     rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
     have hsum:=h12 (fun j=>(j:ℂ)*(h60 m t)^(n-j)*((1+η m t)^(j-1)-1))
       ((n:ℝ)*((n:ℝ)*(2:ℝ)^(n-2)*h5*(δ/‖z₀ m t‖)^4)) (by positivity) fun j hj=>by
       have hj_lt:=Finset.mem_range.mp hj
       rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,hgn]
       have h114 : (δ/‖z₀ m t‖)^(n-j)≤(δ/‖z₀ m t‖)^2:=pow_le_pow_of_le_one (by positivity) (hgn.symm.le.trans hbd1) (by omega)
       have h84 : (j:ℝ)≤n:=by exact_mod_cast (by omega : j≤n)
       have h117 : ((j-1:ℕ):ℝ)≤n:=by exact_mod_cast (by omega : j-1≤n)
       have h1η : ‖(1+η m t)^(j-1)-1‖≤(n:ℝ)*(2:ℝ)^(n-2)*(h5*(δ/‖z₀ m t‖)^2) :=
         (h1η_sub_bd (η m t) hη_mem (j-1) (by omega)).trans (mul_le_mul (mul_le_mul_of_nonneg_right h117 (by positivity)) hη_n (norm_nonneg _) (by positivity))
       calc (j:ℝ)*(δ/‖z₀ m t‖)^(n-j)*‖(1+η m t)^(j-1)-1‖
           ≤ (n:ℝ)*(δ/‖z₀ m t‖)^2*((n:ℝ)*(2:ℝ)^(n-2)*(h5*(δ/‖z₀ m t‖)^2)):=by gcongr
         _=_:=by ring
     have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     calc (1/(n:ℝ))*‖∑ j∈range (n-1),_‖
         ≤ (1/(n:ℝ))*(M_Q*((n:ℝ)*((n:ℝ)*(2:ℝ)^(n-2)*h5*(δ/‖z₀ m t‖)^4))):=by gcongr
       _=(n:ℝ)*M_Q*(2:ℝ)^(n-2)*h5*(δ/‖z₀ m t‖)^4:=by field_simp [hn0] <;> ring
   have h118 : ‖h100 m t‖≤h8*(δ/‖z₀ m t‖)^4:=by
     dsimp [h100]
     have h119 : ‖-(((n-1:ℕ):ℂ)/(n:ℂ))*h98 m t‖≤h6*(δ/‖z₀ m t‖)^4:=by
       rw [norm_mul,norm_neg,norm_div,Complex.norm_natCast,Complex.norm_natCast]
       have h120 : ((n-1:ℕ):ℝ)/(n:ℝ)≤1:=(div_le_one (Nat.cast_pos.mpr (by omega) : (0:ℝ) < n)).mpr (by exact_mod_cast Nat.sub_le n 1)
       exact (mul_le_mul h120 h113 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
     refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
     dsimp [h8,h7,h6] at *
     linarith [h119,h115,h116,pow_nonneg (div_nonneg hδ.le (norm_nonneg (z₀ m t))) 4]
   have h121 : ‖h100 m t‖≤1/4:=by
     have h122 : h8≤h9:=by dsimp [h9]; linarith [sq_nonneg C_D,hh8]
     have hΛ_bd : 64*h8≤Λ^4:=by
       have:=le_self_pow₀ (by linarith : 1≤Λ) (by norm_num : (4:ℕ)≠0); linarith [hΛ_CE3]
     calc ‖h100 m t‖≤h8*(δ/‖z₀ m t‖)^4:=h118
       _≤h8*(16/Λ^4):=by
         gcongr
         calc (δ/‖z₀ m t‖)^4≤(2/Λ)^4:=pow_le_pow_left₀ (by positivity) (hδz₀_bd m t ht) 4
           _=16/Λ^4:=by ring
       _=(16*h8)/Λ^4:=by ring
       _≤1/4:=(div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
   exact ⟨hH1,hH2,h118,h121⟩
 rename_bvar z→z
 have h123 : ∀ m,∀ t∈Icc (-T_cut) T_cut,p.derivative.eval (h88 m t)≠0:=fun m t ht=>by
   obtain ⟨_,hH2,_,hR2⟩:=h107 m t ht
   have h33:=norm_sub_norm_le (1:ℂ) (-(h97 m t+h100 m t))
   rw [norm_one,sub_neg_eq_add,norm_neg] at h33
   have h124 : 1/2≤‖1+h97 m t+h100 m t‖:=by rw [add_assoc]; linarith [norm_add_le (h97 m t) (h100 m t)]
   have h125 : 0 < ‖z₀ m t‖:=by linarith [h58 m t ht,show 0 < 2^(-(1/(n:ℝ)))*(Λ*δ) by positivity]
   rw [h101 m t ht]
   exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero (n-1) (h63 m t ht)))
     (norm_pos_iff.mp (by linarith))
 let z_br':Fin n→ℝ→ℂ:=fun m t=>I * ei t/p.derivative.eval (h88 m t)
 have h126 : ∀ m,ContinuousOn (z_br' m) (Icc (-T_cut) T_cut):=fun m =>
   (by dsimp [ei]; fun_prop : ContinuousOn (fun t:ℝ=>I * ei t) (Icc (-T_cut) T_cut)).div
     (p.derivative.continuous.continuousOn.comp (h91 m) (mapsTo_univ _ _)) (h123 m)
 have h127 : ∀ s t:ℝ,‖ei s-ei t‖≤|s-t|:=fun s t=>by
   have hd : ∀ u:ℝ,HasDerivAt ei (I * ei u) u:=fun u=>by
     simpa [ei,mul_comm] using (Complex.ofRealCLM.hasDerivAt.mul_const I : HasDerivAt (fun x:ℝ=>(x:ℂ)*I) (1*I) u).cexp
   have hmvt:=(convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=ei) (f':=fun u=>I * ei u) (C:=1)
     (fun u _=>(hd u).hasDerivWithinAt)
     (fun u _=>by
       show ‖I * ei u‖≤1
       rw [norm_mul,Complex.norm_I,one_mul]; dsimp [ei]; exact (Complex.norm_exp_ofReal_mul_I u).le)
     (mem_univ t) (mem_univ s)
   rw [one_mul,Real.norm_eq_abs] at hmvt; exact hmvt
 have h128 : ∀ m,∀ t∈Ioo (-T_cut) T_cut,HasDerivAt (h88 m) (z_br' m t) t:=fun m t ht=>by
   rw [hasDerivAt_iff_tendsto_slope]
   let z:=h88 m t; let d:=p.derivative.eval z; let w':=I * ei t
   have h129 : d≠0:=h123 m t (Ioo_subset_Icc_self ht)
   have hd_pos : 0 < ‖d‖:=norm_pos_iff.mpr h129
   obtain ⟨C_rem,_,h230⟩:=D73 (by omega : 2≤n) h19
   let R_b:ℝ:=max 1 (‖z‖+1); let M_t:ℝ:=C_rem*R_b^(n-2)
   have hRb : 0≤R_b^(n-2):=pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
   rename_bvar z→z
   have hMt : 0≤M_t:=by first | exact mul_nonneg (by assumption) hRb | exact mul_nonneg (le_of_lt (by assumption)) hRb | (dsimp [M_t,R_b]; positivity)
   have hcont_at : ContinuousAt (h88 m) t:=(h91 m t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
   have h130 : HasDerivAt ei w' t:=by
     simpa [ei,w',mul_comm] using (Complex.ofRealCLM.hasDerivAt.mul_const I : HasDerivAt (fun x:ℝ=>(x:ℂ)*I) (1*I) t).cexp
   have h131 : ∀ᶠ s in 𝓝[≠] t,‖slope (h88 m) t s-z_br' m t‖≤‖d⁻¹‖*‖slope ei t s-w'‖+(4*M_t/‖d‖^3) * |s-t|:=by
     have hz0 : Tendsto (fun s=>‖h88 m s-z‖) (𝓝 t) (𝓝 0):=by
       have hz00 : Tendsto (fun s=>h88 m s-z) (𝓝 t) (𝓝 (z-z)):=hcont_at.tendsto.sub_const z
       have hz01:=hz00.norm
       rw [sub_self,norm_zero] at hz01; exact hz01
     have hev1 : ∀ᶠ s in 𝓝 t,‖h88 m s-z‖≤1:=hz0.eventually (ge_mem_nhds one_pos)
     have hev2 : ∀ᶠ s in 𝓝 t,M_t*‖h88 m s-z‖≤‖d‖/2:=by
       have hz1 : Tendsto (fun s=>M_t*‖h88 m s-z‖) (𝓝 t) (𝓝 (M_t*0)):=hz0.const_mul M_t
       rw [mul_zero] at hz1
       exact hz1.eventually (ge_mem_nhds (half_pos hd_pos))
     filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2),nhdsWithin_le_nhds hev1,nhdsWithin_le_nhds hev2,
       eventually_mem_nhdsWithin] with s hsI hzs1 hzs2 hne0
     have hzs1' : ‖h88 m s-z‖≤1:=hzs1
     have hzs2' : M_t*‖h88 m s-z‖≤‖d‖/2:=hzs2
     have hne : s≠t:=hne0
     rename_bvar z→z
     have hns : ‖h88 m s‖≤‖z‖+1:=by
       have hz2:=norm_add_le z (h88 m s-z)
       rw [show z+(h88 m s-z)=h88 m s by ring] at hz2; linarith
     have htay:=h230 z (h88 m s) R_b (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
       (le_trans hns (le_max_right _ _))
     rw [(hη_props m s (Ioo_subset_Icc_self hsI)).2.1,(hη_props m t (Ioo_subset_Icc_self ht)).2.1] at htay
     have h132 : ‖h88 m s-z‖≤(2/‖d‖) * |s-t|:=by
       have h33:=norm_sub_norm_le (d*(h88 m s-z)) (-(ei s-ei t-d*(h88 m s-z)))
       rw [norm_neg,norm_mul,show d*(h88 m s-z)-(-(ei s-ei t-d*(h88 m s-z)))=ei s-ei t by ring] at h33
       have hmt : ‖ei s-ei t-d*(h88 m s-z)‖≤(‖d‖/2)*‖h88 m s-z‖ :=
         htay.trans (by
           calc M_t*‖h88 m s-z‖^2=(M_t*‖h88 m s-z‖)*‖h88 m s-z‖:=by ring
             _≤(‖d‖/2)*‖h88 m s-z‖:=by gcongr)
       have h26 : (‖d‖/2)*‖h88 m s-z‖≤|s-t|:=by linarith [h127 s t]
       rw [div_mul_eq_mul_div,le_div_iff₀ hd_pos]; linarith
     rw [show slope (h88 m) t s-z_br' m t =
         d⁻¹*(slope ei t s-w')-d⁻¹*(((s-t:ℝ):ℂ)⁻¹*(ei s-ei t-d*(h88 m s-z))) by
       have hD : d⁻¹*d=1:=inv_mul_cancel₀ h129
       have e1 : slope (h88 m) t s=((s-t:ℝ):ℂ)⁻¹*(h88 m s-h88 m t):=by
         rw [slope_def_module,Complex.real_smul,Complex.ofReal_inv]
       have e2 : slope ei t s=((s-t:ℝ):ℂ)⁻¹*(ei s-ei t):=by
         rw [slope_def_module,Complex.real_smul,Complex.ofReal_inv]
       have e3 : z_br' m t=w'/d:=rfl
       have hz3 : h88 m t=z:=rfl
       rw [e1,e2,e3,hz3]
       linear_combination (-(((s-t:ℝ):ℂ)⁻¹*(h88 m s-z)))*hD]
     have h135 : ‖d⁻¹*(((s-t:ℝ):ℂ)⁻¹*(ei s-ei t-d*(h88 m s-z)))‖≤(4*M_t/‖d‖^3) * |s-t|:=by
       rw [norm_mul,norm_mul,norm_inv,norm_inv,Complex.norm_real,Real.norm_eq_abs]
       have hst_abs : 0 < |s-t|:=abs_pos.mpr (sub_ne_zero.mpr hne)
       calc ‖d‖⁻¹*(|s-t|⁻¹*‖ei s-ei t-d*(h88 m s-z)‖)
           ≤ ‖d‖⁻¹*(|s-t|⁻¹*(M_t*((2/‖d‖) * |s-t|)^2)):=by gcongr; exact htay.trans (by gcongr)
         _=(4*M_t/‖d‖^3) * |s-t|:=by field_simp [hd_pos.ne',hst_abs.ne'] <;> ring
     exact (norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le h135)
   have h136 : Tendsto (fun s:ℝ=>‖d⁻¹‖*‖slope ei t s-w'‖+(4*M_t/‖d‖^3) * |s-t|) (𝓝[≠] t) (𝓝 0):=by
     have hs1 : Tendsto (fun s:ℝ=>‖slope ei t s-w'‖) (𝓝[≠] t) (𝓝 0):=by
       have hs0:=((hasDerivAt_iff_tendsto_slope.mp h130).sub_const w').norm
       rw [sub_self,norm_zero] at hs0; exact hs0
     have hs2 : Tendsto (fun s:ℝ=>|s-t|) (𝓝[≠] t) (𝓝 0):=by
       have hc : Continuous (fun s:ℝ=>|s-t|):=(continuous_id.sub continuous_const).abs
       have hs0 : Tendsto (fun s:ℝ=>|s-t|) (𝓝 t) (𝓝 |t-t|):=hc.tendsto t
       rw [sub_self,abs_zero] at hs0; exact hs0.mono_left nhdsWithin_le_nhds
     have hs3:=(hs1.const_mul ‖d⁻¹‖).add (hs2.const_mul (4*M_t/‖d‖^3))
     rw [mul_zero,mul_zero,add_zero] at hs3; exact hs3
   exact tendsto_iff_norm_sub_tendsto_zero.mpr
     (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h136 (Eventually.of_forall fun _=>norm_nonneg _) h131)
 have h137 : ∀ t∈Icc (-T_cut) T_cut,
     ∑ m:Fin n,‖z_br' m t‖≤‖w₀ t‖^(1/(n:ℝ)-1)+C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ)):=fun t ht=>by
   let h138:Fin n→ℂ:=fun m=>(1+h97 m t+h100 m t)⁻¹-(1-h97 m t)
   have h139 : ∀ m,‖h138 m‖≤h9*(δ/‖z₀ m t‖)^4∧‖h138 m‖≤1/4:=fun m=>by
     obtain ⟨hH1,_,h118,h121⟩:=h107 m t ht
     have h33:=norm_sub_norm_le (1:ℂ) (-(h97 m t+h100 m t))
     rw [norm_one,sub_neg_eq_add,norm_neg] at h33
     have h124 : 1/2≤‖1+h97 m t+h100 m t‖:=by rw [add_assoc]; linarith [norm_add_le (h97 m t) (h100 m t)]
     have h140 : 1+h97 m t+h100 m t≠0:=norm_pos_iff.mp (by linarith)
     have heq : h138 m=((h97 m t)^2+h97 m t*h100 m t-h100 m t)/(1+h97 m t+h100 m t):=by
       dsimp [h138]; field_simp [h140] <;> ring
     have hce2 : 0≤h8:=hh8
     rename_bvar z→z
     have h142 : ‖(h97 m t)^2+h97 m t*h100 m t-h100 m t‖≤(C_D^2+2*h8)*(δ/‖z₀ m t‖)^4:=by
       have h1 : ‖(h97 m t)^2‖≤C_D^2*(δ/‖z₀ m t‖)^4:=by
         rw [norm_pow]
         calc ‖h97 m t‖^2≤(C_D*(δ/‖z₀ m t‖)^2)^2:=by gcongr
           _=C_D^2*(δ/‖z₀ m t‖)^4:=by ring
       have h2 : ‖h97 m t*h100 m t‖≤h8*(δ/‖z₀ m t‖)^4:=by
         rw [norm_mul]
         calc ‖h97 m t‖*‖h100 m t‖≤(1/4)*(h8*(δ/‖z₀ m t‖)^4):=by
               gcongr <;> first | assumption | exact (h107 m t ht).2.1
           _≤h8*(δ/‖z₀ m t‖)^4:=by linarith [mul_nonneg hh8 (pow_nonneg (div_nonneg hδ.le (norm_nonneg (z₀ m t))) 4)]
       refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
       linarith [h1,h2,h118]
     have hb1 : ‖h138 m‖≤h9*(δ/‖z₀ m t‖)^4:=by
       rw [heq,norm_div]
       have hdiv:=div_le_div₀ (by positivity) h142 (by norm_num) h124
       rw [div_div_eq_mul_div,div_one] at hdiv
       refine hdiv.trans ?_; dsimp [h9]; first | linarith [pow_nonneg (div_nonneg hδ.le (norm_nonneg (z₀ m t))) 4] | nlinarith [pow_nonneg (div_nonneg hδ.le (norm_nonneg (z₀ m t))) 4]
     have hb2 : ‖h138 m‖≤1/4:=by
       have hΛ_bd : 64*h9≤Λ^4:=by
         have:=le_self_pow₀ (by linarith : 1≤Λ) (by norm_num : (4:ℕ)≠0); linarith [hΛ_CE3]
       calc ‖h138 m‖≤h9*(δ/‖z₀ m t‖)^4:=hb1
         _≤h9*(16/Λ^4):=by
           gcongr
           calc (δ/‖z₀ m t‖)^4≤(2/Λ)^4:=pow_le_pow_left₀ (by positivity) (hδz₀_bd m t ht) 4
             _=16/Λ^4:=by ring
         _=(16*h9)/Λ^4:=by ring
         _≤1/4:=(div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
     exact ⟨hb1,hb2⟩
   have h143 : ∑ m:Fin n,h97 m t=0:=by
     dsimp [h97]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj=>?_
     rcases eq_or_ne j 0 with rfl | hj0
     · simp [hQ0]
     · have:=Finset.mem_range.mp hj
       have hterm : ∀ m:Fin n,(((j:ℂ)-((n-1:ℕ):ℂ))/(n:ℂ))*Q.coeff j*(h60 m t)^(n-j) =
           ((((j:ℂ)-((n-1:ℕ):ℂ))/(n:ℂ))*Q.coeff j*((δ:ℂ)/(w₀ t)^((n:ℂ)⁻¹))^(n-j))*(ω_m m)⁻¹^(n-j):=fun m=>by
         have e : (h60 m t)^(n-j)=((δ:ℂ)/(w₀ t)^((n:ℂ)⁻¹))^(n-j)*(ω_m m)⁻¹^(n-j):=by
           first
           | (rw [← mul_pow]; congr 1
              show (δ:ℂ)/(ω_m m*(w₀ t)^((n:ℂ)⁻¹))=(δ:ℂ)/(w₀ t)^((n:ℂ)⁻¹)*(ω_m m)⁻¹
              rw [div_mul_eq_div_div_swap,div_eq_mul_inv ((δ:ℂ)/(w₀ t)^((n:ℂ)⁻¹))])
           | (dsimp only [h60,z₀]; ring1)
         rw [e]; ring
       refine (Finset.sum_congr rfl fun m _=>hterm m).trans ?_
       rw [← Finset.mul_sum]
       first
       | rw [D104 (by omega : 1≤n) (by omega : 1≤n-j) (by omega : n-j < n),mul_zero]
       | (dsimp only [ω_m]; rw [D104 (by omega : 1≤n) (by omega : 1≤n-j) (by omega : n-j < n),mul_zero])
   have h144 : ∑ m:Fin n,(h97 m t).re=0:=by
     rw [show ∑ m:Fin n,(h97 m t).re=(∑ m:Fin n,h97 m t).re by simp,h143,Complex.zero_re]
   have hw_pos : 0 < ‖w₀ t‖:=by linarith [h32 t (abs_le.mpr ht),show 0 < (1/2:ℝ)*(Λ*δ)^n by positivity]
   have h145 : ∀ m:Fin n,
       ‖z_br' m t‖≤(1/(n:ℝ))*(‖w₀ t‖^(1/(n:ℝ)-1) +
         C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ)))-(1/(n:ℝ))*‖w₀ t‖^(1/(n:ℝ)-1)*(h97 m t).re:=fun m=>by
     obtain ⟨hH1,hH2,_,_⟩:=h107 m t ht
     obtain ⟨h231,h232⟩:=h139 m
     have hna:=D105 ((norm_add_le (-h97 m t) (h138 m)).trans (by rw [norm_neg]; linarith))
     rw [show 1+(-h97 m t+h138 m)=(1+h97 m t+h100 m t)⁻¹ by dsimp [h138]; ring] at hna
     have h147 : (h138 m).re≤‖h138 m‖:=(le_abs_self _).trans (Complex.abs_re_le_norm _)
     have h148 : 2*‖-h97 m t+h138 m‖^2≤4*‖h97 m t‖^2+4*‖h138 m‖^2:=by
       have h1 : ‖-h97 m t+h138 m‖≤‖h97 m t‖+‖h138 m‖:=by simpa [norm_neg] using norm_add_le (-h97 m t) (h138 m)
       have h2 : ‖-h97 m t+h138 m‖^2≤(‖h97 m t‖+‖h138 m‖)^2:=by gcongr
       first | linarith [h2,sq_nonneg (‖h97 m t‖-‖h138 m‖)] | nlinarith only [h2,sq_nonneg (‖h97 m t‖-‖h138 m‖)]
     have h149 : ‖h97 m t‖^2≤C_D^2*(δ/‖z₀ m t‖)^4:=by
       calc ‖h97 m t‖^2≤(C_D*(δ/‖z₀ m t‖)^2)^2:=by gcongr
         _=C_D^2*(δ/‖z₀ m t‖)^4:=by ring
     rename_bvar z→z
     have h150 : ‖h138 m‖^2≤‖h138 m‖:=by first | nlinarith only [norm_nonneg (h138 m),h231,h232] | nlinarith [norm_nonneg (h138 m)]
     have h151 : ‖(1+h97 m t+h100 m t)⁻¹‖≤1-(h97 m t).re+C_L*(δ/‖z₀ m t‖)^4:=by
       have : (-h97 m t+h138 m).re=-(h97 m t).re+(h138 m).re:=by simp
       dsimp [C_L]; linarith [pow_nonneg (div_nonneg hδ.le (norm_nonneg (z₀ m t))) 4]
     have h152 : ‖z_br' m t‖=(1/(n:ℝ))*‖w₀ t‖^(1/(n:ℝ)-1)*‖(1+h97 m t+h100 m t)⁻¹‖:=by
       dsimp [z_br']
       rw [h101 m t ht,norm_div,norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,one_mul,
         norm_mul,norm_mul,Complex.norm_natCast,norm_pow,h56 m t,
         ← Real.rpow_natCast (‖w₀ t‖^(1/(n:ℝ))),← Real.rpow_mul hw_pos.le,
         show (1/(n:ℝ))*((n-1:ℕ):ℝ)=1-1/(n:ℝ) by
           rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
           have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega); field_simp [hn0] <;> ring,
         div_eq_mul_inv,mul_inv,mul_inv,← Real.rpow_neg hw_pos.le,show -(1-1/(n:ℝ))=1/(n:ℝ)-1 by ring,one_div]
       first | ring1 | (rw [norm_inv]; ring)
     have h153 : ‖w₀ t‖^(1/(n:ℝ)-1)*(δ/‖z₀ m t‖)^4=δ^4*‖w₀ t‖^(-1-3/(n:ℝ)):=by
       have e1 : (‖w₀ t‖^(1/(n:ℝ)))^4=‖w₀ t‖^(4/(n:ℝ)):=by
         rw [← Real.rpow_natCast (‖w₀ t‖^(1/(n:ℝ))) 4,← Real.rpow_mul hw_pos.le]; congr 1; push_cast; ring
       have e2 : ‖w₀ t‖^(-1-3/(n:ℝ))=‖w₀ t‖^(1/(n:ℝ)-1)*(‖w₀ t‖^(4/(n:ℝ)))⁻¹:=by
         rw [← Real.rpow_neg hw_pos.le,← Real.rpow_add hw_pos]; congr 1; ring
       rw [h56 m t,div_pow,e1,e2]; ring
     rw [h152]
     calc (1/(n:ℝ))*‖w₀ t‖^(1/(n:ℝ)-1)*‖(1+h97 m t+h100 m t)⁻¹‖
         ≤ (1/(n:ℝ))*‖w₀ t‖^(1/(n:ℝ)-1)*(1-(h97 m t).re+C_L*(δ/‖z₀ m t‖)^4):=by gcongr
       _=(1/(n:ℝ))*(‖w₀ t‖^(1/(n:ℝ)-1)+C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))) -
             (1/(n:ℝ))*‖w₀ t‖^(1/(n:ℝ)-1)*(h97 m t).re:=by linear_combination (1/(n:ℝ)*C_L)*h153
   calc ∑ m:Fin n,‖z_br' m t‖≤∑ m:Fin n,_:=Finset.sum_le_sum fun m _=>h145 m
     _=_:=by
         rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,
           ← Finset.mul_sum,h144,mul_zero,sub_zero]
         have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]
 rename_bvar z→z
 have h154 : lemniscate p \ closedBall 0 (Λ*δ) ⊆
     ⋃ m:Fin n,h88 m '' Ioo (-T_cut) T_cut:=fun z ⟨hz_lem,hz_out⟩=>by
   have h155 : Λ*δ≤‖z‖:=(not_le.mp (by rwa [mem_closedBall,dist_zero_right] at hz_out)).le
   have hz_sph : p.eval z∈Metric.sphere (0:ℂ) 1:=by
     first | exact hz_lem | exact mem_sphere_zero_iff_norm.mpr hz_lem | (rw [mem_sphere_zero_iff_norm]; simpa [lemniscate] using hz_lem) | (simpa [lemniscate,mem_sphere_zero_iff_norm] using hz_lem)
   obtain ⟨t,ht,hpt⟩:=h39 z hz_sph h155
   have h156:=Ioo_subset_Icc_self ht
   have hz_diff : ‖z^n-w₀ t‖≤(M_Q/Λ^2)*‖z‖^n:=by
     rw [show z^n-w₀ t=-∑ j∈range (n-1),Q.coeff j*(δ:ℂ)^(n-j)*z^j by
       have:=h15 z; rw [hpt] at this; dsimp [w₀]; linear_combination -this,norm_neg]
     exact h34 z h155
   have h157 : ‖z‖^n≤2*‖w₀ t‖:=by
     have h33:=norm_sub_norm_le (z^n) (w₀ t); rw [norm_pow] at h33
     have hq : M_Q/Λ^2≤1/4:=le_trans (div_le_div_of_nonneg_right (show M_Q≤h4 by dsimp [h4]; linarith [hMμ_nn]) (sq_nonneg Λ)) h22
     linarith [hz_diff,mul_le_mul_of_nonneg_right hq (pow_nonneg (norm_nonneg z) n),norm_nonneg (w₀ t)]
   rename_bvar z→z
   have h158 : w₀ t≠0:=norm_pos_iff.mp (by
     have hp0 : 0 < (1/2:ℝ)*(Λ*δ)^n:=mul_pos (by norm_num) (pow_pos hΛδ_pos n)
     linarith [h32 t (abs_le.mpr h156),hp0])
   have h159 : (w₀ t)^((n:ℂ)⁻¹)≠0:=fun h0=>h158 (by
     have:=congrArg (· ^ n) h0; rwa [zero_pow (by omega : n≠0),Complex.cpow_nat_inv_pow _ (by omega : n≠0)] at this)
   let u:ℂ:=z/(w₀ t)^((n:ℂ)⁻¹)
   have hun_sub : ‖u^n-1‖≤2*M_Q/Λ^2:=by
     rw [show u^n-1=(z^n-w₀ t)/w₀ t by dsimp [u]; rw [div_pow,Complex.cpow_nat_inv_pow _ (by omega : n≠0)]; field_simp [h158],
       norm_div]
     calc ‖z^n-w₀ t‖/‖w₀ t‖≤((M_Q/Λ^2)*(2*‖w₀ t‖))/‖w₀ t‖:=by gcongr; exact hz_diff.trans (by gcongr)
       _=2*M_Q/Λ^2:=by have hwp:=norm_ne_zero_iff.mpr h158; field_simp [hwp] <;> ring
   have h161 : ‖u^n-1‖≤1/8:=hun_sub.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr
     (by have:=le_self_pow₀ (by linarith : 1≤Λ) two_ne_zero; linarith [hΛ_MQ]))
   let k:ℤ:=round (u.arg*(n:ℝ)/(2*π))
   rename_bvar z→z
   let m:Fin n:=⟨(k.emod (n:ℤ)).toNat,by
     have hlt : k.emod (n:ℤ) < (n:ℤ):=Int.emod_lt_of_pos k (by omega : (0:ℤ) < n)
     have hnn : 0≤k.emod (n:ℤ):=Int.emod_nonneg k (by omega : (n:ℤ)≠0)
     first | omega | exact (Int.toNat_lt hnn).mpr hlt⟩
   let θ:ℝ:=u.arg-2*π*(k:ℝ)/(n:ℝ)
   have hθ_bd : |θ|≤π/(n:ℝ):=by
     have hmul:=mul_le_mul_of_nonneg_right (abs_sub_round (u.arg*(n:ℝ)/(2*π))) (by positivity : 0≤2*π/(n:ℝ))
     have hθe : (u.arg*(n:ℝ)/(2*π)-(k:ℝ))*(2*π/(n:ℝ))=θ:=by
       dsimp [θ,k]; have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega); field_simp [hn0,Real.pi_ne_zero] <;> ring
     have hθa : |θ|=|u.arg*(n:ℝ)/(2*π)-(k:ℝ)| * (2*π/(n:ℝ)):=by
       rw [← hθe,abs_mul,abs_of_nonneg (by positivity : 0≤2*π/(n:ℝ))]
     rw [hθa]
     exact hmul.trans_eq (by ring)
   have hω_k : ω_m m=exp (((2*π*(k:ℝ)/(n:ℝ):ℝ):ℂ)*I):=by
     dsimp [ω_m,m]; rw [Complex.exp_eq_exp_iff_exists_int]
     refine ⟨-(k/(n:ℤ)),?_⟩
     have h164:=Int.mul_ediv_add_emod k n
     have h165 : ((k.emod (n:ℤ)).toNat:ℝ)=(k:ℝ)-((k/(n:ℤ):ℤ):ℝ)*(n:ℝ):=by
       exact_mod_cast (by have:=Int.toNat_of_nonneg (Int.emod_nonneg k (by omega : (n:ℤ)≠0)); change ((k % (n:ℤ)).toNat:ℤ)=_; linarith [h164] : ((k.emod (n:ℤ)).toNat:ℤ)=k-(k/(n:ℤ))*(n:ℤ))
     rw [h165]; have hn0 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hn0] <;> ring
   let v:ℂ:=u/ω_m m
   have h166 : v=(‖u‖:ℂ)*ei θ:=by
     dsimp [v,ei]; rw [hω_k]; conv_lhs=>rw [← Complex.norm_mul_exp_arg_mul_I u]
     rw [mul_div_assoc,← Complex.exp_sub]; congr 2; dsimp [θ]; push_cast; ring
   rename_bvar z→z
   have h167 : v^n=u^n:=by dsimp [v]; rw [div_pow,hωm_pow m,div_one]
   have h168 : |‖u‖-1|≤2*M_Q/Λ^2:=by
     have h169:=norm_sub_norm_le (u^n) (1:ℂ); have h170:=norm_sub_norm_le (1:ℂ) (u^n)
     rw [norm_pow,norm_one] at h169 h170; rw [norm_sub_rev] at h170
     have h171 : 1≤∑ i∈range n,‖u‖^i :=
       calc (1:ℝ)=‖u‖^0:=(pow_zero _).symm
         _≤_:=Finset.single_le_sum (fun i _=>pow_nonneg (norm_nonneg _) i) (Finset.mem_range.mpr (by omega))
     have h172:=mul_le_mul_of_nonneg_left h171 (abs_nonneg (‖u‖-1))
     have h173 : |‖u‖-1| * ∑ i∈range n,‖u‖^i=|‖u‖^n-1|:=by
       rw [← abs_of_nonneg (by linarith : 0≤∑ i∈range n,‖u‖^i),← abs_mul]
       first | rw [mul_geom_sum] | rw [mul_comm,geom_sum_mul]
     have h174 : |‖u‖^n-1|≤‖u^n-1‖:=abs_le.mpr ⟨by linarith,by linarith⟩
     linarith [h174.trans hun_sub,h172,h173]
   let φ:ℝ:=(n:ℝ)*θ
   have hφ_le : |φ|≤π:=by
     dsimp [φ]; rw [abs_mul,abs_of_nonneg (by positivity)]
     have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     exact (mul_le_mul_of_nonneg_left hθ_bd (by positivity)).trans_eq (mul_div_cancel₀ _ hn0)
   have h173 : v^n=(‖u‖^n:ℂ)*ei φ:=by
     rw [h166]; dsimp [ei,φ]; rw [mul_pow,← Complex.exp_nat_mul]; push_cast; ring_nf
   have h174 : 7/8≤‖u‖^n*cos φ:=by
     have hre : ((v^n-1:ℂ)).re=‖u‖^n*cos φ-1:=by
       rw [h173]; dsimp [ei]; simp [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
       rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]; ring
     linarith [(abs_le.mp ((Complex.abs_re_le_norm (v^n-1)).trans (h167 ▸ h161))).1]
   rename_bvar z→z
   have hφ_half : |φ|≤π/2:=by
     have hc0 : 0 < cos φ:=by
       by_contra hc; rw [not_lt] at hc
       linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg u) n) hc]
     by_contra hgt; rw [not_le] at hgt
     have hc1:=Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [hφ_le] : |φ|≤π+π/2)
     rw [Real.cos_abs] at hc1; linarith
   have h177 : 7/8≤‖u‖^n:=by
     have h33:=norm_sub_norm_le (1:ℂ) (u^n); rw [norm_one,norm_pow,norm_sub_rev] at h33; linarith
   have h178 : |‖u‖^n*sin φ|≤2*M_Q/Λ^2:=by
     have him : ((v^n-1:ℂ)).im=‖u‖^n*sin φ:=by
       rw [h173]; dsimp [ei]; simp [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
       rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]; ring
     exact him ▸ (Complex.abs_im_le_norm _).trans (h167 ▸ hun_sub)
   have hφ_bd : |φ|≤4*M_Q/Λ^2:=by
     have hsa : (2/π) * |φ|≤|sin φ|:=by
       rcases le_total 0 φ with h0 | h0
       · rw [abs_of_nonneg h0] at hφ_half ⊢
         exact (Real.mul_le_sin h0 hφ_half).trans (le_abs_self _)
       · rw [abs_of_nonpos h0] at hφ_half ⊢
         have hs1:=Real.mul_le_sin (by linarith : 0≤-φ) hφ_half
         rw [Real.sin_neg] at hs1
         exact hs1.trans (neg_le_abs _)
     have h1 : (7/8:ℝ)*(2/π * |φ|)≤‖u‖^n * |sin φ| :=
       mul_le_mul h177 hsa (by positivity) (by positivity)
     rw [← abs_of_nonneg (pow_nonneg (norm_nonneg u) n),← abs_mul] at h1
     have hA : (4/7:ℝ)≤2/π:=(le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
     have hB:=mul_le_mul_of_nonneg_right hA (abs_nonneg φ)
     have e : 4*M_Q/Λ^2=2*(2*M_Q/Λ^2):=by ring
     linarith [hB,h1,h178]
   have hθ_small : |θ|≤4*M_Q/Λ^2:=by
     have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
     have : |θ|≤|φ|:=by dsimp [φ]; rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]; linarith [mul_le_mul_of_nonneg_right hn1 (abs_nonneg θ)]
     linarith
   have h181 : ‖v-1‖≤ r_η:=by
     have h1 : v-1=((‖u‖-1:ℝ):ℂ)*ei θ+(ei θ-1):=by rw [h166]; push_cast; ring
     have h2 : ‖v-1‖≤|‖u‖-1|+|θ|:=by
       rw [h1]; refine (norm_add_le _ _).trans (add_le_add ?_ (by simpa [sub_zero,ei] using h127 θ 0))
       rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; dsimp [ei]; rw [Complex.norm_exp_ofReal_mul_I,mul_one]
     have hΛ2 : 64*(n:ℝ)*(2:ℝ)^n*(M_Q+1)≤Λ^2:=by
       have:=le_self_pow₀ (by linarith : 1≤Λ) two_ne_zero; linarith [hΛ_nMQ]
     have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
     have h76 : (1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
     have hA : (1:ℝ)≤(n:ℝ)*(2:ℝ)^n:=by have:=mul_le_mul hn1 h76 zero_le_one (by linarith); linarith
     rename_bvar z→z
     have hB : 1*(M_Q+1)≤(n:ℝ)*(2:ℝ)^n*(M_Q+1):=mul_le_mul_of_nonneg_right hA (by linarith)
     have h3 : ‖v-1‖≤6*M_Q/Λ^2:=by
       have e : 6*M_Q/Λ^2=2*M_Q/Λ^2+4*M_Q/Λ^2:=by ring
       linarith [h2,h168,hθ_small]
     have hΛ2pos : 0 < Λ^2:=pow_pos hΛ_pos 2
     have hn2 : (0:ℝ) < (n:ℝ)*(2:ℝ)^n:=by linarith
     have h4a : 6*M_Q/Λ^2≤1/4:=(div_le_div_iff₀ hΛ2pos (by norm_num)).mpr (by linarith [hB,hΛ2,hMQ_nn])
     have h4b : 6*M_Q/Λ^2≤1/(8*(n:ℝ)*(2:ℝ)^n):=(div_le_div_iff₀ hΛ2pos (by linarith)).mpr
       (by linarith [hΛ2,mul_nonneg hn2.le hMQ_nn])
     exact h3.trans (le_min h4a h4b)
   rename_bvar z→z
   have hω_ne : ω_m m≠0:=norm_pos_iff.mp (by rw [hωm_norm m]; norm_num)
   have hzv : z₀ m t*(1+(v-1))=z:=by
     dsimp [z₀,v]; rw [add_sub_cancel]; field_simp [hω_ne,h159] <;> ring
     first | done | (show (w₀ t)^((n:ℂ)⁻¹)*(z/(w₀ t)^((n:ℂ)⁻¹))=z; rw [mul_comm]; exact div_mul_cancel₀ z h159)
   have hv_mem : v-1∈h71:=D11.mpr h181
   have hfx : Function.IsFixedPt ((hΦ_maps m t h156).restrict (Φ m t) h71 h71) ⟨v-1,hv_mem⟩ :=
     Subtype.ext ((hΦ_fix m t (v-1) h156).mpr (by first | exact hzv.symm ▸ hpt | (rw [hzv]; exact hpt)))
   have hfy : Function.IsFixedPt ((hΦ_maps m t h156).restrict (Φ m t) h71 h71) ⟨η m t,(hη_props m t h156).1⟩ :=
     Subtype.ext ((hΦ_fix m t (η m t) h156).mpr (hη_props m t h156).2.1)
   have hη_eq : v-1=η m t:=congrArg Subtype.val ((hΦ_contr m t h156).fixedPoint_unique' hfx hfy)
   exact mem_iUnion.mpr ⟨m,t,ht,by dsimp [h88]; rwa [← hη_eq]⟩
 have hw_pos : ∀ t∈Icc (-T_cut) T_cut,0 < ‖w₀ t‖:=fun t ht=>by
   linarith [h32 t (abs_le.mpr ht),show 0 < (1/2:ℝ)*(Λ*δ)^n by positivity]
 have hw₀_cont : ContinuousOn (fun t:ℝ=>‖w₀ t‖^(1/(n:ℝ)-1)) (Icc (-T_cut) T_cut) :=
   (((by dsimp [w₀,ei]; fun_prop : Continuous w₀).norm).continuousOn).rpow_const fun t ht=>Or.inl (hw_pos t ht).ne'
 have hw₀_err_cont : ContinuousOn (fun t:ℝ=>C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))) (Icc (-T_cut) T_cut) :=
   continuousOn_const.mul ((((by dsimp [w₀,ei]; fun_prop : Continuous w₀).norm).continuousOn).rpow_const fun t ht=>Or.inl (hw_pos t ht).ne')
 have houter_sum_int :
     (μH[1] : Measure ℂ) (lemniscate p \ closedBall 0 (Λ*δ)) ≤
       ofReal ((∫ t in (-T_cut)..T_cut,‖w₀ t‖^(1/(n:ℝ)-1)) +
         ∫ t in (-T_cut)..T_cut,C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))):=by
   have h182 : ∀ m:Fin n,(μH[1] : Measure ℂ) (h88 m '' Ioo (-T_cut) T_cut) ≤
       ofReal (∫ t in (-T_cut)..T_cut,‖z_br' m t‖):=fun m=>by
     have h183 : Ioo (-T_cut) T_cut=⋃ k:ℕ,Icc (-T_cut+T_cut/(k+2:ℝ)) (T_cut-T_cut/(k+2:ℝ)):=by
       ext x; simp only [mem_Ioo,mem_iUnion,mem_Icc]; constructor
       · rintro ⟨h1,h2⟩
         obtain ⟨k,hk⟩:=exists_nat_gt (T_cut/min (x+T_cut) (T_cut-x))
         have hm0 : 0 < min (x+T_cut) (T_cut-x):=lt_min (by linarith) (by linarith)
         refine ⟨k,?_,?_⟩
         · have : T_cut/((k:ℝ)+2) < x+T_cut:=by
             rw [div_lt_iff₀ (by positivity)]; first | linarith [(div_lt_iff₀ hm0).mp hk,mul_le_mul_of_nonneg_left (min_le_left (x+T_cut) (T_cut-x)) (Nat.cast_nonneg k : (0:ℝ)≤k)] | nlinarith [(div_lt_iff₀ hm0).mp hk,min_le_left (x+T_cut) (T_cut-x)]
           linarith
         · have : T_cut/((k:ℝ)+2) < T_cut-x:=by
             rw [div_lt_iff₀ (by positivity)]; first | linarith [(div_lt_iff₀ hm0).mp hk,mul_le_mul_of_nonneg_left (min_le_right (x+T_cut) (T_cut-x)) (Nat.cast_nonneg k : (0:ℝ)≤k)] | nlinarith [(div_lt_iff₀ hm0).mp hk,min_le_right (x+T_cut) (T_cut-x)]
           linarith
       · rintro ⟨k,h1,h2⟩; have : 0 < T_cut/((k:ℝ)+2):=div_pos hTcut_pos (by positivity); exact ⟨by linarith,by linarith⟩
     have hmono : Monotone (fun k:ℕ=>h88 m '' Icc (-T_cut+T_cut/(k+2:ℝ)) (T_cut-T_cut/(k+2:ℝ))) :=
       fun i j hij=>image_mono fun x hx=>by
         have : T_cut/((j:ℝ)+2)≤T_cut/((i:ℝ)+2) :=
           div_le_div_of_nonneg_left hTcut_pos.le (by positivity) (by exact_mod_cast (by omega : i+2≤j+2))
         exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
     rw [h183,image_iUnion]
     refine le_of_tendsto (tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall fun k=>?_)
     let a_k:=-T_cut+T_cut/(k+2:ℝ); let b_k:=T_cut-T_cut/(k+2:ℝ)
     have hTk : T_cut/((k:ℝ)+2)≤T_cut/2:=div_le_div_of_nonneg_left hTcut_pos.le (by positivity) (by linarith)
     have htk0 : 0 < T_cut/((k:ℝ)+2):=div_pos hTcut_pos (by positivity)
     have hab : a_k≤b_k:=by dsimp [a_k,b_k]; linarith
     rename_bvar z→z
     have hsub_oo : Icc a_k b_k⊆Ioo (-T_cut) T_cut:=fun x hx=>⟨by dsimp [a_k] at hx; linarith [hx.1],by dsimp [b_k] at hx; linarith [hx.2]⟩
     exact (D13 hab (fun t ht=>h128 m t (hsub_oo ht))
       ((h126 m).mono (hsub_oo.trans Ioo_subset_Icc_self))).trans (ENNReal.ofReal_le_ofReal
         (intervalIntegral.integral_mono_interval (by dsimp [a_k]; linarith) hab (by dsimp [b_k]; linarith)
           (ae_of_all _ fun _=>norm_nonneg _) (((h126 m).norm).intervalIntegrable_of_Icc (by linarith))))
   have h188 : ∀ m:Fin n,IntervalIntegrable (fun t=>‖z_br' m t‖) volume (-T_cut) T_cut:=fun m =>
     ((h126 m).norm).intervalIntegrable_of_Icc (by linarith)
   have hint_w : IntervalIntegrable (fun t:ℝ=>‖w₀ t‖^(1/(n:ℝ)-1)) volume (-T_cut) T_cut:=hw₀_cont.intervalIntegrable_of_Icc (by linarith [hTcut_pos])
   have h189 : IntervalIntegrable (fun t:ℝ=>C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))) volume (-T_cut) T_cut:=hw₀_err_cont.intervalIntegrable_of_Icc (by linarith [hTcut_pos])
   have hsum_int : IntervalIntegrable (fun t:ℝ=>∑ m:Fin n,‖z_br' m t‖) volume (-T_cut) T_cut :=
     (continuousOn_finset_sum Finset.univ fun m _=>(h126 m).norm).intervalIntegrable_of_Icc (by linarith [hTcut_pos])
   calc (μH[1] : Measure ℂ) (lemniscate p \ closedBall 0 (Λ*δ))
       ≤ ∑' m:Fin n,(μH[1] : Measure ℂ) (h88 m '' Ioo (-T_cut) T_cut):=(measure_mono h154).trans (measure_iUnion_le _)
     _≤∑ m:Fin n,ofReal (∫ t in (-T_cut)..T_cut,‖z_br' m t‖) :=
         (tsum_fintype _).le.trans (Finset.sum_le_sum fun m _=>h182 m)
     _=ofReal (∫ t in (-T_cut)..T_cut,∑ m:Fin n,‖z_br' m t‖):=by
         rw [← ENNReal.ofReal_sum_of_nonneg (fun m _=>intervalIntegral.integral_nonneg (by linarith)
           fun _ _=>norm_nonneg _),intervalIntegral.integral_finsetSum fun m _=>h188 m]
     _≤ofReal ((∫ t in (-T_cut)..T_cut,‖w₀ t‖^(1/(n:ℝ)-1)) +
           ∫ t in (-T_cut)..T_cut,C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))):=ENNReal.ofReal_le_ofReal (by
         rw [← intervalIntegral.integral_add hint_w h189]
         exact intervalIntegral.integral_mono_on (by linarith [hTcut_pos]) hsum_int
           (hint_w.add h189) h137)
 have h190 : ∀ t:ℝ,|t|≤T_cut→(2/π)*(π - |t|)≤‖(1:ℂ)+ei t‖:=fun t ht=>by
   rw [h27 t (ht.trans hTcut_lt_pi.le)]
   linarith [Real.mul_le_sin (by linarith [hTcut_lt_pi] : 0≤(π - |t|)/2) (by linarith [abs_nonneg t] : (π - |t|)/2≤π/2)]
 rename_bvar z→z
 have h191 : ∀ t:ℝ,|t|≤T_cut→(1/2)*‖(1:ℂ)+ei t‖≤‖w₀ t‖:=fun t ht=>by
   have h33:=norm_sub_norm_le ((1:ℂ)+ei t) (w₀ t); rw [norm_sub_rev] at h33
   linarith [h28 t ht,h31 t]
 have h192 : ∫ t in (-T_cut)..T_cut,C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))≤(h11/Λ)*δ:=by
   have h193 : IntervalIntegrable (fun t=>C_L*δ^4*π^(1+3/(n:ℝ))*(π - |t|)^(-1-3/(n:ℝ)))
       volume (-T_cut) T_cut:=IntervalIntegrable.const_mul
     (ContinuousOn.intervalIntegrable_of_Icc (by linarith) (((continuous_const.sub continuous_abs).continuousOn).rpow_const
       fun t ht=>Or.inl (by linarith [abs_le.mpr ht,hTcut_lt_pi] : (0:ℝ) < π - |t|).ne')) _
   have hmono:=intervalIntegral.integral_mono_on (by linarith) (hw₀_err_cont.intervalIntegrable_of_Icc (by linarith)) h193
     fun t ht=>by
       have hpi_t : 0 < (1/π)*(π - |t|):=mul_pos (one_div_pos.mpr Real.pi_pos) (by linarith [abs_le.mpr ht,hTcut_lt_pi])
       have h194 : (1/π)*(π - |t|)≤‖w₀ t‖:=by
         have e : (1/π)*(π - |t|)=(1/2)*((2/π)*(π - |t|)):=by ring
         linarith [h190 t (abs_le.mpr ht),h191 t (abs_le.mpr ht)]
       have h195 : -1-3/(n:ℝ)≤0:=by
         have h3n : (0:ℝ) < 3/(n:ℝ):=div_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
         linarith
       have hrp:=Real.rpow_le_rpow_of_nonpos hpi_t h194 h195
       rw [Real.mul_rpow (by positivity) (by linarith [abs_le.mpr ht,hTcut_lt_pi]),
         one_div,Real.inv_rpow Real.pi_pos.le,← Real.rpow_neg Real.pi_pos.le,show -(-1-3/(n:ℝ))=1+3/(n:ℝ) by ring] at hrp
       have hnn : 0≤C_L*δ^4:=mul_nonneg hCL (by positivity)
       calc C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))
           ≤ C_L*δ^4*(π^(1+3/(n:ℝ))*(π - |t|)^(-1-3/(n:ℝ))):=mul_le_mul_of_nonneg_left hrp hnn
         _=_:=by ring
   have hcm : ∫ u in (-T_cut)..T_cut,C_L*δ^4*π^(1+3/(n:ℝ))*(π - |u|)^(-1-3/(n:ℝ))=C_L*δ^4*π^(1+3/(n:ℝ)) * ∫ u in (-T_cut)..T_cut,(π - |u|)^(-1-3/(n:ℝ)):=intervalIntegral.integral_const_mul _ _
   have h198 : (3/4)*(Λ*δ)^n≤π-T_cut:=by
     have heq : π-T_cut=2*arcsin (h21/2):=by dsimp [T_cut]; ring
     have has:=Real.sin_le (Real.arcsin_nonneg.mpr (by linarith [h24] : 0≤h21/2))
     rw [Real.sin_arcsin (by linarith) (by linarith)] at has; linarith
   have h199 : -(3/(n:ℝ))≤0:=by
     have h3n : (0:ℝ) < 3/(n:ℝ):=div_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
     linarith
   have h200 : (π-T_cut)^(-(3/(n:ℝ)))≤(4/3:ℝ)^(3/(n:ℝ))*(Λ*δ)^(-3:ℝ) :=
     (Real.rpow_le_rpow_of_nonpos (by positivity) h198 h199).trans_eq (by
       rw [Real.mul_rpow (by norm_num) (pow_nonneg hΛδ_pos.le n),show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,
         Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num),neg_neg,← Real.rpow_natCast (Λ*δ) n,
         ← Real.rpow_mul hΛδ_pos.le]
       have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega); congr 2; field_simp [hn0] <;> ring)
   rename_bvar z→z
   have h1:=hmono.trans (hcm.trans_le (mul_le_mul_of_nonneg_left (D106 hTcut_pos.le hTcut_lt_pi (div_pos (by norm_num) (Nat.cast_pos.mpr (by omega)) : 0 < 3/(n:ℝ)))
     (mul_nonneg (mul_nonneg hCL (pow_nonneg hδ.le 4)) (Real.rpow_nonneg Real.pi_pos.le _))))
   have hid : δ^4*(Λ*δ)^(-3:ℝ)=δ/Λ^3:=by
     rw [show (-3:ℝ)=((-3:ℤ):ℝ) by norm_num,Real.rpow_intCast,zpow_neg,show (3:ℤ)=(3:ℕ) by norm_num,
       zpow_natCast,mul_pow]; field_simp [hδ.ne',hΛ_pos.ne'] <;> ring
   have hΛ3 : δ/Λ^3≤δ/Λ:=div_le_div_of_nonneg_left hδ.le hΛ_pos (le_self_pow₀ (by linarith) (by omega))
   have hn1 : (2:ℝ)≤8*(n:ℝ):=by linarith [show (1:ℝ)≤n by exact_mod_cast (by omega : 1≤n)]
   have h201 : 0≤C_L:=hCL
   calc ∫ t in (-T_cut)..T_cut,C_L*δ^4*‖w₀ t‖^(-1-3/(n:ℝ))
       ≤ C_L*δ^4*π^(1+3/(n:ℝ))*(2*(π-T_cut)^(-(3/(n:ℝ)))/(3/(n:ℝ))):=h1
     _≤C_L*δ^4*π^(1+3/(n:ℝ))*(2*((4/3:ℝ)^(3/(n:ℝ))*(Λ*δ)^(-3:ℝ))/(3/(n:ℝ))):=by gcongr
     _=2*C_L*π^(1+3/(n:ℝ))/(3/(n:ℝ))*(4/3:ℝ)^(3/(n:ℝ))*(δ/Λ^3):=by rw [← hid]; ring
     _≤2*C_L*π^(1+3/(n:ℝ))/(3/(n:ℝ))*(4/3:ℝ)^(3/(n:ℝ))*(δ/Λ):=by gcongr
     _≤8*(n:ℝ)*C_L*π^(1+3/(n:ℝ))/(3/(n:ℝ))*(4/3:ℝ)^(3/(n:ℝ))*(δ/Λ):=by gcongr
     _=(h11/Λ)*δ:=by dsimp [h11]; ring
 have h202 : T_cut-T_0≤2*(h4/Λ^2)*(Λ*δ)^n:=by
   have heq : T_cut-T_0=2*(arcsin ((Λ*δ)^n/2)-arcsin (h21/2)):=by dsimp [T_cut,T_0]; ring
   have hmvt:=(convex_Icc (h21/2) ((Λ*δ)^n/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
     (f:=arcsin) (f':=fun x=>1/√(1-x^2)) (C:=2)
     (fun x hx=>(Real.hasDerivAt_arcsin (by linarith [hx.1,h24] : -1 < x).ne' (by linarith [hx.2] : x < 1).ne).hasDerivWithinAt)
     (fun x hx=>by
       show ‖1/√(1-x^2)‖≤2
       have h203 : (1/2:ℝ)≤√(1-x^2):=by
         rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
         exact Real.sqrt_le_sqrt (by first | ((have hx0 : 0≤x:=(by linarith [hx.1,h24])); (have hx1 : x≤1/2:=(by linarith [hx.2])); linarith [mul_le_mul hx1 hx1 hx0 (by norm_num : (0:ℝ)≤1/2)]) | nlinarith [hx.1,hx.2])
       rw [Real.norm_of_nonneg (by positivity)]; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
     ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩
   rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(Λ*δ)^n/2-h21/2)] at hmvt
   have h204 : (Λ*δ)^n/2-h21/2=(1/2)*(h4/Λ^2)*(Λ*δ)^n:=by dsimp [h21]; ring
   linarith [(abs_le.mp hmvt).2]
 have h205 : ∫ t in T_0..T_cut,‖w₀ t‖^(1/(n:ℝ)-1)≤(4*h4/Λ)*δ:=by
   have h1:=intervalIntegral.integral_mono_on hT0_le_Tcut
     ((hw₀_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hT0_le_Tcut)
     (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>(2:ℝ)^(1-1/(n:ℝ))*(Λ*δ)^(1-(n:ℝ))) volume T_0 T_cut) fun t ht=>by
       have h195 : 1/(n:ℝ)-1≤0:=by
         have : 1/(n:ℝ)≤1:=div_le_one_of_le₀ (by exact_mod_cast (by omega : 1≤n)) (by positivity); linarith
       exact (Real.rpow_le_rpow_of_nonpos (by positivity) (h32 t (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)) h195).trans_eq (by
         rw [Real.mul_rpow (by norm_num) (pow_nonneg hΛδ_pos.le n),one_div,Real.inv_rpow (by norm_num),
           ← Real.rpow_neg (by norm_num),← Real.rpow_natCast (Λ*δ) n,← Real.rpow_mul hΛδ_pos.le]
         have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega); congr 2 <;> first | ring1 | (field_simp [hn0] <;> ring))
   rw [intervalIntegral.integral_const,smul_eq_mul] at h1
   have h14 : (2:ℝ)^(1-1/(n:ℝ))≤2:=by
     have h1n : 0≤1/(n:ℝ):=by positivity
     have h0:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : 1-1/(n:ℝ)≤1)
     rwa [Real.rpow_one] at h0
   have hh4 : 0≤h4:=by dsimp [h4]; linarith [hMQ_nn,hMμ_nn]
   have hmul:=mul_le_mul h202 (mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hΛδ_pos.le (1-(n:ℝ)))) (by positivity) (by positivity)
   rw [← Real.rpow_natCast (Λ*δ) n] at hmul
   have heq : (2*(h4/Λ^2)*(Λ*δ)^(n:ℝ))*(2*(Λ*δ)^(1-(n:ℝ)))=(4*h4/Λ)*δ:=by
     calc _=4*(h4/Λ^2)*((Λ*δ)^(n:ℝ)*(Λ*δ)^(1-(n:ℝ))):=by ring
       _=4*(h4/Λ^2)*(Λ*δ)^((n:ℝ)+(1-(n:ℝ))):=by rw [Real.rpow_add hΛδ_pos]
       _=(4*h4/Λ)*δ:=by rw [show (n:ℝ)+(1-(n:ℝ))=1 by ring,Real.rpow_one]; field_simp [hΛ_pos.ne'] <;> ring
   exact h1.trans (hmul.trans_eq heq)
 have h207 : ∫ t in (-T_cut)..(-T_0),‖w₀ t‖^(1/(n:ℝ)-1)≤(4*h4/Λ)*δ:=by
   have heq : ∫ t in (-T_cut)..(-T_0),‖w₀ t‖^(1/(n:ℝ)-1)=∫ t in T_0..T_cut,‖w₀ t‖^(1/(n:ℝ)-1):=by
     rw [← intervalIntegral.integral_comp_neg]
     refine intervalIntegral.integral_congr fun t _=>?_
     show ‖w₀ (-t)‖^(1/(n:ℝ)-1)=‖w₀ t‖^(1/(n:ℝ)-1)
     have h208 : w₀ (-t)=starRingEnd ℂ (w₀ t):=by
       show (R:ℂ)+exp (((-t:ℝ):ℂ)*I)=starRingEnd ℂ ((R:ℂ)+exp ((t:ℂ)*I))
       rw [map_add,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
       congr 2; ring
     first | rw [h208,Complex.norm_conj] | (rw [h208]; simp)
   exact heq ▸ h205
 have h209 : ∫ t in (-T_0)..T_0,‖w₀ t‖^(1/(n:ℝ)-1) ≤
     (∫ t in (-T_0)..T_0,‖(1:ℂ)+ei t‖^(1/(n:ℝ)-1))+(h10/Λ)*δ:=by
   have hi_w : IntervalIntegrable (fun t:ℝ=>‖w₀ t‖^(1/(n:ℝ)-1)) volume (-T_0) T_0:=(hw₀_cont.mono (Icc_subset_Icc (by linarith) hT0_le_Tcut)).intervalIntegrable_of_Icc (by linarith)
   have hi_1e : IntervalIntegrable (fun t=>‖(1:ℂ)+ei t‖^(1/(n:ℝ)-1)) volume (-T_0) T_0 :=
     ContinuousOn.intervalIntegrable_of_Icc (by linarith) ((((by dsimp [ei]; fun_prop : Continuous fun x:ℝ=>(1:ℂ)+ei x).norm).continuousOn).rpow_const
       fun t ht=>Or.inl (show (0:ℝ) < ‖(1:ℂ)+ei t‖ from by
         have:=h190 t ((abs_le.mpr ht).trans hT0_le_Tcut)
         have : 0 < π - |t|:=by linarith [abs_le.mpr ht,hT0_le_Tcut,hTcut_lt_pi]
         linarith [show 0 < (2/π)*(π - |t|) by positivity]).ne')
   have h211 : IntervalIntegrable (fun t =>
       (1-1/(n:ℝ))*M_μ*δ^n*π^(2-1/(n:ℝ))*(π - |t|)^(-1-(1-1/(n:ℝ)))) volume (-T_0) T_0 :=
     ContinuousOn.intervalIntegrable_of_Icc (by linarith) (continuousOn_const.mul (((continuous_const.sub continuous_abs).continuousOn).rpow_const
       fun t ht=>Or.inl (by linarith [abs_le.mpr ht,hT0_le_Tcut,hTcut_lt_pi] : (0:ℝ) < π - |t|).ne'))
   have hmono:=intervalIntegral.integral_mono_on (by linarith) hi_w (hi_1e.add h211) fun t ht=>by
     have h212:=(abs_le.mpr ht).trans hT0_le_Tcut
     have hpi_t : 0 < π - |t|:=by linarith [h212,hTcut_lt_pi]
     let a_t:ℝ:=(1/π)*(π - |t|)
     have h213 : 0 < a_t:=by dsimp [a_t]; positivity
     have e : (2/π)*(π - |t|)=2*a_t:=by dsimp [a_t]; ring
     have hat1 : a_t≤‖(1:ℂ)+ei t‖:=by linarith [h190 t h212,h213,e]
     rename_bvar z→z
     have hat2 : a_t≤‖w₀ t‖:=by linarith [h190 t h212,h191 t h212,e]
     have hmvt:=(convex_Icc a_t (max ‖w₀ t‖ ‖(1:ℂ)+ei t‖)).norm_image_sub_le_of_norm_hasDerivWithin_le
       (f:=fun x:ℝ=>x^(1/(n:ℝ)-1)) (f':=fun x:ℝ=>(1/(n:ℝ)-1)*x^(1/(n:ℝ)-2)) (C:=(1-1/(n:ℝ))*a_t^(1/(n:ℝ)-2))
       (fun x hx=>(Real.hasDerivAt_rpow_const (p:=1/(n:ℝ)-1) (Or.inl (lt_of_lt_of_le h213 hx.1).ne')).hasDerivWithinAt.congr_deriv (by first | (congr 2; ring) | (rw [show 1/(n:ℝ)-1-1=1/(n:ℝ)-2 by ring])))
       (fun x hx=>by
         have h1n : 1/(n:ℝ)≤1:=div_le_one_of_le₀ (by exact_mod_cast (by omega : 1≤n)) (by positivity)
         have hrp:=Real.rpow_le_rpow_of_nonpos h213 hx.1 (by linarith : 1/(n:ℝ)-2≤0)
         show ‖(1/(n:ℝ)-1)*x^(1/(n:ℝ)-2)‖≤(1-1/(n:ℝ))*a_t^(1/(n:ℝ)-2)
         rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (by linarith),neg_sub,abs_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le h213 hx.1).le _)]
         exact mul_le_mul_of_nonneg_left hrp (by linarith))
       ⟨hat1,le_max_right _ _⟩
       ⟨hat2,le_max_left _ _⟩
     rw [Real.norm_eq_abs,Real.norm_eq_abs] at hmvt
     have h214 : |‖w₀ t‖-‖(1:ℂ)+ei t‖|≤M_μ*δ^n:=by
       have h1:=norm_sub_norm_le (w₀ t) ((1:ℂ)+ei t); have h2:=norm_sub_norm_le ((1:ℂ)+ei t) (w₀ t)
       have h3:=h31 t; have h3':=h3; rw [norm_sub_rev] at h3'; exact abs_le.mpr ⟨by linarith,by linarith⟩
     have h215 : a_t^(1/(n:ℝ)-2)=π^(2-1/(n:ℝ))*(π - |t|)^(-1-(1-1/(n:ℝ))):=by
       dsimp [a_t]; rw [Real.mul_rpow (by positivity) hpi_t.le,one_div,Real.inv_rpow Real.pi_pos.le,
         ← Real.rpow_neg Real.pi_pos.le]; congr 2 <;> ring
     have h216 : 0≤1-1/(n:ℝ):=by
       have : 1/(n:ℝ)≤1:=div_le_one_of_le₀ (by exact_mod_cast (by omega : 1≤n)) (by positivity); linarith
     have h217 : (1-1/(n:ℝ))*a_t^(1/(n:ℝ)-2) * |‖w₀ t‖-‖(1:ℂ)+ei t‖| ≤
         (1-1/(n:ℝ))*M_μ*δ^n*π^(2-1/(n:ℝ))*(π - |t|)^(-1-(1-1/(n:ℝ))):=by
       rw [h215]
       calc _≤(1-1/(n:ℝ))*(π^(2-1/(n:ℝ))*(π - |t|)^(-1-(1-1/(n:ℝ))))*(M_μ*δ^n):=by gcongr
         _=_:=by ring
     linarith [(abs_le.mp hmvt).2]
   rw [intervalIntegral.integral_add hi_1e h211,intervalIntegral.integral_const_mul] at hmono
   have h1n_pos : 0 < 1-1/(n:ℝ):=by
     have : 1/(n:ℝ)≤1/3:=div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn); linarith
   have h218 : (Λ*δ)^n≤π-T_0:=by
     have heq : π-T_0=2*arcsin ((Λ*δ)^n/2):=by dsimp [T_0]; ring
     have has:=Real.sin_le (Real.arcsin_nonneg.mpr (by positivity : 0≤(Λ*δ)^n/2))
     rw [Real.sin_arcsin (by linarith) (by linarith)] at has; linarith
   rename_bvar z→z
   have h200 : (π-T_0)^(-(1-1/(n:ℝ)))≤(Λ*δ)^(1-(n:ℝ)) :=
     (Real.rpow_le_rpow_of_nonpos (pow_pos hΛδ_pos n) h218 (by linarith)).trans_eq (by
       rw [← Real.rpow_natCast (Λ*δ) n,← Real.rpow_mul hΛδ_pos.le]
       have hn0 : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega); congr 1; field_simp [hn0] <;> ring)
   have h1:=mul_le_mul_of_nonneg_left (D106 hT0_pos.le (hT0_le_Tcut.trans_lt hTcut_lt_pi) h1n_pos)
     (by positivity : 0≤(1-1/(n:ℝ))*M_μ*δ^n*π^(2-1/(n:ℝ)))
   have h219 : π^(2-1/(n:ℝ))≤π^2:=by
     simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
       (by linarith [show (0:ℝ)≤1/(n:ℝ) by positivity] : (2:ℝ)-1/(n:ℝ)≤2)
   have hid : δ^n*(Λ*δ)^(1-(n:ℝ))=δ/Λ^(n-1):=by
     rw [← Real.rpow_natCast δ n,show (1-(n:ℝ))=-((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]; ring,
       Real.rpow_neg hΛδ_pos.le,Real.rpow_natCast,Real.rpow_natCast,mul_pow,
       show δ^n=δ*δ^(n-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]]
     field_simp [(pow_pos hδ (n-1)).ne',(pow_pos hΛ_pos (n-1)).ne'] <;> ring
   have hΛn1 : δ/Λ^(n-1)≤δ/Λ:=div_le_div_of_nonneg_left hδ.le hΛ_pos (le_self_pow₀ (by linarith) (by omega))
   have hgen : ∀ a M D P X:ℝ,a≠0→a*M*D*P*(2*X/a)=2*M*P*(D*X):=fun a M D P X ha=>by
     rw [div_eq_mul_inv]; linear_combination (2*M*D*P*X)*(mul_inv_cancel₀ ha)
   rename_bvar z→z
   have h220 : (1-1/(n:ℝ))*M_μ*δ^n*π^(2-1/(n:ℝ)) *
       ∫ t in (-T_0)..T_0,(π - |t|)^(-1-(1-1/(n:ℝ)))≤(h10/Λ)*δ:=by
     calc _≤_:=h1
       _=2*M_μ*π^(2-1/(n:ℝ))*(δ^n*(π-T_0)^(-(1-1/(n:ℝ)))):=hgen _ _ _ _ _ h1n_pos.ne'
       _≤2*M_μ*π^2*(δ^n*(Λ*δ)^(1-(n:ℝ))):=mul_le_mul (mul_le_mul_of_nonneg_left h219 (by linarith [hMμ_nn]))
         (mul_le_mul_of_nonneg_left h200 (pow_nonneg hδ.le n))
         (mul_nonneg (pow_nonneg hδ.le n) (Real.rpow_nonneg (by linarith [h218,pow_pos hΛδ_pos n]) _)) (mul_nonneg (by linarith [hMμ_nn]) (by positivity))
       _=2*M_μ*π^2*(δ/Λ^(n-1)):=by rw [hid]
       _≤2*M_μ*π^2*(δ/Λ):=by gcongr
       _≤(h10/Λ)*δ:=by
         dsimp [h10]
         calc _≤(2*M_μ*π^2+1)*(δ/Λ):=by gcongr; linarith
           _=_:=by ring
   linarith
 rename_bvar z→z
 have h221 : ∫ t in (-T_cut)..T_cut,‖w₀ t‖^(1/(n:ℝ)-1) =
     (∫ t in (-T_cut)..(-T_0),‖w₀ t‖^(1/(n:ℝ)-1))+(∫ t in (-T_0)..T_0,‖w₀ t‖^(1/(n:ℝ)-1)) +
     (∫ t in T_0..T_cut,‖w₀ t‖^(1/(n:ℝ)-1)):=by
   have hi1 : IntervalIntegrable (fun t:ℝ=>‖w₀ t‖^(1/(n:ℝ)-1)) volume (-T_cut) (-T_0):=(hw₀_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
   have hi2 : IntervalIntegrable (fun t:ℝ=>‖w₀ t‖^(1/(n:ℝ)-1)) volume (-T_0) T_0:=(hw₀_cont.mono (Icc_subset_Icc (by linarith) hT0_le_Tcut)).intervalIntegrable_of_Icc (by linarith)
   have hi3 : IntervalIntegrable (fun t:ℝ=>‖w₀ t‖^(1/(n:ℝ)-1)) volume T_0 T_cut:=(hw₀_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hT0_le_Tcut
   rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
 have h224:=(D30 (by omega : 2≤n) hΛδ_pos (by linarith)).2.2
 rw [h224,← ENNReal.ofReal_add
   (intervalIntegral.integral_nonneg (by linarith [hT0_pos]) fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
   (by dsimp [C_out]; positivity)]
 refine houter_sum_int.trans (ENNReal.ofReal_le_ofReal ?_)
 have h225 : (4*h4/Λ)*δ+(h10/Λ)*δ+(4*h4/Λ)*δ+(h11/Λ)*δ≤(C_out/Λ)*δ:=by
   dsimp [C_out]
   calc _=(4*h4+h10+4*h4+h11)*(δ/Λ):=by ring
     _≤(8*h4+h11+h10+64)*(δ/Λ):=mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le hΛ_pos.le)
     _=_:=by ring
 linarith [h221,h207,h209,h205,h192,h225]
private lemma D108 (L : Multiset ℂ)
   (hL : ∀ r∈L,‖r‖≤1) (j:ℕ) :
   ‖(L.map fun r=>X-C r).prod.coeff j‖≤(2:ℝ)^L.card:=by
 induction L using Multiset.induction_on generalizing j with
 | empty =>
   simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,pow_zero,Polynomial.coeff_one]
   split_ifs <;> norm_num
 | @cons a s ih =>
   have ha : ‖a‖≤1:=hL a (Multiset.mem_cons_self a s)
   have hs : ∀ r∈s,‖r‖≤1:=fun r hr=>hL r (Multiset.mem_cons_of_mem hr)
   rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ]
   set P:ℂ[X]:=(s.map fun r=>X-C r).prod
   rw [sub_mul,coeff_sub,Polynomial.coeff_C_mul]
   cases j with
   | zero =>
     rw [Polynomial.coeff_X_mul_zero,zero_sub,norm_neg,norm_mul]
     calc ‖a‖*‖P.coeff 0‖≤1*(2:ℝ)^s.card:=mul_le_mul ha (ih hs 0) (norm_nonneg _) zero_le_one
       _≤(2:ℝ)^s.card*2:=by linarith [pow_nonneg (by norm_num : (0:ℝ)≤2) s.card]
   | succ k =>
     rw [Polynomial.coeff_X_mul]
     refine (norm_sub_le _ _).trans ?_
     rw [norm_mul]
     have h1:=ih hs k
     have h2:=mul_le_mul ha (ih hs (k+1)) (norm_nonneg _) zero_le_one
     linarith
private lemma D109 {n:ℕ} (hn : 3≤n) (c:ℕ→ℂ) :
   let Q:ℂ[X]:=X^n+∑ j∈Ico 1 (n-1),C (c j)*X^j
   Q.Monic∧Q.natDegree=n∧Q.coeff 0=0∧Q.coeff (n-1)=0 ∧
     ∀ j∈Finset.Ico 1 (n-1),Q.coeff j=c j:=by
 intro Q
 have h0 : (∑ j∈Ico 1 (n-1),C (c j)*X^j).natDegree < n:=by
   refine (natDegree_sum_le _ _).trans_lt ?_
   rw [Finset.fold_max_lt]
   exact ⟨by omega,fun j hj=>(natDegree_C_mul_X_pow_le _ j).trans_lt (by have:=(Finset.mem_Ico.mp hj).2; omega)⟩
 have h1 : Q.Monic:=(Polynomial.monic_X_pow n).add_of_left (by
   rw [degree_eq_natDegree (Polynomial.monic_X_pow n).ne_zero,Polynomial.natDegree_X_pow]
   exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h0))
 have h2 : Q.natDegree=n:=(Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using h0)).trans (Polynomial.natDegree_X_pow n)
 have h3 : ∀ j < n,Q.coeff j=∑ i∈Ico 1 (n-1),if j=i then c i else 0:=fun j hj=>by
   dsimp [Q]; rw [coeff_add,Polynomial.coeff_X_pow,if_neg hj.ne,zero_add,finsetSum_coeff]
   refine Finset.sum_congr rfl fun i _=>?_
   rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]; split_ifs with h <;> simp [h]
 refine ⟨h1,h2,?_,?_,?_⟩
 · rw [h3 0 (by omega)]; exact Finset.sum_eq_zero fun i hi=>if_neg (by have:=(Finset.mem_Ico.mp hi).1; omega)
 · rw [h3 (n-1) (by omega)]; exact Finset.sum_eq_zero fun i hi=>if_neg (by have:=(Finset.mem_Ico.mp hi).2; omega)
 · intro j hj; rw [h3 j (by have:=(Finset.mem_Ico.mp hj).2; omega),Finset.sum_eq_single j (fun i _ hne=>if_neg hne.symm) (fun h=>absurd hj h),if_pos rfl]
set_option maxHeartbeats 1600000 in
private lemma D110 :
   OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1:=by
 intro n hn
 by_contra hneg
 push_neg at hneg
 choose p₀ hp₀_m hp₀_d hp₀_c hp₀_cv hp₀_near hp₀_gt using
   fun k:ℕ=>hneg (1/((k:ℝ)+1)) (by positivity)
 have h4 : ∀ K₀:ℕ,∀ ε > 0,∃ K:ℕ,∀ k≥K,1/(((k+K₀:ℕ):ℝ)+1) < ε:=fun K₀ ε hε=>by
   obtain ⟨K,hK⟩:=exists_nat_gt (1/ε)
   refine ⟨K,fun k hk=>?_⟩
   have h1 : (K:ℝ)≤((k+K₀:ℕ):ℝ):=by exact_mod_cast hk.trans (Nat.le_add_right k K₀)
   have h2 : 1/ε < ((k+K₀:ℕ):ℝ)+1:=by linarith
   exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp h2 |> fun h=>by linarith)
 have hp₀_0_lim : Tendsto (fun k=>(p₀ k).eval 0) atTop (𝓝 (-1:ℂ)):=Metric.tendsto_nhds.mpr fun ε hε=>by
   obtain ⟨K,hK⟩:=h4 0 ε hε
   refine eventually_atTop.mpr ⟨K,fun k hk=>?_⟩
   rw [dist_eq_norm,← Polynomial.coeff_zero_eq_eval_zero,
     ← show (X^n-1:ℂ[X]).coeff 0=-1 by simp [Polynomial.coeff_X_pow,show ¬(0=n) by omega]]
   exact (hp₀_near k 0 (by omega)).trans (by simpa using hK k hk)
 obtain ⟨K₀,hK₀⟩:=eventually_atTop.mp ((Metric.tendsto_nhds.mp hp₀_0_lim) (1/4) (by norm_num))
 let p₁:ℕ→ℂ[X]:=fun k=>p₀ (k+K₀)
 rename_bvar z→z
 have h5 : ∀ k,3/4≤‖(p₁ k).eval 0‖∧‖(p₁ k).eval 0‖≤5/4:=fun k=>by
   have h:=hK₀ (k+K₀) (Nat.le_add_left K₀ k); rw [dist_eq_norm] at h
   have h6:=norm_sub_norm_le (-1:ℂ) ((p₁ k).eval 0); have h7:=norm_sub_norm_le ((p₁ k).eval 0) (-1:ℂ)
   rw [norm_neg,norm_one] at h6 h7; rw [norm_sub_rev] at h6; exact ⟨by linarith,by linarith⟩
 let R_k:ℕ→ℝ:=fun k=>‖(p₁ k).eval 0‖
 have h8 : ∀ k,1/2≤R_k k∧R_k k≤2:=fun k=>⟨by linarith [(h5 k).1],by linarith [(h5 k).2]⟩
 have hRk_lim : Tendsto R_k atTop (𝓝 1):=by
   simpa [R_k,norm_neg,norm_one] using (hp₀_0_lim.comp (tendsto_add_atTop_nat K₀)).norm
 let u₀:ℕ→ℂ:=fun k=>-((p₁ k).eval 0)/(R_k k:ℂ)
 have h9 : ∀ k,‖u₀ k‖=1:=fun k=>by
   dsimp [u₀,R_k]; have hpos : 0 < ‖(p₁ k).eval 0‖:=by linarith [(h5 k).1]
   rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hpos.le,div_self hpos.ne']
 rename_bvar z→z
 have hu₀_lim : Tendsto u₀ atTop (𝓝 1):=by
   have h:=(hp₀_0_lim.comp (tendsto_add_atTop_nat K₀)).neg.div
     (Complex.continuous_ofReal.continuousAt.tendsto.comp hRk_lim) one_ne_zero
   have h' : Tendsto (fun k=>-(p₁ k).eval 0/(R_k k:ℂ)) atTop _:=h
   simpa [u₀] using h'
 let β:ℕ→ℂ:=fun k=>((u₀ k)⁻¹)^((n:ℂ)⁻¹)
 have h10 : ∀ k,(β k)^n=(u₀ k)⁻¹:=fun k=>Complex.cpow_nat_inv_pow _ (by omega : n≠0)
 have h11 : ∀ k,‖β k‖=1:=fun k=>(pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : n≠0)).mp
   (by rw [← norm_pow,h10 k,norm_inv,h9 k,inv_one,one_pow])
 have hβ_lim : Tendsto β atTop (𝓝 1):=by
   have hcp : ContinuousAt (fun w:ℂ=>w^((n:ℂ)⁻¹)) 1 :=
     Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simp; positivity)
   have h:=hcp.tendsto.comp (show Tendsto (fun k=>(u₀ k)⁻¹) atTop (𝓝 1) by simpa using hu₀_lim.inv₀ one_ne_zero)
   have h' : Tendsto (fun k=>((u₀ k)⁻¹)^((n:ℂ)⁻¹)) atTop _:=h
   simpa [β,Complex.one_cpow] using h'
 let p:ℕ→ℂ[X]:=fun k=>D16 n (p₁ k) (β k)
 rename_bvar z→z
 have h12 : ∀ k,(p k).Monic∧(p k).natDegree=n∧(p k).coeff (n-1)=0 ∧
     (∀ c:ℂ,(p k).derivative.IsRoot c→‖(p k).eval c‖≤1) ∧
     lemniscateLength (X^n-1:ℂ[X]) < lemniscateLength (p k):=fun k=>by
   have hpr:=D19 (by omega : 2≤n) (hp₀_m (k+K₀)) (hp₀_d (k+K₀))
     (hp₀_c (k+K₀)) (hp₀_cv (k+K₀)) (h11 k)
   exact ⟨hpr.1,hpr.2.1,hpr.2.2.1,hpr.2.2.2.1,by rw [hpr.2.2.2.2]; exact hp₀_gt (k+K₀)⟩
 have h13 : ∀ k,(p k).eval 0=-(R_k k:ℂ):=fun k=>by
   dsimp [p]; rw [D17,mul_zero,h10 k]
   have h14 : u₀ k≠0:=norm_pos_iff.mp (by rw [h9 k]; norm_num)
   have h15 : (R_k k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by linarith [(h8 k).1])
   rw [show (p₁ k).eval 0=-(R_k k:ℂ)*u₀ k by dsimp [u₀]; field_simp [h15] <;> ring]
   field_simp [h14] <;> ring
 have h16 : ∀ j < n-1,Tendsto (fun k=>(p k).coeff j) atTop (𝓝 ((X^n-1:ℂ[X]).coeff j)):=fun j hj=>by
   have h17 : Tendsto (fun k=>(p₁ k).coeff j) atTop (𝓝 ((X^n-1:ℂ[X]).coeff j)) :=
     Metric.tendsto_nhds.mpr fun ε hε=>by
       obtain ⟨K,hK⟩:=h4 K₀ ε hε
       refine eventually_atTop.mpr ⟨K,fun k hk=>?_⟩
       rw [dist_eq_norm]; exact (hp₀_near (k+K₀) j hj).trans (by simpa using hK k hk)
   have h18 : ∀ k,β k≠0:=fun k=>norm_pos_iff.mp (by rw [h11 k]; norm_num)
   show Tendsto (fun k=>(D16 n (p₀ (k+K₀)) (β k)).coeff j) atTop _
   simp_rw [fun k=>D18 (hp₀_m (k+K₀)) (hp₀_d (k+K₀)) (h18 k) j]
   refine Tendsto.congr (f₁:=fun k=>β k^(n-j)*(p₁ k).coeff j) (fun k=>?_) (by simpa using (hβ_lim.pow (n-j)).mul h17)
   have e : β k^n=β k^(n-j)*β k^j:=by rw [← pow_add]; congr 1; omega
   show β k^(n-j)*(p₁ k).coeff j=β k^n*(β k)⁻¹^j*(p₀ (k+K₀)).coeff j
   rw [e,mul_assoc (β k^(n-j)),← mul_pow,mul_inv_cancel₀ (h18 k),one_pow,mul_one]
 have h19 : ∀ k,p k=C (-(R_k k:ℂ))+X^n +
     ∑ j∈Ico 1 (n-1),C ((p k).coeff j)*X^j:=fun k=>by
   apply Polynomial.funext; intro z
   rw [Polynomial.eval_eq_sum_range' ((h12 k).2.1 ▸ Nat.lt_succ_self n),
     Finset.sum_range_succ,← (h12 k).2.1,(h12 k).1.coeff_natDegree,one_mul,
     (h12 k).2.1,show n=(n-1)+1 by omega,Finset.sum_range_succ,
     (h12 k).2.2.1,zero_mul,add_zero,add_comm,Nat.sub_add_cancel (by omega : 1≤n),
     show range (n-1)=insert 0 (Finset.Ico 1 (n-1)) by ext j; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]; omega,
     Finset.sum_insert (by simp),pow_zero,mul_one,Polynomial.coeff_zero_eq_eval_zero,h13 k]
   simp [eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]; ring
 have h20 : ∀ k (z:ℂ),(p k).derivative.eval z =
     (n:ℂ)*z^(n-1)+∑ j∈Ico 1 (n-1),(j:ℂ)*(p k).coeff j*z^(j-1):=fun k z=>by
   conv_lhs=>rw [h19 k,Polynomial.derivative_add,Polynomial.derivative_add,Polynomial.derivative_C,zero_add,
     derivative_X_pow,Polynomial.derivative_sum]
   simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,
     eval_finsetSum,Polynomial.derivative_C_mul,derivative_X_pow]
   congr 1; exact Finset.sum_congr rfl fun j _=>by ring
 have h21 : ∀ k,(p k).derivative.natDegree=n-1:=fun k=>by
   rw [Polynomial.natDegree_derivative,(h12 k).2.1]
 rename_bvar z→z
 have h22 : ∀ k,(p k).derivative.leadingCoeff=(n:ℂ):=fun k=>by
   have h23:=(h12 k).2.1
   have hp_m:=(h12 k).1
   rw [leadingCoeff,h21 k,coeff_derivative,
     show n-1+1=n by omega,← h23,hp_m.coeff_natDegree,one_mul,h23]
   have heq : ((n-1:ℕ):ℂ)+1=(n:ℂ):=by exact_mod_cast (by omega : n-1+1=n)
   exact heq
 have h25 : ∀ k,Multiset.card (p k).derivative.roots=n-1:=fun k=>by
   have hsp:=IsAlgClosed.splits ((p k).derivative)
   rw [Polynomial.splits_iff_card_roots.mp hsp,h21 k]
 have h27 : ∀ k,((p k).derivative.roots.toFinset.image norm).Nonempty:=fun k=>by
   have h28 : 0 < Multiset.card (p k).derivative.roots:=by rw [h25 k]; omega
   obtain ⟨r,hr⟩:=Multiset.card_pos_iff_exists_mem.mp h28
   exact ⟨‖r‖,Finset.mem_image.mpr ⟨r,Multiset.mem_toFinset.mpr hr,rfl⟩⟩
 let δ_k:ℕ→ℝ:=fun k=>((p k).derivative.roots.toFinset.image norm).max' (h27 k)
 have h29 : ∀ k,∃ c,(p k).derivative.IsRoot c∧‖c‖=δ_k k:=fun k=>by
   have h30:=Finset.max'_mem _ (h27 k)
   obtain ⟨c,hc,hcn⟩:=Finset.mem_image.mp h30
   have hne : (p k).derivative≠0:=by
     intro h0; have:=h22 k; rw [h0,Polynomial.leadingCoeff_zero] at this
     exact (Nat.cast_ne_zero.mpr (by omega) : (n:ℂ)≠0) this.symm
   exact ⟨c,(Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp hc),hcn⟩
 choose c_max hc_max_root hc_max_norm using h29
 rename_bvar z→z
 have hroot_le_δ : ∀ k c,(p k).derivative.IsRoot c→‖c‖≤δ_k k:=fun k c hc=>by
   have hne : (p k).derivative≠0:=by
     intro h0; have:=h22 k; rw [h0,Polynomial.leadingCoeff_zero] at this
     exact (Nat.cast_ne_zero.mpr (by omega) : (n:ℂ)≠0) this.symm
   have h30 : c∈(p k).derivative.roots.toFinset :=
     Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hc)
   exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨c,h30,rfl⟩)
 have hδ_nn : ∀ k,0≤δ_k k:=fun k=>by rw [← hc_max_norm k]; exact norm_nonneg _
 have hδ_lim : Tendsto δ_k atTop (𝓝 0):=by
   let M_c:ℕ→ℝ:=fun k=>∑ j∈Ico 1 (n-1),(j:ℝ)*‖(p k).coeff j‖
   have h32 : Tendsto M_c atTop (𝓝 0):=by
     have h33 : Tendsto (fun k=>∑ j∈Ico 1 (n-1),(j:ℝ)*‖(p k).coeff j‖) atTop
         (𝓝 (∑ j∈Ico 1 (n-1),(j:ℝ)*‖((X^n-1:ℂ[X]).coeff j)‖)):=by
       refine tendsto_finset_sum _ fun j hj=>?_
       have hj_mem:=Finset.mem_Ico.mp hj
       exact tendsto_const_nhds.mul (h16 j hj_mem.2).norm
     have h0 : ∑ j∈Ico 1 (n-1),(j:ℝ)*‖((X^n-1:ℂ[X]).coeff j)‖=0:=by
       refine Finset.sum_eq_zero fun j hj=>?_
       have hj_mem:=Finset.mem_Ico.mp hj
       have hc : (X^n-1:ℂ[X]).coeff j=0:=by
         simp [Polynomial.coeff_X_pow,Polynomial.coeff_one,show j≠n by omega,show j≠0 by omega]
       rw [hc,norm_zero,mul_zero]
     rwa [h0] at h33
   have hδ_pow_le : ∀ k,(n:ℝ)*(δ_k k)^(n-1)≤M_c k*max 1 ((δ_k k)^(n-2)):=by
     intro k
     have h0:=hc_max_root k
     rw [IsRoot,h20 k (c_max k)] at h0
     have heq : (n:ℂ)*(c_max k)^(n-1) =
         -∑ j∈Ico 1 (n-1),(j:ℂ)*(p k).coeff j*(c_max k)^(j-1):=by
       linear_combination h0
     have hnorm : (n:ℝ)*(δ_k k)^(n-1) ≤
         ∑ j∈Ico 1 (n-1),(j:ℝ)*‖(p k).coeff j‖*(δ_k k)^(j-1):=by
       calc (n:ℝ)*(δ_k k)^(n-1)=‖(n:ℂ)*(c_max k)^(n-1)‖:=by
             rw [norm_mul,Complex.norm_natCast,norm_pow,hc_max_norm k]
         _=‖-∑ j∈Ico 1 (n-1),(j:ℂ)*(p k).coeff j*(c_max k)^(j-1)‖:=by rw [heq]
         _=‖∑ j∈Ico 1 (n-1),(j:ℂ)*(p k).coeff j*(c_max k)^(j-1)‖:=norm_neg _
         _≤∑ j∈Ico 1 (n-1),‖(j:ℂ)*(p k).coeff j*(c_max k)^(j-1)‖:=norm_sum_le _ _
         _=∑ j∈Ico 1 (n-1),(j:ℝ)*‖(p k).coeff j‖*(δ_k k)^(j-1):=by
             refine Finset.sum_congr rfl fun j _=>?_
             rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,hc_max_norm k]
     have h34 : ∀ j∈Finset.Ico 1 (n-1),
         (j:ℝ)*‖(p k).coeff j‖*(δ_k k)^(j-1) ≤
           (j:ℝ)*‖(p k).coeff j‖*max 1 ((δ_k k)^(n-2)):=fun j hj=>by
       have hj_mem:=Finset.mem_Ico.mp hj
       have h35 : (δ_k k)^(j-1)≤ max 1 ((δ_k k)^(n-2)):=by
         rcases le_or_gt (δ_k k) 1 with hle1 | hgt1
         · exact (pow_le_one₀ (hδ_nn k) hle1).trans (le_max_left _ _)
         · exact (pow_le_pow_right₀ hgt1.le (by omega : j-1≤n-2)).trans (le_max_right _ _)
       gcongr
     calc (n:ℝ)*(δ_k k)^(n-1)≤∑ j∈Ico 1 (n-1),(j:ℝ)*‖(p k).coeff j‖*max 1 ((δ_k k)^(n-2)) :=
           hnorm.trans (Finset.sum_le_sum h34)
       _=M_c k*max 1 ((δ_k k)^(n-2)):=by dsimp [M_c]; rw [← Finset.sum_mul]
   rw [Metric.tendsto_nhds]
   intro ε hε
   let η:ℝ:=min 1 ((n:ℝ)*(min 1 ε)^(n-1))/2
   have hη_pos : 0 < η:=by positivity
   rename_bvar z→z
   obtain ⟨K,hK⟩:=eventually_atTop.mp ((Metric.tendsto_nhds.mp h32) η hη_pos)
   refine eventually_atTop.mpr ⟨K,fun k hk=>?_⟩
   have hMc_lt : M_c k < η:=lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hK k hk)
   have h36 : M_c k < 1/2:=hMc_lt.trans_le (by dsimp [η]; linarith [min_le_left 1 ((n:ℝ)*(min 1 ε)^(n-1))])
   have hδ_le1 : δ_k k≤1:=by
     by_contra hgt; rw [not_le] at hgt
     have h37 : max 1 ((δ_k k)^(n-2))=(δ_k k)^(n-2) :=
       max_eq_right (one_le_pow₀ hgt.le)
     have h1:=hδ_pow_le k
     rw [h37,show (δ_k k)^(n-1)=δ_k k*(δ_k k)^(n-2) by
       rw [← pow_succ']; congr 1; omega] at h1
     have h38 : 0 < (δ_k k)^(n-2):=pow_pos (by linarith) _
     have h2 : (n:ℝ)*δ_k k≤M_c k:=(mul_le_mul_iff_of_pos_right h38).mp (by linarith)
     have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
     linarith [mul_le_mul_of_nonneg_right hn1 (hδ_nn k)]
   have h40 : max 1 ((δ_k k)^(n-2))=1:=max_eq_left (pow_le_one₀ (hδ_nn k) hδ_le1)
   have h1:=hδ_pow_le k
   rw [h40,mul_one] at h1
   rename_bvar z→z
   have h41 : (δ_k k)^(n-1) < (min 1 ε)^(n-1):=by
     have hη2 : η≤(n:ℝ)*(min 1 ε)^(n-1):=by
       dsimp [η]; have hx : 0≤(n:ℝ)*(min 1 ε)^(n-1):=(by positivity); linarith [min_le_right 1 ((n:ℝ)*(min 1 ε)^(n-1)),le_min zero_le_one hx]
     have hlt : (n:ℝ)*(δ_k k)^(n-1) < (n:ℝ)*(min 1 ε)^(n-1):=by linarith
     exact (mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr (by omega) : (0:ℝ) < n)).mp hlt
   have hδ_lt : δ_k k < min 1 ε:=by
     by_contra hge; rw [not_lt] at hge
     have:=pow_le_pow_left₀ (by positivity : 0≤ min 1 ε) hge (n-1)
     linarith
   rw [Real.dist_eq,sub_zero,abs_of_nonneg (hδ_nn k)]
   exact hδ_lt.trans_le (min_le_right _ _)
 let σ_k:ℕ→ℝ:=fun k=>max (δ_k k) ((max 0 (1-R_k k))^(1/(n:ℝ)))
 have hδ_le_σ : ∀ k,δ_k k≤σ_k k:=fun k=>le_max_left _ _
 have hσ_pos : ∀ k,0 < σ_k k:=fun k=>by
   have hnn : 0≤σ_k k:=(hδ_nn k).trans (hδ_le_σ k)
   refine lt_of_le_of_ne hnn fun h0=>?_
   have hδ0 : δ_k k=0:=le_antisymm (h0 ▸ hδ_le_σ k) (hδ_nn k)
   have h43 : (max 0 (1-R_k k))^(1/(n:ℝ))=0:=by
     exact le_antisymm ((le_max_right (δ_k k) ((max 0 (1-R_k k))^(1/(n:ℝ)))).trans_eq h0.symm) (Real.rpow_nonneg (le_max_left _ _) _)
   have h45 : 1≤R_k k:=by
     have hn_pos : (0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega : 0 < n)
     have h46 : max 0 (1-R_k k)=0:=by
       calc max 0 (1-R_k k)=((max 0 (1-R_k k))^(1/(n:ℝ)))^n:=by
             rw [← Real.rpow_natCast,← Real.rpow_mul (le_max_left _ _),
               one_div_mul_cancel hn_pos.ne',Real.rpow_one]
         _=0^n:=by rw [h43]
         _=0:=zero_pow (by omega)
     linarith [le_max_right 0 (1-R_k k) |>.trans_eq h46]
   have h47 : ∀ r∈(p k).derivative.roots,r=0:=fun r hr=>by
     have hne : (p k).derivative≠0:=by
       intro h0'; have:=h22 k; rw [h0',Polynomial.leadingCoeff_zero] at this
       exact (Nat.cast_ne_zero.mpr (by omega) : (n:ℂ)≠0) this.symm
     have hle:=hroot_le_δ k r ((Polynomial.mem_roots hne).mp hr)
     rw [hδ0] at hle
     exact norm_le_zero_iff.mp hle
   have h48 : (p k).derivative=C (n:ℂ)*X^(n-1):=by
     have hfac:=Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
       ((h25 k).trans (h21 k).symm)
     rw [h22 k] at hfac
     have h49 : ((p k).derivative.roots.map fun a=>X-C a) =
         Multiset.replicate (n-1) X:=by
       apply Multiset.ext.mpr
       intro q
       by_cases hq : q=X
       · subst hq
         rw [Multiset.count_replicate,if_pos rfl,Multiset.count_map]
         have h50 : Multiset.filter (fun a:ℂ=>X-C a=X) (p k).derivative.roots =
             (p k).derivative.roots:=by
           rw [Multiset.filter_eq_self]
           intro a ha; simp [h47 a ha]
         rw [← h25 k]; congr 1; exact Multiset.filter_eq_self.mpr fun a ha=>(Multiset.filter_eq_self.mp h50 a ha).symm
       · rw [Multiset.count_replicate,if_neg (Ne.symm hq),Multiset.count_eq_zero]
         intro h30
         obtain ⟨a,ha,haq⟩:=Multiset.mem_map.mp h30
         rw [h47 a ha,Polynomial.C_0,sub_zero] at haq
         exact hq haq.symm
     rw [h49,Multiset.prod_replicate] at hfac
     exact hfac.symm
   rename_bvar z→z
   have h51 : (p k-X^n).derivative=0:=by
     rw [Polynomial.derivative_sub,derivative_X_pow,h48,sub_self]
   have h52:=Polynomial.eq_C_of_derivative_eq_zero h51
   have hc0 : (p k-X^n).coeff 0=-(R_k k:ℂ):=by
     rw [coeff_sub,Polynomial.coeff_X_pow,if_neg (by omega : 0≠n),sub_zero,
       Polynomial.coeff_zero_eq_eval_zero,h13 k]
   rw [hc0] at h52
   have h54 : p k=X^n-C (R_k k:ℂ):=by
     linear_combination (h52.trans C_neg)
   have h55 : (p k).derivative.IsRoot 0:=by
     rw [IsRoot,h48,eval_mul,eval_C,eval_pow,
       eval_X,zero_pow (by omega : n-1≠0),mul_zero]
   have h56:=(h12 k).2.2.2.1 0 h55
   rw [h13 k,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by linarith [(h8 k).1])] at h56
   rename_bvar z→z
   have hR1 : R_k k=1:=le_antisymm h56 h45
   have h58 : p k=X^n-1:=by
     rw [h54,hR1,Complex.ofReal_one,Polynomial.C_1]
   have hgt:=(h12 k).2.2.2.2
   rw [h58] at hgt
   exact lt_irrefl _ hgt
 rename_bvar z→z
 have hσ_lim : Tendsto σ_k atTop (𝓝 0):=by
   have hmax_t : Tendsto (fun k=>max (0:ℝ) (1-R_k k)) atTop (𝓝 (max 0 (1-1))) :=
     tendsto_const_nhds.max (tendsto_const_nhds.sub hRk_lim)
   have h59 : Tendsto (fun k=>(max (0:ℝ) (1-R_k k))^(1/(n:ℝ))) atTop (𝓝 0):=by
     have hn_pos : (0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega : 0 < n)
     have h1:=hmax_t.rpow_const (p:=1/(n:ℝ)) (Or.inr (by positivity))
     simpa only [sub_self,max_self,Real.zero_rpow (by positivity : (1/(n:ℝ))≠0)] using h1
   simpa only [max_self] using hδ_lim.max h59
 let Q_k:ℕ→ℂ[X]:=fun k =>
   X^n+∑ j∈Ico 1 (n-1),
     C ((p k).coeff j/(σ_k k:ℂ)^(n-j))*X^j
 have h60 : ∀ k,(Q_k k).Monic∧(Q_k k).natDegree=n∧(Q_k k).coeff 0=0 ∧
     (Q_k k).coeff (n-1)=0 ∧
     (∀ z:ℂ,(p k).eval z=-(R_k k:ℂ)+(σ_k k:ℂ)^n*(Q_k k).eval (z/(σ_k k:ℂ))):=fun k=>by
   obtain ⟨hmon,hdeg,hc0,hcn1,_⟩:=D109 hn (fun j=>(p k).coeff j/(σ_k k:ℂ)^(n-j))
   have hev : ∀ z:ℂ,(p k).eval z=-(R_k k:ℂ)+(σ_k k:ℂ)^n*(Q_k k).eval (z/(σ_k k:ℂ)):=fun z=>by
     have hδc : (σ_k k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hσ_pos k).ne'
     conv_lhs=>rw [h19 k]
     dsimp [Q_k]
     simp only [eval_add,eval_pow,eval_X,eval_finsetSum,eval_C,eval_mul]
     rw [mul_add,Finset.mul_sum,div_pow,show (σ_k k:ℂ)^n*(z^n/(σ_k k:ℂ)^n)=z^n by field_simp [hδc]]
     have h33 : ∑ j∈Ico 1 (n-1),
           (σ_k k:ℂ)^n*(((p k).coeff j/(σ_k k:ℂ)^(n-j))*(z/(σ_k k:ℂ))^j) =
         ∑ j∈Ico 1 (n-1),(p k).coeff j*z^j :=
       Finset.sum_congr rfl fun j hj=>by
         have hj_mem:=Finset.mem_Ico.mp hj
         rw [div_pow,show n=(n-j)+j by omega,pow_add]; field_simp [hδc] <;> (try rw [Nat.add_sub_cancel]) <;> ring
     rw [h33]; ring
   exact ⟨hmon,hdeg,hc0,hcn1,hev⟩
 have h62 : ∀ k (w:ℂ),
     (p k).derivative.eval ((σ_k k:ℂ)*w)=(σ_k k:ℂ)^(n-1)*(Q_k k).derivative.eval w:=fun k w=>by
   rw [h20 k ((σ_k k:ℂ)*w)]
   conv_rhs=>dsimp [Q_k]; rw [Polynomial.derivative_add,derivative_X_pow,Polynomial.derivative_sum]
   simp only [eval_add,eval_mul,eval_C,eval_pow,
     eval_X,eval_finsetSum,Polynomial.derivative_C_mul,derivative_X_pow]
   rw [mul_add,Finset.mul_sum,mul_pow]
   have hδc : (σ_k k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hσ_pos k).ne'
   congr 1
   · ring
   · refine Finset.sum_congr rfl fun j hj=>?_
     have hj_mem:=Finset.mem_Ico.mp hj
     rw [mul_pow,show n-1=(n-j)+(j-1) by omega,pow_add]; field_simp [hδc] <;> ring
 let h63:ℕ→ℂ:=fun k=>c_max k/(σ_k k:ℂ)
 have h64 : ∀ k,‖h63 k‖≤1∧(Q_k k).derivative.IsRoot (h63 k):=fun k=>by
   have hσc : (σ_k k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hσ_pos k).ne'
   have hnorm : ‖h63 k‖≤1:=by
     dsimp [h63]
     rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hσ_pos k).le,hc_max_norm k]
     exact (div_le_one (hσ_pos k)).mpr (hδ_le_σ k)
   have hrt : (Q_k k).derivative.IsRoot (h63 k):=by
     have h1:=hc_max_root k
     have h66 : (σ_k k:ℂ)*h63 k=c_max k:=by dsimp [h63]; field_simp [hσc]
     rw [IsRoot,← h66,h62 k (h63 k)] at h1
     exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero (n-1) hσc)
   exact ⟨hnorm,hrt⟩
 rename_bvar z→z
 have h67 : ∀ k r,r∈(Q_k k).derivative.roots→‖r‖≤1:=fun k r hr=>by
   have h68:=(h60 k).2.1
   have hQk_m:=(h60 k).1
   have hdeg_Q' : (Q_k k).derivative.natDegree=n-1:=by rw [Polynomial.natDegree_derivative,h68]
   have h70 : (Q_k k).derivative≠0:=by
     intro h0
     have hc:=congrArg (fun f:ℂ[X]=>f.coeff (n-1)) h0
     rw [coeff_derivative,show n-1+1=n by omega,← h68,hQk_m.coeff_natDegree,
       one_mul,h68,coeff_zero] at hc
     have h71 : ((n-1:ℕ):ℂ)+1=(n:ℂ):=by exact_mod_cast (by omega : n-1+1=n)
     rw [h71] at hc
     exact (Nat.cast_ne_zero.mpr (by omega) : (n:ℂ)≠0) hc
   have h72 : (Q_k k).derivative.IsRoot r:=(Polynomial.mem_roots h70).mp hr
   have h73 : (p k).derivative.IsRoot ((σ_k k:ℂ)*r):=by
     rw [IsRoot,h62 k r,h72,mul_zero]
   rename_bvar z→z
   have hle:=(hroot_le_δ k ((σ_k k:ℂ)*r) h73).trans (hδ_le_σ k)
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hσ_pos k).le] at hle
   exact (mul_le_mul_iff_of_pos_left (hσ_pos k)).mp (by linarith)
 let M_Q:ℝ:=(n:ℝ)*(n:ℝ)*(2:ℝ)^(n-1)
 have h74 : 0≤M_Q:=by positivity
 have h75 : ∀ k,∀ j < n-1,‖(Q_k k).coeff j‖≤(n:ℝ)*(2:ℝ)^(n-1):=by
   intro k j hj
   rcases eq_or_ne j 0 with rfl | hj0
   · rw [(h60 k).2.2.1,norm_zero]; positivity
   · have h68:=(h60 k).2.1
     have hQk_m:=(h60 k).1
     have hdeg_Q' : (Q_k k).derivative.natDegree=n-1:=by rw [Polynomial.natDegree_derivative,h68]
     have hlc_Q' : (Q_k k).derivative.leadingCoeff=(n:ℂ):=by
       rw [leadingCoeff,hdeg_Q',coeff_derivative,show n-1+1=n by omega,
         ← h68,hQk_m.coeff_natDegree,one_mul,h68]
       exact_mod_cast (by omega : n-1+1=n)
     have hroots_card : Multiset.card (Q_k k).derivative.roots=n-1:=by
       rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),hdeg_Q']
     have hfac:=Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
       (hroots_card.trans hdeg_Q'.symm)
     rw [hlc_Q'] at hfac
     rename_bvar z→z
     have h77 : (Q_k k).derivative.coeff (j-1)=(j:ℂ)*(Q_k k).coeff j:=by
       rw [coeff_derivative,show j-1+1=j by omega,mul_comm]
       congr 1; exact_mod_cast (by omega : (j-1:ℕ)+1=j)
     have h78:=D108 (Q_k k).derivative.roots
       (h67 k) (j-1)
     rw [hroots_card] at h78
     have h79 : ‖(Q_k k).derivative.coeff (j-1)‖≤(n:ℝ)*(2:ℝ)^(n-1):=by
       rw [← hfac,Polynomial.coeff_C_mul,norm_mul,Complex.norm_natCast]
       exact mul_le_mul_of_nonneg_left h78 (Nat.cast_nonneg n)
     rw [h77,norm_mul,Complex.norm_natCast] at h79
     have hj1 : (1:ℝ)≤j:=by exact_mod_cast (by omega : 1≤j)
     calc ‖(Q_k k).coeff j‖≤(j:ℝ)*‖(Q_k k).coeff j‖:=le_mul_of_one_le_left (norm_nonneg _) hj1
       _≤(n:ℝ)*(2:ℝ)^(n-1):=h79
 have h81 : ∀ k,∑ j∈range (n-1),‖(Q_k k).coeff j‖≤M_Q:=fun k=>by
   calc ∑ j∈range (n-1),‖(Q_k k).coeff j‖
       ≤ ∑ _j∈range (n-1),(n:ℝ)*(2:ℝ)^(n-1) :=
         Finset.sum_le_sum fun j hj=>h75 k j (Finset.mem_range.mp hj)
     _=((n-1:ℕ):ℝ)*((n:ℝ)*(2:ℝ)^(n-1)):=by
         rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
     _≤M_Q:=by
         dsimp [M_Q]
         have : ((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
         exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
 let μ_k:ℕ→ℝ:=fun k=>(R_k k^2-1)/(2*R_k k*σ_k k^n)
 rename_bvar z→z
 let M_μ:ℝ:=3*(1+M_Q)
 have hMQ0 : 0≤M_Q:=show (0:ℝ)≤(n:ℝ)*n*2^(n-1) by positivity
 have hMμ_nn : 0≤M_μ:=by positivity
 have h82 : ∀ k,|R_k k-1|≤(1+M_Q)*σ_k k^n∧|R_k k-1|≤M_μ*σ_k k^n∧|μ_k k|≤M_μ:=by
   intro k
   have h83:=(h12 k).2.2.2.1 (c_max k) (hc_max_root k)
   have hev:=(h60 k).2.2.2.2 (c_max k)
   rw [show c_max k/(σ_k k:ℂ)=h63 k from rfl] at hev
   rw [hev] at h83
   have h84 : ‖(Q_k k).eval (h63 k)‖≤1+M_Q:=by
     rw [Polynomial.eval_eq_sum_range' ((h60 k).2.1 ▸ Nat.lt_succ_self n),
       Finset.sum_range_succ,(h60 k).1.coeff_natDegree,one_mul,
       (h60 k).2.1,show n=(n-1)+1 by omega,Finset.sum_range_succ,
       (h60 k).2.2.2.1,zero_mul,add_zero]
     refine (norm_add_le _ _).trans ?_
     have hw1 : ‖(h63 k)^(n-1+1)‖≤1:=by
       rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h64 k).1
     have h33 : ‖∑ j∈range (n-1),(Q_k k).coeff j*(h63 k)^j‖≤M_Q:=by
       refine (norm_sum_le _ _).trans ?_
       calc ∑ j∈range (n-1),‖(Q_k k).coeff j*(h63 k)^j‖
           ≤ ∑ j∈range (n-1),‖(Q_k k).coeff j‖:=by
             refine Finset.sum_le_sum fun j _=>?_
             rw [norm_mul,norm_pow]
             exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h64 k).1)
         _≤M_Q:=h81 k
     linarith
   have h86 : R_k k-1≤(1+M_Q)*σ_k k^n:=by
     have h87:=norm_sub_norm_le (-(R_k k:ℂ)) (-(R_k k:ℂ)+(σ_k k:ℂ)^n*(Q_k k).eval (h63 k))
     rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (by linarith [(h8 k).1])] at h87
     have h88 : ‖-(R_k k:ℂ)-(-(R_k k:ℂ)+(σ_k k:ℂ)^n*(Q_k k).eval (h63 k))‖≤(1+M_Q)*σ_k k^n:=by
       rw [show -(R_k k:ℂ)-(-(R_k k:ℂ)+(σ_k k:ℂ)^n*(Q_k k).eval (h63 k)) =
           -((σ_k k:ℂ)^n*(Q_k k).eval (h63 k)) by ring,
         norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hσ_pos k).le,mul_comm]
       exact mul_le_mul_of_nonneg_right h84 (pow_nonneg (hσ_pos k).le n)
     linarith
   have h89 : 1-R_k k≤(1+M_Q)*σ_k k^n:=by
     have hn_pos : (0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega : 0 < n)
     have h1 : 1-R_k k≤((max 0 (1-R_k k))^(1/(n:ℝ)))^n:=by
       rw [← Real.rpow_natCast,← Real.rpow_mul (le_max_left _ _),
         one_div_mul_cancel hn_pos.ne',Real.rpow_one]
       exact le_max_right _ _
     have h2 : ((max 0 (1-R_k k))^(1/(n:ℝ)))^n≤σ_k k^n :=
       pow_le_pow_left₀ (Real.rpow_nonneg (le_max_left _ _) _) (le_max_right _ _) n
     have h3 : σ_k k^n≤(1+M_Q)*σ_k k^n :=
       le_mul_of_one_le_left (pow_nonneg (hσ_pos k).le n) (by linarith [h74])
     linarith
   rename_bvar z→z
   have hR1 : |R_k k-1|≤(1+M_Q)*σ_k k^n :=
     abs_le.mpr ⟨by linarith,h86⟩
   have hR2 : |R_k k-1|≤M_μ*σ_k k^n:=by
     dsimp [M_μ]; nlinarith [pow_nonneg (hσ_pos k).le n]
   have hμ : |μ_k k|≤M_μ:=by
     dsimp [μ_k]
     have h91 : 0 < 2*R_k k*σ_k k^n:=mul_pos (by linarith [(h8 k).1]) (pow_pos (hσ_pos k) n)
     rw [abs_div,abs_of_pos h91,show R_k k^2-1=(R_k k-1)*(R_k k+1) by ring,abs_mul,
       abs_of_pos (by linarith [(h8 k).1] : 0 < R_k k+1)]
     have h1 : |R_k k-1| * (R_k k+1)≤((1+M_Q)*σ_k k^n)*3 :=
       mul_le_mul hR1 (by linarith [(h8 k).2]) (by linarith [(h8 k).1]) (mul_nonneg (by linarith [hMQ0]) (pow_nonneg (hσ_pos k).le n))
     have h92 : σ_k k^n≤2*R_k k*σ_k k^n:=by
       nlinarith [(h8 k).1,pow_nonneg (hσ_pos k).le n]
     calc |R_k k-1| * (R_k k+1)/(2*R_k k*σ_k k^n)
         ≤ (3*(1+M_Q)*σ_k k^n)/σ_k k^n :=
           div_le_div₀ (mul_nonneg (by linarith [hMQ0]) (pow_nonneg (hσ_pos k).le n)) (by linarith [h1]) (pow_pos (hσ_pos k) n) h92
       _=M_μ:=by dsimp [M_μ]; field_simp [(pow_pos (hσ_pos k) n).ne']
   exact ⟨hR1,hR2,hμ⟩
 let h93:ℕ→(Fin (n-1)→ℂ) × ℝ × ℂ:=fun k =>
   (fun j:Fin (n-1)=>(Q_k k).coeff j.1,μ_k k,h63 k)
 let K_comp:Set ((Fin (n-1)→ℂ) × ℝ × ℂ) :=
   (Set.univ.pi fun _:Fin (n-1)=>closedBall (0:ℂ) M_Q) ×ˢ
     (Icc (-M_μ) M_μ ×ˢ closedBall (0:ℂ) 1)
 rename_bvar z→z
 have hK_comp : IsCompact K_comp :=
   (isCompact_univ_pi fun _=>isCompact_closedBall 0 M_Q).prod
     (isCompact_Icc.prod (isCompact_closedBall 0 1))
 have h94 : ∀ k,h93 k∈K_comp:=fun k=>by
   refine ⟨fun j _=>?_,?_,?_⟩
   · rw [mem_closedBall_zero_iff]
     have hn1 : (1:ℝ)≤n:=by exact_mod_cast (by omega : 1≤n)
     calc ‖(Q_k k).coeff j.1‖≤(n:ℝ)*(2:ℝ)^(n-1):=h75 k j.1 j.2
       _≤M_Q:=by dsimp [M_Q]; nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (n-1)]
   · exact abs_le.mp (h82 k).2.2
   · rw [mem_closedBall_zero_iff]; exact (h64 k).1
 obtain ⟨⟨c_lim,μ,w_star⟩,hlim_mem,κ₀,hκ₀_mono,hκ₀_tend⟩:=hK_comp.tendsto_subseq h94
 have h95 : ∃ κ:ℕ→ℕ,StrictMono κ ∧
     Tendsto (fun l=>h93 (κ l)) atTop (𝓝 (c_lim,μ,w_star)) ∧
     ((∀ l,‖h63 (κ l)‖=1) ∨ μ=-1):=by
   by_cases hfq : ∃ᶠ l in atTop,δ_k (κ₀ l)=σ_k (κ₀ l)
   · obtain ⟨τ,hτ_mono,h128⟩:=Filter.extraction_of_frequently_atTop hfq
     refine ⟨κ₀ ∘ τ,hκ₀_mono.comp hτ_mono,hκ₀_tend.comp hτ_mono.tendsto_atTop,Or.inl fun l=>?_⟩
     dsimp [h63]
     rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hσ_pos _).le,hc_max_norm _,h128 l,
       div_self (hσ_pos _).ne']
   · have hev_lt : ∀ᶠ l in atTop,δ_k (κ₀ l) < σ_k (κ₀ l):=by
       rw [Filter.not_frequently] at hfq
       exact hfq.mono fun l hl=>lt_of_le_of_ne (hδ_le_σ _) hl
     have hμ_tend₀ : Tendsto (fun l=>μ_k (κ₀ l)) atTop (𝓝 μ) :=
       (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hκ₀_tend
     have hR_tend₀ : Tendsto (fun l=>R_k (κ₀ l)) atTop (𝓝 1) :=
       hRk_lim.comp hκ₀_mono.tendsto_atTop
     have hμ_neg1_tend : Tendsto (fun l=>-(R_k (κ₀ l)+1)/(2*R_k (κ₀ l))) atTop (𝓝 (-1:ℝ)):=by
       have hnum : Tendsto (fun l=>-(R_k (κ₀ l)+1)) atTop (𝓝 (-(1+1:ℝ))) :=
         (hR_tend₀.add tendsto_const_nhds).neg
       have h96 : Tendsto (fun l=>2*R_k (κ₀ l)) atTop (𝓝 (2*1:ℝ)) :=
         tendsto_const_nhds.mul hR_tend₀
       simpa [Pi.div_def,show -(1+1:ℝ)/(2*1)=-1 by norm_num] using hnum.div h96 (by norm_num)
     have h97 : ∀ᶠ l in atTop,μ_k (κ₀ l)=-(R_k (κ₀ l)+1)/(2*R_k (κ₀ l)):=by
       refine hev_lt.mono fun l hlt=>?_
       have hσ_eq : σ_k (κ₀ l)=(max 0 (1-R_k (κ₀ l)))^(1/(n:ℝ)):=by
         dsimp [σ_k] at hlt ⊢
         exact max_eq_right ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _)).le
       have hσ_n : σ_k (κ₀ l)^n=max 0 (1-R_k (κ₀ l)):=by
         have hn_pos : (0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega : 0 < n)
         rw [hσ_eq,← Real.rpow_natCast,← Real.rpow_mul (le_max_left _ _),
           one_div_mul_cancel hn_pos.ne',Real.rpow_one]
       have hR_lt1 : 0 < 1-R_k (κ₀ l):=by
         by_contra hle
         have h43 : max 0 (1-R_k (κ₀ l))=0:=max_eq_left (not_lt.mp hle)
         rw [h43] at hσ_n
         have hsp:=pow_pos (hσ_pos (κ₀ l)) n
         linarith
       have hσ_n' : σ_k (κ₀ l)^n=1-R_k (κ₀ l):=hσ_n.trans (max_eq_right hR_lt1.le)
       dsimp [μ_k]
       rw [hσ_n']
       have hR0 : R_k (κ₀ l)≠0:=by linarith [(h8 (κ₀ l)).1]
       have h99 : 1-R_k (κ₀ l)≠0:=hR_lt1.ne'
       field_simp [hR0,h99]; ring
     have hμ_eq : μ=-1:=tendsto_nhds_unique (hμ_tend₀.congr' h97) hμ_neg1_tend
     exact ⟨κ₀,hκ₀_mono,hκ₀_tend,Or.inr hμ_eq⟩
 obtain ⟨κ,hκ_mono,hκ_tend,h129⟩:=h95
 have h100 : ∀ j:Fin (n-1),Tendsto (fun l=>(Q_k (κ l)).coeff j.1) atTop (𝓝 (c_lim j)):=fun j =>
   (continuous_apply j).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hκ_tend)
 rename_bvar z→z
 have hμ_tend : Tendsto (fun l=>μ_k (κ l)) atTop (𝓝 μ) :=
   (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hκ_tend
 have hw_tend : Tendsto (fun l=>h63 (κ l)) atTop (𝓝 w_star) :=
   (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hκ_tend
 let h101:ℕ→ℂ:=fun j=>if hj : j < n-1 then c_lim ⟨j,hj⟩ else 0
 let Q_lim:ℂ[X]:=X^n+∑ j∈Ico 1 (n-1),C (h101 j)*X^j
 have hQ_lim_props : Q_lim.Monic∧Q_lim.natDegree=n∧Q_lim.coeff 0=0 ∧
     Q_lim.coeff (n-1)=0 ∧
     (∀ j:ℕ,Tendsto (fun l=>(Q_k (κ l)).coeff j) atTop (𝓝 (Q_lim.coeff j))):=by
   obtain ⟨hmon,hdeg,hc0,hcn1,hcj⟩:=D109 hn h101
   have h102 : ∀ j:ℕ,Tendsto (fun l=>(Q_k (κ l)).coeff j) atTop (𝓝 (Q_lim.coeff j)):=fun j=>by
     rcases lt_trichotomy j n with hjn | rfl | hjn
     · rcases lt_or_ge j (n-1) with hj1 | hj1
       · rcases eq_or_ne j 0 with rfl | hj0
         · simp_rw [fun l=>(h60 (κ l)).2.2.1]; rw [hc0]; exact tendsto_const_nhds
         · have hj_mem : j∈Finset.Ico 1 (n-1):=Finset.mem_Ico.mpr ⟨by omega,hj1⟩
           rw [hcj j hj_mem]; dsimp [h101]; simp [hj1]; exact h100 ⟨j,hj1⟩
       · have h103 : j=n-1:=by omega
         subst h103; simp_rw [fun l=>(h60 (κ l)).2.2.2.1]; rw [hcn1]; exact tendsto_const_nhds
     · simp_rw [show ∀ l,(Q_k (κ l)).coeff j=1 from fun l=>by rw [← (h60 (κ l)).2.1,(h60 (κ l)).1.coeff_natDegree]]
       rw [← hdeg,hmon.coeff_natDegree]; exact tendsto_const_nhds
     · simp_rw [fun l=>Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(h60 (κ l)).2.1]; exact hjn)]
       rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hjn)]; exact tendsto_const_nhds
   exact ⟨hmon,hdeg,hc0,hcn1,h102⟩
 have hQ_or_μ : Q_lim≠X^n ∨ μ=-1:=by
   rcases h129 with h_unit | h_neg1
   · left
     have h104 : ‖w_star‖=1:=by
       have hnorm : Tendsto (fun l=>‖h63 (κ l)‖) atTop (𝓝 ‖w_star‖):=hw_tend.norm
       simp_rw [h_unit] at hnorm
       exact tendsto_nhds_unique hnorm tendsto_const_nhds
     intro heq
     have h105 : Tendsto (fun l=>(Q_k (κ l)).derivative.eval (h63 (κ l))) atTop
         (𝓝 (Q_lim.derivative.eval w_star)):=by
       have h_ex : ∀ (P:ℂ[X]) (hPd : P.natDegree=n) (z:ℂ),
           P.derivative.eval z=∑ j∈range n,((j+1:ℕ):ℂ)*P.coeff (j+1)*z^j:=by
         intro P hPd z
         rw [Polynomial.eval_eq_sum_range' (n:=n) (by rw [Polynomial.natDegree_derivative,hPd]; omega)]
         refine Finset.sum_congr rfl fun j _=>?_
         rw [coeff_derivative]; push_cast; ring
       simp_rw [fun l=>h_ex (Q_k (κ l)) (h60 (κ l)).2.1 (h63 (κ l)),
         h_ex Q_lim hQ_lim_props.2.1 w_star]
       refine tendsto_finset_sum _ fun j _=>?_
       exact (tendsto_const_nhds.mul (hQ_lim_props.2.2.2.2 (j+1))).mul (hw_tend.pow j)
     have h107 : ∀ l,(Q_k (κ l)).derivative.eval (h63 (κ l))=0:=fun l=>(h64 (κ l)).2
     simp_rw [h107] at h105
     have h108 : Q_lim.derivative.eval w_star=0:=tendsto_nhds_unique h105 tendsto_const_nhds
     rw [heq,derivative_X_pow,eval_mul,eval_C,eval_pow,
       eval_X] at h108
     have h109 : w_star≠0:=norm_pos_iff.mp (by rw [h104]; norm_num)
     rename_bvar z→z
     have h110 : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     exact (mul_ne_zero h110 (pow_ne_zero (n-1) h109)) h108
   · exact Or.inr h_neg1
 rename_bvar z→z
 obtain ⟨c₀,h131,Λ₀,hΛ₀_pos,h132⟩ :=
   D81 hn hQ_lim_props.1 hQ_lim_props.2.1 hQ_lim_props.2.2.1 hQ_lim_props.2.2.2.1 μ hQ_or_μ
 obtain ⟨Λ_min,C_out,hΛmin_ge,h133,h134⟩:=D107 hn h74 hMμ_nn
 let Λ:ℝ:=max Λ₀ (max Λ_min (max (4*C_out/c₀+4) (2*C_out/(n:ℝ)+4)))
 have hΛ_pos : 0 < Λ:=by linarith [le_max_left Λ₀ (max Λ_min (max (4*C_out/c₀+4) (2*C_out/(n:ℝ)+4)))]
 have hΛ_ge_Λ₀ : Λ₀≤Λ:=le_max_left _ _
 have hΛ_ge_min : Λ_min≤Λ:=(le_max_left _ _).trans (le_max_right _ _)
 rename_bvar z→z
 let ε_gap:ℝ:=min (c₀/2) ((n:ℝ)*Λ)
 have hεgap_pos : 0 < ε_gap:=lt_min (by positivity) (by positivity)
 have hCout_Λ : C_out/Λ≤ε_gap/2:=by
   have h1 : C_out/Λ≤c₀/4:=by
     have hb : 4*C_out/c₀≤Λ:=by have hb' : 4*C_out/c₀+4≤Λ:=show 4*C_out/c₀+4 ≤ max Λ₀ (max Λ_min (max (4*C_out/c₀+4) (2*C_out/(n:ℝ)+4))) from (le_max_left (4*C_out/c₀+4) (2*C_out/(n:ℝ)+4)).trans ((le_max_right Λ_min _).trans (le_max_right Λ₀ _)); linarith
     have hc:=(div_le_iff₀ h131).mp hb; rw [div_le_div_iff₀ hΛ_pos (by norm_num)]; linarith
   have h2 : C_out/Λ≤(n:ℝ)*Λ/2:=by
     have hb : 2*C_out/(n:ℝ)≤Λ:=by have hb' : 2*C_out/(n:ℝ)+4≤Λ:=show 2*C_out/(n:ℝ)+4 ≤ max Λ₀ (max Λ_min (max (4*C_out/c₀+4) (2*C_out/(n:ℝ)+4))) from (le_max_right (4*C_out/c₀+4) (2*C_out/(n:ℝ)+4)).trans ((le_max_right Λ_min _).trans (le_max_right Λ₀ _)); linarith
     have hc:=(div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0:ℝ) < n)).mp hb
     have hd : 2*C_out≤(n:ℝ)*Λ*Λ:=by nlinarith [show 1≤Λ by linarith [hΛmin_ge]]
     rw [div_le_div_iff₀ hΛ_pos (by norm_num)]; linarith
   exact (le_min h1 h2).trans_eq (by dsimp [ε_gap]; rw [← min_div_div_right (by norm_num : (0:ℝ)≤2)]; congr 1; ring)
 have hκ_atTop : Tendsto κ atTop atTop:=hκ_mono.tendsto_atTop
 have hlimsup:=D102 hn hQ_lim_props.1 hQ_lim_props.2.1
   (fun l=>(h60 (κ l)).1) (fun l=>(h60 (κ l)).2.1) hQ_lim_props.2.2.2.2 hμ_tend
   (fun l=>show 0 < R_k (κ l) by linarith [(h8 (κ l)).1]) (fun l=>hσ_pos (κ l)) (hRk_lim.comp hκ_atTop) (hσ_lim.comp hκ_atTop) (fun l=>rfl) hΛ_pos
 have hset : {u:ℂ | u∈closedBall (0:ℂ) Λ∧(Q_lim.eval u).re=μ}={u:ℂ | (Q_lim.eval u).re=μ}∩closedBall 0 Λ :=
   Set.ext fun u=>and_comm
 rename_bvar z→z
 have h132' : ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,D34 {u:ℂ | u∈closedBall (0:ℂ) Λ∧(Q_lim.eval u).re=μ} α s≤ofReal (4*(n:ℝ)*Λ-c₀):=by
   rw [hset]; exact h132 Λ hΛ_ge_Λ₀
 have hε1 : ε_gap≤c₀/2:=min_le_left _ _
 have hε2 : ε_gap≤(n:ℝ)*Λ:=min_le_right _ _
 have hnΛ : 0 < (n:ℝ)*Λ:=mul_pos (Nat.cast_pos.mpr (by omega)) hΛ_pos
 have hev_line : ∀ᶠ l in atTop,
     ∫⁻ α in Icc (0:ℝ) π,∫⁻ s in Icc (-Λ) Λ,
       D34 {u∈closedBall 0 Λ | ‖-(R_k (κ l):ℂ)+((σ_k (κ l):ℂ)^n)*(Q_k (κ l)).eval u‖=1} α s <
       ofReal (4*(n:ℝ)*Λ-ε_gap) :=
   Filter.eventually_lt_of_limsup_lt ((hlimsup.trans h132').trans_lt (by
     rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
     linarith))
 have hev_δ : ∀ᶠ l in atTop,(Λ*σ_k (κ l))^n≤1/4 :=
   (by simpa [mul_zero,zero_pow (by omega : n≠0)] using
     (tendsto_const_nhds.mul (hσ_lim.comp hκ_atTop)).pow n : Tendsto (fun l=>(Λ*σ_k (κ l))^n) atTop (𝓝 0)).eventually
     (ge_mem_nhds (by norm_num))
 rename_bvar z→z
 obtain ⟨l,hl_line,hl_δ⟩:=(hev_line.and hev_δ).exists
 let k:=κ l
 let δ:=σ_k k
 have hδp : 0 < δ:=hσ_pos k
 have hΛδ_pos : 0 < Λ*δ:=by positivity
 have h111 : (p k).eval 0≠0:=by
   rw [h13 k]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show (0:ℝ) < R_k k by linarith [(h8 k).1]).ne')
 rename_bvar z→z
 have hcrofton:=D47 (by omega : 2≤n) (h12 k).1 (h12 k).2.1
   h111 hδp hΛ_pos
 have hΓ_eq : {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1} =
     {u∈closedBall 0 Λ | ‖-(R_k k:ℂ)+((δ:ℂ)^n)*(Q_k k).eval u‖=1}:=by
   ext u
   have hev:=(h60 k).2.2.2.2 ((δ:ℂ)*u)
   have hδc : (δ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hδp.ne'
   rw [show (δ:ℂ)*u/(δ:ℂ)=u by field_simp [hδc]] at hev
   simp only [Set.mem_setOf_eq,hev]
   exact Iff.rfl
 rw [hΓ_eq] at hcrofton
 have h112 :
     2*(μH[1] : Measure ℂ) {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1} ≤
       ofReal (4*(n:ℝ)*Λ-ε_gap):=by
   rw [hΓ_eq]; exact hcrofton.trans hl_line.le
 have h113 :
     (μH[1] : Measure ℂ) {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1} ≤
       ofReal (2*(n:ℝ)*Λ-ε_gap/2):=by
   have h66 : (2:ℝ≥0∞)*(μH[1] : Measure ℂ) {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1} ≤
       (2:ℝ≥0∞)*ofReal (2*(n:ℝ)*Λ-ε_gap/2):=by
     calc (2:ℝ≥0∞)*(μH[1] : Measure ℂ) {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1}
         ≤ ofReal (4*(n:ℝ)*Λ-ε_gap):=h112
       _=ofReal (2*(2*(n:ℝ)*Λ-ε_gap/2)):=by congr 1; ring
       _=(2:ℝ≥0∞)*ofReal (2*(n:ℝ)*Λ-ε_gap/2):=by
           rw [ENNReal.ofReal_mul (by norm_num),show ofReal 2=(2:ℝ≥0∞) by norm_num]
   exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h66
 have h114 :
     ((fun z:ℂ=>(δ:ℂ)*z) '' {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1}) =
       lemniscate (p k)∩closedBall 0 (Λ*δ):=by
   ext z
   simp only [Set.mem_image,Set.mem_setOf_eq,Set.mem_inter_iff,lemniscate,
     Set.mem_ofPred_eq,mem_closedBall,dist_zero_right]
   constructor
   · rintro ⟨u,⟨hu_cb,hu_ev⟩,rfl⟩
     refine ⟨hu_ev,?_⟩
     rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hδp.le,mul_comm]
     exact mul_le_mul_of_nonneg_right hu_cb hδp.le
   · rintro ⟨hz_lem,hz_cb⟩
     refine ⟨z/(δ:ℂ),⟨?_,?_⟩,?_⟩
     · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hδp.le]
       exact (div_le_iff₀ hδp).mpr hz_cb
     · have hδc : (δ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hδp.ne'
       rwa [mul_div_cancel₀ _ hδc]
     · have hδc : (δ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hδp.ne'
       exact mul_div_cancel₀ _ hδc
 have h115 :
     (μH[1] : Measure ℂ) (lemniscate (p k)∩closedBall 0 (Λ*δ)) ≤
       ofReal ((2*(n:ℝ)*Λ-ε_gap/2)*δ):=by
   rw [← h114,D15 hδp]
   calc ofReal δ*(μH[1] : Measure ℂ) {u∈closedBall 0 Λ | ‖(p k).eval ((δ:ℂ)*u)‖=1}
       ≤ ofReal δ*ofReal (2*(n:ℝ)*Λ-ε_gap/2):=by gcongr
     _=ofReal ((2*(n:ℝ)*Λ-ε_gap/2)*δ):=by
         rw [← ENNReal.ofReal_mul hδp.le,mul_comm]
 rename_bvar z→z
 have h116:=h134 (h60 k).1 (h60 k).2.1 (h60 k).2.2.1
   (h60 k).2.2.2.1 (h8 k).1 (h8 k).2 hδp (h81 k) (h82 k).2.1
   (h60 k).2.2.2.2 Λ hΛ_ge_min hl_δ
 have h117:=(D30 (by omega : 2≤n) hΛδ_pos
   (by linarith : (Λ*δ)^n < 2)).2.1
 have h118 :
     lemniscateLength (p k) ≤
       (μH[1] : Measure ℂ) (lemniscate (p k)∩closedBall 0 (Λ*δ)) +
         (μH[1] : Measure ℂ) (lemniscate (p k) \ closedBall 0 (Λ*δ)):=by
   rw [lemniscateLength]
   exact (measure_mono (Set.inter_union_diff _ _).symm.subset).trans (measure_union_le _ _)
 have hmodel_split :
     lemniscateLength (X^n-1:ℂ[X]) =
       (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X])∩closedBall 0 (Λ*δ)) +
         (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)):=by
   rw [lemniscateLength]
   have hlem_closed : IsClosed (lemniscate (X^n-1:ℂ[X])):=by
     have : lemniscate (X^n-1:ℂ[X]) =
         (fun z:ℂ=>‖(X^n-1:ℂ[X]).eval z‖) ⁻¹' {1}:=rfl
     rw [this]
     exact isClosed_singleton.preimage (by fun_prop)
   have h119 : MeasurableSet (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)) :=
     hlem_closed.measurableSet.diff measurableSet_closedBall
   have h120 : Disjoint
       (lemniscate (X^n-1:ℂ[X])∩closedBall 0 (Λ*δ))
       (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)) :=
     disjoint_sdiff_self_right.mono_left Set.inter_subset_right
   conv_lhs=>rw [← Set.inter_union_diff (lemniscate (X^n-1:ℂ[X])) (closedBall 0 (Λ*δ))]
   exact measure_union h120 h119
 have h121 :
     ofReal ((2*(n:ℝ)*Λ-ε_gap/2)*δ)+ofReal ((C_out/Λ)*δ) ≤
       ofReal (2*(n:ℝ)*Λ*δ):=by
   have h1 : 0≤(2*(n:ℝ)*Λ-ε_gap/2)*δ:=by
     have : 0≤2*(n:ℝ)*Λ-ε_gap/2:=by
       have:=min_le_right (c₀/2) ((n:ℝ)*Λ)
       dsimp [ε_gap] at *; linarith
     exact mul_nonneg this hδp.le
   have h2 : 0≤(C_out/Λ)*δ:=by positivity
   rw [← ENNReal.ofReal_add h1 h2]
   refine ENNReal.ofReal_le_ofReal ?_
   have hlin : (2*(n:ℝ)*Λ-ε_gap/2)*δ+(C_out/Λ)*δ≤2*(n:ℝ)*Λ*δ:=by
     nlinarith
   exact hlin
 have h123 : lemniscateLength (p k)≤lemniscateLength (X^n-1:ℂ[X]):=by
   calc lemniscateLength (p k)
       ≤ (μH[1] : Measure ℂ) (lemniscate (p k)∩closedBall 0 (Λ*δ)) +
           (μH[1] : Measure ℂ) (lemniscate (p k) \ closedBall 0 (Λ*δ)):=h118
     _≤ofReal ((2*(n:ℝ)*Λ-ε_gap/2)*δ) +
           ((μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)) +
             ofReal ((C_out/Λ)*δ)):=add_le_add h115 h116
     _=(ofReal ((2*(n:ℝ)*Λ-ε_gap/2)*δ)+ofReal ((C_out/Λ)*δ)) +
           (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)):=by
           ring
     _≤ofReal (2*(n:ℝ)*Λ*δ) +
           (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)) :=
           add_le_add_left h121 _
     _≤(μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X])∩closedBall 0 (Λ*δ)) +
           (μH[1] : Measure ℂ) (lemniscate (X^n-1:ℂ[X]) \ closedBall 0 (Λ*δ)) :=
           add_le_add_left ((congrArg ENNReal.ofReal (mul_assoc (2*(n:ℝ)) Λ δ)).le.trans h117) _
     _=lemniscateLength (X^n-1:ℂ[X]):=hmodel_split.symm
 exact not_lt_of_ge h123 (h12 k).2.2.2.2
end Erdos114LocalModel
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
 Erdos114LocalModel.D110
