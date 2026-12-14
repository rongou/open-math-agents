import OMAStatements.S_mo_93008
import Mathlib

-- Credit: @dynamicwebpaige

namespace MO93008
open scoped Pointwise
open Real (sin cos sqrt sq_sqrt sin_sub cos_sub sin_add cos_add dist_eq sqrt_pos sin_add_two_pi cos_add_two_pi sin_sq_add_cos_sq cos_sq_add_sin_sq sin_pos_of_pos_of_lt_pi sin_nonneg_of_nonneg_of_le_pi sqrt_nonneg sqrt_le_sqrt sqrt_mul sin_neg cos_neg pi_pos norm_eq_abs sin_zero cos_zero sin_pi cos_pi sin_pi_div_two cos_pi_div_two abs_cos_le_one abs_sin_le_one sqrt_sq sqrt_one continuous_sqrt cos_sub_two_pi sin_sub_two_pi cos_add_pi_div_two sin_add_pi_div_two)
open Prod (fst_add snd_add fst_sub snd_sub smul_fst smul_snd)
open Nat (mod_eq_of_lt mod_lt add_mod_left cast_pow cast_ofNat cast_mul add_sub_cancel)
open Finset (mem_filter sum_congr sum_add_distrib sum_nonneg sum_le_sum single_le_sum sum_mul mul_sum sum_div sum_erase add_sum_erase mem_erase sum_insert card_univ card_erase_of_mem)
open ENNReal (ofReal_mul ofReal_add ofReal_le_ofReal ofReal_le_ofReal_iff ofReal_pos ofReal_toReal toReal_nonneg ofReal_ne_top ofReal_zero ofReal_one ofReal_eq_ofReal_iff ofReal_sum_of_nonneg toReal_add toReal_pos ofReal_lt_top toReal_ofReal)
open Real renaming pi → PI, sin_pos_of_pos_of_lt_pi → sP, sin_nonneg_of_nonneg_of_le_pi → sN, sin_sq_add_cos_sq → s2c2, cos_sq_add_sin_sq → c2s2, sin_add_two_pi → s2p, cos_add_two_pi → c2p, sq_sqrt → sqS, sin_sub → sSb, cos_sub → cSb, dist_eq → dEq, sqrt_pos → sQp, sqrt_nonneg → sQn, sqrt_le_sqrt → sQl
open ENNReal renaming ofReal → oR, ofReal_le_ofReal_iff → oRI, ofReal_le_ofReal → oRL, ofReal_toReal → oRt, toReal_nonneg → tRn, ofReal_ne_top → oRT, ofReal_mul → oRm, ofReal_add → oRa, ofReal_pos → oRp, ofReal_zero → oR0
open MeasureTheory renaming volume → vol, measure_mono → mM, NullMeasurableSet → NMeaS
open Set renaming mem_ofPred_eq → mOp
open Prod renaming fst_add → fA, snd_add → sdA, fst_sub → fS, snd_sub → sdS, smul_fst → smF, smul_snd → smS
open Nat renaming mod_eq_of_lt → mLt, mod_lt → mLd, add_mod_left → aMl, cast_pow → cPw, cast_ofNat → cON
open Finset renaming univ → fU, mem_univ → fmU, mem_filter → fmF, sum_congr → fsCg, sum_add_distrib → fsAd, sum_nonneg → fsNn, sum_le_sum → fsLe, single_le_sum → fsS, mul_sum → fMs
open _root_ renaming mul_le_mul_of_nonneg_left → mlL, mul_le_mul_of_nonneg_right → mlR, le_of_lt → lL, ne_of_gt → nG, mul_nonneg → mN, div_nonneg → dN, sq_nonneg → sQ, continuous_const → cC, eq_or_lt_of_le → eL, smul_eq_mul → sEm, abs_of_pos → aOp, le_trans → lT, mul_pos → mP, div_pos → dP, IsCompact → IsC, MeasurableSet → MeaS, Convex → Cvx, Continuous → Cnt
open MeasureTheory Set
abbrev P2 := ℝ × ℝ
abbrev SP := Set P2
def L0 (u v : P2) : ℝ:=u.1*v.2 - u.2*v.1
def dot (u v : P2) : ℝ:=u.1*v.1+u.2*v.2
def L1 (u : P2) : ℝ:=u.1 ^ 2+u.2 ^ 2
def L3 (a b c d : ℝ) : (P2) →ₗ[ℝ] (P2) where
 toFun p:=(a*p.1+b*p.2,c*p.1+d*p.2)
 map_add' p q:=by ext <;> simp <;> ring
 map_smul' r p:=by ext <;> simp <;> ring
lemma L4 :
  Measure.IsAddHaarMeasure (vol : Measure (P2)):=by
 rw [Measure.volume_eq_prod]
 infer_instance
lemma det_lin2 (a b c d : ℝ) : LinearMap.det (L3 a b c d)=a*d - b*c:=by
 rw [<- LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)];rw [Matrix.det_fin_two];simp [LinearMap.toMatrix_apply,L3,Module.Basis.finTwoProd]
lemma L5 (a b c d : ℝ) (S : SP) :
  vol (L3 a b c d '' S)=oR |a*d - b*c| * vol S:=by
 have:=L4;have h:=Measure.addHaar_image_linearMap (μ:=(vol : Measure (P2)))
  (L3 a b c d) S
 rw [det_lin2] at h;exact h
lemma L6 (a b c d : ℝ) (hdet : a*d - b*c=1) (S : SP) :
  vol (L3 a b c d '' S)=vol S:=by
 rw [L5 a b c d S,hdet]
 simp
lemma L7 (M : ℝ) (hM : 0 < M) (S : SP) :
  vol ((fun p : P2 => (M*p.1,p.2)) '' S)=oR M*vol S:=by
 have heq : (fun p : P2 => (M*p.1,p.2))=(L3 M 0 0 1):=by
  ext p <;> simp [L3]
 rw [heq,L5 M 0 0 1 S];simp [aOp hM]
lemma L8 (S : SP) :
  vol ((fun p : P2 => (p.2,p.1)) '' S)=vol S:=by
 have heq : (fun p : P2 => (p.2,p.1))=(L3 0 1 1 0):=by
  ext p <;> simp [L3]
 rw [heq,L5 0 1 1 0 S]
 simp
lemma L9 (a b c d e f : ℝ) (S : SP) :
  vol ((fun p : P2 => (a*p.1+b*p.2+e,c*p.1+d*p.2+f)) '' S) =
    oR |a*d - b*c| * vol S:=by
 have hcomp :
    (fun p : P2 => (a*p.1+b*p.2+e,c*p.1+d*p.2+f)) '' S =
     (fun q : P2 => q+(e,f)) '' (L3 a b c d '' S):=by
  ext q
  simp only [mem_image,L3,LinearMap.coe_mk,AddHom.coe_mk]
  constructor
  . rintro ⟨p,hp,rfl⟩
    exact ⟨(a*p.1+b*p.2,c*p.1+d*p.2),⟨p,hp,rfl⟩,rfl⟩
  . rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,rfl⟩
 have:=L4;rw [hcomp,image_add_right,measure_preimage_add_right,L5 a b c d S]
lemma L10 (α β γ : ℝ) : Cvx ℝ {p : P2 | α*p.1+β*p.2<=γ} := by
 intro x hx y hy u v hu hv huv
 change α*(u*x.1+v*y.1)+β*(u*x.2+v*y.2)<=γ;have hx' : α*x.1+β*x.2<=γ:=hx;have hy' : α*y.1+β*y.2<=γ:=hy
 calc α*(u*x.1+v*y.1)+β*(u*x.2+v*y.2)
   = u*(α*x.1+β*x.2)+v*(α*y.1+β*y.2):=by ring
  _ <= u*γ+v*γ:=add_le_add (mlL hx' hu) (mlL hy' hv)
  _ = (u+v)*γ:=by ring
  _ = γ:=by rw [huv,one_mul]
lemma L11 (α β γ : ℝ) : Cvx ℝ {p : P2 | γ<=α*p.1+β*p.2} := by
 have h : {p : P2 | γ<=α*p.1+β*p.2} =
   {p : P2 | (-α)*p.1+(-β)*p.2<=-γ} := by
  ext p;change (γ<=α*p.1+β*p.2) ↔ ((-α)*p.1+(-β)*p.2<=-γ)
  constructor <;> intro h <;> linarith
 rw [h];exact L10 (-α) (-β) (-γ)
lemma L12 (c : ℝ) : vol {p : P2 | p.1=c} = 0:=by
 have h : {p : P2 | p.1=c} = ({c} : Set ℝ) ×ˢ (univ : Set ℝ):=by
  ext p;simp
 rw [h,Measure.volume_eq_prod,Measure.prod_prod]
 simp
lemma L13 {a b m₁ c₁ m₂ c₂ : ℝ} (hab : a<=b)
  (ha : m₁*a+c₁<=m₂*a+c₂) (hb : m₁*b+c₁<=m₂*b+c₂) :
  vol {p : P2 | a<=p.1 /\ p.1<=b /\ m₁*p.1+c₁<=p.2 /\ p.2<=m₂*p.1+c₂} =
    oR
     ((((m₂*a+c₂) - (m₁*a+c₁))+((m₂*b+c₂) - (m₁*b+c₁))) / 2*(b - a)):=by
 set S : SP :=
  {p : P2 | a<=p.1 /\ p.1<=b /\ m₁*p.1+c₁<=p.2 /\ p.2<=m₂*p.1+c₂}
 have hmeas : MeaS S:=by
  have h1 : MeaS {p : P2 | a<=p.1} :=
    (isClosed_le cC continuous_fst).measurableSet
  have h2 : MeaS {p : P2 | p.1<=b} :=
    (isClosed_le continuous_fst cC).measurableSet
  have h3 : MeaS {p : P2 | m₁*p.1+c₁<=p.2} :=
    (isClosed_le ((cC.mul continuous_fst).add cC) continuous_snd).measurableSet
  have h4 : MeaS {p : P2 | p.2<=m₂*p.1+c₂} :=
    (isClosed_le continuous_snd ((cC.mul continuous_fst).add cC)).measurableSet
  exact h1.inter (h2.inter (h3.inter h4))
 rw [Measure.volume_eq_prod,Measure.prod_apply hmeas];have hslice : ∀ x : ℝ,vol (Prod.mk x ⁻¹' S) =
    (Icc a b).indicator (fun x => oR ((m₂ - m₁)*x+(c₂ - c₁))) x:=by
  intro x
  by_cases hx : x ∈ Icc a b
  . rw [indicator_of_mem hx]
    have hpre : Prod.mk x ⁻¹' S=Icc (m₁*x+c₁) (m₂*x+c₂):=by
     ext y;simp [S,hx.1,hx.2]
    rw [hpre,Real.volume_Icc];congr 1;ring
  . rw [indicator_of_notMem hx]
    have hpre : Prod.mk x ⁻¹' S = ∅ := by
     ext y;simp only [mem_preimage,mem_empty_iff_false,iff_false]
     intro h;exact hx ⟨h.1,h.2.1⟩
    rw [hpre,measure_empty]
 simp_rw [hslice];rw [lintegral_indicator measurableSet_Icc];have hnonneg : ∀ x ∈ Icc a b,0<=(m₂ - m₁)*x+(c₂ - c₁):=by
  intro x hx
  rcases eL hab with rfl | hlt
  . have : x=a:=le_antisymm hx.2 hx.1
    subst this;linarith
  . have ht1 : 0<=(x - a) / (b - a):=dN (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab)
    have ht2 : 0<=(b - x) / (b - a):=dN (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab);have hlin : (m₂ - m₁)*x+(c₂ - c₁) =
      ((b - x) / (b - a))*((m₂*a+c₂) - (m₁*a+c₁)) +
      ((x - a) / (b - a))*((m₂*b+c₂) - (m₁*b+c₁)):=by
     field_simp [sub_ne_zero.mpr (nG hlt)];ring
    rw [hlin];nlinarith
 have hcont : Cnt (fun x => (m₂ - m₁)*x+(c₂ - c₁)):=by fun_prop
 rw [<- ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
  (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]
 rw [MeasureTheory.integral_Icc_eq_integral_Ioc,<- intervalIntegral.integral_of_le hab];have hderiv : ∀ x ∈ uIcc a b,
    HasDerivAt (fun x : ℝ => (m₂ - m₁) / 2*x ^ 2+(c₂ - c₁)*x) ((m₂ - m₁)*x+(c₂ - c₁)) x:=by
  intro x _
  have h1:=HasDerivAt.const_mul ((m₂ - m₁) / 2) (hasDerivAt_pow 2 x);have h2:=HasDerivAt.const_mul (c₂ - c₁) (hasDerivAt_id x);have h3:=h1.add h2
  refine h3.congr_deriv ?_
  simp only [cON,Nat.reduceSub,pow_one,mul_one];ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)];congr 1;ring
lemma L14 :
  vol {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1+p.2<=1} = oR (1 / 2):=by
 have h : {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1+p.2<=1} =
    {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} := by
  ext p;simp only [mOp]
  constructor
  . rintro ⟨h1,h2,h3⟩;refine ⟨h1,by linarith,by linarith,by linarith⟩
  . rintro ⟨h1,h2,h3,h4⟩;refine ⟨h1,by linarith,by linarith⟩
 rw [h,L13 (by norm_num) (by norm_num) (by norm_num)];norm_num
lemma L15 (P Q R : P2) :
  vol (convexHull ℝ ({P,Q,R} : SP)) =
    oR (|L0 (Q - P) (R - P)| / 2):=by
 set stdT : SP:={p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1+p.2<=1};set f : (P2) -> (P2) :=
  fun p => ((Q.1 - P.1)*p.1+(R.1 - P.1)*p.2+P.1,
          (Q.2 - P.2)*p.1+(R.2 - P.2)*p.2+P.2)
 have himg : convexHull ℝ ({P,Q,R} : SP)=f '' stdT:=by
  apply le_antisymm
  . have hconv : Cvx ℝ (f '' stdT):=by
      have hstd : Cvx ℝ stdT:=by
       have : stdT={p | 0<=1*p.1+0*p.2} ∩ {p | 0<=0*p.1+1*p.2} ∩
          {p | 1*p.1+1*p.2<=1} := by ext p;simp [stdT];tauto
       rw [this];exact ((L11 1 0 0).inter (L11 0 1 0)).inter (L10 1 1 1)
      have hcomp : f '' stdT =
         (fun q => P+q) '' (L3 (Q.1 - P.1) (R.1 - P.1) (Q.2 - P.2) (R.2 - P.2) '' stdT):=by
       ext q;simp only [mem_image,f,L3,LinearMap.coe_mk,AddHom.coe_mk]
       constructor
       . rintro ⟨p,hp,rfl⟩
         refine ⟨_,⟨p,hp,rfl⟩,?_⟩;ext <;> simp <;> ring
       . rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
         refine ⟨p,hp,?_⟩;ext <;> simp <;> ring
      rw [hcomp];exact (hstd.linear_image (L3 (Q.1 - P.1) (R.1 - P.1) (Q.2 - P.2) (R.2 - P.2))).translate P
    apply convexHull_min _ hconv
    intro x hx
    rcases hx with rfl | rfl | rfl
    . exact ⟨(0,0),⟨le_rfl,le_rfl,by norm_num⟩,by ext <;> simp [f]⟩
    . exact ⟨(1,0),⟨by norm_num,le_rfl,by norm_num⟩,by ext <;> simp [f]⟩
    . exact ⟨(0,1),⟨le_rfl,by norm_num,by norm_num⟩,by ext <;> simp [f]⟩
  . rintro _ ⟨⟨s,t⟩,⟨hs,ht,hst⟩,rfl⟩
    have hP : P ∈ convexHull ℝ ({P,Q,R} : SP):=subset_convexHull _ _ (by simp);have hQ : Q ∈ convexHull ℝ ({P,Q,R} : SP):=subset_convexHull _ _ (by simp);have hR : R ∈ convexHull ℝ ({P,Q,R} : SP):=subset_convexHull _ _ (by simp);have hc:=convex_convexHull ℝ ({P,Q,R} : SP)
    by_cases h0 : s+t=0
    . have hs0 : s=0:=by linarith
      have ht0 : t=0:=by linarith
      subst hs0;subst ht0
      convert hP using 1;ext <;> simp [f]
    . have hpos : 0 < s+t:=lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have hQR : (s / (s+t)) • Q+(t / (s+t)) • R ∈ convexHull ℝ ({P,Q,R} : SP) :=
       hc hQ hR (dN hs (lL hpos)) (dN ht (lL hpos))
         (by field_simp [h0])
      have hcomb:=hc hP hQR (by linarith : 0<=1 - (s+t)) (lL hpos) (by ring)
      convert hcomb using 1
      ext <;> simp [f,smF,smS,fA,sdA] <;>
       field_simp [h0] <;> ring
 rw [himg,L9,L14,<- oRm (abs_nonneg _)];congr 1;simp only [L0,fS,sdS];ring
lemma L16 {S : SP} (c : ℝ) :
  vol S=vol (S ∩ {p | p.1<=c})+vol (S ∩ {p | c<=p.1}):=by
 have hmeas : MeaS {p : P2 | p.1<=c} :=
  (isClosed_le continuous_fst cC).measurableSet
 have hcompl : S \ {p | p.1<=c} = S ∩ {p | c < p.1} := by
  ext p;simp [not_le]
 have hdiff : vol (S ∩ {p : P2 | c<=p.1})=vol (S ∩ {p : P2 | c < p.1}):=by
  refine le_antisymm ?_ (mM (by
   intro p ⟨hp1,hp2⟩
   have hlt : c < p.1:=hp2;exact ⟨hp1,lL hlt⟩))
  calc vol (S ∩ {p : P2 | c<=p.1})
    <= vol ((S ∩ {p : P2 | c < p.1}) ∪ {p : P2 | p.1=c}):=mM (by
     intro p ⟨hp,hle⟩
     have hle' : c<=p.1:=hle
     rcases eL hle' with heq | hlt
     . exact Or.inr heq.symm
     . exact Or.inl ⟨hp,hlt⟩)
   _ <= vol (S ∩ {p : P2 | c < p.1})+vol {p : P2 | p.1=c} := measure_union_le _ _
   _ = vol (S ∩ {p : P2 | c < p.1}):=by rw [L12,add_zero]
 rw [hdiff,<- hcompl];exact (measure_inter_add_sdiff S hmeas).symm
lemma L17 {A : SP} (hA : Cvx ℝ A) :
  vol (interior A)=vol A:=by
 have:=L4;have hfr : vol (frontier A)=0:=hA.addHaar_frontier vol
 refine le_antisymm (mM interior_subset) ?_
 calc vol A
   <= vol (interior A ∪ frontier A):=mM (by
    intro x hx
    by_cases h : x ∈ interior A
    . exact Or.inl h
    . exact Or.inr ⟨subset_closure hx,h⟩)
  _ <= vol (interior A)+vol (frontier A):=measure_union_le _ _
  _ = vol (interior A):=by rw [hfr,add_zero]
lemma L18 {A : SP} (hA : Cvx ℝ A) :
   (A : SP) =ᵐ[vol] closure A:=by
 have:=L4;rw [ae_eq_set]
 constructor
 . exact measure_mono_null (by intro x hx;exact absurd (subset_closure hx.1) hx.2) measure_empty
 . exact measure_mono_null (by intro x ⟨hx1,hx2⟩;exact ⟨hx1,fun hi => hx2 (interior_subset hi)⟩)
    (hA.addHaar_frontier vol)
lemma L19 {A : SP} (hA : Cvx ℝ A)
  (hpos : 0 < vol A) : (interior A).Nonempty:=by
 rw [<- L17 hA] at hpos
 by_contra h
 rw [not_nonempty_iff_eq_empty.mp h,measure_empty] at hpos;exact lt_irrefl 0 hpos
lemma L20 {A : SP} (hA : Cvx ℝ A)
  (hpos : 0 < vol A) (hfin : vol A < ⊤) : Bornology.IsBounded A:=by
 obtain ⟨x₀,hx₀⟩:=L19 hA hpos
 obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
 have hballA : Metric.ball x₀ r ⊆ A:=hball.trans interior_subset;rw [Metric.isBounded_iff_subset_closedBall x₀]
 by_contra hnot
 push Not at hnot;set M : ℝ:=(vol A).toReal;have hM0 : 0<=M:=tRn;set R : ℝ:=(4*M+4) / r+r+1
 obtain ⟨y,hyA,hyR⟩:=not_subset.mp (hnot R)
 have hdist : R < dist y x₀:=by
  simpa [Metric.mem_closedBall,not_le] using hyR
 set v : P2:=y - x₀;have hv_norm : R < max |v.1| |v.2| := by
  simpa [Prod.dist_eq,dEq,v] using hdist
 set s : ℝ:=r / 2;have hs : 0 < s:=by simp only [s];linarith
 have hs_lt : s < r:=by simp only [s];linarith
 have hsR : 2*M+2<=s*R:=by
  have h1 : s*((4*M+4) / r)=2*M+2:=by
    simp only [s];field_simp [nG hr];ring
  have h2 : 0<=s*(r+1):=by positivity
  have h3 : s*R=s*((4*M+4) / r)+s*(r+1):=by simp only [R];ring
  linarith
 have htri_large : ∃ z ∈ A,oR (M+1)<=vol (convexHull ℝ ({x₀,z,y} : SP)):=by
  by_cases h1 : |v.2| <= |v.1|
  . have hv1 : R < |v.1| := by rwa [max_eq_left h1] at hv_norm
    refine ⟨x₀+(0,s),hballA ?_,?_⟩
    . simp only [Metric.mem_ball,Prod.dist_eq,dEq,fA,sdA,
       add_zero,sub_self,abs_zero,add_sub_cancel_left]
      rw [max_eq_right (abs_nonneg s),aOp hs];exact hs_lt
    . rw [L15]
      apply oRL
      have hcr : |L0 (x₀+(0,s) - x₀) (y - x₀)| = s * |v.1| := by
       have : L0 (x₀+(0,s) - x₀) (y - x₀)=-(s*v.1):=by
        simp [L0,v]
       rw [this,abs_neg,abs_mul,aOp hs]
      rw [hcr];have : s*R < s * |v.1| := mul_lt_mul_of_pos_left hv1 hs;linarith
  . push Not at h1
    have hv2 : R < |v.2| := by rwa [max_eq_right (lL h1)] at hv_norm
    refine ⟨x₀+(s,0),hballA ?_,?_⟩
    . simp only [Metric.mem_ball,Prod.dist_eq,dEq,fA,sdA,
       add_zero,sub_self,abs_zero,add_sub_cancel_left]
      rw [max_eq_left (abs_nonneg s),aOp hs];exact hs_lt
    . rw [L15]
      apply oRL
      have hcr : |L0 (x₀+(s,0) - x₀) (y - x₀)| = s * |v.2| := by
       have : L0 (x₀+(s,0) - x₀) (y - x₀)=s*v.2:=by
        simp [L0,v]
       rw [this,abs_mul,aOp hs]
      rw [hcr];have : s*R < s * |v.2| := mul_lt_mul_of_pos_left hv2 hs;linarith
 obtain ⟨z,hzA,hle⟩:=htri_large
 have hsub : convexHull ℝ ({x₀,z,y} : SP) ⊆ A :=
  convexHull_min (by
    intro p hp
    rcases hp with rfl | rfl | rfl
    . exact interior_subset hx₀
    . exact hzA
    . exact hyA) hA
 have hbound : oR (M+1)<=vol A:=hle.trans (mM hsub);have hEq : oR M=vol A:=oRt (ne_of_lt hfin);rw [<- hEq] at hbound;have hle' : M+1<=M:=(oRI tRn).mp hbound;linarith
lemma L21 {A : SP} (hA : Cvx ℝ A)
  (hpos : 0 < vol A) (hfin : vol A < ⊤) : IsC (closure A) :=
 (L20 hA hpos hfin).isCompact_closure
lemma exists_mid {a b : ℝ} (hb : 0 < b) (_hba : b < a)
   (h1 : 2*a < 5*b) (h2 : 3*b<=2*a) :
   (5*b - 2*a) ^ 2 / (8*b) ∈ OMA.S_mo_93008.tripleValues a b:=by
 set t : ℝ:=2*b / (2*a+b);set M : ℝ:=(2*a+b) ^ 2 / (4*b);have h2ab : 0 < 2*a+b:=by linarith
 have hM : 0 < M:=by positivity
 have ht_pos : 0 < t:=by positivity
 have ht_gt : 1 / 3 < t:=by
   rw [div_lt_div_iff₀ (by norm_num) h2ab];linarith
 have ht_le : t<=1 / 2:=by
   rw [div_le_div_iff₀ h2ab (by norm_num)];linarith
 set S0 : SP:={p | 0<=p.1 /\ p.1<=t /\ 0<=p.2 /\ p.1+p.2<=1};set S1 : SP:={p | 0<=p.1 /\ 0<=p.2 /\ p.2<=t /\ p.1+p.2<=1};set S2 : SP:={p | 0<=p.1 /\ 0<=p.2 /\ 1 - t<=p.1+p.2 /\ p.1+p.2<=1};set S : Fin 3 -> SP := ![S0,S1,S2];set f : (P2) -> (P2):=fun p => (M*p.1,p.2)
 have hf_inj : Function.Injective f:=by
   intro p q hpq
   simp only [f,Prod.mk.injEq] at hpq;exact Prod.ext (mul_left_cancel₀ (nG hM) hpq.1) hpq.2
 refine ⟨fun i => f '' S i,?_,?_,?_,?_⟩
 . intro i
   have hconvS : Cvx ℝ (S i):=by
     fin_cases i
     . change Cvx ℝ S0
       have : S0={p | 0<=1*p.1+0*p.2} ∩ {p | 1*p.1+0*p.2<=t} ∩
          {p | 0<=0*p.1+1*p.2} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S0];tauto
       rw [this];exact (((L11 1 0 0).inter (L10 1 0 t)).inter
         (L11 0 1 0)).inter (L10 1 1 1)
     . change Cvx ℝ S1
       have : S1={p | 0<=1*p.1+0*p.2} ∩ {p | 0<=0*p.1+1*p.2} ∩
          {p | 0*p.1+1*p.2<=t} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S1];tauto
       rw [this];exact (((L11 1 0 0).inter (L11 0 1 0)).inter
         (L10 0 1 t)).inter (L10 1 1 1)
     . change Cvx ℝ S2
       have : S2={p | 0<=1*p.1+0*p.2} ∩ {p | 0<=0*p.1+1*p.2} ∩
          {p | 1 - t<=1*p.1+1*p.2} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S2];tauto
       rw [this];exact (((L11 1 0 0).inter (L11 0 1 0)).inter
         (L11 1 1 (1 - t))).inter (L10 1 1 1)
   have hlin : f=(L3 M 0 0 1):=by ext p <;> simp [f,L3]
   rw [hlin];exact hconvS.linear_image (L3 M 0 0 1)
 . have hvol0 : vol S0=oR (t*(2 - t) / 2):=by
     have h : S0={p | 0<=p.1 /\ p.1<=t /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} := by
       ext p;simp only [S0,mOp]
       constructor <;> intro h <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
     rw [h,L13 (lL ht_pos) (by norm_num) (by linarith)];congr 1;ring
   have hvol1 : vol S1=oR (t*(2 - t) / 2):=by
     have hswap : S1=(fun p : P2 => (p.2,p.1)) '' S0:=by
       ext ⟨x,y⟩;simp only [S1,S0,mem_image,mOp,Prod.exists,Prod.mk.injEq]
       constructor
       . intro h;exact ⟨y,x,⟨h.2.1,h.2.2.1,h.1,by linarith⟩,rfl,rfl⟩
       . rintro ⟨u,v,h,rfl,rfl⟩;exact ⟨h.2.2.1,h.1,h.2.1,by linarith⟩
     rw [hswap,L8,hvol0]
   have hvol2 : vol S2=oR (t*(2 - t) / 2):=by
     rw [L16 (1 - t)];have hL : S2 ∩ {p | p.1<=1 - t} =
         {p | 0<=p.1 /\ p.1<=1 - t /\ (-1)*p.1+(1 - t)<=p.2 /\ p.2<=(-1)*p.1+1} := by
       ext p;simp only [S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩;refine ⟨h1,h5,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩;refine ⟨⟨h1,by linarith,by linarith,by linarith⟩,h2⟩
     have hR : S2 ∩ {p | 1 - t<=p.1} =
         {p | 1 - t<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} := by
       ext p;simp only [S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩;refine ⟨h5,by linarith,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩;refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,h1⟩
     rw [hL,hR,L13 (by linarith) (by linarith) (by linarith),
       L13 (by linarith) (by linarith) (by norm_num)]
     rw [<- oRa (by nlinarith) (by nlinarith)];congr 1;ring
   have hMa : M*(t*(2 - t) / 2)=a:=by
     simp only [M,t];field_simp [nG hb,nG h2ab];ring
   intro i
   rw [L7 M hM]
   fin_cases i
   . change oR M*vol S0=oR a
     rw [hvol0,<- oRm (lL hM),hMa]
   . change oR M*vol S1=oR a
     rw [hvol1,<- oRm (lL hM),hMa]
   . change oR M*vol S2=oR a
     rw [hvol2,<- oRm (lL hM),hMa]
 . have h01 : vol (S0 ∩ S1)=oR (t ^ 2):=by
     have h : S0 ∩ S1={p | 0<=p.1 /\ p.1<=t /\ 0*p.1+0<=p.2 /\ p.2<=0*p.1+t} := by
       ext p;simp only [S0,S1,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨h1,h2,h3,_⟩,⟨_,_,h4,_⟩⟩;refine ⟨h1,h2,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩
         refine ⟨⟨h1,h2,by linarith,by linarith⟩,⟨h1,by linarith,by linarith,by linarith⟩⟩
     rw [h,L13 (lL ht_pos) (by linarith) (by linarith)];congr 1;ring
   have h02 : vol (S0 ∩ S2)=oR (t ^ 2):=by
     have h : S0 ∩ S2 =
         {p | 0<=p.1 /\ p.1<=t /\ (-1)*p.1+(1 - t)<=p.2 /\ p.2<=(-1)*p.1+1} := by
       ext p;simp only [S0,S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨h1,h2,_,_⟩,⟨_,_,h3,h4⟩⟩;refine ⟨h1,h2,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩
         refine ⟨⟨h1,h2,by linarith,by linarith⟩,⟨h1,by linarith,by linarith,by linarith⟩⟩
     rw [h,L13 (lL ht_pos) (by linarith) (by linarith)];congr 1;ring
   have h12 : vol (S1 ∩ S2)=oR (t ^ 2):=by
     have hswap : S1 ∩ S2=(fun p : P2 => (p.2,p.1)) '' (S0 ∩ S2):=by
       ext ⟨x,y⟩;simp only [S0,S1,S2,mem_inter_iff,mem_image,mOp,Prod.exists,Prod.mk.injEq]
       constructor
       . rintro ⟨⟨h1,h2,h3,h4⟩,⟨_,_,h5,_⟩⟩
         exact ⟨y,x,⟨⟨h2,h3,h1,by linarith⟩,⟨h2,h1,by linarith,by linarith⟩⟩,rfl,rfl⟩
       . rintro ⟨u,v,⟨⟨h1,h2,h3,h4⟩,⟨_,_,h5,_⟩⟩,rfl,rfl⟩
         exact ⟨⟨h3,h1,h2,by linarith⟩,⟨h3,h1,by linarith,by linarith⟩⟩
     rw [hswap,L8,h02]
   have hMb : M*t ^ 2=b:=by
     simp only [M,t];field_simp [nG hb,nG h2ab];ring
   intro i j hij
   rw [<- image_inter hf_inj,L7 M hM]
   fin_cases i <;> fin_cases j
   . exact absurd rfl hij
   . change oR M*vol (S0 ∩ S1)=oR b
     rw [h01,<- oRm (lL hM),hMb]
   . change oR M*vol (S0 ∩ S2)=oR b
     rw [h02,<- oRm (lL hM),hMb]
   . change oR M*vol (S1 ∩ S0)=oR b
     rw [inter_comm,h01,<- oRm (lL hM),hMb]
   . exact absurd rfl hij
   . change oR M*vol (S1 ∩ S2)=oR b
     rw [h12,<- oRm (lL hM),hMb]
   . change oR M*vol (S2 ∩ S0)=oR b
     rw [inter_comm,h02,<- oRm (lL hM),hMb]
   . change oR M*vol (S2 ∩ S1)=oR b
     rw [inter_comm,h12,<- oRm (lL hM),hMb]
   . exact absurd rfl hij
 . have h012 : vol (S0 ∩ S1 ∩ S2)=oR ((3*t - 1) ^ 2 / 2):=by
     have h : S0 ∩ S1 ∩ S2 =
         {p | 1 - 2*t<=p.1 /\ p.1<=t /\ (-1)*p.1+(1 - t)<=p.2 /\ p.2<=0*p.1+t} := by
       ext p;simp only [S0,S1,S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨⟨h1,h2,h3,_⟩,⟨_,_,h4,_⟩⟩,⟨_,_,h5,_⟩⟩
         refine ⟨by linarith,h2,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩
         refine ⟨⟨⟨by linarith,h2,by linarith,by linarith⟩,
          ⟨by linarith,by linarith,by linarith,by linarith⟩⟩,
          ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
     rw [h,L13 (by linarith) (by linarith) (by linarith)];congr 1;ring
   have hMc : M*((3*t - 1) ^ 2 / 2)=(5*b - 2*a) ^ 2 / (8*b):=by
     simp only [M,t];field_simp [nG hb,nG h2ab];ring
   change _ = (vol (f '' S0 ∩ f '' S1 ∩ f '' S2)).toReal;rw [<- image_inter hf_inj,<- image_inter hf_inj,L7 M hM,h012,
     <- oRm (lL hM),hMc,toReal_ofReal (by positivity)]
lemma exists_high {a b : ℝ} (_hb : 0 < b) (hba : b < a) (h3 : 2*a < 3*b) :
   2*b - a ∈ OMA.S_mo_93008.tripleValues a b:=by
 set u : ℝ:=sqrt ((a - b) / (2*a - b));set t : ℝ:=1 - u;set M : ℝ:=2*(2*a - b);have h2ab : 0 < 2*a - b:=by linarith
 have hM : 0 < M:=by linarith
 have hu_pos : 0 < u:=sQp.mpr (dP (by linarith) h2ab);have hu_sq : u ^ 2=(a - b) / (2*a - b):=sqS (lL (dP (by linarith) h2ab));have hu_lt : u < 1 / 2:=by
   have : u ^ 2 < (1 / 2 : ℝ) ^ 2:=by
     rw [hu_sq,div_lt_iff₀ h2ab];linarith
   nlinarith
 set T : SP:={p | 0<=p.1 /\ 0<=p.2 /\ p.1+p.2<=1};set C0 : SP:={p | t < p.1 /\ 0<=p.2 /\ p.1+p.2<=1};set C1 : SP:={p | 0<=p.1 /\ t < p.2 /\ p.1+p.2<=1};set C2 : SP:={p | 0<=p.1 /\ 0<=p.2 /\ p.1+p.2 < u};set S0 : SP:={p | 0<=p.1 /\ p.1<=t /\ 0<=p.2 /\ p.1+p.2<=1};set S1 : SP:={p | 0<=p.1 /\ 0<=p.2 /\ p.2<=t /\ p.1+p.2<=1};set S2 : SP:={p | 0<=p.1 /\ 0<=p.2 /\ u<=p.1+p.2 /\ p.1+p.2<=1}
 set S : Fin 3 -> SP := ![S0,S1,S2];set f : (P2) -> (P2):=fun p => (M*p.1,p.2)
 have hf_inj : Function.Injective f:=by
   intro p q hpq
   simp only [f,Prod.mk.injEq] at hpq;exact Prod.ext (mul_left_cancel₀ (nG hM) hpq.1) hpq.2
 have hvolC0 : vol C0=oR (u ^ 2 / 2):=by
   have hcl : vol {p : P2 | t<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} =
       oR (u ^ 2 / 2):=by
     rw [L13 (by linarith) (by linarith) (by norm_num)];congr 1;simp only [t];ring
   have hsub : C0 ⊆ {p : P2 | t<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} := by
     intro p ⟨h1,h2,h3⟩;refine ⟨lL h1,by linarith,by linarith,by linarith⟩
   have hdiff : {p : P2 | t<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} ⊆
       C0 ∪ {p | p.1=t} := by
     intro p ⟨h1,h2,h3,h4⟩
     rcases eL h1 with heq | hlt
     . exact Or.inr heq.symm
     . exact Or.inl ⟨hlt,by linarith,by linarith⟩
   rw [<- hcl];exact le_antisymm (mM hsub) (by
     calc vol {p : P2 | t<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1}
         <= vol (C0 ∪ {p : P2 | p.1=t}):=mM hdiff
       _ <= vol C0+vol {p : P2 | p.1=t} := measure_union_le _ _
       _ = vol C0:=by rw [L12,add_zero])
 have hvolC1 : vol C1=oR (u ^ 2 / 2):=by
   have hswap : C1=(fun p : P2 => (p.2,p.1)) '' C0:=by
     ext ⟨x,y⟩;simp only [C1,C0,mem_image,mOp,Prod.exists,Prod.mk.injEq]
     constructor
     . intro h;exact ⟨y,x,⟨h.2.1,h.1,by linarith⟩,rfl,rfl⟩
     . rintro ⟨p1,p2,h,rfl,rfl⟩;exact ⟨h.2.1,h.1,by linarith⟩
   rw [hswap,L8,hvolC0]
 have hvolC2 : vol C2=oR (u ^ 2 / 2):=by
   have hcl : vol {p : P2 | 0<=p.1 /\ p.1<=u /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+u} =
       oR (u ^ 2 / 2):=by
     rw [L13 (lL hu_pos) (by linarith) (by linarith)];congr 1;ring
   have hsub : C2 ⊆ {p : P2 | 0<=p.1 /\ p.1<=u /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+u} := by
     intro p ⟨h1,h2,h3⟩;refine ⟨h1,by linarith,by linarith,by linarith⟩
   have hdiag : vol {p : P2 | p.1+p.2=u} = 0:=by
     have h : {p : P2 | p.1+p.2=u} = (L3 1 (-1) 0 1) '' {p : P2 | p.1=u} := by
       ext ⟨x,y⟩;simp only [mOp,mem_image,L3,LinearMap.coe_mk,AddHom.coe_mk,Prod.exists,Prod.mk.injEq]
       constructor
       . intro hxy;exact ⟨u,y,rfl,⟨by linarith,by ring⟩⟩
       . rintro ⟨a',b',rfl,⟨rfl,rfl⟩⟩;ring
     rw [h,L5 1 (-1) 0 1,L12,mul_zero]
   have hdiff : {p : P2 | 0<=p.1 /\ p.1<=u /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+u} ⊆
       C2 ∪ {p | p.1+p.2=u} := by
     intro p ⟨h1,h2,h3,h4⟩
     rcases eL (show p.1+p.2<=u by linarith) with heq | hlt
     . exact Or.inr heq
     . exact Or.inl ⟨h1,by linarith,hlt⟩
   rw [<- hcl];exact le_antisymm (mM hsub) (by
     calc vol {p : P2 | 0<=p.1 /\ p.1<=u /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+u}
         <= vol (C2 ∪ {p : P2 | p.1+p.2=u}):=mM hdiff
       _ <= vol C2+vol {p : P2 | p.1+p.2=u} := measure_union_le _ _
       _ = vol C2:=by rw [hdiag,add_zero])
 have hmeasC0 : MeaS C0 :=
   (isOpen_lt cC continuous_fst).measurableSet.inter
     ((isClosed_le cC continuous_snd).measurableSet.inter
       (isClosed_le (continuous_fst.add continuous_snd) cC).measurableSet)
 have hmeasC1 : MeaS C1 :=
   (isClosed_le cC continuous_fst).measurableSet.inter
     ((isOpen_lt cC continuous_snd).measurableSet.inter
       (isClosed_le (continuous_fst.add continuous_snd) cC).measurableSet)
 have hmeasC2 : MeaS C2 :=
   (isClosed_le cC continuous_fst).measurableSet.inter
     ((isClosed_le cC continuous_snd).measurableSet.inter
       (isOpen_lt (continuous_fst.add continuous_snd) cC).measurableSet)
 have hC0T : C0 ⊆ T:=fun p ⟨h1,h2,h3⟩ => ⟨by linarith,h2,h3⟩
 have hC1T : C1 ⊆ T:=fun p ⟨h1,h2,h3⟩ => ⟨h1,by linarith,h3⟩
 have hC2T : C2 ⊆ T:=fun p ⟨h1,h2,h3⟩ => ⟨h1,h2,by linarith⟩
 have hD01 : Disjoint C0 C1:=disjoint_left.mpr fun p h0 h1 => by linarith [h0.1,h1.2.1,h0.2.2]
 have hD02 : Disjoint C0 C2:=disjoint_left.mpr fun p h0 h2 => by linarith [h0.1,h2.2.1,h2.2.2]
 have hD12 : Disjoint C1 C2:=disjoint_left.mpr fun p h1 h2 => by linarith [h1.2.1,h2.1,h2.2.2]
 have hS0 : S0=T \ C0:=by
   ext p;simp only [S0,T,C0,mem_sdiff,mOp,not_and,not_le]
   constructor
   . rintro ⟨h1,h2,h3,h4⟩;exact ⟨⟨h1,h3,h4⟩,fun hlt _ => by linarith⟩
   . rintro ⟨⟨h1,h3,h4⟩,hnot⟩
     refine ⟨h1,not_lt.mp fun hlt => ?_,h3,h4⟩
     have:=hnot hlt h3;linarith
 have hS1 : S1=T \ C1:=by
   ext p;simp only [S1,T,C1,mem_sdiff,mOp,not_and,not_le]
   constructor
   . rintro ⟨h1,h2,h3,h4⟩;exact ⟨⟨h1,h2,h4⟩,fun _ hlt => by linarith⟩
   . rintro ⟨⟨h1,h2,h4⟩,hnot⟩
     refine ⟨h1,h2,not_lt.mp fun hlt => ?_,h4⟩
     have:=hnot h1 hlt;linarith
 have hS2 : S2=T \ C2:=by
   ext p;simp only [S2,T,C2,mem_sdiff,mOp,not_and,not_lt]
   constructor
   . rintro ⟨h1,h2,h3,h4⟩;exact ⟨⟨h1,h2,h4⟩,fun _ _ => h3⟩
   . rintro ⟨⟨h1,h2,h4⟩,hnot⟩;exact ⟨h1,h2,hnot h1 h2,h4⟩
 have hTvol : vol T=oR (1 / 2):=L14;have hdiff_vol : ∀ {X : SP},X ⊆ T -> MeaS X -> ∀ v : ℝ,0<=v →
     vol X=oR v -> vol (T \ X)=oR (1 / 2 - v):=by
   intro X hXT hXm v hv0 hXv
   rw [measure_sdiff hXT hXm.nullMeasurableSet (by rw [hXv];exact oRT),
     hTvol,hXv,<- ENNReal.ofReal_sub _ hv0]
 have hdiff_inter : ∀ X Y : SP,(T \ X) ∩ (T \ Y)=T \ (X ∪ Y):=by
   intro X Y;ext p;simp;tauto
 refine ⟨fun i => f '' S i,?_,?_,?_,?_⟩
 . intro i
   have hconvS : Cvx ℝ (S i):=by
     fin_cases i
     . change Cvx ℝ S0
       have : S0={p | 0<=1*p.1+0*p.2} ∩ {p | 1*p.1+0*p.2<=t} ∩
          {p | 0<=0*p.1+1*p.2} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S0];tauto
       rw [this];exact (((L11 1 0 0).inter (L10 1 0 t)).inter
         (L11 0 1 0)).inter (L10 1 1 1)
     . change Cvx ℝ S1
       have : S1={p | 0<=1*p.1+0*p.2} ∩ {p | 0<=0*p.1+1*p.2} ∩
          {p | 0*p.1+1*p.2<=t} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S1];tauto
       rw [this];exact (((L11 1 0 0).inter (L11 0 1 0)).inter
         (L10 0 1 t)).inter (L10 1 1 1)
     . change Cvx ℝ S2
       have : S2={p | 0<=1*p.1+0*p.2} ∩ {p | 0<=0*p.1+1*p.2} ∩
          {p | u<=1*p.1+1*p.2} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S2];tauto
       rw [this];exact (((L11 1 0 0).inter (L11 0 1 0)).inter
         (L11 1 1 u)).inter (L10 1 1 1)
   have hlin : f=(L3 M 0 0 1):=by ext p <;> simp [f,L3]
   rw [hlin];exact hconvS.linear_image (L3 M 0 0 1)
 . have hMa : M*(1 / 2 - u ^ 2 / 2)=a:=by
     rw [hu_sq];simp only [M];field_simp [nG h2ab];ring
   intro i
   rw [L7 M hM]
   fin_cases i
   . change oR M*vol S0=oR a
     rw [hS0,hdiff_vol hC0T hmeasC0 (u ^ 2 / 2) (by positivity) hvolC0,
       <- oRm (lL hM),hMa]
   . change oR M*vol S1=oR a
     rw [hS1,hdiff_vol hC1T hmeasC1 (u ^ 2 / 2) (by positivity) hvolC1,
       <- oRm (lL hM),hMa]
   . change oR M*vol S2=oR a
     rw [hS2,hdiff_vol hC2T hmeasC2 (u ^ 2 / 2) (by positivity) hvolC2,
       <- oRm (lL hM),hMa]
 . have hMb : M*(1 / 2 - u ^ 2)=b:=by
     rw [hu_sq];simp only [M];field_simp [nG h2ab];ring
   have hpair : ∀ {X Y : SP},X ⊆ T -> Y ⊆ T -> MeaS X -> MeaS Y →
       Disjoint X Y -> vol X=oR (u ^ 2 / 2) →
       vol Y=oR (u ^ 2 / 2) →
       vol ((T \ X) ∩ (T \ Y))=oR (1 / 2 - u ^ 2):=by
     intro X Y hXT hYT hXm hYm hXY hXv hYv
     rw [hdiff_inter]
     apply hdiff_vol (union_subset hXT hYT) (hXm.union hYm) (u ^ 2) (by positivity)
     rw [measure_union hXY hYm,hXv,hYv,<- oRa (by positivity) (by positivity)];congr 1;ring
   intro i j hij
   rw [<- image_inter hf_inj,L7 M hM]
   fin_cases i <;> fin_cases j
   . exact absurd rfl hij
   . change oR M*vol (S0 ∩ S1)=oR b
     rw [hS0,hS1,hpair hC0T hC1T hmeasC0 hmeasC1 hD01 hvolC0 hvolC1,
       <- oRm (lL hM),hMb]
   . change oR M*vol (S0 ∩ S2)=oR b
     rw [hS0,hS2,hpair hC0T hC2T hmeasC0 hmeasC2 hD02 hvolC0 hvolC2,
       <- oRm (lL hM),hMb]
   . change oR M*vol (S1 ∩ S0)=oR b
     rw [inter_comm,hS0,hS1,hpair hC0T hC1T hmeasC0 hmeasC1 hD01 hvolC0 hvolC1,
       <- oRm (lL hM),hMb]
   . exact absurd rfl hij
   . change oR M*vol (S1 ∩ S2)=oR b
     rw [hS1,hS2,hpair hC1T hC2T hmeasC1 hmeasC2 hD12 hvolC1 hvolC2,
       <- oRm (lL hM),hMb]
   . change oR M*vol (S2 ∩ S0)=oR b
     rw [inter_comm,hS0,hS2,hpair hC0T hC2T hmeasC0 hmeasC2 hD02 hvolC0 hvolC2,
       <- oRm (lL hM),hMb]
   . change oR M*vol (S2 ∩ S1)=oR b
     rw [inter_comm,hS1,hS2,hpair hC1T hC2T hmeasC1 hmeasC2 hD12 hvolC1 hvolC2,
       <- oRm (lL hM),hMb]
   . exact absurd rfl hij
 . have hMc : M*(1 / 2 - 3*u ^ 2 / 2)=2*b - a:=by
     rw [hu_sq];simp only [M];field_simp [nG h2ab];ring
   have h012 : vol (S0 ∩ S1 ∩ S2)=oR (1 / 2 - 3*u ^ 2 / 2):=by
     rw [hS0,hS1,hS2,hdiff_inter,hdiff_inter]
     apply hdiff_vol (union_subset (union_subset hC0T hC1T) hC2T)
       ((hmeasC0.union hmeasC1).union hmeasC2) (3*u ^ 2 / 2) (by positivity)
     rw [measure_union (disjoint_union_left.mpr ⟨hD02,hD12⟩) hmeasC2,
       measure_union hD01 hmeasC1,hvolC0,hvolC1,hvolC2,
       <- oRa (by positivity) (by positivity),
       <- oRa (by positivity) (by positivity)]
     congr 1;ring
   change _ = (vol (f '' S0 ∩ f '' S1 ∩ f '' S2)).toReal;rw [<- image_inter hf_inj,<- image_inter hf_inj,L7 M hM,h012,
     <- oRm (lL hM),hMc,toReal_ofReal (by linarith)]
lemma exists_low {a b : ℝ} (hb : 0 < b) (hlow : 5*b<=2*a) :
   0 ∈ OMA.S_mo_93008.tripleValues a b:=by
 set r : ℝ:=sqrt ((2*a+4*b) / (9*b));set s : ℝ:=r - 1;set M : ℝ:=9*b;have hM : 0 < M:=by linarith
 have hfrac : 1<=(2*a+4*b) / (9*b):=by
   rw [le_div_iff₀ (by linarith)];linarith
 have hr_ge : 1<=r:=by
   rw [<- sqrt_one];exact sQl hfrac
 have hr_sq : r ^ 2=(2*a+4*b) / (9*b):=sqS (by linarith);have hs_nonneg : 0<=s:=by linarith
 set S0 : SP:={p | -s<=p.1 /\ p.1<=1 / 3 /\ 0<=p.2 /\ p.1+p.2<=1};set S1 : SP:={p | 0<=p.1 /\ -s<=p.2 /\ p.2<=1 / 3 /\ p.1+p.2<=1};set S2 : SP:={p | 0<=p.1 /\ 0<=p.2 /\ 2 / 3<=p.1+p.2 /\ p.1+p.2<=1+s};set S : Fin 3 -> SP := ![S0,S1,S2];set f : (P2) -> (P2):=fun p => (M*p.1,p.2)
 have hf_inj : Function.Injective f:=by
   intro p q hpq
   simp only [f,Prod.mk.injEq] at hpq;exact Prod.ext (mul_left_cancel₀ (nG hM) hpq.1) hpq.2
 refine ⟨fun i => f '' S i,?_,?_,?_,?_⟩
 . intro i
   have hconvS : Cvx ℝ (S i):=by
     fin_cases i
     . change Cvx ℝ S0
       have : S0={p | -s<=1*p.1+0*p.2} ∩ {p | 1*p.1+0*p.2<=1 / 3} ∩
          {p | 0<=0*p.1+1*p.2} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S0];tauto
       rw [this];exact (((L11 1 0 (-s)).inter (L10 1 0 (1 / 3))).inter
         (L11 0 1 0)).inter (L10 1 1 1)
     . change Cvx ℝ S1
       have : S1={p | 0<=1*p.1+0*p.2} ∩ {p | -s<=0*p.1+1*p.2} ∩
          {p | 0*p.1+1*p.2<=1 / 3} ∩ {p | 1*p.1+1*p.2<=1} := by
         ext p;simp [S1];tauto
       rw [this];exact (((L11 1 0 0).inter (L11 0 1 (-s))).inter
         (L10 0 1 (1 / 3))).inter (L10 1 1 1)
     . change Cvx ℝ S2
       have : S2={p | 0<=1*p.1+0*p.2} ∩ {p | 0<=0*p.1+1*p.2} ∩
          {p | 2 / 3<=1*p.1+1*p.2} ∩ {p | 1*p.1+1*p.2<=1+s} := by
         ext p;simp [S2];tauto
       rw [this];exact (((L11 1 0 0).inter (L11 0 1 0)).inter
         (L11 1 1 (2 / 3))).inter (L10 1 1 (1+s))
   have hlin : f=(L3 M 0 0 1):=by ext p <;> simp [f,L3]
   rw [hlin];exact hconvS.linear_image (L3 M 0 0 1)
 . have hvol0 : vol S0=oR ((r ^ 2 - 4 / 9) / 2):=by
     have h : S0={p | -s<=p.1 /\ p.1<=1 / 3 /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+1} := by
       ext p;simp only [S0,mOp]
       constructor <;> intro h <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
     rw [h,L13 (by linarith) (by linarith) (by norm_num)];congr 1;simp only [s];ring
   have hvol1 : vol S1=oR ((r ^ 2 - 4 / 9) / 2):=by
     have hswap : S1=(fun p : P2 => (p.2,p.1)) '' S0:=by
       ext ⟨x,y⟩;simp only [S1,S0,mem_image,mOp,Prod.exists,Prod.mk.injEq]
       constructor
       . intro h;exact ⟨y,x,⟨h.2.1,h.2.2.1,h.1,by linarith⟩,rfl,rfl⟩
       . rintro ⟨u,v,h,rfl,rfl⟩;exact ⟨h.2.2.1,h.1,h.2.1,by linarith⟩
     rw [hswap,L8,hvol0]
   have hvol2 : vol S2=oR ((r ^ 2 - 4 / 9) / 2):=by
     rw [L16 (2 / 3)];have hL : S2 ∩ {p | p.1<=2 / 3} =
         {p | 0<=p.1 /\ p.1<=2 / 3 /\ (-1)*p.1+2 / 3<=p.2 /\ p.2<=(-1)*p.1+(1+s)} := by
       ext p;simp only [S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩;refine ⟨h1,h5,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩;refine ⟨⟨h1,by linarith,by linarith,by linarith⟩,h2⟩
     have hR : S2 ∩ {p | 2 / 3<=p.1} =
         {p | 2 / 3<=p.1 /\ p.1<=1+s /\ 0*p.1+0<=p.2 /\ p.2<=(-1)*p.1+(1+s)} := by
       ext p;simp only [S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩;refine ⟨h5,by linarith,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩;refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,h1⟩
     rw [hL,hR,L13 (by norm_num) (by linarith) (by linarith),
       L13 (by linarith) (by linarith) (by linarith)]
     rw [<- oRa (by nlinarith) (by nlinarith)];congr 1;simp only [s];ring
   have hMa : M*((r ^ 2 - 4 / 9) / 2)=a:=by
     rw [hr_sq];simp only [M];field_simp [nG hb];ring
   intro i
   rw [L7 M hM]
   fin_cases i
   . change oR M*vol S0=oR a
     rw [hvol0,<- oRm (lL hM),hMa]
   . change oR M*vol S1=oR a
     rw [hvol1,<- oRm (lL hM),hMa]
   . change oR M*vol S2=oR a
     rw [hvol2,<- oRm (lL hM),hMa]
 . have h01 : vol (S0 ∩ S1)=oR (1 / 9):=by
     have h : S0 ∩ S1={p | 0<=p.1 /\ p.1<=1 / 3 /\ 0*p.1+0<=p.2 /\ p.2<=0*p.1+1 / 3} := by
       ext p;simp only [S0,S1,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨_,h2,h3,_⟩,⟨h1,_,h4,_⟩⟩;refine ⟨h1,h2,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩
         refine ⟨⟨by linarith,h2,by linarith,by linarith⟩,
          ⟨h1,by linarith,by linarith,by linarith⟩⟩
     rw [h,L13 (by norm_num) (by norm_num) (by norm_num)];norm_num
   have h02 : vol (S0 ∩ S2)=oR (1 / 9):=by
     have h : S0 ∩ S2 =
         {p | 0<=p.1 /\ p.1<=1 / 3 /\ (-1)*p.1+2 / 3<=p.2 /\ p.2<=(-1)*p.1+1} := by
       ext p;simp only [S0,S2,mem_inter_iff,mOp]
       constructor
       . rintro ⟨⟨_,h2,_,h4⟩,⟨h1,_,h3,_⟩⟩;refine ⟨h1,h2,by linarith,by linarith⟩
       . rintro ⟨h1,h2,h3,h4⟩
         refine ⟨⟨by linarith,h2,by linarith,by linarith⟩,
          ⟨h1,by linarith,by linarith,by linarith⟩⟩
     rw [h,L13 (by norm_num) (by norm_num) (by norm_num)];norm_num
   have h12 : vol (S1 ∩ S2)=oR (1 / 9):=by
     have hswap : S1 ∩ S2=(fun p : P2 => (p.2,p.1)) '' (S0 ∩ S2):=by
       ext ⟨x,y⟩;simp only [S0,S1,S2,mem_inter_iff,mem_image,mOp,Prod.exists,Prod.mk.injEq]
       constructor
       . rintro ⟨⟨h1,h2,h3,h4⟩,⟨_,_,h5,_⟩⟩
         exact ⟨y,x,⟨⟨h2,h3,h1,by linarith⟩,⟨by linarith,h1,by linarith,by linarith⟩⟩,rfl,rfl⟩
       . rintro ⟨u,v,⟨⟨h1,h2,h3,h4⟩,⟨h5,_,h6,_⟩⟩,rfl,rfl⟩
         exact ⟨⟨h3,h1,h2,by linarith⟩,⟨h3,h5,by linarith,by linarith⟩⟩
     rw [hswap,L8,h02]
   have hMb : M*(1 / 9)=b:=by simp only [M];ring
   intro i j hij
   rw [<- image_inter hf_inj,L7 M hM]
   fin_cases i <;> fin_cases j
   . exact absurd rfl hij
   . change oR M*vol (S0 ∩ S1)=oR b
     rw [h01,<- oRm (lL hM),hMb]
   . change oR M*vol (S0 ∩ S2)=oR b
     rw [h02,<- oRm (lL hM),hMb]
   . change oR M*vol (S1 ∩ S0)=oR b
     rw [inter_comm,h01,<- oRm (lL hM),hMb]
   . exact absurd rfl hij
   . change oR M*vol (S1 ∩ S2)=oR b
     rw [h12,<- oRm (lL hM),hMb]
   . change oR M*vol (S2 ∩ S0)=oR b
     rw [inter_comm,h02,<- oRm (lL hM),hMb]
   . change oR M*vol (S2 ∩ S1)=oR b
     rw [inter_comm,h12,<- oRm (lL hM),hMb]
   . exact absurd rfl hij
 . have h012 : S0 ∩ S1 ∩ S2 ⊆ {(1 / 3,1 / 3)} := by
     intro p ⟨⟨⟨_,h1,_,_⟩,⟨_,_,h2,_⟩⟩,⟨_,_,h3,_⟩⟩
     simp only [mem_singleton_iff,Prod.ext_iff]
     constructor <;> linarith
   change 0=(vol (f '' S0 ∩ f '' S1 ∩ f '' S2)).toReal;rw [<- image_inter hf_inj,<- image_inter hf_inj,L7 M hM];have:=L4;have hzero : vol (S0 ∩ S1 ∩ S2)=0 :=
     measure_mono_null h012 (measure_singleton _)
   rw [hzero,mul_zero,ENNReal.toReal_zero]
lemma L22 {a b : ℝ} (hb : 0 < b) (hba : b < a) :
   OMA.S_mo_93008.minValue a b ∈ OMA.S_mo_93008.tripleValues a b:=by
 unfold OMA.S_mo_93008.minValue
 split_ifs with h1 h2
 . exact exists_low hb h1
 . exact exists_mid hb hba (not_le.mp h1) h2
 . exact exists_high hb hba (not_le.mp h2)
lemma L23 {A : Fin 3 -> SP} (hconv : ∀ i,Cvx ℝ (A i))
  {a b : ℝ} (hb : 0 < b) (hba : b < a)
  (hA : ∀ i,vol (A i)=oR a)
  (hAB : ∀ i j,i ≠ j -> vol (A i ∩ A j)=oR b)
  (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
  vol (A i \ (A j ∪ A k)) =
   oR (a - 2*b+(vol (A 0 ∩ A 1 ∩ A 2)).toReal) /\
   0<=a - 2*b+(vol (A 0 ∩ A 1 ∩ A 2)).toReal:=by
 have:=L4;have htriple_eq : A i ∩ A j ∩ A k=A 0 ∩ A 1 ∩ A 2:=by
  ext p
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> tauto
 have hm0 : NMeaS (A i ∩ A j) vol:=((hconv i).inter (hconv j)).nullMeasurableSet vol;have hm1 : NMeaS (A i ∩ A k) vol:=((hconv i).inter (hconv k)).nullMeasurableSet vol;have hmu : NMeaS (A i ∩ (A j ∪ A k)) vol:=by
  rw [inter_union_distrib_left];exact hm0.union hm1
 have hfin_ij : vol (A i ∩ A j) ≠ ⊤ := by rw [hAB i j hij];exact oRT
 have hfin_ijk : vol (A 0 ∩ A 1 ∩ A 2) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin_ij (by rw [<- htriple_eq];exact mM inter_subset_left)
 have hinc : vol (A i ∩ (A j ∪ A k))+vol (A 0 ∩ A 1 ∩ A 2) =
   oR b+oR b:=by
  rw [inter_union_distrib_left,<- htriple_eq];have hcap : (A i ∩ A j) ∩ (A i ∩ A k)=A i ∩ A j ∩ A k:=by ext p;simp;tauto
  rw [<- hcap,measure_union_add_inter₀' hm0,hAB i j hij,hAB i k hik]
 have hsub : A i ∩ (A j ∪ A k) ⊆ A i:=inter_subset_left;have hdiff_eq : A i \ (A j ∪ A k)=A i \ (A i ∩ (A j ∪ A k)):=by ext p;simp
 have hsplit : vol (A i \ (A j ∪ A k))+vol (A i ∩ (A j ∪ A k))=oR a:=by
  have hs:=measure_inter_add_sdiff₀ (A i) hmu;rw [inter_eq_right.mpr hsub,<- hdiff_eq,hA i] at hs;rw [add_comm];exact hs
 have hle_a : vol (A i ∩ (A j ∪ A k))<=oR a:=by
  rw [<- hA i];exact mM hsub
 set c : ℝ:=(vol (A 0 ∩ A 1 ∩ A 2)).toReal;have hc_eq : vol (A 0 ∩ A 1 ∩ A 2)=oR c:=(oRt hfin_ijk).symm;have hc_le_b : c<=b:=by
  have : vol (A 0 ∩ A 1 ∩ A 2)<=oR b:=by
   rw [<- htriple_eq,<- hAB i j hij];exact mM inter_subset_left
  rw [hc_eq] at this;exact (oRI (lL hb)).mp this
 have hu_eq : vol (A i ∩ (A j ∪ A k))=oR (2*b - c):=by
  have h1 : oR c+vol (A i ∩ (A j ∪ A k))=oR (2*b):=by
   rw [add_comm,<- hc_eq,hinc,<- oRa (lL hb) (lL hb)];congr 1;ring
  have h2 : oR c+oR (2*b - c)=oR (2*b):=by
   rw [add_comm,<- oRa (by linarith) tRn];congr 1;ring
  exact (ENNReal.add_right_inj oRT).mp (h1.trans h2.symm)
 have h2bc_le_a : 2*b - c<=a:=by
  rw [hu_eq] at hle_a;exact (oRI (by linarith)).mp hle_a
 have hnonneg : 0<=a - 2*b+c:=by linarith
 refine ⟨?_,hnonneg⟩
 have h1 : oR (2*b - c)+vol (A i \ (A j ∪ A k))=oR a:=by
  rw [add_comm];rwa [hu_eq] at hsplit
 have h2 : oR (2*b - c)+oR (a - 2*b+c)=oR a:=by
  rw [add_comm,<- oRa hnonneg (by linarith)];congr 1;ring
 exact (ENNReal.add_right_inj oRT).mp (h1.trans h2.symm)
lemma L24 {a b c : ℝ} (hb : 0 < b) (_hba : b < a)
   (h1 : 2*a < 5*b) (h2 : 3*b<=2*a) (hc : 0<=c) (hd : 0<=a - 2*b+c)
   (hsq : b<=(sqrt (2*(a - 2*b+c))+sqrt (2*c)) ^ 2) :
   (5*b - 2*a) ^ 2 / (8*b)<=c:=by
 by_cases hchalf : b / 2<=c
 . rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8*b)]
   nlinarith
 . push Not at hchalf
   set d : ℝ:=a - 2*b+c;have hsqrt_le : sqrt b<=sqrt (2*d)+sqrt (2*c):=by
    have hpos : 0<=sqrt (2*d)+sqrt (2*c):=by positivity
    calc sqrt b
      <= sqrt ((sqrt (2*d)+sqrt (2*c)) ^ 2):=sQl hsq
     _ = sqrt (2*d)+sqrt (2*c):=sqrt_sq hpos
   have hsub : sqrt b - sqrt (2*c)<=sqrt (2*d):=by linarith
   have hsub_nonneg : 0<=sqrt b - sqrt (2*c):=by
    have : sqrt (2*c)<=sqrt b:=sQl (by linarith);linarith
   have hsq2 : (sqrt b - sqrt (2*c)) ^ 2<=(sqrt (2*d)) ^ 2 :=
    pow_le_pow_left₀ hsub_nonneg hsub 2
   rw [sub_sq,sqS (lL hb),sqS (by linarith),
    sqS (by linarith)] at hsq2
   have hlin : 5*b - 2*a<=2*sqrt b*sqrt (2*c):=by
    simp only [d] at hsq2;linarith
   have hsq3 : (5*b - 2*a) ^ 2<=(2*sqrt b*sqrt (2*c)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlin 2
   have hrhs : (2*sqrt b*sqrt (2*c)) ^ 2=8*b*c:=by
    calc (2*sqrt b*sqrt (2*c)) ^ 2
      = 4*(sqrt b) ^ 2*(sqrt (2*c)) ^ 2:=by ring
     _ = 4*b*(2*c):=by rw [sqS (lL hb),sqS (by linarith)]
     _ = 8*b*c:=by ring
   rw [hrhs] at hsq3;rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8*b)];linarith
lemma c0_quad_area_le_one {α β : ℝ} (hα : 0<=α) (hβ : 0<=β) :
  vol {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1+α*p.2<=1 /\ β*p.1+p.2<=1} <=
   oR 1:=by
 have hsub : {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1+α*p.2<=1 /\ β*p.1+p.2<=1} ⊆
   {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=0*p.1+1} := by
  intro p ⟨h1,h2,h3,h4⟩
  refine ⟨h1,by nlinarith,by linarith,by nlinarith⟩
 calc vol _ <= vol {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=0*p.1+1} :=
    mM hsub
  _ = oR 1:=by
    rw [L13 (by norm_num) (by norm_num) (by norm_num)];norm_num
lemma L25 {a β : ℝ} (hβ : 0 < β) :
  vol {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1<=1+a*p.2 /\ β*p.1+p.2<=1} <=
   oR (1 / (2*β)):=by
 have hsub : {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1<=1+a*p.2 /\ β*p.1+p.2<=1} ⊆
   {p : P2 | 0<=p.1 /\ p.1<=1 / β /\ 0*p.1+0<=p.2 /\ p.2<=(-β)*p.1+1} := by
  intro p ⟨h1,h2,_,h4⟩
  refine ⟨h1,?_,by linarith,by linarith⟩
  rw [le_div_iff₀ hβ];linarith
 calc vol _ <= vol {p : P2 | 0<=p.1 /\ p.1<=1 / β /\ 0*p.1+0<=p.2 /\ p.2<=(-β)*p.1+1} :=
    mM hsub
  _ = oR (1 / (2*β)):=by
    rw [L13 (by positivity) (by norm_num) (by field_simp [nG hβ];linarith)];congr 1;field_simp [nG hβ];ring
lemma L26 {a β : ℝ} (ha : 0<=a) (hβ0 : 0<=β) (hβ1 : β<=1) :
   vol {p : P2 | 0<=p.1 /\ 0<=p.2 /\ p.1<=1+a*p.2 /\ β*p.1+p.2<=1} <=
    oR ((2+a - β) / (2*(1+a*β))):=by
 set R : SP:={p | 0<=p.1 /\ 0<=p.2 /\ p.1<=1+a*p.2 /\ β*p.1+p.2<=1}
 rcases eL ha with rfl | ha_pos
 . have hsub : R ⊆ {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-β)*p.1+1} := by
    intro p ⟨h1,h2,h3,h4⟩;refine ⟨h1,by linarith,by linarith,by linarith⟩
   calc vol R<=vol {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-β)*p.1+1} :=
       mM hsub
    _ = oR ((2+0 - β) / (2*(1+0*β))):=by
       rw [L13 (by norm_num) (by norm_num) (by linarith)];congr 1;ring
 . rw [L16 1]
   have hden : 0 < 1+a*β:=by nlinarith
   set xMax : ℝ:=(1+a) / (1+a*β);have hxMax_ge : 1<=xMax:=by
    rw [one_le_div hden];nlinarith
   have hL : R ∩ {p | p.1<=1} ⊆
      {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-β)*p.1+1} := by
    intro p ⟨⟨h1,h2,_,h4⟩,h5⟩;refine ⟨h1,h5,by linarith,by linarith⟩
   have hR : R ∩ {p | 1<=p.1} ⊆
      {p : P2 | 1<=p.1 /\ p.1<=xMax /\ (1 / a)*p.1+(-1 / a)<=p.2 /\ p.2<=(-β)*p.1+1} := by
    intro p ⟨⟨_,_,h3,h4⟩,h5⟩
    refine ⟨h5,?_,?_,by linarith⟩
    . rw [le_div_iff₀ hden]
      have : (1+a*β)*p.1<=1+a:=by nlinarith
      linarith
    . have : (p.1 - 1) / a<=p.2:=by rw [div_le_iff₀ ha_pos];linarith
      linarith [show (1 / a)*p.1+(-1 / a)=(p.1 - 1) / a by ring]
   have hvL : vol (R ∩ {p | p.1<=1})<=oR ((2 - β) / 2):=by
    calc vol (R ∩ {p | p.1<=1})
       <= vol {p : P2 | 0<=p.1 /\ p.1<=1 /\ 0*p.1+0<=p.2 /\ p.2<=(-β)*p.1+1} :=
        mM hL
      _ = oR ((2 - β) / 2):=by
        rw [L13 (by norm_num) (by norm_num) (by linarith)];congr 1;ring
   have hvR : vol (R ∩ {p | 1<=p.1}) <=
      oR (a*(1 - β) ^ 2 / (2*(1+a*β))):=by
    have ha1 : (1 / a)*1+(-1 / a)<=(-β)*1+1:=by
      have : (1 / a)*1+(-1 / a)=0:=by ring
      linarith
    have hb1 : (1 / a)*xMax+(-1 / a)<=(-β)*xMax+1:=by
      have : (1 / a)*xMax+(-1 / a)=(-β)*xMax+1:=by
       simp only [xMax];field_simp [nG ha_pos,nG hden];ring
      linarith
    calc vol (R ∩ {p | 1<=p.1})
       <= vol {p : P2 | 1<=p.1 /\ p.1<=xMax /\ (1 / a)*p.1+(-1 / a)<=p.2 /\ p.2<=(-β)*p.1+1} :=
        mM hR
      _ = oR (a*(1 - β) ^ 2 / (2*(1+a*β))):=by
        rw [L13 hxMax_ge ha1 hb1];congr 1;simp only [xMax];field_simp [nG ha_pos,nG hden];ring
   calc vol (R ∩ {p | p.1<=1})+vol (R ∩ {p | 1<=p.1})
      <= oR ((2 - β) / 2)+oR (a*(1 - β) ^ 2 / (2*(1+a*β))) :=
       add_le_add hvL hvR
    _ = oR ((2+a - β) / (2*(1+a*β))):=by
       rw [<- oRa (by linarith) (by positivity)];congr 1;field_simp [nG hden];ring
lemma concave_lin_sub_inv {A B p q y : ℝ} (hp : 0 < p) (hpy : p<=y) (hyq : y<=q)
   (hB : 0<=B) :
   min (A*p - B / p) (A*q - B / q)<=A*y - B / y:=by
 rcases eL (lT hpy hyq) with rfl | hpq
 . have : y=p:=le_antisymm hyq hpy
   subst this;exact min_le_left _ _
 . have hy : 0 < y:=lt_of_lt_of_le hp hpy
   have hq : 0 < q:=lt_of_lt_of_le hy hyq;set m : ℝ:=min (A*p - B / p) (A*q - B / q);have hmp : m<=A*p - B / p:=min_le_left _ _;have hmq : m<=A*q - B / q:=min_le_right _ _;have hqp : 0 < q - p:=sub_pos.mpr hpq;have hw1 : 0<=(q - y) / (q - p):=dN (sub_nonneg.mpr hyq) (lL hqp);have hw2 : 0<=(y - p) / (q - p):=dN (sub_nonneg.mpr hpy) (lL hqp)
   have hcomb : m<=((q - y) / (q - p))*(A*p - B / p)+((y - p) / (q - p))*(A*q - B / q):=by
    have hsum : (q - y) / (q - p)+(y - p) / (q - p)=1:=by
     field_simp [nG hqp];ring
    calc m=((q - y) / (q - p)+(y - p) / (q - p))*m:=by rw [hsum,one_mul]
     _ = ((q - y) / (q - p))*m+((y - p) / (q - p))*m:=by ring
     _ <= _ := add_le_add (mlL hmp hw1) (mlL hmq hw2)
   have hdiff : (A*y - B / y) -
     (((q - y) / (q - p))*(A*p - B / p)+((y - p) / (q - p))*(A*q - B / q)) =
     B*(y - p)*(q - y) / (p*q*y):=by
    field_simp [nG hp,nG hq,nG hy,nG hqp];ring
   have hpos : 0<=B*(y - p)*(q - y) / (p*q*y):=by
    have : 0<=B*(y - p)*(q - y):=by
     exact mN (mN hB (sub_nonneg.mpr hpy)) (sub_nonneg.mpr hyq)
    exact dN this (by positivity)
   linarith
noncomputable def L27 (ta tb ya yb : ℝ) : ℝ :=
 2*(tb ^ 2 / ta ^ 2)*(1+(ya - 1)*(1 - 1 / yb)) - 2*(tb / ta) / yb - (ya - 1 / yb) / ta ^ 2
noncomputable def L28 (t₁ t₂ t₃ y₁ y₂ y₃ : ℝ) : ℝ :=
 L27 t₁ t₂ y₁ y₂+L27 t₂ t₃ y₂ y₃+L27 t₃ t₁ y₃ y₁
lemma am_gm_three_ratios {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
   3<=a / b+b / c+c / a:=by
 have hcyc : ∀ x y z : ℝ,0 < x -> 0 < y -> 0 < z -> z<=x -> z<=y →
     3<=x / y+y / z+z / x:=by
   intro x y z hx hy hz hzx hzy
   have hid : x / y+y / z+z / x - 3 =
      (x - y) ^ 2 / (x*y)+(x - z)*(y - z) / (x*z):=by
     field_simp [nG hx,nG hy,nG hz];ring
   have h1 : 0<=(x - y) ^ 2 / (x*y):=by positivity
   have h2 : 0<=(x - z)*(y - z) / (x*z) :=
     dN (mN (sub_nonneg.mpr hzx) (sub_nonneg.mpr hzy)) (by positivity)
   linarith
 rcases le_total c a with hca | hac
 . rcases le_total c b with hcb | hbc
   . exact hcyc a b c ha hb hc hca hcb
   . have:=hcyc c a b hc ha hb hbc (lT hbc hca)
     linarith
 . rcases le_total a b with hab | hba
   . have:=hcyc b c a hb hc ha hab hac
     linarith
   . have:=hcyc c a b hc ha hb (lT hba hac) hba
     linarith
lemma c0_corner_000 {t₁ t₂ t₃ : ℝ} (h1 : 1<=t₁) (h2 : 1<=t₂) (h3 : 1<=t₃) :
  0<=L28 t₁ t₂ t₃ 1 1 1:=by
 have ht1 : 0 < t₁:=by linarith
 have ht2 : 0 < t₂:=by linarith
 have ht3 : 0 < t₃:=by linarith
 have hid : L28 t₁ t₂ t₃ 1 1 1 =
   (t₂ / t₁ - 1) ^ 2+(t₃ / t₂ - 1) ^ 2+(t₁ / t₃ - 1) ^ 2 +
   (t₂ ^ 2 / t₁ ^ 2+t₃ ^ 2 / t₂ ^ 2+t₁ ^ 2 / t₃ ^ 2 - 3):=by
  simp only [L28,L27];field_simp [nG ht1,nG ht2,nG ht3];ring
 rw [hid];have ham:=am_gm_three_ratios (a:=t₂ ^ 2) (b:=t₁ ^ 2) (c:=t₃ ^ 2)
  (by positivity) (by positivity) (by positivity)
 have h1' : t₂ ^ 2 / t₁ ^ 2+t₁ ^ 2 / t₃ ^ 2+t₃ ^ 2 / t₂ ^ 2 >= 3:=ham;nlinarith [sQ (t₂ / t₁ - 1),sQ (t₃ / t₂ - 1),sQ (t₁ / t₃ - 1)]
lemma c0_corner_111 {t₁ t₂ t₃ : ℝ} (h1 : 1<=t₁) (h2 : 1<=t₂) (h3 : 1<=t₃) :
  0<=L28 t₁ t₂ t₃ (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2):=by
 have ht1 : 0 < t₁:=by linarith
 have ht2 : 0 < t₂:=by linarith
 have ht3 : 0 < t₃:=by linarith
 set x : ℝ:=1 / t₁;set y : ℝ:=1 / t₂;set z : ℝ:=1 / t₃;have hid : L28 t₁ t₂ t₃ (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) =
   (1 - x*y) ^ 2+(1 - y*z) ^ 2+(1 - z*x) ^ 2 +
   2*(1 / x - x) ^ 2+2*(1 / y - y) ^ 2+2*(1 / z - z) ^ 2:=by
  simp only [L28,L27,x,y,z];field_simp [nG ht1,nG ht2,nG ht3];ring
 rw [hid];positivity
lemma L29 {t₁ t₂ t₃ : ℝ} (h1 : 1<=t₁) (h2 : 1<=t₂) (h3 : 1<=t₃) :
  0<=L28 t₁ t₂ t₃ (t₁ ^ 2) (t₂ ^ 2) 1:=by
 have ht1 : 0 < t₁:=by linarith
 have ht2 : 0 < t₂:=by linarith
 have ht3 : 0 < t₃:=by linarith
 set x : ℝ:=1 / t₁;set y : ℝ:=1 / t₂;set z : ℝ:=1 / t₃;have hx0 : 0 < x:=by positivity
 have hy0 : 0 < y:=by positivity
 have hz0 : 0 < z:=by positivity
 have hy1 : y<=1:=by rw [div_le_one ht2];exact h2
 have hz1 : z<=1:=by rw [div_le_one ht3];exact h3
 have hid : L28 t₁ t₂ t₃ (t₁ ^ 2) (t₂ ^ 2) 1 =
   (1 - x*y) ^ 2+(1 - x*z) ^ 2+2*(z / x - x) ^ 2+2*(1 / y - y / z) ^ 2 +
   (1 - y)*(2 / z - 1 - y)+(1 - z) ^ 2*(2 - z) / z:=by
  simp only [L28,L27,x,y,z];field_simp [nG ht1,nG ht2,nG ht3];ring
 rw [hid];have h2z : 2<=2 / z:=by rw [le_div_iff₀ hz0];linarith
 have ht_a : 0<=(1 - y)*(2 / z - 1 - y):=mN (by linarith) (by linarith);have ht_b : 0<=(1 - z) ^ 2*(2 - z) / z:=dN (mN (sQ _) (by linarith)) (lL hz0);nlinarith [sQ (1 - x*y),sQ (1 - x*z),sQ (z / x - x),sQ (1 / y - y / z)]
lemma c0_corner_100_id (u v : ℝ) (hu : u ≠ 0) :
  u ^ 4*v ^ 2+(u ^ 4 - 2*u ^ 2 - 1)*v+(4*u ^ 2 - 4*u+2 / u ^ 4 - 1) =
  (1 - v)*((1 - u ^ 2)*(1+3*u ^ 2)+u ^ 4*(1 - v)) +
  2*(u - 1) ^ 2*(u ^ 6+2*u ^ 5+4*u ^ 4+4*u ^ 3+3*u ^ 2+2*u+1) / u ^ 4:=by
 have hu4 : u ^ 4 ≠ 0:=pow_ne_zero 4 hu;field_simp [hu4];ring
lemma c0_corner_100_aux {r Y : ℝ} (hr_pos : 0 < r) (hY0 : 0<=Y) (hY1 : Y<=1) :
   0<=r ^ 4*Y ^ 2+(r ^ 4 - 2*r ^ 2 - 1)*Y+(4*r ^ 2 - 4*r+2 / r ^ 4 - 1):=by
 by_cases hr1 : r<=1
 . rw [c0_corner_100_id r Y (nG hr_pos)]
   have ha_nn : 0<=(1 - Y)*((1 - r ^ 2)*(1+3*r ^ 2)+r ^ 4*(1 - Y)):=by
     apply mN (by linarith)
     have h1 : 0<=1 - r ^ 2:=by nlinarith
     have h2 : 0<=(1 - r ^ 2)*(1+3*r ^ 2):=mN h1 (by positivity);have h3 : 0<=r ^ 4*(1 - Y):=mN (by positivity) (by linarith);linarith
   have hb_nn : 0<=2*(r - 1) ^ 2*(r ^ 6+2*r ^ 5+4*r ^ 4+4*r ^ 3+3*r ^ 2+2*r+1) / r ^ 4:=by
     positivity
   linarith
 . push Not at hr1
   by_cases hB : 0<=r ^ 4 - 2*r ^ 2 - 1
   . have hr2_gt : 2 < r ^ 2:=by nlinarith
     have h4r : 1 < 4*r ^ 2 - 4*r:=by
      have h75 : (7 / 5 : ℝ) < r:=by
       have : (7 / 5 : ℝ) ^ 2 < r ^ 2:=by norm_num;linarith
       nlinarith
      nlinarith
     have hpos1 : 0<=r ^ 4*Y ^ 2:=by positivity
     have hpos2 : 0<=(r ^ 4 - 2*r ^ 2 - 1)*Y:=mN hB hY0;have hpos3 : 0<=2 / r ^ 4:=by positivity
     linarith
   . push Not at hB
     have hr2_le3 : r ^ 2<=3:=by
      have : (r ^ 2 - 3)*(r ^ 2+1)=r ^ 4 - 2*r ^ 2 - 3:=by ring
      nlinarith
     have hid2 : 4*r ^ 4*(r ^ 4*Y ^ 2+(r ^ 4 - 2*r ^ 2 - 1)*Y +
        (4*r ^ 2 - 4*r+2 / r ^ 4 - 1)) =
       (2*r ^ 4*Y+(r ^ 4 - 2*r ^ 2 - 1)) ^ 2 +
       (r - 1) ^ 2*(r ^ 4*(17 - r ^ 2)+2*r ^ 3*(10 - r ^ 2)+17*r ^ 2+14*r+7):=by
      field_simp [nG hr_pos];ring
     have hpos_rhs : 0<=(2*r ^ 4*Y+(r ^ 4 - 2*r ^ 2 - 1)) ^ 2 +
       (r - 1) ^ 2*(r ^ 4*(17 - r ^ 2)+2*r ^ 3*(10 - r ^ 2)+17*r ^ 2+14*r+7):=by
      have h17 : 0<=r ^ 4*(17 - r ^ 2):=mN (by positivity) (by linarith);have h10 : 0<=2*r ^ 3*(10 - r ^ 2):=mN (by positivity) (by linarith);have hrest : 0<=17*r ^ 2+14*r+7:=by positivity
      exact add_nonneg (sQ _) (mN (sQ _) (by linarith))
     exact nonneg_of_mul_nonneg_right (hid2 ▸ hpos_rhs) (by positivity)
lemma L30 {t₁ t₂ t₃ : ℝ} (h1 : 1<=t₁) (h2 : 1<=t₂) (h3 : 1<=t₃) :
   0<=L28 t₁ t₂ t₃ (t₁ ^ 2) 1 1:=by
 have ht1 : 0 < t₁:=by linarith
 have ht2 : 0 < t₂:=by linarith
 have ht3 : 0 < t₃:=by linarith
 set a : ℝ:=t₂ / t₁;set b : ℝ:=t₃ / t₂;set x : ℝ:=1 / t₁;set y : ℝ:=1 / t₃;set w : ℝ:=t₃ / t₁;have hx0 : 0 < x:=by positivity
 have hy0 : 0 < y:=by positivity
 have hx1 : x<=1:=by rw [div_le_one ht1];exact h1
 have hy1 : y<=1:=by rw [div_le_one ht3];exact h3
 have hw0 : 0 < w:=by positivity
 have hab : a*b=w:=by simp only [a,b,w];field_simp [nG ht1,nG ht2]
 have hxy : x=w*y:=by simp only [x,y,w];field_simp [nG ht1,nG ht3]
 have hid : L28 t₁ t₂ t₃ (t₁ ^ 2) 1 1 =
    (a - b) ^ 2+(a+b - 1) ^ 2 - 1+2 / w ^ 2 - 1 +
    y ^ 2*(w ^ 2 - 2*w - 1)+w ^ 2*y ^ 4:=by
   simp only [L28,L27,a,b,y,w];field_simp [nG ht1,nG ht2,nG ht3];ring
 rw [hid]
 by_cases hw_small : w < 1 / 4
 . have h2w : 32 < 2 / w ^ 2:=by
    rw [lt_div_iff₀ (by positivity)];nlinarith
   have hy2 : y ^ 2<=1:=by nlinarith
   have hpoly : -2<=w ^ 2 - 2*w - 1:=by nlinarith [sQ (w - 1)]
   have hterm : -2<=y ^ 2*(w ^ 2 - 2*w - 1):=by nlinarith
   nlinarith [sQ (a - b),sQ (a+b - 1),sQ (w*y ^ 2)]
 . push Not at hw_small
   set r : ℝ:=sqrt w;have hr_sq : r ^ 2=w:=sqS (lL hw0);have hr_ge : 1 / 2<=r:=by
    have : (1 / 2 : ℝ) ^ 2<=r ^ 2:=by rw [hr_sq];linarith
    nlinarith [sQn w]
   have hr_pos : 0 < r:=by linarith
   have hab_ge : 2*r<=a+b:=by
    have hsq : (a - b) ^ 2 >= 0:=sQ _;have : (a+b) ^ 2 >= 4*w:=by nlinarith
    have : (2*r) ^ 2<=(a+b) ^ 2:=by nlinarith [hr_sq]
    nlinarith [show 0 < a+b by positivity]
   have hsq_ab : (2*r - 1) ^ 2<=(a+b - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
   set Y : ℝ:=y ^ 2;have hY0 : 0<=Y:=sQ y;have hY1 : Y<=1:=by nlinarith
   have hStep : r ^ 4*Y ^ 2+(r ^ 4 - 2*r ^ 2 - 1)*Y+(4*r ^ 2 - 4*r+2 / r ^ 4 - 1) <=
     (a - b) ^ 2+(a+b - 1) ^ 2 - 1+2 / w ^ 2 - 1 +
     y ^ 2*(w ^ 2 - 2*w - 1)+w ^ 2*y ^ 4:=by
    have hr4 : r ^ 4=w ^ 2:=by rw [show r ^ 4=(r ^ 2) ^ 2 by ring,hr_sq]
    rw [hr4,hr_sq];nlinarith [sQ (a - b),hsq_ab]
   exact lT (c0_corner_100_aux hr_pos hY0 hY1) hStep
lemma L31 (t₁ t₂ t₃ y₁ y₂ y₃ : ℝ) :
  L28 t₁ t₂ t₃ y₁ y₂ y₃=L28 t₂ t₃ t₁ y₂ y₃ y₁:=by
 simp only [L28];ring
lemma c0_remSum_nonneg {t₁ t₂ t₃ y₁ y₂ y₃ : ℝ}
   (ht1 : 1<=t₁) (ht2 : 1<=t₂) (ht3 : 1<=t₃)
   (hy1a : 1<=y₁) (hy1b : y₁<=t₁ ^ 2)
   (hy2a : 1<=y₂) (hy2b : y₂<=t₂ ^ 2)
   (hy3a : 1<=y₃) (hy3b : y₃<=t₃ ^ 2) :
   0<=L28 t₁ t₂ t₃ y₁ y₂ y₃:=by
 have hstep : ∀ a b c u v w : ℝ,1<=a -> 1<=b -> 1<=c →
     1<=u -> u<=a ^ 2 -> 1<=v -> 1<=w →
     min (L28 a b c 1 v w) (L28 a b c (a ^ 2) v w)<=L28 a b c u v w:=by
   intro a b c u v w ha hb hc hu1 hua hv1 hw1
   have ha0 : 0 < a:=by linarith
   have hb0 : 0 < b:=by linarith
   have hc0 : 0 < c:=by linarith
   have hv0 : 0 < v:=by linarith
   set A : ℝ:=2*(b ^ 2 / a ^ 2)*(1 - 1 / v) - 1 / a ^ 2;set B : ℝ:=(2*a ^ 2*(w - 1)+2*a*c - 1) / c ^ 2;set C : ℝ:=2*(b ^ 2 / a ^ 2)*(1 / v) - 2*(b / a) / v+(1 / v) / a ^ 2 +
     L27 b c v w+2*(a ^ 2 / c ^ 2)*w - w / c ^ 2
   have hform : ∀ z : ℝ,z ≠ 0 -> L28 a b c z v w=C+(A*z - B / z):=by
     intro z hz
     simp only [L28,L27,A,B,C];field_simp [nG ha0,nG hb0,nG hc0,nG hv0,hz];ring
   have hB : 0<=B:=by
     apply dN _ (sQ c)
     nlinarith
   have hconc:=concave_lin_sub_inv (A:=A) (B:=B) (p:=1) (q:=a ^ 2) (y:=u)
     zero_lt_one hu1 hua hB
   rw [hform u (by linarith),hform 1 one_ne_zero,hform (a ^ 2) (by positivity)];have : min (C+(A*1 - B / 1)) (C+(A*a ^ 2 - B / a ^ 2)) =
      C+min (A*1 - B / 1) (A*a ^ 2 - B / a ^ 2):=(min_add_add_left _ _ _)
   linarith
 have h1:=hstep t₁ t₂ t₃ y₁ y₂ y₃ ht1 ht2 ht3 hy1a hy1b hy2a hy3a
 suffices hboth : ∀ y₁' ∈ ({1,t₁ ^ 2} : Set ℝ),0<=L28 t₁ t₂ t₃ y₁' y₂ y₃ by
   have ha:=hboth 1 (by simp);have hb:=hboth (t₁ ^ 2) (by simp);exact lT (le_min ha hb) h1
 intro y₁' hy₁'
 have hy₁'_ge : 1<=y₁':=by
   rcases hy₁' with rfl | rfl
   . exact le_rfl
   . nlinarith
 have h2:=hstep t₂ t₃ t₁ y₂ y₃ y₁' ht2 ht3 ht1 hy2a hy2b hy3a hy₁'_ge;rw [L31]
 suffices hboth2 : ∀ y₂' ∈ ({1,t₂ ^ 2} : Set ℝ),0<=L28 t₂ t₃ t₁ y₂' y₃ y₁' by
   have ha:=hboth2 1 (by simp);have hb:=hboth2 (t₂ ^ 2) (by simp);exact lT (le_min ha hb) h2
 intro y₂' hy₂'
 have hy₂'_ge : 1<=y₂':=by
   rcases hy₂' with rfl | rfl
   . exact le_rfl
   . nlinarith
 have h3:=hstep t₃ t₁ t₂ y₃ y₁' y₂' ht3 ht1 ht2 hy3a hy3b hy₁'_ge hy₂'_ge;rw [L31]
 suffices hboth3 : ∀ y₃' ∈ ({1,t₃ ^ 2} : Set ℝ),0<=L28 t₃ t₁ t₂ y₃' y₁' y₂' by
   have ha:=hboth3 1 (by simp);have hb:=hboth3 (t₃ ^ 2) (by simp);exact lT (le_min ha hb) h3
 intro y₃' hy₃'
 rcases hy₁' with rfl | rfl <;> rcases hy₂' with rfl | rfl <;> rcases hy₃' with rfl | rfl
 . exact c0_corner_000 ht3 ht1 ht2
 . exact L30 ht3 ht1 ht2
 . rw [L31,L31];exact L30 ht2 ht3 ht1
 . rw [L31,L31];exact L29 ht2 ht3 ht1
 . rw [L31];exact L30 ht1 ht2 ht3
 . exact L29 ht3 ht1 ht2
 . rw [L31];exact L29 ht1 ht2 ht3
 . exact c0_corner_111 ht3 ht1 ht2
noncomputable def L32 (g ra rb rc rd : ℝ) : ℝ :=
 let a:=(rd / ra)*(ra - rb) / (g+rb);let b:=(ra / rd)*(rc - rd) / (g+rc)
 if 1 < b then ra*rd / (2*b) else ra*rd*((2+a - b) / (2*(1+a*b)))
lemma L33 {g r₁ r₂ r₅ r₆ r₃ r₄ : ℝ}
  (hg : 0<=g) (hr2 : 0 < r₂) (hr6 : 0 < r₆) (hr4 : 0 < r₄)
  (h12 : r₂<=r₁) (h56 : r₆<=r₅) (h34 : r₄<=r₃)
  (hp1 : r₁*r₂<=1) (hp2 : r₅*r₆<=1)
  (hb3 : 1 < (r₁ / r₆)*(r₅ - r₆) / (g+r₅))
  (hQ3 : 1 < r₁*r₆ / (2*((r₁ / r₆)*(r₅ - r₆) / (g+r₅)))) :
  L32 g r₃ r₄ r₁ r₂<=1:=by
 have hr1 : 0 < r₁:=lt_of_lt_of_le hr2 h12;have hr5 : 0 < r₅:=lt_of_lt_of_le hr6 h56;have hr3 : 0 < r₃:=lt_of_lt_of_le hr4 h34;set b3 : ℝ:=(r₁ / r₆)*(r₅ - r₆) / (g+r₅);have hb3_pos : 0 < b3:=by linarith
 have hr1r6 : 2 < r₁*r₆:=by
  have h1 : 2*b3 < r₁*r₆:=(one_lt_div (by linarith)).mp hQ3;linarith
 have hr6_le1 : r₆<=1:=by
  have : r₆ ^ 2<=1:=by nlinarith
  nlinarith
 have hr5_le : r₅<=1 / r₆:=by rw [le_div_iff₀ hr6];exact hp2
 have hr1_gt2 : 2 < r₁:=by nlinarith
 have hr2_le : r₂<=1 / r₁:=by rw [le_div_iff₀ hr1];linarith
 have hdiff12 : 3 / 4*r₁ < r₁ - r₂:=by
  have : r₁ ^ 2 > 4:=by nlinarith
  have : r₁*(r₁ - r₂) >= r₁ ^ 2 - 1:=by nlinarith
  nlinarith
 have h12_strict : 0 < r₁ - r₂:=by linarith
 have hg_lt : g+r₅ < r₁*r₅ / r₆:=by
  have h1 : g+r₅ < (r₁ / r₆)*(r₅ - r₆):=by
    have:=(one_lt_div (by linarith : 0 < g+r₅)).mp hb3;exact this
  have h2 : (r₁ / r₆)*(r₅ - r₆) < r₁*r₅ / r₆:=by
    have : 0 < r₁ / r₆*r₆:=by positivity
    have : (r₁ / r₆)*(r₅ - r₆)=r₁*r₅ / r₆ - r₁ / r₆*r₆:=by ring
    linarith
  linarith
 have hgr1 : g+r₁ < 2*r₁ / r₆ ^ 2:=by
  have h5 : r₁*r₅ / r₆<=r₁ / r₆ ^ 2:=by
    rw [div_le_div_iff₀ hr6 (by positivity)];have : r₁*r₅*r₆<=r₁:=by nlinarith
    nlinarith
  have h1_le : r₁<=r₁ / r₆ ^ 2:=by
    rw [le_div_iff₀ (by positivity)];nlinarith
  have hg_only : g < r₁ / r₆ ^ 2:=by linarith
  have h2eq : 2*r₁ / r₆ ^ 2=r₁ / r₆ ^ 2+r₁ / r₆ ^ 2:=by ring
  linarith
 set a2 : ℝ:=(r₂ / r₃)*(r₃ - r₄) / (g+r₄);set b2 : ℝ:=(r₃ / r₂)*(r₁ - r₂) / (g+r₁);have ha2 : 0<=a2:=dN (mN (by positivity) (by linarith)) (by linarith);have hb2 : 0 < b2:=dP (mP (by positivity) h12_strict) (by linarith);have hQ2_le : L32 g r₃ r₄ r₁ r₂<=r₃*r₂ / (2*b2):=by
  simp only [L32]
  split_ifs with h
  . exact le_rfl
  . have hden : 0 < 1+a2*b2:=by nlinarith
    have hsub : (2+a2 - b2) / (2*(1+a2*b2))<=1 / (2*b2):=by
     rw [div_le_div_iff₀ (by linarith) (by linarith)];have : (2+a2 - b2)*(2*b2) - 1*(2*(1+a2*b2))=-2*(b2 - 1) ^ 2:=by ring
     nlinarith [sQ (b2 - 1)]
    have hmul:=mlL hsub (show 0<=r₃*r₂ by positivity);rwa [mul_one_div] at hmul
 have hQ2_eq : r₃*r₂ / (2*b2)=r₂ ^ 2*(g+r₁) / (2*(r₁ - r₂)):=by
  simp only [b2];field_simp [nG hr2,nG hr3,nG h12_strict,
    show g+r₁ ≠ 0 by linarith]
 have hQ2_lt : r₂ ^ 2*(g+r₁) / (2*(r₁ - r₂))<=1:=by
  rw [div_le_one (by linarith)];have hnum : r₂ ^ 2*(g+r₁)<=(1 / r₁ ^ 2)*(2*r₁ / r₆ ^ 2):=by
    have hr2_sq : r₂ ^ 2<=1 / r₁ ^ 2:=by
     rw [le_div_iff₀ (by positivity)];have hsq : (r₁*r₂) ^ 2<=1:=by
      calc (r₁*r₂) ^ 2<=1 ^ 2:=pow_le_pow_left₀ (by positivity) hp1 2
       _ = 1:=one_pow 2
     have heq : r₂ ^ 2*r₁ ^ 2=(r₁*r₂) ^ 2:=by ring
     linarith
    exact mul_le_mul hr2_sq (lL hgr1) (by linarith) (by positivity)
  have hsimp : (1 / r₁ ^ 2)*(2*r₁ / r₆ ^ 2)=2 / (r₁*r₆ ^ 2):=by
    field_simp [nG hr1,nG hr6]
  have hden_ge : 3 / 2*r₁<=2*(r₁ - r₂):=by linarith
  have h2_le : 2 / (r₁*r₆ ^ 2)<=3 / 2*r₁:=by
    rw [div_le_iff₀ (by positivity)];have h4 : (4 : ℝ) < (r₁*r₆) ^ 2:=by
     calc (4 : ℝ)=2 ^ 2:=by norm_num
      _ < (r₁*r₆) ^ 2:=pow_lt_pow_left₀ hr1r6 (by norm_num) (by norm_num)
    have heq : 3 / 2*r₁*(r₁*r₆ ^ 2)=3 / 2*(r₁*r₆) ^ 2:=by ring
    linarith
  linarith
 linarith
lemma L34 {g ga gb ta tb ya yb ra rb rc rd : ℝ}
  (hga0 : 0 < ga) (hga1 : ga<=1) (hgb0 : 0 < gb) (hgb1 : gb<=1)
  (hta : 1<=ta) (htb : 1<=tb) (hya : 1<=ya) (hyb : 1<=yb)
  (hra : ra=ga*ta) (_hrb : rb=ga / ta) (_hrc : rc=gb*tb) (hrd : rd=gb / tb)
  (hya_eq : (ra - rb) / (g+rb)=ya - 1) (hyb_eq : (rc - rd) / (g+rc)=1 - 1 / yb) :
  L27 ta tb ya yb <=
   (tb ^ 2 / ta ^ 2)*(2*(1+((rd / ra)*((ra - rb) / (g+rb)))*((ra / rd)*((rc - rd) / (g+rc)))) -
    ra*rd*(2+(rd / ra)*((ra - rb) / (g+rb)) - (ra / rd)*((rc - rd) / (g+rc)))):=by
 rw [hya_eq,hyb_eq,hra,hrd];have hta0 : 0 < ta:=by linarith
 have htb0 : 0 < tb:=by linarith
 have hyb0 : 0 < yb:=by linarith
 have hdiff :
   (tb ^ 2 / ta ^ 2) *
    (2*(1+(gb / tb / (ga*ta)*(ya - 1))*(ga*ta / (gb / tb)*(1 - 1 / yb))) -
     ga*ta*(gb / tb)*(2+gb / tb / (ga*ta)*(ya - 1) - ga*ta / (gb / tb)*(1 - 1 / yb))) -
   L27 ta tb ya yb =
   (1 - 1 / yb)*(tb*ga - gb / ta) ^ 2 +
   2*(1 - ga*gb)*(tb / ta) / yb +
   (1 - gb ^ 2)*(ya - 1 / yb) / ta ^ 2:=by
  simp only [L27];field_simp [nG hga0,nG hgb0,nG hta0,nG htb0,nG hyb0];ring
 have h1 : 0<=(1 - 1 / yb)*(tb*ga - gb / ta) ^ 2 :=
  mN (by rw [sub_nonneg,div_le_one hyb0];exact hyb) (sQ _)
 have hgab : 0<=1 - ga*gb:=by
  have : ga*gb<=1*1:=mul_le_mul hga1 hgb1 (lL hgb0) zero_le_one;linarith
 have h2 : 0<=2*(1 - ga*gb)*(tb / ta) / yb :=
  dN (mN (mN (by norm_num) hgab) (dN (lL htb0) (lL hta0)))
   (lL hyb0)
 have h3 : 0<=(1 - gb ^ 2)*(ya - 1 / yb) / ta ^ 2:=by
  have hgb2 : gb ^ 2<=1:=by simpa using pow_le_pow_left₀ (lL hgb0) hgb1 2
  have hyb1 : 1 / yb<=1:=(div_le_one hyb0).mpr hyb;exact dN (mN (by linarith) (by linarith)) (sQ _)
 linarith
lemma c0_case2_all_le_one {g r₁ r₂ r₅ r₆ r₃ r₄ : ℝ}
   (hg : 0<=g) (hr2 : 0 < r₂) (hr6 : 0 < r₆) (hr4 : 0 < r₄)
   (h12 : r₂<=r₁) (h56 : r₆<=r₅) (h34 : r₄<=r₃)
   (hp1 : r₁*r₂<=1) (hp2 : r₅*r₆<=1) (hp3 : r₃*r₄<=1)
   (hb3 : (r₁ / r₆)*(r₅ - r₆) / (g+r₅)<=1)
   (hb1 : (r₅ / r₄)*(r₃ - r₄) / (g+r₃)<=1)
   (hb2 : (r₃ / r₂)*(r₁ - r₂) / (g+r₁)<=1) :
   L32 g r₁ r₂ r₅ r₆<=1 \/ L32 g r₅ r₆ r₃ r₄<=1 \/ L32 g r₃ r₄ r₁ r₂<=1:=by
 have hr1 : 0 < r₁:=lt_of_lt_of_le hr2 h12;have hr5 : 0 < r₅:=lt_of_lt_of_le hr6 h56;have hr3 : 0 < r₃:=lt_of_lt_of_le hr4 h34;set b3 : ℝ:=(r₁ / r₆)*(r₅ - r₆) / (g+r₅);set b1 : ℝ:=(r₅ / r₄)*(r₃ - r₄) / (g+r₃);set b2 : ℝ:=(r₃ / r₂)*(r₁ - r₂) / (g+r₁);set g₁ : ℝ:=sqrt (r₁*r₂);set g₂ : ℝ:=sqrt (r₅*r₆);set g₃ : ℝ:=sqrt (r₃*r₄);set t₁ : ℝ:=sqrt (r₁ / r₂);set t₂ : ℝ:=sqrt (r₅ / r₆);set t₃ : ℝ:=sqrt (r₃ / r₄)
 set y₁ : ℝ:=(g+r₁) / (g+r₂);set y₂ : ℝ:=(g+r₅) / (g+r₆);set y₃ : ℝ:=(g+r₃) / (g+r₄);have hg1_pos : 0 < g₁:=sQp.mpr (mP hr1 hr2);have hg2_pos : 0 < g₂:=sQp.mpr (mP hr5 hr6);have hg3_pos : 0 < g₃:=sQp.mpr (mP hr3 hr4);have hg1_le : g₁<=1:=by rw [<- sqrt_one];exact sQl hp1
 have hg2_le : g₂<=1:=by rw [<- sqrt_one];exact sQl hp2
 have hg3_le : g₃<=1:=by rw [<- sqrt_one];exact sQl hp3
 have ht1_ge : 1<=t₁:=by rw [<- sqrt_one];exact sQl ((one_le_div hr2).mpr h12)
 have ht2_ge : 1<=t₂:=by rw [<- sqrt_one];exact sQl ((one_le_div hr6).mpr h56)
 have ht3_ge : 1<=t₃:=by rw [<- sqrt_one];exact sQl ((one_le_div hr4).mpr h34)
 have ht1_sq : t₁ ^ 2=r₁ / r₂:=sqS (by positivity);have ht2_sq : t₂ ^ 2=r₅ / r₆:=sqS (by positivity);have ht3_sq : t₃ ^ 2=r₃ / r₄:=sqS (by positivity);have hg1_sq : g₁ ^ 2=r₁*r₂:=sqS (by positivity);have hg2_sq : g₂ ^ 2=r₅*r₆:=sqS (by positivity);have hg3_sq : g₃ ^ 2=r₃*r₄:=sqS (by positivity);have heq_sq : ∀ u v : ℝ,0<=u -> 0<=v -> u ^ 2=v ^ 2 -> u=v:=fun u v hu hv h => by nlinarith
 have hr1_eq : r₁=g₁*t₁:=heq_sq r₁ (g₁*t₁) (lL hr1) (by positivity) (by
   rw [mul_pow,hg1_sq,ht1_sq];field_simp [nG hr2])
 have hr2_eq : r₂=g₁ / t₁:=by
   rw [eq_div_iff (by linarith)];exact heq_sq (r₂*t₁) g₁ (by positivity) (lL hg1_pos) (by
    rw [mul_pow,ht1_sq,hg1_sq];field_simp [nG hr2])
 have hr5_eq : r₅=g₂*t₂:=heq_sq r₅ (g₂*t₂) (lL hr5) (by positivity) (by
   rw [mul_pow,hg2_sq,ht2_sq];field_simp [nG hr6])
 have hr6_eq : r₆=g₂ / t₂:=by
   rw [eq_div_iff (by linarith)];exact heq_sq (r₆*t₂) g₂ (by positivity) (lL hg2_pos) (by
    rw [mul_pow,ht2_sq,hg2_sq];field_simp [nG hr6])
 have hr3_eq : r₃=g₃*t₃:=heq_sq r₃ (g₃*t₃) (lL hr3) (by positivity) (by
   rw [mul_pow,hg3_sq,ht3_sq];field_simp [nG hr4])
 have hr4_eq : r₄=g₃ / t₃:=by
   rw [eq_div_iff (by linarith)];exact heq_sq (r₄*t₃) g₃ (by positivity) (lL hg3_pos) (by
    rw [mul_pow,ht3_sq,hg3_sq];field_simp [nG hr4])
 have hy1a : 1<=y₁:=(one_le_div (by linarith)).mpr (by linarith);have hy2a : 1<=y₂:=(one_le_div (by linarith)).mpr (by linarith);have hy3a : 1<=y₃:=(one_le_div (by linarith)).mpr (by linarith);have hy1b : y₁<=t₁ ^ 2:=by
   rw [ht1_sq,div_le_div_iff₀ (by linarith) hr2];have hgr : g*r₂<=g*r₁:=mlL h12 hg;linarith
 have hy2b : y₂<=t₂ ^ 2:=by
   rw [ht2_sq,div_le_div_iff₀ (by linarith) hr6];have hgr : g*r₆<=g*r₅:=mlL h56 hg;linarith
 have hy3b : y₃<=t₃ ^ 2:=by
   rw [ht3_sq,div_le_div_iff₀ (by linarith) hr4];have hgr : g*r₄<=g*r₃:=mlL h34 hg;linarith
 have hy1_eq : (r₁ - r₂) / (g+r₂)=y₁ - 1:=by
   simp only [y₁];field_simp [show g+r₂ ≠ 0 by linarith];ring
 have hy2_eq : (r₅ - r₆) / (g+r₅)=1 - 1 / y₂:=by
   simp only [y₂];field_simp [show g+r₅ ≠ 0 by linarith,show g+r₆ ≠ 0 by linarith];ring
 have hy2_eq' : (r₅ - r₆) / (g+r₆)=y₂ - 1:=by
   simp only [y₂];field_simp [show g+r₆ ≠ 0 by linarith];ring
 have hy3_eq : (r₃ - r₄) / (g+r₃)=1 - 1 / y₃:=by
   simp only [y₃];field_simp [show g+r₃ ≠ 0 by linarith,show g+r₄ ≠ 0 by linarith];ring
 have hy3_eq' : (r₃ - r₄) / (g+r₄)=y₃ - 1:=by
   simp only [y₃];field_simp [show g+r₄ ≠ 0 by linarith];ring
 have hy1_eq' : (r₁ - r₂) / (g+r₁)=1 - 1 / y₁:=by
   simp only [y₁];field_simp [show g+r₁ ≠ 0 by linarith,show g+r₂ ≠ 0 by linarith];ring
 set a3 : ℝ:=(r₆ / r₁)*(r₁ - r₂) / (g+r₂);set a1 : ℝ:=(r₄ / r₅)*(r₅ - r₆) / (g+r₆);set a2 : ℝ:=(r₂ / r₃)*(r₃ - r₄) / (g+r₄);set E3 : ℝ:=2*(1+a3*b3) - r₁*r₆*(2+a3 - b3);set E1 : ℝ:=2*(1+a1*b1) - r₅*r₄*(2+a1 - b1);set E2 : ℝ:=2*(1+a2*b2) - r₃*r₂*(2+a2 - b2);have hE3 : L27 t₁ t₂ y₁ y₂<=(t₂ ^ 2 / t₁ ^ 2)*E3:=by
   have:=L34 hg1_pos hg1_le hg2_pos hg2_le
    ht1_ge ht2_ge hy1a hy2a hr1_eq hr2_eq hr5_eq hr6_eq hy1_eq hy2_eq
   convert this using 2;simp only [E3,a3,b3];ring
 have hE1 : L27 t₂ t₃ y₂ y₃<=(t₃ ^ 2 / t₂ ^ 2)*E1:=by
   have:=L34 hg2_pos hg2_le hg3_pos hg3_le
    ht2_ge ht3_ge hy2a hy3a hr5_eq hr6_eq hr3_eq hr4_eq hy2_eq' hy3_eq
   convert this using 2;simp only [E1,a1,b1];ring
 have hE2 : L27 t₃ t₁ y₃ y₁<=(t₁ ^ 2 / t₃ ^ 2)*E2:=by
   have:=L34 hg3_pos hg3_le hg1_pos hg1_le
    ht3_ge ht1_ge hy3a hy1a hr3_eq hr4_eq hr1_eq hr2_eq hy3_eq' hy1_eq'
   convert this using 2;simp only [E2,a2,b2];ring
 have hsum : 0<=(t₂ ^ 2 / t₁ ^ 2)*E3+(t₃ ^ 2 / t₂ ^ 2)*E1+(t₁ ^ 2 / t₃ ^ 2)*E2:=by
   have hrem:=c0_remSum_nonneg ht1_ge ht2_ge ht3_ge hy1a hy1b hy2a hy2b hy3a hy3b;simp only [L28] at hrem;linarith
 have hw1 : 0 < t₂ ^ 2 / t₁ ^ 2:=by positivity
 have hw2 : 0 < t₃ ^ 2 / t₂ ^ 2:=by positivity
 have hw3 : 0 < t₁ ^ 2 / t₃ ^ 2:=by positivity
 have hpos_one : 0<=E3 \/ 0<=E1 \/ 0<=E2:=by
   by_contra h
   push Not at h
   rcases h with ⟨h3',h1',h2'⟩
   have ha : (t₂ ^ 2 / t₁ ^ 2)*E3 < 0:=mul_neg_of_pos_of_neg hw1 h3';have hb : (t₃ ^ 2 / t₂ ^ 2)*E1 < 0:=mul_neg_of_pos_of_neg hw2 h1';have hc : (t₁ ^ 2 / t₃ ^ 2)*E2 < 0:=mul_neg_of_pos_of_neg hw3 h2';linarith
 have hQ_of_E : ∀ ra rd a b : ℝ,0<=a -> 0<=b →
    0<=2*(1+a*b) - ra*rd*(2+a - b) →
    ra*rd*((2+a - b) / (2*(1+a*b)))<=1:=by
   intro ra rd a b ha hb hE
   have hden : 0 < 2*(1+a*b):=mP two_pos (by linarith [mN ha hb]);rw [mul_div_assoc',div_le_one hden];linarith
 have ha3 : 0<=a3:=dN (mN (by positivity) (by linarith)) (by linarith);have ha1 : 0<=a1:=dN (mN (by positivity) (by linarith)) (by linarith);have ha2 : 0<=a2:=dN (mN (by positivity) (by linarith)) (by linarith);have hb3' : 0<=b3:=dN (mN (by positivity) (by linarith)) (by linarith);have hb1' : 0<=b1:=dN (mN (by positivity) (by linarith)) (by linarith);have hb2' : 0<=b2:=dN (mN (by positivity) (by linarith)) (by linarith)
 rcases hpos_one with h3' | h1' | h2'
 . left;rw [L32,if_neg (not_lt.mpr hb3)]
   exact hQ_of_E r₁ r₆ a3 b3 ha3 hb3' h3'
 . right;left;rw [L32,if_neg (not_lt.mpr hb1)]
   exact hQ_of_E r₅ r₄ a1 b1 ha1 hb1' h1'
 . right;right;rw [L32,if_neg (not_lt.mpr hb2)]
   exact hQ_of_E r₃ r₂ a2 b2 ha2 hb2' h2'
lemma L35 {g r₁ r₂ r₅ r₆ r₃ r₄ : ℝ}
   (hg : 0<=g) (hr2 : 0 < r₂) (hr6 : 0 < r₆) (hr4 : 0 < r₄)
   (h12 : r₂<=r₁) (h56 : r₆<=r₅) (h34 : r₄<=r₃)
   (hp1 : r₁*r₂<=1) (hp2 : r₅*r₆<=1) (hp3 : r₃*r₄<=1) :
   L32 g r₁ r₂ r₅ r₆<=1 \/ L32 g r₅ r₆ r₃ r₄<=1 \/ L32 g r₃ r₄ r₁ r₂<=1:=by
 set b3 : ℝ:=(r₁ / r₆)*(r₅ - r₆) / (g+r₅);set b1 : ℝ:=(r₅ / r₄)*(r₃ - r₄) / (g+r₃);set b2 : ℝ:=(r₃ / r₂)*(r₁ - r₂) / (g+r₁)
 by_cases hb3 : 1 < b3
 . by_cases hQ3 : L32 g r₁ r₂ r₅ r₆<=1
   . exact Or.inl hQ3
   . push Not at hQ3
     have hQ3' : 1 < r₁*r₆ / (2*b3):=by simpa [L32,b3,hb3] using hQ3
     exact Or.inr (Or.inr (L33 hg hr2 hr6 hr4 h12 h56 h34 hp1 hp2 hb3 hQ3'))
 by_cases hb1 : 1 < b1
 . by_cases hQ1 : L32 g r₅ r₆ r₃ r₄<=1
   . exact Or.inr (Or.inl hQ1)
   . push Not at hQ1
     have hQ1' : 1 < r₅*r₄ / (2*b1):=by simpa [L32,b1,hb1] using hQ1
     exact Or.inl (L33 hg hr6 hr4 hr2 h56 h34 h12 hp2 hp3 hb1 hQ1')
 by_cases hb2 : 1 < b2
 . by_cases hQ2 : L32 g r₃ r₄ r₁ r₂<=1
   . exact Or.inr (Or.inr hQ2)
   . push Not at hQ2
     have hQ2' : 1 < r₃*r₂ / (2*b2):=by simpa [L32,b2,hb2] using hQ2
     exact Or.inr (Or.inl (L33 hg hr4 hr2 hr6 h34 h12 h56 hp3 hp1 hb2 hQ2'))
 push Not at hb3 hb1 hb2;exact c0_case2_all_le_one hg hr2 hr6 hr4 h12 h56 h34 hp1 hp2 hp3 hb3 hb1 hb2
lemma L36 {A : SP} (hA : Cvx ℝ A)
   (hne : (interior A).Nonempty) : A ⊆ closure (interior A):=by
 obtain ⟨x₀,hx₀⟩:=hne
 intro x hx
 rw [Metric.mem_closure_iff]
 intro ε hε
 obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
 set d : ℝ:=dist x₀ x;set t : ℝ:=min (1 / 2) (ε / (2*(d+1)));have ht0 : 0 < t:=lt_min (by norm_num) (dP hε (by linarith [dist_nonneg (x:=x₀) (y:=x)]));have ht1 : t < 1:=lt_of_le_of_lt (min_le_left _ _) (by norm_num);set y : P2:=(1 - t) • x+t • x₀
 refine ⟨y,?_,?_⟩
 .
   rw [mem_interior]
   refine ⟨Metric.ball y (t*r),?_,Metric.isOpen_ball,Metric.mem_ball_self (mP ht0 hr)⟩
   intro z hz
   set w : P2:=x₀+t⁻¹ • (z - y);have hw : w ∈ Metric.ball x₀ r:=by
    rw [Metric.mem_ball] at hz ⊢;have hsub : w - x₀=t⁻¹ • (z - y):=by simp [w]
    rw [dist_eq_norm,hsub,norm_smul,norm_eq_abs,aOp (inv_pos.mpr ht0)];rw [dist_eq_norm] at hz;have : t⁻¹ * ‖z - y‖ < t⁻¹*(t*r):=mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0);rwa [<- mul_assoc,inv_mul_cancel₀ (nG ht0),one_mul] at this
   have hz_eq : z=(1 - t) • x+t • w:=by
    ext <;> simp only [w,y,fA,sdA,smF,smS,
     fS,sdS,sEm] <;> field_simp [nG ht0] <;> ring
   rw [hz_eq];exact hA hx (interior_subset (hball hw)) (by linarith) (lL ht0) (by ring)
 . have hsub : x - y=t • (x - x₀):=by
    ext <;> simp [y] <;> ring
   rw [dist_eq_norm,hsub,norm_smul,norm_eq_abs,aOp ht0,<- dist_eq_norm,dist_comm];have ht_le : t<=ε / (2*(d+1)):=min_le_right _ _;have h1 : t*d<=(ε / (2*(d+1)))*d:=mlR ht_le dist_nonneg;have h2 : (ε / (2*(d+1)))*d < ε:=by
    have hd1 : 0 < d+1:=by linarith [dist_nonneg (x:=x₀) (y:=x)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < 2*(d+1))];nlinarith [dist_nonneg (x:=x₀) (y:=x)]
   linarith
lemma L37 (f : (P2) →L[ℝ] ℝ) (x : P2) :
  f x=dot (f (1,0),f (0,1)) x:=by
 have hx : x=x.1 • ((1 : ℝ),(0 : ℝ))+x.2 • ((0 : ℝ),(1 : ℝ)):=by
  ext <;> simp
 conv_lhs => rw [hx]
 rw [map_add,map_smul,map_smul];simp only [dot,sEm];ring
lemma L38 {A : Fin 3 -> SP}
   (hC : ∀ i,Cvx ℝ (A i))
   (hU : ∀ i j,i ≠ j -> (interior (A i) ∩ interior (A j)).Nonempty)
   (hdisj : interior (A 0) ∩ interior (A 1) ∩ interior (A 2) = ∅) :
   ∃ n : Fin 3 -> P2,∃ c : Fin 3 -> ℝ,
     (∀ i,L1 (n i)=1) /\
     (∀ i,∀ x ∈ A i,c i<=dot (n i) x) /\
     (¬ ∃ x : P2,∀ i,c i < dot (n i) x):=by
 set U : Fin 3 -> SP:=fun i => interior (A i)
 have hU_open : ∀ i,IsOpen (U i):=fun i => isOpen_interior
 have hU_conv : ∀ i,Cvx ℝ (U i):=fun i => (hC i).interior
 have hU_ne : ∀ i,(U i).Nonempty:=by
   intro i
   fin_cases i
   . obtain ⟨x,hx⟩:=hU 0 1 (by decide);exact ⟨x,hx.1⟩
   . obtain ⟨x,hx⟩:=hU 0 1 (by decide);exact ⟨x,hx.2⟩
   . obtain ⟨x,hx⟩:=hU 0 2 (by decide);exact ⟨x,hx.2⟩
 have hd2 : Disjoint (U 0 ∩ U 1) (U 2):=disjoint_iff_inter_eq_empty.mpr hdisj
 obtain ⟨f2,t2,hf2_lt,hf2_gt⟩:=geometric_hahn_banach_open_open
   ((hU_conv 0).inter (hU_conv 1)) ((hU_open 0).inter (hU_open 1)) (hU_conv 2) (hU_open 2) hd2
 set H2 : SP:={x | t2 < f2 x};have hH2_open : IsOpen H2:=isOpen_lt cC f2.continuous;have hH2_conv : Cvx ℝ H2:=by
   intro x hx y hy a b ha hb hab
   change t2 < f2 (a • x+b • y);rw [map_add,map_smul,map_smul,sEm,sEm];have hx' : t2 < f2 x:=hx;have hy' : t2 < f2 y:=hy
   rcases eL ha with rfl | ha_pos
   . have : b=1:=by linarith
     subst this;simpa using hy'
   . calc t2=a*t2+b*t2:=by rw [<- add_mul,hab,one_mul]
       _ < a*f2 x+b*f2 y:=add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hx' ha_pos) (mlL (lL hy') hb)
 have hU2_sub : U 2 ⊆ H2:=fun x hx => hf2_gt x hx
 have hd1 : Disjoint (U 0 ∩ H2) (U 1):=by
   rw [disjoint_left]
   intro x ⟨hx0,hxH2⟩ hx1
   exact not_lt_of_gt (hf2_lt x ⟨hx0,hx1⟩) hxH2
 obtain ⟨f1,t1,hf1_lt,hf1_gt⟩:=geometric_hahn_banach_open_open
   ((hU_conv 0).inter hH2_conv) ((hU_open 0).inter hH2_open) (hU_conv 1) (hU_open 1) hd1
 set H1 : SP:={x | t1 < f1 x};have hH1_open : IsOpen H1:=isOpen_lt cC f1.continuous;have hH1_conv : Cvx ℝ H1:=by
   intro x hx y hy a b ha hb hab
   change t1 < f1 (a • x+b • y);rw [map_add,map_smul,map_smul,sEm,sEm];have hx' : t1 < f1 x:=hx;have hy' : t1 < f1 y:=hy
   rcases eL ha with rfl | ha_pos
   . have : b=1:=by linarith
     subst this;simpa using hy'
   . calc t1=a*t1+b*t1:=by rw [<- add_mul,hab,one_mul]
       _ < a*f1 x+b*f1 y:=add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hx' ha_pos) (mlL (lL hy') hb)
 have hU1_sub : U 1 ⊆ H1:=fun x hx => hf1_gt x hx
 have hd0 : Disjoint (H1 ∩ H2) (U 0):=by
   rw [disjoint_left]
   intro x ⟨hxH1,hxH2⟩ hx0
   exact not_lt_of_gt (hf1_lt x ⟨hx0,hxH2⟩) hxH1
 obtain ⟨f0,t0,hf0_lt,hf0_gt⟩:=geometric_hahn_banach_open_open
   (hH1_conv.inter hH2_conv) (hH1_open.inter hH2_open) (hU_conv 0) (hU_open 0) hd0
 set H0 : SP:={x | t0 < f0 x};have hU0_sub : U 0 ⊆ H0:=fun x hx => hf0_gt x hx
 set fs : Fin 3 -> (P2) →L[ℝ] ℝ := ![f0,f1,f2];set ts : Fin 3 -> ℝ := ![t0,t1,t2];set vs : Fin 3 -> P2:=fun i => (fs i (1,0),fs i (0,1))
 have hvs_ne : ∀ i,0 < L1 (vs i):=by
   intro i
   have hsep : ∃ x y,fs i x < ts i /\ ts i < fs i y:=by
     fin_cases i
     . obtain ⟨x,hx⟩:=hU 1 2 (by decide)
       obtain ⟨y,hy⟩:=hU_ne 0
       exact ⟨x,y,hf0_lt x ⟨hU1_sub hx.1,hU2_sub hx.2⟩,hf0_gt y hy⟩
     . obtain ⟨x,hx⟩:=hU 0 2 (by decide)
       obtain ⟨y,hy⟩:=hU_ne 1
       exact ⟨x,y,hf1_lt x ⟨hx.1,hU2_sub hx.2⟩,hf1_gt y hy⟩
     . obtain ⟨x,hx⟩:=hU 0 1 (by decide)
       obtain ⟨y,hy⟩:=hU_ne 2
       exact ⟨x,y,hf2_lt x hx,hf2_gt y hy⟩
   obtain ⟨x,y,hx,hy⟩:=hsep
   by_contra hle
   push Not at hle;simp only [L1] at hle;have h01 : (vs i).1=0:=by nlinarith [sQ (vs i).1,sQ (vs i).2]
   have h02 : (vs i).2=0:=by nlinarith [sQ (vs i).1,sQ (vs i).2]
   have hfx : fs i x=0:=by rw [L37];change (vs i).1*x.1+(vs i).2*x.2=0;rw [h01,h02];ring
   have hfy : fs i y=0:=by rw [L37];change (vs i).1*y.1+(vs i).2*y.2=0;rw [h01,h02];ring
   linarith
 set norms : Fin 3 -> ℝ:=fun i => sqrt (L1 (vs i))
 have hnorms_pos : ∀ i,0 < norms i:=fun i => sQp.mpr (hvs_ne i)
 refine ⟨fun i => (norms i)⁻¹ • vs i,fun i => ts i / norms i,?_,?_,?_⟩
 . intro i
   have hsq : (norms i) ^ 2=L1 (vs i):=sqS (lL (hvs_ne i));simp only [L1,smF,smS,sEm];have hne : norms i ≠ 0:=nG (hnorms_pos i);field_simp [hne];rw [hsq];simp only [L1]
 . intro i x hx
   have hcl : x ∈ closure (U i):=L36 (hC i) (hU_ne i) hx;have hclosed : IsClosed {p : P2 | ts i<=fs i p} :=
     isClosed_le cC (fs i).continuous
   have hsub : U i ⊆ {p : P2 | ts i<=fs i p} := by
     intro p hp
     fin_cases i
     . have h : t0 < f0 p:=hU0_sub hp;exact lL h
     . have h : t1 < f1 p:=hU1_sub hp;exact lL h
     . have h : t2 < f2 p:=hU2_sub hp;exact lL h
   have hle : ts i<=fs i x:=closure_minimal hsub hclosed hcl;have hdot : dot ((norms i)⁻¹ • vs i) x=fs i x / norms i:=by
     rw [L37];simp only [dot,vs,smF,smS,sEm];ring
   rw [hdot];exact div_le_div_of_nonneg_right hle (lL (hnorms_pos i))
 . rintro ⟨x,hx⟩
   have hdot : ∀ i,dot ((norms i)⁻¹ • vs i) x=fs i x / norms i:=fun i => by
     rw [L37];simp only [dot,vs,smF,smS,sEm];ring
   have h0 : t0 < f0 x:=by
     have:=hx 0;rw [hdot 0] at this;exact (div_lt_div_iff_of_pos_right (hnorms_pos 0)).mp this
   have h1 : t1 < f1 x:=by
     have:=hx 1;rw [hdot 1] at this;exact (div_lt_div_iff_of_pos_right (hnorms_pos 1)).mp this
   have h2 : t2 < f2 x:=by
     have:=hx 2;rw [hdot 2] at this;exact (div_lt_div_iff_of_pos_right (hnorms_pos 2)).mp this
   exact not_lt_of_gt (hf0_lt x ⟨h1,h2⟩) h0
lemma L39 (u v : P2) (hcr : L0 u v ≠ 0) (a b : ℝ) :
   ∃ x : P2,dot u x=a /\ dot v x=b:=by
 have hD : u.1*v.2 - u.2*v.1 ≠ 0:=hcr
 refine ⟨((a*v.2 - b*u.2) / L0 u v,(b*u.1 - a*v.1) / L0 u v),?_,?_⟩
 . simp only [dot,L0]
   rw [mul_div_assoc',mul_div_assoc',<- add_div,div_eq_iff hD];ring
 . simp only [dot,L0]
   rw [mul_div_assoc',mul_div_assoc',<- add_div,div_eq_iff hD];ring
lemma cramer_three_vectors (u v w : P2) :
  L0 v w • u+L0 w u • v+L0 u v • w=0:=by
 ext <;> simp only [L0,fA,sdA,smF,smS,
  sEm,Prod.fst_zero,Prod.snd_zero] <;> ring
lemma L40 (i j k m : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
  m=i \/ m=j \/ m=k:=by
 revert i j k m;decide
lemma fin3_third (i j : Fin 3) (hij : i ≠ j) : ∃ k : Fin 3,k ≠ i /\ k ≠ j:=by
 revert i j;decide
lemma L41 {n : Fin 3 -> P2} {c : Fin 3 -> ℝ}
  (hunit : ∀ i,L1 (n i)=1)
  (hpair : ∀ i j,i ≠ j -> ∃ x : P2,c i < dot (n i) x /\ c j < dot (n j) x)
  (hdisj : ¬ ∃ x : P2,∀ i,c i < dot (n i) x) :
  L0 (n 1) (n 2) ≠ 0 /\ L0 (n 2) (n 0) ≠ 0 /\ L0 (n 0) (n 1) ≠ 0 /\
  (|L0 (n 1) (n 2)| • n 0 + |L0 (n 2) (n 0)| • n 1 + |L0 (n 0) (n 1)| • n 2=0) /\
  0 <= |L0 (n 1) (n 2)| * c 0 + |L0 (n 2) (n 0)| * c 1 + |L0 (n 0) (n 1)| * c 2:=by
 have hunit_collinear : ∀ u v : P2,L1 u=1 -> L1 v=1 -> L0 u v=0 →
    u=v \/ u=-v:=by
  intro u v hu hv hcr
  have hdot_sq : (dot u v) ^ 2=1:=by
    have : (dot u v) ^ 2+(L0 u v) ^ 2=L1 u*L1 v:=by
      simp only [dot,L0,L1];ring
    rw [hu,hv,hcr] at this;linarith
  have hd : dot u v=1 \/ dot u v=-1:=by
    have : (dot u v - 1)*(dot u v+1)=0:=by linarith
    rcases mul_eq_zero.mp this with h | h
    . left;linarith
    . right;linarith
  rcases hd with h | h
  . left
    have h0 : L1 (u - v)=0:=by
      have : L1 (u - v)=L1 u+L1 v - 2*dot u v:=by
       simp only [L1,dot,fS,sdS];ring
      rw [this,hu,hv,h];ring
    ext <;> nlinarith [sQ (u.1 - v.1),sQ (u.2 - v.2),
      show (u.1 - v.1) ^ 2+(u.2 - v.2) ^ 2=0 from h0]
  . right
    have h0 : L1 (u+v)=0:=by
      have : L1 (u+v)=L1 u+L1 v+2*dot u v:=by
       simp only [L1,dot,fA,sdA];ring
      rw [this,hu,hv,h];ring
    ext <;> simp only [Prod.fst_neg,Prod.snd_neg] <;>
      nlinarith [sQ (u.1+v.1),sQ (u.2+v.2),
       show (u.1+v.1) ^ 2+(u.2+v.2) ^ 2=0 from h0]
 have hnot_eq : ∀ i j : Fin 3,i ≠ j -> n i ≠ n j:=by
  intro i j hij heq
  obtain ⟨k,hki,hkj⟩:=fin3_third i j hij
  rcases le_total (c i) (c j) with hle | hle
  . obtain ⟨x,hxj,hxk⟩:=hpair j k (Ne.symm hkj)
    apply hdisj;refine ⟨x,fun m => ?_⟩
    rcases L40 i j k m hij (Ne.symm hki) (Ne.symm hkj) with rfl | rfl | rfl
    . rw [heq];linarith
    . exact hxj
    . exact hxk
  . obtain ⟨x,hxi,hxk⟩:=hpair i k (Ne.symm hki)
    apply hdisj;refine ⟨x,fun m => ?_⟩
    rcases L40 i j k m hij (Ne.symm hki) (Ne.symm hkj) with rfl | rfl | rfl
    . exact hxi
    . rw [<- heq];linarith
    . exact hxk
 have hnot_neg : ∀ i j : Fin 3,i ≠ j -> n i ≠ -n j:=by
  intro i j hij heq
  obtain ⟨k,hki,hkj⟩:=fin3_third i j hij
  by_cases hcr : L0 (n i) (n k)=0
  . rcases hunit_collinear (n i) (n k) (hunit i) (hunit k) hcr with h1 | h1
    . exact hnot_eq i k (Ne.symm hki) h1
    . exact hnot_eq j k (Ne.symm hkj) (by rw [heq] at h1;exact neg_inj.mp h1)
  . obtain ⟨x₀,hxi,hxj⟩:=hpair i j hij
    have hdot_neg : dot (n j) x₀=-dot (n i) x₀:=by
      rw [heq];simp only [dot,Prod.fst_neg,Prod.snd_neg];ring
    obtain ⟨x,hx1,hx2⟩:=L39 (n i) (n k) hcr (dot (n i) x₀) (c k+1)
    apply hdisj;refine ⟨x,fun m => ?_⟩
    rcases L40 i j k m hij (Ne.symm hki) (Ne.symm hkj) with rfl | rfl | rfl
    . linarith
    . have : dot (n i) x=-dot (n m) x:=by
       rw [heq];simp only [dot,Prod.fst_neg,Prod.snd_neg];ring
      linarith
    . linarith
 have hcr_ne : ∀ i j : Fin 3,i ≠ j -> L0 (n i) (n j) ≠ 0:=by
  intro i j hij hcr
  rcases hunit_collinear (n i) (n j) (hunit i) (hunit j) hcr with h | h
  . exact hnot_eq i j hij h
  . exact hnot_neg i j hij h
 set d₀ : ℝ:=L0 (n 1) (n 2);set d₁ : ℝ:=L0 (n 2) (n 0);set d₂ : ℝ:=L0 (n 0) (n 1);have hd0 : d₀ ≠ 0:=hcr_ne 1 2 (by decide);have hd1 : d₁ ≠ 0:=hcr_ne 2 0 (by decide);have hd2 : d₂ ≠ 0:=hcr_ne 0 1 (by decide);have hcram : d₀ • n 0+d₁ • n 1+d₂ • n 2=0:=cramer_three_vectors (n 0) (n 1) (n 2);have hdot_cram : ∀ x : P2,d₀*dot (n 0) x+d₁*dot (n 1) x+d₂*dot (n 2) x=0:=by
  intro x
  have h1:=congr_arg Prod.fst hcram;have h2:=congr_arg Prod.snd hcram;simp only [fA,sdA,smF,smS,sEm,
    Prod.fst_zero,Prod.snd_zero] at h1 h2
  calc d₀*dot (n 0) x+d₁*dot (n 1) x+d₂*dot (n 2) x
      = (d₀*(n 0).1+d₁*(n 1).1+d₂*(n 2).1)*x.1 +
       (d₀*(n 0).2+d₁*(n 1).2+d₂*(n 2).2)*x.2:=by simp only [dot];ring
    _ = 0*x.1+0*x.2:=by rw [h1,h2]
    _ = 0:=by ring
 have hsame_sign : ∀ (i j k : Fin 3) (di dj dk : ℝ),
    i ≠ j -> i ≠ k -> j ≠ k -> di ≠ 0 -> dj ≠ 0 -> dk ≠ 0 →
    (∀ x,di*dot (n i) x+dj*dot (n j) x+dk*dot (n k) x=0) →
    0 < di*dk:=by
  intro i j k di dj dk hij hik hjk hdi hdj hdk hrel
  by_contra hle
  push Not at hle;have hneg : di*dk < 0:=lt_of_le_of_ne hle (mul_ne_zero hdi hdk);have hratio : 0 < -(di / dk):=by
    rw [neg_pos,div_neg_iff]
    rcases lt_or_gt_of_ne hdi with hi | hi <;> rcases lt_or_gt_of_ne hdk with hk | hk
    . nlinarith
    . exact Or.inr ⟨hi,hk⟩
    . exact Or.inl ⟨hi,hk⟩
    . nlinarith
  set M : ℝ:=(|c k| + 1 + |-(di / dk)*c i - (dj / dk)*(c j+1)|) / (-(di / dk))+1;have hM : 0 < M:=by positivity
  obtain ⟨x,hxi,hxj⟩:=L39 (n i) (n j) (hcr_ne i j hij) (c i+M) (c j+1)
  have hxk_eq : dot (n k) x=-(di / dk)*(c i+M) - (dj / dk)*(c j+1):=by
    have hr:=hrel x;rw [hxi,hxj] at hr;field_simp [hdk];linarith
  have hxk : c k < dot (n k) x:=by
    rw [hxk_eq];have hsplit : -(di / dk)*(c i+M) - (dj / dk)*(c j+1) =
       -(di / dk)*M+(-(di / dk)*c i - (dj / dk)*(c j+1)):=by ring
    rw [hsplit];have h1 : |c k| + 1 + |-(di / dk)*c i - (dj / dk)*(c j+1)| < -(di / dk)*M:=by
      have hmul : -(di / dk)*M=(|c k| + 1 + |-(di / dk)*c i - (dj / dk)*(c j+1)|) + -(di / dk):=by
       simp only [M];field_simp [nG hratio];ring
      linarith
    have h2:=neg_abs_le (-(di / dk)*c i - (dj / dk)*(c j+1));have h3:=le_abs_self (c k);linarith
  apply hdisj;refine ⟨x,fun m => ?_⟩
  rcases L40 i j k m hij hik hjk with rfl | rfl | rfl <;> linarith
 have hs02 : 0 < d₀*d₂:=hsame_sign 0 1 2 d₀ d₁ d₂ (by decide) (by decide) (by decide) hd0 hd1 hd2 hdot_cram;have hs12 : 0 < d₁*d₂:=hsame_sign 1 0 2 d₁ d₀ d₂ (by decide) (by decide) (by decide) hd1 hd0 hd2 (fun x => by linarith [hdot_cram x])
 have habs_cram : |d₀| • n 0 + |d₁| • n 1 + |d₂| • n 2=0:=by
  rcases lt_or_gt_of_ne hd2 with h2neg | h2pos
  . have h0neg : d₀ < 0:=by nlinarith
    have h1neg : d₁ < 0:=by nlinarith
    rw [abs_of_neg h0neg,abs_of_neg h1neg,abs_of_neg h2neg]
    ext <;> simp only [fA,sdA,smF,smS,sEm,
      Prod.fst_zero,Prod.snd_zero]
    . have:=congr_arg Prod.fst hcram
      simp only [fA,smF,sEm,Prod.fst_zero] at this;linarith
    . have:=congr_arg Prod.snd hcram
      simp only [sdA,smS,sEm,Prod.snd_zero] at this;linarith
  . have h0pos : 0 < d₀:=by nlinarith
    have h1pos : 0 < d₁:=by nlinarith
    rw [aOp h0pos,aOp h1pos,aOp h2pos];exact hcram
 have hsum_nonneg : 0 <= |d₀| * c 0 + |d₁| * c 1 + |d₂| * c 2:=by
  by_contra hlt
  push Not at hlt;set δ : ℝ:=(-(|d₀| * c 0 + |d₁| * c 1 + |d₂| * c 2)) / (|d₀| + |d₁| + |d₂|);have hδ : 0 < δ:=dP (by linarith) (by positivity)
  obtain ⟨x,hx0,hx1⟩:=L39 (n 0) (n 1) hd2 (c 0+δ) (c 1+δ)
  have hdot_abs : |d₀| * dot (n 0) x + |d₁| * dot (n 1) x + |d₂| * dot (n 2) x=0:=by
    have h1:=congr_arg Prod.fst habs_cram;have h2:=congr_arg Prod.snd habs_cram;simp only [fA,sdA,smF,smS,sEm,
      Prod.fst_zero,Prod.snd_zero] at h1 h2
    calc |d₀| * dot (n 0) x + |d₁| * dot (n 1) x + |d₂| * dot (n 2) x
       = (|d₀| * (n 0).1 + |d₁| * (n 1).1 + |d₂| * (n 2).1)*x.1 +
        (|d₀| * (n 0).2 + |d₁| * (n 1).2 + |d₂| * (n 2).2)*x.2:=by simp only [dot];ring
      _ = 0*x.1+0*x.2:=by rw [h1,h2]
      _ = 0:=by ring
  have hx2 : dot (n 2) x=c 2+δ:=by
    have hden : |d₀| + |d₁| + |d₂| ≠ 0:=nG (by positivity);have hδeq : (|d₀| + |d₁| + |d₂|)*δ=-(|d₀| * c 0 + |d₁| * c 1 + |d₂| * c 2):=by
      simp only [δ];field_simp [hden]
    have hmul : |d₂| * dot (n 2) x = |d₂| * (c 2+δ):=by
      rw [hx0,hx1] at hdot_abs;linarith
    exact mul_left_cancel₀ (abs_ne_zero.mpr hd2) hmul
  apply hdisj;refine ⟨x,fun i => ?_⟩
  fin_cases i
  . change c 0 < dot (n 0) x;linarith
  . change c 1 < dot (n 1) x;linarith
  . change c 2 < dot (n 2) x;linarith
 exact ⟨hd0,hd1,hd2,habs_cram,hsum_nonneg⟩
noncomputable def L42 (K : SP) (u : P2) : ℝ :=
 sInf (dot u '' K)
lemma L43 {K : SP} (hK : IsC K) (u : P2) {x : P2} (hx : x ∈ K) :
  L42 K u<=dot u x:=by
 have hcont : Cnt (fun p : P2 => dot u p):=by
  unfold dot;fun_prop
 have hbdd : BddBelow (dot u '' K):=(hK.image hcont).bddBelow;exact csInf_le hbdd ⟨x,hx,rfl⟩
lemma L44 {K : SP} (hK : IsC K) (hne : K.Nonempty) (u : P2) :
  ∃ x ∈ K,dot u x=L42 K u:=by
 have hcont : Cnt (fun p : P2 => dot u p):=by unfold dot;fun_prop
 obtain ⟨x,hxK,hxMin⟩:=hK.exists_isMinOn hne hcont.continuousOn
 refine ⟨x,hxK,le_antisymm ?_ (L43 hK u hxK)⟩
 exact le_csInf (hne.image _) (fun _ ⟨y,hyK,hyEq⟩ => hyEq ▸ hxMin hyK)
lemma L45 {K : SP} (hK : IsC K) (hne : K.Nonempty) :
  Cnt (L42 K):=by
 obtain ⟨R,hR⟩:=(hK.isBounded).subset_closedBall (0 : P2)
 set R' : ℝ:=max R 0+1;have hR'_pos : 0 < R':=by positivity
 have hbound : ∀ x ∈ K,|x.1| + |x.2| <= 2*R':=by
  intro x hx
  have hmem:=hR hx;rw [Metric.mem_closedBall,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dEq,
    dEq,sub_zero,sub_zero] at hmem
  have h1 : |x.1| <= R:=lT (le_max_left _ _) hmem;have h2 : |x.2| <= R:=lT (le_max_right _ _) hmem;have : R<=R':=lT (le_max_left R 0) (by linarith);linarith
 rw [Metric.continuous_iff]
 intro u ε hε
 refine ⟨ε / (2*R'),dP hε (by linarith),fun v hv => ?_⟩
 rw [dEq];rw [Prod.dist_eq,dEq,dEq] at hv;have hv1 : |v.1 - u.1| < ε / (2*R'):=lt_of_le_of_lt (le_max_left _ _) hv;have hv2 : |v.2 - u.2| < ε / (2*R'):=lt_of_le_of_lt (le_max_right _ _) hv;have hdiff_le : ∀ x ∈ K,|dot v x - dot u x| < ε:=by
  intro x hx
  have h1 : dot v x - dot u x=(v.1 - u.1)*x.1+(v.2 - u.2)*x.2:=by simp [dot];ring
  rw [h1];have htri : |(v.1 - u.1)*x.1+(v.2 - u.2)*x.2| <=
     |v.1 - u.1| * |x.1| + |v.2 - u.2| * |x.2| := by
    calc |(v.1 - u.1)*x.1+(v.2 - u.2)*x.2|
       <= |(v.1 - u.1)*x.1| + |(v.2 - u.2)*x.2| := abs_add_le _ _
     _ = |v.1 - u.1| * |x.1| + |v.2 - u.2| * |x.2| := by rw [abs_mul,abs_mul]
  have h2 : |v.1 - u.1| * |x.1| + |v.2 - u.2| * |x.2| <= (ε / (2*R'))*(|x.1| + |x.2|):=by
    have h1a : |v.1 - u.1| * |x.1| <= (ε / (2*R')) * |x.1| :=
     mlR (lL hv1) (abs_nonneg _)
    have h2a : |v.2 - u.2| * |x.2| <= (ε / (2*R')) * |x.2| :=
     mlR (lL hv2) (abs_nonneg _)
    linarith
  have h3 : (ε / (2*R'))*(|x.1| + |x.2|)<=ε:=by
    calc (ε / (2*R'))*(|x.1| + |x.2|)
       <= (ε / (2*R'))*(2*R'):=mlL (hbound x hx) (by positivity)
     _ = ε:=div_mul_cancel₀ ε (by linarith)
  by_cases hx0 : |x.1| + |x.2| = 0
  . have : |v.1 - u.1| * |x.1| + |v.2 - u.2| * |x.2| = 0:=by
     have h10 : |x.1| = 0:=by linarith [abs_nonneg x.1,abs_nonneg x.2]
     have h20 : |x.2| = 0:=by linarith [abs_nonneg x.1,abs_nonneg x.2]
     rw [h10,h20];ring
    linarith
  . have hpos_x : 0 < |x.1| + |x.2| := lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hx0)
    have hstrict : |v.1 - u.1| * |x.1| + |v.2 - u.2| * |x.2| < (ε / (2*R'))*(|x.1| + |x.2|):=by
     rcases eL (abs_nonneg x.1) with h10 | h1p
     . have h2p : 0 < |x.2| := by linarith
       rw [<- h10,mul_zero,zero_add,zero_add];exact mul_lt_mul_of_pos_right hv2 h2p
     . have h1a : |v.1 - u.1| * |x.1| < (ε / (2*R')) * |x.1| := mul_lt_mul_of_pos_right hv1 h1p
       have h2a : |v.2 - u.2| * |x.2| <= (ε / (2*R')) * |x.2| :=
        mlR (lL hv2) (abs_nonneg _)
       linarith
    linarith
 obtain ⟨xu,hxuK,hxuEq⟩:=L44 hK hne u
 obtain ⟨xv,hxvK,hxvEq⟩:=L44 hK hne v
 have h1 : L42 K v - L42 K u < ε:=by
  have hle : L42 K v<=dot v xu:=L43 hK v hxuK;have hd:=(abs_lt.mp (hdiff_le xu hxuK)).2;linarith
 have h2 : L42 K u - L42 K v < ε:=by
  have hle : L42 K u<=dot u xv:=L43 hK u hxvK;have hd:=(abs_lt.mp (hdiff_le xv hxvK)).1;linarith
 exact abs_lt.mpr ⟨by linarith,h1⟩
noncomputable def L46 (A : Fin 3 -> SP) (n : Fin 3 -> P2) : ℝ :=
 (|L0 (n 1) (n 2)| * L42 (A 0) (n 0) +
  |L0 (n 2) (n 0)| * L42 (A 1) (n 1) +
  |L0 (n 0) (n 1)| * L42 (A 2) (n 2)) ^ 2 /
 (2 * |L0 (n 1) (n 2)| * |L0 (n 2) (n 0)| * |L0 (n 0) (n 1)|)
lemma hMin_smul {K : SP} (hK : IsC K) (hne : K.Nonempty)
   {s : ℝ} (hs : 0 < s) (u : P2) :
   L42 K (s • u)=s*L42 K u:=by
 obtain ⟨x,hxK,hxEq⟩:=L44 hK hne u
 have hdot : ∀ y : P2,dot (s • u) y=s*dot u y:=fun y => by
   simp only [dot,smF,smS,sEm];ring
 apply le_antisymm
 . calc L42 K (s • u)<=dot (s • u) x:=L43 hK (s • u) hxK
    _ = s*dot u x:=hdot x
    _ = s*L42 K u:=by rw [hxEq]
 . obtain ⟨y,hyK,hyEq⟩:=L44 hK hne (s • u)
   rw [<- hyEq,hdot y];exact mlL (L43 hK u hyK) (lL hs)
lemma hole_test_tilt {A : Fin 3 -> SP}
  (hK : ∀ i,IsC (A i)) (hne : ∀ i,(A i).Nonempty)
  {ns : Fin 3 -> P2}
  (hns_unit : ∀ m,L1 (ns m)=1)
  (hcr0 : L0 (ns 1) (ns 2) ≠ 0) (hcr1 : L0 (ns 2) (ns 0) ≠ 0) (hcr2 : L0 (ns 0) (ns 1) ≠ 0)
  (hcram : |L0 (ns 1) (ns 2)| • ns 0 + |L0 (ns 2) (ns 0)| • ns 1 + |L0 (ns 0) (ns 1)| • ns 2=0)
  (hg_nonneg : 0 <= |L0 (ns 1) (ns 2)| * L42 (A 0) (ns 0) +
      |L0 (ns 2) (ns 0)| * L42 (A 1) (ns 1) + |L0 (ns 0) (ns 1)| * L42 (A 2) (ns 2))
  (hns_max : ∀ n' : Fin 3 -> P2,(∀ m,L1 (n' m)=1) →
      (¬ ∃ x : P2,∀ m,L42 (A m) (n' m) < dot (n' m) x) →
      L46 A n'<=L46 A ns)
  (i j k : Fin 3)
  (hcyc : (i=0 /\ j=1 /\ k=2) \/ (i=1 /\ j=2 /\ k=0) \/ (i=2 /\ j=0 /\ k=1))
  {ε c : ℝ} (hε_lt : |ε| < 1 / 2) (hc_pos : 0 < c)
  (hbound_tilt : ∀ x ∈ A i,c <= |L0 (ns j) (ns k)| * (dot (ns i) x - L42 (A i) (ns i)) +
      ε*(|L0 (ns k) (ns i)| * (dot (ns j) x - L42 (A j) (ns j))))
  (hstrict : (|L0 (ns 1) (ns 2)| * L42 (A 0) (ns 0) + |L0 (ns 2) (ns 0)| * L42 (A 1) (ns 1) +
      |L0 (ns 0) (ns 1)| * L42 (A 2) (ns 2)) ^ 2 /
      (2*(|L0 (ns 1) (ns 2)| * |L0 (ns 2) (ns 0)| * |L0 (ns 0) (ns 1)|)) <
      (|L0 (ns 1) (ns 2)| * L42 (A 0) (ns 0) + |L0 (ns 2) (ns 0)| * L42 (A 1) (ns 1) +
      |L0 (ns 0) (ns 1)| * L42 (A 2) (ns 2)+c) ^ 2 /
      (2*(1 - ε)*(|L0 (ns 1) (ns 2)| * |L0 (ns 2) (ns 0)| * |L0 (ns 0) (ns 1)|))) :
  False:=by
 set l0 : ℝ := |L0 (ns 1) (ns 2)|
 set l1 : ℝ := |L0 (ns 2) (ns 0)|
 set l2 : ℝ := |L0 (ns 0) (ns 1)|
 set c0 : ℝ:=L42 (A 0) (ns 0);set c1 : ℝ:=L42 (A 1) (ns 1);set c2 : ℝ:=L42 (A 2) (ns 2);set g : ℝ:=l0*c0+l1*c1+l2*c2;set J : ℝ:=l0*l1*l2;have hl0 : 0 < l0:=abs_pos.mpr hcr0;have hl1 : 0 < l1:=abs_pos.mpr hcr1;have hl2 : 0 < l2:=abs_pos.mpr hcr2;have hJ : 0 < J:=by positivity
 have hij : i ≠ j:=by rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
 have hki : k ≠ i:=by rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
 set a : Fin 3 -> P2 := ![ns i,ns j,ns k];set B : Fin 3 -> SP := ![A i,A j,A k];set μ0 : ℝ := |L0 (a 1) (a 2)|
 set μ1 : ℝ := |L0 (a 2) (a 0)|
 set μ2 : ℝ := |L0 (a 0) (a 1)|
 have hμ0 : 0 < μ0:=by
  rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact abs_pos.mpr (by assumption)
 have hμ1 : 0 < μ1:=by
  rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact abs_pos.mpr (by assumption)
 have hμ2 : 0 < μ2:=by
  rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact abs_pos.mpr (by assumption)
 have hKB0 : IsC (B 0):=hK i;have hneB0 : (B 0).Nonempty:=hne i;set d0' : ℝ:=L42 (B 0) (a 0);set d1' : ℝ:=L42 (B 1) (a 1);set d2' : ℝ:=L42 (B 2) (a 2);set G' : ℝ:=μ0*d0'+μ1*d1'+μ2*d2';have hG'_eq : G'=g:=by
  rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  . simp only [G',μ0,μ1,μ2,d0',d1',d2',a,B,g,l0,l1,l2,c0,c1,c2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  . simp only [G',μ0,μ1,μ2,d0',d1',d2',a,B,g,l0,l1,l2,c0,c1,c2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
  . simp only [G',μ0,μ1,μ2,d0',d1',d2',a,B,g,l0,l1,l2,c0,c1,c2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
 have hJ'_eq : μ0*μ1*μ2=J:=by
  rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  . simp only [μ0,μ1,μ2,a,J,l0,l1,l2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  . simp only [μ0,μ1,μ2,a,J,l0,l1,l2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
  . simp only [μ0,μ1,μ2,a,J,l0,l1,l2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
 have hcram' : μ0 • a 0+μ1 • a 1+μ2 • a 2=0:=by
  rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  . simp only [μ0,μ1,μ2,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];exact hcram
  . simp only [μ0,μ1,μ2,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];rw [<- hcram];abel
  . simp only [μ0,μ1,μ2,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];rw [<- hcram];abel
 set w : P2:=μ0 • a 0+(ε*μ1) • a 1;have hw_cr1 : L0 w (a 1)=μ0*L0 (a 0) (a 1):=by
  simp only [w,L0,fA,sdA,smF,smS,sEm];ring
 have hw_cr2 : L0 (a 2) w=(1 - ε)*μ0*L0 (a 2) (a 0):=by
  have hcr_rel : μ1*L0 (a 2) (a 1)=-(μ0*L0 (a 2) (a 0)):=by
    have h1:=congr_arg Prod.fst hcram';have h2:=congr_arg Prod.snd hcram';simp only [fA,sdA,smF,smS,sEm,
      Prod.fst_zero,Prod.snd_zero] at h1 h2
    have hcomb : μ1*L0 (a 2) (a 1)+μ0*L0 (a 2) (a 0) =
        (a 2).1*(μ0*(a 0).2+μ1*(a 1).2+μ2*(a 2).2) -
        (a 2).2*(μ0*(a 0).1+μ1*(a 1).1+μ2*(a 2).1):=by
      simp only [L0];ring
    rw [h1,h2] at hcomb;linarith
  have hexp : L0 (a 2) w=μ0*L0 (a 2) (a 0)+ε*(μ1*L0 (a 2) (a 1)):=by
    simp only [w,L0,fA,sdA,smF,smS,sEm];ring
  rw [hexp,hcr_rel];ring
 have h1me : 0 < 1 - ε:=by linarith [(abs_lt.mp hε_lt).2]
 have hw_ne : 0 < L1 w:=by
  by_contra hle;push Not at hle
  have h1 : w.1 ^ 2=0:=by nlinarith [sQ w.1,sQ w.2,show w.1 ^ 2+w.2 ^ 2<=0 from hle]
  have h2 : w.2 ^ 2=0:=by nlinarith [sQ w.1,sQ w.2,show w.1 ^ 2+w.2 ^ 2<=0 from hle]
  have hw0 : w=0:=Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2);have : L0 w (a 1)=0:=by rw [hw0];simp [L0]
  rw [hw_cr1] at this;exact mul_ne_zero (nG hμ0) (abs_pos.mp hμ2) this
 set nw : ℝ:=sqrt (L1 w);have hnw : 0 < nw:=sQp.mpr hw_ne;set n' : Fin 3 -> P2:=Function.update ns i (nw⁻¹ • w);have hn'_unit : ∀ m,L1 (n' m)=1:=by
  intro m
  by_cases hm : m=i
  . subst hm;simp only [n',Function.update_self,L1,smF,smS,sEm]
    have hsq : nw ^ 2=L1 w:=sqS (lL hw_ne);field_simp [nG hnw];rw [hsq];simp [L1]
  . simp only [n',Function.update_of_ne hm];exact hns_unit m
 have hmin_w : μ0*d0'+ε*μ1*d1'+c<=L42 (B 0) w:=by
  obtain ⟨x,hx,hxe⟩:=L44 hKB0 hneB0 w
  rw [<- hxe];have hbx : c<=μ0*(dot (a 0) x - d0')+ε*(μ1*(dot (a 1) x - d1')):=hbound_tilt x hx;have hdot_w : dot w x=μ0*(dot (a 0) x - d0')+ε*(μ1*(dot (a 1) x - d1')) +
      (μ0*d0'+ε*μ1*d1'):=by
    simp only [w,dot,fA,sdA,smF,smS,sEm];ring
  linarith
 have hdot_w_cram : ∀ x : P2,
    1*dot w x+(1 - ε)*μ1*dot (a 1) x+μ2*dot (a 2) x=0:=by
  intro x
  have h1:=congr_arg Prod.fst hcram';have h2:=congr_arg Prod.snd hcram';simp only [fA,sdA,smF,smS,sEm,
    Prod.fst_zero,Prod.snd_zero] at h1 h2
  calc 1*dot w x+(1 - ε)*μ1*dot (a 1) x+μ2*dot (a 2) x
      = (μ0*(a 0).1+μ1*(a 1).1+μ2*(a 2).1)*x.1 +
        (μ0*(a 0).2+μ1*(a 1).2+μ2*(a 2).2)*x.2:=by
        simp only [w,dot,fA,sdA,smF,smS,sEm];ring
    _ = 0*x.1+0*x.2:=by rw [h1,h2]
    _ = 0:=by ring
 have hsum_w : G'+c<=L42 (B 0) w+(1 - ε)*μ1*d1'+μ2*d2':=by
  simp only [G'];linarith
 have hn'_disj : ¬ ∃ x : P2,∀ m,L42 (A m) (n' m) < dot (n' m) x:=by
  rintro ⟨x,hx⟩
  have hxi : L42 (B 0) (nw⁻¹ • w) < dot (nw⁻¹ • w) x:=by
    have:=hx i;simp only [n',Function.update_self] at this;exact this
  have hxw : L42 (B 0) w < dot w x:=by
    rw [hMin_smul hKB0 hneB0 (inv_pos.mpr hnw)] at hxi;have hd : dot (nw⁻¹ • w) x=nw⁻¹*dot w x:=by
      simp only [dot,smF,smS,sEm];ring
    rw [hd] at hxi;exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hnw)).mp hxi
  have hxj : d1' < dot (a 1) x:=by
    have:=hx j;simp only [n',Function.update_of_ne (Ne.symm hij)] at this;exact this
  have hxk : d2' < dot (a 2) x:=by
    have:=hx k;simp only [n',Function.update_of_ne hki] at this;exact this
  have hpos_sum : 0 < 1*dot w x+(1 - ε)*μ1*dot (a 1) x+μ2*dot (a 2) x:=by
    have hG0 : 0<=G':=by rw [hG'_eq];exact hg_nonneg
    have h2 : (1 - ε)*μ1*d1' < (1 - ε)*μ1*dot (a 1) x :=
      mul_lt_mul_of_pos_left hxj (mP h1me hμ1)
    have h3 : μ2*d2' < μ2*dot (a 2) x:=mul_lt_mul_of_pos_left hxk hμ2;linarith
  linarith [hdot_w_cram x]
 have hobj_ns : L46 A ns=g ^ 2 / (2*J):=by
  simp only [L46,g,J,l0,l1,l2,c0,c1,c2];ring
 have hobj_n' : (G'+c) ^ 2 / (2*(1 - ε)*J)<=L46 A n':=by
  have hperm_obj : L46 A n' =
      (|L0 (a 1) (a 2)| * L42 (B 0) (nw⁻¹ • w) +
       |L0 (a 2) (nw⁻¹ • w)| * L42 (B 1) (a 1) +
       |L0 (nw⁻¹ • w) (a 1)| * L42 (B 2) (a 2)) ^ 2 /
      (2 * |L0 (a 1) (a 2)| * |L0 (a 2) (nw⁻¹ • w)| * |L0 (nw⁻¹ • w) (a 1)|):=by
    rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    . simp only [L46,n',a,B,Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    . simp only [L46,n',a,B,Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide),
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
    . simp only [L46,n',a,B,Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
  rw [hperm_obj];have hsc0 : L42 (B 0) (nw⁻¹ • w)=nw⁻¹*L42 (B 0) w :=
    hMin_smul hKB0 hneB0 (inv_pos.mpr hnw) w
  have hsc1 : |L0 (a 2) (nw⁻¹ • w)| = nw⁻¹*((1 - ε)*μ0*μ1):=by
    have : L0 (a 2) (nw⁻¹ • w)=nw⁻¹*L0 (a 2) w:=by simp [L0];ring
    rw [this,hw_cr2,abs_mul,abs_mul,abs_mul,aOp (inv_pos.mpr hnw),
      aOp h1me,aOp hμ0]
  have hsc2 : |L0 (nw⁻¹ • w) (a 1)| = nw⁻¹*(μ0*μ2):=by
    have : L0 (nw⁻¹ • w) (a 1)=nw⁻¹*L0 w (a 1):=by simp [L0];ring
    rw [this,hw_cr1,abs_mul,abs_mul,aOp (inv_pos.mpr hnw),aOp hμ0]
  rw [hsc0,hsc1,hsc2];have hnum_simp :
      (|L0 (a 1) (a 2)| * (nw⁻¹*L42 (B 0) w) +
       nw⁻¹*((1 - ε)*μ0*μ1)*L42 (B 1) (a 1) +
       nw⁻¹*(μ0*μ2)*L42 (B 2) (a 2)) ^ 2 =
      (nw⁻¹*μ0) ^ 2*(L42 (B 0) w+(1 - ε)*μ1*d1'+μ2*d2') ^ 2:=by
    simp only [μ0,d1',d2'];ring
  have hden_simp :
      2 * |L0 (a 1) (a 2)| * (nw⁻¹*((1 - ε)*μ0*μ1))*(nw⁻¹*(μ0*μ2)) =
      (nw⁻¹*μ0) ^ 2*(2*(1 - ε)*J):=by
    rw [<- hJ'_eq];simp only [μ0];ring
  rw [hnum_simp,hden_simp,mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hG0 : 0<=G':=by rw [hG'_eq];exact hg_nonneg
  exact pow_le_pow_left₀ (by linarith) hsum_w 2
 have hmax:=hns_max n' hn'_unit hn'_disj;rw [hG'_eq] at hobj_n';linarith
lemma hole_touch_tilt_pos {B0 : SP} {Ufun Vfun : P2 -> ℝ} {g J G' : ℝ}
   (hKB0 : IsC B0) (hneB0 : B0.Nonempty) (hUcont : Cnt Ufun) (hVcont : Cnt Vfun)
   (hU_nn : ∀ x ∈ B0,0<=Ufun x) (hJ : 0 < J) (hg_nonneg : 0<=g) (hG'_eq : G'=g)
   (hF_comp : IsC {x ∈ B0 | Ufun x=0}) (hF_ne : {x ∈ B0 | Ufun x=0}.Nonempty)
   (hpos_V : ∀ x ∈ {x ∈ B0 | Ufun x=0},0 < Vfun x)
   (htest_tilt : ∀ ε c : ℝ,|ε| < 1 / 2 -> 0 < c →
     (∀ x ∈ B0,c<=Ufun x+ε*Vfun x) →
     g ^ 2 / (2*J) < (G'+c) ^ 2 / (2*(1 - ε)*J) -> False) : False:=by
 obtain ⟨xF,hxF,hxFmin⟩:=hF_comp.exists_isMinOn hF_ne hVcont.continuousOn
 set ymin : ℝ:=Vfun xF;have hymin_pos : 0 < ymin:=hpos_V xF hxF;set K₁ : SP:={x ∈ B0 | Vfun x<=ymin / 2};have hK₁_comp : IsC K₁:=hKB0.inter_right (isClosed_le hVcont cC)
 obtain ⟨xM,hxM,hxMmin⟩:=hKB0.exists_isMinOn hneB0 hVcont.continuousOn
 set M : ℝ:=max (-Vfun xM) 0+1;have hM_pos : 0 < M:=by positivity
 have hV_lb : ∀ x ∈ B0,-M<=Vfun x:=fun x hx => by
   have h1 : Vfun xM<=Vfun x:=hxMmin hx;have h2 : -Vfun xM<=max (-Vfun xM) 0:=le_max_left _ _;linarith
 have hδ_exists : ∃ δ : ℝ,0 < δ /\ ∀ x ∈ K₁,δ<=Ufun x:=by
   by_cases hK₁_ne : K₁.Nonempty
   . obtain ⟨xK,hxK,hxKmin⟩:=hK₁_comp.exists_isMinOn hK₁_ne hUcont.continuousOn
     refine ⟨Ufun xK,?_,fun x hx => hxKmin hx⟩
     rcases eL (hU_nn xK hxK.1) with h0 | hpos
     . exfalso
       have h1 : ymin<=Vfun xK:=hxFmin ⟨hxK.1,h0.symm⟩;have h2 : Vfun xK<=ymin / 2:=hxK.2;linarith
     . exact hpos
   . exact ⟨1,one_pos,fun x hx => absurd ⟨x,hx⟩ hK₁_ne⟩
 obtain ⟨δ,hδ_pos,hδ_lb⟩:=hδ_exists
 set ε : ℝ:=min (1 / 4) (δ / (2*M+ymin));have hε_pos : 0 < ε:=lt_min (by norm_num) (dP hδ_pos (by linarith));have hε_lt : |ε| < 1 / 2:=by rw [aOp hε_pos];exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 set c : ℝ:=ε*(ymin / 2);have hc_pos : 0 < c:=mP hε_pos (by linarith)
 apply htest_tilt ε c hε_lt hc_pos
 . intro x hx
   by_cases hv : Vfun x<=ymin / 2
   . have hU:=hδ_lb x ⟨hx,hv⟩
     have hV:=hV_lb x hx;have hmul : ε*(2*M+ymin)<=δ:=(le_div_iff₀ (by linarith)).mp (min_le_right _ _);have h1 : ε*(-M)<=ε*Vfun x:=mlL hV (lL hε_pos);have h2 : 0<=ε*M:=mN (lL hε_pos) (lL hM_pos);have h3 : 0<=ε*ymin:=mN (lL hε_pos) (lL hymin_pos);change ε*(ymin / 2)<=Ufun x+ε*Vfun x;linarith
   . push Not at hv
     have hU:=hU_nn x hx;have h1 : ε*(ymin / 2)<=ε*Vfun x:=mlL (lL hv) (lL hε_pos);change ε*(ymin / 2)<=Ufun x+ε*Vfun x;linarith
 . rw [hG'_eq]
   have hden1 : 0 < 2*J:=by positivity
   have hden2 : 0 < 2*(1 - ε)*J:=mP (mP two_pos (by linarith [(abs_lt.mp hε_lt).2])) hJ;rw [div_lt_div_iff₀ hden1 hden2];have hsq : g ^ 2 < (g+c) ^ 2:=by nlinarith
   have h1 : g ^ 2*(2*(1 - ε)*J)<=g ^ 2*(2*J) :=
     mlL (by nlinarith) (sQ g)
   nlinarith
lemma hole_touch_tilt_neg {B0 : SP} {Ufun Vfun : P2 -> ℝ} {g J G' : ℝ}
   (hKB0 : IsC B0) (hneB0 : B0.Nonempty) (hUcont : Cnt Ufun) (hVcont : Cnt Vfun)
   (hU_nn : ∀ x ∈ B0,0<=Ufun x) (hJ : 0 < J) (hg_nonneg : 0<=g) (hG'_eq : G'=g)
   (hF_comp : IsC {x ∈ B0 | Ufun x=0}) (hF_ne : {x ∈ B0 | Ufun x=0}.Nonempty)
   (hneg_V : ∀ x ∈ {x ∈ B0 | Ufun x=0},Vfun x < -G')
   (htest_tilt : ∀ ε c : ℝ,|ε| < 1 / 2 -> 0 < c →
     (∀ x ∈ B0,c<=Ufun x+ε*Vfun x) →
     g ^ 2 / (2*J) < (G'+c) ^ 2 / (2*(1 - ε)*J) -> False) : False:=by
 obtain ⟨xF,hxF,hxFmax⟩:=hF_comp.exists_isMaxOn hF_ne hVcont.continuousOn
 set gap : ℝ:=-G' - Vfun xF;have hgap_pos : 0 < gap:=by linarith [hneg_V xF hxF]
 set K₂ : SP:={x ∈ B0 | -G' - gap / 2<=Vfun x};have hK₂_comp : IsC K₂:=hKB0.inter_right (isClosed_le cC hVcont)
 obtain ⟨xM,hxM,hxMmax⟩:=hKB0.exists_isMaxOn hneB0 hVcont.continuousOn
 set M : ℝ:=max (Vfun xM+G') 0+1;have hM_pos : 0 < M:=by positivity
 have hV_ub : ∀ x ∈ B0,Vfun x+G'<=M:=fun x hx => by
   have h1 : Vfun x<=Vfun xM:=hxMmax hx;have h2 : Vfun xM+G'<=max (Vfun xM+G') 0:=le_max_left _ _;linarith
 have hδ_exists : ∃ δ : ℝ,0 < δ /\ ∀ x ∈ K₂,δ<=Ufun x:=by
   by_cases hK₂_ne : K₂.Nonempty
   . obtain ⟨xK,hxK,hxKmin⟩:=hK₂_comp.exists_isMinOn hK₂_ne hUcont.continuousOn
     refine ⟨Ufun xK,?_,fun x hx => hxKmin hx⟩
     rcases eL (hU_nn xK hxK.1) with h0 | hpos
     . exfalso
       have h1 : Vfun xK<=Vfun xF:=hxFmax ⟨hxK.1,h0.symm⟩;have h2 : -G' - gap / 2<=Vfun xK:=hxK.2;linarith
     . exact hpos
   . exact ⟨1,one_pos,fun x hx => absurd ⟨x,hx⟩ hK₂_ne⟩
 obtain ⟨δ,hδ_pos,hδ_lb⟩:=hδ_exists
 set η : ℝ:=min (1 / 4) (δ / (2*M+gap));have hη_pos : 0 < η:=lt_min (by norm_num) (dP hδ_pos (by linarith));have hε_lt : |-η| < 1 / 2:=by rw [abs_neg,aOp hη_pos];exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 set c' : ℝ:=η*(gap / 2);have hc'_pos : 0 < c':=mP hη_pos (by linarith);set c : ℝ:=c'+η*G';have hc_pos : 0 < c:=by
   have hG0 : 0<=G':=by rw [hG'_eq];exact hg_nonneg
   linarith [mN (lL hη_pos) hG0]
 apply htest_tilt (-η) c hε_lt hc_pos
 . intro x hx
   by_cases hv : -G' - gap / 2<=Vfun x
   . have hU:=hδ_lb x ⟨hx,hv⟩
     have hV:=hV_ub x hx;have hmul : η*(2*M+gap)<=δ:=(le_div_iff₀ (by linarith)).mp (min_le_right _ _);have h1 : η*(Vfun x+G')<=η*M:=mlL hV (lL hη_pos);have h2 : 0<=η*M:=mN (lL hη_pos) (lL hM_pos);have h3 : 0<=η*gap:=mN (lL hη_pos) (lL hgap_pos);change η*(gap / 2)+η*G'<=Ufun x + -η*Vfun x;linarith
   . push Not at hv
     have hU:=hU_nn x hx;have h1 : η*(gap / 2)<=η*(-G' - Vfun x):=mlL (by linarith) (lL hη_pos);change η*(gap / 2)+η*G'<=Ufun x + -η*Vfun x;linarith
 . rw [hG'_eq]
   have hden1 : 0 < 2*J:=by positivity
   have hden2 : 0 < 2*(1 - (-η))*J:=mP (mP two_pos (by linarith)) hJ;rw [div_lt_div_iff₀ hden1 hden2];have hG0 : 0<=g:=hg_nonneg;have hsub : (g+(c'+η*g)) ^ 2*(2*J) - g ^ 2*(2*(1 - (-η))*J) =
       2*J*(η*(1+η)*g ^ 2+2*(1+η)*g*c'+c' ^ 2):=by ring
   have hpos_br : 0 < η*(1+η)*g ^ 2+2*(1+η)*g*c'+c' ^ 2:=by positivity
   have hprod : 0 < 2*J*(η*(1+η)*g ^ 2+2*(1+η)*g*c'+c' ^ 2):=mP hden1 hpos_br;have hc_eq : c=c'+η*g:=by simp only [c,hG'_eq]
   rw [hc_eq];linarith
lemma hole_max_touch_edge {A : Fin 3 -> SP}
   (hK : ∀ i,IsC (A i)) (hC : ∀ i,Cvx ℝ (A i))
   (hne : ∀ i,(A i).Nonempty)
   {ns : Fin 3 -> P2}
   (hns_unit : ∀ m,L1 (ns m)=1)
   (hcr0 : L0 (ns 1) (ns 2) ≠ 0) (hcr1 : L0 (ns 2) (ns 0) ≠ 0) (hcr2 : L0 (ns 0) (ns 1) ≠ 0)
   (hcram : |L0 (ns 1) (ns 2)| • ns 0 + |L0 (ns 2) (ns 0)| • ns 1 + |L0 (ns 0) (ns 1)| • ns 2=0)
   (hg_nonneg : 0 <= |L0 (ns 1) (ns 2)| * L42 (A 0) (ns 0) +
      |L0 (ns 2) (ns 0)| * L42 (A 1) (ns 1) + |L0 (ns 0) (ns 1)| * L42 (A 2) (ns 2))
   (hns_max : ∀ n' : Fin 3 -> P2,(∀ m,L1 (n' m)=1) →
      (¬ ∃ x : P2,∀ m,L42 (A m) (n' m) < dot (n' m) x) →
      L46 A n'<=L46 A ns)
   (i j k : Fin 3)
   (hcyc : (i=0 /\ j=1 /\ k=2) \/ (i=1 /\ j=2 /\ k=0) \/ (i=2 /\ j=0 /\ k=1)) :
   ∃ x ∈ A i,dot (ns i) x=L42 (A i) (ns i) /\
     |L0 (ns k) (ns i)| * (dot (ns j) x - L42 (A j) (ns j)) ∈
      Icc (-(|L0 (ns 1) (ns 2)| * L42 (A 0) (ns 0) +
       |L0 (ns 2) (ns 0)| * L42 (A 1) (ns 1) + |L0 (ns 0) (ns 1)| * L42 (A 2) (ns 2))) 0:=by
 set l0 : ℝ := |L0 (ns 1) (ns 2)|
 set l1 : ℝ := |L0 (ns 2) (ns 0)|
 set l2 : ℝ := |L0 (ns 0) (ns 1)|
 set c0 : ℝ:=L42 (A 0) (ns 0);set c1 : ℝ:=L42 (A 1) (ns 1);set c2 : ℝ:=L42 (A 2) (ns 2);set g : ℝ:=l0*c0+l1*c1+l2*c2;set J : ℝ:=l0*l1*l2;have hl0 : 0 < l0:=abs_pos.mpr hcr0;have hl1 : 0 < l1:=abs_pos.mpr hcr1;have hl2 : 0 < l2:=abs_pos.mpr hcr2;have hJ : 0 < J:=by positivity
 have hij : i ≠ j:=by rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
 have hki : k ≠ i:=by rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
 set a : Fin 3 -> P2 := ![ns i,ns j,ns k];set B : Fin 3 -> SP := ![A i,A j,A k];have ha0 : a 0=ns i:=rfl;have ha1 : a 1=ns j:=rfl;have ha2 : a 2=ns k:=rfl;have hB0 : B 0=A i:=rfl;have hB1 : B 1=A j:=rfl;have hB2 : B 2=A k:=rfl;set μ0 : ℝ := |L0 (a 1) (a 2)|
 set μ1 : ℝ := |L0 (a 2) (a 0)|
 set μ2 : ℝ := |L0 (a 0) (a 1)|
 have hμ0 : 0 < μ0:=by
   rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
     exact abs_pos.mpr (by assumption)
 have hμ1 : 0 < μ1:=by
   rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
     exact abs_pos.mpr (by assumption)
 have hμ2 : 0 < μ2:=by
   rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
     exact abs_pos.mpr (by assumption)
 have hKB0 : IsC (B 0):=hK i;have hCB0 : Cvx ℝ (B 0):=hC i;have hneB0 : (B 0).Nonempty:=hne i;set d0' : ℝ:=L42 (B 0) (a 0);set d1' : ℝ:=L42 (B 1) (a 1);set d2' : ℝ:=L42 (B 2) (a 2);set G' : ℝ:=μ0*d0'+μ1*d1'+μ2*d2';have hG'_eq : G'=g:=by
   rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   . simp only [G',μ0,μ1,μ2,d0',d1',d2',a,B,g,l0,l1,l2,c0,c1,c2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
   . simp only [G',μ0,μ1,μ2,d0',d1',d2',a,B,g,l0,l1,l2,c0,c1,c2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
   . simp only [G',μ0,μ1,μ2,d0',d1',d2',a,B,g,l0,l1,l2,c0,c1,c2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
 have hJ'_eq : μ0*μ1*μ2=J:=by
   rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   . simp only [μ0,μ1,μ2,a,J,l0,l1,l2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
   . simp only [μ0,μ1,μ2,a,J,l0,l1,l2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
   . simp only [μ0,μ1,μ2,a,J,l0,l1,l2,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];ring
 have hcram' : μ0 • a 0+μ1 • a 1+μ2 • a 2=0:=by
   rcases hcyc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   . simp only [μ0,μ1,μ2,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
     exact hcram
   . simp only [μ0,μ1,μ2,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
     rw [<- hcram];abel
   . simp only [μ0,μ1,μ2,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
     rw [<- hcram];abel
 set Ufun : (P2) -> ℝ:=fun x => μ0*(dot (a 0) x - d0')
 set Vfun : (P2) -> ℝ:=fun x => μ1*(dot (a 1) x - d1')
 have hU_nn : ∀ x ∈ B 0,0<=Ufun x:=fun x hx =>
   mN (lL hμ0) (sub_nonneg.mpr (L43 hKB0 (a 0) hx))
 by_contra hnot
 push Not at hnot;have hnot' : ∀ x ∈ B 0,dot (a 0) x=d0' -> Vfun x ∉ Icc (-G') 0:=by
   intro x hx hxd
   rw [hG'_eq];exact hnot x hx hxd
 set F : SP:={x ∈ B 0 | dot (a 0) x=d0'};have hF_ne : F.Nonempty:=by
   obtain ⟨x,hx,hxe⟩:=L44 hKB0 hneB0 (a 0)
   exact ⟨x,hx,hxe⟩
 have hF_comp : IsC F:=hKB0.inter_right (isClosed_eq (by unfold dot;fun_prop) cC);have hF_conv : Cvx ℝ F:=hCB0.inter (by
   intro x hx y hy s t _ _ hst
   change dot (a 0) (s • x+t • y)=d0';have hx' : dot (a 0) x=d0':=hx;have hy' : dot (a 0) y=d0':=hy;simp only [dot,fA,sdA,smF,smS,sEm] at hx' hy' ⊢
   calc (a 0).1*(s*x.1+t*y.1)+(a 0).2*(s*x.2+t*y.2)
      = s*((a 0).1*x.1+(a 0).2*x.2)+t*((a 0).1*y.1+(a 0).2*y.2):=by ring
     _ = (s+t)*d0':=by rw [hx',hy'];ring
     _ = d0':=by rw [hst,one_mul])
 have hF_split : (∀ x ∈ F,0 < Vfun x) \/ (∀ x ∈ F,Vfun x < -G'):=by
   by_contra hboth
   push Not at hboth
   obtain ⟨⟨x1,hx1,hv1⟩,⟨x2,hx2,hv2⟩⟩:=hboth
   have hx1_lt : Vfun x1 < -G':=by
     by_contra hge;push Not at hge
     exact hnot' x1 hx1.1 hx1.2 ⟨hge,hv1⟩
   have hx2_gt : 0 < Vfun x2:=by
     by_contra hle;push Not at hle
     exact hnot' x2 hx2.1 hx2.2 ⟨hv2,hle⟩
   set s : ℝ:=(-Vfun x1) / (Vfun x2 - Vfun x1);have hs0 : 0<=s:=dN (by linarith [hG'_eq,hg_nonneg]) (by linarith);have hs1 : s<=1:=(div_le_one (by linarith)).mpr (by linarith);set xm : P2:=(1 - s) • x1+s • x2;have hxmF : xm ∈ F:=hF_conv hx1 hx2 (by linarith) hs0 (by ring);have hVxm : Vfun xm=0:=by
     have hlin : Vfun xm=(1 - s)*Vfun x1+s*Vfun x2:=by
      simp only [Vfun,xm,dot,fA,sdA,smF,smS,sEm];ring
     rw [hlin];simp only [s];field_simp [show Vfun x2 - Vfun x1 ≠ 0 by linarith];ring
   exact hnot' xm hxmF.1 hxmF.2 ⟨by linarith [hG'_eq,hg_nonneg],by linarith⟩
 have htest_tilt : ∀ ε c : ℝ,|ε| < 1 / 2 -> 0 < c →
     (∀ x ∈ B 0,c<=Ufun x+ε*Vfun x) →
     g ^ 2 / (2*J) < (G'+c) ^ 2 / (2*(1 - ε)*J) -> False:=fun ε c hε hc hb hs =>
   hole_test_tilt hK hne hns_unit hcr0 hcr1 hcr2 hcram hg_nonneg hns_max i j k hcyc hε hc hb
     (by rw [hG'_eq] at hs;exact hs)
 have hUcont : Cnt Ufun:=by unfold Ufun dot;fun_prop
 have hVcont : Cnt Vfun:=by unfold Vfun dot;fun_prop
 have hF_eq : F={x ∈ B 0 | Ufun x=0} := by
   ext x
   simp only [F,Ufun,mOp,mul_eq_zero,sub_eq_zero,or_iff_right (nG hμ0)]
 rw [hF_eq] at hF_comp hF_ne hF_split
 rcases hF_split with hpos_V | hneg_V
 . exact hole_touch_tilt_pos hKB0 hneB0 hUcont hVcont hU_nn hJ hg_nonneg hG'_eq hF_comp hF_ne hpos_V htest_tilt
 . exact hole_touch_tilt_neg hKB0 hneB0 hUcont hVcont hU_nn hJ hg_nonneg hG'_eq hF_comp hF_ne hneg_V htest_tilt
lemma L47 {A : Fin 3 -> SP}
   (hK : ∀ i,IsC (A i)) (hC : ∀ i,Cvx ℝ (A i))
   (hU : ∀ i j,i ≠ j -> (interior (A i) ∩ interior (A j)).Nonempty)
   (hdisj : interior (A 0) ∩ interior (A 1) ∩ interior (A 2) = ∅) :
   ∃ (Φ : (P2) -> (P2)) (J g : ℝ),
     0 < J /\ 0<=g /\
     Function.Injective Φ /\
     (∀ S : SP,vol (Φ '' S)=oR J*vol S) /\
     (∀ i,Cvx ℝ (Φ '' A i)) /\
     (∀ i,IsC (Φ '' A i)) /\
     (Φ '' A 0 ⊆ {p | 0<=p.1}) /\
     (Φ '' A 1 ⊆ {p | 0<=p.2}) /\
     (Φ '' A 2 ⊆ {p | p.1+p.2<=-g}) /\
     (∃ y₀ ∈ Icc (-g) 0,(0,y₀) ∈ Φ '' A 0) /\
     (∃ x₁ ∈ Icc (-g) 0,(x₁,0) ∈ Φ '' A 1) /\
     (∃ t₂ ∈ Icc (-g) 0,(t₂,-g - t₂) ∈ Φ '' A 2) /\
     (∃ p ∈ Φ '' A 0 ∩ Φ '' A 1,0 < p.1 /\ 0 < p.2) /\
     (∃ p ∈ Φ '' A 1 ∩ Φ '' A 2,0 < p.2 /\ p.1+p.2 < -g) /\
     (∃ p ∈ Φ '' A 2 ∩ Φ '' A 0,0 < p.1 /\ p.1+p.2 < -g):=by
 have hne : ∀ i,(A i).Nonempty:=fun i => by
   fin_cases i
   . obtain ⟨x,hx⟩:=hU 0 1 (by decide);exact ⟨x,interior_subset hx.1⟩
   . obtain ⟨x,hx⟩:=hU 0 1 (by decide);exact ⟨x,interior_subset hx.2⟩
   . obtain ⟨x,hx⟩:=hU 0 2 (by decide);exact ⟨x,interior_subset hx.2⟩
 set Valid : Set (Fin 3 -> P2) :=
   {n | (∀ i,L1 (n i)=1) /\ ¬ ∃ x : P2,∀ i,L42 (A i) (n i) < dot (n i) x}
 have hValid_ne : Valid.Nonempty:=by
   obtain ⟨n,c,hunit,hle,hnd⟩:=L38 hC hU hdisj
   refine ⟨n,hunit,?_⟩
   rintro ⟨x,hx⟩
   apply hnd;refine ⟨x,fun i => lt_of_le_of_lt ?_ (hx i)⟩
   exact le_csInf ((hne i).image _) (fun _ ⟨y,hyA,hyEq⟩ => hyEq ▸ hle i y hyA)
 have hValid_compact : IsC Valid:=by
   set S1 : SP:={u | L1 u=1};have hS1_comp : IsC S1:=by
     have hcl : IsClosed S1:=isClosed_eq (by unfold L1;fun_prop) cC;have hsub : S1 ⊆ Metric.closedBall (0 : P2) 1:=by
       intro u hu
       rw [Metric.mem_closedBall,Prod.dist_eq,dEq,dEq,
         Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,max_le_iff]
       have hu' : u.1 ^ 2+u.2 ^ 2=1:=hu
       constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sQ u.1,sQ u.2]
     exact (isCompact_closedBall (0 : P2) 1).of_isClosed_subset hcl hsub
   have hPi_comp : IsC {n : Fin 3 -> P2 | ∀ i,L1 (n i)=1} := by
     have heq : {n : Fin 3 -> P2 | ∀ i,L1 (n i)=1} = Set.pi univ (fun _ => S1):=by
       ext n;simp [S1]
     rw [heq];exact isCompact_univ_pi (fun _ => hS1_comp)
   have hopen_compl : IsOpen {n : Fin 3 -> P2 | ∃ x : P2,∀ i,L42 (A i) (n i) < dot (n i) x} := by
     have heq : {n : Fin 3 -> P2 | ∃ x : P2,∀ i,L42 (A i) (n i) < dot (n i) x} =
         ⋃ x : P2,⋂ i : Fin 3,{n : Fin 3 -> P2 | L42 (A i) (n i) < dot (n i) x} := by
       ext n;simp
     rw [heq]
     refine isOpen_iUnion (fun x => isOpen_iInter_of_finite (fun i => ?_))
     exact isOpen_lt ((L45 (hK i) (hne i)).comp (continuous_apply i))
       (by unfold dot;fun_prop)
   have hValid_eq : Valid={n : Fin 3 -> P2 | ∀ i,L1 (n i)=1} ∩
       {n : Fin 3 -> P2 | ∃ x : P2,∀ i,L42 (A i) (n i) < dot (n i) x}ᶜ:=by
     ext n;simp [Valid]
   rw [hValid_eq];exact hPi_comp.inter_right hopen_compl.isClosed_compl
 have hValid_pair : ∀ n ∈ Valid,∀ i j : Fin 3,i ≠ j →
     ∃ x : P2,L42 (A i) (n i) < dot (n i) x /\ L42 (A j) (n j) < dot (n j) x:=by
   intro n hn i j hij
   obtain ⟨x,hxi,hxj⟩:=hU i j hij
   refine ⟨x,?_,?_⟩
   .
     obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hxi
     set δ : ℝ:=r / 2;have hδ : 0 < δ:=by simp only [δ];linarith
     have hδ_lt : δ < r:=by simp only [δ];linarith
     set y : P2:=x - δ • n i;have hyA : y ∈ A i:=interior_subset (hball (by
       rw [Metric.mem_ball,Prod.dist_eq,dEq,dEq];have hu : (n i).1 ^ 2+(n i).2 ^ 2=1:=hn.1 i;have h1 : |(n i).1| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;have h2 : |(n i).2| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;simp only [y,fS,sdS,smF,smS,sEm,
         sub_sub_cancel_left,abs_neg,abs_mul,aOp hδ]
       rw [max_lt_iff];constructor <;> nlinarith))
     have hdot : dot (n i) y=dot (n i) x - δ:=by
       have hu : (n i).1 ^ 2+(n i).2 ^ 2=1:=hn.1 i;simp only [dot,y,fS,sdS,smF,smS,sEm];nlinarith
     have hle : L42 (A i) (n i)<=dot (n i) y:=L43 (hK i) (n i) hyA;linarith
   . obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hxj
     set δ : ℝ:=r / 2;have hδ : 0 < δ:=by simp only [δ];linarith
     have hδ_lt : δ < r:=by simp only [δ];linarith
     set y : P2:=x - δ • n j;have hyA : y ∈ A j:=interior_subset (hball (by
       rw [Metric.mem_ball,Prod.dist_eq,dEq,dEq];have hu : (n j).1 ^ 2+(n j).2 ^ 2=1:=hn.1 j;have h1 : |(n j).1| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;have h2 : |(n j).2| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;simp only [y,fS,sdS,smF,smS,sEm,
         sub_sub_cancel_left,abs_neg,abs_mul,aOp hδ]
       rw [max_lt_iff];constructor <;> nlinarith))
     have hdot : dot (n j) y=dot (n j) x - δ:=by
       have hu : (n j).1 ^ 2+(n j).2 ^ 2=1:=hn.1 j;simp only [dot,y,fS,sdS,smF,smS,sEm];nlinarith
     have hle : L42 (A j) (n j)<=dot (n j) y:=L43 (hK j) (n j) hyA;linarith
 have hobj_cont : ContinuousOn (L46 A) Valid:=by
   intro n hn
   have hcombo:=L41 hn.1 (hValid_pair n hn) hn.2;have hden_ne : 2 * |L0 (n 1) (n 2)| * |L0 (n 2) (n 0)| * |L0 (n 0) (n 1)| ≠ 0:=by
     have h1 : |L0 (n 1) (n 2)| ≠ 0:=abs_ne_zero.mpr hcombo.1;have h2 : |L0 (n 2) (n 0)| ≠ 0:=abs_ne_zero.mpr hcombo.2.1;have h3 : |L0 (n 0) (n 1)| ≠ 0:=abs_ne_zero.mpr hcombo.2.2.1;positivity
   have hc_hMin : ∀ i,Cnt (fun m : Fin 3 -> P2 => L42 (A i) (m i)) :=
     fun i => (L45 (hK i) (hne i)).comp (continuous_apply i)
   have hc_cr : ∀ i j,Cnt (fun m : Fin 3 -> P2 => |L0 (m i) (m j)|) :=
     fun i j => by unfold L0;fun_prop
   have hnum_c : Cnt (fun m : Fin 3 -> P2 =>
       (|L0 (m 1) (m 2)| * L42 (A 0) (m 0) +
        |L0 (m 2) (m 0)| * L42 (A 1) (m 1) +
        |L0 (m 0) (m 1)| * L42 (A 2) (m 2)) ^ 2):=by
     exact (((((hc_cr 1 2).mul (hc_hMin 0)).add ((hc_cr 2 0).mul (hc_hMin 1))).add
       ((hc_cr 0 1).mul (hc_hMin 2))).pow 2)
   have hden_c : Cnt (fun m : Fin 3 -> P2 =>
       2 * |L0 (m 1) (m 2)| * |L0 (m 2) (m 0)| * |L0 (m 0) (m 1)|):=by
     exact (((cC.mul (hc_cr 1 2)).mul (hc_cr 2 0)).mul (hc_cr 0 1))
   exact (hnum_c.continuousAt.div hden_c.continuousAt hden_ne).continuousWithinAt
 obtain ⟨ns,hns_mem,hns_max⟩:=hValid_compact.exists_isMaxOn hValid_ne hobj_cont
 have hcombo:=L41 hns_mem.1 (hValid_pair ns hns_mem) hns_mem.2
 rcases hcombo with ⟨hd0,hd1,hd2,hcram,hg_nonneg⟩
 set l0 : ℝ := |L0 (ns 1) (ns 2)|
 set l1 : ℝ := |L0 (ns 2) (ns 0)|
 set l2 : ℝ := |L0 (ns 0) (ns 1)|
 have hl0 : 0 < l0:=abs_pos.mpr hd0;have hl1 : 0 < l1:=abs_pos.mpr hd1;have hl2 : 0 < l2:=abs_pos.mpr hd2;set c0 : ℝ:=L42 (A 0) (ns 0);set c1 : ℝ:=L42 (A 1) (ns 1);set c2 : ℝ:=L42 (A 2) (ns 2);set g : ℝ:=l0*c0+l1*c1+l2*c2;set J : ℝ:=l0*l1*l2;have hJ : 0 < J:=by positivity
 set Φ : (P2) -> (P2):=fun x =>
   (l0*(dot (ns 0) x - c0),l1*(dot (ns 1) x - c1))
 have hΦ_aff : ∀ x : P2,Φ x =
     ((l0*(ns 0).1)*x.1+(l0*(ns 0).2)*x.2+(-l0*c0),
      (l1*(ns 1).1)*x.1+(l1*(ns 1).2)*x.2+(-l1*c1)):=fun x => by
   ext <;> simp only [Φ,dot] <;> ring
 have hdet_eq : |(l0*(ns 0).1)*(l1*(ns 1).2) - (l0*(ns 0).2)*(l1*(ns 1).1)| = J:=by
   have : (l0*(ns 0).1)*(l1*(ns 1).2) - (l0*(ns 0).2)*(l1*(ns 1).1) =
       l0*l1*L0 (ns 0) (ns 1):=by simp [L0];ring
   rw [this,abs_mul,abs_mul,aOp hl0,aOp hl1]
 have hΦ_vol : ∀ S : SP,vol (Φ '' S)=oR J*vol S:=by
   intro S
   have hfun : Φ=fun x : P2 =>
       ((l0*(ns 0).1)*x.1+(l0*(ns 0).2)*x.2+(-l0*c0),
        (l1*(ns 1).1)*x.1+(l1*(ns 1).2)*x.2+(-l1*c1)):=funext hΦ_aff
   rw [hfun,L9,hdet_eq]
 have hΦ_inj : Function.Injective Φ:=by
   intro x y hxy
   have h1 : dot (ns 0) (x - y)=0:=by
     have:=congr_arg Prod.fst hxy;simp only [Φ,dot,fS,sdS] at this ⊢;nlinarith
   have h2 : dot (ns 1) (x - y)=0:=by
     have:=congr_arg Prod.snd hxy;simp only [Φ,dot,fS,sdS] at this ⊢;nlinarith
   have hcr : L0 (ns 0) (ns 1) ≠ 0:=hd2;have hx1 : (x - y).1=0:=by
     have hmul : L0 (ns 0) (ns 1)*(x - y).1=0:=by
       have : L0 (ns 0) (ns 1)*(x - y).1=(ns 1).2*dot (ns 0) (x - y) - (ns 0).2*dot (ns 1) (x - y):=by
         simp [L0,dot];ring
       rw [this,h1,h2];ring
     exact (mul_eq_zero.mp hmul).resolve_left hcr
   have hx2 : (x - y).2=0:=by
     have hmul : L0 (ns 0) (ns 1)*(x - y).2=0:=by
       have : L0 (ns 0) (ns 1)*(x - y).2=(ns 0).1*dot (ns 1) (x - y) - (ns 1).1*dot (ns 0) (x - y):=by
         simp [L0,dot];ring
       rw [this,h1,h2];ring
     exact (mul_eq_zero.mp hmul).resolve_left hcr
   ext <;> simp only [fS,sdS] at hx1 hx2 <;> linarith
 have hΦ_cont : Cnt Φ:=by unfold Φ dot;fun_prop
 have hΦ_conv : ∀ S : SP,Cvx ℝ S -> Cvx ℝ (Φ '' S):=by
   intro S hS
   have hcomp : Φ '' S =
       (fun q => (-l0*c0,-l1*c1)+q) ''
         (L3 (l0*(ns 0).1) (l0*(ns 0).2) (l1*(ns 1).1) (l1*(ns 1).2) '' S):=by
     ext q;simp only [mem_image,L3,LinearMap.coe_mk,AddHom.coe_mk]
     constructor
     . rintro ⟨p,hp,rfl⟩
       refine ⟨_,⟨p,hp,rfl⟩,?_⟩;ext <;> simp [Φ,dot] <;> ring
     . rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
       refine ⟨p,hp,?_⟩;ext <;> simp [Φ,dot] <;> ring
   rw [hcomp];exact (hS.linear_image _).translate _
 have hΦ_sum : ∀ x : P2,(Φ x).1+(Φ x).2=-g - l2*(dot (ns 2) x - c2):=by
   intro x
   have h1:=congr_arg Prod.fst hcram;have h2:=congr_arg Prod.snd hcram;simp only [fA,sdA,smF,smS,sEm,
     Prod.fst_zero,Prod.snd_zero] at h1 h2
   have hlin : l0*dot (ns 0) x+l1*dot (ns 1) x+l2*dot (ns 2) x=0:=by
     simp only [dot,l0,l1,l2]
     calc |L0 (ns 1) (ns 2)| * ((ns 0).1*x.1+(ns 0).2*x.2) +
          |L0 (ns 2) (ns 0)| * ((ns 1).1*x.1+(ns 1).2*x.2) +
          |L0 (ns 0) (ns 1)| * ((ns 2).1*x.1+(ns 2).2*x.2)
         = (|L0 (ns 1) (ns 2)| * (ns 0).1 + |L0 (ns 2) (ns 0)| * (ns 1).1 + |L0 (ns 0) (ns 1)| * (ns 2).1)*x.1 +
           (|L0 (ns 1) (ns 2)| * (ns 0).2 + |L0 (ns 2) (ns 0)| * (ns 1).2 + |L0 (ns 0) (ns 1)| * (ns 2).2)*x.2:=by ring
       _ = 0:=by rw [h1,h2];ring
   simp only [Φ,g];linarith
 have hsub0 : Φ '' A 0 ⊆ {p | 0<=p.1} := by
   rintro _ ⟨x,hx,rfl⟩
   have:=L43 (hK 0) (ns 0) hx;change 0<=l0*(dot (ns 0) x - c0);nlinarith
 have hsub1 : Φ '' A 1 ⊆ {p | 0<=p.2} := by
   rintro _ ⟨x,hx,rfl⟩
   have:=L43 (hK 1) (ns 1) hx;change 0<=l1*(dot (ns 1) x - c1);nlinarith
 have hsub2 : Φ '' A 2 ⊆ {p | p.1+p.2<=-g} := by
   rintro _ ⟨x,hx,rfl⟩
   have:=L43 (hK 2) (ns 2) hx;change (Φ x).1+(Φ x).2<=-g;rw [hΦ_sum x];nlinarith
 have htouch_gen:=hole_max_touch_edge hK hC hne hns_mem.1 hd0 hd1 hd2 hcram hg_nonneg
   (fun n' hn'u hn'd => hns_max ⟨hn'u,hn'd⟩)
 have htouch0 : ∃ y₀ ∈ Icc (-g) 0,(0,y₀) ∈ Φ '' A 0:=by
   obtain ⟨x,hxA,hx0,hx1⟩:=htouch_gen 0 1 2 (Or.inl ⟨rfl,rfl,rfl⟩)
   refine ⟨l1*(dot (ns 1) x - c1),hx1,⟨x,hxA,?_⟩⟩
   ext
   . simp only [Φ];rw [hx0];ring
   . rfl
 have htouch1 : ∃ x₁ ∈ Icc (-g) 0,(x₁,0) ∈ Φ '' A 1:=by
   obtain ⟨x,hxA,hx0,hx1⟩:=htouch_gen 1 2 0 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
   have hsum:=hΦ_sum x;have hy0 : (Φ x).2=0:=by simp only [Φ];rw [hx0];ring
   refine ⟨(Φ x).1,?_,⟨x,hxA,by ext;rfl;exact hy0⟩⟩
   have hgx : -g<=l2*(dot (ns 2) x - c2) /\ l2*(dot (ns 2) x - c2)<=0:=hx1
   constructor <;> linarith
 have htouch2 : ∃ t₂ ∈ Icc (-g) 0,(t₂,-g - t₂) ∈ Φ '' A 2:=by
   obtain ⟨x,hxA,hx0,hx1⟩:=htouch_gen 2 0 1 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
   have hsum:=hΦ_sum x;have hsum_eq : (Φ x).1+(Φ x).2=-g:=by rw [hsum,hx0];ring
   refine ⟨(Φ x).1,hx1,⟨x,hxA,by ext;rfl;linarith⟩⟩
 have hstrict_pair : ∀ i j : Fin 3,i ≠ j →
     ∃ x ∈ A i ∩ A j,L42 (A i) (ns i) < dot (ns i) x /\ L42 (A j) (ns j) < dot (ns j) x:=by
   intro i j hij
   obtain ⟨x,hxi,hxj⟩:=hU i j hij
   refine ⟨x,⟨interior_subset hxi,interior_subset hxj⟩,?_,?_⟩
   . obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hxi
     set δ : ℝ:=r / 2;have hδ : 0 < δ:=by simp only [δ];linarith
     have hδ_lt : δ < r:=by simp only [δ];linarith
     set y : P2:=x - δ • ns i;have hyA : y ∈ A i:=interior_subset (hball (by
       rw [Metric.mem_ball,Prod.dist_eq,dEq,dEq];have hu : (ns i).1 ^ 2+(ns i).2 ^ 2=1:=hns_mem.1 i;have h1 : |(ns i).1| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;have h2 : |(ns i).2| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;simp only [y,fS,sdS,smF,smS,sEm,
         sub_sub_cancel_left,abs_neg,abs_mul,aOp hδ]
       rw [max_lt_iff];constructor <;> nlinarith))
     have hdot : dot (ns i) y=dot (ns i) x - δ:=by
       have hu : (ns i).1 ^ 2+(ns i).2 ^ 2=1:=hns_mem.1 i;simp only [dot,y,fS,sdS,smF,smS,sEm];nlinarith
     linarith [L43 (hK i) (ns i) hyA]
   . obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hxj
     set δ : ℝ:=r / 2;have hδ : 0 < δ:=by simp only [δ];linarith
     have hδ_lt : δ < r:=by simp only [δ];linarith
     set y : P2:=x - δ • ns j;have hyA : y ∈ A j:=interior_subset (hball (by
       rw [Metric.mem_ball,Prod.dist_eq,dEq,dEq];have hu : (ns j).1 ^ 2+(ns j).2 ^ 2=1:=hns_mem.1 j;have h1 : |(ns j).1| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;have h2 : |(ns j).2| <= 1:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;simp only [y,fS,sdS,smF,smS,sEm,
         sub_sub_cancel_left,abs_neg,abs_mul,aOp hδ]
       rw [max_lt_iff];constructor <;> nlinarith))
     have hdot : dot (ns j) y=dot (ns j) x - δ:=by
       have hu : (ns j).1 ^ 2+(ns j).2 ^ 2=1:=hns_mem.1 j;simp only [dot,y,fS,sdS,smF,smS,sEm];nlinarith
     linarith [L43 (hK j) (ns j) hyA]
 refine ⟨Φ,J,g,hJ,hg_nonneg,hΦ_inj,hΦ_vol,
   fun i => hΦ_conv (A i) (hC i),fun i => (hK i).image hΦ_cont,
   hsub0,hsub1,hsub2,htouch0,htouch1,htouch2,?_,?_,?_⟩
 . obtain ⟨x,⟨hx0,hx1⟩,h0,h1⟩:=hstrict_pair 0 1 (by decide)
   exact ⟨Φ x,⟨⟨x,hx0,rfl⟩,⟨x,hx1,rfl⟩⟩,by simp only [Φ];nlinarith,by simp only [Φ];nlinarith⟩
 . obtain ⟨x,⟨hx1,hx2⟩,h1,h2⟩:=hstrict_pair 1 2 (by decide)
   exact ⟨Φ x,⟨⟨x,hx1,rfl⟩,⟨x,hx2,rfl⟩⟩,by simp only [Φ];nlinarith,by rw [hΦ_sum x];nlinarith⟩
 . obtain ⟨x,⟨hx2,hx0⟩,h2,h0⟩:=hstrict_pair 2 0 (by decide)
   exact ⟨Φ x,⟨⟨x,hx2,rfl⟩,⟨x,hx0,rfl⟩⟩,by simp only [Φ];nlinarith,by rw [hΦ_sum x];nlinarith⟩
lemma L48 {g : ℝ} (hg : 0<=g) {A0 : SP}
  (hK : IsC A0) (hC : Cvx ℝ A0) (_hsub : A0 ⊆ {p | 0<=p.1})
  (htouch : ∃ y₀ ∈ Icc (-g) 0,(0,y₀) ∈ A0)
  (hp1 : ∃ p ∈ A0,0 < p.1 /\ 0 < p.2)
  (hp2 : ∃ p ∈ A0,0 < p.1 /\ p.1+p.2 < -g) :
  ∃ r₁ r₂ : ℝ,0 < r₁ /\ 0 < r₂ /\
   oR (r₁*r₂ / 2)<=vol (A0 \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g})) /\
   (∀ p ∈ A0,(0 < p.2 \/ p.1+p.2 < -g) →
     (g+r₂)*p.1+(r₂ - r₁)*p.2<=r₁*(g+r₂)):=by
 obtain ⟨p1,hp1A,hp1u,hp1v⟩:=hp1
 obtain ⟨p2,hp2A,hp2u,hp2s⟩:=hp2
 set R1 : Set ℝ:={u | 0<=u /\ (u,(0 : ℝ)) ∈ A0};set R2 : Set ℝ:={u | 0<=u /\ (u,-g - u) ∈ A0};have hR1_ne : ∃ u ∈ R1,0 < u:=by
  have hp2v : p2.2 < 0:=by linarith
  set t : ℝ:=p1.2 / (p1.2 - p2.2);have ht0 : 0 < t:=dP hp1v (by linarith);have ht1 : t < 1:=(div_lt_one (by linarith)).mpr (by linarith);set q : P2:=(1 - t) • p1+t • p2;have hqA : q ∈ A0:=hC hp1A hp2A (by linarith) (lL ht0) (by ring);have hqv : q.2=0:=by
   simp only [q,sdA,smS,sEm,t];field_simp [show p1.2 - p2.2 ≠ 0 by linarith];ring
  have hqu : 0 < q.1:=by
   simp only [q,fA,smF,sEm];nlinarith
  exact ⟨q.1,⟨lL hqu,by convert hqA using 1;ext;rfl;exact hqv.symm⟩,hqu⟩
 have hR2_ne : ∃ u ∈ R2,0 < u:=by
  set s1 : ℝ:=p1.1+p1.2+g;set s2 : ℝ:=p2.1+p2.2+g;have hs1 : 0 < s1:=by linarith
  have hs2 : s2 < 0:=by linarith
  set t : ℝ:=s1 / (s1 - s2);have ht0 : 0 < t:=dP hs1 (by linarith);have ht1 : t < 1:=(div_lt_one (by linarith)).mpr (by linarith);set q : P2:=(1 - t) • p1+t • p2;have hqA : q ∈ A0:=hC hp1A hp2A (by linarith) (lL ht0) (by ring);have hqs : q.1+q.2=-g:=by
   have hden : s1 - s2 ≠ 0:=by linarith
   have h1 : q.1+q.2+g=(1 - t)*s1+t*s2:=by
     simp only [q,s1,s2,fA,sdA,smF,smS,sEm];ring
   have h2 : (1 - t)*s1+t*s2=0:=by
     simp only [t];field_simp [hden];ring
   linarith
  have hqu : 0 < q.1:=by
   simp only [q,fA,smF,sEm];nlinarith
  exact ⟨q.1,⟨lL hqu,by convert hqA using 1;ext;rfl;linarith⟩,hqu⟩
 have hR1_comp : IsC R1:=by
  have hpre : R1=(fun u : ℝ => (u,(0 : ℝ))) ⁻¹' (A0 ∩ {p | 0<=p.1}):=by
   ext u;simp only [R1,mem_preimage,mem_inter_iff,mOp];tauto
  have hclosed : IsClosed R1:=by
   rw [hpre];exact (hK.isClosed.inter (isClosed_le cC continuous_fst)).preimage (by fun_prop)
  obtain ⟨M,hM⟩:=hK.isBounded.subset_closedBall (0 : P2)
  have hsub : R1 ⊆ Icc 0 (max M 0):=by
   intro u hu
   have hmem:=hM hu.2;rw [Metric.mem_closedBall,Prod.dist_eq,dEq,dEq,
     Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,max_le_iff] at hmem
   exact ⟨hu.1,lT (lT (le_abs_self u) hmem.1) (le_max_left M 0)⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub
 have hR2_comp : IsC R2:=by
  have hpre : R2=(fun u : ℝ => (u,-g - u)) ⁻¹' (A0 ∩ {p | 0<=p.1}):=by
   ext u;simp only [R2,mem_preimage,mem_inter_iff,mOp];tauto
  have hclosed : IsClosed R2:=by
   rw [hpre];exact (hK.isClosed.inter (isClosed_le cC continuous_fst)).preimage (by fun_prop)
  obtain ⟨M,hM⟩:=hK.isBounded.subset_closedBall (0 : P2)
  have hsub : R2 ⊆ Icc 0 (max M 0):=by
   intro u hu
   have hmem:=hM hu.2;rw [Metric.mem_closedBall,Prod.dist_eq,dEq,dEq,
     Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,max_le_iff] at hmem
   exact ⟨hu.1,lT (lT (le_abs_self u) hmem.1) (le_max_left M 0)⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub
 obtain ⟨u1,hu1R,hu1p⟩:=hR1_ne
 obtain ⟨u2,hu2R,hu2p⟩:=hR2_ne
 obtain ⟨r₁,hr1R,hr1max⟩:=hR1_comp.exists_isMaxOn ⟨u1,hu1R⟩ continuous_id.continuousOn
 obtain ⟨r₂,hr2R,hr2max⟩:=hR2_comp.exists_isMaxOn ⟨u2,hu2R⟩ continuous_id.continuousOn
 have hr1_pos : 0 < r₁:=lt_of_lt_of_le hu1p (hr1max hu1R);have hr2_pos : 0 < r₂:=lt_of_lt_of_le hu2p (hr2max hu2R)
 refine ⟨r₁,r₂,hr1_pos,hr2_pos,?_,?_⟩
 .
  obtain ⟨y₀,⟨hy0a,hy0b⟩,hy0A⟩:=htouch
  set Tri : SP:=convexHull ℝ ({(0,y₀),(r₁,0),(r₂,-g - r₂)} : SP);have hTri_sub_A : Tri ⊆ A0:=convexHull_min (by
   intro p hp;rcases hp with rfl | rfl | rfl
   . exact hy0A
   . exact hr1R.2
   . exact hr2R.2) hC
  have hTri_in_wedge : Tri ⊆ {p | p.2<=0} ∩ {p | -g<=p.1+p.2} := by
   have heq : {p : P2 | p.2<=0} ∩ {p : P2 | -g<=p.1+p.2} =
       {p : P2 | 0*p.1+1*p.2<=0} ∩ {p : P2 | -g<=1*p.1+1*p.2} := by
     ext p;simp only [mem_inter_iff,mOp];constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
   rw [heq]
   apply convexHull_min _ ((L10 0 1 0).inter (L11 1 1 (-g)))
   intro p hp;rcases hp with rfl | rfl | rfl
   . exact ⟨by change 0*0+1*y₀<=0;linarith,by change -g<=1*0+1*y₀;linarith⟩
   . exact ⟨by change 0*r₁+1*0<=0;norm_num,by change -g<=1*r₁+1*0;linarith⟩
   . exact ⟨by change 0*r₂+1*(-g - r₂)<=0;linarith,by change -g<=1*r₂+1*(-g - r₂);linarith⟩
  have hline1 : vol {p : P2 | p.2=0} = 0:=by
   have h : {p : P2 | p.2=0} = (fun p : P2 => (p.2,p.1)) '' {p : P2 | p.1=0} := by
     ext ⟨x,y⟩;simp only [mOp,mem_image,Prod.exists,Prod.mk.injEq]
     exact ⟨fun hy => ⟨0,x,rfl,⟨rfl,hy.symm⟩⟩,by rintro ⟨_,_,rfl,⟨rfl,rfl⟩⟩;rfl⟩
   rw [h,L8,L12]
  have hline2 : vol {p : P2 | p.1+p.2=-g} = 0:=by
   have h : {p : P2 | p.1+p.2=-g} = (L3 1 (-1) 0 1) '' {p : P2 | p.1=-g} := by
     ext ⟨x,y⟩;simp only [mOp,mem_image,L3,LinearMap.coe_mk,AddHom.coe_mk,Prod.exists,Prod.mk.injEq]
     exact ⟨fun hxy => ⟨-g,y,rfl,⟨by linarith,by ring⟩⟩,by rintro ⟨_,_,rfl,⟨rfl,rfl⟩⟩;ring⟩
   rw [h,L5 1 (-1) 0 1,L12,mul_zero]
  have hTri_cover : Tri ⊆ (A0 \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g})) ∪
     ({p | p.2=0} ∪ {p | p.1+p.2=-g}):=by
   intro p hp
   have hA:=hTri_sub_A hp;have hw:=hTri_in_wedge hp;have hv_le : p.2<=0:=by simpa using hw.1
   have hs_ge : -g<=p.1+p.2:=by simpa using hw.2
   by_cases h1 : p.2=0
   . exact Or.inr (Or.inl h1)
   . by_cases h2 : p.1+p.2=-g
     . exact Or.inr (Or.inr h2)
     . left;refine ⟨hA,?_⟩
       rintro (h3 | h3)
       . exact h1 (le_antisymm hv_le h3)
       . exact h2 (le_antisymm h3 hs_ge)
  have hvol_Tri : vol Tri=oR (|L0 ((r₁,0) - (0,y₀)) ((r₂,-g - r₂) - (0,y₀))| / 2) :=
   L15 _ _ _
  have hcr_ge : r₁*r₂ <= |L0 ((r₁,0) - (0,y₀)) ((r₂,-g - r₂) - (0,y₀))| := by
   have hval : L0 ((r₁,0) - (0,y₀)) ((r₂,-g - r₂) - (0,y₀)) =
       -(r₁*r₂+r₁*g+(r₁ - r₂)*y₀):=by simp [L0];ring
   rw [hval,abs_neg];have hge : r₁*r₂<=r₁*r₂+r₁*g+(r₁ - r₂)*y₀:=by
     rcases le_total r₁ r₂ with h | h <;> nlinarith
   exact lT hge (le_abs_self _)
  calc oR (r₁*r₂ / 2)
     <= vol Tri:=by rw [hvol_Tri];exact oRL (by linarith)
   _ <= vol ((A0 \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g})) ∪
         ({p | p.2=0} ∪ {p | p.1+p.2=-g})):=mM hTri_cover
   _ <= vol (A0 \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g})) +
         (vol {p : P2 | p.2=0} + vol {p : P2 | p.1+p.2=-g}) :=
       (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
   _ = vol (A0 \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g})):=by
       rw [hline1,hline2,add_zero,add_zero]
 .
  intro p hpA hside
  by_contra hgt
  push Not at hgt
  rcases hside with hpv | hps
  .
   have hden : 0 < p.2+g+r₂:=by linarith
   set lam : ℝ:=(g+r₂) / (p.2+g+r₂);have hlam0 : 0 < lam:=dP (by linarith) hden;have hlam1 : lam < 1:=(div_lt_one hden).mpr (by linarith);set q : P2:=lam • p+(1 - lam) • (r₂,-g - r₂);have hqA : q ∈ A0:=hC hpA hr2R.2 (lL hlam0) (by linarith) (by ring);have hqv : q.2=0:=by
     simp only [q,sdA,smS,sEm,lam];field_simp [nG hden];ring
   have hqu : r₁ < q.1:=by
     simp only [q,fA,smF,sEm,lam];rw [show (g+r₂) / (p.2+g+r₂)*p.1+(1 - (g+r₂) / (p.2+g+r₂))*r₂ =
         ((g+r₂)*p.1+p.2*r₂) / (p.2+g+r₂) by field_simp [nG hden];ring]
     rw [lt_div_iff₀ hden];linarith
   have hqR1 : q.1 ∈ R1:=⟨by linarith,by convert hqA using 1;ext;rfl;exact hqv.symm⟩;exact not_lt_of_ge (hr1max hqR1) hqu
  .
   have hden : 0 < r₁ - p.1 - p.2:=by linarith
   set lam : ℝ:=(r₁+g) / (r₁ - p.1 - p.2);have hlam0 : 0 < lam:=dP (by linarith) hden;have hlam1 : lam < 1:=(div_lt_one hden).mpr (by linarith);set q : P2:=lam • p+(1 - lam) • (r₁,0);have hqA : q ∈ A0:=hC hpA hr1R.2 (lL hlam0) (by linarith) (by ring);have hqs : q.1+q.2=-g:=by
     simp only [q,fA,sdA,smF,smS,sEm,lam];field_simp [nG hden];ring
   have hqu : r₂ < q.1:=by
     simp only [q,fA,smF,sEm,lam];rw [show (r₁+g) / (r₁ - p.1 - p.2)*p.1+(1 - (r₁+g) / (r₁ - p.1 - p.2))*r₁ =
         (g*p.1 - r₁*p.2 - g*r₁) / (r₁ - p.1 - p.2) by field_simp [nG hden];ring]
     rw [lt_div_iff₀ hden];linarith
   have hqR2 : q.1 ∈ R2:=⟨by linarith,by convert hqA using 1;ext;rfl;linarith⟩;exact not_lt_of_ge (hr2max hqR2) hqu
lemma c0_quad_bound_scaled {g r₁ r₂ r₅ r₆ : ℝ}
   (hg : 0<=g) (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hr5 : 0 < r₅) (hr6 : 0 < r₆)
   {B : SP}
   (hB : B ⊆ {p : P2 | 0<=p.1 /\ 0<=p.2 /\
     (g+r₂)*p.1+(r₂ - r₁)*p.2<=r₁*(g+r₂) /\
     (r₅ - r₆)*p.1+(g+r₅)*p.2<=r₆*(g+r₅)}) :
   (r₁<=r₂ /\ r₆<=r₅ -> vol B<=oR (r₁*r₆)) /\
   (r₂<=r₁ /\ r₆<=r₅ -> vol B<=oR (L32 g r₁ r₂ r₅ r₆)) /\
   (r₁<=r₂ /\ r₅<=r₆ -> vol B<=oR (L32 g r₆ r₅ r₂ r₁)):=by
 set α : ℝ:=(r₆ / r₁)*(r₂ - r₁) / (g+r₂);set β : ℝ:=(r₁ / r₆)*(r₅ - r₆) / (g+r₅);set f : (P2) -> (P2):=fun p => (r₁*p.1,r₆*p.2)
 set R : SP:={q : P2 | 0<=q.1 /\ 0<=q.2 /\ q.1+α*q.2<=1 /\ β*q.1+q.2<=1};have hB_sub : B ⊆ f '' R:=by
   intro p hp
   have h:=hB hp
   refine ⟨(p.1 / r₁,p.2 / r₆),⟨dN h.1 (lL hr1),dN h.2.1 (lL hr6),?_,?_⟩,?_⟩
   . have h1 : p.1 / r₁+α*(p.2 / r₆) =
        ((g+r₂)*p.1+(r₂ - r₁)*p.2) / (r₁*(g+r₂)):=by
       simp only [α];field_simp [nG hr1,nG hr6,show g+r₂ ≠ 0 by linarith]
     rw [h1,div_le_one (mP hr1 (by linarith))];exact h.2.2.1
   . have h2 : β*(p.1 / r₁)+p.2 / r₆ =
        ((r₅ - r₆)*p.1+(g+r₅)*p.2) / (r₆*(g+r₅)):=by
       simp only [β];field_simp [nG hr1,nG hr6,show g+r₅ ≠ 0 by linarith]
     rw [h2,div_le_one (mP hr6 (by linarith))];exact h.2.2.2
   . ext <;> simp only [f] <;> field_simp [nG hr1,nG hr6]
 have hf_vol : vol (f '' R)=oR (r₁*r₆)*vol R:=by
   have heq : f=(L3 r₁ 0 0 r₆):=by ext p <;> simp [f,L3]
   rw [heq,L5 r₁ 0 0 r₆];simp [aOp (mP hr1 hr6)]
 refine ⟨?_,?_,?_⟩
 . rintro ⟨h12,h65⟩
   have hα : 0<=α:=dN (mN (by positivity) (by linarith)) (by linarith);have hβ : 0<=β:=dN (mN (by positivity) (by linarith)) (by linarith)
   calc vol B<=vol (f '' R):=mM hB_sub
     _ = oR (r₁*r₆)*vol R:=hf_vol
     _ <= oR (r₁*r₆)*oR 1:=by gcongr;exact c0_quad_area_le_one hα hβ
     _ = oR (r₁*r₆):=by rw [<- oRm (by positivity),mul_one]
 . rintro ⟨h21,h65⟩
   set a : ℝ:=-α;have ha_eq : a=(r₆ / r₁)*(r₁ - r₂) / (g+r₂):=by simp only [a,α];ring
   have ha : 0<=a:=by rw [ha_eq];exact dN (mN (by positivity) (by linarith)) (by linarith)
   have hβ : 0<=β:=dN (mN (by positivity) (by linarith)) (by linarith);have hReq : R={q : P2 | 0<=q.1 /\ 0<=q.2 /\ q.1<=1+a*q.2 /\ β*q.1+q.2<=1} := by
     ext q;simp only [R,a,mOp];constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> exact ⟨h1,h2,by linarith,h4⟩
   calc vol B<=oR (r₁*r₆)*vol R:=(mM hB_sub).trans (le_of_eq hf_vol)
     _ <= oR (L32 g r₁ r₂ r₅ r₆):=by
        rw [hReq];simp only [L32,<- ha_eq,<- show β=(r₁ / r₆)*(r₅ - r₆) / (g+r₅) from rfl]
        split_ifs with hβ1
        . calc
           oR (r₁*r₆)*vol _ <= oR (r₁*r₆)*oR (1 / (2*β)):=by
            gcongr;exact L25 (by linarith)
           _ = oR (r₁*r₆ / (2*β)):=by
            rw [<- oRm (by positivity)];congr 1;ring
        . push Not at hβ1
          calc
           oR (r₁*r₆)*vol _ <= oR (r₁*r₆)*oR ((2+a - β) / (2*(1+a*β))):=by
            gcongr;exact L26 ha hβ hβ1
           _ = oR (r₁*r₆*((2+a - β) / (2*(1+a*β)))):=by
            rw [<- oRm (by positivity)]
 . rintro ⟨h12,h56⟩
   set a' : ℝ:=-β;have ha'_eq : a'=(r₁ / r₆)*(r₆ - r₅) / (g+r₅):=by simp only [a',β];ring
   have ha' : 0<=a':=by rw [ha'_eq];exact dN (mN (by positivity) (by linarith)) (by linarith)
   have hα : 0<=α:=dN (mN (by positivity) (by linarith)) (by linarith);have hRswap : (fun q : P2 => (q.2,q.1)) '' R =
       {q : P2 | 0<=q.1 /\ 0<=q.2 /\ q.1<=1+a'*q.2 /\ α*q.1+q.2<=1} := by
     ext ⟨x,y⟩;simp only [R,a',mem_image,mOp,Prod.exists,Prod.mk.injEq]
     constructor
     . rintro ⟨u,v,⟨h1,h2,h3,h4⟩,rfl,rfl⟩;exact ⟨h2,h1,by linarith,by linarith⟩
     . rintro ⟨h1,h2,h3,h4⟩;exact ⟨y,x,⟨h2,h1,by linarith,by linarith⟩,rfl,rfl⟩
   have hvolR : vol R=vol {q : P2 | 0<=q.1 /\ 0<=q.2 /\ q.1<=1+a'*q.2 /\ α*q.1+q.2<=1} := by
     rw [<- hRswap,L8]
   calc vol B<=oR (r₁*r₆)*vol R:=(mM hB_sub).trans (le_of_eq hf_vol)
     _ <= oR (L32 g r₆ r₅ r₂ r₁):=by
        rw [hvolR];simp only [L32,<- ha'_eq,<- show α=(r₆ / r₁)*(r₂ - r₁) / (g+r₂) from rfl]
        split_ifs with hα1
        . calc
           oR (r₁*r₆)*vol _ <= oR (r₁*r₆)*oR (1 / (2*α)):=by
            gcongr;exact L25 (by linarith)
           _ = oR (r₆*r₁ / (2*α)):=by
            rw [<- oRm (by positivity)];congr 1;ring
        . push Not at hα1
          calc
           oR (r₁*r₆)*vol _ <= oR (r₁*r₆)*oR ((2+a' - α) / (2*(1+a'*α))):=by
            gcongr;exact L26 ha' hα hα1
           _ = oR (r₆*r₁*((2+a' - α) / (2*(1+a'*α)))):=by
            rw [<- oRm (by positivity)];congr 1;ring
lemma lower_c0 {a b : ℝ} (hb : 0 < b) (hba : b < a) {A : Fin 3 -> SP}
   (hconv : ∀ i,Cvx ℝ (A i))
   (hA : ∀ i,vol (A i)=oR a)
   (hAB : ∀ i j,i ≠ j -> vol (A i ∩ A j)=oR b)
   (hc0 : vol (A 0 ∩ A 1 ∩ A 2)=0) :
   5*b<=2*a:=by
 set K : Fin 3 -> SP:=fun i => closure (A i)
 have hKc : ∀ i,Cvx ℝ (K i):=fun i => (hconv i).closure
 have hKcomp : ∀ i,IsC (K i):=fun i =>
   L21 (hconv i)
     (by rw [hA i];exact oRp.mpr (by linarith))
     (by rw [hA i];exact ofReal_lt_top)
 have hae : ∀ i,(A i : SP) =ᵐ[vol] K i:=fun i => L18 (hconv i)
 have hKA : ∀ i,vol (K i)=oR a:=fun i => by
   rw [<- measure_congr (hae i),hA i]
 have hKAB : ∀ i j,i ≠ j -> vol (K i ∩ K j)=oR b:=fun i j hij => by
   rw [<- measure_congr ((hae i).inter (hae j)),hAB i j hij]
 have hK012 : vol (K 0 ∩ K 1 ∩ K 2)=0:=by
   rw [<- measure_congr (((hae 0).inter (hae 1)).inter (hae 2)),hc0]
 have hU_pair : ∀ i j,i ≠ j -> (interior (K i) ∩ interior (K j)).Nonempty:=by
   intro i j hij
   rw [<- interior_inter];exact L19 ((hKc i).inter (hKc j))
     (by rw [hKAB i j hij];exact oRp.mpr hb)
 have hU_disj : interior (K 0) ∩ interior (K 1) ∩ interior (K 2) = ∅ := by
   by_contra hne
   obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hne
   have hopen : IsOpen (interior (K 0) ∩ interior (K 1) ∩ interior (K 2)) :=
     (isOpen_interior.inter isOpen_interior).inter isOpen_interior
   have hpos : 0 < vol (interior (K 0) ∩ interior (K 1) ∩ interior (K 2)) :=
     hopen.measure_pos vol ⟨x,hx⟩
   have hle : vol (interior (K 0) ∩ interior (K 1) ∩ interior (K 2))<=vol (K 0 ∩ K 1 ∩ K 2) :=
     mM (inter_subset_inter (inter_subset_inter interior_subset interior_subset) interior_subset)
   rw [hK012] at hle;exact not_lt_of_ge hle hpos
 obtain ⟨Φ,J,g,hJ,hg,hΦ_inj,hΦ_vol,hΦ_conv,hΦ_comp,
   hsub0,hsub1,hsub2,htouch0,htouch1,htouch2,hp01,hp12,hp20⟩ :=
   L47 hKcomp hKc hU_pair hU_disj
 set P : Fin 3 -> SP:=fun i => Φ '' K i
 set σ : (P2) -> (P2):=fun p => (p.2,-g - p.1 - p.2)
 have hσ_vol : ∀ S : SP,vol (σ '' S)=vol S:=by
   intro S
   have heq : σ=fun p : P2 => (0*p.1+1*p.2+0,(-1)*p.1+(-1)*p.2+(-g)):=by
     ext p <;> (dsimp [σ];ring)
   rw [heq,L9];norm_num
 have hσ_inj : Function.Injective σ:=by
   intro p q hpq
   simp only [σ,Prod.mk.injEq] at hpq
   ext <;> linarith
 have hσ_conv : ∀ S : SP,Cvx ℝ S -> Cvx ℝ (σ '' S):=by
   intro S hS
   have hcomp : σ '' S=(fun q => (0,-g)+q) '' (L3 0 1 (-1) (-1) '' S):=by
     ext q;simp only [mem_image,σ,L3,LinearMap.coe_mk,AddHom.coe_mk]
     constructor
     . rintro ⟨p,hp,rfl⟩;refine ⟨_,⟨p,hp,rfl⟩,?_⟩;ext <;> (dsimp;ring)
     . rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩;refine ⟨p,hp,?_⟩;ext <;> (dsimp;ring)
   rw [hcomp];exact (hS.linear_image _).translate _
 have hσ_cont : Cnt σ:=by unfold σ;fun_prop
 obtain ⟨r₁,r₂,hr1,hr2,hd0_le,hf0⟩:=L48 hg (hΦ_comp 0) (hΦ_conv 0) hsub0 htouch0
   (by obtain ⟨p,hp,h1,h2⟩:=hp01;exact ⟨p,hp.1,h1,h2⟩)
   (by obtain ⟨p,hp,h1,h2⟩:=hp20;exact ⟨p,hp.2,h1,h2⟩)
 have hσP1_sub : σ '' P 1 ⊆ {p | 0<=p.1} := by rintro _ ⟨p,hp,rfl⟩;exact hsub1 hp
 have hσP1_touch : ∃ y₀ ∈ Icc (-g) 0,(0,y₀) ∈ σ '' P 1:=by
   obtain ⟨x₁,hx1,hx1P⟩:=htouch1
   refine ⟨-g - x₁,⟨by linarith [hx1.1,hx1.2],by linarith [hx1.1,hx1.2]⟩,
     ⟨(x₁,0),hx1P,by ext <;> simp [σ]⟩⟩
 have hσP1_p1 : ∃ p ∈ σ '' P 1,0 < p.1 /\ 0 < p.2:=by
   obtain ⟨p,hp,h1,h2⟩:=hp12;exact ⟨σ p,⟨p,hp.1,rfl⟩,h1,by simp [σ];linarith⟩
 have hσP1_p2 : ∃ p ∈ σ '' P 1,0 < p.1 /\ p.1+p.2 < -g:=by
   obtain ⟨p,hp,h1,h2⟩:=hp01;exact ⟨σ p,⟨p,hp.2,rfl⟩,h2,by simp [σ];linarith⟩
 obtain ⟨r₅,r₆,hr5,hr6,hd1_le,hf1_σ⟩:=L48 hg
   ((hΦ_comp 1).image hσ_cont) (hσ_conv (P 1) (hΦ_conv 1)) hσP1_sub hσP1_touch hσP1_p1 hσP1_p2
 have hσ2P2_sub : σ '' (σ '' P 2) ⊆ {p | 0<=p.1} := by
   rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
   have h2 : p.1+p.2<=-g:=hsub2 hp;change 0<=-g - p.1 - p.2;linarith
 have hσ2P2_touch : ∃ y₀ ∈ Icc (-g) 0,(0,y₀) ∈ σ '' (σ '' P 2):=by
   obtain ⟨t₂,ht2,ht2P⟩:=htouch2
   refine ⟨t₂,ht2,⟨σ (t₂,-g - t₂),⟨(t₂,-g - t₂),ht2P,rfl⟩,by ext <;> simp [σ]⟩⟩
 have hσ2P2_p1 : ∃ p ∈ σ '' (σ '' P 2),0 < p.1 /\ 0 < p.2:=by
   obtain ⟨p,hp,h1,h2⟩:=hp20
   exact ⟨σ (σ p),⟨σ p,⟨p,hp.1,rfl⟩,rfl⟩,by simp [σ];linarith,by simp [σ];linarith⟩
 have hσ2P2_p2 : ∃ p ∈ σ '' (σ '' P 2),0 < p.1 /\ p.1+p.2 < -g:=by
   obtain ⟨p,hp,h1,h2⟩:=hp12
   exact ⟨σ (σ p),⟨σ p,⟨p,hp.2,rfl⟩,rfl⟩,by simp [σ];linarith,by simp [σ];linarith⟩
 obtain ⟨r₃,r₄,hr3,hr4,hd2_le,hf2_σ2⟩:=L48 hg
   (((hΦ_comp 2).image hσ_cont).image hσ_cont)
   (hσ_conv _ (hσ_conv (P 2) (hΦ_conv 2))) hσ2P2_sub hσ2P2_touch hσ2P2_p1 hσ2P2_p2
 set d : ℝ:=a - 2*b;have hexcl:=fun i j k hij hik hjk =>
   L23 hKc hb hba hKA hKAB i j k hij hik hjk
 have hd_nn : 0<=d:=by
   have:=(hexcl 0 1 2 (by decide) (by decide) (by decide)).2;rw [hK012,ENNReal.toReal_zero,add_zero] at this;exact this
 have hvol_D : ∀ i j k : Fin 3,i ≠ j -> i ≠ k -> j ≠ k →
     vol (P i \ (P j ∪ P k))=oR (J*d):=by
   intro i j k hij hik hjk
   have heq : P i \ (P j ∪ P k)=Φ '' (K i \ (K j ∪ K k)):=by
     simp only [P,<- image_union,image_sdiff hΦ_inj]
   rw [heq,hΦ_vol,(hexcl i j k hij hik hjk).1,hK012,ENNReal.toReal_zero,add_zero,
     <- oRm (lL hJ)]
 have hle_r1r2 : r₁*r₂ / 2<=J*d:=by
   have hsubD : P 0 \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g}) ⊆ P 0 \ (P 1 ∪ P 2):=by
     intro p ⟨hp0,hnot⟩
     refine ⟨hp0,fun h => hnot ?_⟩
     rcases h with h1 | h2
     . exact Or.inl (hsub1 h1)
     . exact Or.inr (hsub2 h2)
   have h1:=hd0_le.trans (mM hsubD);rw [hvol_D 0 1 2 (by decide) (by decide) (by decide)] at h1;exact (oRI (mN (lL hJ) hd_nn)).mp h1
 have hle_r5r6 : r₅*r₆ / 2<=J*d:=by
   have hsubD : (σ '' P 1) \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g}) ⊆ σ '' (P 1 \ (P 2 ∪ P 0)):=by
     rintro _ ⟨⟨p,hp1,rfl⟩,hnot⟩
     refine ⟨p,⟨hp1,fun h => hnot ?_⟩,rfl⟩
     rcases h with h2 | h0
     . exact Or.inl (by have h2' : p.1+p.2<=-g:=hsub2 h2;change 0<=-g - p.1 - p.2;linarith)
     . exact Or.inr (by have h0' : 0<=p.1:=hsub0 h0;change p.2+(-g - p.1 - p.2)<=-g;linarith)
   have h1:=hd1_le.trans (mM hsubD);rw [hσ_vol,hvol_D 1 2 0 (by decide) (by decide) (by decide)] at h1;exact (oRI (mN (lL hJ) hd_nn)).mp h1
 have hle_r3r4 : r₃*r₄ / 2<=J*d:=by
   have hsubD : (σ '' (σ '' P 2)) \ ({p | 0<=p.2} ∪ {p | p.1+p.2<=-g}) ⊆
       σ '' (σ '' (P 2 \ (P 0 ∪ P 1))):=by
     rintro _ ⟨⟨_,⟨p,hp2,rfl⟩,rfl⟩,hnot⟩
     refine ⟨σ p,⟨p,⟨hp2,fun h => hnot ?_⟩,rfl⟩,rfl⟩
     rcases h with h0 | h1
     . exact Or.inl (by have h0' : 0<=p.1:=hsub0 h0;change 0<=-g - p.2 - (-g - p.1 - p.2);linarith)
     . exact Or.inr (by have h1' : 0<=p.2:=hsub1 h1;change (-g - p.1 - p.2)+(-g - p.2 - (-g - p.1 - p.2))<=-g;linarith)
   have h1:=hd2_le.trans (mM hsubD);rw [hσ_vol,hσ_vol,hvol_D 2 0 1 (by decide) (by decide) (by decide)] at h1;exact (oRI (mN (lL hJ) hd_nn)).mp h1
 have hvol_B : ∀ i j : Fin 3,i ≠ j -> vol (P i ∩ P j)=oR (J*b):=by
   intro i j hij
   rw [show P i ∩ P j=Φ '' (K i ∩ K j) from (image_inter hΦ_inj).symm,hΦ_vol,
     hKAB i j hij,<- oRm (lL hJ)]
 have hline_u0 : vol {p : P2 | p.1=0} = 0:=L12 0;have hline_v0 : vol {p : P2 | p.2=0} = 0:=by
   have h : {p : P2 | p.2=0} = (fun p : P2 => (p.2,p.1)) '' {p : P2 | p.1=0} := by
     ext ⟨x,y⟩;simp only [mOp,mem_image,Prod.exists,Prod.mk.injEq]
     exact ⟨fun hy => ⟨0,x,rfl,⟨rfl,hy.symm⟩⟩,by rintro ⟨_,_,rfl,⟨rfl,rfl⟩⟩;rfl⟩
   rw [h,L8,L12]
 have hquad_of_pair : ∀ (X Y : SP) (ra rb rc rd : ℝ),
     0 < ra -> 0 < rb -> 0 < rc -> 0 < rd →
     X ⊆ {p | 0<=p.1} -> Y ⊆ {p | 0<=p.2} →
     (∀ p ∈ X,(0 < p.2 \/ p.1+p.2 < -g) -> (g+rb)*p.1+(rb - ra)*p.2<=ra*(g+rb)) →
     (∀ p ∈ Y,(0 < p.1 \/ p.1+p.2 < -g) -> (rc - rd)*p.1+(g+rc)*p.2<=rd*(g+rc)) →
     vol (X ∩ Y)=oR (J*b) →
     (ra<=rb /\ rd<=rc -> J*b<=ra*rd) /\
     (rb<=ra /\ rd<=rc -> J*b<=L32 g ra rb rc rd) /\
     (ra<=rb /\ rc<=rd -> J*b<=L32 g rd rc rb ra):=by
   intro X Y ra rb rc rd hra hrb hrc hrd hXs hYs hXf hYf hvolXY
   set B : SP:=(X ∩ Y) \ ({p | p.1=0} ∪ {p | p.2=0});have hvolB : vol B=oR (J*b):=by
     refine le_antisymm (by rw [<- hvolXY];exact mM sdiff_subset) ?_
     rw [<- hvolXY]
     calc vol (X ∩ Y)
         <= vol (B ∪ ({p | p.1=0} ∪ {p | p.2=0})):=mM (by
          intro p hp;by_cases h : p ∈ {p : P2 | p.1=0} ∪ {p | p.2=0}
          . exact Or.inr h
          . exact Or.inl ⟨hp,h⟩)
       _ <= vol B+(vol {p : P2 | p.1=0} + vol {p : P2 | p.2=0}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
       _ = vol B:=by rw [hline_u0,hline_v0,add_zero,add_zero]
   have hB_sub : B ⊆ {p : P2 | 0<=p.1 /\ 0<=p.2 /\
       (g+rb)*p.1+(rb - ra)*p.2<=ra*(g+rb) /\
       (rc - rd)*p.1+(g+rc)*p.2<=rd*(g+rc)} := by
     intro p ⟨⟨hpX,hpY⟩,hnot⟩
     have hu : 0<=p.1:=hXs hpX;have hv : 0<=p.2:=hYs hpY;have hu_pos : 0 < p.1:=lt_of_le_of_ne hu (fun h => hnot (Or.inl h.symm))
     have hv_pos : 0 < p.2:=lt_of_le_of_ne hv (fun h => hnot (Or.inr h.symm))
     exact ⟨hu,hv,hXf p hpX (Or.inl hv_pos),hYf p hpY (Or.inl hu_pos)⟩
   have hqb:=c0_quad_bound_scaled hg hra hrb hrc hrd hB_sub
   refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
   . have hle:=hqb.1 h;rw [hvolB] at hle
     exact (oRI (by positivity)).mp hle
   . have hle:=hqb.2.1 h;rw [hvolB] at hle
     have hQnn : 0<=L32 g ra rb rc rd:=by
       simp only [L32];split_ifs with hb'
       . exact dN (by positivity) (by linarith)
       . push Not at hb'
         have ha' : 0<=(rd / ra)*(ra - rb) / (g+rb) :=
          dN (mN (by positivity) (by linarith)) (by linarith)
         have hb0 : 0<=(ra / rd)*(rc - rd) / (g+rc) :=
          dN (mN (by positivity) (by linarith)) (by linarith)
         exact mN (by positivity) (dN (by linarith) (by nlinarith))
     exact (oRI hQnn).mp hle
   . have hle:=hqb.2.2 h;rw [hvolB] at hle
     have hQnn : 0<=L32 g rd rc rb ra:=by
       simp only [L32];split_ifs with hb'
       . exact dN (by positivity) (by linarith)
       . push Not at hb'
         have ha' : 0<=(ra / rd)*(rd - rc) / (g+rc) :=
          dN (mN (by positivity) (by linarith)) (by linarith)
         have hb0 : 0<=(rd / ra)*(rb - ra) / (g+rb) :=
          dN (mN (by positivity) (by linarith)) (by linarith)
         exact mN (by positivity) (dN (by linarith) (by nlinarith))
     exact (oRI hQnn).mp hle
 have hf1 : ∀ p ∈ P 1,(0 < p.1 \/ p.1+p.2 < -g) →
     (r₅ - r₆)*p.1+(g+r₅)*p.2<=r₆*(g+r₅):=by
   intro p hp1 hside
   have hq:=hf1_σ (σ p) ⟨p,hp1,rfl⟩ (by
     rcases hside with h | h
     . exact Or.inr (by simp [σ];linarith)
     . exact Or.inl (by simp [σ];linarith))
   simp only [σ] at hq;linarith
 have hf2_on_σ : ∀ p ∈ σ '' P 2,(0 < p.1 \/ p.1+p.2 < -g) →
     (r₃ - r₄)*p.1+(g+r₃)*p.2<=r₄*(g+r₃):=by
   intro p hp2 hside
   have hq:=hf2_σ2 (σ p) ⟨p,hp2,rfl⟩ (by
     rcases hside with h | h
     . exact Or.inr (by simp [σ];linarith)
     . exact Or.inl (by simp [σ];linarith))
   simp only [σ] at hq;linarith
 have hf0_on_σ2 : ∀ p ∈ σ '' (σ '' P 0),(0 < p.1 \/ p.1+p.2 < -g) →
     (r₁ - r₂)*p.1+(g+r₁)*p.2<=r₂*(g+r₁):=by
   rintro _ ⟨_,⟨p,hp0,rfl⟩,rfl⟩ hside
   have hq:=hf0 p hp0 (by
     simp only [σ] at hside
     rcases hside with h | h
     . exact Or.inr (by linarith)
     . exact Or.inl (by linarith))
   simp only [σ];linarith
 have hQ3:=hquad_of_pair (P 0) (P 1) r₁ r₂ r₅ r₆ hr1 hr2 hr5 hr6 hsub0 hsub1 hf0 hf1
   (hvol_B 0 1 (by decide))
 have hQ1:=hquad_of_pair (σ '' P 1) (σ '' P 2) r₅ r₆ r₃ r₄ hr5 hr6 hr3 hr4
   hσP1_sub (by rintro _ ⟨p,hp,rfl⟩;have h2 : p.1+p.2<=-g:=hsub2 hp;change 0<=-g - p.1 - p.2;linarith)
   hf1_σ hf2_on_σ (by rw [<- image_inter hσ_inj,hσ_vol,hvol_B 1 2 (by decide)])
 have hQ2:=hquad_of_pair (σ '' (σ '' P 2)) (σ '' (σ '' P 0)) r₃ r₄ r₁ r₂ hr3 hr4 hr1 hr2
   hσ2P2_sub (by rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩;have h0 : 0<=p.1:=hsub0 hp;change 0<=-g - p.2 - (-g - p.1 - p.2);linarith)
   hf2_σ2 hf0_on_σ2 (by rw [<- image_inter hσ_inj,<- image_inter hσ_inj,hσ_vol,hσ_vol,hvol_B 2 0 (by decide)])
 suffices hJb : J*b<=2*J*d by
   have : b<=2*d:=by nlinarith
   simp only [d] at this;linarith
 have hM_pos : 0 < 2*J*d:=by
   have : 0 < r₁*r₂:=mP hr1 hr2;linarith
 have hcase1 : ∀ ra rb rc rd : ℝ,0 < ra -> 0 < rb -> 0 < rc -> 0 < rd →
     ra<=rb -> rd<=rc -> ra*rb<=2*J*d -> rc*rd<=2*J*d →
     J*b<=ra*rd -> J*b<=2*J*d:=by
   intro ra rb rc rd hra hrb hrc hrd h1 h2 hp1 hp2 hle
   have hsq1 : (ra*rd) ^ 2<=(ra*rb)*(rc*rd):=by
     have hmul : ra*rd<=rb*rc:=mul_le_mul h1 h2 (lL hrd) (lL hrb);have hsq' : (ra*rd)*(ra*rd)<=(ra*rd)*(rb*rc) :=
       mlL hmul (by positivity)
     linarith [show (ra*rd) ^ 2=(ra*rd)*(ra*rd) by ring,
       show (ra*rd)*(rb*rc)=(ra*rb)*(rc*rd) by ring]
   have hsq2 : (ra*rb)*(rc*rd)<=(2*J*d) ^ 2:=by
     rw [sq];exact mul_le_mul hp1 hp2 (by positivity) (lL hM_pos)
   have hsq : (ra*rd) ^ 2<=(2*J*d) ^ 2:=lT hsq1 hsq2;nlinarith [mP hra hrd]
 have hQval_scale : ∀ s ra rb rc rd : ℝ,0 < s →
     L32 (g / s) (ra / s) (rb / s) (rc / s) (rd / s)=L32 g ra rb rc rd / s ^ 2:=by
   intro s ra rb rc rd hs
   have hs0 : s ≠ 0:=nG hs;have ha_eq : (rd / s / (ra / s))*(ra / s - rb / s) / (g / s+rb / s) =
       (rd / ra)*(ra - rb) / (g+rb):=by
     field_simp [hs0]
   have hb_eq : (ra / s / (rd / s))*(rc / s - rd / s) / (g / s+rc / s) =
       (ra / rd)*(rc - rd) / (g+rc):=by
     field_simp [hs0]
   simp only [L32,ha_eq,hb_eq]
   split_ifs <;> field_simp [hs0]
 set s : ℝ:=sqrt (2*J*d);have hs_pos : 0 < s:=sQp.mpr hM_pos;have hs_sq : s ^ 2=2*J*d:=sqS (lL hM_pos)
 by_cases h12 : r₁<=r₂
 . by_cases h65 : r₆<=r₅
   . exact hcase1 r₁ r₂ r₅ r₆ hr1 hr2 hr5 hr6 h12 h65 (by linarith) (by linarith) (hQ3.1 ⟨h12,h65⟩)
   . push Not at h65
     by_cases h43 : r₄<=r₃
     . exact hcase1 r₅ r₆ r₃ r₄ hr5 hr6 hr3 hr4 (lL h65) h43 (by linarith) (by linarith) (hQ1.1 ⟨lL h65,h43⟩)
     . push Not at h43
       have hc2:=L35 (g:=g / s)
         (r₁:=r₆ / s) (r₂:=r₅ / s) (r₅:=r₂ / s) (r₆:=r₁ / s) (r₃:=r₄ / s) (r₄:=r₃ / s)
         (dN hg (lL hs_pos)) (dP hr5 hs_pos) (dP hr1 hs_pos) (dP hr3 hs_pos)
         (div_le_div_of_nonneg_right (lL h65) (lL hs_pos))
         (div_le_div_of_nonneg_right h12 (lL hs_pos))
         (div_le_div_of_nonneg_right (lL h43) (lL hs_pos))
         (by rw [div_mul_div_comm,<- sq,hs_sq,div_le_one hM_pos];linarith)
         (by rw [div_mul_div_comm,<- sq,hs_sq,div_le_one hM_pos];linarith)
         (by rw [div_mul_div_comm,<- sq,hs_sq,div_le_one hM_pos];linarith)
       rw [hQval_scale s r₆ r₅ r₂ r₁ hs_pos,hQval_scale s r₂ r₁ r₄ r₃ hs_pos,
         hQval_scale s r₄ r₃ r₆ r₅ hs_pos,hs_sq] at hc2
       rcases hc2 with h | h | h
       . have h' : L32 g r₆ r₅ r₂ r₁<=2*J*d:=(div_le_one hM_pos).mp h
         exact lT (hQ3.2.2 ⟨h12,lL h65⟩) h'
       . have h' : L32 g r₂ r₁ r₄ r₃<=2*J*d:=(div_le_one hM_pos).mp h
         exact lT (hQ2.2.2 ⟨lL h43,h12⟩) h'
       . have h' : L32 g r₄ r₃ r₆ r₅<=2*J*d:=(div_le_one hM_pos).mp h
         exact lT (hQ1.2.2 ⟨lL h65,lL h43⟩) h'
 . push Not at h12
   by_cases h43 : r₄<=r₃
   . by_cases h65 : r₆<=r₅
     .
       have hc2:=L35 (g:=g / s)
         (r₁:=r₁ / s) (r₂:=r₂ / s) (r₅:=r₅ / s) (r₆:=r₆ / s) (r₃:=r₃ / s) (r₄:=r₄ / s)
         (dN hg (lL hs_pos)) (dP hr2 hs_pos) (dP hr6 hs_pos) (dP hr4 hs_pos)
         (div_le_div_of_nonneg_right (lL h12) (lL hs_pos))
         (div_le_div_of_nonneg_right h65 (lL hs_pos))
         (div_le_div_of_nonneg_right h43 (lL hs_pos))
         (by rw [div_mul_div_comm,<- sq,hs_sq,div_le_one hM_pos];linarith)
         (by rw [div_mul_div_comm,<- sq,hs_sq,div_le_one hM_pos];linarith)
         (by rw [div_mul_div_comm,<- sq,hs_sq,div_le_one hM_pos];linarith)
       rw [hQval_scale s r₁ r₂ r₅ r₆ hs_pos,hQval_scale s r₅ r₆ r₃ r₄ hs_pos,
         hQval_scale s r₃ r₄ r₁ r₂ hs_pos,hs_sq] at hc2
       rcases hc2 with h | h | h
       . have h' : L32 g r₁ r₂ r₅ r₆<=2*J*d:=(div_le_one hM_pos).mp h
         exact lT (hQ3.2.1 ⟨lL h12,h65⟩) h'
       . have h' : L32 g r₅ r₆ r₃ r₄<=2*J*d:=(div_le_one hM_pos).mp h
         exact lT (hQ1.2.1 ⟨h65,h43⟩) h'
       . have h' : L32 g r₃ r₄ r₁ r₂<=2*J*d:=(div_le_one hM_pos).mp h
         exact lT (hQ2.2.1 ⟨h43,lL h12⟩) h'
     . push Not at h65
       exact hcase1 r₅ r₆ r₃ r₄ hr5 hr6 hr3 hr4 (lL h65) h43 (by linarith) (by linarith) (hQ1.1 ⟨lL h65,h43⟩)
   . push Not at h43
     exact hcase1 r₃ r₄ r₁ r₂ hr3 hr4 hr1 hr2 (lL h43) (lL h12) (by linarith) (by linarith) (hQ2.1 ⟨lL h43,lL h12⟩)
lemma L49 {L α β : ℝ} (hL : 0<=L) (hα : 0 < α) (hβ : 0 < β)
  (hsum : α+β < PI) (x₀ : ℝ) :
  vol {p : P2 | p.2<=0 /\ 0<=(p.1 - x₀)*sin α+p.2*cos α /\
    0<=(x₀+L - p.1)*sin β+p.2*cos β} =
    oR (L ^ 2*sin α*sin β / (2*sin (α+β))):=by
 have hsα : 0 < sin α:=sP hα (by linarith);have hsβ : 0 < sin β:=sP hβ (by linarith);have hsab : 0 < sin (α+β):=sP (by linarith) hsum;set A : P2:=(x₀,0);set B : P2:=(x₀+L,0);set h : ℝ:=L*sin α*sin β / sin (α+β);set W : P2:=(x₀+L*cos α*sin β / sin (α+β),-h);have hS_eq : {p : P2 | p.2<=0 /\ 0<=(p.1 - x₀)*sin α+p.2*cos α /\
    0<=(x₀+L - p.1)*sin β+p.2*cos β} =
    convexHull ℝ ({A,B,W} : SP):=by
  apply le_antisymm
  . intro p ⟨hp2,h1,h2⟩
    rcases eL hL with rfl | hLpos
    .
      have hp_eq : p=A:=by
        have hlin : (p.1 - x₀)*sin α+p.2*cos α >= 0:=h1;have hlin2 : (x₀ - p.1)*sin β+p.2*cos β >= 0:=by simpa using h2
        have hcomb : p.2*sin (α+β) >= 0:=by
          rw [sin_add];nlinarith
        have hp2_zero : p.2=0:=le_antisymm hp2 (by nlinarith);have hp1_eq : p.1=x₀:=by
          rw [hp2_zero] at hlin hlin2;nlinarith
        ext <;> simp [A,hp1_eq,hp2_zero]
      rw [hp_eq];exact subset_convexHull _ _ (by simp)
    .
      set t : ℝ:=-p.2 / h;set s : ℝ:=((p.1 - x₀)*sin α+p.2*cos α) / (L*sin α);set u : ℝ:=((x₀+L - p.1)*sin β+p.2*cos β) / (L*sin β);have hh_pos : 0 < h:=dP (mP (mP hLpos hsα) hsβ) hsab;have ht0 : 0<=t:=dN (by linarith) (lL hh_pos);have hs0 : 0<=s:=dN h1 (lL (mP hLpos hsα));have hu0 : 0<=u:=dN h2 (lL (mP hLpos hsβ));have hsum1 : u+s+t=1:=by
        simp only [u,s,t,h];rw [sin_add];field_simp [nG hLpos,nG hsα,nG hsβ,nG hsab];ring
      have hp_eq : p=u • A+s • B+t • W:=by
        ext
        . simp only [A,B,W,u,s,t,h,fA,smF,sEm]
          field_simp [nG hLpos,nG hsα,nG hsβ,nG hsab];rw [sin_add];ring
        . simp only [A,B,W,u,s,t,h,sdA,smS,sEm]
          field_simp [nG hLpos,nG hsα,nG hsβ,nG hsab];ring
      have hA : A ∈ convexHull ℝ ({A,B,W} : SP):=subset_convexHull _ _ (by simp);have hB : B ∈ convexHull ℝ ({A,B,W} : SP):=subset_convexHull _ _ (by simp);have hW : W ∈ convexHull ℝ ({A,B,W} : SP):=subset_convexHull _ _ (by simp);have hconv:=convex_convexHull ℝ ({A,B,W} : SP);rw [hp_eq]
      by_cases hus : u+s=0
      . have hu' : u=0:=by linarith
        have hs' : s=0:=by linarith
        have ht' : t=1:=by linarith
        rw [hu',hs',ht'];simpa using hW
      . have hus_pos : 0 < u+s:=lt_of_le_of_ne (by linarith) (Ne.symm hus)
        have hAB : (u / (u+s)) • A+(s / (u+s)) • B ∈ convexHull ℝ ({A,B,W} : SP) :=
          hconv hA hB (dN hu0 (lL hus_pos)) (dN hs0 (lL hus_pos))
           (by field_simp [hus])
        have hcomb:=hconv hAB hW (lL hus_pos) ht0 (by linarith)
        convert hcomb using 1
        ext <;> simp only [fA,sdA,smF,smS,sEm] <;>
          field_simp [hus]
  . have hconv_lhs : Cvx ℝ {p : P2 | p.2<=0 /\ 0<=(p.1 - x₀)*sin α+p.2*cos α /\
        0<=(x₀+L - p.1)*sin β+p.2*cos β} := by
      have heq : {p : P2 | p.2<=0 /\ 0<=(p.1 - x₀)*sin α+p.2*cos α /\
          0<=(x₀+L - p.1)*sin β+p.2*cos β} =
          {p | 0*p.1+1*p.2<=0} ∩
          {p | x₀*sin α<=sin α*p.1+cos α*p.2} ∩
          {p | -(x₀+L)*sin β<=(-sin β)*p.1+cos β*p.2} := by
        ext p;simp only [mem_inter_iff,mOp]
        constructor
        . rintro ⟨h1,h2,h3⟩;exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
        . rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨by linarith,by linarith,by linarith⟩
      rw [heq];exact ((L10 0 1 0).inter (L11 _ _ _)).inter (L11 _ _ _)
    apply convexHull_min _ hconv_lhs
    intro p hp
    rcases hp with rfl | rfl | rfl
    . refine ⟨le_rfl,by simp [A],by simp [A];exact mN hL (lL hsβ)⟩
    . refine ⟨le_rfl,by simp [B];exact mN hL (lL hsα),by simp [B]⟩
    . refine ⟨by simp only [W,h];exact neg_nonpos.mpr (dN (mN (mN hL (lL hsα)) (lL hsβ)) (lL hsab)),?_,?_⟩
      . simp only [W,h]
        have : (x₀+L*cos α*sin β / sin (α+β) - x₀)*sin α +
           -(L*sin α*sin β / sin (α+β))*cos α=0:=by ring
        linarith
      . simp only [W,h]
        have : (x₀+L - (x₀+L*cos α*sin β / sin (α+β)))*sin β +
           -(L*sin α*sin β / sin (α+β))*cos β=0:=by
          field_simp [nG hsab];rw [sin_add];ring
        linarith
 rw [hS_eq,L15];have hcr : |L0 (B - A) (W - A)| = L*h:=by
  have : L0 (B - A) (W - A)=-(L*h):=by
    simp only [L0,A,B,W,fS,sdS];ring
  rw [this,abs_neg,abs_of_nonneg (mN hL (dN (mN (mN hL (lL hsα)) (lL hsβ)) (lL hsab)))]
 rw [hcr];congr 1;simp only [h];ring
lemma L50 {ℓ φ₁ φ₂ : ℝ} (hℓ : 0 < ℓ)
  (_hφ1a : 0 < φ₁) (hφ1b : φ₁ < PI) (_hφ2a : 0 < φ₂) (hφ2b : φ₂ < PI)
  (hdiv : PI < φ₁+φ₂) :
  vol {p : P2 | 0<=p.2 /\ 0<=p.1*sin φ₁+p.2*cos φ₁ /\
    0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂} =
    oR (ℓ ^ 2*sin φ₁*sin φ₂ / (2*(-sin (φ₁+φ₂)))):=by
 set α : ℝ:=PI - φ₁;set β : ℝ:=PI - φ₂;have hα : 0 < α:=by linarith
 have hβ : 0 < β:=by linarith
 have hsum : α+β < PI:=by linarith
 have hrefl : {p : P2 | 0<=p.2 /\ 0<=p.1*sin φ₁+p.2*cos φ₁ /\
    0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂} =
    L3 1 0 0 (-1) '' {p : P2 | p.2<=0 /\ 0<=(p.1 - 0)*sin α+p.2*cos α /\
      0<=(0+ℓ - p.1)*sin β+p.2*cos β} := by
  ext ⟨x,y⟩
  simp only [mOp,mem_image,L3,LinearMap.coe_mk,AddHom.coe_mk,Prod.exists,Prod.mk.injEq];have hs1 : sin α=sin φ₁:=Real.sin_pi_sub φ₁;have hc1 : cos α=-cos φ₁:=Real.cos_pi_sub φ₁;have hs2 : sin β=sin φ₂:=Real.sin_pi_sub φ₂;have hc2 : cos β=-cos φ₂:=Real.cos_pi_sub φ₂
  constructor
  . rintro ⟨h1,h2,h3⟩
    refine ⟨x,-y,⟨by linarith,?_,?_⟩,by ring,by ring⟩
    . rw [hs1,hc1];linarith
    . rw [hs2,hc2];linarith
  . rintro ⟨u,v,⟨h1,h2,h3⟩,hxu,hyv⟩
    have hx : x=u:=by linarith
    have hy : y=-v:=by linarith
    rw [hx,hy];rw [hs1,hc1] at h2;rw [hs2,hc2] at h3;exact ⟨by linarith,by linarith,by linarith⟩
 rw [hrefl,L5 1 0 0 (-1),L49 (lL hℓ) hα hβ hsum 0];have hs1 : sin α=sin φ₁:=Real.sin_pi_sub φ₁;have hs2 : sin β=sin φ₂:=Real.sin_pi_sub φ₂;have hsab : sin (α+β)=-sin (φ₁+φ₂):=by
  have : α+β=2*PI - (φ₁+φ₂):=by simp only [α,β];ring
  rw [this,Real.sin_two_pi_sub]
 simp only [mul_neg,mul_one,mul_zero,sub_zero,abs_neg,abs_one,ofReal_one,one_mul,
  hs1,hs2,hsab]
lemma L51 (a b c : ℝ) (ha : a ≠ 0) :
  vol {p : P2 | a*p.1+b*p.2=c} = 0:=by
 have h : {p : P2 | a*p.1+b*p.2=c} =
    (fun q : P2 => (1 / a*q.1+(-b / a)*q.2+c / a,0*q.1+1*q.2+0)) ''
     {q : P2 | q.1=0} := by
  ext ⟨x,y⟩;simp only [mOp,mem_image,Prod.exists,Prod.mk.injEq]
  constructor
  . intro hxy;refine ⟨0,y,rfl,?_,by ring⟩;field_simp [ha];linarith
  . rintro ⟨_,y',rfl,hx,hy⟩
    have hy' : y=y':=by linarith
    rw [<- hx,hy'];field_simp [ha];ring
 rw [h,L9,L12,mul_zero]
lemma L52 {ℓ φ₁ φ₂ α β r₁' r₂' : ℝ}
  (hℓ : 0 < ℓ) (hφ1a : 0 < φ₁) (hφ1b : φ₁ < PI)
  (hφ2a : 0 < φ₂) (hφ2b : φ₂ < PI)
  (hα_pos : 0 < α) (hβ_pos : 0 < β) (hsum : α+β < PI)
  (hαlt : α < φ₁) (hr1'_nn : 0<=r₁') (hr2'_nn : 0<=r₂')
  {p₁ : P2}
  (hp1_1 : 0<=p₁.1*sin φ₁+p₁.2*cos φ₁)
  (hp1_2 : 0<=(ℓ - p₁.1)*sin φ₂+p₁.2*cos φ₂)
  (hp1_L2 : 0<=(ℓ+r₂' - p₁.1)*sin β+p₁.2*cos β)
  (hr1'_def : r₁'=-(p₁.1+p₁.2*cos α / sin α)) :
  oR (r₁' ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α))) <=
    vol {p : P2 | (p.2<=0 /\
      0<=(p.1+r₁')*sin α+p.2*cos α /\
      0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
      p.1*sin φ₁+p.2*cos φ₁ < 0 /\
      0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂} := by
 have hsα : 0 < sin α:=sP hα_pos (by linarith);have hsβ : 0 < sin β:=sP hβ_pos (by linarith);have hsφ1 : 0 < sin φ₁:=sP hφ1a hφ1b;have hsφ2 : 0 < sin φ₂:=sP hφ2a hφ2b;have hsab : 0 < sin (α+β):=sP (by linarith) hsum;have hsφ1α : 0 < sin (φ₁ - α):=sP (by linarith) (by linarith);set sA : ℝ:=r₁'*sin φ₁ / sin (φ₁ - α);set Ak : P2:=(-r₁'+sA*cos α,-sA*sin α);set Tri1 : SP:=convexHull ℝ ({(0,0),(-r₁',0),Ak} : SP)
 set s₁ : ℝ:=-p₁.2 / sin α;have hp1_y : p₁.2=-s₁*sin α:=by simp only [s₁];field_simp [nG hsα]
 have hp1_x : p₁.1=-r₁'+s₁*cos α:=by
  rw [hp1_y] at hr1'_def;field_simp [nG hsα] at hr1'_def ⊢;linarith
 have hs1_ge : sA<=s₁:=by
  rw [hp1_x,hp1_y] at hp1_1;have hsin : (-r₁'+s₁*cos α)*sin φ₁+(-s₁*sin α)*cos φ₁ =
      -r₁'*sin φ₁+s₁*sin (φ₁ - α):=by rw [sSb];ring
  rw [hsin] at hp1_1;simp only [sA];rw [div_le_iff₀ hsφ1α];linarith
 have hsA_nn : 0<=sA:=dN (mN hr1'_nn (lL hsφ1)) (lL hsφ1α);have hAk_in_H2 : 0<=(ℓ - Ak.1)*sin φ₂+Ak.2*cos φ₂:=by
  have hval0 : 0<=(ℓ - (-r₁'))*sin φ₂+0*cos φ₂:=by
    simp only [zero_mul,add_zero,sub_neg_eq_add];positivity
  rw [hp1_x,hp1_y] at hp1_2
  rcases eL (lT hsA_nn hs1_ge) with hs1_0 | hs1_pos
  . have hsA0 : sA=0:=le_antisymm (by linarith) hsA_nn
    simp only [Ak,hsA0,zero_mul,add_zero,neg_zero];linarith
  . have hlam0 : 0<=sA / s₁:=dN hsA_nn (lL hs1_pos)
    have hlam1 : 0<=1 - sA / s₁:=by rw [sub_nonneg,div_le_one hs1_pos];exact hs1_ge
    have hlin : (ℓ - Ak.1)*sin φ₂+Ak.2*cos φ₂ =
        (1 - sA / s₁)*((ℓ - (-r₁'))*sin φ₂+0*cos φ₂) +
        (sA / s₁)*((ℓ - (-r₁'+s₁*cos α))*sin φ₂+(-s₁*sin α)*cos φ₂):=by
      simp only [Ak];field_simp [nG hs1_pos];ring
    rw [hlin];exact add_nonneg (mN hlam1 hval0) (mN hlam0 hp1_2)
 have hAk_in_L2 : 0<=(ℓ+r₂' - Ak.1)*sin β+Ak.2*cos β:=by
  rw [hp1_x,hp1_y] at hp1_L2;have hdiff : ((ℓ+r₂' - Ak.1)*sin β+Ak.2*cos β) -
      ((ℓ+r₂' - (-r₁'+s₁*cos α))*sin β+(-s₁*sin α)*cos β) =
      (s₁ - sA)*sin (α+β):=by
    simp only [Ak];rw [sin_add];ring
  have hnn : 0<=(s₁ - sA)*sin (α+β):=mN (by linarith) (lL hsab);linarith
 have hAk_on_L1 : (Ak.1+r₁')*sin α+Ak.2*cos α=0:=by simp only [Ak];ring
 have hAk_on_e1 : Ak.1*sin φ₁+Ak.2*cos φ₁=0:=by
  simp only [Ak];have : (-r₁'+sA*cos α)*sin φ₁+(-sA*sin α)*cos φ₁ =
      -r₁'*sin φ₁+sA*sin (φ₁ - α):=by rw [sSb];ring
  rw [this];simp only [sA];field_simp [nG hsφ1α];ring
 set S_closed : SP:={p : P2 | (p.2<=0 /\
    0<=(p.1+r₁')*sin α+p.2*cos α /\
    0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
    p.1*sin φ₁+p.2*cos φ₁<=0 /\
    0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂}
 have hTri1_sub : Tri1 ⊆ S_closed:=by
  have hconv_rhs : Cvx ℝ S_closed:=by
    have heq : S_closed =
        {p | 0*p.1+1*p.2<=0} ∩
        {p | -(r₁'*sin α)<=sin α*p.1+cos α*p.2} ∩
        {p | -((ℓ+r₂')*sin β)<=(-sin β)*p.1+cos β*p.2} ∩
        {p | sin φ₁*p.1+cos φ₁*p.2<=0} ∩
        {p | -(ℓ*sin φ₂)<=(-sin φ₂)*p.1+cos φ₂*p.2} := by
      ext p;simp only [S_closed,mem_inter_iff,mOp]
      constructor
      . rintro ⟨⟨h1,h2,h3⟩,h4,h5⟩;exact ⟨⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩,by linarith⟩
      . rintro ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩;exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩
    rw [heq];exact ((((L10 0 1 0).inter (L11 _ _ _)).inter (L11 _ _ _)).inter
      (L10 _ _ _)).inter (L11 _ _ _)
  apply convexHull_min _ hconv_rhs
  intro p hp;rcases hp with rfl | rfl | rfl
  . exact ⟨⟨le_rfl,by simp only [zero_add,zero_mul,add_zero];exact mN hr1'_nn (lL hsα),
      by simp only [sub_zero,zero_mul,add_zero];exact mN (by linarith) (lL hsβ)⟩,
      by simp,by simp only [sub_zero,zero_mul,add_zero];exact mN (lL hℓ) (lL hsφ2)⟩
  . exact ⟨⟨le_rfl,by simp,
      by simp only [sub_neg_eq_add,zero_mul,add_zero];exact mN (by linarith) (lL hsβ)⟩,
      by simp only [neg_mul,zero_mul,add_zero,Left.neg_nonpos_iff];exact mN hr1'_nn (lL hsφ1),
      by simp only [sub_neg_eq_add,zero_mul,add_zero];exact mN (by linarith) (lL hsφ2)⟩
  . exact ⟨⟨by simp only [Ak];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsA_nn) (lL hsα),
      by linarith,hAk_in_L2⟩,by linarith,hAk_in_H2⟩
 have hl1 : vol {p : P2 | sin φ₁*p.1+cos φ₁*p.2=0} = 0 :=
  L51 (sin φ₁) (cos φ₁) 0 (nG hsφ1)
 have hl2 : vol {p : P2 | (-sin φ₂)*p.1+cos φ₂*p.2=-(ℓ*sin φ₂)} = 0 :=
  L51 (-sin φ₂) (cos φ₂) (-(ℓ*sin φ₂)) (neg_ne_zero.mpr (nG hsφ2))
 have hTri1_cover : Tri1 ⊆ {p : P2 | (p.2<=0 /\
    0<=(p.1+r₁')*sin α+p.2*cos α /\
    0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
    p.1*sin φ₁+p.2*cos φ₁ < 0 /\
    0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂} ∪
    ({p : P2 | sin φ₁*p.1+cos φ₁*p.2=0} ∪
     {p : P2 | (-sin φ₂)*p.1+cos φ₂*p.2=-(ℓ*sin φ₂)}):=by
  intro p hp
  have hsub:=hTri1_sub hp
  by_cases h1 : p.1*sin φ₁+p.2*cos φ₁=0
  . exact Or.inr (Or.inl (by change sin φ₁*p.1+cos φ₁*p.2=0;linarith))
  . by_cases h2 : (ℓ - p.1)*sin φ₂+p.2*cos φ₂=0
    . exact Or.inr (Or.inr (by change (-sin φ₂)*p.1+cos φ₂*p.2=-(ℓ*sin φ₂);linarith))
    . exact Or.inl ⟨hsub.1,lt_of_le_of_ne hsub.2.1 h1,lt_of_le_of_ne hsub.2.2 (Ne.symm h2)⟩
 have hvol_Tri1 : vol Tri1=oR (r₁' ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α))):=by
  rw [L15];have hcr : |L0 ((-r₁',(0 : ℝ)) - (0,0)) (Ak - (0,0))| = r₁'*sA*sin α:=by
    have : L0 ((-r₁',(0 : ℝ)) - (0,0)) (Ak - (0,0))=r₁'*sA*sin α:=by
      simp only [L0,Ak,fS,sdS];ring
    rw [this,abs_of_nonneg (mN (mN hr1'_nn hsA_nn) (lL hsα))]
  rw [hcr];congr 1;simp only [sA];ring
 calc oR (r₁' ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α)))
    = vol Tri1:=hvol_Tri1.symm
  _ <= vol ({p : P2 | (p.2<=0 /\
        0<=(p.1+r₁')*sin α+p.2*cos α /\
        0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
        p.1*sin φ₁+p.2*cos φ₁ < 0 /\
        0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂} ∪
        ({p : P2 | sin φ₁*p.1+cos φ₁*p.2=0} ∪
         {p : P2 | (-sin φ₂)*p.1+cos φ₂*p.2=-(ℓ*sin φ₂)})) :=
      mM hTri1_cover
  _ <= vol {p : P2 | (p.2<=0 /\
        0<=(p.1+r₁')*sin α+p.2*cos α /\
        0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
        p.1*sin φ₁+p.2*cos φ₁ < 0 /\
        0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂} +
      (vol {p : P2 | sin φ₁*p.1+cos φ₁*p.2=0} +
        vol {p : P2 | (-sin φ₂)*p.1+cos φ₂*p.2=-(ℓ*sin φ₂)}) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
  _ = vol {p : P2 | (p.2<=0 /\
        0<=(p.1+r₁')*sin α+p.2*cos α /\
        0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
        p.1*sin φ₁+p.2*cos φ₁ < 0 /\
        0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂} := by rw [hl1,hl2,add_zero,add_zero]
lemma L53 {ℓ φ₁ φ₂ α β r₁' r₂' : ℝ}
  (hℓ : 0 < ℓ) (hφ1a : 0 < φ₁) (hφ1b : φ₁ < PI)
  (hφ2a : 0 < φ₂) (hφ2b : φ₂ < PI)
  (hα_pos : 0 < α) (hβ_pos : 0 < β) (hsum : α+β < PI)
  (hβlt : β < φ₂) (hr1'_nn : 0<=r₁') (hr2'_nn : 0<=r₂')
  {p₂ : P2}
  (hp2_1 : 0<=p₂.1*sin φ₁+p₂.2*cos φ₁)
  (hp2_2 : 0<=(ℓ - p₂.1)*sin φ₂+p₂.2*cos φ₂)
  (hp2_L1 : 0<=(p₂.1+r₁')*sin α+p₂.2*cos α)
  (hr2'_def : r₂'=p₂.1 - ℓ - p₂.2*cos β / sin β) :
  oR (r₂' ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β))) <=
   vol {p : P2 | (p.2<=0 /\
     0<=(p.1+r₁')*sin α+p.2*cos α /\
     0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
     0 < p.1*sin φ₁+p.2*cos φ₁ /\
     (ℓ - p.1)*sin φ₂+p.2*cos φ₂ < 0} := by
 have href : vol {p : P2 | (p.2<=0 /\
   0<=(p.1+r₁')*sin α+p.2*cos α /\
   0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
   0 < p.1*sin φ₁+p.2*cos φ₁ /\
   (ℓ - p.1)*sin φ₂+p.2*cos φ₂ < 0} =
   vol {p : P2 | (p.2<=0 /\
   0<=(p.1+r₂')*sin β+p.2*cos β /\
   0<=(ℓ+r₁' - p.1)*sin α+p.2*cos α) /\
   p.1*sin φ₂+p.2*cos φ₂ < 0 /\
   0 < (ℓ - p.1)*sin φ₁+p.2*cos φ₁} := by
  have himg : {p : P2 | (p.2<=0 /\
     0<=(p.1+r₁')*sin α+p.2*cos α /\
     0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β) /\
     0 < p.1*sin φ₁+p.2*cos φ₁ /\
     (ℓ - p.1)*sin φ₂+p.2*cos φ₂ < 0} =
     (fun q : P2 => (-1*q.1+0*q.2+ℓ,0*q.1+1*q.2+0)) ''
      {p : P2 | (p.2<=0 /\
      0<=(p.1+r₂')*sin β+p.2*cos β /\
      0<=(ℓ+r₁' - p.1)*sin α+p.2*cos α) /\
      p.1*sin φ₂+p.2*cos φ₂ < 0 /\
      0 < (ℓ - p.1)*sin φ₁+p.2*cos φ₁} := by
   ext ⟨x,y⟩;simp only [mOp,mem_image,Prod.exists,Prod.mk.injEq]
   constructor
   . intro h;refine ⟨ℓ - x,y,?_,by ring,by ring⟩
     refine ⟨⟨h.1.1,by linarith [h.1.2.2],by linarith [h.1.2.1]⟩,by linarith [h.2.2],by linarith [h.2.1]⟩
   . rintro ⟨a,b,hb,hx,hy⟩
     have hx' : x=ℓ - a:=by linarith
     have hy' : y=b:=by linarith
     subst hx' hy'
     refine ⟨⟨hb.1.1,by linarith [hb.1.2.2],by linarith [hb.1.2.1]⟩,by linarith [hb.2.2],by linarith [hb.2.1]⟩
  rw [himg,L9]
  simp
 rw [href];exact L52 hℓ hφ2a hφ2b hφ1a hφ1b hβ_pos hα_pos (by linarith) hβlt hr2'_nn hr1'_nn
  (p₁:=(ℓ - p₂.1,p₂.2)) (by linarith) (by linarith) (by linarith) (by simp only [];linarith)
lemma miracle_cs_alg {ℓ c' φ₁ φ₂ α β r₁' r₂' t₁' t₂' t₁ t₂ : ℝ}
  (hℓ : 0 < ℓ) (hc' : 0 < c')
  (hφ1a : 0 < φ₁) (hφ1b : φ₁ < PI) (hφ2a : 0 < φ₂) (hφ2b : φ₂ < PI)
  (hα_pos : 0 < α) (hαφ : α<=φ₁) (hβ_pos : 0 < β) (hβφ : β<=φ₂) (hsum : α+β < PI)
  (hr1'_nn : 0<=r₁') (hr2'_nn : 0<=r₂') (ht1'_nn : 0<=t₁') (ht2'_nn : 0<=t₂')
  (ht1'_le : t₁'<=t₁) (ht2'_le : t₂'<=t₂)
  (hr1'_eq0 : α=φ₁ -> r₁'=0) (hr2'_eq0 : β=φ₂ -> r₂'=0)
  (ht1'_def : t₁'=if α < φ₁ then r₁' ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α)) else 0)
  (ht2'_def : t₂'=if β < φ₂ then r₂' ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β)) else 0)
  (hc'_upper : PI < φ₁+φ₂ -> c'<=ℓ ^ 2*sin φ₁*sin φ₂ / (2*(-sin (φ₁+φ₂)))) :
  let qtilde : ℝ:=ℓ ^ 2*sin α*sin β / (2*sin (α+β))
  (ℓ+r₁'+r₂') ^ 2*sin α*sin β / (2*sin (α+β)) - (t₁'+t₂') <=
    qtilde+2*sqrt (qtilde*(1+qtilde / c')*(t₁+t₂))+(qtilde / c')*(t₁+t₂):=by
 intro qtilde
 have hsφ1 : 0 < sin φ₁:=sP hφ1a hφ1b;have hsφ2 : 0 < sin φ₂:=sP hφ2a hφ2b;have hsα : 0 < sin α:=sP hα_pos (by linarith);have hsβ : 0 < sin β:=sP hβ_pos (by linarith);have hsab : 0 < sin (α+β):=sP (by linarith) hsum;have hqt_pos : 0 < qtilde:=by simp only [qtilde];positivity
 set K : ℝ:=sin α*sin β / (2*sin (α+β));have hK_pos : 0 < K:=by simp only [K];positivity
 have hqt_eq : qtilde=K*ℓ ^ 2:=by simp only [qtilde,K];ring
 set F : ℝ:=1 - sin α*sin β / sin (α+β) *
    (sin (φ₁+φ₂) / (sin φ₁*sin φ₂))
 have hF_le : F<=1+qtilde / c':=by
  by_cases hdiv : φ₁+φ₂<=PI
  . have hsin_nn : 0<=sin (φ₁+φ₂):=sN (by linarith) hdiv
    have hterm_nn : 0<=sin α*sin β / sin (α+β) *
       (sin (φ₁+φ₂) / (sin φ₁*sin φ₂)):=by positivity
    have hqtc_nn : 0<=qtilde / c':=by positivity
    simp only [F];linarith
  . push Not at hdiv
    have hs_neg : 0 < -sin (φ₁+φ₂):=by
      have hpos : 0 < sin (φ₁+φ₂ - PI) :=
       sP (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos;linarith
    have hc'_le_Tin : c'<=ℓ ^ 2*sin φ₁*sin φ₂ / (2*(-sin (φ₁+φ₂))):=hc'_upper hdiv;have hF_eq : F - 1=qtilde / (ℓ ^ 2*sin φ₁*sin φ₂ / (2*(-sin (φ₁+φ₂)))):=by
      simp only [F,qtilde];field_simp [nG hℓ,nG hsab,nG hsφ1,nG hsφ2,nG hs_neg];ring
    have hdiv_le : qtilde / (ℓ ^ 2*sin φ₁*sin φ₂ / (2*(-sin (φ₁+φ₂))))<=qtilde / c' :=
      div_le_div_of_nonneg_left (lL hqt_pos) hc' hc'_le_Tin
    linarith
 have hCS : K*(r₁'+r₂') ^ 2<=F*(t₁'+t₂'):=by
  set w₁ : ℝ:=sin β*sin (φ₁ - α) / (sin (α+β)*sin φ₁);set w₂ : ℝ:=sin α*sin (φ₂ - β) / (sin (α+β)*sin φ₂);have hw1_nn : 0<=w₁:=by
    have : 0<=sin (φ₁ - α):=sN (by linarith) (by linarith);simp only [w₁];positivity
  have hw2_nn : 0<=w₂:=by
    have : 0<=sin (φ₂ - β):=sN (by linarith) (by linarith);simp only [w₂];positivity
  have hw_sum : w₁+w₂=F:=by
    simp only [w₁,w₂,F];field_simp [nG hsab,nG hsφ1,nG hsφ2];rw [sSb,sSb,sin_add,sin_add];ring
  have hKr1 : K*r₁' ^ 2=w₁*t₁':=by
    by_cases hαlt : α < φ₁
    . have hs : 0 < sin (φ₁ - α):=sP (by linarith) (by linarith)
      rw [ht1'_def,if_pos hαlt];simp only [K,w₁];field_simp [nG hsab,nG hsφ1,nG hs]
    . have heq : α=φ₁:=le_antisymm hαφ (not_lt.mp hαlt)
      rw [ht1'_def,if_neg hαlt,hr1'_eq0 heq];simp
  have hKr2 : K*r₂' ^ 2=w₂*t₂':=by
    by_cases hβlt : β < φ₂
    . have hs : 0 < sin (φ₂ - β):=sP (by linarith) (by linarith)
      rw [ht2'_def,if_pos hβlt];simp only [K,w₂];field_simp [nG hsab,nG hsφ2,nG hs]
    . have heq : β=φ₂:=le_antisymm hβφ (not_lt.mp hβlt)
      rw [ht2'_def,if_neg hβlt,hr2'_eq0 heq];simp
  have h1 : (sqrt (w₁*t₁')+sqrt (w₂*t₂')) ^ 2<=(w₁+w₂)*(t₁'+t₂'):=by
    have hsq : 0<=(sqrt (w₁*t₂') - sqrt (w₂*t₁')) ^ 2:=sQ _;have ha : (sqrt (w₁*t₁')) ^ 2=w₁*t₁':=sqS (mN hw1_nn ht1'_nn);have hb : (sqrt (w₂*t₂')) ^ 2=w₂*t₂':=sqS (mN hw2_nn ht2'_nn);have hc : (sqrt (w₁*t₂')) ^ 2=w₁*t₂':=sqS (mN hw1_nn ht2'_nn);have hd : (sqrt (w₂*t₁')) ^ 2=w₂*t₁':=sqS (mN hw2_nn ht1'_nn);have hprod : sqrt (w₁*t₁')*sqrt (w₂*t₂') =
       sqrt (w₁*t₂')*sqrt (w₂*t₁'):=by
      rw [<- sqrt_mul (mN hw1_nn ht1'_nn),<- sqrt_mul (mN hw1_nn ht2'_nn)];congr 1;ring
    nlinarith
  have hL1 : sqrt (w₁*t₁')=sqrt K*r₁':=by
    rw [<- hKr1,sqrt_mul (lL hK_pos),sqrt_sq hr1'_nn]
  have hL2 : sqrt (w₂*t₂')=sqrt K*r₂':=by
    rw [<- hKr2,sqrt_mul (lL hK_pos),sqrt_sq hr2'_nn]
  rw [hL1,hL2,hw_sum] at h1;have hKsq : (sqrt K*r₁'+sqrt K*r₂') ^ 2=K*(r₁'+r₂') ^ 2:=by
    rw [<- mul_add,mul_pow,sqS (lL hK_pos)]
  linarith
 have hKeq : (ℓ+r₁'+r₂') ^ 2*sin α*sin β / (2*sin (α+β))=K*(ℓ+r₁'+r₂') ^ 2:=by
  simp only [K];ring
 rw [hKeq];have hexp : K*(ℓ+r₁'+r₂') ^ 2 =
    qtilde+2*(sqrt qtilde*(sqrt K*(r₁'+r₂')))+K*(r₁'+r₂') ^ 2:=by
  have hsq : sqrt qtilde*sqrt K=K*ℓ:=by
    rw [hqt_eq,sqrt_mul (lL hK_pos),sqrt_sq (lL hℓ)]
    calc sqrt K*ℓ*sqrt K=(sqrt K*sqrt K)*ℓ:=by ring
      _ = K*ℓ:=by rw [Real.mul_self_sqrt (lL hK_pos)]
  have h1 : sqrt qtilde*(sqrt K*(r₁'+r₂'))=(K*ℓ)*(r₁'+r₂'):=by
    rw [<- mul_assoc,hsq]
  rw [h1,hqt_eq];ring
 have hmid : sqrt K*(r₁'+r₂')<=sqrt ((1+qtilde / c')*(t₁+t₂)):=by
  have hsq1 : (sqrt K*(r₁'+r₂')) ^ 2<=(1+qtilde / c')*(t₁+t₂):=by
    rw [mul_pow,sqS (lL hK_pos)];have h1 : F*(t₁'+t₂')<=(1+qtilde / c')*(t₁'+t₂') :=
      mlR hF_le (by linarith)
    have h2 : (1+qtilde / c')*(t₁'+t₂')<=(1+qtilde / c')*(t₁+t₂) :=
      mlL (by linarith) (by positivity)
    linarith
  exact Real.le_sqrt_of_sq_le hsq1
 have hmid2 : sqrt qtilde*(sqrt K*(r₁'+r₂')) <=
    sqrt (qtilde*(1+qtilde / c')*(t₁+t₂)):=by
  have h1:=mlL hmid (sQn qtilde);rw [<- sqrt_mul (lL hqt_pos)] at h1;exact h1.trans (le_of_eq (congrArg sqrt (by ring)))
 have htail : K*(r₁'+r₂') ^ 2 - (t₁'+t₂')<=(qtilde / c')*(t₁+t₂):=by
  have h1 : F*(t₁'+t₂') - (t₁'+t₂')=(F - 1)*(t₁'+t₂'):=by ring
  have h2 : (F - 1)*(t₁'+t₂')<=(qtilde / c')*(t₁'+t₂') :=
    mlR (by linarith) (by linarith)
  have h3 : (qtilde / c')*(t₁'+t₂')<=(qtilde / c')*(t₁+t₂) :=
    mlL (by linarith) (by positivity)
  linarith
 linarith
lemma miracle_edge_lemma {ℓ c' φ₁ φ₂ α β r₁ r₂ t₁ t₂ : ℝ}
   (hℓ : 0 < ℓ) (hc' : 0 < c')
   (hφ1a : 0 < φ₁) (hφ1b : φ₁ < PI)
   (hφ2a : 0 < φ₂) (hφ2b : φ₂ < PI)
   (hα0 : 0<=α) (hαφ : α<=φ₁)
   (hβ0 : 0<=β) (hβφ : β<=φ₂)
   (hsum : α+β < PI)
   (hr1 : 0<=r₁) (hr2 : 0<=r₂) (ht1 : 0<=t₁) (ht2 : 0<=t₂)
   (ht1_ge : α < φ₁ -> 0 < α -> r₁ ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α))<=t₁)
   (ht2_ge : β < φ₂ -> 0 < β -> r₂ ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β))<=t₂)
   {C' : SP} (hC'_vol : vol C'=oR c')
   (hC'_sub : C' ⊆ {p : P2 | 0<=p.2 /\ 0<=p.1*sin φ₁+p.2*cos φ₁ /\
     0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂}) :
   let qtilde : ℝ:=ℓ ^ 2*sin α*sin β / (2*sin (α+β))
   vol {p : P2 | p.2<=0 /\
      0<=p.1*sin φ₁+p.2*cos φ₁ /\
      0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂ /\
      0<=(p.1+r₁)*sin α+p.2*cos α /\
      0<=(ℓ+r₂ - p.1)*sin β+p.2*cos β} <=
     oR (qtilde +
      2*sqrt (qtilde*(1+qtilde / c')*(t₁+t₂)) +
      (qtilde / c')*(t₁+t₂)):=by
 intro qtilde
 set Q : SP:={p : P2 | p.2<=0 /\
     0<=p.1*sin φ₁+p.2*cos φ₁ /\
     0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂ /\
     0<=(p.1+r₁)*sin α+p.2*cos α /\
     0<=(ℓ+r₂ - p.1)*sin β+p.2*cos β}
 have hsφ1 : 0 < sin φ₁:=sP hφ1a hφ1b;have hsφ2 : 0 < sin φ₂:=sP hφ2a hφ2b;have hhline : vol {p : P2 | p.2=0} = 0:=by
   have h : {p : P2 | p.2=0} = (fun p : P2 => (p.2,p.1)) '' {p : P2 | p.1=0} := by
     ext ⟨x,y⟩;simp only [mOp,mem_image,Prod.exists,Prod.mk.injEq]
     exact ⟨fun hy => ⟨0,x,rfl,⟨rfl,hy.symm⟩⟩,by rintro ⟨_,_,rfl,⟨rfl,rfl⟩⟩;rfl⟩
   rw [h,L8,L12]
 rcases eL hα0 with rfl | hα_pos
 . have hQ0 : Q ⊆ {p : P2 | p.2=0} := by
     intro p ⟨h1,_,_,h4,_⟩
     simp only [sin_zero,mul_zero,zero_add,cos_zero,mul_one] at h4;exact le_antisymm h1 h4
   rw [measure_mono_null hQ0 hhline];exact bot_le
 rcases eL hβ0 with rfl | hβ_pos
 . have hQ0 : Q ⊆ {p : P2 | p.2=0} := by
     intro p ⟨h1,_,_,_,h5⟩
     simp only [sin_zero,mul_zero,zero_add,cos_zero,mul_one] at h5;exact le_antisymm h1 h5
   rw [measure_mono_null hQ0 hhline];exact bot_le
 have hsα : 0 < sin α:=sP hα_pos (by linarith);have hsβ : 0 < sin β:=sP hβ_pos (by linarith);have hsab : 0 < sin (α+β):=sP (by linarith) hsum;have hqt_pos : 0 < qtilde:=by simp only [qtilde];positivity
 set Qhat0 : SP:={p : P2 | p.2<=0 /\
     0<=(p.1+r₁)*sin α+p.2*cos α /\
     0<=(ℓ+r₂ - p.1)*sin β+p.2*cos β}
 have hQ_sub0 : Q ⊆ Qhat0:=fun p h => ⟨h.1,h.2.2.2.1,h.2.2.2.2⟩
 have hQ_closed : IsClosed Q:=by
   have hc1 : IsClosed {p : P2 | p.2<=0} := isClosed_le continuous_snd cC;have hc2 : IsClosed {p : P2 | 0<=p.1*sin φ₁+p.2*cos φ₁} :=
     isClosed_le cC (by fun_prop)
   have hc3 : IsClosed {p : P2 | 0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂} :=
     isClosed_le cC (by fun_prop)
   have hc4 : IsClosed {p : P2 | 0<=(p.1+r₁)*sin α+p.2*cos α} :=
     isClosed_le cC (by fun_prop)
   have hc5 : IsClosed {p : P2 | 0<=(ℓ+r₂ - p.1)*sin β+p.2*cos β} :=
     isClosed_le cC (by fun_prop)
   exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
 have hQhat0_bdd : Bornology.IsBounded Qhat0:=by
   rw [Metric.isBounded_iff_subset_closedBall (0 : P2)];set Hmax : ℝ:=(ℓ+r₁+r₂)*sin α*sin β / sin (α+β);set Xmax : ℝ := |ℓ+r₂| + |r₁| + Hmax*(|cos α| / sin α + |cos β| / sin β)+1
   refine ⟨max Xmax Hmax+1,fun p ⟨hp2,h4,h5⟩ => ?_⟩
   have hy_ge : -Hmax<=p.2:=by
     have hcomb : 0<=(ℓ+r₁+r₂)*sin α*sin β+p.2*sin (α+β):=by
      rw [sin_add];nlinarith
     simp only [Hmax];rw [neg_le,le_div_iff₀ hsab];linarith
   have hx_ge : -r₁ - Hmax * |cos α| / sin α<=p.1:=by
     have h1 : -p.2*cos α<=(p.1+r₁)*sin α:=by linarith
     have h2 : -Hmax * |cos α| <= -p.2*cos α:=by
      have : |-p.2*cos α| <= Hmax * |cos α| := by
       rw [abs_mul,abs_neg,abs_of_nonpos hp2];exact mlR (by linarith) (abs_nonneg _)
      linarith [neg_abs_le (-p.2*cos α)]
     have h3 : (-Hmax * |cos α|) / sin α<=p.1+r₁ :=
      (div_le_iff₀ hsα).mpr (by linarith)
     linarith [show (-Hmax * |cos α|) / sin α=-(Hmax * |cos α| / sin α) by ring]
   have hx_le : p.1<=ℓ+r₂+Hmax * |cos β| / sin β:=by
     have h1 : -p.2*cos β<=(ℓ+r₂ - p.1)*sin β:=by linarith
     have h2 : -Hmax * |cos β| <= -p.2*cos β:=by
      have : |-p.2*cos β| <= Hmax * |cos β| := by
       rw [abs_mul,abs_neg,abs_of_nonpos hp2];exact mlR (by linarith) (abs_nonneg _)
      linarith [neg_abs_le (-p.2*cos β)]
     have h3 : (-Hmax * |cos β|) / sin β<=ℓ+r₂ - p.1 :=
      (div_le_iff₀ hsβ).mpr (by linarith)
     linarith [show (-Hmax * |cos β|) / sin β=-(Hmax * |cos β| / sin β) by ring]
   rw [Metric.mem_closedBall,Prod.dist_eq,dEq,dEq,
     Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,max_le_iff]
   have hH0 : 0<=Hmax:=by simp only [Hmax];positivity
   constructor
   . have : |p.1| <= Xmax:=by
      rw [abs_le];have ha1 : 0<=Hmax * |cos α| / sin α:=by positivity
      have ha2 : 0<=Hmax * |cos β| / sin β:=by positivity
      have hX1 : r₁+Hmax * |cos α| / sin α<=Xmax:=by
       simp only [Xmax];have : r₁ <= |r₁| := le_abs_self r₁;nlinarith [abs_nonneg (ℓ+r₂),show Hmax*(|cos α| / sin α + |cos β| / sin β) =
        Hmax * |cos α| / sin α+Hmax * |cos β| / sin β by ring]
      have hX2 : ℓ+r₂+Hmax * |cos β| / sin β<=Xmax:=by
       simp only [Xmax];have : ℓ+r₂ <= |ℓ+r₂| := le_abs_self (ℓ+r₂);nlinarith [abs_nonneg r₁,show Hmax*(|cos α| / sin α + |cos β| / sin β) =
        Hmax * |cos α| / sin α+Hmax * |cos β| / sin β by ring]
      exact ⟨by linarith,by linarith⟩
     exact lT this (lT (le_max_left _ _) (by linarith))
   . have : |p.2| <= Hmax:=abs_le.mpr ⟨by linarith,by linarith⟩
     exact lT this (lT (le_max_right _ _) (by linarith))
 have hQ_comp : IsC Q:=Metric.isCompact_of_isClosed_isBounded hQ_closed (hQhat0_bdd.subset hQ_sub0);have h0Q : (0,(0 : ℝ)) ∈ Q:=by
   refine ⟨le_rfl,by simp,by simp;positivity,by simp;positivity,by simp;positivity⟩
 have hℓQ : (ℓ,(0 : ℝ)) ∈ Q:=by
   refine ⟨le_rfl,by simp;positivity,by simp,by simp;positivity,by simp;positivity⟩
 set f1 : (P2) -> ℝ:=fun p => -(p.1+p.2*cos α / sin α)
 set f2 : (P2) -> ℝ:=fun p => p.1 - ℓ - p.2*cos β / sin β
 have hf1_cont : Cnt f1:=by unfold f1;fun_prop
 have hf2_cont : Cnt f2:=by unfold f2;fun_prop
 obtain ⟨p₁,hp1Q,hp1max⟩:=hQ_comp.exists_isMaxOn ⟨(0,0),h0Q⟩ hf1_cont.continuousOn
 obtain ⟨p₂,hp2Q,hp2max⟩:=hQ_comp.exists_isMaxOn ⟨(ℓ,0),hℓQ⟩ hf2_cont.continuousOn
 set r₁' : ℝ:=f1 p₁;set r₂' : ℝ:=f2 p₂;have hr1'_nn : 0<=r₁':=by
   have h0 : f1 (0,0)<=f1 p₁:=hp1max h0Q;simp only [r₁',f1,zero_mul,zero_div,add_zero,neg_zero] at h0 ⊢;exact h0
 have hr2'_nn : 0<=r₂':=by
   have h0 : f2 (ℓ,0)<=f2 p₂:=hp2max hℓQ;simp only [r₂',f2,sub_self,zero_mul,zero_div] at h0 ⊢;exact h0
 have hr1'_le : r₁'<=r₁:=by
   have h4:=hp1Q.2.2.2.1;simp only [r₁',f1];have : -(p₁.1*sin α+p₁.2*cos α)<=r₁*sin α:=by linarith
   rw [show -(p₁.1+p₁.2*cos α / sin α) =
     -(p₁.1*sin α+p₁.2*cos α) / sin α by field_simp [nG hsα]]
   exact (div_le_iff₀ hsα).mpr this
 have hr2'_le : r₂'<=r₂:=by
   have h5:=hp2Q.2.2.2.2;simp only [r₂',f2];have : (p₂.1 - ℓ)*sin β - p₂.2*cos β<=r₂*sin β:=by linarith
   rw [show p₂.1 - ℓ - p₂.2*cos β / sin β =
     ((p₂.1 - ℓ)*sin β - p₂.2*cos β) / sin β by field_simp [nG hsβ]]
   exact (div_le_iff₀ hsβ).mpr this
 have hr1'_eq0_of_eq : α=φ₁ -> r₁'=0:=by
   intro heq
   have h2:=hp1Q.2.1;rw [<- heq] at h2;have hle0 : r₁'<=0:=by
     simp only [r₁',f1];rw [show -(p₁.1+p₁.2*cos α / sin α) =
      -(p₁.1*sin α+p₁.2*cos α) / sin α by field_simp [nG hsα]]
     exact div_nonpos_of_nonpos_of_nonneg (by linarith) (lL hsα)
   exact le_antisymm hle0 hr1'_nn
 have hr2'_eq0_of_eq : β=φ₂ -> r₂'=0:=by
   intro heq
   have h3:=hp2Q.2.2.1;rw [<- heq] at h3;have hle0 : r₂'<=0:=by
     simp only [r₂',f2];rw [show p₂.1 - ℓ - p₂.2*cos β / sin β =
      -((ℓ - p₂.1)*sin β+p₂.2*cos β) / sin β by field_simp [nG hsβ];ring]
     exact div_nonpos_of_nonpos_of_nonneg (by linarith) (lL hsβ)
   exact le_antisymm hle0 hr2'_nn
 set Qhat' : SP:={p : P2 | p.2<=0 /\
     0<=(p.1+r₁')*sin α+p.2*cos α /\
     0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β}
 have hQ_sub' : Q ⊆ Qhat':=by
   intro p hpQ
   refine ⟨hpQ.1,?_,?_⟩
   . have hle : f1 p<=r₁':=hp1max hpQ
     have h1 : -(p.1*sin α+p.2*cos α) / sin α<=r₁':=by
      have heq : -(p.1*sin α+p.2*cos α) / sin α=f1 p:=by
       simp only [f1];field_simp [nG hsα]
      linarith
     have h2:=(div_le_iff₀ hsα).mp h1;linarith
   . have hle : f2 p<=r₂':=hp2max hpQ
     have h1 : ((p.1 - ℓ)*sin β - p.2*cos β) / sin β<=r₂':=by
      have heq : ((p.1 - ℓ)*sin β - p.2*cos β) / sin β=f2 p:=by
       simp only [f2];field_simp [nG hsβ]
      linarith
     have h2:=(div_le_iff₀ hsβ).mp h1;linarith
 set t₁' : ℝ:=if h : α < φ₁ then r₁' ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α)) else 0;set t₂' : ℝ:=if h : β < φ₂ then r₂' ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β)) else 0;have ht1'_nn : 0<=t₁':=by
   simp only [t₁'];split_ifs with h
   . have : 0 < sin (φ₁ - α):=sP (by linarith) (by linarith)
     positivity
   . exact le_rfl
 have ht2'_nn : 0<=t₂':=by
   simp only [t₂'];split_ifs with h
   . have : 0 < sin (φ₂ - β):=sP (by linarith) (by linarith)
     positivity
   . exact le_rfl
 have ht1'_le : t₁'<=t₁:=by
   simp only [t₁'];split_ifs with h
   . have hs : 0 < sin (φ₁ - α):=sP (by linarith) (by linarith)
     have hsq : r₁' ^ 2<=r₁ ^ 2:=pow_le_pow_left₀ hr1'_nn hr1'_le 2;have hle : r₁' ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α)) <=
       r₁ ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α)):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mlR (mlR hsq (lL hsα)) (lL hsφ1)
     exact lT hle (ht1_ge h hα_pos)
   . exact ht1
 have ht2'_le : t₂'<=t₂:=by
   simp only [t₂'];split_ifs with h
   . have hs : 0 < sin (φ₂ - β):=sP (by linarith) (by linarith)
     have hsq : r₂' ^ 2<=r₂ ^ 2:=pow_le_pow_left₀ hr2'_nn hr2'_le 2;have hle : r₂' ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β)) <=
       r₂ ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β)):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mlR (mlR hsq (lL hsβ)) (lL hsφ2)
     exact lT hle (ht2_ge h hβ_pos)
   . exact ht2
 set T₁_open : SP:={p : P2 | p ∈ Qhat' /\ p.1*sin φ₁+p.2*cos φ₁ < 0 /\
     0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂}
 set T₂_open : SP:={p : P2 | p ∈ Qhat' /\ 0 < p.1*sin φ₁+p.2*cos φ₁ /\
     (ℓ - p.1)*sin φ₂+p.2*cos φ₂ < 0}
 have hQh_meas : MeaS Qhat':=by
   have hc1 : MeaS {p : P2 | p.2<=0} :=
     (isClosed_le continuous_snd cC).measurableSet
   have hc2 : MeaS {p : P2 | 0<=(p.1+r₁')*sin α+p.2*cos α} :=
     (isClosed_le cC
      (((continuous_fst.add cC).mul cC).add
       (continuous_snd.mul cC))).measurableSet
   have hc3 : MeaS {p : P2 | 0<=(ℓ+r₂' - p.1)*sin β+p.2*cos β} :=
     (isClosed_le cC
      (((cC.sub continuous_fst).mul cC).add
       (continuous_snd.mul cC))).measurableSet
   exact hc1.inter (hc2.inter hc3)
 have hmT1 : MeaS T₁_open:=by
   have ho1 : MeaS {p : P2 | p.1*sin φ₁+p.2*cos φ₁ < 0} :=
     (isOpen_lt ((continuous_fst.mul cC).add (continuous_snd.mul cC))
      cC).measurableSet
   have ho2 : MeaS {p : P2 | 0 < (ℓ - p.1)*sin φ₂+p.2*cos φ₂} :=
     (isOpen_lt cC (((cC.sub continuous_fst).mul cC).add
      (continuous_snd.mul cC))).measurableSet
   exact hQh_meas.inter (ho1.inter ho2)
 have hmT2 : MeaS T₂_open:=by
   have ho1 : MeaS {p : P2 | 0 < p.1*sin φ₁+p.2*cos φ₁} :=
     (isOpen_lt cC
      ((continuous_fst.mul cC).add (continuous_snd.mul cC))).measurableSet
   have ho2 : MeaS {p : P2 | (ℓ - p.1)*sin φ₂+p.2*cos φ₂ < 0} :=
     (isOpen_lt (((cC.sub continuous_fst).mul cC).add
      (continuous_snd.mul cC)) cC).measurableSet
   exact hQh_meas.inter (ho1.inter ho2)
 have hdisj_QT1 : Disjoint Q T₁_open:=disjoint_left.mpr fun p hQ hT => not_lt_of_ge hQ.2.1 hT.2.1
 have hdisj_QT2 : Disjoint Q T₂_open:=disjoint_left.mpr fun p hQ hT => not_lt_of_ge hQ.2.2.1 hT.2.2
 have hdisj_T12 : Disjoint T₁_open T₂_open:=disjoint_left.mpr fun p h1 h2 => lt_asymm h1.2.1 h2.2.1
 have hvol_T1 : oR t₁'<=vol T₁_open:=by
   by_cases hαlt : α < φ₁
   . simp only [t₁',hαlt,↓reduceDIte]
     exact L52 hℓ hφ1a hφ1b hφ2a hφ2b hα_pos hβ_pos hsum hαlt hr1'_nn hr2'_nn
      hp1Q.2.1 hp1Q.2.2.1 (hQ_sub' hp1Q).2.2 rfl
   . simp only [t₁',hαlt,↓reduceDIte,oR0];exact bot_le
 have hvol_T2 : oR t₂'<=vol T₂_open:=by
   by_cases hβlt : β < φ₂
   . simp only [t₂',hβlt,↓reduceDIte]
     exact L53 hℓ hφ1a hφ1b hφ2a hφ2b hα_pos hβ_pos hsum hβlt hr1'_nn hr2'_nn
      hp2Q.2.1 hp2Q.2.2.1 (hQ_sub' hp2Q).2.1 rfl
   . simp only [t₂',hβlt,↓reduceDIte,oR0];exact bot_le
 have hvol_Qhat' : vol Qhat'=oR ((ℓ+r₁'+r₂') ^ 2*sin α*sin β / (2*sin (α+β))):=by
   have hEq : Qhat'={p : P2 | p.2<=0 /\ 0<=(p.1 - (-r₁'))*sin α+p.2*cos α /\
      0<=((-r₁')+(ℓ+r₁'+r₂') - p.1)*sin β+p.2*cos β} := by
     ext p;simp only [Qhat',mOp]
     constructor <;> rintro ⟨h1,h2,h3⟩ <;> refine ⟨h1,by linarith,by linarith⟩
   rw [hEq,L49 (by linarith) hα_pos hβ_pos hsum (-r₁')]
 have hsum_vol : vol Q+oR (t₁'+t₂')<=vol Qhat':=by
   have hsubU : Q ∪ (T₁_open ∪ T₂_open) ⊆ Qhat' :=
     union_subset hQ_sub' (union_subset (fun p hp => hp.1) (fun p hp => hp.1))
   calc
     vol Q+oR (t₁'+t₂')=vol Q+(oR t₁'+oR t₂'):=by
       rw [oRa ht1'_nn ht2'_nn]
     _ <= vol Q+(vol T₁_open+vol T₂_open) :=
       add_le_add le_rfl (add_le_add hvol_T1 hvol_T2)
     _ = vol Q+vol (T₁_open ∪ T₂_open):=by rw [measure_union hdisj_T12 hmT2]
     _ = vol (Q ∪ (T₁_open ∪ T₂_open)):=by
       rw [measure_union (disjoint_union_right.mpr ⟨hdisj_QT1,hdisj_QT2⟩) (hmT1.union hmT2)]
     _ <= vol Qhat':=mM hsubU
 have hc'_upper : PI < φ₁+φ₂ -> c'<=ℓ ^ 2*sin φ₁*sin φ₂ / (2*(-sin (φ₁+φ₂))):=by
   intro hdiv
   have hs_neg : 0 < -sin (φ₁+φ₂):=by
     have hpos : 0 < sin (φ₁+φ₂ - PI) :=
      sP (by linarith) (by linarith)
     rw [Real.sin_sub_pi] at hpos;linarith
   have hvol:=mM (μ:=vol) hC'_sub;rw [hC'_vol,L50 hℓ hφ1a hφ1b hφ2a hφ2b hdiv] at hvol;exact (oRI (by positivity)).mp hvol
 have hAlg:=miracle_cs_alg hℓ hc' hφ1a hφ1b hφ2a hφ2b hα_pos hαφ hβ_pos hβφ hsum
   hr1'_nn hr2'_nn ht1'_nn ht2'_nn ht1'_le ht2'_le hr1'_eq0_of_eq hr2'_eq0_of_eq
   (by simp only [t₁',dite_eq_ite]) (by simp only [t₂',dite_eq_ite]) hc'_upper
 have hRHS_nn : 0<=qtilde+2*sqrt (qtilde*(1+qtilde / c')*(t₁+t₂))+(qtilde / c')*(t₁+t₂):=by
   positivity
 have hstep : vol Q+oR (t₁'+t₂') <=
     oR (qtilde+2*sqrt (qtilde*(1+qtilde / c')*(t₁+t₂))+(qtilde / c')*(t₁+t₂)) +
     oR (t₁'+t₂'):=by
   rw [<- oRa hRHS_nn (by linarith)];rw [hvol_Qhat'] at hsum_vol;exact hsum_vol.trans (oRL (by linarith))
 exact (ENNReal.add_le_add_iff_right oRT).mp hstep
lemma L54 (x : P2) (S : SP) :
  vol ((fun z : P2 => x - z) ⁻¹' S)=vol S:=by
 have hpre : (fun z : P2 => x - z) ⁻¹' S =
    (fun q : P2 => ((-1)*q.1+0*q.2+x.1,0*q.1+(-1)*q.2+x.2)) '' S:=by
  ext ⟨z1,z2⟩
  simp only [mem_preimage,mem_image]
  constructor
  . intro hz
    refine ⟨(x.1 - z1,x.2 - z2),hz,?_⟩
    ext <;> dsimp <;> ring
  . rintro ⟨q,hq,hEq⟩
    have h1 : (-1)*q.1+0*q.2+x.1=z1:=congr_arg Prod.fst hEq;have h2 : 0*q.1+(-1)*q.2+x.2=z2:=congr_arg Prod.snd hEq;have hq_eq : q=x - (z1,z2):=by ext <;> simp only [fS,sdS] <;> linarith
    rwa [<- hq_eq]
 rw [hpre,L9];norm_num
lemma lintegral_sub_left (x : P2) (f : P2 -> ENNReal) (hf : Measurable f) :
  ∫⁻ z : P2,f (x - z) = ∫⁻ y : P2,f y:=by
 have hmp : MeasurePreserving (fun z : P2 => x - z) vol vol:=by
  refine ⟨by fun_prop,?_⟩
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS,L54]
 exact hmp.lintegral_comp hf
lemma L55 (r : ℝ) (S : SP) :
  vol (r • S)=oR (r ^ 2)*vol S:=by
 have heq : r • S=L3 r 0 0 r '' S:=by
  ext p;simp only [mem_smul_set,mem_image,L3,LinearMap.coe_mk,AddHom.coe_mk]
  constructor
  . rintro ⟨q,hq,rfl⟩;refine ⟨q,hq,?_⟩;ext <;> simp
  . rintro ⟨q,hq,rfl⟩;refine ⟨q,hq,?_⟩;ext <;> simp
 rw [heq,L5];have : |r*r - 0*0| = r ^ 2:=by
  rw [mul_zero,sub_zero,<- sq,abs_of_nonneg (sQ r)]
 rw [this]
lemma rogers_shephard_2d {C : SP} (hK : IsC C) (hC : Cvx ℝ C)
  {c : ℝ} (hc : 0 < c) (hvol : vol C=oR c) :
  vol {z : P2 | ∃ p ∈ C,∃ q ∈ C,z=p - q} <= oR (6*c):=by
 set D : SP:={z : P2 | ∃ p ∈ C,∃ q ∈ C,z=p - q};have hD_eq : D=(fun pq : (P2) × (P2) => pq.1 - pq.2) '' (C ×ˢ C):=by
  ext z;simp only [D,mOp,mem_image,mem_prod]
  constructor
  . rintro ⟨p,hp,q,hq,rfl⟩;exact ⟨(p,q),⟨hp,hq⟩,rfl⟩
  . rintro ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩;exact ⟨p,hp,q,hq,rfl⟩
 have hD_comp : IsC D:=by rw [hD_eq];exact (hK.prod hK).image continuous_sub
 have hD_meas : MeaS D:=hD_comp.isClosed.measurableSet;have hC_meas : MeaS C:=hK.isClosed.measurableSet;set f : (P2) -> ENNReal:=fun z => vol {x : P2 | x ∈ C /\ x - z ∈ C}
 have hf_int : ∫⁻ z : P2,f z=oR (c ^ 2):=by
  set g : (P2) -> (P2) -> ENNReal :=
    fun z x => C.indicator 1 x*C.indicator 1 (x - z)
  have hg_meas : Measurable (Function.uncurry g):=by
    have h1 : Measurable (fun p : (P2) × (P2) => C.indicator (1 : P2 -> ENNReal) p.2) :=
      (measurable_const.indicator hC_meas).comp measurable_snd
    have h2 : Measurable (fun p : (P2) × (P2) => C.indicator (1 : P2 -> ENNReal) (p.2 - p.1)) :=
      (measurable_const.indicator hC_meas).comp (measurable_snd.sub measurable_fst)
    exact h1.mul h2
  have hf_eq : ∀ z : P2,f z = ∫⁻ x : P2,g z x:=by
    intro z
    have hind : (fun x => g z x)=({x : P2 | x ∈ C /\ x - z ∈ C}).indicator 1:=by
      ext x
      by_cases h1 : x ∈ C <;> by_cases h2 : x - z ∈ C <;> simp [g,h1,h2]
    have hmS : MeaS {x : P2 | x ∈ C /\ x - z ∈ C} :=
      hC_meas.inter ((continuous_id.sub cC).measurable hC_meas)
    rw [hind,lintegral_indicator_one hmS]
  simp_rw [hf_eq];rw [lintegral_lintegral_swap hg_meas.aemeasurable];have hinner : ∀ x : P2,∫⁻ z : P2,g z x=C.indicator 1 x*vol C:=by
    intro x
    have hmeas_z : Measurable (fun z : P2 => C.indicator (1 : P2 -> ENNReal) (x - z)) :=
      (measurable_const.indicator hC_meas).comp (cC.sub continuous_id).measurable
    change ∫⁻ z : P2,C.indicator (1 : P2 -> ENNReal) x*C.indicator (1 : P2 -> ENNReal) (x - z) =
      C.indicator (1 : P2 -> ENNReal) x*vol C
    rw [lintegral_const_mul _ hmeas_z,
      lintegral_sub_left x (C.indicator 1) (measurable_const.indicator hC_meas),
      lintegral_indicator_one hC_meas]
  simp_rw [hinner];change ∫⁻ y : P2,C.indicator (1 : P2 -> ENNReal) y*vol C=oR (c ^ 2);have hm1 : Measurable (C.indicator (1 : P2 -> ENNReal)) :=
    (measurable_const : Measurable (1 : P2 -> ENNReal)).indicator hC_meas
  rw [lintegral_mul_const (vol C) hm1,lintegral_indicator_one hC_meas,
    hvol,<- oRm (lL hc),sq]
 have hf_lb : ∀ t : ℝ,t ∈ Ioo (0 : ℝ) 1 -> ∀ z ∈ t • D,oR ((1 - t) ^ 2*c)<=f z:=by
  intro t ht z hz
  rcases mem_smul_set.mp hz with ⟨d,⟨p,hpC,q,hqC,rfl⟩,rfl⟩
  have hsub : (fun w => t • p+w) '' ((1 - t) • C) ⊆ {x : P2 | x ∈ C /\ x - t • (p - q) ∈ C} := by
    rintro _ ⟨_,⟨w,hwC,rfl⟩,rfl⟩
    refine ⟨?_,?_⟩
    . change t • p+(1 - t) • w ∈ C
      rw [add_comm];exact hC hwC hpC (by linarith [ht.2]) (lL ht.1) (by ring)
    . change t • p+(1 - t) • w - t • (p - q) ∈ C
      have heq : t • p+(1 - t) • w - t • (p - q)=(1 - t) • w+t • q:=by
       ext <;> simp <;> ring
      rw [heq];exact hC hwC hqC (by linarith [ht.2]) (lL ht.1) (by ring)
  have hvol_lhs : vol ((fun w => t • p+w) '' ((1 - t) • C))=oR ((1 - t) ^ 2*c):=by
    have haff : (fun w : P2 => t • p+w) =
       (fun w : P2 => (1*w.1+0*w.2+(t • p).1,0*w.1+1*w.2+(t • p).2)):=by
      ext w <;> simp <;> ring
    rw [haff,L9,L55,hvol];simp only [mul_one,mul_zero,sub_zero,abs_one,ofReal_one,one_mul,
      <- oRm (sQ (1 - t))]
  rw [<- hvol_lhs];exact mM hsub
 set E : Set (ℝ × (P2)):={tz | tz.1 ∈ Ioo (0 : ℝ) 1 /\ tz.1⁻¹ • tz.2 ∈ D};have hE_meas : MeaS E:=by
  have h1 : MeaS {tz : ℝ × (P2) | tz.1 ∈ Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_fst
  have h2 : MeaS {tz : ℝ × (P2) | tz.1⁻¹ • tz.2 ∈ D} := by
    have hmap : Measurable (fun tz : ℝ × (P2) => tz.1⁻¹ • tz.2) :=
      (measurable_fst.inv).smul measurable_snd
    exact hmap hD_meas
  exact h1.inter h2
 set G : ℝ -> (P2) -> ENNReal :=
  fun t z => E.indicator (fun tz => oR (2*(1 - tz.1)*c)) (t,z)
 have hG_meas : Measurable (Function.uncurry G):=by
  have hval : Measurable (fun tz : ℝ × (P2) => oR (2*(1 - tz.1)*c)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  exact hval.indicator hE_meas
 have hLHS : ∫⁻ t : ℝ,∫⁻ z : P2,G t z=vol D*oR (c / 6):=by
  have hinner : ∀ t : ℝ,∫⁻ z : P2,G t z =
      (Ioo (0 : ℝ) 1).indicator (fun t => oR (2*(1 - t)*c*t ^ 2)*vol D) t:=by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    . rw [indicator_of_mem ht]
      have hslice : (fun z => G t z)=(t • D).indicator (fun _ => oR (2*(1 - t)*c)):=by
       ext z
       have hmem : (t,z) ∈ E ↔ z ∈ t • D:=by
         simp only [E,mOp,ht,true_and,mem_smul_set]
         constructor
         . intro h;refine ⟨t⁻¹ • z,h,?_⟩
           rw [smul_smul,mul_inv_cancel₀ (nG ht.1),one_smul]
         . rintro ⟨d,hd,rfl⟩
           rwa [smul_smul,inv_mul_cancel₀ (nG ht.1),one_smul]
       by_cases hz : z ∈ t • D
       . simp [G,hmem.mpr hz,hz]
       . simp [G,show (t,z) ∉ E from fun h => hz (hmem.mp h),hz]
      have hm_tD : MeaS (t • D):=by
       have : t • D=(fun z : P2 => t⁻¹ • z) ⁻¹' D:=by
         ext z;simp only [mem_smul_set,mem_preimage]
         constructor
         . rintro ⟨d,hd,rfl⟩;rwa [smul_smul,inv_mul_cancel₀ (nG ht.1),one_smul]
         . intro h;exact ⟨t⁻¹ • z,h,by rw [smul_smul,mul_inv_cancel₀ (nG ht.1),one_smul]⟩
       rw [this];exact (continuous_const_smul t⁻¹).measurable hD_meas
      rw [hslice,lintegral_indicator_const hm_tD,L55,<- mul_assoc,
       <- oRm (by nlinarith [ht.2])]
    . rw [indicator_of_notMem ht]
      have hzero : ∀ z,G t z=0:=fun z => by
       simp only [G];rw [indicator_of_notMem];intro h;exact ht h.1
      simp_rw [hzero];simp
  simp_rw [hinner];rw [lintegral_indicator measurableSet_Ioo];have hpull : ∫⁻ t in Ioo (0 : ℝ) 1,oR (2*(1 - t)*c*t ^ 2)*vol D =
      vol D * ∫⁻ t in Ioo (0 : ℝ) 1,oR (2*(1 - t)*c*t ^ 2):=by
    have hm : Measurable (fun t : ℝ => oR (2*(1 - t)*c*t ^ 2)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_mul_const (vol D) hm,mul_comm]
  rw [hpull];congr 1;have hcont : Cnt (fun t : ℝ => 2*(1 - t)*c*t ^ 2):=by fun_prop
  have hnn : ∀ t ∈ Ioo (0 : ℝ) 1,0<=2*(1 - t)*c*t ^ 2:=fun t ht => by
    have : 0<=1 - t:=by linarith [ht.2]
    positivity
  rw [<- ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,<- intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)<=1)];have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 2*c*(t ^ 3 / 3 - t ^ 4 / 4)) (2*(1 - t)*c*t ^ 2) t:=by
    intro t _
    have h1:=(hasDerivAt_pow 3 t).div_const 3;have h2:=(hasDerivAt_pow 4 t).div_const 4;have h3:=HasDerivAt.const_mul (2*c) (h1.sub h2)
    refine h3.congr_deriv ?_
    simp only [cON,Nat.reduceSub];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)];congr 1;ring
 have hRHS : ∫⁻ t : ℝ,∫⁻ z : P2,G t z <= ∫⁻ z : P2,f z:=by
  rw [lintegral_lintegral_swap hG_meas.aemeasurable]
  refine lintegral_mono (fun z => ?_)
  have hfz_fin : f z ≠ ⊤ := by
    have hle : f z<=vol C:=mM (fun x hx => hx.1)
    rw [hvol] at hle;exact ne_top_of_le_ne_top oRT hle
  set v : ℝ:=(f z).toReal;have hv_nn : 0<=v:=tRn;have hfz_eq : f z=oR v:=(oRt hfz_fin).symm;set u : ℝ:=sqrt (min 1 (v / c));have hu0 : 0<=u:=sQn _;have hu1 : u<=1:=by
    rw [<- sqrt_one];exact sQl (min_le_left _ _)
  have hu_sq : u ^ 2=min 1 (v / c):=sqS (le_min zero_le_one (dN hv_nn (lL hc)));have hpt' : ∀ t : ℝ,G t z<=(Icc (1 - u) 1).indicator (fun t => oR (2*(1 - t)*c)) t:=by
    intro t
    by_cases htz : (t,z) ∈ E
    . have ht:=htz.1
      have hzD : z ∈ t • D:=by
       rw [mem_smul_set];exact ⟨t⁻¹ • z,htz.2,by rw [smul_smul,mul_inv_cancel₀ (nG ht.1),one_smul]⟩
      have hfl:=hf_lb t ht z hzD;rw [hfz_eq] at hfl;have hle_v : (1 - t) ^ 2*c<=v:=(oRI hv_nn).mp hfl;have hle_vc : (1 - t) ^ 2<=v / c:=(le_div_iff₀ hc).mpr hle_v;have hle_1 : (1 - t) ^ 2<=1:=by nlinarith [ht.1,ht.2]
      have hle_u : 1 - t<=u:=by
       have : (1 - t) ^ 2<=u ^ 2:=by rw [hu_sq];exact le_min hle_1 hle_vc
       nlinarith [ht.2]
      simp only [G,indicator_of_mem htz,indicator_of_mem (show t ∈ Icc (1 - u) 1 from ⟨by linarith,lL ht.2⟩)];exact le_rfl
    . simp only [G,indicator_of_notMem htz];exact bot_le
  calc ∫⁻ t : ℝ,G t z
      <= ∫⁻ t : ℝ,(Icc (1 - u) 1).indicator (fun t => oR (2*(1 - t)*c)) t :=
       lintegral_mono hpt'
    _ = ∫⁻ t in Icc (1 - u) 1,oR (2*(1 - t)*c) :=
       lintegral_indicator measurableSet_Icc _
    _ = oR (∫ t in (1 - u)..1,2*(1 - t)*c):=by
       have hcont : Cnt (fun t : ℝ => 2*(1 - t)*c):=by fun_prop
       have hnn : ∀ t ∈ Icc (1 - u) 1,0<=2*(1 - t)*c:=fun t ht => by
         have : 0<=1 - t:=by linarith [ht.2]
         positivity
       rw [<- ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
         (ae_restrict_of_forall_mem measurableSet_Icc hnn),
         MeasureTheory.integral_Icc_eq_integral_Ioc,
         <- intervalIntegral.integral_of_le (by linarith)]
    _ = oR (u ^ 2*c):=by
       have hcont : Cnt (fun t : ℝ => 2*(1 - t)*c):=by fun_prop
       have hderiv : ∀ t ∈ uIcc (1 - u) 1,
           HasDerivAt (fun t : ℝ => -(1 - t) ^ 2*c) (2*(1 - t)*c) t:=by
         intro t _
         have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t:=by
           have:=(hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
           refine this.congr_deriv (by ring)
         have h2:=h1.pow 2;have h3:=(h2.neg).mul_const c
         refine h3.congr_deriv ?_
         simp only [cON,Nat.reduceSub,pow_one];ring
       rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)];congr 1;ring
    _ <= f z:=by
       rw [hfz_eq,hu_sq]
       apply oRL
       have : min 1 (v / c)<=v / c:=min_le_right _ _;have:=mlR this (lL hc);rwa [div_mul_cancel₀ v (nG hc)] at this
 have hcomb : oR (c / 6)*vol D<=oR (c / 6)*oR (6*c):=by
  rw [mul_comm (oR (c / 6)) (vol D),mul_comm (oR (c / 6)),
    <- oRm (by positivity),show 6*c*(c / 6)=c ^ 2 by ring,<- hf_int,<- hLHS]
  exact hRHS
 exact (ENNReal.mul_le_mul_iff_right (nG (oRp.mpr (by positivity)))
  oRT).mp hcomb
def L56 : List (P2) -> SP
 | [] => {(0,0)}
 | v :: L => {p : P2 | ∃ q ∈ L56 L,∃ t ∈ Icc (0 : ℝ) 1,p=q+t • v}
def L57 : List (P2) -> ℝ
 | [] => 0
 | v :: L => L57 L+(L.map (fun w => |L0 v w|)).sum
lemma zonogon_compact (L : List (P2)) : IsC (L56 L):=by
 induction L with
 | nil => exact isCompact_singleton
 | cons v L ih =>
  have heq : L56 (v :: L) =
     (fun qt : (P2) × ℝ => qt.1+qt.2 • v) '' (L56 L ×ˢ Icc (0 : ℝ) 1):=by
   ext p;simp only [L56,mOp,mem_image,mem_prod]
   constructor
   . rintro ⟨q,hq,t,ht,rfl⟩;exact ⟨(q,t),⟨hq,ht⟩,rfl⟩
   . rintro ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩;exact ⟨q,hq,t,ht,rfl⟩
  rw [heq];exact (ih.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul cC))
lemma zonogon_convex (L : List (P2)) : Cvx ℝ (L56 L):=by
 induction L with
 | nil => exact convex_singleton _
 | cons v L ih =>
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases hp₁ with ⟨q₁,hq₁,t₁,ht₁,rfl⟩
  rcases hp₂ with ⟨q₂,hq₂,t₂,ht₂,rfl⟩
  refine ⟨a • q₁+b • q₂,ih hq₁ hq₂ ha hb hab,a*t₁+b*t₂,
   ⟨by nlinarith [ht₁.1,ht₂.1],by nlinarith [ht₁.2,ht₂.2]⟩,?_⟩
  ext <;> simp <;> ring
lemma zonogon_snd_image (L : List (P2)) :
  ∃ a b : ℝ,a<=b /\ b - a=(L.map (fun w => |w.2|)).sum /\
    Prod.snd '' L56 L=Icc a b:=by
 induction L with
 | nil =>
  refine ⟨0,0,le_rfl,by simp,?_⟩
  ext y;simp [L56]
 | cons v L ih =>
  obtain ⟨a,b,hab,hlen,hEq⟩:=ih
  by_cases hv : 0<=v.2
  . refine ⟨a,b+v.2,by linarith,?_,?_⟩
    . simp only [List.map_cons,List.sum_cons,abs_of_nonneg hv];linarith
    . ext y
      simp only [mem_image,L56,mOp,mem_Icc]
      constructor
      . rintro ⟨_,⟨q,hq,t,ht,rfl⟩,rfl⟩
        have hqy : q.2 ∈ Icc a b:=by rw [<- hEq];exact ⟨q,hq,rfl⟩
        simp only [sdA,smS,sEm];exact ⟨by nlinarith [hqy.1,ht.1],by nlinarith [hqy.2,ht.2]⟩
      . rintro ⟨hy1,hy2⟩
        by_cases hyb : y<=b
        . have hqy : y ∈ Prod.snd '' L56 L:=by rw [hEq];exact ⟨hy1,hyb⟩
          obtain ⟨q,hq,hq2⟩:=hqy
          exact ⟨q+(0 : ℝ) • v,⟨q,hq,0,⟨le_rfl,zero_le_one⟩,rfl⟩,by simp [hq2]⟩
        . push Not at hyb
          have hqb : b ∈ Prod.snd '' L56 L:=by rw [hEq];exact ⟨hab,le_rfl⟩
          obtain ⟨q,hq,hq2⟩:=hqb
          have hvpos : 0 < v.2:=by linarith
          set t : ℝ:=(y - b) / v.2;have ht : t ∈ Icc (0 : ℝ) 1:=⟨dN (by linarith) (lL hvpos),
           (div_le_one hvpos).mpr (by linarith)⟩
          refine ⟨q+t • v,⟨q,hq,t,ht,rfl⟩,?_⟩
          simp only [sdA,smS,sEm,hq2,t];rw [div_mul_cancel₀ _ (nG hvpos)];ring
  . push Not at hv
    refine ⟨a+v.2,b,by linarith,?_,?_⟩
    . simp only [List.map_cons,List.sum_cons,abs_of_neg hv];linarith
    . ext y
      simp only [mem_image,L56,mOp,mem_Icc]
      constructor
      . rintro ⟨_,⟨q,hq,t,ht,rfl⟩,rfl⟩
        have hqy : q.2 ∈ Icc a b:=by rw [<- hEq];exact ⟨q,hq,rfl⟩
        simp only [sdA,smS,sEm];exact ⟨by nlinarith [hqy.1,ht.2],by nlinarith [hqy.2,ht.1]⟩
      . rintro ⟨hy1,hy2⟩
        by_cases hya : a<=y
        . have hqy : y ∈ Prod.snd '' L56 L:=by rw [hEq];exact ⟨hya,hy2⟩
          obtain ⟨q,hq,hq2⟩:=hqy
          exact ⟨q+(0 : ℝ) • v,⟨q,hq,0,⟨le_rfl,zero_le_one⟩,rfl⟩,by simp [hq2]⟩
        . push Not at hya
          have hqa : a ∈ Prod.snd '' L56 L:=by rw [hEq];exact ⟨le_rfl,hab⟩
          obtain ⟨q,hq,hq2⟩:=hqa
          set t : ℝ:=(y - a) / v.2;have ht : t ∈ Icc (0 : ℝ) 1:=by
           constructor
           . exact div_nonneg_of_nonpos (by linarith) (lL hv)
           . rw [div_le_one_of_neg hv];linarith
          refine ⟨q+t • v,⟨q,hq,t,ht,rfl⟩,?_⟩
          simp only [sdA,smS,sEm,hq2,t];rw [div_mul_cancel₀ _ (ne_of_lt hv)];ring
lemma volume_add_horiz_seg {K : SP} (hK : IsC K) (hC : Cvx ℝ K)
  {L : ℝ} (hL : 0<=L) :
  vol {p : P2 | ∃ q ∈ K,∃ t ∈ Icc (0 : ℝ) 1,p=(q.1+t*L,q.2)} =
    vol K+oR L*vol (Prod.snd '' K):=by
 set K' : SP:={p : P2 | ∃ q ∈ K,∃ t ∈ Icc (0 : ℝ) 1,p=(q.1+t*L,q.2)};have hK'_comp : IsC K':=by
  have heq : K'=(fun qt : (P2) × ℝ => (qt.1.1+qt.2*L,qt.1.2)) '' (K ×ˢ Icc (0 : ℝ) 1):=by
    ext p;simp only [K',mOp,mem_image,mem_prod]
    exact ⟨by rintro ⟨q,hq,t,ht,rfl⟩;exact ⟨(q,t),⟨hq,ht⟩,rfl⟩,
          by rintro ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩;exact ⟨q,hq,t,ht,rfl⟩⟩
  rw [heq];exact (hK.prod isCompact_Icc).image (by fun_prop)
 have hmK : MeaS K:=hK.isClosed.measurableSet;have hmK' : MeaS K':=hK'_comp.isClosed.measurableSet;have hswap : ∀ S : SP,MeaS S →
    vol S = ∫⁻ y : ℝ,vol {x : ℝ | (x,y) ∈ S} := by
  intro S hS
  have hsw : vol S=vol ((fun p : P2 => (p.2,p.1)) '' S):=(L8 S).symm
  rw [hsw,Measure.volume_eq_prod,Measure.prod_apply]
  . congr 1;ext y;congr 1;ext x
    simp only [mem_preimage,mem_image,mOp,Prod.exists,Prod.mk.injEq];exact ⟨by rintro ⟨u,v,huv,rfl,rfl⟩;exact huv,fun h => ⟨x,y,h,rfl,rfl⟩⟩
  . have hpre : (fun p : P2 => (p.2,p.1)) '' S=(fun p : P2 => (p.2,p.1)) ⁻¹' S:=by
     ext ⟨a,b⟩;simp only [mem_image,mem_preimage,Prod.exists,Prod.mk.injEq]
     exact ⟨by rintro ⟨u,v,huv,rfl,rfl⟩;exact huv,fun h => ⟨b,a,h,rfl,rfl⟩⟩
    rw [hpre];exact (continuous_snd.prodMk continuous_fst).measurable hS
 rw [hswap K' hmK',hswap K hmK];have hslice : ∀ y : ℝ,vol {x : ℝ | (x,y) ∈ K'} =
    vol {x : ℝ | (x,y) ∈ K} + (Prod.snd '' K).indicator (fun _ => oR L) y:=by
  intro y
  by_cases hy : y ∈ Prod.snd '' K
  . rw [indicator_of_mem hy]
    set Sy : Set ℝ:={x : ℝ | (x,y) ∈ K};have hSy_ne : Sy.Nonempty:=by
     obtain ⟨q,hq,rfl⟩:=hy;exact ⟨q.1,hq⟩
    have hSy_comp : IsC Sy:=by
     have hcl : IsClosed Sy:=hK.isClosed.preimage (continuous_id.prodMk cC)
     obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0 : P2)
     have hsub : Sy ⊆ Icc (-max R 0) (max R 0):=by
       intro x hx
       have hmem:=hR hx;rw [Metric.mem_closedBall,Prod.dist_eq,dEq,dEq,
         Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,max_le_iff] at hmem
       have h1:=abs_le.mp hmem.1;exact ⟨by linarith [le_max_left R 0],by linarith [le_max_left R 0]⟩
     exact isCompact_Icc.of_isClosed_subset hcl hsub
    have hSy_conv : Cvx ℝ Sy:=by
     intro x₁ hx₁ x₂ hx₂ u v hu hv huv
     have hcomb:=hC hx₁ hx₂ hu hv huv;change (u*x₁+v*x₂,y) ∈ K
     convert hcomb using 1
     ext
     . simp [sEm]
     . simp [sEm];rw [<- add_mul,huv,one_mul]
    obtain ⟨a,haS,hamin⟩:=hSy_comp.exists_isMinOn hSy_ne continuous_id.continuousOn
    obtain ⟨b,hbS,hbmax⟩:=hSy_comp.exists_isMaxOn hSy_ne continuous_id.continuousOn
    have hSy_eq : Sy=Icc a b:=by
     apply le_antisymm (fun x hx => ⟨hamin hx,hbmax hx⟩)
     intro x ⟨hax,hxb⟩
     rcases eL (lT hax hxb) with rfl | hab
     . have : x=a:=le_antisymm hxb hax;rwa [this]
     . set t : ℝ:=(x - a) / (b - a)
       have ht0 : 0<=t:=dN (sub_nonneg.mpr hax) (sub_nonneg.mpr (lL hab));have ht1 : t<=1:=(div_le_one (sub_pos.mpr hab)).mpr (by linarith);have hcomb:=hSy_conv haS hbS (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
       convert hcomb using 1;simp only [sEm,t];field_simp [sub_ne_zero.mpr (nG hab)];ring
    have hSy'_eq : {x : ℝ | (x,y) ∈ K'} = Icc a (b+L):=by
     ext x;simp only [K',mOp,mem_Icc]
     constructor
     . rintro ⟨q,hqK,t,ht,heq⟩
       have hq2 : q.2=y:=(Prod.mk.inj heq).2.symm;have hq1 : q.1 ∈ Icc a b:=by
         rw [<- hSy_eq];change (q.1,y) ∈ K;rw [<- hq2];exact hqK
       have hx : x=q.1+t*L:=(Prod.mk.inj heq).1;exact ⟨by nlinarith [hq1.1,ht.1],by nlinarith [hq1.2,ht.2]⟩
     . rintro ⟨hax,hxb⟩
       by_cases hx : x<=b
       . have hxS : (x,y) ∈ K:=by change x ∈ Sy;rw [hSy_eq];exact ⟨hax,hx⟩
         exact ⟨(x,y),hxS,0,⟨le_rfl,zero_le_one⟩,by simp⟩
       . push Not at hx
         have hLpos : 0 < L:=by linarith
         set t : ℝ:=(x - b) / L;have ht : t ∈ Icc (0 : ℝ) 1:=⟨dN (by linarith) (lL hLpos),
           (div_le_one hLpos).mpr (by linarith)⟩
         refine ⟨(b,y),hbS,t,ht,?_⟩
         ext
         . simp only [t];rw [div_mul_cancel₀ _ (nG hLpos)];ring
         . rfl
    have hab : a<=b:=hamin hbS;rw [hSy'_eq];change vol (Icc a (b+L))=vol Sy+oR L;rw [hSy_eq,Real.volume_Icc,Real.volume_Icc,<- oRa (by linarith) hL];congr 1;ring
  . rw [indicator_of_notMem hy,add_zero]
    have h1 : {x : ℝ | (x,y) ∈ K} = ∅ := by
     ext x;simp only [mOp,mem_empty_iff_false,iff_false]
     intro h;exact hy ⟨(x,y),h,rfl⟩
    have h2 : {x : ℝ | (x,y) ∈ K'} = ∅ := by
     ext x;simp only [K',mOp,mem_empty_iff_false,iff_false]
     rintro ⟨q,hqK,_,_,heq⟩
     exact hy ⟨q,hqK,(Prod.mk.inj heq).2.symm⟩
    rw [h1,h2]
 simp_rw [hslice];have hm_snd : MeaS (Prod.snd '' K):=(hK.image continuous_snd).isClosed.measurableSet;have hm_f2 : Measurable ((Prod.snd '' K).indicator (fun _ => oR L)) :=
  measurable_const.indicator hm_snd
 rw [lintegral_add_right _ hm_f2,lintegral_indicator_const hm_snd]
lemma volume_zonogon (L : List (P2)) :
  vol (L56 L)=oR (L57 L):=by
 induction L with
 | nil =>
  have:=L4;simp only [L56,L57,oR0];exact measure_singleton _
 | cons v L ih =>
  have hnn_area : 0<=L57 L:=by
    clear ih
    induction L with
    | nil => simp [L57]
    | cons u rest ih' =>
     simp only [L57];have hsum : 0<=(rest.map (fun w => |L0 u w|)).sum :=
       List.sum_nonneg (fun x hx => by
         rcases List.mem_map.mp hx with ⟨w,_,rfl⟩;exact abs_nonneg _)
     linarith
  by_cases hv : L1 v=0
  . have hv0 : v=0:=by
     simp only [L1] at hv
     ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith [sQ v.1,sQ v.2]
    have hz_eq : L56 (v :: L)=L56 L:=by
     ext p;simp only [L56,hv0,smul_zero,add_zero,mOp]
     exact ⟨by rintro ⟨q,hq,_,_,rfl⟩;exact hq,fun hp => ⟨p,hp,0,⟨le_rfl,zero_le_one⟩,rfl⟩⟩
    have ha_eq : L57 (v :: L)=L57 L:=by
     simp only [L57,hv0];have : (L.map (fun w => |L0 (0 : P2) w|)).sum=0:=by
       have : L.map (fun w => |L0 (0 : P2) w|)=L.map (fun _ => (0 : ℝ)):=by
         congr 1;ext w;simp [L0]
       rw [this];induction L <;> simp [*]
     linarith
    rw [hz_eq,ha_eq,ih]
  . have hv_pos : 0 < L1 v:=lt_of_le_of_ne (by simp [L1];positivity) (Ne.symm hv)
    set len : ℝ:=sqrt (L1 v);have hlen : 0 < len:=sQp.mpr hv_pos;have hlen_sq : len ^ 2=L1 v:=sqS (lL hv_pos);set R : (P2) →ₗ[ℝ] (P2):=L3 (v.1 / len) (v.2 / len) (-v.2 / len) (v.1 / len);have hR_det : (v.1 / len)*(v.1 / len) - (v.2 / len)*(-v.2 / len)=1:=by
     have : (v.1 / len)*(v.1 / len) - (v.2 / len)*(-v.2 / len)=L1 v / len ^ 2:=by
       simp [L1];ring
     rw [this,hlen_sq,div_self (nG hv_pos)]
    have hR_vol : ∀ S : SP,vol (R '' S)=vol S :=
     L6 _ _ _ _ hR_det
    have hRv : R v=(len,0):=by
     ext
     . simp only [R,L3,LinearMap.coe_mk,AddHom.coe_mk]
       have : v.1 / len*v.1+v.2 / len*v.2=L1 v / len:=by simp [L1];ring
       rw [this,<- hlen_sq,sq,mul_div_cancel_right₀ _ (nG hlen)]
     . simp only [R,L3,LinearMap.coe_mk,AddHom.coe_mk];ring
    have hR_zono : ∀ M : List (P2),R '' L56 M=L56 (M.map R):=by
     intro M
     induction M with
     | nil =>
       ext p;simp only [List.map_nil,L56,mem_image,mem_singleton_iff]
       constructor
       . rintro ⟨q,rfl,rfl⟩;simp [R,L3]
       . rintro rfl;exact ⟨(0,0),rfl,by simp [R,L3]⟩
     | cons u rest ihM =>
       ext p;simp only [List.map_cons,L56,mem_image,mOp]
       constructor
       . rintro ⟨_,⟨q,hq,t,ht,rfl⟩,rfl⟩
         refine ⟨R q,by rw [<- ihM];exact ⟨q,hq,rfl⟩,t,ht,by rw [map_add,map_smul]⟩
       . rintro ⟨q',hq',t,ht,rfl⟩
         rw [<- ihM] at hq';obtain ⟨q,hq,rfl⟩:=hq';exact ⟨q+t • u,⟨q,hq,t,ht,rfl⟩,by rw [map_add,map_smul]⟩
    have hR_step : R '' L56 (v :: L) =
       {p : P2 | ∃ q ∈ L56 (L.map R),∃ t ∈ Icc (0 : ℝ) 1,p=(q.1+t*len,q.2)} := by
     rw [hR_zono (v :: L),List.map_cons,hRv]
     ext p;simp only [L56,mOp]
     constructor
     . rintro ⟨q,hq,t,ht,rfl⟩;refine ⟨q,hq,t,ht,?_⟩;ext <;> simp
     . rintro ⟨q,hq,t,ht,rfl⟩;refine ⟨q,hq,t,ht,?_⟩;ext <;> simp
    obtain ⟨a,b,hab,hba_len,hsnd_eq⟩:=zonogon_snd_image (L.map R)
    have hsum_cross : len*(b - a)=(L.map (fun w => |L0 v w|)).sum:=by
     rw [hba_len,List.map_map];have hlen_mul : ∀ M : List (P2),
         len*(M.map (fun w => |(R w).2|)).sum=(M.map (fun w => |L0 v w|)).sum:=by
       intro M
       induction M with
       | nil => simp
       | cons w rest ihM =>
         simp only [List.map_cons,List.sum_cons,mul_add,ihM];congr 1;have hw2 : (R w).2=L0 v w / len:=by
          simp only [R,L3,LinearMap.coe_mk,AddHom.coe_mk,L0];ring
         rw [hw2,abs_div,aOp hlen,mul_div_cancel₀ _ (nG hlen)]
     exact hlen_mul L
    rw [<- hR_vol (L56 (v :: L)),hR_step,
     volume_add_horiz_seg (zonogon_compact _) (zonogon_convex _) (lL hlen),
     hsnd_eq,<- hR_zono L,hR_vol,ih,Real.volume_Icc,
     <- oRm (lL hlen),hsum_cross,
     <- oRa hnn_area (by rw [<- hsum_cross];exact mN (lL hlen) (by linarith))]
    rfl
lemma L58 {N : ℕ} (v : Fin N -> P2) :
  ∑ j : Fin N,∑ k : Fin N,|L0 (v j) (v k)| = 2*L57 (List.ofFn v):=by
 have hlist : ∀ L : List (P2),
   (L.map (fun u => (L.map (fun w => |L0 u w|)).sum)).sum=2*L57 L:=by
  intro L
  induction L with
  | nil => simp [L57]
  | cons u rest ih =>
   simp only [List.map_cons,List.sum_cons,L57];have hself : |L0 u u| = 0:=by rw [show L0 u u=0 by simp [L0];ring,abs_zero]
   have hsym : ∀ w : P2,|L0 w u| = |L0 u w| := fun w => by
    rw [show L0 w u=-L0 u w by simp [L0];ring,abs_neg]
   have hrest : (rest.map (fun a => |L0 a u| + (rest.map (fun w => |L0 a w|)).sum)).sum =
     (rest.map (fun w => |L0 u w|)).sum +
     (rest.map (fun a => (rest.map (fun w => |L0 a w|)).sum)).sum:=by
    have hsplit : ∀ (M : List (P2)) (f g : P2 -> ℝ),
      (M.map (fun a => f a+g a)).sum=(M.map f).sum+(M.map g).sum:=by
     intro M f g;induction M with
     | nil => simp
     | cons x xs ihM => simp only [List.map_cons,List.sum_cons,ihM];ring
    rw [hsplit rest (fun a => |L0 a u|) (fun a => (rest.map (fun w => |L0 a w|)).sum)]
    congr 1;congr 1;apply List.map_congr_left;intro a _;exact hsym a
   rw [hself,zero_add,hrest,ih];ring
 rw [<- hlist (List.ofFn v)];simp only [List.map_ofFn,Function.comp_def,List.sum_ofFn]
lemma polygon_ineq1 {N : ℕ} {P : Fin N -> P2} {v : Fin N -> P2}
  {C : SP} (hK : IsC C) (hC : Cvx ℝ C)
  {c' : ℝ} (hc' : 0 < c') (hvol : vol C=oR c')
  (hP_in : ∀ k : Fin N,P k ∈ C)
  (hv_eq : ∀ k : Fin N,∃ k' : Fin N,v k=P k' - P k)
  (hside : ∀ k : Fin N,C ⊆ {x : P2 | 0<=L0 (v k) (x - P k)})
  (hsupport : ∀ u : P2,∃ a b : Fin N,∑ k : Fin N,max 0 (dot u (v k))<=dot u (P b - P a)) :
  ∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2<=24*c' ^ 2:=by
 set D : SP:={z : P2 | ∃ p ∈ C,∃ q ∈ C,z=p - q};have hD_comp : IsC D:=by
  have heq : D=(fun pq : (P2) × (P2) => pq.1 - pq.2) '' (C ×ˢ C):=by
   ext z;simp only [D,mOp,mem_image,mem_prod]
   exact ⟨by rintro ⟨p,hp,q,hq,rfl⟩;exact ⟨(p,q),⟨hp,hq⟩,rfl⟩,
        by rintro ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩;exact ⟨p,hp,q,hq,rfl⟩⟩
  rw [heq];exact (hK.prod hK).image continuous_sub
 have hD_conv : Cvx ℝ D:=by
  intro z₁ hz₁ z₂ hz₂ s t hs ht hst
  rcases hz₁ with ⟨p₁,hp₁,q₁,hq₁,rfl⟩
  rcases hz₂ with ⟨p₂,hp₂,q₂,hq₂,rfl⟩
  refine ⟨s • p₁+t • p₂,hC hp₁ hp₂ hs ht hst,s • q₁+t • q₂,hC hq₁ hq₂ hs ht hst,?_⟩
  ext <;> simp <;> ring
 have hZ_sub : L56 (List.ofFn v) ⊆ D:=by
  intro z hz
  by_contra hnot
  obtain ⟨f,u,hfu_lt,hfu_gt⟩:=geometric_hahn_banach_point_closed hD_conv hD_comp.isClosed hnot
  set w : P2:=(-f (1,0),-f (0,1));have hdot_f : ∀ x : P2,dot w x=-f x:=fun x => by
   have hx : x=x.1 • ((1 : ℝ),(0 : ℝ))+x.2 • ((0 : ℝ),(1 : ℝ)):=by ext <;> simp
   conv_rhs => rw [hx]
   rw [map_add,map_smul,map_smul];simp only [w,dot,sEm];ring
  have hz_le : ∀ M : List (P2),∀ p ∈ L56 M,
    dot w p<=(M.map (fun e => max 0 (dot w e))).sum:=by
   intro M
   induction M with
   | nil => intro p hp;simp only [L56,mem_singleton_iff] at hp;subst hp;simp [dot]
   | cons e rest ih =>
    intro p hp
    rcases hp with ⟨q,hq,t,ht,rfl⟩
    have h1:=ih q hq;have hdot_add : dot w (q+t • e)=dot w q+t*dot w e:=by simp [dot];ring
    have h2 : t*dot w e<=max 0 (dot w e):=by
     rcases le_total (dot w e) 0 with h | h
     . rw [max_eq_left h];nlinarith [ht.1]
     . rw [max_eq_right h];nlinarith [ht.2]
    simp only [List.map_cons,List.sum_cons];linarith
  have h1 : dot w z <= ∑ k : Fin N,max 0 (dot w (v k)):=by
   have:=hz_le (List.ofFn v) z hz;simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using this
  obtain ⟨a,b,hab⟩:=hsupport w
  have hD_mem : P b - P a ∈ D:=⟨P b,hP_in b,P a,hP_in a,rfl⟩;have h2 : dot w (P b - P a) < -u:=by rw [hdot_f];linarith [hfu_gt (P b - P a) hD_mem]
  have h3 : -u < dot w z:=by rw [hdot_f];linarith
  linarith
 have hsum_abs : ∑ j : Fin N,∑ k : Fin N,|L0 (v j) (v k)| <= 12*c':=by
  rw [L58];have hvolZ : vol (L56 (List.ofFn v))<=oR (6*c') :=
   (mM hZ_sub).trans (rogers_shephard_2d hK hC hc' hvol)
  rw [volume_zonogon] at hvolZ;have hle:=(oRI (by positivity)).mp hvolZ;linarith
 have hpair_le : ∀ j k : Fin N,|L0 (v j) (v k)| <= 2*c':=by
  intro j k
  obtain ⟨j',hj'⟩:=hv_eq j
  obtain ⟨k',hk'⟩:=hv_eq k
  have h1 : 0<=L0 (v j) (P k' - P j):=hside j (hP_in k');have h2 : 0<=L0 (v j) (P k - P j):=hside j (hP_in k);have hdiff : L0 (v j) (v k)=L0 (v j) (P k' - P j) - L0 (v j) (P k - P j):=by
   rw [hk'];simp only [L0,fS,sdS];ring
  have htri : ∀ m : Fin N,L0 (v j) (P m - P j)<=2*c':=by
   intro m
   have hsub : convexHull ℝ ({P j,P j',P m} : SP) ⊆ C :=
    convexHull_min (by intro x hx;rcases hx with rfl | rfl | rfl <;> exact hP_in _) hC
   have hvolT:=mM (μ:=(vol : Measure (P2))) hsub;rw [L15,<- hj',hvol] at hvolT;have hle:=(oRI (lL hc')).mp hvolT;have hnn:=hside j (hP_in m);rw [abs_of_nonneg hnn] at hle;linarith
  rw [hdiff,abs_le];exact ⟨by linarith [htri k],by linarith [htri k']⟩
 calc
  ∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2 <= ∑ j : Fin N,∑ k : Fin N,(2*c') * |L0 (v j) (v k)| := by
    refine fsLe fun j _ => fsLe fun k _ => ?_
    rw [<- sq_abs];have hle:=hpair_le j k;nlinarith [abs_nonneg (L0 (v j) (v k))]
  _ = (2*c') * ∑ j : Fin N,∑ k : Fin N,|L0 (v j) (v k)| := by
    simp only [<- fMs]
  _ <= (2*c')*(12*c'):=mlL hsum_abs (by positivity)
  _ = 24*c' ^ 2:=by ring
lemma ineq2_algebra_sos {α β z : ℝ} (hα : 0 < α) (hαβ : α<=β) (hβ1 : β<=1) (hz : 0<=z) :
   3*(α+β) ^ 2<=4*(max 1 (1+α*(1 - z))) ^ 2*(α+β+α ^ 2*β ^ 2*z ^ 2):=by
 set s : ℝ:=α+β
 by_cases hs : s<=4 / 3
 . have h1 : 1<=max 1 (1+α*(1 - z)):=le_max_left _ _
   have h2 : 1<=(max 1 (1+α*(1 - z))) ^ 2:=by nlinarith
   have h3 : 3*s ^ 2<=4*s:=by nlinarith
   have h4 : 0<=α ^ 2*β ^ 2*z ^ 2:=by positivity
   nlinarith
 . push Not at hs
   have hα_ge : s - 1<=α:=by linarith
   have hαβ_ge : s - 1<=α*β:=by
     have : (1 - α)*(1 - β) >= 0:=mN (by linarith) (by linarith);nlinarith
   by_cases hz1 : 1<=z
   . have h1 : 1<=(max 1 (1+α*(1 - z))) ^ 2:=by
      have:=le_max_left 1 (1+α*(1 - z));nlinarith
     have hsq : (s - 1) ^ 2<=α ^ 2*β ^ 2*z ^ 2:=by
      have ha : (s - 1) ^ 2<=(α*β) ^ 2:=pow_le_pow_left₀ (by linarith) hαβ_ge 2;have hz2 : 1<=z ^ 2:=by nlinarith
      have : (α*β) ^ 2*1<=(α*β) ^ 2*z ^ 2:=mlL hz2 (sQ _);nlinarith [show α ^ 2*β ^ 2*z ^ 2=(α*β) ^ 2*z ^ 2 by ring]
     have hsos : 3*s ^ 2<=4*(s+(s - 1) ^ 2):=by nlinarith [sQ (s - 2)]
     nlinarith
   . push Not at hz1
     set a : ℝ:=s - 1;set w : ℝ:=1 - z;have ha0 : 0 < a:=by simp only [a];linarith
     have ha1 : a<=1:=by simp only [a,s];linarith
     have hw0 : 0 < w:=by simp only [w];linarith
     have hw1 : w<=1:=by simp only [w];linarith
     have hM_ge : 1+a*w<=max 1 (1+α*(1 - z)):=by
      calc 1+a*w<=1+α*(1 - z):=by simp only [w];nlinarith
       _ <= max 1 (1+α*(1 - z)):=le_max_right _ _
     have hM_sq : (1+a*w) ^ 2<=(max 1 (1+α*(1 - z))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_ge 2
     have hbr_ge : (1+a)+a ^ 2*(1 - w) ^ 2<=α+β+α ^ 2*β ^ 2*z ^ 2:=by
      have ha_sq : a ^ 2<=(α*β) ^ 2:=pow_le_pow_left₀ (lL ha0) hαβ_ge 2;have hz_eq : (1 - w) ^ 2=z ^ 2:=by simp only [w];ring
      rw [hz_eq];have : a ^ 2*z ^ 2<=(α*β) ^ 2*z ^ 2:=mlR ha_sq (sQ z);have h1a : 1+a=α+β:=by simp only [a,s];ring
      nlinarith [show α ^ 2*β ^ 2*z ^ 2=(α*β) ^ 2*z ^ 2 by ring]
     have hsos : 3*(1+a) ^ 2<=4*(1+a*w) ^ 2*((1+a)+a ^ 2*(1 - w) ^ 2):=by
      set x : ℝ:=(1 - a)*w+a*w ^ 2;have hid : 4*(1+a*w) ^ 2*((1+a)+a ^ 2*(1 - w) ^ 2) - 3*(1+a) ^ 2 =
        (1 - a) ^ 2+4*a*w*(2+2*a ^ 2+a*(1 - a)*w)+4*a ^ 2*x ^ 2:=by
       simp only [x];ring
      have hpos : 0<=(1 - a) ^ 2+4*a*w*(2+2*a ^ 2+a*(1 - a)*w)+4*a ^ 2*x ^ 2:=by
       have h1 : 0<=2+2*a ^ 2+a*(1 - a)*w :=
        add_nonneg (add_nonneg (by norm_num) (mN (by norm_num) (sQ a)))
         (mN (mN (lL ha0) (by linarith)) (lL hw0))
       have h2 : 0<=4*a*w*(2+2*a ^ 2+a*(1 - a)*w) :=
        mN (mN (mN (by norm_num) (lL ha0)) (lL hw0)) h1
       have h3 : 0<=4*a ^ 2*x ^ 2 :=
        mN (mN (by norm_num) (sQ a)) (sQ x)
       linarith [sQ (1 - a)]
      linarith
     have h1a : s=1+a:=by simp only [a];ring
     have hbr_ge' : (1+a)+a ^ 2*(1 - w) ^ 2<=(1+a)+α ^ 2*β ^ 2*z ^ 2:=by
      linarith [hbr_ge,h1a]
     rw [h1a];exact lT hsos (mul_le_mul (mlL hM_sq (by norm_num)) hbr_ge'
      (by positivity) (by positivity))
lemma L59 {C : SP} (hK : IsC C) (hC : Cvx ℝ C)
  {c' H u₁ u₂ v₁ v₂ x₁ x₂ x₃ x₄ xstar : ℝ}
  (hH : 0 < H) (hvol : vol C=oR c')
  (hu : 0<=u₁ /\ u₁<=u₂ /\ u₂<=H) (hv : 0<=v₁ /\ v₁<=v₂ /\ v₂<=H)
  (h00 : ((0 : ℝ),(0 : ℝ)) ∈ C) (h10 : ((1 : ℝ),(0 : ℝ)) ∈ C)
  (hx1 : (x₁,u₁) ∈ C) (hx2 : (x₂,u₂) ∈ C) (hxs : (xstar,H) ∈ C)
  (hx3 : (x₃,v₂) ∈ C) (hx4 : (x₄,v₁) ∈ C) :
  ((1+x₁)*u₁+(x₁+x₂)*(u₂ - u₁)+(x₂+xstar)*(H - u₂)) -
  ((0+x₄)*v₁+(x₄+x₃)*(v₂ - v₁)+(x₃+xstar)*(H - v₂))<=2*c':=by
 set pwl : ℝ -> ℝ -> ℝ -> ℝ -> ℝ -> ℝ -> ℝ -> ℝ:=fun a b c'0 d0 d1 d2 y =>
  if y<=a then d0+(if a=0 then 0 else (y / a)*(d1 - d0))
  else if y<=b then d1+(if b=a then 0 else ((y - a) / (b - a))*(d2 - d1))
  else d2+(if c'0=b then 0 else ((y - b) / (c'0 - b))*(xstar - d2))
 set R : ℝ -> ℝ:=pwl u₁ u₂ H 1 x₁ x₂;set L : ℝ -> ℝ:=pwl v₁ v₂ H 0 x₄ x₃;have hmem_pwl : ∀ a b d0 d1 d2 : ℝ,0<=a -> a<=b -> b<=H →
    (d0,0) ∈ C -> (d1,a) ∈ C -> (d2,b) ∈ C →
    ∀ y ∈ Icc (0 : ℝ) H,(pwl a b H d0 d1 d2 y,y) ∈ C:=by
  intro a b d0 d1 d2 ha hab hbH hp0 hp1 hp2 y hy
  simp only [pwl]
  split_ifs with h1 ha0 h2 hba hHb
  . have : y=0:=le_antisymm (by linarith) hy.1
    subst this;simpa using hp0
  . have ha_pos : 0 < a:=lt_of_le_of_ne ha (Ne.symm ha0)
    set t : ℝ:=y / a;have ht0 : 0<=t:=dN hy.1 (lL ha_pos);have ht1 : t<=1:=(div_le_one ha_pos).mpr h1;have hcomb:=hC hp0 hp1 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    convert hcomb using 1
    ext
    . simp only [fA,smF,sEm,t];ring
    . simp only [sdA,smS,sEm,t,mul_zero,zero_add]
      exact (div_mul_cancel₀ y ha0).symm
  . have : y=a:=le_antisymm (by linarith) (lL (not_le.mp h1))
    subst this;simpa using hp1
  . have hba_pos : 0 < b - a:=sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
    set t : ℝ:=(y - a) / (b - a);have ht0 : 0<=t:=dN (by linarith [not_le.mp h1]) (lL hba_pos);have ht1 : t<=1:=(div_le_one hba_pos).mpr (by linarith);have hcomb:=hC hp1 hp2 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    convert hcomb using 1
    ext
    . simp only [fA,smF,sEm,t];ring
    . simp only [sdA,smS,sEm,t]
      field_simp [nG hba_pos];ring
  . have : y=H:=le_antisymm hy.2 (by linarith [not_le.mp h2])
    subst this;simpa [hHb] using hp2
  . have hHb_pos : 0 < H - b:=sub_pos.mpr (lt_of_le_of_ne hbH (Ne.symm hHb))
    set t : ℝ:=(y - b) / (H - b);have ht0 : 0<=t:=dN (by linarith [not_le.mp h2]) (lL hHb_pos);have ht1 : t<=1:=(div_le_one hHb_pos).mpr (by linarith [hy.2]);have hcomb:=hC hp2 hxs (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    convert hcomb using 1
    ext
    . simp only [fA,smF,sEm,t];ring
    . simp only [sdA,smS,sEm,t]
      field_simp [nG hHb_pos];ring
 have hR_in : ∀ y ∈ Icc (0 : ℝ) H,(R y,y) ∈ C :=
  hmem_pwl u₁ u₂ 1 x₁ x₂ hu.1 hu.2.1 hu.2.2 h10 hx1 hx2
 have hL_in : ∀ y ∈ Icc (0 : ℝ) H,(L y,y) ∈ C :=
  hmem_pwl v₁ v₂ 0 x₄ x₃ hv.1 hv.2.1 hv.2.2 h00 hx4 hx3
 have hint_pwl : ∀ a b d0 d1 d2 : ℝ,0<=a -> a<=b -> b<=H →
    IntegrableOn (pwl a b H d0 d1 d2) (Icc 0 H) vol /\
    ∫ y in (0 : ℝ)..H,pwl a b H d0 d1 d2 y =
      ((d0+d1)*a+(d1+d2)*(b - a)+(d2+xstar)*(H - b)) / 2:=by
  intro a b d0 d1 d2 ha hab hbH
  have hint_lin : ∀ p q m k : ℝ,p<=q →
      (IntervalIntegrable (fun y => m*y+k) vol p q) /\
      ∫ y in p..q,(m*y+k)=((m*p+k)+(m*q+k))*(q - p) / 2:=by
    intro p q m k _
    have hcont : Cnt (fun y : ℝ => m*y+k):=by fun_prop
    refine ⟨hcont.intervalIntegrable p q,?_⟩
    have hderiv : ∀ y ∈ uIcc p q,
       HasDerivAt (fun y : ℝ => m / 2*y ^ 2+k*y) (m*y+k) y:=by
      intro y _
      have h1:=HasDerivAt.const_mul (m / 2) (hasDerivAt_pow 2 y);have h2:=HasDerivAt.const_mul k (hasDerivAt_id y)
      refine (h1.add h2).congr_deriv ?_
      simp only [cON,Nat.reduceSub,pow_one,mul_one];ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable p q)];ring
  have h1 : IntervalIntegrable (pwl a b H d0 d1 d2) vol 0 a /\
      ∫ y in (0 : ℝ)..a,pwl a b H d0 d1 d2 y=(d0+d1)*a / 2:=by
    rcases eL ha with rfl | ha_pos
    . simp
    . have hcongr : EqOn (pwl a b H d0 d1 d2) (fun y => ((d1 - d0) / a)*y+d0) (uIoc 0 a):=by
       intro y hy
       rw [uIoc_of_le ha] at hy;simp only [pwl,hy.2,↓reduceIte,nG ha_pos];ring
      have hl:=hint_lin 0 a ((d1 - d0) / a) d0 ha
      refine ⟨hl.1.congr hcongr.symm,?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => hcongr hy),hl.2]
      field_simp [nG ha_pos];ring
  have h2 : IntervalIntegrable (pwl a b H d0 d1 d2) vol a b /\
      ∫ y in a..b,pwl a b H d0 d1 d2 y=(d1+d2)*(b - a) / 2:=by
    rcases eL hab with rfl | hab_pos
    . simp
    . have hcongr : EqOn (pwl a b H d0 d1 d2)
        (fun y => ((d2 - d1) / (b - a))*y+(d1 - a*(d2 - d1) / (b - a))) (uIoc a b):=by
       intro y hy
       rw [uIoc_of_le hab] at hy;simp only [pwl,show ¬ y<=a from not_le.mpr hy.1,hy.2,↓reduceIte,
        nG hab_pos]
       field_simp [sub_ne_zero.mpr (nG hab_pos)];ring
      have hl:=hint_lin a b ((d2 - d1) / (b - a)) (d1 - a*(d2 - d1) / (b - a)) hab
      refine ⟨hl.1.congr hcongr.symm,?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => hcongr hy),hl.2]
      field_simp [sub_ne_zero.mpr (nG hab_pos)];ring
  have h3 : IntervalIntegrable (pwl a b H d0 d1 d2) vol b H /\
      ∫ y in b..H,pwl a b H d0 d1 d2 y=(d2+xstar)*(H - b) / 2:=by
    rcases eL hbH with rfl | hbH_pos
    . simp
    . have hcongr : EqOn (pwl a b H d0 d1 d2)
        (fun y => ((xstar - d2) / (H - b))*y+(d2 - b*(xstar - d2) / (H - b))) (uIoc b H):=by
       intro y hy
       rw [uIoc_of_le hbH] at hy;simp only [pwl,show ¬ y<=a from not_le.mpr (lt_of_le_of_lt hab hy.1),
        show ¬ y<=b from not_le.mpr hy.1,↓reduceIte,nG hbH_pos]
       field_simp [sub_ne_zero.mpr (nG hbH_pos)];ring
      have hl:=hint_lin b H ((xstar - d2) / (H - b)) (d2 - b*(xstar - d2) / (H - b)) hbH
      refine ⟨hl.1.congr hcongr.symm,?_⟩
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => hcongr hy),hl.2]
      field_simp [sub_ne_zero.mpr (nG hbH_pos)];ring
  have h12 : IntervalIntegrable (pwl a b H d0 d1 d2) vol 0 b:=h1.1.trans h2.1;have h123 : IntervalIntegrable (pwl a b H d0 d1 d2) vol 0 H:=h12.trans h3.1
  refine ⟨?_,?_⟩
  . exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (lL hH)).mp h123).congr_set_ae Ioc_ae_eq_Icc.symm
  . rw [<- intervalIntegral.integral_add_adjacent_intervals h12 h3.1,
      <- intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,h1.2,h2.2,h3.2]
    ring
 have hR_int:=hint_pwl u₁ u₂ 1 x₁ x₂ hu.1 hu.2.1 hu.2.2;have hL_int:=hint_pwl v₁ v₂ 0 x₄ x₃ hv.1 hv.2.1 hv.2.2;have hslice_le : ∀ y ∈ Icc (0 : ℝ) H,oR (R y - L y)<=vol {x : ℝ | (x,y) ∈ C} := by
  intro y hy
  rw [<- Real.volume_Icc]
  refine mM (fun x hx => ?_)
  have hR:=hR_in y hy;have hL:=hL_in y hy
  rcases eL (lT hx.1 hx.2) with hEq | hLt
  . have : x=L y:=le_antisymm (by linarith [hx.2]) hx.1
    rwa [this]
  . set t : ℝ:=(x - L y) / (R y - L y)
    have ht0 : 0<=t:=dN (sub_nonneg.mpr hx.1) (sub_nonneg.mpr (lL hLt));have ht1 : t<=1:=(div_le_one (sub_pos.mpr hLt)).mpr (by linarith [hx.2]);have hcomb:=hC hL hR (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t);change (x,y) ∈ C
    convert hcomb using 1
    ext
    . simp only [fA,smF,sEm,t];field_simp [sub_ne_zero.mpr (nG hLt)];ring
    . simp only [sdA,smS,sEm];ring
 have hvol_swap : vol C = ∫⁻ y : ℝ,vol {x : ℝ | (x,y) ∈ C} := by
  have hsw : vol C=vol ((fun p : P2 => (p.2,p.1)) '' C):=(L8 C).symm
  have hm_sw : MeaS ((fun p : P2 => (p.2,p.1)) '' C):=by
    have : (fun p : P2 => (p.2,p.1)) '' C=(fun p : P2 => (p.2,p.1)) ⁻¹' C:=by
      ext ⟨a,b⟩;simp only [mem_image,mem_preimage,Prod.exists,Prod.mk.injEq]
      exact ⟨by rintro ⟨u,v,huv,rfl,rfl⟩;exact huv,fun h => ⟨b,a,h,rfl,rfl⟩⟩
    rw [this];exact (continuous_snd.prodMk continuous_fst).measurable hK.isClosed.measurableSet
  rw [hsw,Measure.volume_eq_prod,Measure.prod_apply hm_sw];congr 1;ext y;congr 1;ext x;simp only [mem_preimage,mem_image,mOp,Prod.exists,Prod.mk.injEq];exact ⟨by rintro ⟨u,v,huv,rfl,rfl⟩;exact huv,fun h => ⟨x,y,h,rfl,rfl⟩⟩
 have hInt_diff : IntegrableOn (fun y => R y - L y) (Icc 0 H) vol:=hR_int.1.sub hL_int.1
 have hInt_pos : IntegrableOn (fun y => max 0 (R y - L y)) (Icc 0 H) vol :=
  (integrableOn_const (C:=(0 : ℝ)) (hs:=by rw [Real.volume_Icc];exact oRT)).sup hInt_diff
 have hlint_le : oR (∫ y in Icc (0 : ℝ) H,max 0 (R y - L y))<=oR c':=by
  rw [ofReal_integral_eq_lintegral_ofReal hInt_pos (ae_of_all _ fun y => le_max_left 0 _),
    <- hvol,hvol_swap,<- lintegral_indicator measurableSet_Icc]
  refine lintegral_mono (fun y => ?_)
  by_cases hy : y ∈ Icc (0 : ℝ) H
  . rw [indicator_of_mem hy]
    by_cases hpos : 0<=R y - L y
    . rw [max_eq_right hpos];exact hslice_le y hy
    . rw [max_eq_left (lL (not_le.mp hpos)),oR0];exact bot_le
  . rw [indicator_of_notMem hy];exact bot_le
 have hc'_nn : 0<=c':=by
  by_contra hlt;push Not at hlt
  have h0 : oR c'=0:=ENNReal.ofReal_of_nonpos (lL hlt);have htri : convexHull ℝ ({((0 : ℝ),(0 : ℝ)),(1,0),(xstar,H)} : SP) ⊆ C :=
    convexHull_min (by intro p hp;rcases hp with rfl | rfl | rfl <;> assumption) hC
  have hvolT:=mM (μ:=(vol : Measure (P2))) htri;rw [L15,hvol,h0] at hvolT;have hcr : |L0 ((1,(0 : ℝ)) - (0,0)) ((xstar,H) - (0,0))| = H:=by
    simp [L0,aOp hH]
  rw [hcr] at hvolT;have hpos : 0 < oR (H / 2):=oRp.mpr (by linarith);exact not_lt_of_ge hvolT hpos
 have hreal_le : ∫ y in Icc (0 : ℝ) H,max 0 (R y - L y)<=c' :=
  (oRI hc'_nn).mp hlint_le
 have hmono_int : ∫ y in Icc (0 : ℝ) H,(R y - L y) <= ∫ y in Icc (0 : ℝ) H,max 0 (R y - L y) :=
  setIntegral_mono_on hInt_diff hInt_pos measurableSet_Icc (fun y _ => le_max_right 0 _)
 have heval_int : ∫ y in Icc (0 : ℝ) H,(R y - L y) =
    (((1+x₁)*u₁+(x₁+x₂)*(u₂ - u₁)+(x₂+xstar)*(H - u₂)) -
     ((0+x₄)*v₁+(x₄+x₃)*(v₂ - v₁)+(x₃+xstar)*(H - v₂))) / 2:=by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,<- intervalIntegral.integral_of_le (lL hH),
    intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (lL hH)).mpr
       (hR_int.1.mono_set Ioc_subset_Icc_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (lL hH)).mpr
       (hL_int.1.mono_set Ioc_subset_Icc_self)),
    hR_int.2,hL_int.2]
  ring
 linarith
lemma polygon_ineq2_norm {N : ℕ} (hN : 3<=N) {P' v' : Fin N -> P2}
   {C' : SP} (hC'_comp : IsC C') (hC'_conv : Cvx ℝ C')
   {c0 : ℝ} (hc0 : 0 < c0) (hC'_vol : vol C'=oR c0)
   (hP'_in : ∀ k : Fin N,P' k ∈ C')
   (hv'_eq : ∀ k : Fin N,v' k=P' ⟨(k.val+1) % N,mLd _ (by omega)⟩ - P' k)
   (hside' : ∀ k : Fin N,C' ⊆ {x : P2 | 0<=L0 (v' k) (x - P' k)})
   (hsupport' : ∀ u' : P2,∃ a b : Fin N,∑ k : Fin N,max 0 (dot u' (v' k))<=dot u' (P' b - P' a))
   (m : Fin N) (hvm' : v' m=(1,0)) (hPm' : P' m=(0,0))
   (hPm1' : P' ⟨(m.val+1) % N,mLd _ (by omega)⟩=(1,0))
   (hC'_y_nn : ∀ x ∈ C',0<=x.2) :
   (∑ k : Fin N,(L0 (v' m) (v' k)) ^ 2) ^ 2 <=
     (8 / 3)*c0 ^ 2 * ∑ j : Fin N,∑ k : Fin N,(L0 (v' j) (v' k)) ^ 2:=by
 set nxt : Fin N -> Fin N:=fun k => ⟨(k.val+1) % N,mLd _ (by omega)⟩
 set prv : Fin N -> Fin N:=fun k => ⟨(k.val+N - 1) % N,mLd _ (by omega)⟩
 let hnxt_equiv : Equiv.Perm (Fin N) :=
   { toFun:=nxt
     invFun:=prv
     left_inv:=fun k => by
       ext;simp only [nxt,prv]
       have hk:=k.isLt
       by_cases h : k.val+1 < N
       . rw [mLt h]
         have : k.val+1+N - 1=N+k.val:=by omega
         rw [this,aMl,mLt hk]
       . have h1 : k.val+1=N:=by omega
         rw [h1,Nat.mod_self,zero_add,mLt (by omega)];omega
     right_inv:=fun k => by
       ext;simp only [nxt,prv]
       have hk:=k.isLt
       by_cases h : k.val=0
       . have hmod : (k.val+N - 1) % N=N - 1:=by
          rw [h,zero_add];exact mLt (by omega)
         rw [hmod,show N - 1+1=N by omega,Nat.mod_self,h]
       . have hmod : (k.val+N - 1) % N=k.val - 1:=by
          rw [show k.val+N - 1=N+(k.val - 1) by omega,aMl];exact mLt (by omega)
         rw [hmod,show k.val - 1+1=k.val by omega,mLt hk] }
 have hsum_y_zero : ∑ k : Fin N,(v' k).2=0:=by
   have h1 : ∑ k : Fin N,(v' k).2 = ∑ k : Fin N,(P' (hnxt_equiv k)).2 - ∑ k : Fin N,(P' k).2:=by
     rw [<- Finset.sum_sub_distrib]
     refine fsCg rfl fun k _ => ?_
     rw [hv'_eq k];rfl
   rw [h1,Equiv.sum_comp hnxt_equiv (fun k => (P' k).2),sub_self]
 have hcr_m : ∀ k : Fin N,L0 (v' m) (v' k)=(v' k).2:=fun k => by
   rw [hvm'];simp [L0]
 simp_rw [hcr_m];have huniv_ne : (fU : Finset (Fin N)).Nonempty:=⟨m,fmU m⟩
 obtain ⟨k_top,_,hk_top_max⟩:=Finset.exists_max_image fU (fun k : Fin N => (P' k).2) huniv_ne
 set H : ℝ:=(P' k_top).2;have hP'_y_bounds : ∀ k : Fin N,0<=(P' k).2 /\ (P' k).2<=H:=fun k =>
   ⟨hC'_y_nn (P' k) (hP'_in k),hk_top_max k (fmU k)⟩
 have hH_nn : 0<=H:=(hP'_y_bounds k_top).1
 rcases eL hH_nn with hH0 | hH_pos
 . have hall0 : ∀ k : Fin N,(v' k).2=0:=fun k => by
     have h1:=hP'_y_bounds k;have h2:=hP'_y_bounds (nxt k);rw [hv'_eq k];change (P' (nxt k)).2 - (P' k).2=0;linarith
   simp only [hall0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero];positivity
 have hnot_all0 : ∃ k : Fin N,(v' k).2 ≠ 0:=by
   by_contra hall
   push Not at hall;have hstep : ∀ d : ℕ,(P' ⟨(m.val+d) % N,mLd _ (by omega)⟩).2=0:=by
     intro d
     induction d with
     | zero =>
       have : (⟨(m.val+0) % N,mLd _ (by omega)⟩ : Fin N)=m:=by
         ext;simp [mLt m.isLt]
       rw [this,hPm']
     | succ d ih =>
       set k0 : Fin N:=⟨(m.val+d) % N,mLd _ (by omega)⟩;have hnxt_eq : nxt k0=⟨(m.val+(d+1)) % N,mLd _ (by omega)⟩:=by
         ext;simp only [nxt,k0];rw [Nat.mod_add_mod,add_assoc]
       have hv0:=hall k0;rw [hv'_eq k0] at hv0;have hnxt' : (⟨(k0.val+1) % N,mLd _ (by omega)⟩ : Fin N)=nxt k0:=rfl;rw [hnxt',hnxt_eq] at hv0;change (P' ⟨(m.val+(d+1)) % N,_⟩).2 - (P' k0).2=0 at hv0;linarith
   set d0 : ℕ:=(k_top.val+N - m.val) % N;have hk_eq : (⟨(m.val+d0) % N,mLd _ (by omega)⟩ : Fin N)=k_top:=by
     ext;simp only [d0]
     have hm:=m.isLt;have hk:=k_top.isLt;rw [Nat.add_mod_mod];have : m.val+(k_top.val+N - m.val)=N+k_top.val:=by omega
     rw [this,aMl,mLt hk]
   have h0:=hstep d0;rw [hk_eq] at h0;linarith
 set S_pos : Finset (Fin N):=fU.filter (fun k => 0 < (v' k).2)
 set S_neg : Finset (Fin N):=fU.filter (fun k => (v' k).2 < 0)
 have hSpos_ne : S_pos.Nonempty:=by
   by_contra hemp
   rw [Finset.not_nonempty_iff_eq_empty] at hemp;have hle0 : ∀ k : Fin N,(v' k).2<=0:=fun k => by
     by_contra hlt;push Not at hlt
     have : k ∈ S_pos:=fmF.mpr ⟨fmU k,hlt⟩;rw [hemp] at this;exact Finset.notMem_empty k this
   obtain ⟨k0,hk0⟩:=hnot_all0
   have hlt0 : (v' k0).2 < 0:=lt_of_le_of_ne (hle0 k0) hk0;have hsum_neg : ∑ k : Fin N,(v' k).2 < 0:=by
     have:=Finset.sum_lt_sum (fun k _ => hle0 k) ⟨k0,fmU k0,hlt0⟩
     simpa using this
   linarith
 have hSneg_ne : S_neg.Nonempty:=by
   by_contra hemp
   rw [Finset.not_nonempty_iff_eq_empty] at hemp;have hge0 : ∀ k : Fin N,0<=(v' k).2:=fun k => by
     by_contra hlt;push Not at hlt
     have : k ∈ S_neg:=fmF.mpr ⟨fmU k,hlt⟩;rw [hemp] at this;exact Finset.notMem_empty k this
   obtain ⟨k0,hk0⟩:=hnot_all0
   have hgt0 : 0 < (v' k0).2:=lt_of_le_of_ne (hge0 k0) (Ne.symm hk0);have hsum_pos : 0 < ∑ k : Fin N,(v' k).2:=by
     have:=Finset.sum_lt_sum (fun k _ => hge0 k) ⟨k0,fmU k0,hgt0⟩
     simpa using this
   linarith
 obtain ⟨p,hp_mem,hp_max⟩:=Finset.exists_max_image S_pos (fun k => (v' k).2) hSpos_ne
 obtain ⟨q,hq_mem,hq_max⟩:=Finset.exists_max_image S_neg (fun k => -(v' k).2) hSneg_ne
 have hp_pos : 0 < (v' p).2:=(fmF.mp hp_mem).2;have hq_neg : (v' q).2 < 0:=(fmF.mp hq_mem).2;have hpm : p ≠ m:=fun h => by rw [h,hvm'] at hp_pos;norm_num at hp_pos
 have hqm : q ≠ m:=fun h => by rw [h,hvm'] at hq_neg;norm_num at hq_neg
 have hpq : p ≠ q:=fun h => by rw [h] at hp_pos;linarith
 have hsum_pos_le : ∑ k : Fin N,max (0 : ℝ) (v' k).2<=H:=by
   obtain ⟨a,b,hab⟩:=hsupport' (0,1)
   have hdot : ∀ w : P2,dot (0,1) w=w.2:=fun w => by simp [dot]
   simp_rw [hdot] at hab;have ha:=(hP'_y_bounds a).1;have hb:=(hP'_y_bounds b).2;change ∑ k : Fin N,max (0 : ℝ) (v' k).2<=(P' b).2 - (P' a).2 at hab;linarith
 have hsum_neg_le : ∑ k : Fin N,max (0 : ℝ) (-(v' k).2)<=H:=by
   obtain ⟨a,b,hab⟩:=hsupport' (0,-1)
   have hdot : ∀ w : P2,dot (0,-1) w=-w.2:=fun w => by simp [dot]
   simp_rw [hdot] at hab;have ha:=(hP'_y_bounds a).2;have hb:=(hP'_y_bounds b).1;change ∑ k : Fin N,max (0 : ℝ) (-(v' k).2)<=-((P' b).2 - (P' a).2) at hab;linarith
 set α : ℝ:=(v' p).2 / H;set β : ℝ:=(-(v' q).2) / H;have hα_pos : 0 < α:=dP hp_pos hH_pos;have hβ_pos : 0 < β:=dP (neg_pos.mpr hq_neg) hH_pos;have hα_le1 : α<=1:=by
   rw [div_le_one hH_pos];have hle : max (0 : ℝ) (v' p).2 <= ∑ k : Fin N,max (0 : ℝ) (v' k).2 :=
     fsS (f:=fun k => max (0 : ℝ) (v' k).2) (fun k _ => le_max_left 0 _) (fmU p)
   rw [max_eq_right (lL hp_pos)] at hle;linarith
 have hβ_le1 : β<=1:=by
   rw [div_le_one hH_pos];have hle : max (0 : ℝ) (-(v' q).2) <= ∑ k : Fin N,max (0 : ℝ) (-(v' k).2) :=
     fsS (f:=fun k => max (0 : ℝ) (-(v' k).2)) (fun k _ => le_max_left 0 _) (fmU q)
   rw [max_eq_right (by linarith)] at hle;linarith
 set sm : ℝ:=∑ k : Fin N,(v' k).2 ^ 2;have hsm_nn : 0<=sm:=fsNn fun k _ => sQ _
 have hsm_le : sm<=(α+β)*H ^ 2:=by
   have hpt : ∀ k : Fin N,(v' k).2 ^ 2<=(v' p).2*max 0 (v' k).2+(-(v' q).2)*max 0 (-(v' k).2):=by
     intro k
     rcases lt_trichotomy (v' k).2 0 with hk | hk | hk
     . have hle : -(v' k).2<=-(v' q).2:=hq_max k (fmF.mpr ⟨fmU k,hk⟩)
       rw [max_eq_left (lL hk),max_eq_right (by linarith : 0<=-(v' k).2)];nlinarith
     . rw [hk];simp
     . have hle : (v' k).2<=(v' p).2:=hp_max k (fmF.mpr ⟨fmU k,hk⟩)
       rw [max_eq_right (lL hk),max_eq_left (by linarith : -(v' k).2<=0)];nlinarith
   calc sm <= ∑ k : Fin N,((v' p).2*max 0 (v' k).2+(-(v' q).2)*max 0 (-(v' k).2)) :=
         fsLe fun k _ => hpt k
     _ = (v' p).2 * ∑ k : Fin N,max 0 (v' k).2+(-(v' q).2) * ∑ k : Fin N,max 0 (-(v' k).2):=by
         rw [fsAd,<- fMs,<- fMs]
     _ <= (v' p).2*H+(-(v' q).2)*H:=add_le_add
         (mlL hsum_pos_le (lL hp_pos))
         (mlL hsum_neg_le (by linarith))
     _ = (α+β)*H ^ 2:=by simp only [α,β];field_simp [nG hH_pos]
 set x₁ : ℝ:=(P' p).1;set u₁ : ℝ:=(P' p).2;set x₂ : ℝ:=(P' (nxt p)).1;set u₂ : ℝ:=(P' (nxt p)).2;set x₃ : ℝ:=(P' q).1;set v₂ : ℝ:=(P' q).2;set x₄ : ℝ:=(P' (nxt q)).1;set v₁ : ℝ:=(P' (nxt q)).2;set xstar : ℝ:=(P' k_top).1;have hu2_sub : u₂ - u₁=α*H:=by
   have : (v' p).2=u₂ - u₁:=by rw [hv'_eq p];rfl
   simp only [α];field_simp [nG hH_pos];linarith
 have hv2_sub : v₂ - v₁=β*H:=by
   have : (v' q).2=v₁ - v₂:=by rw [hv'_eq q];rfl
   simp only [β];field_simp [nG hH_pos];linarith
 have hdx_p : (v' p).1=x₂ - x₁:=by rw [hv'_eq p];rfl
 have hdx_q : (v' q).1=x₄ - x₃:=by rw [hv'_eq q];rfl
 set mp : ℝ:=(v' p).1 / (α*H);set mq : ℝ:=(-(v' q).1) / (β*H);have hvp1 : (v' p).1=mp*(α*H):=by
   simp only [mp];rw [div_mul_cancel₀ _ (nG (mP hα_pos hH_pos))]
 have hvq1 : (v' q).1=-(mq*(β*H)):=by
   simp only [mq];rw [div_mul_cancel₀ _ (nG (mP hβ_pos hH_pos))];ring
 have hvp2 : (v' p).2=α*H:=by
   simp only [α];rw [div_mul_cancel₀ _ (nG hH_pos)]
 have hvq2 : (v' q).2=-(β*H):=by
   simp only [β];rw [div_mul_cancel₀ _ (nG hH_pos)];ring
 set Z : ℝ:=(mq - mp)*H;have hcr_pq : L0 (v' p) (v' q)=α*β*H*Z:=by
   simp only [L0,hvp1,hvp2,hvq1,hvq2,Z];ring
 set δ₁ : ℝ:=x₁ - mp*u₁ - 1;set δ₂ : ℝ:=x₁+mp*(H - u₁) - xstar;set η₁ : ℝ:=mq*v₂ - x₃;set η₂ : ℝ:=xstar - (x₃+mq*(H - v₂));have hδ1 : 0<=δ₁:=by
   have h : 0<=L0 (v' p) (P' (nxt m) - P' p):=hside' p (hP'_in (nxt m));rw [hPm1'] at h;have heq : L0 (v' p) ((1,0) - P' p)=(α*H)*δ₁:=by
     simp only [L0,fS,sdS,hvp1,hvp2,δ₁,x₁,u₁];ring
   rw [heq] at h;exact nonneg_of_mul_nonneg_right h (mP hα_pos hH_pos)
 have hδ2 : 0<=δ₂:=by
   have h : 0<=L0 (v' p) (P' k_top - P' p):=hside' p (hP'_in k_top);have heq : L0 (v' p) (P' k_top - P' p)=(α*H)*δ₂:=by
     simp only [L0,fS,sdS,hvp1,hvp2,δ₂,x₁,u₁,xstar,H];ring
   rw [heq] at h;exact nonneg_of_mul_nonneg_right h (mP hα_pos hH_pos)
 have hη1 : 0<=η₁:=by
   have h : 0<=L0 (v' q) (P' m - P' q):=hside' q (hP'_in m);rw [hPm'] at h;have heq : L0 (v' q) ((0,0) - P' q)=(β*H)*η₁:=by
     simp only [L0,fS,sdS,hvq1,hvq2,η₁,x₃,v₂];ring
   rw [heq] at h;exact nonneg_of_mul_nonneg_right h (mP hβ_pos hH_pos)
 have hη2 : 0<=η₂:=by
   have h : 0<=L0 (v' q) (P' k_top - P' q):=hside' q (hP'_in k_top);have heq : L0 (v' q) (P' k_top - P' q)=(β*H)*η₂:=by
     simp only [L0,fS,sdS,hvq1,hvq2,η₂,x₃,v₂,xstar,H];ring
   rw [heq] at h;exact nonneg_of_mul_nonneg_right h (mP hβ_pos hH_pos)
 have hslice:=L59 hC'_comp hC'_conv hH_pos hC'_vol
   ⟨(hP'_y_bounds p).1,by linarith [mP hα_pos hH_pos],(hP'_y_bounds (nxt p)).2⟩
   ⟨(hP'_y_bounds (nxt q)).1,by linarith [mP hβ_pos hH_pos],(hP'_y_bounds q).2⟩
   (hPm' ▸ hP'_in m) (hPm1' ▸ hP'_in (nxt m))
   (hP'_in p) (hP'_in (nxt p)) (hP'_in k_top) (hP'_in q) (hP'_in (nxt q))
 have hx1_eq : x₁=1+δ₁+mp*u₁:=by simp only [δ₁];ring
 have hx2_eq : x₂=1+δ₁+mp*u₂:=by
   have : x₂=x₁+mp*(u₂ - u₁):=by rw [hu2_sub,<- hvp1,hdx_p];ring
   rw [this,hx1_eq];ring
 have hx3_eq : x₃=-η₁+mq*v₂:=by simp only [η₁];ring
 have hx4_eq : x₄=-η₁+mq*v₁:=by
   have : x₄=x₃ - mq*(v₂ - v₁):=by rw [hv2_sub,<- neg_neg (mq*(β*H)),<- hvq1,hdx_q];ring
   rw [this,hx3_eq];ring
 have hxs_p : xstar=1+δ₁+mp*H - δ₂:=by simp only [δ₁,δ₂];ring
 have hxs_q : xstar=-η₁+mq*H+η₂:=by simp only [η₁,η₂];ring
 have hsum_d2h2 : δ₂+η₂=1+δ₁+η₁ - Z:=by simp only [δ₁,δ₂,η₁,η₂,Z];ring
 have hR_id : (1+x₁)*u₁+(x₁+x₂)*(u₂ - u₁)+(x₂+xstar)*(H - u₂) =
     2*H+mp*H ^ 2+δ₁*(2*H - u₁) - δ₂*(H - u₂):=by
   rw [hx1_eq,hx2_eq,hxs_p];ring
 have hL_id : (0+x₄)*v₁+(x₄+x₃)*(v₂ - v₁)+(x₃+xstar)*(H - v₂) =
     mq*H ^ 2 - η₁*(2*H - v₁)+η₂*(H - v₂):=by
   rw [hx3_eq,hx4_eq,hxs_q];ring
 set μ : ℝ:=min α β;set ν : ℝ:=max α β;have hμ_pos : 0 < μ:=lt_min hα_pos hβ_pos;have hμν : μ<=ν:=min_le_max;have hν1 : ν<=1:=max_le hα_le1 hβ_le1;have hsum_μν : μ+ν=α+β:=min_add_max α β;have hmul_μν : μ*ν=α*β:=min_mul_max α β;have hHu2 : H - u₂<=(1 - μ)*H:=by
   have h1 : 0<=u₁:=(hP'_y_bounds p).1;have h2 : μ<=α:=min_le_left α β;have h3 : μ*H<=α*H:=mlR h2 (lL hH_pos);linarith
 have hHv2 : H - v₂<=(1 - μ)*H:=by
   have h1 : 0<=v₁:=(hP'_y_bounds (nxt q)).1;have h2 : μ<=β:=min_le_right α β;have h3 : μ*H<=β*H:=mlR h2 (lL hH_pos);linarith
 have h2c0_ge_chain : H*(1+μ*(1 - |Z|))<=2*c0:=by
   have h1a : δ₂*(H - u₂)<=δ₂*((1 - μ)*H):=mlL hHu2 hδ2;have h1b : η₂*(H - v₂)<=η₂*((1 - μ)*H):=mlL hHv2 hη2;have h1 : δ₂*(H - u₂)+η₂*(H - v₂)<=(1+δ₁+η₁ - Z)*((1 - μ)*H):=by
     have : (δ₂+η₂)*((1 - μ)*H)=δ₂*((1 - μ)*H)+η₂*((1 - μ)*H):=by ring
     rw [<- hsum_d2h2,this];linarith
   have h2 : 0<=δ₁*(H*(1+μ) - u₁):=by
     have : u₁<=H:=(hP'_y_bounds p).2;have : 0<=H*μ:=mN (lL hH_pos) (lL hμ_pos);exact mN hδ1 (by linarith)
   have h3 : 0<=η₁*(H*(1+μ) - v₁):=by
     have : v₁<=H:=(hP'_y_bounds (nxt q)).2;have : 0<=H*μ:=mN (lL hH_pos) (lL hμ_pos);exact mN hη1 (by linarith)
   have h4 : H*(1+μ*(1 - |Z|))<=H*(1+μ*(1 - Z)):=by
     have hZ : Z <= |Z| := le_abs_self Z;have hm : H*μ*Z<=H*μ * |Z| := mlL hZ (lL (mP hH_pos hμ_pos));linarith
   have heq : (2*H+mp*H ^ 2+δ₁*(2*H - u₁)) - (mq*H ^ 2 - η₁*(2*H - v₁)) -
       (1+δ₁+η₁ - Z)*((1 - μ)*H) =
       H*(1+μ*(1 - Z))+δ₁*(H*(1+μ) - u₁)+η₁*(H*(1+μ) - v₁):=by
     simp only [Z];ring
   rw [hR_id,hL_id] at hslice;linarith
 have h2c0_ge_H : H<=2*c0:=by
   have htri : convexHull ℝ ({((0 : ℝ),(0 : ℝ)),(1,0),(xstar,H)} : SP) ⊆ C' :=
     convexHull_min (by
       intro x hx;rcases hx with rfl | rfl | rfl
       . exact hPm' ▸ hP'_in m
       . exact hPm1' ▸ hP'_in (nxt m)
       . exact hP'_in k_top) hC'_conv
   have hvolT:=mM (μ:=(vol : Measure (P2))) htri;rw [L15,hC'_vol] at hvolT;have hcr : |L0 ((1,(0 : ℝ)) - (0,0)) ((xstar,H) - (0,0))| = H:=by
     simp [L0,aOp hH_pos]
   rw [hcr] at hvolT;have hle:=(oRI (lL hc0)).mp hvolT;linarith
 set M_area : ℝ:=2*c0 / H;have hM_ge : max 1 (1+μ*(1 - |Z|))<=M_area:=by
   apply max_le
   . rw [one_le_div hH_pos];exact h2c0_ge_H
   . rw [le_div_iff₀ hH_pos];linarith
 have hsos:=ineq2_algebra_sos hμ_pos hμν hν1 (abs_nonneg Z);have hM_sq : (max 1 (1+μ*(1 - |Z|))) ^ 2<=M_area ^ 2 :=
   pow_le_pow_left₀ (lT zero_le_one (le_max_left _ _)) hM_ge 2
 have hsos_M : 3*(α+β) ^ 2<=4*M_area ^ 2*(α+β+α ^ 2*β ^ 2*Z ^ 2):=by
   have hbr : α+β+α ^ 2*β ^ 2*Z ^ 2=μ+ν+μ ^ 2*ν ^ 2 * |Z| ^ 2:=by
     rw [sq_abs,<- hsum_μν];have : μ ^ 2*ν ^ 2=(μ*ν) ^ 2:=by ring
     rw [this,hmul_μν];ring
   rw [hbr,<- hsum_μν];exact lT hsos (mlR (mlL hM_sq (by norm_num))
     (by positivity))
 set S : ℝ:=sm / H ^ 2;have hS_nn : 0<=S:=dN hsm_nn (sQ H);have hS_le : S<=α+β:=(div_le_iff₀ (sq_pos_of_pos hH_pos)).mpr hsm_le;have hS_ineq : 3*S ^ 2<=4*M_area ^ 2*(S+α ^ 2*β ^ 2*Z ^ 2):=by
   have hA_pos : 0 < α+β:=add_pos hα_pos hβ_pos;have hSA_le1 : S / (α+β)<=1:=(div_le_one hA_pos).mpr hS_le;have hSA_nn : 0<=S / (α+β):=dN hS_nn (lL hA_pos)
   calc
     3*S ^ 2<=3*(S*(α+β)):=by
         have:=mlL hS_le hS_nn;rw [<- sq] at this;linarith
     _ = (S / (α+β))*(3*(α+β) ^ 2):=by field_simp [nG hA_pos]
     _ <= (S / (α+β))*(4*M_area ^ 2*(α+β+α ^ 2*β ^ 2*Z ^ 2)) :=
         mlL hsos_M hSA_nn
     _ = 4*M_area ^ 2*S+(S / (α+β))*(4*M_area ^ 2*(α ^ 2*β ^ 2*Z ^ 2)):=by
         field_simp [nG hA_pos]
     _ <= 4*M_area ^ 2*S+1*(4*M_area ^ 2*(α ^ 2*β ^ 2*Z ^ 2)) :=
         add_le_add le_rfl (mlR hSA_le1 (by positivity))
     _ = 4*M_area ^ 2*(S+α ^ 2*β ^ 2*Z ^ 2):=by ring
 have hdouble_ge : 2*sm+2*(L0 (v' p) (v' q)) ^ 2 <=
     ∑ j : Fin N,∑ k : Fin N,(L0 (v' j) (v' k)) ^ 2:=by
   set f : Fin N -> Fin N -> ℝ:=fun j k => (L0 (v' j) (v' k)) ^ 2
   have hf_nn : ∀ j k,0<=f j k:=fun j k => sQ _
   have hfm : ∑ k : Fin N,f m k=sm:=fsCg rfl fun k _ => by simp only [f,hcr_m]
   have hfm_col : ∀ j : Fin N,f j m=(v' j).2 ^ 2:=fun j => by
     have : L0 (v' j) (v' m)=-(v' j).2:=by rw [hvm'];simp [L0]
     simp only [f,this,neg_sq]
   have hcol_sum : ∑ j ∈ fU.erase m,f j m=sm:=by
     have h0 : f m m=0:=by simp [f,L0];ring
     have hsum_eq : ∑ j : Fin N,f j m=sm:=fsCg rfl fun j _ => hfm_col j
     rw [<- add_sum_erase _ _ (fmU m),h0,zero_add] at hsum_eq;exact hsum_eq
   have hp_er : p ∈ fU.erase m:=mem_erase.mpr ⟨hpm,fmU p⟩;have hq_er : q ∈ (fU.erase m).erase p :=
     mem_erase.mpr ⟨hpq.symm,mem_erase.mpr ⟨hqm,fmU q⟩⟩
   have hrow_p : f p m+f p q <= ∑ k : Fin N,f p k:=by
     have h1:=add_sum_erase fU (f p) (fmU m);have h2:=fsS (fun k _ => hf_nn p k) (mem_erase.mpr ⟨hqm,fmU q⟩)
     linarith
   have hrow_q : f q m+f q p <= ∑ k : Fin N,f q k:=by
     have h1:=add_sum_erase fU (f q) (fmU m);have h2:=fsS (fun k _ => hf_nn q k) (mem_erase.mpr ⟨hpm,fmU p⟩)
     linarith
   have hrow_other : ∀ j : Fin N,f j m <= ∑ k : Fin N,f j k:=fun j =>
     fsS (fun k _ => hf_nn j k) (fmU m)
   have hfpq_sym : f q p=f p q:=by
     simp only [f,show L0 (v' q) (v' p)=-L0 (v' p) (v' q) by simp [L0];ring,neg_sq]
   have hsplit1:=add_sum_erase fU (fun j => ∑ k : Fin N,f j k) (fmU m)
   have hsplit2:=add_sum_erase (fU.erase m) (fun j => ∑ k : Fin N,f j k) hp_er
   have hsplit3:=add_sum_erase ((fU.erase m).erase p) (fun j => ∑ k : Fin N,f j k) hq_er
   have hrest : ∑ j ∈ ((fU.erase m).erase p).erase q,f j m <=
       ∑ j ∈ ((fU.erase m).erase p).erase q,∑ k : Fin N,f j k :=
     fsLe fun j _ => hrow_other j
   have hcol_split1:=add_sum_erase (fU.erase m) (fun j => f j m) hp_er
   have hcol_split2:=add_sum_erase ((fU.erase m).erase p) (fun j => f j m) hq_er
   change 2*sm+2*f p q <= ∑ j : Fin N,∑ k : Fin N,f j k;linarith
 have hfinal_eq : sm ^ 2=S ^ 2*H ^ 4:=by
   simp only [S];field_simp [nG hH_pos]
 have hrhs_eq : (8 / 3)*c0 ^ 2*(2*sm+2*(L0 (v' p) (v' q)) ^ 2) =
     (H ^ 4 / 3)*(4*M_area ^ 2*(S+α ^ 2*β ^ 2*Z ^ 2)):=by
   rw [hcr_pq];simp only [M_area,S];field_simp [nG hH_pos];ring
 calc sm ^ 2
     = (H ^ 4 / 3)*(3*S ^ 2):=by rw [hfinal_eq];ring
   _ <= (H ^ 4 / 3)*(4*M_area ^ 2*(S+α ^ 2*β ^ 2*Z ^ 2)) :=
       mlL hS_ineq (by positivity)
   _ = (8 / 3)*c0 ^ 2*(2*sm+2*(L0 (v' p) (v' q)) ^ 2):=hrhs_eq.symm
   _ <= (8 / 3)*c0 ^ 2 * ∑ j : Fin N,∑ k : Fin N,(L0 (v' j) (v' k)) ^ 2 :=
       mlL hdouble_ge (by positivity)
lemma polygon_ineq2 {N : ℕ} (hN : 3<=N) {P : Fin N -> P2} {v : Fin N -> P2}
  {C : SP} (hK : IsC C) (hC : Cvx ℝ C)
  {c' : ℝ} (hc' : 0 < c') (hvol : vol C=oR c')
  (hP_in : ∀ k : Fin N,P k ∈ C)
  (hv_eq : ∀ k : Fin N,v k=P ⟨(k.val+1) % N,mLd _ (by omega)⟩ - P k)
  (hv_pos : ∀ k : Fin N,0 < L1 (v k))
  (hside : ∀ k : Fin N,C ⊆ {x : P2 | 0<=L0 (v k) (x - P k)})
  (hsupport : ∀ u : P2,∃ a b : Fin N,∑ k : Fin N,max 0 (dot u (v k))<=dot u (P b - P a))
  (m : Fin N) :
  (∑ k : Fin N,(L0 (v m) (v k)) ^ 2) ^ 2 <=
    (8 / 3)*c' ^ 2 * ∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2:=by
 set L2 : ℝ:=L1 (v m);have hL2 : 0 < L2:=hv_pos m;set vm : P2:=v m;set Pm : P2:=P m;set A : (P2) →ₗ[ℝ] (P2):=L3 (vm.1 / L2) (vm.2 / L2) (-vm.2 / L2) (vm.1 / L2);set Φ : (P2) -> (P2):=fun x => A (x - Pm)
 have hA_det : (vm.1 / L2)*(vm.1 / L2) - (vm.2 / L2)*(-vm.2 / L2)=1 / L2:=by
  have : (vm.1 / L2)*(vm.1 / L2) - (vm.2 / L2)*(-vm.2 / L2)=L1 vm / L2 ^ 2:=by
    simp [L1];ring
  rw [this,show L1 vm=L2 from rfl,sq,div_mul_eq_div_div,div_self (nG hL2)]
 have hA_cross : ∀ u w : P2,L0 (A u) (A w)=L0 u w / L2:=by
  intro u w
  have h1 : L0 (A u) (A w)=((vm.1 / L2)*(vm.1 / L2) - (vm.2 / L2)*(-vm.2 / L2))*L0 u w:=by
    simp only [A,L3,LinearMap.coe_mk,AddHom.coe_mk,L0];ring
  rw [h1,hA_det];ring
 set C' : SP:=Φ '' C;set P' : Fin N -> P2:=fun k => Φ (P k)
 set v' : Fin N -> P2:=fun k => A (v k)
 have hC'_vol : vol C'=oR (c' / L2):=by
  have haff : Φ=fun x : P2 =>
     ((vm.1 / L2)*x.1+(vm.2 / L2)*x.2+(-(vm.1 / L2)*Pm.1 - (vm.2 / L2)*Pm.2),
      (-vm.2 / L2)*x.1+(vm.1 / L2)*x.2+((vm.2 / L2)*Pm.1 - (vm.1 / L2)*Pm.2)):=by
    ext x <;> simp only [Φ,A,L3,LinearMap.coe_mk,AddHom.coe_mk,fS,sdS] <;> ring
  rw [show C'=Φ '' C from rfl,haff,L9,hA_det,aOp (dP one_pos hL2),
    hvol,<- oRm (lL (dP one_pos hL2))]
  congr 1;ring
 have hC'_comp : IsC C':=hK.image (by unfold Φ A L3;fun_prop);have hC'_conv : Cvx ℝ C':=by
  have hcomp : C'=(fun q => (-A Pm)+q) '' (A '' C):=by
    ext q;simp only [C',Φ,mem_image,map_sub]
    exact ⟨by rintro ⟨x,hx,rfl⟩;exact ⟨A x,⟨x,hx,rfl⟩,by abel⟩,
       by rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩;exact ⟨x,hx,by abel⟩⟩
  rw [hcomp];exact (hC.linear_image A).translate _
 have hP'_in : ∀ k,P' k ∈ C':=fun k => ⟨P k,hP_in k,rfl⟩
 have hv'_eq : ∀ k : Fin N,v' k=P' ⟨(k.val+1) % N,mLd _ (by omega)⟩ - P' k:=by
  intro k;simp only [v',P',Φ,hv_eq k,<- map_sub];congr 1;abel
 have hvm' : v' m=(1,0):=by
  ext
  . simp only [v',A,L3,LinearMap.coe_mk,AddHom.coe_mk,vm]
    have : (v m).1 / L2*(v m).1+(v m).2 / L2*(v m).2=L2 / L2:=by
     simp only [L2,L1];ring
    rw [this,div_self (nG hL2)]
  . simp only [v',A,L3,LinearMap.coe_mk,AddHom.coe_mk,vm];ring
 have hPm' : P' m=(0,0):=by ext <;> simp [P',Φ,A,L3,Pm]
 have hPm1' : P' ⟨(m.val+1) % N,mLd _ (by omega)⟩=(1,0):=by
  have h:=hv'_eq m;rw [hvm',hPm'] at h
  ext
  . have:=congr_arg Prod.fst h;simp only [fS,sub_zero] at this;exact this.symm
  . have:=congr_arg Prod.snd h;simp only [sdS,sub_zero] at this;exact this.symm
 have hside' : ∀ k : Fin N,C' ⊆ {x : P2 | 0<=L0 (v' k) (x - P' k)} := by
  rintro k _ ⟨x,hx,rfl⟩
  change 0<=L0 (A (v k)) (A (x - Pm) - A (P k - Pm));rw [<- map_sub,show (x - Pm) - (P k - Pm)=x - P k by abel,hA_cross];exact dN (hside k hx) (lL hL2)
 have hC'_y_nn : ∀ x ∈ C',0<=x.2:=by
  intro x hx
  have h : 0<=L0 (v' m) (x - P' m):=hside' m hx;simp only [hvm',hPm',L0,fS,sdS,sub_zero,one_mul,zero_mul] at h;exact h
 have hsupport' : ∀ u' : P2,∃ a b : Fin N,∑ k : Fin N,max 0 (dot u' (v' k))<=dot u' (P' b - P' a):=by
  intro u'
  set u : P2:=((vm.1 / L2)*u'.1+(-vm.2 / L2)*u'.2,(vm.2 / L2)*u'.1+(vm.1 / L2)*u'.2);have hdot_adj : ∀ w : P2,dot u' (A w)=dot u w:=fun w => by
    simp only [u,A,L3,LinearMap.coe_mk,AddHom.coe_mk,dot];ring
  obtain ⟨a,b,hab⟩:=hsupport u
  refine ⟨a,b,?_⟩
  have hL : ∑ k : Fin N,max 0 (dot u' (v' k)) = ∑ k : Fin N,max 0 (dot u (v k)) :=
    fsCg rfl fun k _ => by rw [show v' k=A (v k) from rfl,hdot_adj]
  have hR : dot u' (P' b - P' a)=dot u (P b - P a):=by
    rw [show P' b - P' a=A (P b - P a) by simp only [P',Φ,<- map_sub];congr 1;abel,hdot_adj]
  rw [hL,hR];exact hab
 suffices htrans : (∑ k : Fin N,(L0 (v' m) (v' k)) ^ 2) ^ 2 <=
    (8 / 3)*(c' / L2) ^ 2 * ∑ j : Fin N,∑ k : Fin N,(L0 (v' j) (v' k)) ^ 2 by
  have hL : ∑ k : Fin N,(L0 (v' m) (v' k)) ^ 2 =
     (∑ k : Fin N,(L0 (v m) (v k)) ^ 2) / L2 ^ 2:=by
    simp only [v',hA_cross,div_pow,<- sum_div]
  have hR : ∑ j : Fin N,∑ k : Fin N,(L0 (v' j) (v' k)) ^ 2 =
     (∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2) / L2 ^ 2:=by
    simp only [v',hA_cross,div_pow,<- sum_div]
  rw [hL,hR] at htrans;have hL4 : 0 < L2 ^ 4:=by positivity
  have heqL : ((∑ k : Fin N,(L0 (v m) (v k)) ^ 2) / L2 ^ 2) ^ 2 =
     (∑ k : Fin N,(L0 (v m) (v k)) ^ 2) ^ 2 / L2 ^ 4:=by ring
  have heqR : (8 / 3)*(c' / L2) ^ 2*((∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2) / L2 ^ 2) =
     ((8 / 3)*c' ^ 2 * ∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2) / L2 ^ 4:=by ring
  rw [heqL,heqR] at htrans;exact (div_le_div_iff_of_pos_right hL4).mp htrans
 exact polygon_ineq2_norm hN hC'_comp hC'_conv (dP hc' hL2) hC'_vol hP'_in hv'_eq hside' hsupport'
  m hvm' hPm' hPm1' hC'_y_nn
lemma L60 {x : ℝ} (hc : cos x ≠ 0) :
  HasDerivAt Real.tan (1 / (cos x) ^ 2) x:=by
 have h1 : Real.tan=fun t => sin t / cos t:=funext Real.tan_eq_sin_div_cos
 rw [h1]
 refine ((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hc).congr_deriv ?_
 have hsq:=s2c2 x;field_simp [hc];nlinarith
lemma u_cos_le_sin {u : ℝ} (hu0 : 0<=u) (huπ : u<=PI / 2) :
  u*cos u<=sin u:=by
 set g : ℝ -> ℝ:=fun x => sin x - x*cos x
 have hderiv : ∀ x : ℝ,HasDerivAt g (x*sin x) x:=fun x => by
  have h1:=Real.hasDerivAt_sin x;have h2:=(hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq];ring
 have hmono : MonotoneOn g (Icc 0 (PI / 2)):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (PI / 2))
  . exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
  . exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
  . intro x hx
    rw [interior_Icc] at hx;rw [(hderiv x).deriv];exact mN (lL hx.1)
     (sN (lL hx.1) (by linarith [hx.2,pi_pos]))
 have h0 : g 0<=g u:=hmono ⟨le_rfl,by linarith [pi_pos]⟩ ⟨hu0,huπ⟩ hu0;simp only [g,sin_zero,zero_mul,sub_zero] at h0;linarith
lemma f_concave_le {γ : ℝ} (hγ0 : 0<=γ) (hγπ : γ < PI) :
  (1 - γ / PI)*Real.tan (γ / 2) <=
    (sqrt 3 - 4*PI / 9)+(2 / 3 - sqrt 3 / PI)*γ:=by
 set f : ℝ -> ℝ:=fun x => (1 - x / PI)*Real.tan (x / 2)
 set f' : ℝ -> ℝ:=fun x => -(1 / PI)*Real.tan (x / 2) +
  (1 - x / PI) / (2*(cos (x / 2)) ^ 2)
 set f'' : ℝ -> ℝ:=fun x =>
  ((1 - x / PI)*sin (x / 2) - (2 / PI)*cos (x / 2)) /
    (2*(cos (x / 2)) ^ 3)
 have hcos_pos : ∀ x : ℝ,0<=x -> x < PI -> 0 < cos (x / 2):=fun x hx0 hxπ =>
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
 have hderiv_f : ∀ x : ℝ,0<=x -> x < PI -> HasDerivAt f (f' x) x:=by
  intro x hx0 hxπ
  have hc : cos (x / 2) ≠ 0:=nG (hcos_pos x hx0 hxπ);have h1 : HasDerivAt (fun t : ℝ => 1 - t / PI) (-(1 / PI)) x:=by
    have:=(hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const PI)
    refine this.congr_deriv ?_;ring
  have h2 : HasDerivAt (fun t : ℝ => Real.tan (t / 2)) ((1 / (cos (x / 2)) ^ 2)*(1 / 2)) x:=by
    have ha : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x:=(hasDerivAt_id x).div_const 2
    have hb : HasDerivAt Real.tan (1 / (cos (x / 2)) ^ 2) (x / 2):=L60 hc;exact hb.comp x ha
  refine (h1.mul h2).congr_deriv ?_
  simp only [f'];ring
 have hderiv_f' : ∀ x : ℝ,0<=x -> x < PI -> HasDerivAt f' (f'' x) x:=by
  intro x hx0 hxπ
  have hc : cos (x / 2) ≠ 0:=nG (hcos_pos x hx0 hxπ);have htan : HasDerivAt (fun t : ℝ => -(1 / PI)*Real.tan (t / 2))
     (-(1 / PI)*((1 / (cos (x / 2)) ^ 2)*(1 / 2))) x:=by
    have ha : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x:=(hasDerivAt_id x).div_const 2
    have hb : HasDerivAt Real.tan (1 / (cos (x / 2)) ^ 2) (x / 2):=L60 hc;exact (hb.comp x ha).const_mul (-(1 / PI))
  have hnum : HasDerivAt (fun t : ℝ => 1 - t / PI) (-(1 / PI)) x:=by
    have:=(hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const PI)
    refine this.congr_deriv ?_;ring
  have hden : HasDerivAt (fun t : ℝ => 2*(cos (t / 2)) ^ 2)
     (-(2*cos (x / 2)*sin (x / 2))) x:=by
    have ha : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x:=(hasDerivAt_id x).div_const 2
    have hb : HasDerivAt (fun t : ℝ => cos (t / 2)) ((-sin (x / 2))*(1 / 2)) x:=by
     simpa [Function.comp_def] using (Real.hasDerivAt_cos (x / 2)).comp x ha
    have hc2:=(hb.pow 2).const_mul 2
    refine hc2.congr_deriv ?_
    simp only [cON,Nat.reduceSub,pow_one];ring
  have hq:=hnum.div hden (by positivity)
  refine (htan.add hq).congr_deriv ?_
  simp only [f''];field_simp [hc,nG pi_pos];ring
 have hf''_nonpos : ∀ x : ℝ,0<=x -> x < PI -> f'' x<=0:=by
  intro x hx0 hxπ
  have hc : 0 < cos (x / 2):=hcos_pos x hx0 hxπ
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  set u : ℝ:=(PI - x) / 2;have hu0 : 0<=u:=by simp only [u];linarith
  have huπ : u<=PI / 2:=by simp only [u];linarith
  have hsin_eq : sin (x / 2)=cos u:=by
    have : x / 2=PI / 2 - u:=by simp only [u];ring
    rw [this,Real.sin_pi_div_two_sub]
  have hcos_eq : cos (x / 2)=sin u:=by
    have : x / 2=PI / 2 - u:=by simp only [u];ring
    rw [this,Real.cos_pi_div_two_sub]
  have hlin : (1 - x / PI)*sin (x / 2) - (2 / PI)*cos (x / 2) =
     (2 / PI)*(u*cos u - sin u):=by
    rw [hsin_eq,hcos_eq];simp only [u];field_simp [nG pi_pos]
  rw [hlin];exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [u_cos_le_sin hu0 huπ])
 set γ0 : ℝ:=2*PI / 3;have hγ0_pos : 0<=γ0:=by simp only [γ0];linarith [pi_pos]
 have hγ0_lt : γ0 < PI:=by simp only [γ0];linarith [pi_pos]
 set M : ℝ:=max γ γ0;have hM_lt : M < PI:=max_lt hγπ hγ0_lt;have hf'_anti : AntitoneOn f' (Icc 0 M):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 M)
  . exact fun x hx => (hderiv_f' x hx.1 (lt_of_le_of_lt hx.2 hM_lt)).continuousAt.continuousWithinAt
  . exact fun x hx => by
     rw [interior_Icc] at hx;exact (hderiv_f' x (lL hx.1) (lt_trans hx.2 hM_lt)).differentiableAt.differentiableWithinAt
  . intro x hx
    rw [interior_Icc] at hx;rw [(hderiv_f' x (lL hx.1) (lt_trans hx.2 hM_lt)).deriv];exact hf''_nonpos x (lL hx.1) (lt_trans hx.2 hM_lt)
 have hf'_at : f' γ0=2 / 3 - sqrt 3 / PI:=by
  simp only [f',γ0,show (2*PI / 3) / 2=PI / 3 by ring,Real.tan_pi_div_three,
    Real.cos_pi_div_three]
  field_simp [nG pi_pos];ring
 have hf_at : f γ0=sqrt 3 / 3:=by
  simp only [f,γ0,show (2*PI / 3) / 2=PI / 3 by ring,Real.tan_pi_div_three];field_simp [nG pi_pos];ring
 set h : ℝ -> ℝ:=fun x => f x - ((sqrt 3 - 4*PI / 9)+(2 / 3 - sqrt 3 / PI)*x)
 have hh0 : h γ0=0:=by
  simp only [h,hf_at,γ0];field_simp [nG pi_pos];ring
 have hderiv_h : ∀ x : ℝ,0<=x -> x < PI -> HasDerivAt h (f' x - f' γ0) x:=by
  intro x hx0 hxπ
  have h1:=hderiv_f x hx0 hxπ;have h2 : HasDerivAt (fun t : ℝ => (sqrt 3 - 4*PI / 9)+(2 / 3 - sqrt 3 / PI)*t)
     (2 / 3 - sqrt 3 / PI) x:=by
    have:=(hasDerivAt_const x (sqrt 3 - 4*PI / 9)).add
     ((hasDerivAt_id x).const_mul (2 / 3 - sqrt 3 / PI))
    refine this.congr_deriv ?_;ring
  rw [hf'_at];exact h1.sub h2
 have hh_nonpos : h γ<=0:=by
  rw [<- hh0]
  rcases le_total γ γ0 with hle | hle
  . have hmono : MonotoneOn h (Icc γ γ0):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc γ γ0)
     . exact fun x hx => (hderiv_h x (lT hγ0 hx.1)
        (lt_of_le_of_lt hx.2 hγ0_lt)).continuousAt.continuousWithinAt
     . exact fun x hx => by
        rw [interior_Icc] at hx;exact (hderiv_h x (lT hγ0 (lL hx.1))
         (lt_trans hx.2 hγ0_lt)).differentiableAt.differentiableWithinAt
     . intro x hx
       rw [interior_Icc] at hx;rw [(hderiv_h x (lT hγ0 (lL hx.1)) (lt_trans hx.2 hγ0_lt)).deriv];have hge:=hf'_anti ⟨lT hγ0 (lL hx.1),lT (lL hx.2) (le_max_right _ _)⟩
        ⟨hγ0_pos,le_max_right _ _⟩ (lL hx.2)
       linarith
    exact hmono ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle
  . have hanti : AntitoneOn h (Icc γ0 γ):=by
     apply antitoneOn_of_deriv_nonpos (convex_Icc γ0 γ)
     . exact fun x hx => (hderiv_h x (lT hγ0_pos hx.1)
        (lt_of_le_of_lt hx.2 hγπ)).continuousAt.continuousWithinAt
     . exact fun x hx => by
        rw [interior_Icc] at hx;exact (hderiv_h x (lT hγ0_pos (lL hx.1))
         (lt_trans hx.2 hγπ)).differentiableAt.differentiableWithinAt
     . intro x hx
       rw [interior_Icc] at hx;rw [(hderiv_h x (lT hγ0_pos (lL hx.1)) (lt_trans hx.2 hγπ)).deriv];have hle':=hf'_anti ⟨hγ0_pos,le_max_right _ _⟩
        ⟨lT hγ0_pos (lL hx.1),lT (lL hx.2) (le_max_left _ _)⟩
        (lL hx.1)
       linarith
    exact hanti ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle
 simp only [h,f] at hh_nonpos;linarith
lemma L61 (f : ℕ -> ℝ) {a b : ℕ} (hab : a<=b) :
  ∑ n ∈ Finset.Ico a b,(f (n+1) - f n)=f b - f a:=by
 induction b with
 | zero =>
  have ha : a=0:=Nat.le_zero.mp hab;subst ha;simp
 | succ b ih =>
  rcases eL hab with rfl | hlt
  . simp
  . have hab' : a<=b:=Nat.lt_succ_iff.mp hlt
    rw [Finset.sum_Ico_succ_top hab',ih hab'];ring
lemma L62 {S : Finset ℝ} {L : List ℝ} (hL : L=S.sort (· <= ·))
  (h0 : (0 : ℝ) ∈ S) (hπ : PI ∈ S) (hsub : ∀ x ∈ S,0<=x /\ x<=PI) :
  2<=L.length /\
  L.Pairwise (· < ·) /\
  (∀ x ∈ S,x ∈ L) /\
  L[0]'(by have:=h0;subst hL;exact List.length_pos_of_mem (Finset.mem_sort _ |>.mpr h0))=0 /\
  L[L.length - 1]'(by subst hL;exact Nat.sub_lt (List.length_pos_of_mem (Finset.mem_sort _ |>.mpr h0)) Nat.one_pos)=PI:=by
 subst hL;have hnodup : (S.sort (· <= ·)).Nodup:=Finset.sort_nodup S (· <= ·);have hsorted : (S.sort (· <= ·)).Pairwise (· <= ·):=Finset.pairwise_sort S (· <= ·);have hlt : (S.sort (· <= ·)).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
   lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsorted i j hi hj hij)
     (by
       have hinj:=List.nodup_iff_injective_getElem.mp hnodup;exact hinj.ne (show (⟨i,hi⟩ : Fin _) ≠ ⟨j,hj⟩ from Fin.ne_of_val_ne (Nat.ne_of_lt hij)))
 have hmem : ∀ x ∈ S,x ∈ S.sort (· <= ·):=fun x hx => (Finset.mem_sort _).mpr hx
 have hlen : 2<=(S.sort (· <= ·)).length:=by
  have hcard : 2<=S.card:=by
   have : ({0,PI} : Finset ℝ) ⊆ S:=by
     intro x hx;rcases Finset.mem_insert.mp hx with rfl | hx
     . exact h0
     . rw [Finset.mem_singleton.mp hx];exact hπ
   calc 2=({0,PI} : Finset ℝ).card:=(Finset.card_pair (ne_of_lt pi_pos)).symm
     _ <= S.card:=Finset.card_le_card this
  simpa [Finset.length_sort] using hcard
 have h0_eq : (S.sort (· <= ·))[0]'(by omega)=0:=by
  set x0:=(S.sort (· <= ·))[0]'(by omega);have hx0S : x0 ∈ S:=(Finset.mem_sort _).mp (List.getElem_mem _);have hge : 0<=x0:=(hsub x0 hx0S).1;have hle : x0<=0:=by
   obtain ⟨idx,hidx,hget⟩:=List.getElem_of_mem (hmem 0 h0)
   rcases eL (Nat.zero_le idx) with h0i | h0i
   . subst h0i;exact le_of_eq hget
   . exact lL (hget ▸ List.pairwise_iff_getElem.mp hlt 0 idx (by omega) hidx h0i)
  exact le_antisymm hle hge
 have hlast_eq : (S.sort (· <= ·))[(S.sort (· <= ·)).length - 1]'(by omega)=PI:=by
  set xL:=(S.sort (· <= ·))[(S.sort (· <= ·)).length - 1]'(by omega);have hxLS : xL ∈ S:=(Finset.mem_sort _).mp (List.getElem_mem _);have hle : xL<=PI:=(hsub xL hxLS).2;have hge : PI<=xL:=by
   obtain ⟨idx,hidx,hget⟩:=List.getElem_of_mem (hmem PI hπ)
   rcases eL (show idx<=(S.sort (· <= ·)).length - 1 by omega) with hi | hi
   . have : idx=(S.sort (· <= ·)).length - 1:=hi
     subst this;exact le_of_eq hget.symm
   . exact lL (hget ▸ List.pairwise_iff_getElem.mp hlt idx _ hidx (by omega) hi)
  exact le_antisymm hle hge
 exact ⟨hlen,hlt,hmem,h0_eq,hlast_eq⟩
lemma L63 {L : List ℝ} (hL : L.Pairwise (· < ·))
  {u v : ℝ} (hu : u ∈ L) (hv : v ∈ L) (huv : u<=v) :
  ∑ r : Fin (L.length - 1),
    (if u < (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2 /\
        (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2 < v
     then L[r.val+1]'(by omega) - L[r.val]'(by omega) else 0)=v - u:=by
 obtain ⟨iu,hiu,hgu⟩:=List.getElem_of_mem hu
 obtain ⟨iv,hiv,hgv⟩:=List.getElem_of_mem hv
 have hiuv : iu<=iv:=by
  by_contra hlt;push Not at hlt
  have:=List.pairwise_iff_getElem.mp hL iv iu hiv hiu hlt;rw [hgu,hgv] at this;linarith
 have hiff : ∀ r : Fin (L.length - 1),
    (u < (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2 /\
     (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2 < v) ↔
    (iu<=r.val /\ r.val < iv):=by
  intro r
  have hstep : L[r.val]'(by omega) < L[r.val+1]'(by omega) :=
    List.pairwise_iff_getElem.mp hL r.val (r.val+1) (by omega) (by omega) (by omega)
  constructor
  . rintro ⟨h1,h2⟩
    constructor
    . by_contra hlt;push Not at hlt
      have hle : L[r.val+1]'(by omega)<=u:=by
        rw [<- hgu]
        rcases eL (show r.val+1<=iu by omega) with heq | hlt'
        . subst heq;exact le_rfl
        . exact lL (List.pairwise_iff_getElem.mp hL (r.val+1) iu (by omega) hiu hlt')
      linarith
    . by_contra hge;push Not at hge
      have hle : v<=L[r.val]'(by omega):=by
        rw [<- hgv]
        rcases eL hge with heq | hlt'
        . subst heq;exact le_rfl
        . exact lL (List.pairwise_iff_getElem.mp hL iv r.val hiv (by omega) hlt')
      linarith
  . rintro ⟨h1,h2⟩
    have h1' : u<=L[r.val]'(by omega):=by
      rw [<- hgu]
      rcases eL h1 with heq | hlt'
      . subst heq;exact le_rfl
      . exact lL (List.pairwise_iff_getElem.mp hL iu r.val hiu (by omega) hlt')
    have h2' : L[r.val+1]'(by omega)<=v:=by
      rw [<- hgv]
      rcases eL (show r.val+1<=iv by omega) with heq | hlt'
      . subst heq;exact le_rfl
      . exact lL (List.pairwise_iff_getElem.mp hL (r.val+1) iv (by omega) hiv hlt')
    exact ⟨by linarith,by linarith⟩
 have hrewrite : ∀ r : Fin (L.length - 1),
    (if u < (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2 /\
        (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2 < v
     then L[r.val+1]'(by omega) - L[r.val]'(by omega) else 0) =
    (if iu<=r.val /\ r.val < iv then L[r.val+1]'(by omega) - L[r.val]'(by omega) else 0) :=
  fun r => if_congr (hiff r) rfl rfl
 simp_rw [hrewrite];set f : ℕ -> ℝ:=fun k => if h : k < L.length then L[k] else 0
 have hterm : ∀ r : Fin (L.length - 1),
    (if iu<=r.val /\ r.val < iv then L[r.val+1]'(by omega) - L[r.val]'(by omega) else 0) =
    (if r.val ∈ Finset.Ico iu iv then f (r.val+1) - f r.val else 0):=by
  intro r
  simp only [Finset.mem_Ico,f,show r.val < L.length by omega,show r.val+1 < L.length by omega,↓reduceDIte]
 simp_rw [hterm];rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ Finset.Ico iu iv then f (n+1) - f n else 0),
  <- Finset.sum_filter]
 have hfilt : (Finset.range (L.length - 1)).filter (fun n => n ∈ Finset.Ico iu iv)=Finset.Ico iu iv:=by
  ext n;simp only [fmF,Finset.mem_range,Finset.mem_Ico]
  exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩
 rw [hfilt,L61 f hiuv];simp only [f,hiu,hiv,↓reduceDIte,hgu,hgv]
lemma L64 {N : ℕ}
  {a : Fin (N+1) -> ℝ} (ha0 : a 0=0) (haN : a (Fin.last N)=2*PI)
  (ha_mono : ∀ k : Fin N,a k.castSucc<=a k.succ)
  (col : Fin N -> Fin 3) {q : Fin N -> ℝ} (hq : ∀ k,0<=q k) :
  ∃ i : Fin 3,
    (∀ k : Fin N,col k=i -> a k.succ - a k.castSucc < PI) /\
    ∑ k ∈ fU.filter (fun k => col k=i),q k <=
      ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
        (1 - (a k.succ - a k.castSucc) / PI)*q k:=by
 have ha_le : ∀ j₁ j₂ : Fin (N+1),j₁<=j₂ -> a j₁<=a j₂:=by
  intro j₁ j₂ hle
  have hstep : ∀ d : ℕ,∀ h : j₁.val+d < N+1,a j₁<=a ⟨j₁.val+d,h⟩:=by
    intro d
    induction d with
    | zero => intro h;exact le_of_eq (by congr 1)
    | succ d ih =>
      intro h
      have h1:=ih (by omega);set k : Fin N:=⟨j₁.val+d,by omega⟩;have h2:=ha_mono k;exact lT h1 h2
  have h:=hstep (j₂.val - j₁.val) (by have:=j₁.isLt;have:=j₂.isLt;have : j₁.val<=j₂.val:=hle;omega);have heq : (⟨j₁.val+(j₂.val - j₁.val),by have:=j₁.isLt;have:=j₂.isLt;have : j₁.val<=j₂.val:=hle;omega⟩ : Fin (N+1))=j₂:=by
    ext;simp only [];have : j₁.val<=j₂.val:=hle;omega
  rwa [heq] at h
 have ha_bounds : ∀ j : Fin (N+1),0<=a j /\ a j<=2*PI:=fun j =>
  ⟨ha0 ▸ ha_le 0 j (Fin.zero_le j),haN ▸ ha_le j (Fin.last N) (Fin.le_last j)⟩
 set fold : ℝ -> ℝ:=fun x => if x<=PI then x else x - PI
 have hfold_bounds : ∀ j : Fin (N+1),0<=fold (a j) /\ fold (a j)<=PI:=by
  intro j;have hb:=ha_bounds j;simp only [fold];split_ifs with h <;> constructor <;> linarith
 set S : Finset ℝ:=insert 0 (insert PI (fU.image (fun j : Fin (N+1) => fold (a j))))
 set L : List ℝ:=S.sort (· <= ·);have hS0 : (0 : ℝ) ∈ S:=Finset.mem_insert_self _ _;have hSπ : PI ∈ S:=Finset.mem_insert_of_mem (Finset.mem_insert_self _ _);have hS_sub : ∀ x ∈ S,0<=x /\ x<=PI:=by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  . exact ⟨le_rfl,lL pi_pos⟩
  . rcases Finset.mem_insert.mp hx with rfl | hx
    . exact ⟨lL pi_pos,le_rfl⟩
    . rcases Finset.mem_image.mp hx with ⟨j,_,rfl⟩;exact hfold_bounds j
 obtain ⟨hL_len,hL_lt,hL_mem,hL0,hLlast⟩:=L62 (S:=S) (L:=L) rfl hS0 hSπ hS_sub
 set M : ℕ:=L.length - 1;have hM_pos : 0 < M:=by omega
 set w : Fin M -> ℝ:=fun r => L[r.val+1]'(by omega) - L[r.val]'(by omega)
 set mid : Fin M -> ℝ:=fun r => (L[r.val]'(by omega)+L[r.val+1]'(by omega)) / 2
 have hw_pos : ∀ r : Fin M,0 < w r:=fun r =>
  sub_pos.mpr (List.pairwise_iff_getElem.mp hL_lt r.val (r.val+1) (by omega) (by omega) (by omega))
 have hmid_bounds : ∀ r : Fin M,0 < mid r /\ mid r < PI:=by
  intro r
  have h1 : L[0]'(by omega)<=L[r.val]'(by omega):=by
    rcases eL (Nat.zero_le r.val) with h0 | h0
    . simp [<- h0]
    . exact lL (List.pairwise_iff_getElem.mp hL_lt 0 r.val (by omega) (by omega) h0)
  have h2 : L[r.val+1]'(by omega)<=L[M]'(by omega):=by
    rcases eL (show r.val+1<=M by omega) with h0 | h0
    . simp [h0]
    . exact lL (List.pairwise_iff_getElem.mp hL_lt (r.val+1) M (by omega) (by omega) h0)
  have hstep:=hw_pos r;rw [hL0] at h1;rw [hLlast] at h2;simp only [mid,w] at hstep ⊢;exact ⟨by linarith,by linarith⟩
 have hmid_not_in_S : ∀ r : Fin M,mid r ∉ S:=by
  intro r hm
  obtain ⟨idx,hidx,hget⟩:=List.getElem_of_mem (hL_mem (mid r) hm)
  have hstep:=hw_pos r
  rcases lt_or_ge idx (r.val+1) with hlt | hge
  . have hle : L[idx]'hidx<=L[r.val]'(by omega):=by
      rcases eL (show idx<=r.val by omega) with heq | hlt'
      . subst heq;exact le_rfl
      . exact lL (List.pairwise_iff_getElem.mp hL_lt idx r.val hidx (by omega) hlt')
    rw [hget] at hle;simp only [mid,w] at hle hstep;linarith
  . have hle : L[r.val+1]'(by omega)<=L[idx]'hidx:=by
      rcases eL hge with heq | hlt'
      . subst heq;exact le_rfl
      . exact lL (List.pairwise_iff_getElem.mp hL_lt (r.val+1) idx (by omega) hidx hlt')
    rw [hget] at hle;simp only [mid,w] at hle hstep;linarith
 have hmid_ne_a : ∀ r : Fin M,∀ j : Fin (N+1),mid r ≠ a j /\ mid r+PI ≠ a j:=by
  intro r j
  have hmb:=hmid_bounds r;have hnot:=hmid_not_in_S r;have hfold_in : fold (a j) ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,fmU j,rfl⟩))
  constructor
  . intro heq
    have hf : fold (a j)=mid r:=by simp only [fold,<- heq,lL hmb.2,↓reduceIte]
    exact hnot (hf ▸ hfold_in)
  . intro heq
    have hgt : ¬ a j<=PI:=by linarith
    have hf : fold (a j)=mid r:=by
      simp only [fold,if_neg hgt];linarith
    exact hnot (hf ▸ hfold_in)
 have hlocate : ∀ t : ℝ,0 < t -> t < 2*PI -> (∀ j : Fin (N+1),t ≠ a j) →
    ∃ k : Fin N,a k.castSucc < t /\ t < a k.succ:=by
  intro t ht0 ht2 hne
  set T : Finset (Fin (N+1)):=fU.filter (fun j => a j < t)
  have hT_ne : T.Nonempty:=⟨0,fmF.mpr ⟨fmU 0,by rw [ha0];exact ht0⟩⟩
  obtain ⟨jmax,hjmaxT,hjmax_ge⟩:=Finset.exists_max_image T (fun j : Fin (N+1) => j.val) hT_ne
  have hj_lt_N : jmax.val < N:=by
    by_contra hge
    have : jmax=Fin.last N:=by ext;have:=jmax.isLt;simp only [Fin.val_last];omega
    have hlt:=(fmF.mp hjmaxT).2;rw [this,haN] at hlt;linarith
  refine ⟨⟨jmax.val,hj_lt_N⟩,(fmF.mp hjmaxT).2,?_⟩
  set jnext : Fin (N+1):=⟨jmax.val+1,by omega⟩;have hnotT : jnext ∉ T:=fun hmem => by
    have:=hjmax_ge jnext hmem;simp only [jnext] at this;omega
  have hle : t<=a jnext:=by
    by_contra hlt;push Not at hlt
    exact hnotT (fmF.mpr ⟨fmU jnext,hlt⟩)
  exact lt_of_le_of_ne hle (hne jnext)
 have hlocate_uniq : ∀ (t : ℝ) (k₁ k₂ : Fin N),
    a k₁.castSucc < t -> t < a k₁.succ -> a k₂.castSucc < t -> t < a k₂.succ -> k₁=k₂:=by
  intro t k₁ k₂ h1a h1b h2a h2b
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  . have : a k₁.succ<=a k₂.castSucc:=ha_le k₁.succ k₂.castSucc (by change k₁.val+1<=k₂.val;omega)
    linarith
  . have : a k₂.succ<=a k₁.castSucc:=ha_le k₂.succ k₁.castSucc (by change k₂.val+1<=k₁.val;omega)
    linarith
 set hits : Fin N -> Fin M -> Prop:=fun k r =>
  (a k.castSucc < mid r /\ mid r < a k.succ) \/ (a k.castSucc < mid r+PI /\ mid r+PI < a k.succ)
 have hex_col : ∀ r : Fin M,∃ i : Fin 3,∀ k : Fin N,col k=i -> ¬ hits k r:=by
  intro r
  have hmb:=hmid_bounds r
  obtain ⟨k₁,hk1a,hk1b⟩:=hlocate (mid r) hmb.1 (by linarith) (fun j => (hmid_ne_a r j).1)
  obtain ⟨k₂,hk2a,hk2b⟩:=hlocate (mid r+PI) (by linarith) (by linarith) (fun j => (hmid_ne_a r j).2)
  have h3 : ∃ i : Fin 3,i ≠ col k₁ /\ i ≠ col k₂:=by
    have : ∀ c₁ c₂ : Fin 3,∃ i : Fin 3,i ≠ c₁ /\ i ≠ c₂:=by decide
    exact this (col k₁) (col k₂)
  obtain ⟨i,hi1,hi2⟩:=h3
  refine ⟨i,fun k hcol hhit => ?_⟩
  rcases hhit with ⟨h1,h2⟩ | ⟨h1,h2⟩
  . exact hi1 (hcol ▸ congr_arg col (hlocate_uniq (mid r) k k₁ h1 h2 hk1a hk1b))
  . exact hi2 (hcol ▸ congr_arg col (hlocate_uniq (mid r+PI) k k₂ h1 h2 hk2a hk2b))
 choose i_of hi_avoid using hex_col
 have hmiss_lt_pi : ∀ k : Fin N,∀ r : Fin M,¬ hits k r -> a k.succ - a k.castSucc < PI:=by
  intro k r hnot
  by_contra hge;push Not at hge
  have hmb:=hmid_bounds r;have hne:=(hmid_ne_a r k.castSucc).1;have hb1:=(ha_bounds k.castSucc).1;have hb2:=(ha_bounds k.succ).2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  . exact hnot (Or.inr ⟨by linarith,by linarith⟩)
  . exact hnot (Or.inl ⟨hlt,by linarith⟩)
 have hsum_w : ∑ r : Fin M,w r=PI:=by
  have h:=L63 hL_lt (hL_mem 0 hS0) (hL_mem PI hSπ) (lL pi_pos);have hcongr : ∀ r : Fin M,
      (if (0 : ℝ) < mid r /\ mid r < PI then w r else 0)=w r:=fun r => by
    rw [if_pos (hmid_bounds r)]
  simpa only [mid,w,hcongr,sub_zero] using h
 have hsum_hits : ∀ k : Fin N,a k.succ - a k.castSucc < PI →
    ∑ r : Fin M,(if hits k r then w r else 0)=a k.succ - a k.castSucc:=by
  intro k hltπ
  have h1:=ha_bounds k.castSucc;have h2:=ha_bounds k.succ;have hmono_k:=ha_mono k;have hm1 : fold (a k.castSucc) ∈ L :=
    hL_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k.castSucc,fmU _,rfl⟩)))
  have hm2 : fold (a k.succ) ∈ L :=
    hL_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k.succ,fmU _,rfl⟩)))
  by_cases hle2 : a k.succ<=PI
  . have hle1 : a k.castSucc<=PI:=lT hmono_k hle2
    have hiff : ∀ r : Fin M,hits k r ↔ (a k.castSucc < mid r /\ mid r < a k.succ):=fun r => by
      simp only [hits]
      constructor
      . rintro (h | ⟨_,h2⟩)
        . exact h
        . exfalso;linarith [(hmid_bounds r).1]
      . exact Or.inl
    have hrewrite : ∀ r : Fin M,(if hits k r then w r else 0) =
        (if a k.castSucc < mid r /\ mid r < a k.succ then w r else 0) :=
      fun r => if_congr (hiff r) rfl rfl
    simp_rw [hrewrite];have hfm1 : a k.castSucc ∈ L:=by simpa only [fold,hle1,↓reduceIte] using hm1
    have hfm2 : a k.succ ∈ L:=by simpa only [fold,hle2,↓reduceIte] using hm2
    exact L63 hL_lt hfm1 hfm2 hmono_k
  . push Not at hle2
    by_cases hle1 : a k.castSucc<=PI
    .
      have hdisj : a k.succ - PI < a k.castSucc:=by linarith
      have hpart : ∀ r : Fin M,
          (if hits k r then w r else 0) =
          (if a k.castSucc < mid r /\ mid r < PI then w r else 0) +
          (if 0 < mid r /\ mid r < a k.succ - PI then w r else 0):=by
        intro r
        have hmb:=hmid_bounds r
        by_cases hA : a k.castSucc < mid r
        . have hB : ¬ mid r < a k.succ - PI:=by linarith
          have hhit : hits k r:=Or.inl ⟨hA,by linarith⟩;simp [hhit,hA,hmb.2,hB]
        . by_cases hB : mid r < a k.succ - PI
          . have hhit : hits k r:=Or.inr ⟨by linarith,by linarith⟩
            simp [hhit,hA,hmb.1,hB]
          . have hnhit : ¬ hits k r:=by
             rintro (⟨h',_⟩ | ⟨_,h'⟩)
             . exact hA h'
             . exact hB (by linarith)
            simp [hnhit,hA,hB]
      simp_rw [hpart,fsAd];have hfm1 : a k.castSucc ∈ L:=by simpa only [fold,hle1,↓reduceIte] using hm1
      have hfm2 : a k.succ - PI ∈ L:=by
        simpa only [fold,show ¬ a k.succ<=PI from not_le.mpr hle2,↓reduceIte] using hm2
      rw [L63 hL_lt hfm1 (hL_mem PI hSπ) hle1,
        L63 hL_lt (hL_mem 0 hS0) hfm2 (by linarith)]
      ring
    . push Not at hle1
      have hiff : ∀ r : Fin M,hits k r ↔ (a k.castSucc - PI < mid r /\ mid r < a k.succ - PI):=fun r => by
        simp only [hits]
        constructor
        . rintro (⟨h',_⟩ | ⟨h1',h2'⟩)
          . exfalso;linarith [(hmid_bounds r).2]
          . exact ⟨by linarith,by linarith⟩
        . rintro ⟨h1',h2'⟩;exact Or.inr ⟨by linarith,by linarith⟩
      have hrewrite : ∀ r : Fin M,(if hits k r then w r else 0) =
          (if a k.castSucc - PI < mid r /\ mid r < a k.succ - PI then w r else 0) :=
        fun r => if_congr (hiff r) rfl rfl
      simp_rw [hrewrite];have hfm1 : a k.castSucc - PI ∈ L:=by
        simpa only [fold,show ¬ a k.castSucc<=PI from not_le.mpr hle1,↓reduceIte] using hm1
      have hfm2 : a k.succ - PI ∈ L:=by
        simpa only [fold,show ¬ a k.succ<=PI from not_le.mpr hle2,↓reduceIte] using hm2
      rw [L63 hL_lt hfm1 hfm2 (by linarith)];ring
 set RHS : ℝ:=∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
  (1 - (a k.succ - a k.castSucc) / PI)*q k
 have havg : ∑ r : Fin M,w r*(∑ k ∈ fU.filter (fun k => col k=i_of r),q k) <=
    PI*RHS:=by
  have hstep1' : ∀ r : Fin M,
      ∑ k ∈ fU.filter (fun k => col k=i_of r),q k <=
      ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
        (if ¬ hits k r then q k else 0):=by
    intro r
    rw [<- Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hq k)
    have hcol:=(fmF.mp hk).2;have hnh:=hi_avoid r k hcol;exact fmF.mpr ⟨fmF.mpr ⟨fmU k,hmiss_lt_pi k r hnh⟩,hnh⟩
  calc ∑ r : Fin M,w r*(∑ k ∈ fU.filter (fun k => col k=i_of r),q k)
      <= ∑ r : Fin M,w r*(∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
          (if ¬ hits k r then q k else 0)) :=
        fsLe fun r _ => mlL (hstep1' r) (lL (hw_pos r))
    _ = ∑ r : Fin M,∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
          w r*(if ¬ hits k r then q k else 0):=by simp_rw [fMs]
    _ = ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
          ∑ r : Fin M,w r*(if ¬ hits k r then q k else 0):=Finset.sum_comm
    _ = ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
          (PI - (a k.succ - a k.castSucc))*q k:=by
        refine fsCg rfl fun k hk => ?_
        have hltπ:=(fmF.mp hk).2;have hrew : ∀ r : Fin M,w r*(if ¬ hits k r then q k else 0) =
            (if ¬ hits k r then w r else 0)*q k:=fun r => by split_ifs <;> ring
        simp_rw [hrew,<- sum_mul];congr 1;have hcomp : ∑ r : Fin M,(if ¬ hits k r then w r else 0) +
            ∑ r : Fin M,(if hits k r then w r else 0) = ∑ r : Fin M,w r:=by
          rw [<- fsAd]
          refine fsCg rfl fun r _ => by by_cases h : hits k r <;> simp [h]
        linarith [hsum_hits k hltπ,hsum_w]
    _ = PI*RHS:=by
        simp only [RHS,fMs]
        refine fsCg rfl fun k _ => ?_
        field_simp [nG pi_pos]
 have hneM : (fU : Finset (Fin M)).Nonempty:=⟨⟨0,hM_pos⟩,fmU _⟩
 obtain ⟨rstar,_,hrstar_min⟩:=Finset.exists_min_image fU
  (fun r : Fin M => ∑ k ∈ fU.filter (fun k => col k=i_of r),q k) hneM
 refine ⟨i_of rstar,fun k hcol => hmiss_lt_pi k rstar (hi_avoid rstar k hcol),?_⟩
 have hge : PI*(∑ k ∈ fU.filter (fun k => col k=i_of rstar),q k) <=
    ∑ r : Fin M,w r*(∑ k ∈ fU.filter (fun k => col k=i_of r),q k):=by
  rw [<- hsum_w,sum_mul]
  refine fsLe fun r _ =>
    mlL (hrstar_min r (fmU r)) (lL (hw_pos r))
 exact le_of_mul_le_mul_left (lT hge havg) pi_pos
lemma L65 {N : ℕ} (hN : 3<=N) {P : Fin N -> P2} {v : Fin N -> P2}
   {C : SP} (hK : IsC C) (hC : Cvx ℝ C)
   {c' : ℝ} (hc' : 0 < c') (hvol : vol C=oR c')
   (hP_in : ∀ k : Fin N,P k ∈ C)
   (hv_eq : ∀ k : Fin N,v k=P ⟨(k.val+1) % N,mLd _ (by omega)⟩ - P k)
   (hv_pos : ∀ k : Fin N,0 < L1 (v k))
   (hside : ∀ k : Fin N,C ⊆ {x : P2 | 0<=L0 (v k) (x - P k)})
   (hsupport : ∀ u : P2,∃ a b : Fin N,∑ k : Fin N,max 0 (dot u (v k))<=dot u (P b - P a))
   (hnondeg : ∃ j k : Fin N,L0 (v j) (v k) ≠ 0) :
   ∃ a11 a12 a21 a22 : ℝ,a11*a22 - a12*a21=1 /\
    (∑ k : Fin N,L1 (L3 a11 a12 a21 a22 (v k))<=4*sqrt 3*c') /\
    (∀ k : Fin N,L1 (L3 a11 a12 a21 a22 (v k))<=(4 / sqrt 3)*c'):=by
 set a : ℝ:=∑ k : Fin N,(v k).1 ^ 2;set b : ℝ:=∑ k : Fin N,(v k).1*(v k).2;set c : ℝ:=∑ k : Fin N,(v k).2 ^ 2;set D : ℝ:=a*c - b ^ 2;have h2D : ∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2=2*D:=by
   have hexp : ∀ j k : Fin N,(L0 (v j) (v k)) ^ 2 =
     (v j).1 ^ 2*(v k).2 ^ 2+(v j).2 ^ 2*(v k).1 ^ 2 -
     2*(((v j).1*(v j).2)*((v k).1*(v k).2)):=fun j k => by simp only [L0];ring
   simp_rw [hexp,Finset.sum_sub_distrib,fsAd,<- fMs,<- sum_mul];simp only [D,a,b,c];ring
 have hD_pos : 0 < D:=by
   obtain ⟨j0,k0,hne⟩:=hnondeg
   have hpos : 0 < (L0 (v j0) (v k0)) ^ 2:=sq_pos_of_ne_zero hne;have hle1 : (L0 (v j0) (v k0)) ^ 2 <= ∑ k : Fin N,(L0 (v j0) (v k)) ^ 2 :=
    fsS (f:=fun k => (L0 (v j0) (v k)) ^ 2) (fun k _ => sQ _) (fmU k0)
   have hle2 : ∑ k : Fin N,(L0 (v j0) (v k)) ^ 2 <=
     ∑ j : Fin N,∑ k : Fin N,(L0 (v j) (v k)) ^ 2 :=
    fsS (f:=fun j => ∑ k : Fin N,(L0 (v j) (v k)) ^ 2)
     (fun j _ => fsNn fun k _ => sQ _) (fmU j0)
   linarith
 have ha_nn : 0<=a:=fsNn fun k _ => sQ _
 have hc_nn : 0<=c:=fsNn fun k _ => sQ _
 have ha_pos : 0 < a:=by
   by_contra hle;push Not at hle
   have ha0 : a=0:=le_antisymm hle ha_nn;have : D=-b ^ 2:=by simp only [D,ha0,zero_mul,zero_sub]
   nlinarith [sQ b]
 have hc_pos : 0 < c:=by
   by_contra hle;push Not at hle
   have hc0 : c=0:=le_antisymm hle hc_nn;have : D=-b ^ 2:=by simp only [D,hc0,mul_zero,zero_sub]
   nlinarith [sQ b]
 set s : ℝ:=sqrt D;have hs_pos : 0 < s:=sQp.mpr hD_pos;have hs_sq : s ^ 2=D:=sqS (lL hD_pos);set r : ℝ:=sqrt (a+c+2*s);have hr_pos : 0 < r:=sQp.mpr (by linarith);have hr_sq : r ^ 2=a+c+2*s:=sqS (by linarith);set q : ℝ:=sqrt s;have hq_pos : 0 < q:=sQp.mpr hs_pos;have hq_sq : q ^ 2=s:=sqS (lL hs_pos);set den : ℝ:=r*q;have hden_pos : 0 < den:=mP hr_pos hq_pos;have hden_sq : den ^ 2=(a+c+2*s)*s:=by
   simp only [den,mul_pow,hr_sq,hq_sq]
 have hnorm_eq : ∀ m : Fin N,L1 (L3 ((c+s) / den) (-b / den) (-b / den) ((a+s) / den) (v m)) =
    (∑ k : Fin N,(L0 (v m) (v k)) ^ 2) / s:=by
   intro m
   have hquad : ∑ k : Fin N,(L0 (v m) (v k)) ^ 2 =
     c*(v m).1 ^ 2 - 2*b*(v m).1*(v m).2+a*(v m).2 ^ 2:=by
    have hexp : ∀ k : Fin N,(L0 (v m) (v k)) ^ 2 =
      (v m).1 ^ 2*(v k).2 ^ 2 - 2*((v m).1*(v m).2)*((v k).1*(v k).2) +
      (v m).2 ^ 2*(v k).1 ^ 2:=fun k => by simp only [L0];ring
    simp_rw [hexp,fsAd,Finset.sum_sub_distrib,<- fMs];simp only [a,b,c];ring
   rw [hquad];simp only [L1,L3,LinearMap.coe_mk,AddHom.coe_mk];have h1 : ((c+s) / den*(v m).1 + -b / den*(v m).2) ^ 2 +
     (-b / den*(v m).1+(a+s) / den*(v m).2) ^ 2 =
     (((c+s) ^ 2+b ^ 2)*(v m).1 ^ 2 - 2*b*(a+c+2*s)*(v m).1*(v m).2 +
      ((a+s) ^ 2+b ^ 2)*(v m).2 ^ 2) / den ^ 2:=by ring
   have hcs : (c+s) ^ 2+b ^ 2=c*(a+c+2*s):=by
    have hsb : s ^ 2+b ^ 2=a*c:=by linarith [hs_sq]
    linear_combination hsb
   have has : (a+s) ^ 2+b ^ 2=a*(a+c+2*s):=by
    have hsb : s ^ 2+b ^ 2=a*c:=by linarith [hs_sq]
    linear_combination hsb
   rw [h1,hcs,has,hden_sq];have hne1 : a+c+2*s ≠ 0:=nG (by linarith);have hne2 : s ≠ 0:=nG hs_pos;field_simp [hne1,hne2]
 refine ⟨(c+s) / den,-b / den,-b / den,(a+s) / den,?_,?_,?_⟩
 . have hnum : (c+s)*(a+s) - (-b)*(-b)=(a+c+2*s)*s:=by
    have hsb : a*c - b ^ 2=s ^ 2:=hs_sq.symm;linear_combination hsb
   have h1 : (c+s) / den*((a+s) / den) - -b / den*(-b / den) =
     ((c+s)*(a+s) - (-b)*(-b)) / den ^ 2:=by ring
   rw [h1,hnum,hden_sq,div_self (nG (mP (by linarith) hs_pos))]
 . simp_rw [hnorm_eq,<- sum_div,h2D]
   have hD_le : D<=12*c' ^ 2:=by
    have h1:=polygon_ineq1 hK hC hc' hvol hP_in (fun k => ⟨⟨(k.val+1) % N,mLd _ (by omega)⟩,hv_eq k⟩)
     hside hsupport
    linarith
   have hs_le : s<=2*sqrt 3*c':=by
    have hsq : s ^ 2<=(2*sqrt 3*c') ^ 2:=by
     rw [hs_sq,mul_pow,mul_pow,sqS (by norm_num : (0 : ℝ)<=3)];linarith
    have hR : 0<=2*sqrt 3*c':=by positivity
    exact (sq_le_sq₀ (lL hs_pos) hR).mp hsq
   have h2Ds : 2*D / s=2*s:=by
    rw [<- hs_sq];field_simp [nG hs_pos]
   rw [h2Ds];linarith
 . intro m
   rw [hnorm_eq m];have h2:=polygon_ineq2 hN hK hC hc' hvol hP_in hv_eq hv_pos hside hsupport m;rw [h2D] at h2;have hsq : ((∑ k : Fin N,(L0 (v m) (v k)) ^ 2) / s) ^ 2<=((4 / sqrt 3)*c') ^ 2:=by
    rw [div_pow,hs_sq,div_le_iff₀ hD_pos,mul_pow,div_pow,sqS (by norm_num : (0 : ℝ)<=3)];linarith
   have hnnL : 0<=(∑ k : Fin N,(L0 (v m) (v k)) ^ 2) / s :=
    dN (fsNn fun k _ => sQ _) (lL hs_pos)
   have hnnR : 0<=(4 / sqrt 3)*c':=by positivity
   exact (sq_le_sq₀ hnnL hnnR).mp hsq
lemma L66 {α β : ℝ} (hα : 0<=α) (hβ : 0<=β) (hsum : α+β < PI) :
   sin α*sin β / (2*sin (α+β))<=(1 / 4)*Real.tan ((α+β) / 2):=by
 rcases eL (add_nonneg hα hβ) with h0 | hpos
 . have hα0 : α=0:=by linarith
   have hβ0 : β=0:=by linarith
   simp [hα0,hβ0]
 . have hs : 0 < sin (α+β):=sP hpos hsum
   have hs2 : 0 < sin ((α+β) / 2):=sP (by linarith) (by linarith);have hc2 : 0 < cos ((α+β) / 2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩;have hnum : 2*sin α*sin β<=2*(sin ((α+β) / 2)) ^ 2:=by
    have h1 : 2*sin α*sin β=cos (α - β) - cos (α+β):=by
     rw [cSb,cos_add];ring
    have h2 : 1 - cos (α+β)=2*(sin ((α+β) / 2)) ^ 2:=by
     have:=Real.cos_two_mul ((α+β) / 2);have hsq:=s2c2 ((α+β) / 2);rw [show 2*((α+β) / 2)=α+β by ring] at this;linarith
    linarith [Real.cos_le_one (α - β)]
   have hden : sin (α+β)=2*sin ((α+β) / 2)*cos ((α+β) / 2):=by
    have:=Real.sin_two_mul ((α+β) / 2);rwa [show 2*((α+β) / 2)=α+β by ring] at this
   rw [Real.tan_eq_sin_div_cos,div_le_iff₀ (by positivity)];rw [hden];have hmul : (1 / 4)*(sin ((α+β) / 2) / cos ((α+β) / 2)) *
     (2*(2*sin ((α+β) / 2)*cos ((α+β) / 2))) =
     (sin ((α+β) / 2)) ^ 2:=by
    field_simp [nG hc2];ring
   rw [hmul];linarith
lemma d0_color_selection {N : ℕ} {L2 : Fin N -> ℝ} {c' : ℝ} (hc' : 0 < c')
  (hL2_nn : ∀ k,0<=L2 k)
  (hsum_L2 : ∑ k : Fin N,L2 k<=4*sqrt 3*c')
  (hmax_L2 : ∀ k : Fin N,L2 k<=(4 / sqrt 3)*c')
  {a : Fin (N+1) -> ℝ} (ha0 : a 0=0) (haN : a (Fin.last N)=2*PI)
  (ha_mono : ∀ k : Fin N,a k.castSucc<=a k.succ)
  (col : Fin N -> Fin 3)
  {α β : Fin N -> ℝ} (hα : ∀ k,0<=α k) (hβ : ∀ k,0<=β k)
  (hγ : ∀ k,α k+β k=a k.succ - a k.castSucc) :
  ∃ i : Fin 3,
    (∀ k : Fin N,col k=i -> α k+β k < PI) /\
    ∑ k ∈ fU.filter (fun k => col k=i),
      (L2 k*sin (α k)*sin (β k) / (2*sin (α k+β k)))<=c':=by
 set q : Fin N -> ℝ:=fun k =>
  if a k.succ - a k.castSucc < PI then
    L2 k*sin (α k)*sin (β k) / (2*sin (α k+β k))
  else 0
 have hq_nn : ∀ k : Fin N,0<=q k:=by
  intro k;simp only [q];split_ifs with hlt
  . rcases eL (add_nonneg (hα k) (hβ k)) with h0 | hpos
    . have hα0 : α k=0:=by linarith [hα k,hβ k]
      simp [hα0]
    . have hsα : 0<=sin (α k):=sN (hα k) (by linarith [hβ k,hγ k])
      have hsβ : 0<=sin (β k):=sN (hβ k) (by linarith [hα k,hγ k]);have hss : 0 < sin (α k+β k):=sP hpos (by linarith [hγ k]);have : 0<=L2 k:=hL2_nn k;positivity
  . exact le_rfl
 obtain ⟨i,hi_lt,hi_sum⟩:=L64 ha0 haN ha_mono col hq_nn
 refine ⟨i,fun k hcol => by rw [hγ k];exact hi_lt k hcol,?_⟩
 have hsum_eq : ∑ k ∈ fU.filter (fun k => col k=i),
    (L2 k*sin (α k)*sin (β k) / (2*sin (α k+β k))) =
    ∑ k ∈ fU.filter (fun k => col k=i),q k:=by
  refine fsCg rfl fun k hk => ?_
  have hlt:=hi_lt k (fmF.mp hk).2;simp only [q,hlt,↓reduceIte]
 rw [hsum_eq];set c0 : ℝ:=sqrt 3 - 4*PI / 9;set c1 : ℝ:=2 / 3 - sqrt 3 / PI;have hc0_pos : 0 < c0:=by
  have hs3 : (1.73 : ℝ) < sqrt 3:=by
    have : (1.73 : ℝ) ^ 2 < 3:=by norm_num
    nlinarith [sqS (by norm_num : (0 : ℝ)<=3),sQn 3]
  have hpi : PI < 3.15:=Real.pi_lt_d2;simp only [c0];linarith
 have hc1_pos : 0 < c1:=by
  have hs3 : sqrt 3 < 1.74:=by
    have : (3 : ℝ) < 1.74 ^ 2:=by norm_num
    nlinarith [sqS (by norm_num : (0 : ℝ)<=3),sQn 3]
  have hpi : (3.14 : ℝ) < PI:=Real.pi_gt_d2;simp only [c1];have : sqrt 3 / PI < 2 / 3:=by
    rw [div_lt_iff₀ pi_pos];linarith
  linarith
 have hterm_le : ∀ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
    (1 - (a k.succ - a k.castSucc) / PI)*q k <=
    (L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)):=by
  intro k hk
  have hlt:=(fmF.mp hk).2;have hnn : 0<=a k.succ - a k.castSucc:=sub_nonneg.mpr (ha_mono k);have h1m : 0<=1 - (a k.succ - a k.castSucc) / PI:=by
    rw [sub_nonneg,div_le_one pi_pos];exact lL hlt
  simp only [q,hlt,↓reduceIte];have htrig:=L66 (hα k) (hβ k) (by linarith [hγ k]);have hq_le : L2 k*sin (α k)*sin (β k) / (2*sin (α k+β k)) <=
      (L2 k / 4)*Real.tan ((a k.succ - a k.castSucc) / 2):=by
    have hrew : L2 k*sin (α k)*sin (β k) / (2*sin (α k+β k)) =
       L2 k*(sin (α k)*sin (β k) / (2*sin (α k+β k))):=by ring
    rw [hrew,<- hγ k]
    calc L2 k*(sin (α k)*sin (β k) / (2*sin (α k+β k)))
       <= L2 k*((1 / 4)*Real.tan ((α k+β k) / 2)) :=
        mlL htrig (hL2_nn k)
      _ = (L2 k / 4)*Real.tan ((α k+β k) / 2):=by ring
  have hf:=f_concave_le hnn hlt
  calc (1 - (a k.succ - a k.castSucc) / PI) *
       (L2 k*sin (α k)*sin (β k) / (2*sin (α k+β k)))
      <= (1 - (a k.succ - a k.castSucc) / PI) *
       ((L2 k / 4)*Real.tan ((a k.succ - a k.castSucc) / 2)) :=
       mlL hq_le h1m
    _ = (L2 k / 4)*((1 - (a k.succ - a k.castSucc) / PI) *
       Real.tan ((a k.succ - a k.castSucc) / 2)):=by ring
    _ <= (L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)) :=
       mlL hf (by linarith [hL2_nn k])
 have hsum_γ : ∑ k : Fin N,(a k.succ - a k.castSucc)=2*PI:=by
  set f : ℕ -> ℝ:=fun n => if h : n < N+1 then a ⟨n,h⟩ else 0
  have hrew : ∑ k : Fin N,(a k.succ - a k.castSucc) = ∑ n ∈ Finset.Ico 0 N,(f (n+1) - f n):=by
    have hrew1 : ∑ k : Fin N,(a k.succ - a k.castSucc) = ∑ k : Fin N,(f (k.val+1) - f k.val):=by
      refine fsCg rfl fun k _ => ?_
      simp only [f,show k.val < N+1 by omega,show k.val+1 < N+1 by omega,↓reduceDIte]
      rfl
    rw [hrew1,Fin.sum_univ_eq_sum_range (fun n => f (n+1) - f n),<- Nat.Ico_zero_eq_range]
  rw [hrew,L61 f (Nat.zero_le N)];simp only [f,Nat.lt_succ_self,Nat.zero_lt_succ,↓reduceDIte];have h0 : (⟨0,Nat.zero_lt_succ N⟩ : Fin (N+1))=0:=rfl;have hN : (⟨N,Nat.lt_succ_self N⟩ : Fin (N+1))=Fin.last N:=rfl;rw [h0,hN,haN,ha0,sub_zero]
 have hfull_le : ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
    (L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)) <=
    ∑ k : Fin N,(L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)):=by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
  have hnn1 : 0<=L2 k / 4:=by linarith [hL2_nn k]
  have hnn2 : 0<=a k.succ - a k.castSucc:=sub_nonneg.mpr (ha_mono k);exact mN hnn1 (by nlinarith)
 have hsplit : ∑ k : Fin N,(L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)) =
    (c0 / 4)*(∑ k : Fin N,L2 k)+(c1 / 4)*(∑ k : Fin N,L2 k*(a k.succ - a k.castSucc)):=by
  have h1 : ∀ k : Fin N,(L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)) =
      (c0 / 4)*L2 k+(c1 / 4)*(L2 k*(a k.succ - a k.castSucc)):=fun k => by ring
  simp_rw [h1,fsAd,<- fMs]
 have hterm2 : ∑ k : Fin N,L2 k*(a k.succ - a k.castSucc)<=((4 / sqrt 3)*c')*(2*PI):=by
  calc ∑ k : Fin N,L2 k*(a k.succ - a k.castSucc)
      <= ∑ k : Fin N,((4 / sqrt 3)*c')*(a k.succ - a k.castSucc) :=
       fsLe fun k _ =>
        mlR (hmax_L2 k) (sub_nonneg.mpr (ha_mono k))
    _ = ((4 / sqrt 3)*c') * ∑ k : Fin N,(a k.succ - a k.castSucc):=(fMs _ _ _).symm
    _ = ((4 / sqrt 3)*c')*(2*PI):=by rw [hsum_γ]
 have hcancel : (c0 / 4)*(4*sqrt 3*c')+(c1 / 4)*(((4 / sqrt 3)*c')*(2*PI))=c':=by
  have hs3 : sqrt 3 ≠ 0:=nG (sQp.mpr (by norm_num));have hs3sq : sqrt 3 ^ 2=3:=sqS (by norm_num);simp only [c0,c1];field_simp [hs3,nG pi_pos];rw [hs3sq];ring
 calc ∑ k ∈ fU.filter (fun k => col k=i),q k
    <= ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
       (1 - (a k.succ - a k.castSucc) / PI)*q k:=hi_sum
  _ <= ∑ k ∈ fU.filter (fun k => a k.succ - a k.castSucc < PI),
       (L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)):=fsLe hterm_le
  _ <= ∑ k : Fin N,(L2 k / 4)*(c0+c1*(a k.succ - a k.castSucc)):=hfull_le
  _ = (c0 / 4)*(∑ k : Fin N,L2 k)+(c1 / 4)*(∑ k : Fin N,L2 k*(a k.succ - a k.castSucc)):=hsplit
  _ <= (c0 / 4)*(4*sqrt 3*c')+(c1 / 4)*(((4 / sqrt 3)*c')*(2*PI)) :=
      add_le_add (mlL hsum_L2 (by positivity))
       (mlL hterm2 (by positivity))
  _ = c':=hcancel
noncomputable def L67 (u : P2) : ℝ :=
 let a:=Complex.arg ⟨u.1,u.2⟩
 if 0<=a then a else a+2*PI
lemma L68 (u : P2) : 0<=L67 u /\ L67 u < 2*PI:=by
 unfold L67;dsimp only;have h1 : -PI < Complex.arg ⟨u.1,u.2⟩:=Complex.neg_pi_lt_arg _;have h2 : Complex.arg ⟨u.1,u.2⟩<=PI:=Complex.arg_le_pi _
 split_ifs with h
 . exact ⟨h,by linarith [pi_pos]⟩
 . exact ⟨by linarith,by linarith⟩
lemma L69 {u : P2} (_hu : 0 < L1 u) :
   u=(sqrt (L1 u)*cos (L67 u),
      sqrt (L1 u)*sin (L67 u)):=by
 let z : ℂ:=⟨u.1,u.2⟩;have hnorm : ‖z‖ = sqrt (L1 u):=by
   rw [Complex.norm_def,Complex.normSq_apply];simp only [z,L1,sq]
 have hcos : cos (L67 u)=cos z.arg:=by
   unfold L67;dsimp only [z]
   split_ifs
   . rfl
   . exact c2p _
 have hsin : sin (L67 u)=sin z.arg:=by
   unfold L67;dsimp only [z]
   split_ifs
   . rfl
   . exact s2p _
 rw [hcos,hsin,<- hnorm];have hre : ‖z‖ * cos z.arg=z.re:=Complex.norm_mul_cos_arg z;have him : ‖z‖ * sin z.arg=z.im:=Complex.norm_mul_sin_arg z
 ext
 . exact hre.symm
 . exact him.symm
lemma L70 {α β : ℝ}
   (hα : 0<=α /\ α < 2*PI) (hβ : 0<=β /\ β < 2*PI)
   (hc : cos α=cos β) (hs : sin α=sin β) : α=β:=by
 by_contra hne
 have hcd : cos (α - β)=1:=by
   rw [cSb,hc,hs,<- sq,<- sq,c2s2]
 have hsin2 : (sin ((α - β) / 2)) ^ 2=0:=by
   have h1:=Real.cos_two_mul ((α - β) / 2);have h2:=s2c2 ((α - β) / 2);rw [show 2*((α - β) / 2)=α - β by ring,hcd] at h1;linarith
 have hsin0 : sin ((α - β) / 2)=0:=sq_eq_zero_iff.mp hsin2
 rcases lt_or_gt_of_ne hne with hlt | hgt
 . have hpos : 0 < sin ((β - α) / 2) :=
    sP (by linarith) (by linarith)
   have hneg : sin ((β - α) / 2)=-sin ((α - β) / 2):=by
    rw [<- sin_neg];congr 1;ring
   linarith
 . have hpos : 0 < sin ((α - β) / 2) :=
    sP (by linarith) (by linarith)
   linarith
lemma L71 {u v : P2} (hu : 0 < L1 u) (hv : 0 < L1 v)
  (hnot : ∀ t : ℝ,0 < t -> u ≠ t • v) : L67 u ≠ L67 v:=by
 intro heq
 have hu':=L69 hu;have hv':=L69 hv;rw [heq] at hu';set c:=cos (L67 v);set s:=sin (L67 v);set ru:=sqrt (L1 u);set rv:=sqrt (L1 v);have hru : 0 < ru:=sQp.mpr hu;have hrv : 0 < rv:=sQp.mpr hv
 refine hnot (ru / rv) (dP hru hrv) ?_
 rw [hu',hv']
 ext <;> simp only [smF,smS,sEm] <;> field_simp [nG hrv]
structure TaggedHP where
 n : P2
 h : ℝ
 col : Fin 3
def L72 (H : TaggedHP) : SP:={x : P2 | dot H.n x<=H.h}
noncomputable def hMax (K : SP) (u : P2) : ℝ:=sSup (dot u '' K)
lemma L73 {K : SP} (hK : IsC K) (u : P2) {x : P2} (hx : x ∈ K) :
  dot u x<=hMax K u:=by
 have hbdd : BddAbove (dot u '' K) :=
  (hK.image (by unfold dot;fun_prop : Cnt (dot u))).bddAbove
 exact le_csSup hbdd ⟨x,hx,rfl⟩
lemma L74 {K : SP} (hK : IsC K) (hne : K.Nonempty) (u : P2) :
  ∃ x ∈ K,dot u x=hMax K u:=by
 have hcont : Cnt (dot u):=by unfold dot;fun_prop
 obtain ⟨x,hxK,hxmax⟩:=hK.exists_isMaxOn hne hcont.continuousOn
 refine ⟨x,hxK,le_antisymm (L73 hK u hxK) ?_⟩
 exact csSup_le (hne.image _) (by rintro _ ⟨y,hy,rfl⟩;exact hxmax hy)
lemma L75 {K : SP} (hK : IsC K) (hne : K.Nonempty) :
  Cnt (hMax K):=by
 obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0 : P2)
 set M : ℝ:=max R 0+1;have hM_pos : 0 < M:=by positivity
 have hcoord : ∀ x ∈ K,|x.1| <= M /\ |x.2| <= M:=by
  intro x hx
  have hx' : dist x (0 : P2)<=R:=hR hx;have h1 : |x.1| <= dist x (0 : P2):=by
   rw [Prod.dist_eq];exact lT (by simp) (le_max_left _ _)
  have h2 : |x.2| <= dist x (0 : P2):=by
   rw [Prod.dist_eq];exact lT (by simp) (le_max_right _ _)
  exact ⟨by linarith [le_max_left R 0],by linarith [le_max_left R 0]⟩
 rw [Metric.continuous_iff]
 intro u ε hε
 refine ⟨ε / (2*M+1),dP hε (by linarith),fun v hv => ?_⟩
 have hv1 : |v.1 - u.1| < ε / (2*M+1):=by
  rw [Prod.dist_eq] at hv;exact lt_of_le_of_lt (by rw [<- dEq];exact le_max_left (dist v.1 u.1) (dist v.2 u.2)) hv
 have hv2 : |v.2 - u.2| < ε / (2*M+1):=by
  rw [Prod.dist_eq] at hv;exact lt_of_le_of_lt (by rw [<- dEq];exact le_max_right (dist v.1 u.1) (dist v.2 u.2)) hv
 have hdiff : ∀ x ∈ K,|dot v x - dot u x| <= 2*M*(ε / (2*M+1)):=by
  intro x hx
  obtain ⟨hx1,hx2⟩:=hcoord x hx
  have hrew : dot v x - dot u x=(v.1 - u.1)*x.1+(v.2 - u.2)*x.2:=by simp only [dot];ring
  rw [hrew]
  calc |(v.1 - u.1)*x.1+(v.2 - u.2)*x.2|
    <= |(v.1 - u.1)*x.1| + |(v.2 - u.2)*x.2| := abs_add_le _ _
   _ = |v.1 - u.1| * |x.1| + |v.2 - u.2| * |x.2| := by rw [abs_mul,abs_mul]
   _ <= (ε / (2*M+1))*M+(ε / (2*M+1))*M :=
     add_le_add (mul_le_mul (lL hv1) hx1 (abs_nonneg _) (by positivity))
      (mul_le_mul (lL hv2) hx2 (abs_nonneg _) (by positivity))
   _ = 2*M*(ε / (2*M+1)):=by ring
 obtain ⟨xv,hxvK,hxv⟩:=L74 hK hne v
 obtain ⟨xu,hxuK,hxu⟩:=L74 hK hne u
 have h1 : hMax K v - hMax K u<=2*M*(ε / (2*M+1)):=by
  have hle:=L73 hK u hxvK;have hd:=(abs_le.mp (hdiff xv hxvK)).2;linarith
 have h2 : hMax K u - hMax K v<=2*M*(ε / (2*M+1)):=by
  have hle:=L73 hK v hxuK;have hd:=(abs_le.mp (hdiff xu hxuK)).1;linarith
 rw [dEq,abs_lt];have hlt : 2*M*(ε / (2*M+1)) < ε:=by
  rw [mul_div_assoc',div_lt_iff₀ (by linarith)];nlinarith
 exact ⟨by linarith,by linarith⟩
lemma L76 (L : List TaggedHP) :
  ∃ S : List TaggedHP,
    (∀ H ∈ S,H ∈ L) /\
    (⋂ H ∈ S,L72 H)=(⋂ H ∈ L,L72 H) /\
    (∀ i : Fin S.length,∃ z : P2,
     (S.get i).h < dot (S.get i).n z /\
     ∀ j : Fin S.length,j ≠ i -> dot (S.get j).n z<=(S.get j).h):=by
 induction hn : L.length using Nat.strong_induction_on generalizing L with
 | _ n ih =>
  by_cases hirr : ∀ i : Fin L.length,∃ z : P2,
     (L.get i).h < dot (L.get i).n z /\
     ∀ j : Fin L.length,j ≠ i -> dot (L.get j).n z<=(L.get j).h
  . exact ⟨L,fun _ h => h,rfl,hirr⟩
  . push Not at hirr
    obtain ⟨i,hi⟩:=hirr
    set L' : List TaggedHP:=L.eraseIdx i.val;have hlen : L'.length < n:=by
     rw [<- hn];simp only [L',List.length_eraseIdx_of_lt i.isLt];have:=i.isLt;omega
    have hsub : ∀ H ∈ L',H ∈ L:=fun H hH => List.mem_of_mem_eraseIdx hH
    have hinter : (⋂ H ∈ L',L72 H)=(⋂ H ∈ L,L72 H):=by
     ext x;simp only [mem_iInter,L72,mOp]
     constructor
     . intro hx H hH
       obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hH
       have hall : ∀ k : Fin L.length,k ≠ i -> dot (L.get k).n x<=(L.get k).h:=by
         intro k hki
         have hmem : L.get k ∈ L':=by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
          . have hlt' : k.val < L'.length:=by rw [List.length_eraseIdx_of_lt i.isLt];omega
            have heq : L'.get ⟨k.val,hlt'⟩=L.get k:=by
             simpa [L'] using List.getElem_eraseIdx_of_lt (l:=L) (i:=i.val) (j:=k.val) hlt' hlt
            rw [<- heq];exact List.get_mem _ _
          . have hlt' : k.val - 1 < L'.length:=by rw [List.length_eraseIdx_of_lt i.isLt];omega
            have hge : i.val<=k.val - 1:=by omega
            have heq : L'.get ⟨k.val - 1,hlt'⟩=L.get k:=by
             have:=List.getElem_eraseIdx_of_ge (l:=L) (i:=i.val) (j:=k.val - 1) hlt' hge;have hk1 : k.val - 1+1=k.val:=by omega
             simpa [L',hk1] using this
            rw [<- heq];exact List.get_mem _ _
         exact hx (L.get k) hmem
       by_cases hji : j=i
       . subst hji
         by_contra hlt;push Not at hlt
         obtain ⟨k,hki,hk⟩:=hi x hlt
         exact absurd (hall k hki) (not_le.mpr hk)
       . exact hall j hji
     . intro hx H hH;exact hx H (hsub H hH)
    obtain ⟨S,hS_sub,hS_int,hS_irr⟩:=ih L'.length hlen L' rfl
    exact ⟨S,fun H hH => hsub H (hS_sub H hH),hS_int.trans hinter,hS_irr⟩
structure PolyRep (C : SP) where
 N : ℕ
 hN : 3<=N
 ψ : Fin N -> ℝ
 h : Fin N -> ℝ
 col : Fin N -> Fin 3
 P : Fin N -> P2
 ℓ : Fin N -> ℝ
 hψ_mem : ∀ k : Fin N,0<=ψ k /\ ψ k < 2*PI
 hψ_strict : StrictMono ψ
 hθ_lt : ∀ k : Fin N,
  (if hk : k.val+1 < N then ψ ⟨k.val+1,hk⟩ else ψ ⟨0,by omega⟩+2*PI) - ψ k < PI
 hℓ_pos : ∀ k : Fin N,0 < ℓ k
 hC_eq : C = ⋂ k : Fin N,{x : P2 | dot (cos (ψ k),sin (ψ k)) x<=h k}
 hP_in : ∀ k : Fin N,P k ∈ C
 hP_on_prev : ∀ k : Fin N,
  dot (cos (ψ ⟨(k.val+N - 1) % N,mLd _ (by omega)⟩),
    sin (ψ ⟨(k.val+N - 1) % N,mLd _ (by omega)⟩)) (P k) =
   h ⟨(k.val+N - 1) % N,mLd _ (by omega)⟩
 hP_on_curr : ∀ k : Fin N,dot (cos (ψ k),sin (ψ k)) (P k)=h k
 hedge_vec : ∀ k : Fin N,
  P ⟨(k.val+1) % N,mLd _ (by omega)⟩ - P k =
   (ℓ k) • (-sin (ψ k),cos (ψ k))
namespace PolyRep
def nxt {C : SP} (R : PolyRep C) (k : Fin R.N) : Fin R.N :=
 ⟨(k.val+1) % R.N,mLd _ (by have:=R.hN;omega)⟩
def prv {C : SP} (R : PolyRep C) (k : Fin R.N) : Fin R.N :=
 ⟨(k.val+R.N - 1) % R.N,mLd _ (by have:=R.hN;omega)⟩
noncomputable def uvec {C : SP} (R : PolyRep C) (k : Fin R.N) : P2 :=
 (cos (R.ψ k),sin (R.ψ k))
noncomputable def edir {C : SP} (R : PolyRep C) (k : Fin R.N) : P2 :=
 (-sin (R.ψ k),cos (R.ψ k))
noncomputable def v {C : SP} (R : PolyRep C) (k : Fin R.N) : P2 :=
 R.P (R.nxt k) - R.P k
noncomputable def θ {C : SP} (R : PolyRep C) (k : Fin R.N) : ℝ :=
 if k.val=0 then R.ψ k+2*PI - R.ψ (R.prv k) else R.ψ k - R.ψ (R.prv k)
lemma nxt_prv {C : SP} (R : PolyRep C) (k : Fin R.N) : R.nxt (R.prv k)=k:=by
 ext;simp only [nxt,prv]
 have hN:=R.hN;have hk:=k.isLt
 by_cases h0 : k.val=0
 . have hmod : (k.val+R.N - 1) % R.N=R.N - 1:=by
    rw [h0,zero_add];exact mLt (by omega)
   rw [hmod,show R.N - 1+1=R.N by omega,Nat.mod_self,h0]
 . have hmod : (k.val+R.N - 1) % R.N=k.val - 1:=by
    rw [show k.val+R.N - 1=R.N+(k.val - 1) by omega,aMl];exact mLt (by omega)
   rw [hmod,show k.val - 1+1=k.val by omega,mLt hk]
lemma prv_nxt {C : SP} (R : PolyRep C) (k : Fin R.N) : R.prv (R.nxt k)=k:=by
 ext;simp only [nxt,prv]
 have hN:=R.hN;have hk:=k.isLt
 by_cases h1 : k.val+1 < R.N
 . rw [mLt h1,show k.val+1+R.N - 1=R.N+k.val by omega,
    aMl,mLt hk]
 . have heq : k.val+1=R.N:=by omega
   rw [heq,Nat.mod_self,zero_add,mLt (by omega)];omega
lemma nxt_ne_self {C : SP} (R : PolyRep C) (k : Fin R.N) : R.nxt k ≠ k:=by
 intro heq
 have hval:=congr_arg Fin.val heq;simp only [nxt] at hval;have hN:=R.hN;have hk:=k.isLt
 by_cases h1 : k.val+1 < R.N
 . rw [mLt h1] at hval;omega
 . have : k.val+1=R.N:=by omega
   rw [this,Nat.mod_self] at hval;omega
lemma θ_pos {C : SP} (R : PolyRep C) (k : Fin R.N) : 0 < R.θ k:=by
 unfold θ;have hN:=R.hN;have hk:=k.isLt
 split_ifs with h0
 . have hp:=(R.hψ_mem (R.prv k)).2
   have hc:=(R.hψ_mem k).1;linarith
 . have hlt : R.prv k < k:=by
    show (R.prv k).val < k.val
    simp only [prv];rw [show k.val+R.N - 1=R.N+(k.val - 1) by omega,aMl,
     mLt (by omega)]
    omega
   linarith [R.hψ_strict hlt]
lemma θ_lt_pi {C : SP} (R : PolyRep C) (k : Fin R.N) : R.θ k < PI:=by
 have hN:=R.hN;have hk:=k.isLt;have hgap:=R.hθ_lt (R.prv k);unfold θ
 split_ifs with h0
 . have hpv : (R.prv k).val=R.N - 1:=by
    simp only [prv,h0,zero_add];exact mLt (by omega)
   have hnot : ¬ ((R.prv k).val+1 < R.N):=by omega
   rw [dif_neg hnot] at hgap;have hψ0 : R.ψ k=R.ψ ⟨0,by omega⟩:=congr_arg R.ψ (Fin.ext h0);rw [hψ0];exact hgap
 . have hpv : (R.prv k).val=k.val - 1:=by
    simp only [prv];rw [show k.val+R.N - 1=R.N+(k.val - 1) by omega,aMl];exact mLt (by omega)
   have hlt : (R.prv k).val+1 < R.N:=by omega
   rw [dif_pos hlt] at hgap;have hkeq : (⟨(R.prv k).val+1,hlt⟩ : Fin R.N)=k:=Fin.ext (by dsimp;omega);rw [hkeq] at hgap;exact hgap
lemma v_eq_smul {C : SP} (R : PolyRep C) (k : Fin R.N) :
 R.v k=(R.ℓ k) • R.edir k:=R.hedge_vec k
lemma normSq_v {C : SP} (R : PolyRep C) (k : Fin R.N) :
  L1 (R.v k)=(R.ℓ k) ^ 2:=by
 rw [R.v_eq_smul k];simp only [edir,L1,smF,smS,sEm];have hsc:=s2c2 (R.ψ k);linear_combination (R.ℓ k) ^ 2*hsc
lemma normSq_v_pos {C : SP} (R : PolyRep C) (k : Fin R.N) :
  0 < L1 (R.v k):=by
 rw [R.normSq_v k];exact sq_pos_of_pos (R.hℓ_pos k)
lemma cross_v_sub_eq {C : SP} (R : PolyRep C) (k : Fin R.N) (x : P2) :
  L0 (R.v k) (x - R.P k)=R.ℓ k*(R.h k - dot (R.uvec k) x):=by
 have hP:=R.hP_on_curr k;rw [R.v_eq_smul k];simp only [L0,edir,uvec,dot,smF,smS,sEm,
  fS,sdS] at hP ⊢
 linear_combination R.ℓ k*hP
lemma side_iff {C : SP} (R : PolyRep C) (k : Fin R.N) (x : P2) :
  0<=L0 (R.v k) (x - R.P k) ↔ dot (R.uvec k) x<=R.h k:=by
 rw [R.cross_v_sub_eq k x,mul_nonneg_iff_of_pos_left (R.hℓ_pos k),sub_nonneg]
lemma hside {C : SP} (R : PolyRep C) (k : Fin R.N) :
  C ⊆ {x : P2 | 0<=L0 (R.v k) (x - R.P k)} := by
 intro x hx
 change 0<=L0 (R.v k) (x - R.P k);rw [R.side_iff k x];have hx' : x ∈ ⋂ k : Fin R.N,{x : P2 | dot (cos (R.ψ k),sin (R.ψ k)) x<=R.h k} :=
  R.hC_eq ▸ hx
 rw [mem_iInter] at hx';exact hx' k
lemma hnondeg {C : SP} (R : PolyRep C) :
  ∃ j k : Fin R.N,L0 (R.v j) (R.v k) ≠ 0:=by
 have hN:=R.hN;let k0 : Fin R.N:=⟨0,by omega⟩;let k1 : Fin R.N:=⟨1,by omega⟩
 refine ⟨k0,k1,?_⟩
 rw [R.v_eq_smul k0,R.v_eq_smul k1];have hcr : L0 ((R.ℓ k0) • R.edir k0) ((R.ℓ k1) • R.edir k1) =
   R.ℓ k0*R.ℓ k1*sin (R.ψ k1 - R.ψ k0):=by
  simp only [L0,edir,smF,smS,sEm,sSb];ring
 rw [hcr];have h01 : 0 < R.ψ k1 - R.ψ k0:=by
  have : k0 < k1:=by show (0 : ℕ) < 1;omega
  linarith [R.hψ_strict this]
 have hlt : R.ψ k1 - R.ψ k0 < PI:=by
  have hgap:=R.hθ_lt k0;have h1 : k0.val+1 < R.N:=by simp [k0];omega
  rw [dif_pos h1] at hgap;simpa [k0,k1] using hgap
 exact nG (mP (mP (R.hℓ_pos k0) (R.hℓ_pos k1))
  (sP h01 hlt))
lemma mem_C_iff {C : SP} (R : PolyRep C) (x : P2) :
  x ∈ C ↔ ∀ k : Fin R.N,dot (R.uvec k) x<=R.h k:=by
 conv_lhs => rw [R.hC_eq]
 rw [mem_iInter];rfl
lemma sum_v_arc {C : SP} (R : PolyRep C) (a : Fin R.N) (m : ℕ) :
  ∑ t ∈ Finset.range m,R.v ⟨(a.val+t) % R.N,mLd _ (by have:=R.hN;omega)⟩ =
   R.P ⟨(a.val+m) % R.N,mLd _ (by have:=R.hN;omega)⟩ - R.P a:=by
 have hN : 0 < R.N:=by have:=R.hN;omega
 induction m with
 | zero =>
  simp only [Finset.range_zero,Finset.sum_empty,add_zero];have ha : (⟨a.val % R.N,mLd _ hN⟩ : Fin R.N)=a:=Fin.ext (mLt a.isLt);rw [ha,sub_self]
 | succ m ih =>
  rw [Finset.sum_range_succ,ih];simp only [v,nxt];have hmod : ((a.val+m) % R.N+1) % R.N=(a.val+(m+1)) % R.N:=by
   rw [<- add_assoc,Nat.add_mod,Nat.mod_mod,<- Nat.add_mod]
  have hfin : (⟨((a.val+m) % R.N+1) % R.N,mLd _ hN⟩ : Fin R.N) =
    ⟨(a.val+(m+1)) % R.N,mLd _ hN⟩:=Fin.ext hmod
  rw [hfin]
  ext <;> simp only [fA,sdA,fS,sdS] <;> ring
lemma hsupport {C : SP} (R : PolyRep C) (u : P2) :
   ∃ a b : Fin R.N,∑ k : Fin R.N,max 0 (dot u (R.v k))<=dot u (R.P b - R.P a):=by
 have hN:=R.hN
 by_cases hu0 : L1 u=0
 . have hu : u=(0,0):=by
     have h1 : u.1 ^ 2+u.2 ^ 2=0:=hu0
     ext <;> nlinarith [sQ u.1,sQ u.2]
   subst hu
   refine ⟨⟨0,by omega⟩,⟨0,by omega⟩,?_⟩
   simp [dot]
 . have hu_pos : 0 < L1 u:=lt_of_le_of_ne (by unfold L1;positivity) (Ne.symm hu0)
   set φ : ℝ:=L67 u;set r : ℝ:=sqrt (L1 u);have hr : 0 < r:=sQp.mpr hu_pos;have hφ_mem:=L68 u;have hu_eq : u=(r*cos φ,r*sin φ):=L69 hu_pos;have hdot_eq : ∀ k : Fin R.N,dot u (R.v k)=r*R.ℓ k*sin (φ - R.ψ k):=by
     intro k
     rw [hu_eq,R.v_eq_smul k];simp only [dot,edir,smF,smS,sEm,sSb];ring
   set S : Finset (Fin R.N):=fU.filter (fun k => 0 < dot u (R.v k))
   have hsum_S : ∑ k : Fin R.N,max 0 (dot u (R.v k)) = ∑ k ∈ S,dot u (R.v k):=by
     rw [<- Finset.sum_filter_add_sum_filter_not fU (fun k => 0 < dot u (R.v k))]
     have h1 : ∑ k ∈ S,max 0 (dot u (R.v k)) = ∑ k ∈ S,dot u (R.v k) :=
      fsCg rfl fun k hk => max_eq_right (lL (fmF.mp hk).2)
     have h2 : ∑ k ∈ fU.filter (fun k => ¬ 0 < dot u (R.v k)),max 0 (dot u (R.v k))=0 :=
      Finset.sum_eq_zero fun k hk => max_eq_left (not_lt.mp (fmF.mp hk).2)
     rw [h1,h2,add_zero]
   rw [hsum_S]
   by_cases hSne : S.Nonempty
   .
     set δ : Fin R.N -> ℝ:=fun k => if R.ψ k<=φ then φ - R.ψ k else φ+2*PI - R.ψ k
     have hδ_mem : ∀ k : Fin R.N,0<=δ k /\ δ k < 2*PI:=by
      intro k;simp only [δ]
      have hψk:=R.hψ_mem k
      split_ifs with hle
      . exact ⟨by linarith,by linarith⟩
      . exact ⟨by linarith,by linarith⟩
     have hsin_δ : ∀ k : Fin R.N,sin (φ - R.ψ k)=sin (δ k):=by
      intro k;simp only [δ];split_ifs
      . rfl
      . rw [show φ+2*PI - R.ψ k=(φ - R.ψ k)+2*PI by ring,s2p]
     have hS_iff : ∀ k : Fin R.N,k ∈ S ↔ 0 < δ k /\ δ k < PI:=by
      intro k
      simp only [S,fmF,fmU,true_and,hdot_eq k,hsin_δ k,
        mul_pos_iff_of_pos_left (mP hr (R.hℓ_pos k))]
      constructor
      . intro hpos
        have hd:=hδ_mem k
        refine ⟨?_,?_⟩
        . by_contra hle;push Not at hle
          have h0 : δ k=0:=le_antisymm hle hd.1;rw [h0,sin_zero] at hpos;linarith
        . by_contra hge;push Not at hge
          rcases eL hge with hpi | hgt
          . rw [<- hpi,sin_pi] at hpos;linarith
          . have hpos2 : 0 < sin (δ k - PI) :=
             sP (by linarith) (by linarith)
            rw [Real.sin_sub_pi] at hpos2;linarith
      . rintro ⟨h1,h2⟩;exact sP h1 h2
     obtain ⟨a,haS,ha_max⟩:=Finset.exists_max_image S δ hSne
     set dist_cyc : Fin R.N -> ℕ:=fun k => (k.val+R.N - a.val) % R.N
     obtain ⟨k_end,hk_endS,hk_end_max⟩:=Finset.exists_max_image S dist_cyc hSne
     set M : ℕ:=dist_cyc k_end;have hM_lt : M < R.N:=mLd _ (by omega);have hstep_mem : ∀ t : ℕ,t<=M →
        (⟨(a.val+t) % R.N,mLd _ (by omega)⟩ : Fin R.N) ∈ S:=by
      intro t ht
      set m : Fin R.N:=⟨(a.val+t) % R.N,mLd _ (by omega)⟩;have haδ:=(hS_iff a).mp haS;have heδ:=(hS_iff k_end).mp hk_endS;have hda_ge : δ k_end<=δ a:=ha_max k_end hk_endS;have hψ_le_of_δ : ∀ x y : Fin R.N,x ∈ S -> y ∈ S -> δ y<=δ x →
          (R.ψ x<=φ ↔ R.ψ y<=φ) -> R.ψ x<=R.ψ y:=by
        intro x y _ _ hle hiff
        by_cases hx : R.ψ x<=φ
        . have hy : R.ψ y<=φ:=hiff.mp hx
          simp only [δ,hx,hy,↓reduceIte] at hle;linarith
        . have hy : ¬ (R.ψ y<=φ):=mt hiff.mpr hx
          simp only [δ,hx,hy,↓reduceIte] at hle;linarith
      have hδ_between : ∀ x : Fin R.N,
          (R.ψ a<=R.ψ x /\ R.ψ x<=R.ψ k_end /\ (R.ψ a<=φ ↔ R.ψ k_end<=φ)) \/
          (¬ (R.ψ a<=φ) /\ R.ψ k_end<=φ /\ (R.ψ a<=R.ψ x \/ R.ψ x<=R.ψ k_end)) -> x ∈ S:=by
        intro x hx
        rw [hS_iff x]
        rcases hx with ⟨h1,h2,hiff⟩ | ⟨h1,h2,h3⟩
        . by_cases ha_le : R.ψ a<=φ
          . have hk_le : R.ψ k_end<=φ:=hiff.mp ha_le
            have hx_le : R.ψ x<=φ:=lT h2 hk_le;simp only [δ,ha_le,hk_le,hx_le,↓reduceIte] at haδ heδ ⊢;exact ⟨by linarith,by linarith⟩
          . have hk_gt : ¬ (R.ψ k_end<=φ):=mt hiff.mpr ha_le
            have hx_gt : ¬ (R.ψ x<=φ):=by push Not at ha_le ⊢;linarith
            simp only [δ,ha_le,hk_gt,hx_gt,↓reduceIte] at haδ heδ ⊢;exact ⟨by linarith,by linarith⟩
        . rcases h3 with h3a | h3b
          . have hx_gt : ¬ (R.ψ x<=φ):=by push Not at h1 ⊢;linarith
            simp only [δ,h1,hx_gt,↓reduceIte] at haδ ⊢;exact ⟨by linarith [(R.hψ_mem x).2,hφ_mem.1],by linarith⟩
          . have hx_le : R.ψ x<=φ:=lT h3b h2
            have hφ_lt : φ < PI:=by
             simp only [δ,h1,↓reduceIte] at haδ;linarith [(R.hψ_mem a).2]
            simp only [δ,h2,hx_le,↓reduceIte] at heδ ⊢;exact ⟨by linarith,by linarith [(R.hψ_mem x).1,hφ_mem.2]⟩
      apply hδ_between m
      by_cases hak : a.val<=k_end.val
      . have hM_eq : M=k_end.val - a.val:=by
          simp only [M,dist_cyc];rw [show k_end.val+R.N - a.val=R.N+(k_end.val - a.val) by omega,aMl];exact mLt (by omega)
        have hm_val : m.val=a.val+t:=mLt (by omega);have h1 : R.ψ a<=R.ψ m:=R.hψ_strict.monotone (show a<=m by show a.val<=m.val;omega);have h2 : R.ψ m<=R.ψ k_end:=R.hψ_strict.monotone (show m<=k_end by show m.val<=k_end.val;omega);have hiff : R.ψ a<=φ ↔ R.ψ k_end<=φ:=by
          constructor
          . intro ha_le
            by_contra hk_gt
            simp only [δ,ha_le,hk_gt,↓reduceIte] at hda_ge;linarith [(R.hψ_mem a).1,(R.hψ_mem k_end).2]
          . intro hk_le
            exact lT (R.hψ_strict.monotone hak) hk_le
        exact Or.inl ⟨h1,h2,hiff⟩
      . push Not at hak
        have hM_eq : M=k_end.val+R.N - a.val:=by
          simp only [M,dist_cyc];exact mLt (by omega)
        have hψ_lt : R.ψ k_end < R.ψ a:=R.hψ_strict hak;have ha_gt : ¬ (R.ψ a<=φ):=by
          intro ha_le
          have hk_le : R.ψ k_end<=φ:=lL (lt_of_lt_of_le hψ_lt ha_le);simp only [δ,ha_le,hk_le,↓reduceIte] at hda_ge;linarith
        have hk_le : R.ψ k_end<=φ:=by
          by_contra hk_gt
          simp only [δ,ha_gt,hk_gt,↓reduceIte] at hda_ge;linarith
        right;refine ⟨ha_gt,hk_le,?_⟩
        by_cases ht2 : a.val+t < R.N
        . left
          have hm_val : m.val=a.val+t:=mLt ht2;exact R.hψ_strict.monotone (show a.val<=m.val by omega)
        . right
          have hm_val : m.val=a.val+t - R.N:=by
            show (a.val+t) % R.N=a.val+t - R.N
            conv_lhs => rw [show a.val+t=R.N+(a.val+t - R.N) by omega,aMl]
            exact mLt (by omega)
          exact R.hψ_strict.monotone (show m.val<=k_end.val by omega)
     set f : ℕ -> Fin R.N:=fun t => ⟨(a.val+t) % R.N,mLd _ (by omega)⟩
     have hS_eq : S=(Finset.range (M+1)).image f:=by
      ext k;simp only [Finset.mem_image,Finset.mem_range]
      constructor
      . intro hkS
        refine ⟨dist_cyc k,Nat.lt_succ_of_le (hk_end_max k hkS),?_⟩
        ext;simp only [f,dist_cyc]
        have hk:=k.isLt;have ha:=a.isLt
        by_cases hle : a.val<=k.val
        . have hmod : (k.val+R.N - a.val) % R.N=k.val - a.val:=by
            rw [show k.val+R.N - a.val=R.N+(k.val - a.val) by omega,aMl];exact mLt (by omega)
          rw [hmod,show a.val+(k.val - a.val)=k.val by omega,mLt hk]
        . have hmod : (k.val+R.N - a.val) % R.N=k.val+R.N - a.val:=mLt (by omega)
          rw [hmod,show a.val+(k.val+R.N - a.val)=R.N+k.val by omega,
            aMl,mLt hk]
      . rintro ⟨t,ht,rfl⟩
        exact hstep_mem t (Nat.lt_succ_iff.mp ht)
     have hf_inj : Set.InjOn f (Finset.range (M+1) : Set ℕ):=by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht1 : t₁ < R.N:=by simp at ht₁;omega
      have ht2 : t₂ < R.N:=by simp at ht₂;omega
      have hval : (a.val+t₁) % R.N=(a.val+t₂) % R.N:=congr_arg Fin.val heq;have ha:=a.isLt
      by_cases h1 : a.val+t₁ < R.N <;> by_cases h2 : a.val+t₂ < R.N
      . rw [mLt h1,mLt h2] at hval;omega
      . rw [mLt h1,show a.val+t₂=R.N+(a.val+t₂ - R.N) by omega,
          aMl,mLt (by omega)] at hval;omega
      . rw [mLt h2,show a.val+t₁=R.N+(a.val+t₁ - R.N) by omega,
          aMl,mLt (by omega)] at hval;omega
      . rw [show a.val+t₁=R.N+(a.val+t₁ - R.N) by omega,
          show a.val+t₂=R.N+(a.val+t₂ - R.N) by omega,
          aMl,aMl,
          mLt (by omega),mLt (by omega)] at hval;omega
     refine ⟨a,⟨(a.val+(M+1)) % R.N,mLd _ (by omega)⟩,le_of_eq ?_⟩
     rw [hS_eq,Finset.sum_image (fun x hx y hy h => hf_inj hx hy h)]
     have hdot_sum : ∀ s : Finset ℕ,∀ g : ℕ -> P2,∑ t ∈ s,dot u (g t)=dot u (∑ t ∈ s,g t):=by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp [dot]
      | cons x s hx ih =>
        rw [Finset.sum_cons,Finset.sum_cons,ih];simp only [dot,fA,sdA];ring
     rw [hdot_sum,R.sum_v_arc a (M+1)]
   . rw [Finset.not_nonempty_iff_eq_empty.mp hSne,Finset.sum_empty]
     refine ⟨⟨0,by omega⟩,⟨0,by omega⟩,?_⟩
     simp [dot]
lemma uvec_pos_combo_of_arc {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (hπ : γ - α < PI) :
   ∃ la μ : ℝ,0 < la /\ 0 < μ /\
    (cos β,sin β)=la • (cos α,sin α)+μ • (cos γ,sin γ):=by
 have hs1 : 0 < sin (γ - β):=sP (by linarith) (by linarith);have hs2 : 0 < sin (β - α):=sP (by linarith) (by linarith);have hs3 : 0 < sin (γ - α):=sP (by linarith) (by linarith)
 refine ⟨sin (γ - β) / sin (γ - α),sin (β - α) / sin (γ - α),
   dP hs1 hs3,dP hs2 hs3,?_⟩
 ext
 . simp only [fA,smF,sEm]
   field_simp [nG hs3];rw [sSb,sSb,sSb];ring
 . simp only [sdA,smS,sEm]
   field_simp [nG hs3];rw [sSb,sSb,sSb];ring
lemma no_alt_signs {C : SP} (R : PolyRep C) (hCne : C.Nonempty)
   {k₁ k₂ k₃ k₄ : Fin R.N}
   (h12 : k₁ < k₂) (h23 : k₂ < k₃) (h34 : k₃ < k₄)
   {y : P2}
   (hy1 : R.h k₁ < dot (R.uvec k₁) y)
   (hy2 : dot (R.uvec k₂) y<=R.h k₂)
   (hy3 : R.h k₃ < dot (R.uvec k₃) y)
   (hy4 : dot (R.uvec k₄) y<=R.h k₄) : False:=by
 have hψ12 : R.ψ k₁ < R.ψ k₂:=R.hψ_strict h12;have hψ23 : R.ψ k₂ < R.ψ k₃:=R.hψ_strict h23;have hψ34 : R.ψ k₃ < R.ψ k₄:=R.hψ_strict h34;have hψ1:=R.hψ_mem k₁;have hψ4:=R.hψ_mem k₄
 rcases lt_trichotomy (R.ψ k₃ - R.ψ k₁) PI with hlt | heq | hgt
 . obtain ⟨la,μ,hla,hμ,hcomb⟩:=uvec_pos_combo_of_arc hψ12 hψ23 hlt
   have hP2:=R.hP_in k₂;rw [R.mem_C_iff] at hP2;have hdot_eq : ∀ z : P2,dot (R.uvec k₂) z=la*dot (R.uvec k₁) z+μ*dot (R.uvec k₃) z:=by
    intro z
    have hx:=congr_arg Prod.fst hcomb;have hy:=congr_arg Prod.snd hcomb;simp only [uvec,dot,fA,sdA,smF,smS,sEm] at hx hy ⊢;rw [hx,hy];ring
   have hle : R.h k₂<=la*R.h k₁+μ*R.h k₃:=by
    rw [<- R.hP_on_curr k₂];change dot (R.uvec k₂) (R.P k₂)<=_;rw [hdot_eq (R.P k₂)];exact add_le_add (mlL (hP2 k₁) (lL hla))
     (mlL (hP2 k₃) (lL hμ))
   have hgt' : la*R.h k₁+μ*R.h k₃ < dot (R.uvec k₂) y:=by
    rw [hdot_eq y];exact add_lt_add (mul_lt_mul_of_pos_left hy1 hla) (mul_lt_mul_of_pos_left hy3 hμ)
   linarith
 . obtain ⟨O,hOC⟩:=hCne
   rw [R.mem_C_iff] at hOC;have hu3 : R.uvec k₃=(- (R.uvec k₁).1,- (R.uvec k₁).2):=by
    have hψ3 : R.ψ k₃=R.ψ k₁+PI:=by linarith
    simp only [uvec,hψ3,Real.cos_add_pi,Real.sin_add_pi]
   have hsumO : dot (R.uvec k₁) O+dot (R.uvec k₃) O=0:=by
    rw [hu3];simp only [dot];ring
   have hsumy : dot (R.uvec k₁) y+dot (R.uvec k₃) y=0:=by
    rw [hu3];simp only [dot];ring
   linarith [hOC k₁,hOC k₃]
 . have hlt' : (R.ψ k₁+2*PI) - R.ψ k₃ < PI:=by linarith
   obtain ⟨la,μ,hla,hμ,hcomb⟩ :=
    uvec_pos_combo_of_arc hψ34 (by linarith : R.ψ k₄ < R.ψ k₁+2*PI) hlt'
   rw [c2p,s2p] at hcomb;have hP4:=R.hP_in k₄;rw [R.mem_C_iff] at hP4;have hdot_eq : ∀ z : P2,dot (R.uvec k₄) z=la*dot (R.uvec k₃) z+μ*dot (R.uvec k₁) z:=by
    intro z
    have hx:=congr_arg Prod.fst hcomb;have hy:=congr_arg Prod.snd hcomb;simp only [uvec,dot,fA,sdA,smF,smS,sEm] at hx hy ⊢;rw [hx,hy];ring
   have hle : R.h k₄<=la*R.h k₃+μ*R.h k₁:=by
    rw [<- R.hP_on_curr k₄];change dot (R.uvec k₄) (R.P k₄)<=_;rw [hdot_eq (R.P k₄)];exact add_le_add (mlL (hP4 k₃) (lL hla))
     (mlL (hP4 k₁) (lL hμ))
   have hgt' : la*R.h k₃+μ*R.h k₁ < dot (R.uvec k₄) y:=by
    rw [hdot_eq y];exact add_lt_add (mul_lt_mul_of_pos_left hy3 hla) (mul_lt_mul_of_pos_left hy1 hμ)
   linarith
lemma no_alt_signs_cyclic {C : SP} (R : PolyRep C) (hCne : C.Nonempty)
   (e : Fin R.N) {i₁ i₂ i₃ : ℕ} (hi1 : 0 < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) (hi3 : i₃ < R.N)
   {y : P2}
   (h1 : R.h ⟨(e.val+i₁) % R.N,mLd _ (by have:=R.hN;omega)⟩ <
     dot (R.uvec ⟨(e.val+i₁) % R.N,mLd _ (by have:=R.hN;omega)⟩) y)
   (h2 : dot (R.uvec ⟨(e.val+i₂) % R.N,mLd _ (by have:=R.hN;omega)⟩) y <=
     R.h ⟨(e.val+i₂) % R.N,mLd _ (by have:=R.hN;omega)⟩)
   (h3 : R.h ⟨(e.val+i₃) % R.N,mLd _ (by have:=R.hN;omega)⟩ <
     dot (R.uvec ⟨(e.val+i₃) % R.N,mLd _ (by have:=R.hN;omega)⟩) y)
   (he : dot (R.uvec e) y<=R.h e) : False:=by
 have hN:=R.hN;set k₁ : Fin R.N:=⟨(e.val+i₁) % R.N,mLd _ (by omega)⟩;set k₂ : Fin R.N:=⟨(e.val+i₂) % R.N,mLd _ (by omega)⟩;set k₃ : Fin R.N:=⟨(e.val+i₃) % R.N,mLd _ (by omega)⟩;have he_lt:=e.isLt
 by_cases w3 : e.val+i₃ < R.N
 . have h1v : k₁.val=e.val+i₁:=mLt (by omega)
   have h2v : k₂.val=e.val+i₂:=mLt (by omega);have h3v : k₃.val=e.val+i₃:=mLt w3;have hψ01 : R.ψ e < R.ψ k₁:=R.hψ_strict (show e.val < k₁.val by omega);have hψ12 : R.ψ k₁ < R.ψ k₂:=R.hψ_strict (show k₁.val < k₂.val by omega);have hψ23 : R.ψ k₂ < R.ψ k₃:=R.hψ_strict (show k₂.val < k₃.val by omega)
   rcases lt_trichotomy (R.ψ k₃ - R.ψ k₁) PI with hlt | heq | hgt
   . obtain ⟨la,μ,hla,hμ,hcomb⟩:=uvec_pos_combo_of_arc hψ12 hψ23 hlt
     have hP2:=(R.mem_C_iff _).mp (R.hP_in k₂);have hdot_eq : ∀ z : P2,dot (R.uvec k₂) z=la*dot (R.uvec k₁) z+μ*dot (R.uvec k₃) z:=by
       intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
       simp only [uvec,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
     have hle : R.h k₂<=la*R.h k₁+μ*R.h k₃:=by
       rw [<- R.hP_on_curr k₂];change dot (R.uvec k₂) (R.P k₂)<=_;rw [hdot_eq (R.P k₂)];exact add_le_add (mlL (hP2 k₁) (lL hla))
         (mlL (hP2 k₃) (lL hμ))
     have hgt' : la*R.h k₁+μ*R.h k₃ < dot (R.uvec k₂) y:=by
       rw [hdot_eq y];exact add_lt_add (mul_lt_mul_of_pos_left h1 hla) (mul_lt_mul_of_pos_left h3 hμ)
     linarith
   . obtain ⟨O,hOC⟩:=hCne;rw [R.mem_C_iff] at hOC
     have hu3 : R.uvec k₃=(-(R.uvec k₁).1,-(R.uvec k₁).2):=by
       have hψ3 : R.ψ k₃=R.ψ k₁+PI:=by linarith
       simp only [uvec,hψ3,Real.cos_add_pi,Real.sin_add_pi]
     have hsumO : dot (R.uvec k₁) O+dot (R.uvec k₃) O=0:=by rw [hu3];simp only [dot];ring
     have hsumy : dot (R.uvec k₁) y+dot (R.uvec k₃) y=0:=by rw [hu3];simp only [dot];ring
     linarith [hOC k₁,hOC k₃]
   . have hlt' : (R.ψ k₁+2*PI) - R.ψ k₃ < PI:=by linarith
     obtain ⟨la,μ,hla,hμ,hcomb⟩ :=
       uvec_pos_combo_of_arc (by linarith [(R.hψ_mem e).1,(R.hψ_mem k₃).2] : R.ψ k₃ < R.ψ e+2*PI)
         (by linarith : R.ψ e+2*PI < R.ψ k₁+2*PI) hlt'
     rw [c2p,s2p,c2p,s2p] at hcomb;have hPe:=(R.mem_C_iff _).mp (R.hP_in e);have hdot_eq : ∀ z : P2,dot (R.uvec e) z=la*dot (R.uvec k₃) z+μ*dot (R.uvec k₁) z:=by
       intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
       simp only [uvec,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
     have hle : R.h e<=la*R.h k₃+μ*R.h k₁:=by
       rw [<- R.hP_on_curr e];change dot (R.uvec e) (R.P e)<=_;rw [hdot_eq (R.P e)];exact add_le_add (mlL (hPe k₃) (lL hla))
         (mlL (hPe k₁) (lL hμ))
     have hgt' : la*R.h k₃+μ*R.h k₁ < dot (R.uvec e) y:=by
       rw [hdot_eq y];exact add_lt_add (mul_lt_mul_of_pos_left h3 hla) (mul_lt_mul_of_pos_left h1 hμ)
     linarith
 . push Not at w3
   have h3v : k₃.val=e.val+i₃ - R.N:=by
     show (e.val+i₃) % R.N=e.val+i₃ - R.N
     conv_lhs => rw [show e.val+i₃=R.N+(e.val+i₃ - R.N) by omega,aMl]
     exact mLt (by omega)
   by_cases w2 : e.val+i₂ < R.N
   . have h1v : k₁.val=e.val+i₁:=mLt (by omega)
     have h2v : k₂.val=e.val+i₂:=mLt w2;exact R.no_alt_signs hCne (show k₃ < e by show k₃.val < e.val;omega)
       (show e < k₁ by show e.val < k₁.val;omega)
       (show k₁ < k₂ by show k₁.val < k₂.val;omega) h3 he h1 h2
   . push Not at w2
     have h2v : k₂.val=e.val+i₂ - R.N:=by
       show (e.val+i₂) % R.N=e.val+i₂ - R.N
       conv_lhs => rw [show e.val+i₂=R.N+(e.val+i₂ - R.N) by omega,aMl]
       exact mLt (by omega)
     by_cases w1 : e.val+i₁ < R.N
     . have h1v : k₁.val=e.val+i₁:=mLt w1
       have hψ23 : R.ψ k₂ < R.ψ k₃:=R.hψ_strict (show k₂.val < k₃.val by omega);have hψ3e : R.ψ k₃ < R.ψ e:=R.hψ_strict (show k₃.val < e.val by omega);have hψe1 : R.ψ e < R.ψ k₁:=R.hψ_strict (show e.val < k₁.val by omega)
       rcases lt_trichotomy (R.ψ k₁ - R.ψ k₃) PI with hlt | heq | hgt
       . obtain ⟨la,μ,hla,hμ,hcomb⟩:=uvec_pos_combo_of_arc hψ3e hψe1 hlt
         have hPe:=(R.mem_C_iff _).mp (R.hP_in e);have hdot_eq : ∀ z : P2,dot (R.uvec e) z=la*dot (R.uvec k₃) z+μ*dot (R.uvec k₁) z:=by
          intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
          simp only [uvec,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
         have hle : R.h e<=la*R.h k₃+μ*R.h k₁:=by
          rw [<- R.hP_on_curr e];change dot (R.uvec e) (R.P e)<=_;rw [hdot_eq (R.P e)];exact add_le_add (mlL (hPe k₃) (lL hla))
           (mlL (hPe k₁) (lL hμ))
         have hgt' : la*R.h k₃+μ*R.h k₁ < dot (R.uvec e) y:=by
          rw [hdot_eq y];exact add_lt_add (mul_lt_mul_of_pos_left h3 hla) (mul_lt_mul_of_pos_left h1 hμ)
         linarith
       . obtain ⟨O,hOC⟩:=hCne;rw [R.mem_C_iff] at hOC
         have hu1 : R.uvec k₁=(-(R.uvec k₃).1,-(R.uvec k₃).2):=by
          have hψ1 : R.ψ k₁=R.ψ k₃+PI:=by linarith
          simp only [uvec,hψ1,Real.cos_add_pi,Real.sin_add_pi]
         have hsumO : dot (R.uvec k₃) O+dot (R.uvec k₁) O=0:=by rw [hu1];simp only [dot];ring
         have hsumy : dot (R.uvec k₃) y+dot (R.uvec k₁) y=0:=by rw [hu1];simp only [dot];ring
         linarith [hOC k₃,hOC k₁]
       . have hlt' : (R.ψ k₃+2*PI) - R.ψ k₁ < PI:=by linarith
         obtain ⟨la,μ,hla,hμ,hcomb⟩ :=
          uvec_pos_combo_of_arc (by linarith [(R.hψ_mem k₂).1,(R.hψ_mem k₁).2] : R.ψ k₁ < R.ψ k₂+2*PI)
           (by linarith : R.ψ k₂+2*PI < R.ψ k₃+2*PI) hlt'
         rw [c2p,s2p,c2p,s2p] at hcomb;have hP2:=(R.mem_C_iff _).mp (R.hP_in k₂);have hdot_eq : ∀ z : P2,dot (R.uvec k₂) z=la*dot (R.uvec k₁) z+μ*dot (R.uvec k₃) z:=by
          intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
          simp only [uvec,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
         have hle : R.h k₂<=la*R.h k₁+μ*R.h k₃:=by
          rw [<- R.hP_on_curr k₂];change dot (R.uvec k₂) (R.P k₂)<=_;rw [hdot_eq (R.P k₂)];exact add_le_add (mlL (hP2 k₁) (lL hla))
           (mlL (hP2 k₃) (lL hμ))
         have hgt' : la*R.h k₁+μ*R.h k₃ < dot (R.uvec k₂) y:=by
          rw [hdot_eq y];exact add_lt_add (mul_lt_mul_of_pos_left h1 hla) (mul_lt_mul_of_pos_left h3 hμ)
         linarith
     . push Not at w1
       have h1v : k₁.val=e.val+i₁ - R.N:=by
         show (e.val+i₁) % R.N=e.val+i₁ - R.N
         conv_lhs => rw [show e.val+i₁=R.N+(e.val+i₁ - R.N) by omega,aMl]
         exact mLt (by omega)
       exact R.no_alt_signs hCne (show k₁ < k₂ by show k₁.val < k₂.val;omega)
         (show k₂ < k₃ by show k₂.val < k₃.val;omega)
         (show k₃ < e by show k₃.val < e.val;omega) h1 h2 h3 he
end PolyRep
lemma L77 {L : List TaggedHP} {C : SP}
  (hC_eq : C = ⋂ H ∈ L,L72 H) (hC_comp : IsC C) (hC_conv : Cvx ℝ C)
  {c' : ℝ} (hc' : 0 < c') (hC_vol : vol C=oR c') :
  ∃ R : PolyRep C,
    ∀ k : Fin R.N,∃ H ∈ L,H.col=R.col k /\
      L72 H={x : P2 | dot (cos (R.ψ k),sin (R.ψ k)) x<=R.h k} := by
 obtain ⟨S,hS_sub,hS_int,hS_irr⟩:=L76 L
 have hC_S : C = ⋂ H ∈ S,L72 H:=hC_eq.trans hS_int.symm
 obtain ⟨O,hO_int⟩:=L19 hC_conv
  (by rw [hC_vol];exact oRp.mpr hc')
 have hO_C : O ∈ C:=interior_subset hO_int;have hS_n_pos : ∀ i : Fin S.length,0 < L1 (S.get i).n:=by
  intro i
  by_contra hle;push Not at hle
  have hn0 : (S.get i).n=(0,0):=by
    have : (S.get i).n.1 ^ 2+(S.get i).n.2 ^ 2<=0:=hle
    ext <;> nlinarith [sQ (S.get i).n.1,sQ (S.get i).n.2]
  obtain ⟨z,hz,_⟩:=hS_irr i
  have hO_in : dot (S.get i).n O<=(S.get i).h:=by
    rw [hC_S,mem_iInter₂] at hO_C;exact hO_C (S.get i) (List.get_mem S i)
  rw [hn0] at hz hO_in;simp [dot] at hz hO_in;linarith
 have hang_inj : Function.Injective (fun i : Fin S.length => L67 (S.get i).n):=by
  intro i j hij
  by_contra hne
  apply L71 (hS_n_pos i) (hS_n_pos j) _ hij
  intro t ht heq
  obtain ⟨zi,hzi,hzi_all⟩:=hS_irr i
  obtain ⟨zj,hzj,hzj_all⟩:=hS_irr j
  have h1 : dot (S.get j).n zi<=(S.get j).h:=hzi_all j (Ne.symm hne);have h2 : dot (S.get i).n zj<=(S.get i).h:=hzj_all i hne;have hdot_eq : ∀ z : P2,dot (S.get i).n z=t*dot (S.get j).n z:=by
    intro z;rw [heq];simp only [dot,smF,smS,sEm];ring
  rw [hdot_eq zi] at hzi;rw [hdot_eq zj] at h2;have h3 : (S.get i).h < t*(S.get j).h:=lt_of_lt_of_le hzi (mlL h1 (lL ht));have h4 : t*(S.get j).h < (S.get i).h:=lt_of_lt_of_le (mul_lt_mul_of_pos_left hzj ht) h2;linarith
 set N : ℕ:=S.length;let f : Fin N -> ℝ:=fun i => L67 (S.get i).n
 let σ : Equiv.Perm (Fin N):=Tuple.sort f;set ψ : Fin N -> ℝ:=fun k => f (σ k)
 set r : Fin N -> ℝ:=fun k => sqrt (L1 (S.get (σ k)).n)
 set h : Fin N -> ℝ:=fun k => (S.get (σ k)).h / r k
 set col : Fin N -> Fin 3:=fun k => (S.get (σ k)).col
 set u : Fin N -> P2:=fun k => (cos (ψ k),sin (ψ k))
 set e : Fin N -> P2:=fun k => (-sin (ψ k),cos (ψ k))
 have hr_pos : ∀ k : Fin N,0 < r k:=fun k => sQp.mpr (hS_n_pos (σ k))
 have hn_eq : ∀ k : Fin N,(S.get (σ k)).n=(r k) • u k:=by
  intro k
  have hc:=L69 (hS_n_pos (σ k))
  conv_lhs => rw [hc]
  ext <;> simp [r,u,ψ,f]
 have hhp_eq : ∀ k : Fin N,L72 (S.get (σ k))={x : P2 | dot (u k) x<=h k} := by
  intro k;ext x
  simp only [L72,mOp,h,hn_eq k,dot,smF,smS,sEm];rw [show r k*(u k).1*x.1+r k*(u k).2*x.2=r k*((u k).1*x.1+(u k).2*x.2) by ring,
    le_div_iff₀ (hr_pos k),mul_comm]
 have hψ_mem : ∀ k : Fin N,0<=ψ k /\ ψ k < 2*PI:=fun k => L68 _
 have hψ_strict : StrictMono ψ :=
  (Tuple.monotone_sort f).strictMono_of_injective (hang_inj.comp σ.injective)
 have hC_eq' : C = ⋂ k : Fin N,{x : P2 | dot (u k) x<=h k} := by
  rw [hC_S];ext x;simp only [mem_iInter]
  constructor
  . intro hx k
    rw [<- hhp_eq k];exact hx (S.get (σ k)) (List.get_mem S (σ k))
  . intro hx H hH
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hH
    have hk:=hx (σ.symm i);rw [<- hhp_eq (σ.symm i),Equiv.apply_symm_apply] at hk;exact hk
 have hno_ray : ∀ d : P2,0 < L1 d -> ∃ k : Fin N,0 < dot (u k) d:=by
  intro d hd
  by_contra hall;push Not at hall
  obtain ⟨R,hR⟩:=hC_comp.isBounded.subset_closedBall (0 : P2)
  have hnormd : 0 < dist d (0 : P2):=by
    rw [dist_pos];intro h0;rw [h0] at hd;simp [L1] at hd
  set t : ℝ:=(|R| + dist O (0 : P2)+1) / dist d (0 : P2);have ht_pos : 0 < t:=dP (by positivity) hnormd;have hmem : O+t • d ∈ C:=by
    rw [hC_eq',mem_iInter];intro k;have hOk : dot (u k) O<=h k:=(by rw [hC_eq',mem_iInter] at hO_C;exact hO_C k);have hlin : dot (u k) (O+t • d)=dot (u k) O+t*dot (u k) d:=by
      simp only [dot,fA,sdA,smF,smS,sEm];ring
    change dot (u k) (O+t • d)<=h k;rw [hlin];linarith [mul_nonpos_of_nonneg_of_nonpos (lL ht_pos) (hall k)]
  have hbd : dist (O+t • d) (0 : P2)<=R:=hR hmem;have htd : dist (t • d) (0 : P2)=t*dist d (0 : P2):=by
    simp only [dist_zero_right,norm_smul,norm_eq_abs,aOp ht_pos]
  have htri : dist (t • d) (0 : P2)<=dist (O+t • d) (0 : P2)+dist O (0 : P2):=by
    calc dist (t • d) (0 : P2)=dist (O+t • d) O:=by simp [dist_eq_norm]
      _ <= dist (O+t • d) (0 : P2)+dist (0 : P2) O:=dist_triangle _ _ _
      _ = dist (O+t • d) (0 : P2)+dist O (0 : P2):=by rw [dist_comm (0 : P2) O]
  have htd' : t*dist d (0 : P2) = |R| + dist O (0 : P2)+1 :=
    div_mul_cancel₀ _ (nG hnormd)
  linarith [le_abs_self R]
 have hN_pos : 0 < N:=by
  by_contra h0;push Not at h0
  have hN0 : N=0:=by omega
  obtain ⟨k,_⟩:=hno_ray (1,0) (by simp [L1])
  exact absurd k.isLt (by omega)
 have hθ_lt : ∀ k : Fin N,
    (if hk : k.val+1 < N then ψ ⟨k.val+1,hk⟩ else ψ ⟨0,hN_pos⟩+2*PI) - ψ k < PI:=by
  intro k
  by_contra hge;push Not at hge
  set ψ_next : ℝ:=if hk : k.val+1 < N then ψ ⟨k.val+1,hk⟩ else ψ ⟨0,hN_pos⟩+2*PI;set φ : ℝ:=ψ k+PI / 2;set d : P2:=(cos φ,sin φ);have hd_pos : 0 < L1 d:=by
    simp only [d,L1];rw [c2s2];norm_num
  obtain ⟨j,hj_pos⟩:=hno_ray d hd_pos
  have hdot : dot (u j) d=cos (ψ j - φ):=by
    simp only [u,d,dot,cSb]
  rw [hdot] at hj_pos;have hcos_nonpos : ∀ x : ℝ,PI / 2<=x -> x<=3*PI / 2 -> cos x<=0:=by
    intro x hx1 hx2
    have h1 : cos x=-sin (x - PI / 2):=by
      rw [Real.sin_sub_pi_div_two];ring
    rw [h1];linarith [sN (x:=x - PI / 2) (by linarith) (by linarith)]
  by_cases hjk : j=k
  . subst hjk
    have : ψ j - φ=-(PI / 2):=by simp only [φ];ring
    rw [this,cos_neg,cos_pi_div_two] at hj_pos;linarith
  . by_cases hlt : j.val < k.val
    . have hdiff_le : ψ k - ψ j<=PI:=by
        simp only [ψ_next] at hge
        by_cases hk1 : k.val+1 < N
        . rw [dif_pos hk1] at hge
          linarith [(hψ_mem ⟨k.val+1,hk1⟩).2,(hψ_mem j).1]
        . rw [dif_neg hk1] at hge
          have h0j : ψ ⟨0,hN_pos⟩<=ψ j:=hψ_strict.monotone (show (0 : ℕ)<=j.val by omega);linarith
      have hdiff_pos : 0<=ψ k - ψ j:=by linarith [hψ_strict hlt]
      have h1 : cos (ψ j - φ)=cos (ψ j+2*PI - φ):=by
        rw [show ψ j+2*PI - φ=(ψ j - φ)+2*PI by ring,c2p]
      rw [h1] at hj_pos;linarith [hcos_nonpos (ψ j+2*PI - φ) (by simp only [φ];linarith) (by simp only [φ];linarith)]
    .
      have hk1 : k.val+1 < N:=by omega
      simp only [ψ_next] at hge;rw [dif_pos hk1] at hge;have hle : ψ ⟨k.val+1,hk1⟩<=ψ j:=hψ_strict.monotone (show k.val+1<=j.val by omega);have h1 : PI / 2<=ψ j - φ:=by simp only [φ];linarith
      have h2 : ψ j - φ<=3*PI / 2:=by
        simp only [φ];linarith [(hψ_mem j).2,(hψ_mem k).1]
      linarith [hcos_nonpos (ψ j - φ) h1 h2]
 have hN3 : 3<=N:=by
  by_contra hlt;push Not at hlt
  by_cases h1 : N=1
  . have hg:=hθ_lt ⟨0,hN_pos⟩
    rw [dif_neg (by omega)] at hg;linarith [pi_pos]
  . have h2 : N=2:=by omega
    have hg0:=hθ_lt ⟨0,hN_pos⟩;have hg1:=hθ_lt ⟨1,by omega⟩;rw [dif_pos (show 0+1 < N by omega)] at hg0;rw [dif_neg (show ¬ (1+1 < N) by omega)] at hg1;linarith
 have hO_strict : ∀ k : Fin N,dot (u k) O < h k:=by
  intro k
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior O hO_int
  have hpt : O+(ε / 2) • u k ∈ C:=by
    apply interior_subset (hball _)
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,
      aOp (by linarith)]
    have hnu : ‖u k‖ <= 1:=by
      rw [Prod.norm_def];exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
    nlinarith
  rw [hC_eq',mem_iInter] at hpt;have h1 : dot (u k) (O+(ε / 2) • u k)<=h k:=hpt k;have hdot_u : dot (u k) (u k)=1:=by
    simp only [u,dot,<- sq,c2s2]
  have hlin : dot (u k) (O+(ε / 2) • u k)=dot (u k) O+(ε / 2)*dot (u k) (u k):=by
    simp only [dot,fA,sdA,smF,smS,sEm];ring
  rw [hlin,hdot_u] at h1;linarith
 have hm_exists : ∀ k : Fin N,∃ m ∈ C,dot (u k) m=h k /\ ∀ j : Fin N,j ≠ k -> dot (u j) m < h j:=by
  intro k
  obtain ⟨z,hz,hz_all⟩:=hS_irr (σ k)
  have hzk : h k < dot (u k) z:=by
    have h1:=hn_eq k;have hdot : dot (S.get (σ k)).n z=r k*dot (u k) z:=by
      rw [h1];simp only [dot,smF,smS,sEm];ring
    rw [hdot] at hz;simp only [h];rw [div_lt_iff₀ (hr_pos k)];linarith
  have hzj : ∀ j : Fin N,j ≠ k -> dot (u j) z<=h j:=by
    intro j hjk
    have h1:=hz_all (σ j) (fun heq => hjk (σ.injective heq))
    have hdot : dot (S.get (σ j)).n z=r j*dot (u j) z:=by
      rw [hn_eq j];simp only [dot,smF,smS,sEm];ring
    rw [hdot] at h1;simp only [h];rw [le_div_iff₀ (hr_pos j)];linarith
  set t : ℝ:=(h k - dot (u k) O) / (dot (u k) z - dot (u k) O);have hden : 0 < dot (u k) z - dot (u k) O:=by linarith [hO_strict k]
  have ht0 : 0 < t:=dP (by linarith [hO_strict k]) hden;have ht1 : t < 1:=(div_lt_one hden).mpr (by linarith);set m : P2:=(1 - t) • O+t • z;have hlin : ∀ j : Fin N,dot (u j) m=(1 - t)*dot (u j) O+t*dot (u j) z:=fun j => by
    simp only [m,dot,fA,sdA,smF,smS,sEm];ring
  have hmk : dot (u k) m=h k:=by
    rw [hlin k];simp only [t];field_simp [nG hden];ring
  have hmj : ∀ j : Fin N,j ≠ k -> dot (u j) m < h j:=fun j hjk => by
    rw [hlin j];have h1 : (1 - t)*dot (u j) O < (1 - t)*h j:=mul_lt_mul_of_pos_left (hO_strict j) (by linarith);have h2 : t*dot (u j) z<=t*h j:=mlL (hzj j hjk) (lL ht0);linarith
  refine ⟨m,?_,hmk,hmj⟩
  rw [hC_eq',mem_iInter];intro j;change dot (u j) m<=h j
  by_cases hjk : j=k
  . rw [hjk,hmk]
  . exact lL (hmj j hjk)
 choose m hmC hmk hmj using hm_exists
 have hface_seg : ∀ k : Fin N,∃ s1 s2 : ℝ,s1 < 0 /\ 0 < s2 /\
    m k+s1 • e k ∈ C /\ m k+s2 • e k ∈ C /\
    (∀ s : ℝ,m k+s • e k ∈ C -> s1<=s /\ s<=s2):=by
  intro k
  set S_line : Set ℝ:={s : ℝ | m k+s • e k ∈ C};have hS_cont : Cnt (fun s : ℝ => m k+s • e k):=by fun_prop
  have hS_closed : IsClosed S_line:=hC_comp.isClosed.preimage hS_cont;have hS_bdd : Bornology.IsBounded S_line:=by
    obtain ⟨R,hR⟩:=hC_comp.isBounded.subset_closedBall (0 : P2)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2*(|R| + dist (m k) (0 : P2)+1),fun s hs => ?_⟩
    have hbd : dist (m k+s • e k) (0 : P2)<=R:=hR hs;have hne : dist (s • e k) (0 : P2)<=dist (m k+s • e k) (0 : P2)+dist (m k) (0 : P2):=by
      calc dist (s • e k) (0 : P2)=dist (m k+s • e k) (m k):=by simp [dist_eq_norm]
        _ <= dist (m k+s • e k) (0 : P2)+dist (0 : P2) (m k):=dist_triangle _ _ _
        _ = dist (m k+s • e k) (0 : P2)+dist (m k) (0 : P2):=by rw [dist_comm (0 : P2)]
    have he_norm : (1 / 2 : ℝ) <= ‖e k‖ := by
      have hsq : (e k).1 ^ 2+(e k).2 ^ 2=1:=by
        simp only [e];linarith [s2c2 (ψ k)]
      rw [Prod.norm_def]
      by_contra hlt;push Not at hlt
      have h1 : |(e k).1| < 1 / 2:=lt_of_le_of_lt (le_max_left _ _) hlt;have h2 : |(e k).2| < 1 / 2:=lt_of_le_of_lt (le_max_right _ _) hlt;have h1s : (e k).1 ^ 2 < 1 / 4:=by nlinarith [abs_lt.mp h1]
      have h2s : (e k).2 ^ 2 < 1 / 4:=by nlinarith [abs_lt.mp h2]
      linarith
    have hsn : |s| * (1 / 2)<=dist (s • e k) (0 : P2):=by
      rw [dist_zero_right,norm_smul,norm_eq_abs];exact mlL he_norm (abs_nonneg s)
    rw [Metric.mem_closedBall,dEq,sub_zero];linarith [le_abs_self R]
  have hS_comp : IsC S_line:=Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd;have h0_mem : (0 : ℝ) ∈ S_line:=by simp only [S_line,mOp,zero_smul,add_zero];exact hmC k
  obtain ⟨s1,hs1_mem,hs1_min⟩:=hS_comp.exists_isMinOn ⟨0,h0_mem⟩ continuousOn_id
  obtain ⟨s2,hs2_mem,hs2_max⟩:=hS_comp.exists_isMaxOn ⟨0,h0_mem⟩ continuousOn_id
  have hε_exists : ∃ ε : ℝ,0 < ε /\ ε ∈ S_line /\ -ε ∈ S_line:=by
    have hpos_j : ∀ j : Fin N,∃ εj : ℝ,0 < εj /\
        (j ≠ k -> ∀ s : ℝ,|s| <= εj -> dot (u j) (m k+s • e k)<=h j):=by
      intro j
      by_cases hjk : j=k
      . exact ⟨1,one_pos,fun h => absurd hjk h⟩
      . have hgap : 0 < h j - dot (u j) (m k):=by linarith [hmj k j hjk]
        refine ⟨(h j - dot (u j) (m k)) / (|dot (u j) (e k)| + 1),dP hgap (by positivity),?_⟩
        intro _ s hs
        have hlin : dot (u j) (m k+s • e k)=dot (u j) (m k)+s*dot (u j) (e k):=by
          simp only [dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin];have hmul : |s*dot (u j) (e k)| <= h j - dot (u j) (m k):=by
          rw [abs_mul]
          calc |s| * |dot (u j) (e k)|
            <= ((h j - dot (u j) (m k)) / (|dot (u j) (e k)| + 1))*(|dot (u j) (e k)| + 1) :=
             mul_le_mul hs (by linarith) (abs_nonneg _) (by positivity)
           _ = h j - dot (u j) (m k):=div_mul_cancel₀ _ (by positivity)
        linarith [(abs_le.mp hmul).2]
    choose εj hεj_pos hεj_bd using hpos_j
    obtain ⟨j0,_,hj0_min⟩:=Finset.exists_min_image fU εj ⟨k,fmU k⟩
    set ε:=εj j0;have hε_pos : 0 < ε:=hεj_pos j0;have hmem_s : ∀ s : ℝ,|s| <= ε -> s ∈ S_line:=by
      intro s hs
      rw [show S_line={s | m k+s • e k ∈ C} from rfl,mOp,hC_eq',mem_iInter]
      intro j
      change dot (u j) (m k+s • e k)<=h j
      by_cases hjk : j=k
      . subst hjk
        have hdot0 : dot (u j) (e j)=0:=by simp only [u,e,dot];ring
        have hlin : dot (u j) (m j+s • e j)=dot (u j) (m j)+s*dot (u j) (e j):=by
          simp only [dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin,hdot0,mul_zero,add_zero,hmk j]
      . exact hεj_bd j hjk s (lT hs (hj0_min j (fmU j)))
    exact ⟨ε,hε_pos,hmem_s ε (by rw [aOp hε_pos]),hmem_s (-ε) (by rw [abs_neg,aOp hε_pos])⟩
  obtain ⟨ε,hε_pos,hε_mem,hnegε_mem⟩:=hε_exists
  have hs1_neg : s1 < 0:=by
    have hle : s1<=-ε:=hs1_min hnegε_mem;linarith
  have hs2_pos : 0 < s2:=by
    have hge : ε<=s2:=hs2_max hε_mem;linarith
  exact ⟨s1,s2,hs1_neg,hs2_pos,hs1_mem,hs2_mem,fun s hs => ⟨hs1_min hs,hs2_max hs⟩⟩
 choose s1 s2 hs1_neg hs2_pos hA_in hB_in hseg_max using hface_seg
 set A : Fin N -> P2:=fun k => m k+s1 k • e k
 set B : Fin N -> P2:=fun k => m k+s2 k • e k
 have hdot_ue_self : ∀ k : Fin N,dot (u k) (e k)=0:=fun k => by simp only [u,e,dot];ring
 have hA_on : ∀ k : Fin N,dot (u k) (A k)=h k:=fun k => by
  simp only [A,dot,fA,sdA,smF,smS,sEm];have h1:=hmk k;have h2:=hdot_ue_self k;simp only [dot] at h1 h2;linear_combination h1+s1 k*h2
 have hB_on : ∀ k : Fin N,dot (u k) (B k)=h k:=fun k => by
  simp only [B,dot,fA,sdA,smF,smS,sEm];have h1:=hmk k;have h2:=hdot_ue_self k;simp only [dot] at h1 h2;linear_combination h1+s2 k*h2
 set nxt : Fin N -> Fin N:=fun k => ⟨(k.val+1) % N,mLd _ (by omega)⟩
 set prv : Fin N -> Fin N:=fun k => ⟨(k.val+N - 1) % N,mLd _ (by omega)⟩
 have hdot_ue : ∀ k j : Fin N,dot (u j) (e k)=sin (ψ j - ψ k):=fun k j => by
  simp only [u,e,dot,sSb];ring
 have hB_on_nxt : ∀ k : Fin N,dot (u (nxt k)) (B k)=h (nxt k):=by
  intro k
  have hB_in_C : ∀ j : Fin N,dot (u j) (B k)<=h j:=fun j => by
    have h1 : B k ∈ C:=hB_in k;rw [hC_eq',mem_iInter] at h1;exact h1 j
  have hex_j : ∃ j : Fin N,j ≠ k /\ dot (u j) (B k)=h j /\ 0 < dot (u j) (e k):=by
    by_contra hnone;push Not at hnone
    have hδ_j : ∀ j : Fin N,∃ δj : ℝ,0 < δj /\ ∀ t : ℝ,0<=t -> t<=δj -> dot (u j) (B k+t • e k)<=h j:=by
      intro j
      by_cases hpos : 0 < dot (u j) (e k)
      . have hjk : j ≠ k:=by intro heq;rw [heq,hdot_ue_self k] at hpos;linarith
        have hlt : dot (u j) (B k) < h j :=
          lt_of_le_of_ne (hB_in_C j) (fun heq => not_le.mpr hpos (hnone j hjk heq))
        refine ⟨(h j - dot (u j) (B k)) / dot (u j) (e k),dP (by linarith) hpos,fun t _ ht => ?_⟩
        have hlin : dot (u j) (B k+t • e k)=dot (u j) (B k)+t*dot (u j) (e k):=by
          simp only [dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin];have:=(le_div_iff₀ hpos).mp ht;linarith
      . push Not at hpos
        refine ⟨1,one_pos,fun t ht0 _ => ?_⟩
        have hlin : dot (u j) (B k+t • e k)=dot (u j) (B k)+t*dot (u j) (e k):=by
          simp only [dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin];linarith [hB_in_C j,mul_nonpos_of_nonneg_of_nonpos ht0 hpos]
    choose δj hδj_pos hδj_bd using hδ_j
    obtain ⟨j0,_,hj0_min⟩:=Finset.exists_min_image fU δj ⟨k,fmU k⟩
    set δ:=δj j0;have hmem : m k+(s2 k+δ) • e k ∈ C:=by
      have heq : m k+(s2 k+δ) • e k=B k+δ • e k:=by
        simp only [B,add_smul,add_assoc]
      rw [heq,hC_eq',mem_iInter]
      intro j
      exact hδj_bd j δ (lL (hδj_pos j0)) (hj0_min j (fmU j))
    have hle:=(hseg_max k (s2 k+δ) hmem).2;linarith [hδj_pos j0]
  obtain ⟨j,hjk,hj_eq,hj_pos⟩:=hex_j
  by_cases hjn : j=nxt k
  . rwa [<- hjn]
  .
    set ψ_k:=ψ k;set ψ_n:=if hk : k.val+1 < N then ψ ⟨k.val+1,hk⟩ else ψ ⟨0,hN_pos⟩+2*PI;set ψ_j:=if ψ k < ψ j then ψ j else ψ j+2*PI;have hu_n : u (nxt k)=(cos ψ_n,sin ψ_n):=by
      simp only [u,ψ_n]
      by_cases hk : k.val+1 < N
      . have hnxt_eq : nxt k=⟨k.val+1,hk⟩:=Fin.ext (mLt hk)
        rw [dif_pos hk,hnxt_eq]
      . have hnxt_eq : nxt k=⟨0,hN_pos⟩:=Fin.ext (by simp only [nxt,show k.val+1=N by omega,Nat.mod_self])
        rw [dif_neg hk,hnxt_eq,c2p,s2p]
    have hu_j : u j=(cos ψ_j,sin ψ_j):=by
      simp only [u,ψ_j];split_ifs
      . rfl
      . rw [c2p,s2p]
    have hkn_pos : ψ_k < ψ_n:=by
      simp only [ψ_k,ψ_n]
      by_cases hk : k.val+1 < N
      . rw [dif_pos hk];exact hψ_strict (show k < ⟨k.val+1,hk⟩ by show k.val < k.val+1;omega)
      . rw [dif_neg hk];linarith [(hψ_mem k).2,(hψ_mem ⟨0,hN_pos⟩).1]
    have hkj_mem : 0 < ψ_j - ψ_k /\ ψ_j - ψ_k < PI:=by
      have hsin : 0 < sin (ψ_j - ψ_k):=by
        rw [hdot_ue k j] at hj_pos;simp only [ψ_j,ψ_k];split_ifs
        . exact hj_pos
        . rwa [show ψ j+2*PI - ψ k=(ψ j - ψ k)+2*PI by ring,s2p]
      have hbd1 : 0 < ψ_j - ψ_k:=by
        simp only [ψ_j,ψ_k];split_ifs with hlt
        . linarith
        . linarith [(hψ_mem k).2,(hψ_mem j).1]
      have hbd2 : ψ_j - ψ_k < 2*PI:=by
        simp only [ψ_j,ψ_k];split_ifs with hlt
        . linarith [(hψ_mem j).2,(hψ_mem k).1]
        . push Not at hlt
          have hne : ψ j ≠ ψ k:=fun heq => hjk (hψ_strict.injective heq)
          linarith [lt_of_le_of_ne hlt hne]
      refine ⟨hbd1,?_⟩
      by_contra hge;push Not at hge
      rcases eL hge with hpi | hgt
      . rw [<- hpi,sin_pi] at hsin;linarith
      . have hpos2 : 0 < sin (ψ_j - ψ_k - PI) :=
          sP (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos2;linarith
    have hnj_lt : ψ_n < ψ_j:=by
      simp only [ψ_n,ψ_j]
      by_cases hk : k.val+1 < N
      . rw [dif_pos hk]
        by_cases hlt : ψ k < ψ j
        . rw [if_pos hlt]
          have hkj_val : k.val < j.val:=hψ_strict.lt_iff_lt.mp hlt;have hj_ne_val : j.val ≠ k.val+1:=by
           intro heq;apply hjn;ext;simp only [nxt,mLt hk];exact heq
          exact hψ_strict (show (⟨k.val+1,hk⟩ : Fin N) < j by show k.val+1 < j.val;omega)
        . rw [if_neg hlt]
          linarith [(hψ_mem ⟨k.val+1,hk⟩).2,(hψ_mem j).1]
      . rw [dif_neg hk]
        have hnot : ¬ (ψ k < ψ j):=by
          intro hlt;have:=hψ_strict.lt_iff_lt.mp hlt;omega
        rw [if_neg hnot];have hj_ne0 : j.val ≠ 0:=by
          intro h0;apply hjn;ext
          simp only [nxt,show k.val+1=N by omega,Nat.mod_self];exact h0
        have h0j : (⟨0,hN_pos⟩ : Fin N) < j:=by show 0 < j.val;omega
        linarith [hψ_strict h0j]
    obtain ⟨la,μ,hla,hμ,hcomb⟩:=PolyRep.uvec_pos_combo_of_arc hkn_pos hnj_lt hkj_mem.2
    rw [<- hu_n,<- hu_j] at hcomb;have hdot_eq : ∀ z : P2,dot (u (nxt k)) z=la*dot (u k) z+μ*dot (u j) z:=by
      intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
      simp only [u,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
    have hmn_C : ∀ i : Fin N,dot (u i) (m (nxt k))<=h i:=fun i => by
      have h1:=hmC (nxt k);rw [hC_eq',mem_iInter] at h1;exact h1 i
    have hle : h (nxt k)<=la*h k+μ*h j:=by
      rw [<- hmk (nxt k),hdot_eq (m (nxt k))];exact add_le_add (mlL (hmn_C k) (lL hla))
        (mlL (hmn_C j) (lL hμ))
    have hge : la*h k+μ*h j=dot (u (nxt k)) (B k):=by
      rw [hdot_eq (B k),hB_on k,hj_eq]
    exact le_antisymm (hB_in_C (nxt k)) (by linarith)
 have hA_on_prv : ∀ k : Fin N,dot (u (prv k)) (A k)=h (prv k):=by
  intro k
  have hA_in_C : ∀ j : Fin N,dot (u j) (A k)<=h j:=fun j => by
    have h1 : A k ∈ C:=hA_in k;rw [hC_eq',mem_iInter] at h1;exact h1 j
  have hex_j : ∃ j : Fin N,j ≠ k /\ dot (u j) (A k)=h j /\ dot (u j) (e k) < 0:=by
    by_contra hnone;push Not at hnone
    have hδ_j : ∀ j : Fin N,∃ δj : ℝ,0 < δj /\ ∀ t : ℝ,0<=t -> t<=δj -> dot (u j) (A k+(-t) • e k)<=h j:=by
      intro j
      by_cases hneg : dot (u j) (e k) < 0
      . have hjk : j ≠ k:=by intro heq;rw [heq,hdot_ue_self k] at hneg;linarith
        have hlt : dot (u j) (A k) < h j :=
          lt_of_le_of_ne (hA_in_C j) (fun heq => not_le.mpr hneg (hnone j hjk heq))
        refine ⟨(h j - dot (u j) (A k)) / (-dot (u j) (e k)),dP (by linarith) (by linarith),fun t _ ht => ?_⟩
        have hlin : dot (u j) (A k+(-t) • e k)=dot (u j) (A k)+t*(-dot (u j) (e k)):=by
          simp only [dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin];have:=(le_div_iff₀ (by linarith : 0 < -dot (u j) (e k))).mp ht;linarith
      . push Not at hneg
        refine ⟨1,one_pos,fun t ht0 _ => ?_⟩
        have hlin : dot (u j) (A k+(-t) • e k)=dot (u j) (A k) - t*dot (u j) (e k):=by
          simp only [dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin];linarith [hA_in_C j,mN ht0 hneg]
    choose δj hδj_pos hδj_bd using hδ_j
    obtain ⟨j0,_,hj0_min⟩:=Finset.exists_min_image fU δj ⟨k,fmU k⟩
    set δ:=δj j0;have hmem : m k+(s1 k - δ) • e k ∈ C:=by
      have heq : m k+(s1 k - δ) • e k=A k+(-δ) • e k:=by
        simp only [A,sub_eq_add_neg,add_smul,add_assoc]
      rw [heq,hC_eq',mem_iInter]
      intro j
      exact hδj_bd j δ (lL (hδj_pos j0)) (hj0_min j (fmU j))
    have hge:=(hseg_max k (s1 k - δ) hmem).1;linarith [hδj_pos j0]
  obtain ⟨j,hjk,hj_eq,hj_neg⟩:=hex_j
  by_cases hjp : j=prv k
  . rwa [<- hjp]
  . set ψ_k:=ψ k
    set ψ_p:=if 0 < k.val then ψ ⟨k.val - 1,by omega⟩ else ψ ⟨N - 1,by omega⟩ - 2*PI;set ψ_j:=if ψ j < ψ k then ψ j else ψ j - 2*PI;have hu_p : u (prv k)=(cos ψ_p,sin ψ_p):=by
      simp only [u,ψ_p]
      by_cases hk : 0 < k.val
      . have hprv_eq : prv k=⟨k.val - 1,by omega⟩:=Fin.ext (by
          simp only [prv];rw [show k.val+N - 1=N+(k.val - 1) by omega,aMl];exact mLt (by omega))
        rw [if_pos hk,hprv_eq]
      . have h0 : k.val=0:=by omega
        have hprv_eq : prv k=⟨N - 1,by omega⟩:=Fin.ext (by
          simp only [prv,h0,zero_add];exact mLt (by omega))
        rw [if_neg hk,hprv_eq,cos_sub_two_pi,sin_sub_two_pi]
    have hu_j : u j=(cos ψ_j,sin ψ_j):=by
      simp only [u,ψ_j];split_ifs
      . rfl
      . rw [cos_sub_two_pi,sin_sub_two_pi]
    have hpk_pos : ψ_p < ψ_k:=by
      simp only [ψ_p,ψ_k]
      by_cases hk : 0 < k.val
      . rw [if_pos hk];exact hψ_strict (show (⟨k.val - 1,by omega⟩ : Fin N) < k by show k.val - 1 < k.val;omega)
      . rw [if_neg hk];linarith [(hψ_mem ⟨N - 1,by omega⟩).2,(hψ_mem k).1]
    have hjk_mem : 0 < ψ_k - ψ_j /\ ψ_k - ψ_j < PI:=by
      have hsin : 0 < sin (ψ_k - ψ_j):=by
        rw [hdot_ue k j] at hj_neg;have h1 : sin (ψ k - ψ j)=-sin (ψ j - ψ k):=by rw [<- sin_neg];congr 1;ring
        simp only [ψ_j,ψ_k];split_ifs
        . linarith
        . rw [show ψ k - (ψ j - 2*PI)=(ψ k - ψ j)+2*PI by ring,s2p]
          linarith
      have hbd1 : 0 < ψ_k - ψ_j:=by
        simp only [ψ_j,ψ_k];split_ifs with hlt
        . linarith
        . linarith [(hψ_mem j).2,(hψ_mem k).1]
      have hbd2 : ψ_k - ψ_j < 2*PI:=by
        simp only [ψ_j,ψ_k];split_ifs with hlt
        . linarith [(hψ_mem k).2,(hψ_mem j).1]
        . push Not at hlt
          have hne : ψ j ≠ ψ k:=fun heq => hjk (hψ_strict.injective heq)
          linarith [lt_of_le_of_ne hlt (Ne.symm hne)]
      refine ⟨hbd1,?_⟩
      by_contra hge;push Not at hge
      rcases eL hge with hpi | hgt
      . rw [<- hpi,sin_pi] at hsin;linarith
      . have hpos2 : 0 < sin (ψ_k - ψ_j - PI) :=
          sP (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos2;linarith
    have hjp_lt : ψ_j < ψ_p:=by
      simp only [ψ_j,ψ_p]
      by_cases hk : 0 < k.val
      . rw [if_pos hk]
        by_cases hlt : ψ j < ψ k
        . rw [if_pos hlt]
          have hjk_val : j.val < k.val:=hψ_strict.lt_iff_lt.mp hlt;have hj_ne_val : j.val ≠ k.val - 1:=by
           intro heq;apply hjp;ext;simp only [prv]
           rw [show k.val+N - 1=N+(k.val - 1) by omega,aMl,
            mLt (by omega)];exact heq
          exact hψ_strict (show j < ⟨k.val - 1,by omega⟩ by show j.val < k.val - 1;omega)
        . rw [if_neg hlt]
          linarith [(hψ_mem j).2,(hψ_mem ⟨k.val - 1,by omega⟩).1]
      . rw [if_neg hk]
        have h0 : k.val=0:=by omega
        have hnot : ¬ (ψ j < ψ k):=by
          intro hlt;have:=hψ_strict.lt_iff_lt.mp hlt;omega
        rw [if_neg hnot];have hj_neN : j.val ≠ N - 1:=by
          intro hN1;apply hjp;ext;simp only [prv,h0,zero_add]
          rw [mLt (by omega)];exact hN1
        have hj_lt : j < ⟨N - 1,by omega⟩:=by show j.val < N - 1;have:=j.isLt;omega
        linarith [hψ_strict hj_lt]
    obtain ⟨la,μ,hla,hμ,hcomb⟩:=PolyRep.uvec_pos_combo_of_arc hjp_lt hpk_pos hjk_mem.2
    rw [<- hu_p,<- hu_j] at hcomb;have hdot_eq : ∀ z : P2,dot (u (prv k)) z=la*dot (u j) z+μ*dot (u k) z:=by
      intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
      simp only [u,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
    have hmp_C : ∀ i : Fin N,dot (u i) (m (prv k))<=h i:=fun i => by
      have h1:=hmC (prv k);rw [hC_eq',mem_iInter] at h1;exact h1 i
    have hle : h (prv k)<=la*h j+μ*h k:=by
      rw [<- hmk (prv k),hdot_eq (m (prv k))];exact add_le_add (mlL (hmp_C j) (lL hla))
        (mlL (hmp_C k) (lL hμ))
    have hge : la*h j+μ*h k=dot (u (prv k)) (A k):=by
      rw [hdot_eq (A k),hj_eq,hA_on k]
    exact le_antisymm (hA_in_C (prv k)) (by linarith)
 have hprv_nxt : ∀ k : Fin N,prv (nxt k)=k:=by
  intro k;ext;simp only [nxt,prv];have hk:=k.isLt
  by_cases h1 : k.val+1 < N
  . rw [mLt h1,show k.val+1+N - 1=N+k.val by omega,
      aMl,mLt hk]
  . have : k.val+1=N:=by omega
    rw [this,Nat.mod_self,zero_add,mLt (by omega)];omega
 have hB_eq_A : ∀ k : Fin N,B k=A (nxt k):=by
  intro k
  have h1 : dot (u k) (B k)=h k:=hB_on k;have h2 : dot (u (nxt k)) (B k)=h (nxt k):=hB_on_nxt k;have h3 : dot (u k) (A (nxt k))=h k:=by
    have:=hA_on_prv (nxt k);rwa [hprv_nxt k] at this
  have h4 : dot (u (nxt k)) (A (nxt k))=h (nxt k):=hA_on (nxt k);set dx:=(B k).1 - (A (nxt k)).1;set dy:=(B k).2 - (A (nxt k)).2;have heq1 : (u k).1*dx+(u k).2*dy=0:=by
    simp only [dot] at h1 h3;simp only [dx,dy];linear_combination h1 - h3
  have heq2 : (u (nxt k)).1*dx+(u (nxt k)).2*dy=0:=by
    simp only [dot] at h2 h4;simp only [dx,dy];linear_combination h2 - h4
  have hdet : L0 (u k) (u (nxt k)) ≠ 0:=by
    have hcr : L0 (u k) (u (nxt k))=sin (ψ (nxt k) - ψ k):=by
      simp only [u,L0,sSb];ring
    rw [hcr];have hgap:=hθ_lt k
    by_cases hk1 : k.val+1 < N
    . rw [dif_pos hk1] at hgap
      have hn_eq' : nxt k=⟨k.val+1,hk1⟩:=Fin.ext (mLt hk1);rw [hn_eq'];have hpos : 0 < ψ ⟨k.val+1,hk1⟩ - ψ k:=by
        linarith [hψ_strict (show k < ⟨k.val+1,hk1⟩ by show k.val < k.val+1;omega)]
      exact nG (sP hpos hgap)
    . rw [dif_neg hk1] at hgap
      have hn_eq' : nxt k=⟨0,hN_pos⟩:=Fin.ext (by simp only [nxt,show k.val+1=N by omega,Nat.mod_self]);rw [hn_eq'];have hsin_eq : sin (ψ ⟨0,hN_pos⟩ - ψ k)=sin (ψ ⟨0,hN_pos⟩+2*PI - ψ k):=by
        rw [show ψ ⟨0,hN_pos⟩+2*PI - ψ k=(ψ ⟨0,hN_pos⟩ - ψ k)+2*PI by ring,
          s2p]
      rw [hsin_eq];have hpos : 0 < ψ ⟨0,hN_pos⟩+2*PI - ψ k:=by
        linarith [(hψ_mem ⟨0,hN_pos⟩).1,(hψ_mem k).2]
      exact nG (sP hpos hgap)
  have hdx0 : L0 (u k) (u (nxt k))*dx=0:=by
    simp only [L0];linear_combination (u (nxt k)).2*heq1 - (u k).2*heq2
  have hdy0 : L0 (u k) (u (nxt k))*dy=0:=by
    simp only [L0];linear_combination -(u (nxt k)).1*heq1+(u k).1*heq2
  have hdx : dx=0:=(mul_eq_zero.mp hdx0).resolve_left hdet;have hdy : dy=0:=(mul_eq_zero.mp hdy0).resolve_left hdet
  ext <;> simp only [dx,dy] at hdx hdy <;> linarith
 refine ⟨{
  N:=N
  hN:=hN3
  ψ:=ψ
  h:=h
  col:=col
  P:=A
  ℓ:=fun k => s2 k - s1 k
  hψ_mem:=hψ_mem
  hψ_strict:=hψ_strict
  hθ_lt:=hθ_lt
  hℓ_pos:=fun k => by linarith [hs1_neg k,hs2_pos k]
  hC_eq:=hC_eq'
  hP_in:=hA_in
  hP_on_prev:=hA_on_prv
  hP_on_curr:=hA_on
  hedge_vec:=fun k => by
    rw [<- hB_eq_A k];simp only [A,B,e]
    ext <;> simp only [fS,sdS,fA,sdA,
      smF,smS,sEm] <;> ring
 },fun k => ⟨S.get (σ k),hS_sub _ (List.get_mem S (σ k)),rfl,hhp_eq k⟩⟩
def L78 (c₁ c₂ : Fin 3) : Fin 3 :=
 if c₁ ≠ 0 /\ c₂ ≠ 0 then 0 else if c₁ ≠ 1 /\ c₂ ≠ 1 then 1 else 2
lemma L79 {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) : L78 c₁ c₂ ≠ c₁:=by
 fin_cases c₁ <;> fin_cases c₂ <;> simp_all [L78]
lemma L80 {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) : L78 c₁ c₂ ≠ c₂:=by
 fin_cases c₁ <;> fin_cases c₂ <;> simp_all [L78]
lemma L81 {c₁ c₂ c₃ : Fin 3} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
  c₃=L78 c₁ c₂:=by
 fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> simp_all [L78]
def L82 (P : Fin 3 -> SP) (c : Fin 3) : SP :=
 ⋂ j : Fin 3,if j=c then univ else P j
def L83 (P : Fin 3 -> SP) (c : Fin 3) : SP :=
 P c \ (⋃ j : Fin 3,if j=c then ∅ else P j)
lemma L84 (P : Fin 3 -> SP) (c : Fin 3) (x : P2) :
   x ∈ L82 P c ↔ ∀ j : Fin 3,j ≠ c -> x ∈ P j:=by
 simp only [L82,mem_iInter]
 constructor
 . intro hx j hj;simpa [hj] using hx j
 . intro hx j
   split_ifs with h
   . exact mem_univ _
   . exact hx j h
lemma L85 (P : Fin 3 -> SP) (c : Fin 3) (x : P2) :
   x ∈ L83 P c ↔ x ∈ P c /\ ∀ j : Fin 3,j ≠ c -> x ∉ P j:=by
 simp only [L83,mem_sdiff,mem_iUnion,not_exists]
 constructor
 . rintro ⟨hx,hnot⟩;exact ⟨hx,fun j hj => by simpa [hj] using hnot j⟩
 . rintro ⟨hx,hnot⟩
   refine ⟨hx,fun j => ?_⟩
   split_ifs with h
   . exact notMem_empty _
   . exact hnot j h
lemma L86 {P : Fin 3 -> SP} {i j k : Fin 3}
   (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
   L82 P i=P j ∩ P k:=by
 ext x;rw [L84]
 constructor
 . intro h;exact ⟨h j hij.symm,h k hik.symm⟩
 . rintro ⟨hj,hk⟩ m hmi
   have hm : m=j \/ m=k:=by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
   rcases hm with rfl | rfl <;> assumption
lemma D_of_eq_diff {P : Fin 3 -> SP} {i j k : Fin 3}
   (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
   L83 P i=P i \ (P j ∪ P k):=by
 ext x;rw [L85]
 constructor
 . rintro ⟨hi,hnot⟩;exact ⟨hi,fun h => h.elim (hnot j hij.symm) (hnot k hik.symm)⟩
 . rintro ⟨hi,hnot⟩;refine ⟨hi,fun m hmi => ?_⟩
   have hm : m=j \/ m=k:=by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
   rcases hm with rfl | rfl
   . exact fun h => hnot (Or.inl h)
   . exact fun h => hnot (Or.inr h)
lemma L87 {P : Fin 3 -> SP} {c m : Fin 3} (hcm : c ≠ m) :
 L82 P c ⊆ P m:=fun x hx => (L84 P c x).mp hx m (Ne.symm hcm)
lemma B_of_convex {P : Fin 3 -> SP} (hconv : ∀ i,Cvx ℝ (P i)) (c : Fin 3) :
   Cvx ℝ (L82 P c):=by
 apply convex_iInter;intro j
 split_ifs
 . exact convex_univ
 . exact hconv j
lemma L88 {P : Fin 3 -> SP} (hK : ∀ i,IsC (P i)) (c : Fin 3) :
  IsC (L82 P c):=by
 obtain ⟨j,hj⟩ : ∃ j : Fin 3,j ≠ c:=by
  fin_cases c
  . exact ⟨1,by decide⟩
  . exact ⟨0,by decide⟩
  . exact ⟨0,by decide⟩
 have hcl : IsClosed (L82 P c):=isClosed_iInter fun i => by
  split_ifs
  . exact isClosed_univ
  . exact (hK i).isClosed
 exact (hK j).of_isClosed_subset hcl (L87 (Ne.symm hj))
lemma D_of_disjoint {P : Fin 3 -> SP} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
  Disjoint (L83 P c₁) (L83 P c₂):=by
 rw [disjoint_left];intro x hx1 hx2;exact ((L85 P c₁ x).mp hx1).2 c₂ (Ne.symm hne) ((L85 P c₂ x).mp hx2).1
def L89 {C : SP} (P : Fin 3 -> SP) (R : PolyRep C) (k : Fin R.N) :
  SP :=
 convexHull ℝ (L82 P (R.col (R.prv k)) ∪ L82 P (R.col k)) ∩
  {x : P2 | R.h (R.prv k) < dot (R.uvec (R.prv k)) x /\ R.h k < dot (R.uvec k) x}
lemma L90 {C : SP} {P : Fin 3 -> SP} (R : PolyRep C)
   (hconv : ∀ i,Cvx ℝ (P i))
   (hP_sub : ∀ k : Fin R.N,P (R.col k) ⊆ {x : P2 | dot (R.uvec k) x<=R.h k})
   (hno_adj : ∀ k : Fin R.N,R.col (R.prv k) ≠ R.col k)
   (k : Fin R.N) :
   L89 P R k ⊆ L83 P (L78 (R.col (R.prv k)) (R.col k)):=by
 intro x ⟨hxK,hx1,hx2⟩
 set c1:=R.col (R.prv k);set c2:=R.col k;set m:=L78 c1 c2;have h12 : c1 ≠ c2:=hno_adj k;have hm1 : m ≠ c1:=L79 h12;have hm2 : m ≠ c2:=L80 h12;have hK_sub : convexHull ℝ (L82 P c1 ∪ L82 P c2) ⊆ P m :=
   convexHull_min (union_subset (L87 (Ne.symm hm1)) (L87 (Ne.symm hm2))) (hconv m)
 rw [L85]
 refine ⟨hK_sub hxK,fun j hjm hjP => ?_⟩
 have hcases : j=c1 \/ j=c2:=by
   by_contra hnot;push Not at hnot
   exact hjm (L81 h12 (Ne.symm hnot.1) (Ne.symm hnot.2))
 rcases hcases with rfl | rfl
 . exact not_le.mpr hx1 (hP_sub (R.prv k) hjP)
 . exact not_le.mpr hx2 (hP_sub k hjP)
lemma L91 {S₁ S₂ : SP}
  (hS1 : Cvx ℝ S₁) (hS2 : Cvx ℝ S₂) (hne1 : S₁.Nonempty) (hne2 : S₂.Nonempty)
  {x : P2} (hx : x ∈ convexHull ℝ (S₁ ∪ S₂)) :
  ∃ p₁ ∈ S₁,∃ p₂ ∈ S₂,∃ t : ℝ,0<=t /\ t<=1 /\ x=(1 - t) • p₁+t • p₂:=by
 set M : SP:={y | ∃ p₁ ∈ S₁,∃ p₂ ∈ S₂,∃ t : ℝ,0<=t /\ t<=1 /\ y=(1 - t) • p₁+t • p₂};have hsub : S₁ ∪ S₂ ⊆ M:=by
  rintro y (hy1 | hy2)
  . obtain ⟨q₂,hq2⟩:=hne2
    exact ⟨y,hy1,q₂,hq2,0,le_rfl,zero_le_one,by simp⟩
  . obtain ⟨q₁,hq1⟩:=hne1
    exact ⟨q₁,hq1,y,hy2,1,zero_le_one,le_rfl,by simp⟩
 have hM_conv : Cvx ℝ M:=by
  rintro x₁ ⟨p₁,hp1,q₁,hq1,t₁,ht1a,ht1b,rfl⟩ x₂ ⟨p₂,hp2,q₂,hq2,t₂,ht2a,ht2b,rfl⟩
    a b ha hb hab
  set t:=a*t₁+b*t₂;have ht0 : 0<=t:=by positivity
  have ht1 : t<=1:=by nlinarith
  have h1mt : 1 - t=a*(1 - t₁)+b*(1 - t₂):=by simp only [t];linear_combination -hab
  rcases eL (show 0<=1 - t by linarith) with h1mt0 | h1mt_pos
  . have ht_eq1 : t=1:=by linarith
    obtain ⟨r₁,hr1⟩:=hne1
    refine ⟨r₁,hr1,a • q₁+b • q₂,hS2 hq1 hq2 ha hb hab,1,zero_le_one,le_rfl,?_⟩
    have ha1 : a*(1 - t₁)=0:=by nlinarith [mN ha (show 0<=1 - t₁ by linarith),mN hb (show 0<=1 - t₂ by linarith)]
    have hb1 : b*(1 - t₂)=0:=by nlinarith [mN ha (show 0<=1 - t₁ by linarith),mN hb (show 0<=1 - t₂ by linarith)]
    have hat : a*t₁=a:=by linarith
    have hbt : b*t₂=b:=by linarith
    ext <;> simp only [fA,sdA,smF,smS,sEm,
      sub_self,zero_mul,zero_add,one_mul]
    . linear_combination ha1*p₁.1+hb1*p₂.1+hat*q₁.1+hbt*q₂.1
    . linear_combination ha1*p₁.2+hb1*p₂.2+hat*q₁.2+hbt*q₂.2
  . rcases eL ht0 with ht_eq0 | ht_pos
    . obtain ⟨r₂,hr2⟩:=hne2
      refine ⟨a • p₁+b • p₂,hS1 hp1 hp2 ha hb hab,r₂,hr2,0,le_rfl,zero_le_one,?_⟩
      have hat : a*t₁=0:=by nlinarith [mN ha ht1a,mN hb ht2a]
      have hbt : b*t₂=0:=by nlinarith [mN ha ht1a,mN hb ht2a]
      ext <;> simp only [fA,sdA,smF,smS,sEm,
        sub_zero,one_mul,zero_mul,add_zero]
      . linear_combination -hat*p₁.1 - hbt*p₂.1+hat*q₁.1+hbt*q₂.1
      . linear_combination -hat*p₁.2 - hbt*p₂.2+hat*q₁.2+hbt*q₂.2
    . set p:=(a*(1 - t₁) / (1 - t)) • p₁+(b*(1 - t₂) / (1 - t)) • p₂
      set q:=(a*t₁ / t) • q₁+(b*t₂ / t) • q₂;have hpS1 : p ∈ S₁:=hS1 hp1 hp2 (dN (mN ha (by linarith)) (lL h1mt_pos))
        (dN (mN hb (by linarith)) (lL h1mt_pos))
        (by rw [<- add_div,<- h1mt,div_self (nG h1mt_pos)])
      have hqS2 : q ∈ S₂:=hS2 hq1 hq2 (dN (mN ha ht1a) (lL ht_pos))
        (dN (mN hb ht2a) (lL ht_pos))
        (by rw [<- add_div,div_self (nG ht_pos)])
      refine ⟨p,hpS1,q,hqS2,t,ht0,ht1,?_⟩
      ext <;> simp only [p,q,fA,sdA,smF,smS,sEm] <;>
        field_simp [nG h1mt_pos,nG ht_pos] <;> ring
 exact convexHull_min hsub hM_conv hx
lemma cornerWedge_disjoint {C : SP} {P : Fin 3 -> SP} (R : PolyRep C)
   (hconv : ∀ i,Cvx ℝ (P i))
   (hC_sub : ∀ i,C ⊆ P i) (hCne : C.Nonempty)
   (hP_sub : ∀ k : Fin R.N,P (R.col k) ⊆ {x : P2 | dot (R.uvec k) x<=R.h k})
   (hall3 : ∀ c : Fin 3,∃ k : Fin R.N,R.col k=c)
   (hno_adj : ∀ k : Fin R.N,R.col (R.prv k) ≠ R.col k)
   {v w : Fin R.N} (hvw : v ≠ w)
   (_hm_eq : L78 (R.col (R.prv v)) (R.col v)=L78 (R.col (R.prv w)) (R.col w)) :
   Disjoint (L89 P R v) (L89 P R w):=by
 rw [disjoint_left]
 intro x hxv hxw
 set m:=L78 (R.col (R.prv v)) (R.col v);have hN:=R.hN;set cA:=R.col (R.prv v);set cB:=R.col v;have hAB : cA ≠ cB:=hno_adj v;have hmA : m ≠ cA:=L79 hAB;have hmB : m ≠ cB:=L80 hAB;have hC_B : ∀ c : Fin 3,C ⊆ L82 P c:=fun c z hz => (L84 P c z).mpr fun j _ => hC_sub j hz
 obtain ⟨pA,hpA,pB,hpB,t,ht0,ht1,hx_eq⟩:=L91
   (B_of_convex hconv cA) (B_of_convex hconv cB) (hCne.mono (hC_B cA)) (hCne.mono (hC_B cB)) hxv.1
 obtain ⟨e,he_col⟩:=hall3 m
 have hx_Pm : x ∈ P m:=((L85 P m x).mp (L90 R hconv hP_sub hno_adj v hxv)).1;have hpA_Pm : pA ∈ P m:=L87 (Ne.symm hmA) hpA;have hpB_Pm : pB ∈ P m:=L87 (Ne.symm hmB) hpB;have hcol_m_le : ∀ k : Fin R.N,R.col k=m -> dot (R.uvec k) x<=R.h k:=fun k hk => by
   have:=hP_sub k;rw [hk] at this;exact this hx_Pm
 have he_x : dot (R.uvec e) x<=R.h e:=hcol_m_le e he_col;have he_pA : dot (R.uvec e) pA<=R.h e:=by
   have:=hP_sub e;rw [he_col] at this;exact this hpA_Pm
 have he_pB : dot (R.uvec e) pB<=R.h e:=by
   have:=hP_sub e;rw [he_col] at this;exact this hpB_Pm
 set pos : Fin R.N -> ℕ:=fun k => (k.val+R.N - e.val) % R.N
 have hpos_lt : ∀ k : Fin R.N,pos k < R.N:=fun k => mLd _ (by omega)
 have hpos_inv : ∀ k : Fin R.N,
     (⟨(e.val+pos k) % R.N,mLd _ (by omega)⟩ : Fin R.N)=k:=by
   intro k;ext;simp only [pos];have hk:=k.isLt;have he:=e.isLt
   by_cases hle : e.val<=k.val
   . have hmod : (k.val+R.N - e.val) % R.N=k.val - e.val:=by
       rw [show k.val+R.N - e.val=R.N+(k.val - e.val) by omega,aMl];exact mLt (by omega)
     rw [hmod,show e.val+(k.val - e.val)=k.val by omega,mLt hk]
   . have hmod : (k.val+R.N - e.val) % R.N=k.val+R.N - e.val :=
       mLt (by omega)
     rw [hmod,show e.val+(k.val+R.N - e.val)=R.N+k.val by omega,
       aMl,mLt hk]
 have hpos_ne0 : ∀ k : Fin R.N,R.h k < dot (R.uvec k) x -> 0 < pos k:=by
   intro k hgt
   by_contra h0;push Not at h0
   have hp0 : pos k=0:=by omega
   have hke : k=e:=by
     apply Fin.ext
     have h1:=congr_arg Fin.val (hpos_inv k);dsimp only at h1;rw [hp0,add_zero,mLt e.isLt] at h1;exact h1.symm
   rw [hke] at hgt;linarith
 have hpos_prv : ∀ k : Fin R.N,R.h (R.prv k) < dot (R.uvec (R.prv k)) x -> R.h k < dot (R.uvec k) x →
     pos k=pos (R.prv k)+1:=by
   intro k h1 h2
   have hp1 : 0 < pos (R.prv k):=hpos_ne0 (R.prv k) h1;have hp2 : 0 < pos k:=hpos_ne0 k h2;have hinv : (⟨(e.val+(pos (R.prv k)+1)) % R.N,mLd _ (by omega)⟩ : Fin R.N)=k:=by
     have hnxt:=R.nxt_prv k;have hinvp : (e.val+pos (R.prv k)) % R.N=(R.prv k).val:=congr_arg Fin.val (hpos_inv (R.prv k));have hnval : ((R.prv k).val+1) % R.N=k.val:=congr_arg Fin.val hnxt
     apply Fin.ext;dsimp only
     rw [<- hnval,<- hinvp,<- add_assoc,Nat.add_mod ((e.val+pos (R.prv k)) % R.N) 1,
       Nat.mod_mod,<- Nat.add_mod]
   have hlt1 : pos (R.prv k)+1 < R.N:=by
     by_contra hge;push Not at hge
     have heqN : pos (R.prv k)+1=R.N:=by have:=hpos_lt (R.prv k);omega
     have hke : k=e:=by
       apply Fin.ext
       have h1:=congr_arg Fin.val hinv;dsimp only at h1;rw [heqN,Nat.add_mod_right,mLt e.isLt] at h1;exact h1.symm
     rw [hke] at h2;linarith
   have hval : (e.val+(pos (R.prv k)+1)) % R.N=(e.val+pos k) % R.N :=
     congr_arg Fin.val (hinv.trans (hpos_inv k).symm)
   have hlt2:=hpos_lt k;have he:=e.isLt
   by_cases w1 : e.val+(pos (R.prv k)+1) < R.N <;> by_cases w2 : e.val+pos k < R.N
   . rw [mLt w1,mLt w2] at hval;omega
   . rw [mLt w1,show e.val+pos k=R.N+(e.val+pos k - R.N) by omega,
       aMl,mLt (by omega)] at hval;omega
   . rw [mLt w2,show e.val+(pos (R.prv k)+1)=R.N+(e.val+(pos (R.prv k)+1) - R.N) by omega,
       aMl,mLt (by omega)] at hval;omega
   . rw [show e.val+(pos (R.prv k)+1)=R.N+(e.val+(pos (R.prv k)+1) - R.N) by omega,
       show e.val+pos k=R.N+(e.val+pos k - R.N) by omega,
       aMl,aMl,
       mLt (by omega),mLt (by omega)] at hval;omega
 set a:=pos (R.prv v);set b:=pos (R.prv w);have ha0 : 0 < a:=hpos_ne0 (R.prv v) hxv.2.1;have hb0 : 0 < b:=hpos_ne0 (R.prv w) hxw.2.1;have ha1 : pos v=a+1:=hpos_prv v hxv.2.1 hxv.2.2;have hb1 : pos w=b+1:=hpos_prv w hxw.2.1 hxw.2.2;have hab_ne : a ≠ b:=by
   intro heq
   apply hvw
   rw [<- hpos_inv v,<- hpos_inv w,ha1,hb1,heq]
 set lo:=min a b;set hi:=max a b;have hlo0 : 0 < lo:=lt_min ha0 hb0;have hlo_lt_hi : lo < hi:=by
   rcases lt_or_gt_of_ne hab_ne with h | h
   . simp only [lo,hi,min_eq_left (lL h),max_eq_right (lL h)];exact h
   . simp only [lo,hi,min_eq_right (lL h),max_eq_left (lL h)];exact h
 have hhi1_lt : hi+1 < R.N:=by
   rcases le_total a b with h | h
   . simp only [hi,max_eq_right h];rw [<- hb1];exact hpos_lt w
   . simp only [hi,max_eq_left h];rw [<- ha1];exact hpos_lt v
 set idx : ℕ -> Fin R.N:=fun i => ⟨(e.val+i) % R.N,mLd _ (by omega)⟩
 have hlo_gt : R.h (idx lo) < dot (R.uvec (idx lo)) x:=by
   rcases le_total a b with h | h
   . have : idx lo=R.prv v:=by simp only [idx,lo,min_eq_left h];exact hpos_inv (R.prv v)
     rw [this];exact hxv.2.1
   . have : idx lo=R.prv w:=by simp only [idx,lo,min_eq_right h];exact hpos_inv (R.prv w)
     rw [this];exact hxw.2.1
 have hhi1_gt : R.h (idx (hi+1)) < dot (R.uvec (idx (hi+1))) x:=by
   rcases le_total a b with h | h
   . have : idx (hi+1)=w:=by simp only [idx,hi,max_eq_right h,<- hb1];exact hpos_inv w
     rw [this];exact hxw.2.2
   . have : idx (hi+1)=v:=by simp only [idx,hi,max_eq_left h,<- ha1];exact hpos_inv v
     rw [this];exact hxv.2.2
 have hstrict_mid : ∀ i : ℕ,lo<=i -> i<=hi+1 -> R.h (idx i) < dot (R.uvec (idx i)) x:=by
   intro i hi1 hi2
   rcases eL hi1 with rfl | hlt1
   . exact hlo_gt
   . rcases eL hi2 with rfl | hlt2
     . exact hhi1_gt
     . by_contra hle;push Not at hle
       exact R.no_alt_signs_cyclic hCne e hlo0 hlt1 hlt2 hhi1_lt hlo_gt hle hhi1_gt he_x
 have hx0 : R.h (idx lo) < dot (R.uvec (idx lo)) x:=hstrict_mid lo le_rfl (by omega);have hx1 : R.h (idx (lo+1)) < dot (R.uvec (idx (lo+1))) x:=hstrict_mid (lo+1) (by omega) (by omega);have hx2 : R.h (idx (lo+2)) < dot (R.uvec (idx (lo+2))) x:=hstrict_mid (lo+2) (by omega) (by omega);have hne_m : ∀ i : ℕ,lo<=i -> i<=lo+2 -> R.col (idx i) ≠ m:=fun i h1 h2 hcm =>
   not_le.mpr (hstrict_mid i h1 (by omega)) (hcol_m_le (idx i) hcm)
 have hidx_prv : ∀ i : ℕ,R.prv (idx (i+1))=idx i:=by
   intro i;rw [<- R.prv_nxt (idx i)];congr 1;apply Fin.ext
   simp only [idx,PolyRep.nxt];rw [Nat.add_mod ((e.val+i) % R.N) 1,Nat.mod_mod,<- Nat.add_mod,add_assoc]
 have hc01 : R.col (idx lo) ≠ R.col (idx (lo+1)):=by
   rw [<- hidx_prv lo];exact hno_adj (idx (lo+1))
 have hc12 : R.col (idx (lo+1)) ≠ R.col (idx (lo+2)):=by
   rw [<- hidx_prv (lo+1)];exact hno_adj (idx (lo+2))
 have hcol_in : ∀ c : Fin 3,c ≠ m -> c=cA \/ c=cB:=by
   intro c hcm;by_contra hnot;push Not at hnot
   exact hcm (L81 hAB (Ne.symm hnot.1) (Ne.symm hnot.2))
 have hdot_lin : ∀ k : Fin R.N,dot (R.uvec k) x=(1 - t)*dot (R.uvec k) pA+t*dot (R.uvec k) pB:=by
   intro k;rw [hx_eq];simp only [dot,fA,sdA,smF,smS,sEm];ring
 have hA_of_cA : ∀ k : Fin R.N,R.col k=cA -> R.h k < dot (R.uvec k) x -> R.h k < dot (R.uvec k) pA:=by
   intro k hkc hgt
   have hpB_le : dot (R.uvec k) pB<=R.h k:=by
     have h1:=hP_sub k;rw [hkc] at h1;exact h1 (L87 (Ne.symm hAB) hpB)
   rw [hdot_lin k] at hgt
   by_contra hle;push Not at hle
   have : (1 - t)*dot (R.uvec k) pA+t*dot (R.uvec k) pB<=(1 - t)*R.h k+t*R.h k :=
     add_le_add (mlL hle (by linarith)) (mlL hpB_le ht0)
   linarith
 have hB_of_cB : ∀ k : Fin R.N,R.col k=cB -> R.h k < dot (R.uvec k) x -> R.h k < dot (R.uvec k) pB:=by
   intro k hkc hgt
   have hpA_le : dot (R.uvec k) pA<=R.h k:=by
     have h1:=hP_sub k;rw [hkc] at h1;exact h1 (L87 hAB hpA)
   rw [hdot_lin k] at hgt
   by_contra hle;push Not at hle
   have : (1 - t)*dot (R.uvec k) pA+t*dot (R.uvec k) pB<=(1 - t)*R.h k+t*R.h k :=
     add_le_add (mlL hpA_le (by linarith)) (mlL hle ht0)
   linarith
 rcases hcol_in (R.col (idx lo)) (hne_m lo le_rfl (by omega)) with hc0A | hc0B
 . have hc1B : R.col (idx (lo+1))=cB :=
     (hcol_in _ (hne_m (lo+1) (by omega) (by omega))).resolve_left (by rw [<- hc0A];exact hc01.symm)
   have hc2A : R.col (idx (lo+2))=cA :=
     (hcol_in _ (hne_m (lo+2) (by omega) le_rfl)).resolve_right (by rw [<- hc1B];exact hc12.symm)
   have h1 : R.h (idx lo) < dot (R.uvec (idx lo)) pA:=hA_of_cA (idx lo) hc0A hx0;have h2 : dot (R.uvec (idx (lo+1))) pA<=R.h (idx (lo+1)):=by
     have hsub:=hP_sub (idx (lo+1));rw [hc1B] at hsub;exact hsub (L87 hAB hpA)
   have h3 : R.h (idx (lo+2)) < dot (R.uvec (idx (lo+2))) pA:=hA_of_cA (idx (lo+2)) hc2A hx2;exact R.no_alt_signs_cyclic hCne e hlo0 (by omega) (by omega) (by omega) h1 h2 h3 he_pA
 . have hc1A : R.col (idx (lo+1))=cA :=
     (hcol_in _ (hne_m (lo+1) (by omega) (by omega))).resolve_right (by rw [<- hc0B];exact hc01.symm)
   have hc2B : R.col (idx (lo+2))=cB :=
     (hcol_in _ (hne_m (lo+2) (by omega) le_rfl)).resolve_left (by rw [<- hc1A];exact hc12.symm)
   have h1 : R.h (idx lo) < dot (R.uvec (idx lo)) pB:=hB_of_cB (idx lo) hc0B hx0;have h2 : dot (R.uvec (idx (lo+1))) pB<=R.h (idx (lo+1)):=by
     have hsub:=hP_sub (idx (lo+1));rw [hc1A] at hsub;exact hsub (L87 (Ne.symm hAB) hpB)
   have h3 : R.h (idx (lo+2)) < dot (R.uvec (idx (lo+2))) pB:=hB_of_cB (idx (lo+2)) hc2B hx2;exact R.no_alt_signs_cyclic hCne e hlo0 (by omega) (by omega) (by omega) h1 h2 h3 he_pB
lemma L92 {C : SP} {P : Fin 3 -> SP} (R : PolyRep C)
   (hK : ∀ i,IsC (P i))
   (hC_sub : ∀ i,C ⊆ P i)
   (hP_sub : ∀ k : Fin R.N,P (R.col k) ⊆ {x : P2 | dot (R.uvec k) x<=R.h k})
   (hno_adj : ∀ k : Fin R.N,R.col (R.prv k) ≠ R.col k)
   (k : Fin R.N) :
   ∃ (β_prev α_curr M : ℝ),
     0<=β_prev /\ 0<=α_curr /\ β_prev+α_curr=R.θ k /\
     0<=M /\ ((β_prev=0 \/ α_curr=0) -> M=0) /\
     (∀ x ∈ L82 P (R.col (R.prv k)) ∪ L82 P (R.col k),
       dot (cos (R.ψ k - α_curr),sin (R.ψ k - α_curr)) x <=
         dot (cos (R.ψ k - α_curr),sin (R.ψ k - α_curr)) (R.P k)+M) /\
     (0 < α_curr -> 0 < β_prev →
       oR (M ^ 2*sin (R.θ k) / (2*sin α_curr*sin β_prev)) <=
         vol (L89 P R k)):=by
 set c1:=R.col (R.prv k);set c2:=R.col k;have h12 : c1 ≠ c2:=hno_adj k;set B1:=L82 P c1;set B2:=L82 P c2;have hK1 : IsC B1:=L88 hK c1;have hK2 : IsC B2:=L88 hK c2;have hPk_C : R.P k ∈ C:=R.hP_in k;have hPk_B1 : R.P k ∈ B1:=(L84 P c1 (R.P k)).mpr fun j _ => hC_sub j hPk_C
 have hPk_B2 : R.P k ∈ B2:=(L84 P c2 (R.P k)).mpr fun j _ => hC_sub j hPk_C
 have hne1 : B1.Nonempty:=⟨R.P k,hPk_B1⟩;have hne2 : B2.Nonempty:=⟨R.P k,hPk_B2⟩;have hB1_Hk : ∀ x ∈ B1,dot (R.uvec k) x<=R.h k:=fun x hx =>
   hP_sub k (L87 h12 hx)
 have hB2_Hprev : ∀ x ∈ B2,dot (R.uvec (R.prv k)) x<=R.h (R.prv k):=fun x hx =>
   hP_sub (R.prv k) (L87 (Ne.symm h12) hx)
 set θ:=R.θ k;have hθ_pos : 0 < θ:=R.θ_pos k;have hθ_pi : θ < PI:=R.θ_lt_pi k;set ufun : ℝ -> P2:=fun t => (cos (R.ψ k - θ+t),sin (R.ψ k - θ+t))
 have hu0 : ufun 0=R.uvec (R.prv k):=by
   simp only [ufun,add_zero,PolyRep.uvec,θ,PolyRep.θ]
   split_ifs
   . have h1 : R.ψ k - (R.ψ k+2*PI - R.ψ (R.prv k))=R.ψ (R.prv k) - 2*PI:=by ring
     rw [h1,cos_sub_two_pi,sin_sub_two_pi]
   . have h1 : R.ψ k - (R.ψ k - R.ψ (R.prv k))=R.ψ (R.prv k):=by ring
     rw [h1]
 have huθ : ufun θ=R.uvec k:=by
   simp only [ufun,PolyRep.uvec,sub_add_cancel]
 set g : ℝ -> ℝ:=fun t => hMax B1 (ufun t) - hMax B2 (ufun t)
 have hg_cont : Cnt g:=by
   have huf : Cnt ufun:=by unfold ufun;fun_prop
   exact ((L75 hK1 hne1).comp huf).sub ((L75 hK2 hne2).comp huf)
 have hg0 : 0<=g 0:=by
   simp only [g,hu0];have h2 : hMax B2 (R.uvec (R.prv k))<=R.h (R.prv k) :=
     csSup_le (hne2.image _) (by rintro _ ⟨x,hx,rfl⟩;exact hB2_Hprev x hx)
   have hPprev : dot (R.uvec (R.prv k)) (R.P k)=R.h (R.prv k):=R.hP_on_prev k;have h1 : R.h (R.prv k)<=hMax B1 (R.uvec (R.prv k)):=by
     rw [<- hPprev];exact L73 hK1 _ hPk_B1
   linarith
 have hgθ : g θ<=0:=by
   simp only [g,huθ];have h1 : hMax B1 (R.uvec k)<=R.h k :=
     csSup_le (hne1.image _) (by rintro _ ⟨x,hx,rfl⟩;exact hB1_Hk x hx)
   have h2 : R.h k<=hMax B2 (R.uvec k):=by
     rw [<- R.hP_on_curr k];exact L73 hK2 _ hPk_B2
   linarith
 obtain ⟨t₀,⟨ht0_ge,ht0_le⟩,hgt0⟩ :=
   intermediate_value_Icc' (lL hθ_pos) hg_cont.continuousOn ⟨hgθ,hg0⟩
 set β_prev:=t₀;set α_curr:=θ - t₀;have hα_nn : 0<=α_curr:=by linarith
 have hβ_nn : 0<=β_prev:=ht0_ge;have hsum : β_prev+α_curr=θ:=by simp only [β_prev,α_curr];ring
 have hangle_eq : R.ψ k - α_curr=R.ψ k - θ+t₀:=by simp only [α_curr];ring
 have hH_eq : hMax B1 (ufun t₀)=hMax B2 (ufun t₀):=by simp only [g] at hgt0;linarith
 set Hval:=hMax B1 (ufun t₀);set M:=Hval - dot (ufun t₀) (R.P k);have hM_nn : 0<=M:=by
   have:=L73 hK1 (ufun t₀) hPk_B1;linarith
 have hM_zero_end : (β_prev=0 \/ α_curr=0) -> M=0:=by
   rintro (h0 | h0)
   . have ht : t₀=0:=h0
     have hH2 : Hval=hMax B2 (R.uvec (R.prv k)):=by rw [<- hu0,<- ht];exact hH_eq
     have hle : Hval<=R.h (R.prv k):=by
       rw [hH2];exact csSup_le (hne2.image _) (by rintro _ ⟨x,hx,rfl⟩;exact hB2_Hprev x hx)
     have hPk_dot : dot (ufun t₀) (R.P k)=R.h (R.prv k):=by rw [ht,hu0];exact R.hP_on_prev k
     linarith
   . have ht : t₀=θ:=by linarith
     have hH1 : Hval=hMax B1 (R.uvec k):=by rw [<- huθ,<- ht]
     have hle : Hval<=R.h k:=by
       rw [hH1];exact csSup_le (hne1.image _) (by rintro _ ⟨x,hx,rfl⟩;exact hB1_Hk x hx)
     have hPk_dot : dot (ufun t₀) (R.P k)=R.h k:=by rw [ht,huθ];exact R.hP_on_curr k
     linarith
 have hsupp : ∀ x ∈ B1 ∪ B2,dot (cos (R.ψ k - α_curr),sin (R.ψ k - α_curr)) x <=
     dot (cos (R.ψ k - α_curr),sin (R.ψ k - α_curr)) (R.P k)+M:=by
   intro x hx
   rw [hangle_eq];change dot (ufun t₀) x<=dot (ufun t₀) (R.P k)+M;have hM_add : dot (ufun t₀) (R.P k)+M=Hval:=by simp only [M];ring
   rw [hM_add]
   rcases hx with hx1 | hx2
   . exact L73 hK1 (ufun t₀) hx1
   . rw [hH_eq];exact L73 hK2 (ufun t₀) hx2
 refine ⟨β_prev,α_curr,M,hβ_nn,hα_nn,hsum,hM_nn,hM_zero_end,hsupp,?_⟩
 intro hα_pos hβ_pos
 rcases eL hM_nn with hM0 | hM_pos
 . rw [<- hM0];simp
 .
   obtain ⟨p₁,hp1_B1,hp1_dot⟩:=L74 hK1 hne1 (ufun t₀)
   obtain ⟨p₂,hp2_B2,hp2_dot⟩:=L74 hK2 hne2 (ufun t₀)
   rw [<- hH_eq] at hp2_dot;have hsα : 0 < sin α_curr:=sP hα_pos (by linarith);have hsβ : 0 < sin β_prev:=sP hβ_pos (by linarith);have hsθ : 0 < sin θ:=sP hθ_pos hθ_pi;have hcomb : ufun t₀=(sin α_curr / sin θ) • R.uvec (R.prv k) +
       (sin β_prev / sin θ) • R.uvec k:=by
     rw [<- hu0,<- huθ];simp only [ufun,add_zero,sub_add_cancel];set a0 : ℝ:=R.ψ k - θ;set b0 : ℝ:=R.ψ k - θ+t₀;have h1 : α_curr=R.ψ k - b0:=by simp only [α_curr,b0];ring
     have h2 : β_prev=b0 - a0:=by simp only [β_prev,a0,b0];ring
     have h3 : θ=R.ψ k - a0:=by simp only [a0];ring
     ext
     . simp only [fA,smF,sEm]
       field_simp [nG hsθ];rw [h1,h2,h3,sSb (R.ψ k) b0,sSb b0 a0,sSb (R.ψ k) a0];ring
     . simp only [sdA,smS,sEm]
       field_simp [nG hsθ];rw [h1,h2,h3,sSb (R.ψ k) b0,sSb b0 a0,sSb (R.ψ k) a0];ring
   have hdot_comb : ∀ z : P2,dot (ufun t₀) z =
       (sin α_curr / sin θ)*dot (R.uvec (R.prv k)) z +
       (sin β_prev / sin θ)*dot (R.uvec k) z:=by
     intro z;have hx:=congr_arg Prod.fst hcomb;have hy:=congr_arg Prod.snd hcomb
     simp only [dot,fA,sdA,smF,smS,sEm] at hx hy ⊢;rw [hx,hy];ring
   have hPprev : dot (R.uvec (R.prv k)) (R.P k)=R.h (R.prv k):=R.hP_on_prev k;have hPcurr : dot (R.uvec k) (R.P k)=R.h k:=R.hP_on_curr k;have hPk_comb : dot (ufun t₀) (R.P k) =
       (sin α_curr / sin θ)*R.h (R.prv k)+(sin β_prev / sin θ)*R.h k:=by
     rw [hdot_comb (R.P k),hPprev,hPcurr]
   have hp1_prev_gt : R.h (R.prv k) < dot (R.uvec (R.prv k)) p₁:=by
     have h1:=hdot_comb p₁;rw [hp1_dot] at h1;have h2:=hB1_Hk p₁ hp1_B1;have h3 : dot (ufun t₀) (R.P k) < Hval:=by linarith
     have h4 : (sin β_prev / sin θ)*dot (R.uvec k) p₁<=(sin β_prev / sin θ)*R.h k :=
       mlL h2 (dN (lL hsβ) (lL hsθ))
     have h5 : (sin α_curr / sin θ)*R.h (R.prv k) <
         (sin α_curr / sin θ)*dot (R.uvec (R.prv k)) p₁:=by linarith
     exact lt_of_mul_lt_mul_left h5 (dN (lL hsα) (lL hsθ))
   have hp2_curr_gt : R.h k < dot (R.uvec k) p₂:=by
     have h1:=hdot_comb p₂;rw [hp2_dot] at h1;have h2:=hB2_Hprev p₂ hp2_B2;have h3 : dot (ufun t₀) (R.P k) < Hval:=by linarith
     have h4 : (sin α_curr / sin θ)*dot (R.uvec (R.prv k)) p₂ <=
         (sin α_curr / sin θ)*R.h (R.prv k) :=
       mlL h2 (dN (lL hsα) (lL hsθ))
     have h5 : (sin β_prev / sin θ)*R.h k <
         (sin β_prev / sin θ)*dot (R.uvec k) p₂:=by linarith
     exact lt_of_mul_lt_mul_left h5 (dN (lL hsβ) (lL hsθ))
   set Ak : P2:=R.P k+(M / sin β_prev) • R.edir (R.prv k);set Bk : P2:=R.P k+(-(M / sin α_curr)) • R.edir k;have hsolve_on_L : ∀ x y : P2,
       dot (ufun t₀) x=Hval -> dot (ufun t₀) y=Hval →
       dot (R.uvec (R.prv k)) x=dot (R.uvec (R.prv k)) y -> x=y:=by
     intro x y hx1 hy1 hx2
     have hcr : L0 (ufun t₀) (R.uvec (R.prv k)) ≠ 0:=by
       rw [<- hu0];simp only [ufun,add_zero,L0];have htr : cos (R.ψ k - θ+t₀)*sin (R.ψ k - θ) -
          sin (R.ψ k - θ+t₀)*cos (R.ψ k - θ)=-sin β_prev:=by
         set a0 : ℝ:=R.ψ k - θ;set b0 : ℝ:=R.ψ k - θ+t₀;have h1 : sin β_prev=sin (b0 - a0):=by congr 1;simp only [β_prev,a0,b0];ring
         rw [h1,sSb b0 a0];ring
       rw [htr];exact ne_of_lt (neg_lt_zero.mpr hsβ)
     set dx:=x.1 - y.1;set dy:=x.2 - y.2;have e1 : (ufun t₀).1*dx+(ufun t₀).2*dy=0:=by
       simp only [dot] at hx1 hy1;simp only [dx,dy];linear_combination hx1 - hy1
     have e2 : (R.uvec (R.prv k)).1*dx+(R.uvec (R.prv k)).2*dy=0:=by
       simp only [dot] at hx2;simp only [dx,dy];linear_combination hx2
     have hdx0 : L0 (ufun t₀) (R.uvec (R.prv k))*dx=0:=by
       simp only [L0];linear_combination (R.uvec (R.prv k)).2*e1 - (ufun t₀).2*e2
     have hdy0 : L0 (ufun t₀) (R.uvec (R.prv k))*dy=0:=by
       simp only [L0];linear_combination -(R.uvec (R.prv k)).1*e1+(ufun t₀).1*e2
     have hdx : dx=0:=(mul_eq_zero.mp hdx0).resolve_left hcr;have hdy : dy=0:=(mul_eq_zero.mp hdy0).resolve_left hcr
     ext <;> simp only [dx,dy] at hdx hdy <;> linarith
   have hsolve_on_L2 : ∀ x y : P2,
       dot (ufun t₀) x=Hval -> dot (ufun t₀) y=Hval →
       dot (R.uvec k) x=dot (R.uvec k) y -> x=y:=by
     intro x y hx1 hy1 hx2
     have hcr : L0 (ufun t₀) (R.uvec k) ≠ 0:=by
       rw [<- huθ];simp only [ufun,sub_add_cancel,L0];have htr : cos (R.ψ k - θ+t₀)*sin (R.ψ k) -
          sin (R.ψ k - θ+t₀)*cos (R.ψ k)=sin α_curr:=by
         have h1 : sin α_curr=sin (R.ψ k - (R.ψ k - θ+t₀)):=by congr 1;simp only [α_curr];ring
         rw [h1,sSb];ring
       rw [htr];exact nG hsα
     set dx:=x.1 - y.1;set dy:=x.2 - y.2;have e1 : (ufun t₀).1*dx+(ufun t₀).2*dy=0:=by
       simp only [dot] at hx1 hy1;simp only [dx,dy];linear_combination hx1 - hy1
     have e2 : (R.uvec k).1*dx+(R.uvec k).2*dy=0:=by
       simp only [dot] at hx2;simp only [dx,dy];linear_combination hx2
     have hdx0 : L0 (ufun t₀) (R.uvec k)*dx=0:=by
       simp only [L0];linear_combination (R.uvec k).2*e1 - (ufun t₀).2*e2
     have hdy0 : L0 (ufun t₀) (R.uvec k)*dy=0:=by
       simp only [L0];linear_combination -(R.uvec k).1*e1+(ufun t₀).1*e2
     have hdx : dx=0:=(mul_eq_zero.mp hdx0).resolve_left hcr;have hdy : dy=0:=(mul_eq_zero.mp hdy0).resolve_left hcr
     ext <;> simp only [dx,dy] at hdx hdy <;> linarith
   have hAk_prev : dot (R.uvec (R.prv k)) Ak=R.h (R.prv k):=by
     simp only [Ak,PolyRep.uvec,PolyRep.edir,dot,fA,sdA,
       smF,smS,sEm]
     have hP:=hPprev;simp only [PolyRep.uvec,dot] at hP;linear_combination hP
   have hAk_L : dot (ufun t₀) Ak=Hval:=by
     have hdot_e : dot (ufun t₀) (R.edir (R.prv k))=sin β_prev:=by
       have he : R.edir (R.prv k)=(-sin (R.ψ k - θ),cos (R.ψ k - θ)):=by
         have:=hu0;simp only [ufun,add_zero,PolyRep.uvec,Prod.mk.injEq] at this;simp only [PolyRep.edir,this.1,this.2]
       rw [he];simp only [ufun,dot];set a0 : ℝ:=R.ψ k - θ;set b0 : ℝ:=R.ψ k - θ+t₀;have h1 : sin β_prev=sin (b0 - a0):=by congr 1;simp only [β_prev,a0,b0];ring
       rw [h1,sSb b0 a0];ring
     have hlin : dot (ufun t₀) Ak=dot (ufun t₀) (R.P k)+(M / sin β_prev)*dot (ufun t₀) (R.edir (R.prv k)):=by
       simp only [Ak,dot,fA,sdA,smF,smS,sEm];ring
     rw [hlin,hdot_e,div_mul_cancel₀ _ (nG hsβ)];simp only [M];ring
   have hBk_curr : dot (R.uvec k) Bk=R.h k:=by
     simp only [Bk,PolyRep.uvec,PolyRep.edir,dot,fA,sdA,
       smF,smS,sEm]
     have hP:=R.hP_on_curr k;simp only [dot] at hP;linear_combination hP
   have hBk_L : dot (ufun t₀) Bk=Hval:=by
     have hdot_e : dot (ufun t₀) (R.edir k)=-sin α_curr:=by
       simp only [ufun,PolyRep.edir,dot];have : R.ψ k - (R.ψ k - θ+t₀)=α_curr:=by simp only [α_curr];ring
       rw [<- this,sSb];ring
     have hlin : dot (ufun t₀) Bk=dot (ufun t₀) (R.P k)+(-(M / sin α_curr))*dot (ufun t₀) (R.edir k):=by
       simp only [Bk,dot,fA,sdA,smF,smS,sEm];ring
     rw [hlin,hdot_e,mul_neg,neg_mul,neg_neg,div_mul_cancel₀ _ (nG hsα)];simp only [M];ring
   have hAk_K : Ak ∈ convexHull ℝ (B1 ∪ B2):=by
     set s:=(dot (R.uvec (R.prv k)) p₁ - R.h (R.prv k)) /
       (dot (R.uvec (R.prv k)) p₁ - dot (R.uvec (R.prv k)) p₂)
     have hden : 0 < dot (R.uvec (R.prv k)) p₁ - dot (R.uvec (R.prv k)) p₂:=by
       linarith [hB2_Hprev p₂ hp2_B2]
     have hs0 : 0<=s:=dN (by linarith) (lL hden);have hs1 : s<=1:=(div_le_one hden).mpr (by linarith [hB2_Hprev p₂ hp2_B2]);set q:=(1 - s) • p₁+s • p₂;have hq_K : q ∈ convexHull ℝ (B1 ∪ B2) :=
       (convex_convexHull ℝ (B1 ∪ B2)) (subset_convexHull ℝ _ (Or.inl hp1_B1))
         (subset_convexHull ℝ _ (Or.inr hp2_B2)) (by linarith) hs0 (by ring)
     have hq_L : dot (ufun t₀) q=Hval:=by
       have hlin : dot (ufun t₀) q=(1 - s)*dot (ufun t₀) p₁+s*dot (ufun t₀) p₂:=by
         simp only [q,dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin,hp1_dot,hp2_dot];ring
     have hq_prev : dot (R.uvec (R.prv k)) q=R.h (R.prv k):=by
       have hlin : dot (R.uvec (R.prv k)) q=(1 - s)*dot (R.uvec (R.prv k)) p₁+s*dot (R.uvec (R.prv k)) p₂:=by
         simp only [q,dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin];simp only [s];field_simp [nG hden];ring
     rwa [hsolve_on_L Ak q hAk_L hq_L (by rw [hAk_prev,hq_prev])]
   have hBk_K : Bk ∈ convexHull ℝ (B1 ∪ B2):=by
     set s:=(R.h k - dot (R.uvec k) p₁) / (dot (R.uvec k) p₂ - dot (R.uvec k) p₁);have hden : 0 < dot (R.uvec k) p₂ - dot (R.uvec k) p₁:=by linarith [hB1_Hk p₁ hp1_B1]
     have hs0 : 0<=s:=dN (by linarith [hB1_Hk p₁ hp1_B1]) (lL hden);have hs1 : s<=1:=(div_le_one hden).mpr (by linarith);set q:=(1 - s) • p₁+s • p₂;have hq_K : q ∈ convexHull ℝ (B1 ∪ B2) :=
       (convex_convexHull ℝ (B1 ∪ B2)) (subset_convexHull ℝ _ (Or.inl hp1_B1))
         (subset_convexHull ℝ _ (Or.inr hp2_B2)) (by linarith) hs0 (by ring)
     have hq_L : dot (ufun t₀) q=Hval:=by
       have hlin : dot (ufun t₀) q=(1 - s)*dot (ufun t₀) p₁+s*dot (ufun t₀) p₂:=by
         simp only [q,dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin,hp1_dot,hp2_dot];ring
     have hq_curr : dot (R.uvec k) q=R.h k:=by
       have hlin : dot (R.uvec k) q=(1 - s)*dot (R.uvec k) p₁+s*dot (R.uvec k) p₂:=by
         simp only [q,dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin];simp only [s];field_simp [nG hden];ring
     rwa [hsolve_on_L2 Bk q hBk_L hq_L (by rw [hBk_curr,hq_curr])]
   have hPk_K : R.P k ∈ convexHull ℝ (B1 ∪ B2):=subset_convexHull ℝ _ (Or.inl hPk_B1);set Tri:=convexHull ℝ ({R.P k,Ak,Bk} : SP);have hTri_K : Tri ⊆ convexHull ℝ (B1 ∪ B2):=by
     apply convexHull_min _ (convex_convexHull ℝ _)
     intro x hx;rcases hx with rfl | rfl | rfl;exacts [hPk_K,hAk_K,hBk_K]
   have hAk_curr_gt : R.h k < dot (R.uvec k) Ak:=by
     have hdot_e : dot (R.uvec k) (R.edir (R.prv k))=sin θ:=by
       have he : R.edir (R.prv k)=(-sin (R.ψ k - θ),cos (R.ψ k - θ)):=by
         have:=hu0;simp only [ufun,add_zero,PolyRep.uvec,Prod.mk.injEq] at this;simp only [PolyRep.edir,this.1,this.2]
       rw [he];simp only [PolyRep.uvec,dot,sSb,cSb];linear_combination sin θ*s2c2 (R.ψ k)
     have hlin : dot (R.uvec k) Ak=dot (R.uvec k) (R.P k)+(M / sin β_prev)*dot (R.uvec k) (R.edir (R.prv k)):=by
       simp only [Ak,dot,fA,sdA,smF,smS,sEm];ring
     rw [hlin,hPcurr,hdot_e];linarith [mP (dP hM_pos hsβ) hsθ]
   have hBk_prev_gt : R.h (R.prv k) < dot (R.uvec (R.prv k)) Bk:=by
     have hdot_e : dot (R.uvec (R.prv k)) (R.edir k)=-sin θ:=by
       rw [<- hu0];simp only [ufun,add_zero,PolyRep.edir,dot,sSb,cSb];linear_combination -sin θ*s2c2 (R.ψ k)
     have hlin : dot (R.uvec (R.prv k)) Bk =
         dot (R.uvec (R.prv k)) (R.P k)+(-(M / sin α_curr))*dot (R.uvec (R.prv k)) (R.edir k):=by
       simp only [Bk,dot,fA,sdA,smF,smS,sEm];ring
     rw [hlin,hPprev,hdot_e];have : -(M / sin α_curr) * -sin θ=(M / sin α_curr)*sin θ:=by ring
     linarith [mP (dP hM_pos hsα) hsθ]
   have hTri_ge_prev : ∀ x ∈ Tri,R.h (R.prv k)<=dot (R.uvec (R.prv k)) x:=by
     have hsub : Tri ⊆ {x : P2 | R.h (R.prv k)<=dot (R.uvec (R.prv k)) x} := by
       apply convexHull_min _ (L11 _ _ _)
       intro x hx;rcases hx with rfl | rfl | rfl
       . exact le_of_eq (R.hP_on_prev k).symm
       . exact le_of_eq hAk_prev.symm
       . exact lL hBk_prev_gt
     exact hsub
   have hTri_ge_curr : ∀ x ∈ Tri,R.h k<=dot (R.uvec k) x:=by
     have hsub : Tri ⊆ {x : P2 | R.h k<=dot (R.uvec k) x} := by
       apply convexHull_min _ (L11 _ _ _)
       intro x hx;rcases hx with rfl | rfl | rfl
       . exact le_of_eq (R.hP_on_curr k).symm
       . exact lL hAk_curr_gt
       . exact le_of_eq hBk_curr.symm
     exact hsub
   have hint_sub : interior Tri ⊆ L89 P R k:=by
     intro x hx
     refine ⟨hTri_K (interior_subset hx),?_,?_⟩
     . obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hx
       have hpt : x+(-(ε / 2)) • R.uvec (R.prv k) ∈ Tri:=by
         apply interior_subset (hball _)
         rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,
          abs_neg,aOp (by linarith)]
         have hnu : ‖R.uvec (R.prv k)‖ <= 1:=by
          rw [Prod.norm_def];exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
         nlinarith
       have h1:=hTri_ge_prev _ hpt;have hdu : dot (R.uvec (R.prv k)) (R.uvec (R.prv k))=1:=by
         simp only [PolyRep.uvec,dot,<- sq,c2s2]
       have hlin : dot (R.uvec (R.prv k)) (x+(-(ε / 2)) • R.uvec (R.prv k)) =
          dot (R.uvec (R.prv k)) x - (ε / 2)*dot (R.uvec (R.prv k)) (R.uvec (R.prv k)):=by
         simp only [dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin,hdu] at h1;linarith
     . obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hx
       have hpt : x+(-(ε / 2)) • R.uvec k ∈ Tri:=by
         apply interior_subset (hball _)
         rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,
          abs_neg,aOp (by linarith)]
         have hnu : ‖R.uvec k‖ <= 1:=by
          rw [Prod.norm_def];exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
         nlinarith
       have h1:=hTri_ge_curr _ hpt;have hdu : dot (R.uvec k) (R.uvec k)=1:=by
         simp only [PolyRep.uvec,dot,<- sq,c2s2]
       have hlin : dot (R.uvec k) (x+(-(ε / 2)) • R.uvec k) =
          dot (R.uvec k) x - (ε / 2)*dot (R.uvec k) (R.uvec k):=by
         simp only [dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin,hdu] at h1;linarith
   have hvol_Tri : vol Tri=oR (M ^ 2*sin θ / (2*sin α_curr*sin β_prev)):=by
     rw [L15];congr 1;have hcr : L0 (Ak - R.P k) (Bk - R.P k)=-(M ^ 2*sin θ / (sin α_curr*sin β_prev)):=by
       have hAk_sub : Ak - R.P k=(M / sin β_prev) • R.edir (R.prv k):=by simp [Ak]
       have hBk_sub : Bk - R.P k=(-(M / sin α_curr)) • R.edir k:=by simp [Bk]
       rw [hAk_sub,hBk_sub];have he : R.edir (R.prv k)=(-sin (R.ψ k - θ),cos (R.ψ k - θ)):=by
         have:=hu0;simp only [ufun,add_zero,PolyRep.uvec,Prod.mk.injEq] at this;simp only [PolyRep.edir,this.1,this.2]
       rw [he];simp only [L0,PolyRep.edir,smF,smS,sEm];have htr : -sin (R.ψ k - θ)*cos (R.ψ k) - cos (R.ψ k - θ) * -sin (R.ψ k)=sin θ:=by
         rw [sSb,cSb];linear_combination sin θ*s2c2 (R.ψ k)
       have hfac : (M / sin β_prev * -sin (R.ψ k - θ))*(-(M / sin α_curr)*cos (R.ψ k)) -
          (M / sin β_prev*cos (R.ψ k - θ))*(-(M / sin α_curr) * -sin (R.ψ k)) =
          -(M / sin β_prev)*(M / sin α_curr) *
           (-sin (R.ψ k - θ)*cos (R.ψ k) - cos (R.ψ k - θ) * -sin (R.ψ k)):=by ring
       rw [hfac,htr];ring
     rw [hcr,abs_neg,aOp (dP (mP (sq_pos_of_pos hM_pos) hsθ) (mP hsα hsβ))];ring
   calc oR (M ^ 2*sin θ / (2*sin α_curr*sin β_prev))
       = vol Tri:=hvol_Tri.symm
     _ = vol (interior Tri):=(L17 (convex_convexHull ℝ _)).symm
     _ <= vol (L89 P R k):=mM hint_sub
lemma polyRep_sum_theta {C : SP} (R : PolyRep C) :
  ∑ k : Fin R.N,R.θ k=2*PI:=by
 have hN:=R.hN;have h0 : (⟨0,by omega⟩ : Fin R.N) ∈ (fU : Finset (Fin R.N)):=fmU _;set f : ℕ -> ℝ:=fun n => if h : n < R.N then R.ψ ⟨n,h⟩ else 0
 have hrew : ∑ k : Fin R.N,R.θ k =
    R.θ ⟨0,by omega⟩ + ∑ n ∈ Finset.Ico 1 R.N,(f n - f (n - 1)):=by
  rw [<- add_sum_erase _ _ h0];congr 1
  refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
  . intro k hk
    have hne : k ≠ ⟨0,by omega⟩:=(mem_erase.mp hk).1;have hval : k.val ≠ 0:=fun h => hne (Fin.ext h)
    exact Finset.mem_Ico.mpr ⟨by omega,k.isLt⟩
  . intro k₁ _ k₂ _ heq;exact Fin.ext heq
  . intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨h1,h2⟩
    exact ⟨⟨n,h2⟩,mem_erase.mpr ⟨fun heq => by have:=congr_arg Fin.val heq;dsimp only at this;omega,fmU _⟩,rfl⟩
  . intro k hk
    have hne : k ≠ ⟨0,by omega⟩:=(mem_erase.mp hk).1;have hval : k.val ≠ 0:=fun h => hne (Fin.ext h)
    have hlt:=k.isLt;simp only [PolyRep.θ,hval,↓reduceIte,f,hlt,show k.val - 1 < R.N by omega,↓reduceDIte];congr 2
    ext;simp only [PolyRep.prv]
    rw [show k.val+R.N - 1=R.N+(k.val - 1) by omega,aMl];exact mLt (by omega)
 rw [hrew];have htele : ∀ m : ℕ,1<=m -> ∑ n ∈ Finset.Ico 1 m,(f n - f (n - 1))=f (m - 1) - f 0:=by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eL hm with h1 | hgt
    . have hm0 : m=0:=by omega
      subst hm0;simp
    . have h1m : 1<=m:=by omega
      rw [Finset.sum_Ico_succ_top h1m,ih h1m];simp only [add_sub_cancel];ring
 rw [htele R.N (by omega)];simp only [PolyRep.θ,↓reduceIte,f,show R.N - 1 < R.N by omega,show 0 < R.N by omega,↓reduceDIte];have hp0 : R.prv ⟨0,by omega⟩=⟨R.N - 1,by omega⟩:=by
  ext;simp only [PolyRep.prv,zero_add];exact mLt (by omega)
 rw [hp0];ring
lemma L93 {n₁ u : P2} {h₁ h₂ : ℝ}
  (hu : L1 u=1) (_hn : 0 < L1 n₁)
  (heq : {y : P2 | dot n₁ y<=h₁} = {y : P2 | dot u y<=h₂}) :
  n₁=(sqrt (L1 n₁)) • u /\ h₁=sqrt (L1 n₁)*h₂:=by
 have hiff : ∀ y : P2,dot n₁ y<=h₁ ↔ dot u y<=h₂:=fun y => Set.ext_iff.mp heq y
 set e : P2:=(-u.2,u.1);set y₀ : P2:=h₂ • u;have hduu : dot u u=1:=by simp only [dot];simp only [L1] at hu;linarith
 have hdue : dot u e=0:=by simp only [dot,e];ring
 have hdy0 : dot u y₀=h₂:=by
  simp only [y₀,dot,smF,smS,sEm];simp only [dot] at hduu;linear_combination h₂*hduu
 have hdne : dot n₁ e=0:=by
  by_contra hne
  set t : ℝ:=(|h₁ - dot n₁ y₀| + 1) / dot n₁ e;have hmem : dot u (y₀+t • e)<=h₂:=by
    have hlin : dot u (y₀+t • e)=dot u y₀+t*dot u e:=by
     simp only [dot,fA,sdA,smF,smS,sEm];ring
    rw [hlin,hdy0,hdue,mul_zero,add_zero]
  have h1:=(hiff (y₀+t • e)).mpr hmem;have hlin : dot n₁ (y₀+t • e)=dot n₁ y₀+t*dot n₁ e:=by
    simp only [dot,fA,sdA,smF,smS,sEm];ring
  rw [hlin,show t*dot n₁ e = |h₁ - dot n₁ y₀| + 1 from div_mul_cancel₀ _ hne] at h1;linarith [le_abs_self (h₁ - dot n₁ y₀)]
 set c : ℝ:=dot n₁ u;have hn_eq : n₁=c • u:=by
  ext
  . simp only [c,dot,smF,sEm]
    simp only [L1] at hu;simp only [dot,e] at hdne;linear_combination -n₁.1*hu - u.2*hdne
  . simp only [c,dot,smS,sEm]
    simp only [L1] at hu;simp only [dot,e] at hdne;linear_combination -n₁.2*hu+u.1*hdne
 have h1 : c*h₂<=h₁:=by
  have:=(hiff y₀).mpr (le_of_eq hdy0);rw [hn_eq] at this;have hlin : dot (c • u) y₀=c*dot u y₀:=by
    simp only [dot,smF,smS,sEm];ring
  rwa [hlin,hdy0] at this
 have hgt : ∀ ε : ℝ,0 < ε -> h₁ < c*(h₂+ε):=by
  intro ε hε
  have hnot : ¬ (dot u ((h₂+ε) • u)<=h₂):=by
    have hlin : dot u ((h₂+ε) • u)=(h₂+ε)*dot u u:=by
     simp only [dot,smF,smS,sEm];ring
    rw [hlin,hduu,mul_one];linarith
  have hnot' : ¬ (dot n₁ ((h₂+ε) • u)<=h₁):=mt (hiff _).mp hnot;push Not at hnot';rw [hn_eq] at hnot';have hlin : dot (c • u) ((h₂+ε) • u)=c*(h₂+ε)*dot u u:=by
    simp only [dot,smF,smS,sEm];ring
  rwa [hlin,hduu,mul_one] at hnot'
 have hc_pos : 0 < c:=by
  have:=hgt 1 one_pos;linarith
 have hh_eq : h₁=c*h₂:=by
  apply le_antisymm _ h1
  by_contra hlt;push Not at hlt
  have:=hgt ((h₁ - c*h₂) / (2*c)) (dP (by linarith) (by linarith));have hcalc : c*(h₂+(h₁ - c*h₂) / (2*c))=(h₁+c*h₂) / 2:=by
    field_simp [nG hc_pos];ring
  linarith
 have hnsq : L1 n₁=c ^ 2:=by
  rw [hn_eq];simp only [L1,smF,smS,sEm];simp only [L1] at hu;linear_combination c ^ 2*hu
 have hc_eq : c=sqrt (L1 n₁):=by
  rw [hnsq,sqrt_sq (lL hc_pos)]
 exact ⟨by rw [<- hc_eq];exact hn_eq,by rw [<- hc_eq];exact hh_eq⟩
lemma L94 {C : SP} (R : PolyRep C) (k : Fin R.N)
  {y : P2} (hyC : y ∈ C) (hy_on : dot (R.uvec k) y=R.h k) :
  ∃ t : ℝ,0<=t /\ t<=R.ℓ k /\ y=R.P k+t • R.edir k:=by
 set t : ℝ:=dot (R.edir k) (y - R.P k);have hy_eq : y=R.P k+t • R.edir k:=by
  have hd0 : dot (R.uvec k) (y - R.P k)=0:=by
    have hP:=R.hP_on_curr k;simp only [PolyRep.uvec,dot,fS,sdS] at hP hy_on ⊢;linear_combination hy_on - hP
  have hsc:=s2c2 (R.ψ k)
  ext
  . simp only [t,PolyRep.edir,dot,fA,smF,sEm,
     fS,sdS]
    simp only [PolyRep.uvec,dot,fS,sdS] at hd0;linear_combination -(y.1 - (R.P k).1)*hsc+cos (R.ψ k)*hd0
  . simp only [t,PolyRep.edir,dot,sdA,smS,sEm,
     fS,sdS]
    simp only [PolyRep.uvec,dot,fS,sdS] at hd0;linear_combination -(y.2 - (R.P k).2)*hsc+sin (R.ψ k)*hd0
 have hy_all:=(R.mem_C_iff y).mp hyC;have h1:=hy_all (R.prv k);have h2:=hy_all (R.nxt k);have hdot_prv : dot (R.uvec (R.prv k)) (R.edir k)=-sin (R.θ k):=by
  simp only [PolyRep.uvec,PolyRep.edir,dot,PolyRep.θ]
  split_ifs
  . have : R.ψ k+2*PI - R.ψ (R.prv k)=(R.ψ k - R.ψ (R.prv k))+2*PI:=by ring
    rw [this,s2p,sSb];ring
  . rw [sSb];ring
 have hdot_nxt : dot (R.uvec (R.nxt k)) (R.edir k)=sin (R.θ (R.nxt k)):=by
  have hpn:=R.prv_nxt k;simp only [PolyRep.uvec,PolyRep.edir,dot,PolyRep.θ,hpn]
  split_ifs
  . have : R.ψ (R.nxt k)+2*PI - R.ψ k=(R.ψ (R.nxt k) - R.ψ k)+2*PI:=by ring
    rw [this,s2p,sSb];ring
  . rw [sSb];ring
 have ht0 : 0<=t:=by
  rw [hy_eq] at h1;have hlin : dot (R.uvec (R.prv k)) (R.P k+t • R.edir k) =
     dot (R.uvec (R.prv k)) (R.P k)+t*dot (R.uvec (R.prv k)) (R.edir k):=by
    simp only [dot,fA,sdA,smF,smS,sEm];ring
  have hPp : dot (R.uvec (R.prv k)) (R.P k)=R.h (R.prv k):=R.hP_on_prev k;rw [hlin,hPp,hdot_prv] at h1;have hs : 0 < sin (R.θ k):=sP (R.θ_pos k) (R.θ_lt_pi k);nlinarith
 have htℓ : t<=R.ℓ k:=by
  have hPnxt : R.P (R.nxt k)=R.P k+(R.ℓ k) • R.edir k:=by
    have hv:=R.v_eq_smul k;simp only [PolyRep.v] at hv
    ext <;> have h1':=congr_arg Prod.fst hv <;> have h2':=congr_arg Prod.snd hv <;>
     simp only [fS,sdS,fA,sdA,
      smF,smS,sEm] at h1' h2' ⊢ <;> linarith
  have hy_eq2 : y=R.P (R.nxt k)+(t - R.ℓ k) • R.edir k:=by
    rw [hy_eq,hPnxt];ext <;> simp only [fA,sdA,smF,smS,sEm] <;> ring
  rw [hy_eq2] at h2;have hlin : dot (R.uvec (R.nxt k)) (R.P (R.nxt k)+(t - R.ℓ k) • R.edir k) =
     dot (R.uvec (R.nxt k)) (R.P (R.nxt k))+(t - R.ℓ k)*dot (R.uvec (R.nxt k)) (R.edir k):=by
    simp only [dot,fA,sdA,smF,smS,sEm];ring
  have hPn : dot (R.uvec (R.nxt k)) (R.P (R.nxt k))=R.h (R.nxt k):=R.hP_on_curr (R.nxt k);rw [hlin,hPn,hdot_nxt] at h2;have hs : 0 < sin (R.θ (R.nxt k)) :=
    sP (R.θ_pos (R.nxt k)) (R.θ_lt_pi (R.nxt k))
  nlinarith
 exact ⟨t,ht0,htℓ,hy_eq⟩
lemma L95 {C : SP} (R : PolyRep C)
   (hO_ex : ∃ O : P2,∀ j : Fin R.N,dot (R.uvec j) O < R.h j)
   {k m : Fin R.N} (hon : dot (R.uvec m) (R.P k)=R.h m) :
   m=k \/ m=R.prv k:=by
 by_contra hnot;push Not at hnot
 rcases hnot with ⟨hmk,hmp⟩
 obtain ⟨O,hO⟩:=hO_ex
 set a : ℝ:=R.ψ k - R.θ k;set b : ℝ:=R.ψ k;set c : ℝ:=if b < R.ψ m then R.ψ m else R.ψ m+2*PI;have hua : (cos a,sin a)=R.uvec (R.prv k):=by
   simp only [a,PolyRep.θ,PolyRep.uvec]
   split_ifs
   . have : R.ψ k - (R.ψ k+2*PI - R.ψ (R.prv k))=R.ψ (R.prv k) - 2*PI:=by ring
     rw [this,cos_sub_two_pi,sin_sub_two_pi]
   . have : R.ψ k - (R.ψ k - R.ψ (R.prv k))=R.ψ (R.prv k):=by ring
     rw [this]
 have huc : (cos c,sin c)=R.uvec m:=by
   simp only [c,PolyRep.uvec];split_ifs
   . rfl
   . rw [c2p,s2p]
 have hab : a < b:=by linarith [R.θ_pos k]
 have hbc : b < c:=by
   simp only [c,b];split_ifs with hlt
   . exact hlt
   . linarith [(R.hψ_mem k).2,(R.hψ_mem m).1]
 have hca2π : c < a+2*PI:=by
   simp only [c,a,b,PolyRep.θ];have hN:=R.hN
   by_cases h0 : k.val=0
   . rw [if_pos h0]
     have hpm : m.val < (R.prv k).val:=by
       have hpv : (R.prv k).val=R.N - 1:=by
        simp only [PolyRep.prv,h0,zero_add];exact mLt (by omega)
       have hne : m.val ≠ R.N - 1:=fun h => hmp (Fin.ext (by omega))
       have:=m.isLt;omega
     have hkm : k.val < m.val:=by
       have hne : m.val ≠ 0:=fun h => hmk (Fin.ext (by omega))
       omega
     have hlt : R.ψ k < R.ψ m:=R.hψ_strict hkm;rw [if_pos hlt];linarith [R.hψ_strict hpm]
   . rw [if_neg h0]
     have hpv : (R.prv k).val=k.val - 1:=by
       simp only [PolyRep.prv];rw [show k.val+R.N - 1=R.N+(k.val - 1) by omega,aMl];exact mLt (by omega)
     by_cases hlt : R.ψ k < R.ψ m
     . rw [if_pos hlt];linarith [(R.hψ_mem m).2,(R.hψ_mem (R.prv k)).1]
     . rw [if_neg hlt]
       have hmk_le : m.val<=k.val:=by
        by_contra hgt;push Not at hgt;exact hlt (R.hψ_strict hgt)
       have hm_lt : m.val < (R.prv k).val:=by
        have hne1 : m.val ≠ k.val:=fun h => hmk (Fin.ext h)
        have hne2 : m.val ≠ k.val - 1:=fun h => hmp (Fin.ext (by omega))
        omega
       linarith [R.hψ_strict hm_lt]
 set g1 : ℝ:=c - b;set g2 : ℝ:=a+2*PI - c;have hg1_pos : 0 < g1:=by linarith
 have hg2_pos : 0 < g2:=by linarith
 have hθ_pos : 0 < R.θ k:=R.θ_pos k;have hθ_pi : R.θ k < PI:=R.θ_lt_pi k;have hP_prev : dot (R.uvec (R.prv k)) (R.P k)=R.h (R.prv k):=R.hP_on_prev k;have hP_curr : dot (R.uvec k) (R.P k)=R.h k:=R.hP_on_curr k
 by_cases hA : c - a < PI
 .
   obtain ⟨la,μ,hla,hμ,hcomb⟩:=PolyRep.uvec_pos_combo_of_arc hab hbc hA
   rw [hua,huc] at hcomb;have hdot_eq : ∀ z : P2,dot (R.uvec k) z=la*dot (R.uvec (R.prv k)) z+μ*dot (R.uvec m) z:=by
     intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
     simp only [PolyRep.uvec,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
   have hPk_rel : R.h k=la*R.h (R.prv k)+μ*R.h m:=by
     rw [<- hP_curr,hdot_eq (R.P k),hP_prev,hon]
   have hPnxt_C:=(R.mem_C_iff (R.P (R.nxt k))).mp (R.hP_in (R.nxt k));have hPnxt_eq : R.P (R.nxt k)=R.P k+(R.ℓ k) • R.edir k:=by
     have hv:=R.v_eq_smul k;simp only [PolyRep.v] at hv
     ext <;> have h1':=congr_arg Prod.fst hv <;> have h2':=congr_arg Prod.snd hv <;>
       simp only [fS,sdS,fA,sdA,
        smF,smS,sEm] at h1' h2' ⊢ <;> linarith
   have hPnxt_k : dot (R.uvec k) (R.P (R.nxt k))=R.h k:=by
     rw [hPnxt_eq];simp only [PolyRep.uvec,PolyRep.edir,dot,fA,sdA,
       smF,smS,sEm]
     simp only [PolyRep.uvec,dot] at hP_curr;linear_combination hP_curr
   have hPnxt_prv : dot (R.uvec (R.prv k)) (R.P (R.nxt k)) < R.h (R.prv k):=by
     rw [hPnxt_eq];have hdot_pe : dot (R.uvec (R.prv k)) (R.edir k)=-sin (R.θ k):=by
       rw [<- hua];simp only [PolyRep.edir,dot];have hsub : a - R.ψ k=-R.θ k:=by simp only [a];ring
       have htr : cos a*(-sin (R.ψ k))+sin a*cos (R.ψ k)=sin (a - R.ψ k):=by
        rw [sSb a (R.ψ k)];ring
       rw [htr,hsub,sin_neg]
     have hlin : dot (R.uvec (R.prv k)) (R.P k+(R.ℓ k) • R.edir k) =
        dot (R.uvec (R.prv k)) (R.P k)+R.ℓ k*dot (R.uvec (R.prv k)) (R.edir k):=by
       simp only [dot,fA,sdA,smF,smS,sEm];ring
     rw [hlin,hP_prev,hdot_pe];have hs : 0 < sin (R.θ k):=sP hθ_pos hθ_pi;nlinarith [R.hℓ_pos k]
   have hlt:=hdot_eq (R.P (R.nxt k));rw [hPnxt_k] at hlt;have h1:=mul_lt_mul_of_pos_left hPnxt_prv hla;have h2:=mlL (hPnxt_C m) (lL hμ);linarith
 . by_cases hB : (b+2*PI) - c < PI
   .
     obtain ⟨la,μ,hla,hμ,hcomb⟩ :=
       PolyRep.uvec_pos_combo_of_arc hca2π (by linarith : a+2*PI < b+2*PI) hB
     rw [c2p,s2p,c2p,s2p,hua,huc] at hcomb;have hdot_eq : ∀ z : P2,dot (R.uvec (R.prv k)) z=la*dot (R.uvec m) z+μ*dot (R.uvec k) z:=by
       intro z;have hx:=congr_arg Prod.fst hcomb;have hy':=congr_arg Prod.snd hcomb
       simp only [PolyRep.uvec,dot,fA,sdA,smF,smS,sEm] at hx hy' ⊢;rw [hx,hy'];ring
     have hPk_rel : R.h (R.prv k)=la*R.h m+μ*R.h k:=by
       rw [<- hP_prev,hdot_eq (R.P k),hon,hP_curr]
     have hPprv_C:=(R.mem_C_iff (R.P (R.prv k))).mp (R.hP_in (R.prv k));have hPprv_eq : R.P (R.prv k)=R.P k+(-(R.ℓ (R.prv k))) • R.edir (R.prv k):=by
       have hv:=R.v_eq_smul (R.prv k);simp only [PolyRep.v,R.nxt_prv k] at hv
       ext <;> have h1':=congr_arg Prod.fst hv <;> have h2':=congr_arg Prod.snd hv <;>
        simp only [fS,sdS,fA,sdA,
         smF,smS,sEm] at h1' h2' ⊢ <;> linarith
     have hPprv_p : dot (R.uvec (R.prv k)) (R.P (R.prv k))=R.h (R.prv k):=R.hP_on_curr (R.prv k);have hPprv_k : dot (R.uvec k) (R.P (R.prv k)) < R.h k:=by
       rw [hPprv_eq];have he_p : R.edir (R.prv k)=(-sin a,cos a):=by
        have:=hua;simp only [PolyRep.uvec,Prod.mk.injEq] at this;simp only [PolyRep.edir,<- this.1,<- this.2]
       have hdot_ke : dot (R.uvec k) (R.edir (R.prv k))=sin (R.θ k):=by
        rw [he_p];simp only [PolyRep.uvec,dot];have hsub : R.ψ k - a=R.θ k:=by simp only [a];ring
        rw [<- hsub,sSb (R.ψ k) a];ring
       have hlin : dot (R.uvec k) (R.P k+(-(R.ℓ (R.prv k))) • R.edir (R.prv k)) =
         dot (R.uvec k) (R.P k) - R.ℓ (R.prv k)*dot (R.uvec k) (R.edir (R.prv k)):=by
        simp only [dot,fA,sdA,smF,smS,sEm];ring
       rw [hlin,hP_curr,hdot_ke];have hs : 0 < sin (R.θ k):=sP hθ_pos hθ_pi;nlinarith [R.hℓ_pos (R.prv k)]
     have hlt:=hdot_eq (R.P (R.prv k));rw [hPprv_p] at hlt;have h1:=mlL (hPprv_C m) (lL hla);have h2:=mul_lt_mul_of_pos_left hPprv_k hμ;linarith
   .
     push Not at hA hB;have hg1_le : g1<=PI:=by linarith
     have hg2_le : g2<=PI:=by linarith
     have hs1 : 0<=sin g1:=sN (lL hg1_pos) hg1_le;have hs2 : 0<=sin g2:=sN (lL hg2_pos) hg2_le;have hsθ : 0 < sin (R.θ k):=sP hθ_pos hθ_pi;have hzero : ∀ z : P2,
        sin g1*dot (R.uvec (R.prv k)) z+sin g2*dot (R.uvec k) z +
         sin (R.θ k)*dot (R.uvec m) z=0:=by
       intro z
       rw [<- hua,<- huc];simp only [PolyRep.uvec,dot];have hg2_sin : sin g2=sin (a - c):=by
        have : g2=(a - c)+2*PI:=by simp only [g2];ring
        rw [this,s2p]
       have hg1_sin : sin g1=sin (c - b):=rfl;have hθ_sin : sin (R.θ k)=sin (b - a):=by congr 1;simp only [a,b];ring
       rw [hg1_sin,hg2_sin,hθ_sin,sSb c b,sSb a c,sSb b a];simp only [b];ring
     have hPk0:=hzero (R.P k);rw [hP_prev,hP_curr,hon] at hPk0;have hO0:=hzero O;have h1 : sin g1*dot (R.uvec (R.prv k)) O<=sin g1*R.h (R.prv k) :=
       mlL (lL (hO (R.prv k))) hs1
     have h2 : sin g2*dot (R.uvec k) O<=sin g2*R.h k :=
       mlL (lL (hO k)) hs2
     have h3 : sin (R.θ k)*dot (R.uvec m) O < sin (R.θ k)*R.h m :=
       mul_lt_mul_of_pos_left (hO m) hsθ
     linarith
lemma L96 {C : SP} {P : Fin 3 -> SP} (R : PolyRep C)
   (hC_comp : IsC C) (hC_conv : Cvx ℝ C)
   {c' : ℝ} (hc' : 0 < c') (hC_vol : vol C=oR c')
   (hP_sub : ∀ k : Fin R.N,P (R.col k) ⊆ {x : P2 | dot (R.uvec k) x<=R.h k})
   (hall3 : ∀ c : Fin 3,∃ k : Fin R.N,R.col k=c)
   (hno_adj : ∀ k : Fin R.N,R.col (R.prv k) ≠ R.col k)
   {a11 a12 a21 a22 : ℝ} (hdet : a11*a22 - a12*a21=1) :
   let T:=L3 a11 a12 a21 a22
   ∃ (R' : PolyRep (T '' C)) (π : Fin R'.N ≃ Fin R.N),
     (∀ k : Fin R'.N,(T '' P (R'.col k)) ⊆ {y : P2 | dot (R'.uvec k) y<=R'.h k}) /\
     (∀ c : Fin 3,∃ k : Fin R'.N,R'.col k=c) /\
     (∀ k : Fin R'.N,R'.col (R'.prv k) ≠ R'.col k) /\
     (∀ k : Fin R'.N,L1 (R'.v k)=L1 (T (R.v (π k)))):=by
 intro T
 have hN:=R.hN;let Tinv:=L3 a22 (-a12) (-a21) a11;have hT_left : ∀ x : P2,Tinv (T x)=x:=fun x => by
   ext <;> simp only [T,Tinv,L3,LinearMap.coe_mk,AddHom.coe_mk]
   . linear_combination x.1*hdet
   . linear_combination x.2*hdet
 have hT_right : ∀ y : P2,T (Tinv y)=y:=fun y => by
   ext <;> simp only [T,Tinv,L3,LinearMap.coe_mk,AddHom.coe_mk]
   . linear_combination y.1*hdet
   . linear_combination y.2*hdet
 have hT_cross : ∀ u v : P2,L0 (T u) (T v)=L0 u v:=fun u v => by
   simp only [T,L3,LinearMap.coe_mk,AddHom.coe_mk,L0];linear_combination (u.1*v.2 - u.2*v.1)*hdet
 have hT_cont : Cnt T:=by unfold T L3;fun_prop
 have hC'_comp : IsC (T '' C):=hC_comp.image hT_cont;have hC'_conv : Cvx ℝ (T '' C):=hC_conv.linear_image T;have hC'_vol : vol (T '' C)=oR c':=by
   rw [L6 a11 a12 a21 a22 hdet,hC_vol]
 set w : Fin R.N -> P2:=fun k => T (R.v k)
 set n' : Fin R.N -> P2:=fun k => ((w k).2,-(w k).1)
 set h' : Fin R.N -> ℝ:=fun k => dot (n' k) (T (R.P k))
 have hdot_cross : ∀ k : Fin R.N,∀ y : P2,
     h' k - dot (n' k) y=L0 (w k) (y - T (R.P k)):=fun k y => by
   simp only [h',n',dot,L0,fS,sdS];ring
 have hhp_iff : ∀ k : Fin R.N,∀ y : P2,
     dot (n' k) y<=h' k ↔ dot (R.uvec k) (Tinv y)<=R.h k:=by
   intro k y
   rw [<- sub_nonneg,hdot_cross k y,<- R.side_iff k (Tinv y)];have h1 : y - T (R.P k)=T (Tinv y - R.P k):=by rw [map_sub,hT_right y]
   rw [h1,hT_cross]
 have hline_cross : ∀ k : Fin R.N,∀ y : P2,
     dot (n' k) y=h' k ↔ dot (R.uvec k) (Tinv y)=R.h k:=by
   intro k y
   have h1 : h' k - dot (n' k) y=R.ℓ k*(R.h k - dot (R.uvec k) (Tinv y)):=by
     rw [hdot_cross k y,<- R.cross_v_sub_eq k (Tinv y)];have h2 : y - T (R.P k)=T (Tinv y - R.P k):=by rw [map_sub,hT_right y]
     rw [h2,hT_cross]
   constructor <;> intro heq
   . have : R.ℓ k*(R.h k - dot (R.uvec k) (Tinv y))=0:=by linarith
     have:=(mul_eq_zero.mp this).resolve_left (nG (R.hℓ_pos k));linarith
   . have : h' k - dot (n' k) y=0:=by rw [h1,heq,sub_self,mul_zero]
     linarith
 let L_T : List TaggedHP:=(List.finRange R.N).map (fun k => ⟨n' k,h' k,R.col k⟩)
 have hC'_eq : T '' C = ⋂ H ∈ L_T,L72 H:=by
   ext y;simp only [mem_image,mem_iInter,L_T,List.mem_map,List.mem_finRange,true_and,
     forall_exists_index,forall_apply_eq_imp_iff,L72,mOp]
   constructor
   . rintro ⟨x,hxC,rfl⟩ k
     rw [hhp_iff k (T x),hT_left x];exact (R.mem_C_iff x).mp hxC k
   . intro hy
     exact ⟨Tinv y,(R.mem_C_iff (Tinv y)).mpr fun k => (hhp_iff k y).mp (hy k),hT_right y⟩
 obtain ⟨R',hR'_mem⟩:=L77 hC'_eq hC'_comp hC'_conv hc' hC'_vol
 have hπ0_ex : ∀ k : Fin R'.N,∃ m : Fin R.N,R.col m=R'.col k /\
     {y : P2 | dot (n' m) y<=h' m} = {y : P2 | dot (R'.uvec k) y<=R'.h k} := by
   intro k
   obtain ⟨H,hHL,hcol,hhp⟩:=hR'_mem k
   simp only [L_T,List.mem_map,List.mem_finRange,true_and] at hHL
   obtain ⟨m,rfl⟩:=hHL
   exact ⟨m,hcol,hhp⟩
 choose π0 hπ0_col hπ0_hp using hπ0_ex
 have hnorm_w_pos : ∀ m : Fin R.N,0 < L1 (w m):=by
   intro m;by_contra hle;push Not at hle
   have hw0 : w m=(0,0):=by
     have : (w m).1 ^ 2+(w m).2 ^ 2<=0:=hle
     ext <;> nlinarith [sQ (w m).1,sQ (w m).2]
   have hv0 : R.v m=(0,0):=by
     have h1:=hT_left (R.v m);have hw0' : T (R.v m)=(0,0):=hw0;rw [hw0'] at h1;have hz : Tinv (0,0)=(0,0):=map_zero Tinv;rw [hz] at h1;exact h1.symm
   have:=R.normSq_v_pos m;rw [hv0] at this;simp [L1] at this
 have hsmul : ∀ k : Fin R'.N,
     n' (π0 k)=sqrt (L1 (w (π0 k))) • R'.uvec k /\
     h' (π0 k)=sqrt (L1 (w (π0 k)))*R'.h k:=by
   intro k
   have hn_eq : L1 (n' (π0 k))=L1 (w (π0 k)):=by simp only [n',L1];ring
   have hu_one : L1 (R'.uvec k)=1:=by simp only [PolyRep.uvec,L1,c2s2]
   have:=L93 hu_one (by rw [hn_eq];exact hnorm_w_pos (π0 k)) (hπ0_hp k);rwa [hn_eq] at this
 have hw_eq : ∀ k : Fin R'.N,w (π0 k)=sqrt (L1 (w (π0 k))) • R'.edir k:=by
   intro k
   have h1:=(hsmul k).1;have hx:=congr_arg Prod.fst h1;have hy:=congr_arg Prod.snd h1;simp only [n',PolyRep.uvec,smF,smS,sEm] at hx hy
   ext <;> simp only [PolyRep.edir,smF,smS,sEm] <;> linarith
 have hmatch : ∀ k : Fin R'.N,
     R'.ℓ k=sqrt (L1 (w (π0 k))) /\ R'.P k=T (R.P (π0 k)) /\
     R'.P (R'.nxt k)=T (R.P (R.nxt (π0 k))):=by
   intro k
   set s:=sqrt (L1 (w (π0 k)));have hs_pos : 0 < s:=sQp.mpr (hnorm_w_pos (π0 k));have hon_iff : ∀ y : P2,dot (R'.uvec k) y=R'.h k ↔ dot (R.uvec (π0 k)) (Tinv y)=R.h (π0 k):=by
     intro y;rw [<- hline_cross (π0 k) y]
     have h1:=(hsmul k).1;have h2:=(hsmul k).2;have hdot : dot (n' (π0 k)) y=s*dot (R'.uvec k) y:=by
      rw [h1];simp only [dot,smF,smS,sEm];ring
     rw [hdot,h2];exact (mul_right_inj' (nG hs_pos)).symm
   have hP1_in : T (R.P (π0 k)) ∈ T '' C:=⟨R.P (π0 k),R.hP_in _,rfl⟩;have hP2_in : T (R.P (R.nxt (π0 k))) ∈ T '' C:=⟨R.P (R.nxt (π0 k)),R.hP_in _,rfl⟩;have hP1_on : dot (R'.uvec k) (T (R.P (π0 k)))=R'.h k:=by
     rw [hon_iff,hT_left];exact R.hP_on_curr (π0 k)
   have hP2_on : dot (R'.uvec k) (T (R.P (R.nxt (π0 k))))=R'.h k:=by
     rw [hon_iff,hT_left];have h1:=R.hP_on_prev (R.nxt (π0 k));have h2:=R.prv_nxt (π0 k);change dot (R.uvec (R.prv (R.nxt (π0 k)))) (R.P (R.nxt (π0 k)))=R.h (R.prv (R.nxt (π0 k))) at h1;rwa [h2] at h1
   obtain ⟨t1,ht1a,ht1b,ht1_eq⟩:=L94 R' k hP1_in hP1_on
   obtain ⟨t2,ht2a,ht2b,ht2_eq⟩:=L94 R' k hP2_in hP2_on
   have hdiff_s : (t2 - t1) • R'.edir k=s • R'.edir k:=by
     calc
      (t2 - t1) • R'.edir k=(R'.P k+t2 • R'.edir k) - (R'.P k+t1 • R'.edir k):=by
        ext <;> simp only [fS,sdS,fA,sdA,
         smF,smS,sEm] <;> ring
      _ = T (R.P (R.nxt (π0 k))) - T (R.P (π0 k)):=by rw [<- ht1_eq,<- ht2_eq]
      _ = w (π0 k):=by simp only [w,PolyRep.v,map_sub]
      _ = s • R'.edir k:=hw_eq k
   have ht21 : t2 - t1=s:=by
     have hdot_e : dot (R'.edir k) (R'.edir k)=1:=by
      simp only [PolyRep.edir,dot];linarith [s2c2 (R'.ψ k)]
     have h1 : dot (R'.edir k) ((t2 - t1) • R'.edir k)=dot (R'.edir k) (s • R'.edir k) :=
      congr_arg (dot (R'.edir k)) hdiff_s
     simp only [dot,smF,smS,sEm] at h1 hdot_e;linear_combination h1 - (t2 - t1 - s)*hdot_e
   have hQ1_in : Tinv (R'.P k) ∈ C:=by
     obtain ⟨x,hxC,hx⟩:=R'.hP_in k;rw [<- hx,hT_left];exact hxC
   have hQ2_in : Tinv (R'.P (R'.nxt k)) ∈ C:=by
     obtain ⟨x,hxC,hx⟩:=R'.hP_in (R'.nxt k);rw [<- hx,hT_left];exact hxC
   have hQ1_on : dot (R.uvec (π0 k)) (Tinv (R'.P k))=R.h (π0 k) :=
     (hon_iff (R'.P k)).mp (R'.hP_on_curr k)
   have hQ2_on : dot (R.uvec (π0 k)) (Tinv (R'.P (R'.nxt k)))=R.h (π0 k):=by
     rw [<- hon_iff];have h1:=R'.hP_on_prev (R'.nxt k);change dot (R'.uvec (R'.prv (R'.nxt k))) (R'.P (R'.nxt k))=R'.h (R'.prv (R'.nxt k)) at h1;rwa [R'.prv_nxt k] at h1
   obtain ⟨u1,hu1a,hu1b,hu1_eq⟩:=L94 R (π0 k) hQ1_in hQ1_on
   obtain ⟨u2,hu2a,hu2b,hu2_eq⟩:=L94 R (π0 k) hQ2_in hQ2_on
   have hdiff_u : (u2 - u1) • R.edir (π0 k)=(R'.ℓ k / s*R.ℓ (π0 k)) • R.edir (π0 k):=by
     calc
      (u2 - u1) • R.edir (π0 k)=Tinv (R'.P (R'.nxt k)) - Tinv (R'.P k):=by
        rw [hu1_eq,hu2_eq];ext <;> simp only [fS,sdS,fA,
         sdA,smF,smS,sEm] <;> ring
      _ = Tinv (R'.v k):=by rw [<- map_sub];rfl
      _ = Tinv ((R'.ℓ k / s) • w (π0 k)):=by
        rw [R'.v_eq_smul k,hw_eq k,smul_smul,div_mul_cancel₀ _ (nG hs_pos)]
      _ = (R'.ℓ k / s) • R.v (π0 k):=by rw [map_smul,hT_left]
      _ = (R'.ℓ k / s*R.ℓ (π0 k)) • R.edir (π0 k):=by rw [R.v_eq_smul,smul_smul]
   have hu21 : u2 - u1=R'.ℓ k / s*R.ℓ (π0 k):=by
     have hdot_e : dot (R.edir (π0 k)) (R.edir (π0 k))=1:=by
      simp only [PolyRep.edir,dot];linarith [s2c2 (R.ψ (π0 k))]
     have h1:=congr_arg (dot (R.edir (π0 k))) hdiff_u;simp only [dot,smF,smS,sEm] at h1 hdot_e;linear_combination h1 - (u2 - u1 - R'.ℓ k / s*R.ℓ (π0 k))*hdot_e
   have hℓ_le : R'.ℓ k<=s:=by
     have h1 : R'.ℓ k / s*R.ℓ (π0 k)<=R.ℓ (π0 k):=by linarith
     have h2 : R'.ℓ k / s<=1:=by nlinarith [R.hℓ_pos (π0 k)]
     exact (div_le_one hs_pos).mp h2
   have hℓ_eq : R'.ℓ k=s:=le_antisymm hℓ_le (by linarith);have ht10 : t1=0:=by linarith
   have ht2ℓ : t2=R'.ℓ k:=by linarith
   have hP1 : R'.P k=T (R.P (π0 k)):=by rw [ht1_eq,ht10,zero_smul,add_zero]
   have hP2 : R'.P (R'.nxt k)=T (R.P (R.nxt (π0 k))):=by
     rw [ht2_eq,ht2ℓ];have hv:=R'.v_eq_smul k;simp only [PolyRep.v] at hv
     ext <;> have h1':=congr_arg Prod.fst hv <;> have h2':=congr_arg Prod.snd hv <;>
      simp only [fS,sdS,fA,sdA,
       smF,smS,sEm] at h1' h2' ⊢ <;> linarith
   exact ⟨hℓ_eq,hP1,hP2⟩
 have hO_ex : ∃ O : P2,∀ j : Fin R.N,dot (R.uvec j) O < R.h j:=by
   obtain ⟨O,hO_int⟩:=L19 hC_conv
     (by rw [hC_vol];exact oRp.mpr hc')
   refine ⟨O,fun j => ?_⟩
   obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior O hO_int
   have hpt : O+(ε / 2) • R.uvec j ∈ C:=by
     apply interior_subset (hball _)
     rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,aOp (by linarith)];have hnu : ‖R.uvec j‖ <= 1:=by
      rw [Prod.norm_def];exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
     nlinarith
   have h1:=(R.mem_C_iff _).mp hpt j;have hdu : dot (R.uvec j) (R.uvec j)=1:=by simp only [PolyRep.uvec,dot,<- sq,c2s2]
   have hlin : dot (R.uvec j) (O+(ε / 2) • R.uvec j)=dot (R.uvec j) O+(ε / 2)*dot (R.uvec j) (R.uvec j):=by
     simp only [dot,fA,sdA,smF,smS,sEm];ring
   rw [hlin,hdu] at h1;linarith
 have hR_P_inj : Function.Injective R.P:=by
   intro m₁ m₂ heq
   by_contra hne
   have h1 : dot (R.uvec m₂) (R.P m₁)=R.h m₂:=by rw [heq];exact R.hP_on_curr m₂
   have h2 : dot (R.uvec (R.prv m₂)) (R.P m₁)=R.h (R.prv m₂):=by rw [heq];exact R.hP_on_prev m₂
   rcases L95 R hO_ex h1 with h | h
   . exact hne h.symm
   . rcases L95 R hO_ex h2 with h' | h'
     .
      have hPm : R.P (R.nxt m₂)=R.P m₂:=by conv_lhs => rw [h,R.nxt_prv];exact heq
      have hv0 : R.v m₂=(0,0):=by ext <;> simp [PolyRep.v,hPm]
      have:=R.normSq_v_pos m₂;rw [hv0] at this;simp [L1] at this
     .
      have:=congr_arg R.nxt h';rw [R.nxt_prv,R.nxt_prv] at this;exact hne this.symm
 have hπ0_nxt : ∀ k : Fin R'.N,π0 (R'.nxt k)=R.nxt (π0 k):=by
   intro k
   apply hR_P_inj
   have h1:=(hmatch k).2.2;have h2:=(hmatch (R'.nxt k)).2.1;have hT : T (R.P (π0 (R'.nxt k)))=T (R.P (R.nxt (π0 k))):=h2.symm.trans h1;have:=congr_arg Tinv hT;rwa [hT_left,hT_left] at this
 have hπ0_inj : Function.Injective π0:=by
   intro k₁ k₂ heq
   have h1 : R'.P k₁=R'.P k₂:=by rw [(hmatch k₁).2.1,(hmatch k₂).2.1,heq]
   have hhp : {y : P2 | dot (R'.uvec k₁) y<=R'.h k₁} = {y : P2 | dot (R'.uvec k₂) y<=R'.h k₂} := by
     rw [<- hπ0_hp k₁,<- hπ0_hp k₂,heq]
   have hu1 : L1 (R'.uvec k₁)=1:=by simp only [PolyRep.uvec,L1,c2s2]
   have hu2 : L1 (R'.uvec k₂)=1:=by simp only [PolyRep.uvec,L1,c2s2]
   have hs:=(L93 hu2 (by rw [hu1];norm_num) hhp).1;rw [hu1,sqrt_one,one_smul] at hs;have hcs:=Prod.mk.inj hs;exact R'.hψ_strict.injective (L70 (R'.hψ_mem k₁) (R'.hψ_mem k₂) hcs.1 hcs.2)
 have hπ0_surj : Function.Surjective π0:=by
   intro m
   let k0 : Fin R'.N:=⟨0,by have:=R'.hN;omega⟩;set d : ℕ:=(m.val+R.N - (π0 k0).val) % R.N;have hiter : ∀ t : ℕ,(π0 (R'.nxt^[t] k0)).val=((π0 k0).val+t) % R.N:=by
     intro t
     induction t with
     | zero => simp [mLt (π0 k0).isLt]
     | succ t ih =>
      rw [Function.iterate_succ_apply',hπ0_nxt];simp only [PolyRep.nxt,ih];rw [Nat.add_mod (((π0 k0).val+t) % R.N) 1,Nat.mod_mod,<- Nat.add_mod,add_assoc]
   refine ⟨R'.nxt^[d] k0,Fin.ext ?_⟩
   rw [hiter d];simp only [d];have hm:=m.isLt;have h0:=(π0 k0).isLt
   by_cases hle : (π0 k0).val<=m.val
   . have hmod : (m.val+R.N - (π0 k0).val) % R.N=m.val - (π0 k0).val:=by
      rw [show m.val+R.N - (π0 k0).val=R.N+(m.val - (π0 k0).val) by omega,aMl];exact mLt (by omega)
     rw [hmod,show (π0 k0).val+(m.val - (π0 k0).val)=m.val by omega,mLt hm]
   . have hmod : (m.val+R.N - (π0 k0).val) % R.N=m.val+R.N - (π0 k0).val:=mLt (by omega)
     rw [hmod,show (π0 k0).val+(m.val+R.N - (π0 k0).val)=R.N+m.val by omega,
      aMl,mLt hm]
 let π : Fin R'.N ≃ Fin R.N:=Equiv.ofBijective π0 ⟨hπ0_inj,hπ0_surj⟩
 refine ⟨R',π,?_,?_,?_,?_⟩
 . rintro k y ⟨x,hxP,rfl⟩
   change dot (R'.uvec k) (T x)<=R'.h k;have h1:=Set.ext_iff.mp (hπ0_hp k) (T x);simp only [mOp] at h1;rw [<- h1,hhp_iff (π0 k) (T x),hT_left x];have hsub:=hP_sub (π0 k);rw [hπ0_col k] at hsub;exact hsub hxP
 . intro c
   obtain ⟨m,hm⟩:=hall3 c
   obtain ⟨k,rfl⟩:=hπ0_surj m
   exact ⟨k,by rw [<- hπ0_col k,hm]⟩
 . intro k
   have hp : π0 (R'.prv k)=R.prv (π0 k):=by
     have h1:=hπ0_nxt (R'.prv k);rw [R'.nxt_prv] at h1;have h2:=congr_arg R.prv h1;rw [R.prv_nxt] at h2;exact h2.symm
   rw [<- hπ0_col (R'.prv k),<- hπ0_col k,hp];exact hno_adj (π0 k)
 . intro k
   rw [R'.normSq_v k,(hmatch k).1,sqS (lL (hnorm_w_pos (π0 k)))];rfl
lemma edge_miracle_apply {C' : SP} {P' : Fin 3 -> SP} (R' : PolyRep C')
  {c' : ℝ} (hc' : 0 < c') (hC'_vol : vol C'=oR c')
  (hP'_sub : ∀ k : Fin R'.N,P' (R'.col k) ⊆ {y : P2 | dot (R'.uvec k) y<=R'.h k})
  (hno_adj : ∀ k : Fin R'.N,R'.col (R'.prv k) ≠ R'.col k)
  {k : Fin R'.N} {α β M₁ M₂ : ℝ}
  (hα0 : 0<=α) (hαφ : α<=R'.θ k)
  (hβ0 : 0<=β) (hβφ : β<=R'.θ (R'.nxt k))
  (hsum : α+β < PI)
  (hM1_nn : 0<=M₁) (hM2_nn : 0<=M₂)
  (hM1_end : (R'.θ k - α=0 \/ α=0) -> M₁=0)
  (hM2_end : (β=0 \/ R'.θ (R'.nxt k) - β=0) -> M₂=0)
  (hsupp1 : ∀ y ∈ L82 P' (R'.col k),
    dot (cos (R'.ψ k - α),sin (R'.ψ k - α)) y <=
     dot (cos (R'.ψ k - α),sin (R'.ψ k - α)) (R'.P k)+M₁)
  (hsupp2 : ∀ y ∈ L82 P' (R'.col k),
    dot (cos (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β)),
       sin (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β))) y <=
     dot (cos (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β)),
        sin (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β))) (R'.P (R'.nxt k))+M₂)
  {t₁ t₂ : ℝ} (ht1_nn : 0<=t₁) (ht2_nn : 0<=t₂)
  (ht1_ge : 0 < α -> 0 < R'.θ k - α →
    M₁ ^ 2*sin (R'.θ k) / (2*sin α*sin (R'.θ k - α))<=t₁)
  (ht2_ge : 0 < β -> 0 < R'.θ (R'.nxt k) - β →
    M₂ ^ 2*sin (R'.θ (R'.nxt k)) / (2*sin (R'.θ (R'.nxt k) - β)*sin β)<=t₂) :
  let qtilde : ℝ:=(R'.ℓ k) ^ 2*sin α*sin β / (2*sin (α+β))
  vol (L82 P' (R'.col k) ∩ {y : P2 | R'.h k < dot (R'.uvec k) y}) <=
    oR (qtilde +
     2*sqrt (qtilde*(1+qtilde / c')*(t₁+t₂)) +
     (qtilde / c')*(t₁+t₂)):=by
 intro qtilde
 set ℓ:=R'.ℓ k;set φ₁:=R'.θ k;set φ₂:=R'.θ (R'.nxt k);set ψk:=R'.ψ k;set Pk:=R'.P k;set Φ : (P2) -> (P2):=fun p =>
  ((-sin ψk)*p.1+(-cos ψk)*p.2+Pk.1,
   (cos ψk)*p.1+(-sin ψk)*p.2+Pk.2)
 set Φinv : (P2) -> (P2):=fun y =>
  (dot (R'.edir k) (y - Pk),-dot (R'.uvec k) (y - Pk))
 have hΦ_vol : ∀ S : SP,vol (Φ '' S)=vol S:=fun S => by
  have hdet : (-sin ψk)*(-sin ψk) - (-cos ψk)*(cos ψk)=1:=by
    have:=s2c2 ψk;linear_combination this
  rw [L9,hdet,abs_one,ofReal_one,one_mul]
 have hΦ_right : ∀ y : P2,Φ (Φinv y)=y:=fun y => by
  have hsc:=s2c2 ψk
  ext <;> simp only [Φ,Φinv,PolyRep.edir,PolyRep.uvec,dot,fS,sdS]
  . linear_combination (y.1 - Pk.1)*hsc
  . linear_combination (y.2 - Pk.2)*hsc
 have hΦ_left : ∀ p : P2,Φinv (Φ p)=p:=fun p => by
  have hsc:=s2c2 ψk
  ext <;> simp only [Φ,Φinv,PolyRep.edir,PolyRep.uvec,dot,fS,sdS]
  . linear_combination p.1*hsc
  . linear_combination p.2*hsc
 have hdot_rot : ∀ (γ : ℝ) (p : P2),
    dot (cos (ψk - γ),sin (ψk - γ)) (Φ p) -
     dot (cos (ψk - γ),sin (ψk - γ)) Pk =
    -(p.1*sin γ+p.2*cos γ):=fun γ p => by
  simp only [Φ,dot,cSb,sSb];have hsc:=s2c2 ψk;linear_combination -(p.1*sin γ+p.2*cos γ)*hsc
 have hdot_rot_plus : ∀ (γ : ℝ) (p : P2),
    dot (cos (ψk+γ),sin (ψk+γ)) (Φ p) -
     dot (cos (ψk+γ),sin (ψk+γ)) (R'.P (R'.nxt k)) =
    -((ℓ - p.1)*sin γ+p.2*cos γ):=by
  intro γ p
  have hPnxt : R'.P (R'.nxt k)=Φ (ℓ,0):=by
    have hv:=R'.v_eq_smul k;simp only [PolyRep.v] at hv
    ext <;> have h1':=congr_arg Prod.fst hv <;> have h2':=congr_arg Prod.snd hv <;>
     simp only [Φ,PolyRep.edir,fS,sdS,smF,smS,
      sEm,mul_zero,add_zero] at h1' h2' ⊢ <;> linarith
  rw [hPnxt];simp only [Φ,dot,cos_add,sin_add];have hsc:=s2c2 ψk;linear_combination -((ℓ - p.1)*sin γ+p.2*cos γ)*hsc
 have hu_prv : R'.uvec (R'.prv k)=(cos (ψk - φ₁),sin (ψk - φ₁)):=by
  simp only [PolyRep.uvec,ψk,φ₁,PolyRep.θ]
  split_ifs
  . have : R'.ψ k - (R'.ψ k+2*PI - R'.ψ (R'.prv k))=R'.ψ (R'.prv k) - 2*PI:=by ring
    rw [this,cos_sub_two_pi,sin_sub_two_pi]
  . have : R'.ψ k - (R'.ψ k - R'.ψ (R'.prv k))=R'.ψ (R'.prv k):=by ring
    rw [this]
 have hu_nxt : R'.uvec (R'.nxt k)=(cos (ψk+φ₂),sin (ψk+φ₂)):=by
  have hpn:=R'.prv_nxt k;simp only [PolyRep.uvec,ψk,φ₂,PolyRep.θ,hpn]
  split_ifs
  . have : R'.ψ k+(R'.ψ (R'.nxt k)+2*PI - R'.ψ k)=R'.ψ (R'.nxt k)+2*PI:=by ring
    rw [this,c2p,s2p]
  . have : R'.ψ k+(R'.ψ (R'.nxt k) - R'.ψ k)=R'.ψ (R'.nxt k):=by ring
    rw [this]
 have hω2_eq : (cos (R'.ψ (R'.nxt k) - (φ₂ - β)),sin (R'.ψ (R'.nxt k) - (φ₂ - β))) =
    (cos (ψk+β),sin (ψk+β)):=by
  have hpn:=R'.prv_nxt k;simp only [ψk,φ₂,PolyRep.θ,hpn]
  split_ifs
  . have : R'.ψ (R'.nxt k) - (R'.ψ (R'.nxt k)+2*PI - R'.ψ k - β)=(R'.ψ k+β) - 2*PI:=by ring
    rw [this,cos_sub_two_pi,sin_sub_two_pi]
  . have : R'.ψ (R'.nxt k) - (R'.ψ (R'.nxt k) - R'.ψ k - β)=R'.ψ k+β:=by ring
    rw [this]
 set r₁ : ℝ:=if 0 < α then M₁ / sin α else 0;set r₂ : ℝ:=if 0 < β then M₂ / sin β else 0;have hr1_nn : 0<=r₁:=by
  simp only [r₁];split_ifs with h
  . exact dN hM1_nn (lL (sP h (lt_of_le_of_lt hαφ (R'.θ_lt_pi k))))
  . exact le_rfl
 have hr2_nn : 0<=r₂:=by
  simp only [r₂];split_ifs with h
  . exact dN hM2_nn (lL (sP h (lt_of_le_of_lt hβφ (R'.θ_lt_pi (R'.nxt k)))))
  . exact le_rfl
 have hr1_sin : r₁*sin α=M₁:=by
  simp only [r₁];split_ifs with h
  . exact div_mul_cancel₀ _ (nG (sP h (lt_of_le_of_lt hαφ (R'.θ_lt_pi k))))
  . have h0 : α=0:=le_antisymm (not_lt.mp h) hα0
    rw [h0,sin_zero,mul_zero,hM1_end (Or.inr h0)]
 have hr2_sin : r₂*sin β=M₂:=by
  simp only [r₂];split_ifs with h
  . exact div_mul_cancel₀ _ (nG (sP h (lt_of_le_of_lt hβφ (R'.θ_lt_pi (R'.nxt k)))))
  . have h0 : β=0:=le_antisymm (not_lt.mp h) hβ0
    rw [h0,sin_zero,mul_zero,hM2_end (Or.inl h0)]
 set C'_loc:=Φinv '' C';have hC'_img : Φ '' C'_loc=C':=by
  ext y;simp only [C'_loc,mem_image]
  constructor
  . rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩;rwa [hΦ_right]
  . intro hy;exact ⟨Φinv y,⟨y,hy,rfl⟩,hΦ_right y⟩
 have hC'_loc_vol : vol C'_loc=oR c':=by
  rw [<- hΦ_vol C'_loc,hC'_img,hC'_vol]
 have hC'_loc_sub : C'_loc ⊆ {p : P2 | 0<=p.2 /\
    0<=p.1*sin φ₁+p.2*cos φ₁ /\
    0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂} := by
  rintro p ⟨y,hyC,rfl⟩
  have hy_all:=(R'.mem_C_iff y).mp hyC;have hp_eq : Φ (Φinv y)=y:=hΦ_right y
  refine ⟨?_,?_,?_⟩
  . have h1:=hy_all k
    have hP:=R'.hP_on_curr k;simp only [Φinv,PolyRep.uvec,dot,fS,sdS,Pk] at hP ⊢;simp only [PolyRep.uvec,dot] at h1;linarith
  . have h1:=hy_all (R'.prv k)
    have hP : dot (R'.uvec (R'.prv k)) Pk=R'.h (R'.prv k):=R'.hP_on_prev k;have hr:=hdot_rot φ₁ (Φinv y);rw [hp_eq,<- hu_prv,hP] at hr;linarith
  . have h1:=hy_all (R'.nxt k)
    have hP : dot (R'.uvec (R'.nxt k)) (R'.P (R'.nxt k))=R'.h (R'.nxt k):=R'.hP_on_curr (R'.nxt k);have hr:=hdot_rot_plus φ₂ (Φinv y);rw [hp_eq,<- hu_nxt,hP] at hr;linarith
 set Q_orig:=L82 P' (R'.col k) ∩ {y : P2 | R'.h k < dot (R'.uvec k) y};set Q_miracle : SP:={p : P2 | p.2<=0 /\
    0<=p.1*sin φ₁+p.2*cos φ₁ /\
    0<=(ℓ - p.1)*sin φ₂+p.2*cos φ₂ /\
    0<=(p.1+r₁)*sin α+p.2*cos α /\
    0<=(ℓ+r₂ - p.1)*sin β+p.2*cos β}
 have hQ_sub : Φinv '' Q_orig ⊆ Q_miracle:=by
  rintro p ⟨y,⟨hyB,hy_gt⟩,rfl⟩
  have hp_eq : Φ (Φinv y)=y:=hΦ_right y
  refine ⟨?_,?_,?_,?_,?_⟩
  . have hP:=R'.hP_on_curr k
    simp only [Φinv,PolyRep.uvec,dot,fS,sdS,Pk] at hP ⊢;simp only [PolyRep.uvec,dot,mOp] at hy_gt;linarith
  . have h1 : dot (R'.uvec (R'.prv k)) y<=R'.h (R'.prv k) :=
     hP'_sub (R'.prv k) (L87 (Ne.symm (hno_adj k)) hyB)
    have hP : dot (R'.uvec (R'.prv k)) Pk=R'.h (R'.prv k):=R'.hP_on_prev k;have hr:=hdot_rot φ₁ (Φinv y);rw [hp_eq,<- hu_prv,hP] at hr;linarith
  . have hne_nxt : R'.col k ≠ R'.col (R'.nxt k):=by
     have:=hno_adj (R'.nxt k);rwa [R'.prv_nxt k] at this
    have h1 : dot (R'.uvec (R'.nxt k)) y<=R'.h (R'.nxt k) :=
     hP'_sub (R'.nxt k) (L87 hne_nxt hyB)
    have hP : dot (R'.uvec (R'.nxt k)) (R'.P (R'.nxt k))=R'.h (R'.nxt k):=R'.hP_on_curr (R'.nxt k);have hr:=hdot_rot_plus φ₂ (Φinv y);rw [hp_eq,<- hu_nxt,hP] at hr;linarith
  . have h1:=hsupp1 y hyB
    have hr:=hdot_rot α (Φinv y);rw [hp_eq] at hr;linarith [hr1_sin]
  . have h1:=hsupp2 y hyB
    rw [hω2_eq] at h1;have hr:=hdot_rot_plus β (Φinv y);rw [hp_eq] at hr;linarith [hr2_sin]
 have hQ_img : Φ '' (Φinv '' Q_orig)=Q_orig:=by
  ext y;simp only [mem_image]
  constructor
  . rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩;rwa [hΦ_right]
  . intro hy;exact ⟨Φinv y,⟨y,hy,rfl⟩,hΦ_right y⟩
 have hvol_Q : vol Q_orig<=vol Q_miracle:=by
  rw [<- hQ_img,hΦ_vol];exact mM hQ_sub
 have ht1_ge' : α < φ₁ -> 0 < α -> r₁ ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α))<=t₁:=by
  intro hlt hpos
  have hsα : 0 < sin α:=sP hpos (lt_of_le_of_lt hαφ (R'.θ_lt_pi k));have hcalc : r₁ ^ 2*sin α*sin φ₁ / (2*sin (φ₁ - α)) =
     M₁ ^ 2*sin φ₁ / (2*sin α*sin (φ₁ - α)):=by
    simp only [r₁,hpos,↓reduceIte];field_simp [nG hsα]
  rw [hcalc];exact ht1_ge hpos (by linarith)
 have ht2_ge' : β < φ₂ -> 0 < β -> r₂ ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β))<=t₂:=by
  intro hlt hpos
  have hsβ : 0 < sin β:=sP hpos (lt_of_le_of_lt hβφ (R'.θ_lt_pi (R'.nxt k)));have hcalc : r₂ ^ 2*sin β*sin φ₂ / (2*sin (φ₂ - β)) =
     M₂ ^ 2*sin φ₂ / (2*sin (φ₂ - β)*sin β):=by
    simp only [r₂,hpos,↓reduceIte];field_simp [nG hsβ]
  rw [hcalc];exact ht2_ge hpos (by linarith)
 exact lT hvol_Q (miracle_edge_lemma (R'.hℓ_pos k) hc' (R'.θ_pos k) (R'.θ_lt_pi k)
  (R'.θ_pos (R'.nxt k)) (R'.θ_lt_pi (R'.nxt k)) hα0 hαφ hβ0 hβφ hsum hr1_nn hr2_nn ht1_nn ht2_nn
  ht1_ge' ht2_ge' hC'_loc_vol hC'_loc_sub)
lemma L97 {ι : Type*} (I : Finset ι) {q s : ι -> ℝ} {c' S : ℝ}
  (hc' : 0 < c') (hS : 0<=S)
  (hq : ∀ k ∈ I,0<=q k) (hs : ∀ k ∈ I,0<=s k)
  (hsum_q : ∑ k ∈ I,q k<=c') (hsum_s : ∑ k ∈ I,s k<=S) :
  c' + ∑ k ∈ I,(q k+2*sqrt (q k*(1+q k / c')*s k)+(q k / c')*s k) <=
   (sqrt (2*c')+sqrt S) ^ 2:=by
 have hcs : ∑ k ∈ I,sqrt (q k*(1+q k / c')*s k) <=
   sqrt (∑ k ∈ I,q k*(1+q k / c'))*sqrt (∑ k ∈ I,s k):=by
  have h1 : ∀ k ∈ I,sqrt (q k*(1+q k / c')*s k) =
    sqrt (q k*(1+q k / c'))*sqrt (s k):=fun k hk => by
   have hnn : 0<=q k*(1+q k / c'):=mN (hq k hk) (by have:=hq k hk;positivity);exact sqrt_mul hnn (s k)
  rw [fsCg rfl h1];have hsq_le : (∑ k ∈ I,sqrt (q k*(1+q k / c'))*sqrt (s k)) ^ 2 <=
    (∑ k ∈ I,(sqrt (q k*(1+q k / c'))) ^ 2)*(∑ k ∈ I,(sqrt (s k)) ^ 2) :=
   Finset.sum_mul_sq_le_sq_mul_sq I _ _
  have hsq1 : ∑ k ∈ I,(sqrt (q k*(1+q k / c'))) ^ 2 = ∑ k ∈ I,q k*(1+q k / c') :=
   fsCg rfl fun k hk => sqS (mN (hq k hk) (by have:=hq k hk;positivity))
  have hsq2 : ∑ k ∈ I,(sqrt (s k)) ^ 2 = ∑ k ∈ I,s k :=
   fsCg rfl fun k hk => sqS (hs k hk)
  rw [hsq1,hsq2] at hsq_le;have hnnL : 0 <= ∑ k ∈ I,sqrt (q k*(1+q k / c'))*sqrt (s k) :=
   fsNn fun k _ => mN (sQn _) (sQn _)
  have hnn1 : 0 <= ∑ k ∈ I,q k*(1+q k / c') :=
   fsNn fun k hk => mN (hq k hk) (by have:=hq k hk;positivity)
  have hnn2 : 0 <= ∑ k ∈ I,s k:=fsNn hs;have hsqR : (sqrt (∑ k ∈ I,q k*(1+q k / c'))*sqrt (∑ k ∈ I,s k)) ^ 2 =
    (∑ k ∈ I,q k*(1+q k / c'))*(∑ k ∈ I,s k):=by
   rw [mul_pow,sqS hnn1,sqS hnn2]
  exact (sq_le_sq₀ hnnL (mN (sQn _) (sQn _))).mp (by linarith)
 have hsum_q2 : ∑ k ∈ I,q k ^ 2<=(∑ k ∈ I,q k) ^ 2:=by
  have h1 : ∀ k ∈ I,q k ^ 2<=q k*(∑ j ∈ I,q j):=fun k hk => by
   rw [sq];exact mlL (fsS hq hk) (hq k hk)
  calc ∑ k ∈ I,q k ^ 2 <= ∑ k ∈ I,q k*(∑ j ∈ I,q j):=fsLe h1
   _ = (∑ k ∈ I,q k)*(∑ j ∈ I,q j):=(sum_mul I q _).symm
   _ = (∑ k ∈ I,q k) ^ 2:=(sq _).symm
 have hsum_q1q : ∑ k ∈ I,q k*(1+q k / c')<=2*c':=by
  have hexp : ∀ k ∈ I,q k*(1+q k / c')=q k+q k ^ 2 / c':=fun k _ => by ring
  rw [fsCg rfl hexp,fsAd,<- sum_div];have hq_sq : (∑ k ∈ I,q k) ^ 2<=c' ^ 2 :=
   pow_le_pow_left₀ (fsNn hq) hsum_q 2
  have hdiv : (∑ k ∈ I,q k ^ 2) / c'<=c':=by
   rw [div_le_iff₀ hc'];linarith
  linarith
 have htail : ∑ k ∈ I,(q k / c')*s k<=S:=by
  have hle : ∀ k ∈ I,(q k / c')*s k<=s k:=fun k hk => by
   have hqk_le : q k<=c':=lT (fsS hq hk) hsum_q;have hdiv_le : q k / c'<=1:=(div_le_one hc').mpr hqk_le;nlinarith [hs k hk]
  exact lT (fsLe hle) hsum_s
 have hmid : ∑ k ∈ I,2*sqrt (q k*(1+q k / c')*s k)<=2*sqrt (2*c')*sqrt S:=by
  rw [<- fMs];have h1:=mul_le_mul (sQl hsum_q1q) (sQl hsum_s)
   (sQn _) (sQn _)
  linarith
 have hsplit : ∑ k ∈ I,(q k+2*sqrt (q k*(1+q k / c')*s k)+(q k / c')*s k) =
   (∑ k ∈ I,q k)+(∑ k ∈ I,2*sqrt (q k*(1+q k / c')*s k)) +
    (∑ k ∈ I,(q k / c')*s k):=by
  simp only [fsAd]
 rw [hsplit,add_sq,sqS (by linarith),sqS hS];linarith
lemma polygon_case3_bound {P : Fin 3 -> SP} {C : SP} (R : PolyRep C)
  (hK : ∀ i,IsC (P i)) (hconv : ∀ i,Cvx ℝ (P i))
  (hC_def : C=P 0 ∩ P 1 ∩ P 2)
  {c' : ℝ} (hc' : 0 < c') (hC_vol : vol C=oR c')
  (hP_sub : ∀ k : Fin R.N,P (R.col k) ⊆ {x : P2 | dot (R.uvec k) x<=R.h k})
  (hall3 : ∀ c : Fin 3,∃ k : Fin R.N,R.col k=c)
  (hno_adj : ∀ k : Fin R.N,R.col (R.prv k) ≠ R.col k) :
  ∃ i : Fin 3,∀ j ℓ : Fin 3,i ≠ j -> i ≠ ℓ -> j ≠ ℓ →
    vol (L82 P i) <=
      oR ((sqrt (2*c')+sqrt ((vol (L83 P j)).toReal+(vol (L83 P ℓ)).toReal)) ^ 2):=by
 have hC_comp : IsC C:=by
  rw [hC_def];exact ((hK 0).inter_right (hK 1).isClosed).inter_right (hK 2).isClosed
 have hC_conv : Cvx ℝ C:=by
  rw [hC_def];exact ((hconv 0).inter (hconv 1)).inter (hconv 2)
 obtain ⟨a11,a12,a21,a22,hdet,hsum_L2,hmax_L2⟩ :=
  L65 R.hN hC_comp hC_conv hc' hC_vol R.hP_in (fun _ => rfl)
    R.normSq_v_pos R.hside R.hsupport R.hnondeg
 let T:=L3 a11 a12 a21 a22;have hT_cont : Cnt T:=by unfold T L3;fun_prop
 have hT_inj : Function.Injective T:=by
  let Tinv:=L3 a22 (-a12) (-a21) a11
  intro x₁ x₂ h
  have hL : ∀ x : P2,Tinv (T x)=x:=fun x => by
    ext <;> simp only [T,Tinv,L3,LinearMap.coe_mk,AddHom.coe_mk]
    . linear_combination x.1*hdet
    . linear_combination x.2*hdet
  rw [<- hL x₁,<- hL x₂,h]
 let P' : Fin 3 -> SP:=fun i => T '' P i
 let C' : SP:=T '' C
 obtain ⟨R',π,hP'_sub,hall3',hno_adj',hnorm_eq⟩ :=
  L96 R hC_comp hC_conv hc' hC_vol hP_sub hall3 hno_adj hdet
 have hK' : ∀ i,IsC (P' i):=fun i => (hK i).image hT_cont
 have hconv' : ∀ i,Cvx ℝ (P' i):=fun i => (hconv i).linear_image T
 have hC'_vol : vol C'=oR c':=by
  rw [L6 a11 a12 a21 a22 hdet,hC_vol]
 have hC'_sub : ∀ i : Fin 3,C' ⊆ P' i:=fun i => by
  apply image_mono;rw [hC_def]
  fin_cases i
  . exact inter_subset_left.trans inter_subset_left
  . exact inter_subset_left.trans inter_subset_right
  . exact inter_subset_right
 have hC'ne : C'.Nonempty:=by
  obtain ⟨O,hO⟩:=L19 (hC_conv.linear_image T)
    (by rw [hC'_vol];exact oRp.mpr hc')
  exact ⟨O,interior_subset hO⟩
 have hB'_eq : ∀ i : Fin 3,L82 P' i=T '' L82 P i:=fun i => by
  ext y;simp only [L84,mem_image,P']
  constructor
  . intro hy
    obtain ⟨j,hj⟩ : ∃ j : Fin 3,j ≠ i:=by fin_cases i <;> [exact ⟨1,by decide⟩;exact ⟨0,by decide⟩;exact ⟨0,by decide⟩]
    obtain ⟨x,_,rfl⟩:=hy j hj
    refine ⟨x,fun m hm => ?_,rfl⟩
    obtain ⟨x',hx',hEq⟩:=hy m hm
    rwa [hT_inj hEq] at hx'
  . rintro ⟨x,hx,rfl⟩ j hj;exact ⟨x,hx j hj,rfl⟩
 have hD'_eq : ∀ i : Fin 3,L83 P' i=T '' L83 P i:=fun i => by
  ext y;simp only [L85,mem_image,P']
  constructor
  . rintro ⟨⟨x,hx,rfl⟩,hnot⟩
    exact ⟨x,⟨hx,fun j hj hxj => hnot j hj ⟨x,hxj,rfl⟩⟩,rfl⟩
  . rintro ⟨x,⟨hx,hnot⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,fun j hj ⟨x',hx',hEq⟩ => hnot j hj (by rwa [<- hT_inj hEq])⟩
 have hB'_vol : ∀ i : Fin 3,vol (L82 P' i)=vol (L82 P i):=fun i => by
  rw [hB'_eq i,L6 a11 a12 a21 a22 hdet]
 have hD'_vol : ∀ i : Fin 3,vol (L83 P' i)=vol (L83 P i):=fun i => by
  rw [hD'_eq i,L6 a11 a12 a21 a22 hdet]
 have hchord:=fun k : Fin R'.N => L92 R' hK' hC'_sub hP'_sub hno_adj' k
 choose β_prev α_curr M hβp_nn hαc_nn hθαβ hM_nn hM_end hsupp htri_vol using hchord
 set α_e : Fin R'.N -> ℝ:=fun k => α_curr k
 set β_e : Fin R'.N -> ℝ:=fun k => β_prev (R'.nxt k)
 set a : Fin (R'.N+1) -> ℝ:=fun j =>
  ∑ k ∈ fU.filter (fun k : Fin R'.N => k.val < j.val),(α_e k+β_e k)
 have ha0 : a 0=0:=by
  simp only [a,Fin.val_zero,Nat.not_lt_zero,Finset.filter_false,Finset.sum_empty]
 have ha_step : ∀ k : Fin R'.N,a k.succ - a k.castSucc=α_e k+β_e k:=by
  intro k
  have hfilt : fU.filter (fun m : Fin R'.N => m.val < k.succ.val) =
      insert k (fU.filter (fun m : Fin R'.N => m.val < k.castSucc.val)):=by
    ext m;simp only [fmF,fmU,true_and,Finset.mem_insert,
      Fin.val_succ,Fin.val_castSucc]
    constructor
    . intro hm;rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      . exact Or.inr hlt
      . exact Or.inl (Fin.ext heq)
    . rintro (rfl | hlt)
      . exact Nat.lt_succ_self _
      . exact Nat.lt_succ_of_lt hlt
  have hnotmem : k ∉ fU.filter (fun m : Fin R'.N => m.val < k.castSucc.val):=by
    simp only [fmF,fmU,true_and,Fin.val_castSucc,lt_self_iff_false,not_false_eq_true]
  simp only [a,hfilt,sum_insert hnotmem];ring
 have haN : a (Fin.last R'.N)=2*PI:=by
  have hfilt : fU.filter (fun k : Fin R'.N => k.val < (Fin.last R'.N).val)=fU:=by
    ext k;simp
  simp only [a,hfilt,fsAd];let nxt_perm : Equiv.Perm (Fin R'.N):=⟨R'.nxt,R'.prv,R'.prv_nxt,R'.nxt_prv⟩;have hβ_sum : ∑ k : Fin R'.N,β_e k = ∑ k : Fin R'.N,β_prev k :=
    Equiv.sum_comp nxt_perm β_prev
  rw [hβ_sum,<- fsAd];have hcongr : ∑ k : Fin R'.N,(α_e k+β_prev k) = ∑ k : Fin R'.N,R'.θ k :=
    fsCg rfl fun k _ => by linarith [hθαβ k]
  rw [hcongr,polyRep_sum_theta R']
 set L2 : Fin R'.N -> ℝ:=fun k => (R'.ℓ k) ^ 2
 have hL2_eq : ∀ k : Fin R'.N,L2 k=L1 (T (R.v (π k))):=fun k => by
  simp only [L2];rw [<- R'.normSq_v k,hnorm_eq k]
 have hsum_L2' : ∑ k : Fin R'.N,L2 k<=4*sqrt 3*c':=by
  simp_rw [hL2_eq];rw [Equiv.sum_comp π (fun m => L1 (T (R.v m)))];exact hsum_L2
 have hmax_L2' : ∀ k : Fin R'.N,L2 k<=(4 / sqrt 3)*c':=fun k => by
  rw [hL2_eq k];exact hmax_L2 (π k)
 obtain ⟨i,hi_lt,hi_sum⟩:=d0_color_selection hc' (fun k => sQ _) hsum_L2' hmax_L2'
  ha0 haN (fun k => by linarith [ha_step k,hαc_nn k,hβp_nn (R'.nxt k)]) R'.col
  (fun k => hαc_nn k) (fun k => hβp_nn (R'.nxt k)) (fun k => (ha_step k).symm)
 refine ⟨i,fun j ℓ hij hiℓ hjℓ => ?_⟩
 rw [<- hB'_vol i,<- hD'_vol j,<- hD'_vol ℓ];set I : Finset (Fin R'.N):=fU.filter (fun k => R'.col k=i)
 set Q_e : Fin R'.N -> SP:=fun k => L82 P' i ∩ {y : P2 | R'.h k < dot (R'.uvec k) y}
 have hdiff_sub : L82 P' i \ C' ⊆ ⋃ k ∈ I,Q_e k:=by
  intro y ⟨hyB,hyC⟩
  rw [R'.mem_C_iff] at hyC;push Not at hyC
  obtain ⟨k,hk_gt⟩:=hyC
  have hk_col : R'.col k=i:=by
    by_contra hne
    exact not_le.mpr hk_gt (hP'_sub k (L87 (Ne.symm hne) hyB))
  exact mem_biUnion (fmF.mpr ⟨fmU k,hk_col⟩) ⟨hyB,hk_gt⟩
 set tW : Fin R'.N -> ℝ:=fun v => (vol (L89 P' R' v)).toReal
 have htW_fin : ∀ v : Fin R'.N,vol (L89 P' R' v) ≠ ⊤ := fun v => by
  set m:=L78 (R'.col (R'.prv v)) (R'.col v);have hsub:=L90 R' hconv' hP'_sub hno_adj' v;have hPm : vol (P' m) < ⊤ := (hK' m).measure_lt_top;exact ne_top_of_le_ne_top (ne_of_lt hPm) (mM (hsub.trans sdiff_subset))
 set V : Finset (Fin R'.N):=I ∪ I.image R'.nxt;have hI_disj : Disjoint I (I.image R'.nxt):=by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rcases Finset.mem_image.mp hk2 with ⟨k',hk',rfl⟩
  have h1:=(fmF.mp hk1).2;have h2:=(fmF.mp hk').2;have h3:=hno_adj' (R'.nxt k');rw [R'.prv_nxt] at h3;exact h3 (h2.trans h1.symm)
 have hsum_t_eq : ∑ k ∈ I,(tW k+tW (R'.nxt k)) = ∑ v ∈ V,tW v:=by
  rw [fsAd,Finset.sum_union hI_disj];congr 1;exact (Finset.sum_image (fun a _ b _ h => by
    have:=congr_arg R'.prv h;rwa [R'.prv_nxt,R'.prv_nxt] at this)).symm
 have hV_sub_Djℓ : ∀ v ∈ V,L89 P' R' v ⊆ L83 P' j ∪ L83 P' ℓ:=by
  intro v hv
  have hm_ne_i : L78 (R'.col (R'.prv v)) (R'.col v) ≠ i:=by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    . rw [<- (fmF.mp hv1).2];exact L80 (hno_adj' v)
    . rcases Finset.mem_image.mp hv2 with ⟨k,hk,rfl⟩
      have h1:=L79 (hno_adj' (R'.nxt k));rw [R'.prv_nxt,(fmF.mp hk).2] at h1 ⊢;exact h1
  have hm_cases : L78 (R'.col (R'.prv v)) (R'.col v)=j \/
      L78 (R'.col (R'.prv v)) (R'.col v)=ℓ:=by
    by_contra hnot;push Not at hnot
    exact hm_ne_i (L81 hjℓ (Ne.symm hnot.1) (Ne.symm hnot.2) |>.trans
      (L81 hjℓ hij.symm hiℓ.symm).symm)
  have hsub:=L90 R' hconv' hP'_sub hno_adj' v
  rcases hm_cases with hj' | hℓ'
  . rw [hj'] at hsub;exact hsub.trans subset_union_left
  . rw [hℓ'] at hsub;exact hsub.trans subset_union_right
 have hV_disj : Set.PairwiseDisjoint (V : Set (Fin R'.N)) (fun v => L89 P' R' v):=by
  intro v₁ _ v₂ _ hne
  by_cases hm : L78 (R'.col (R'.prv v₁)) (R'.col v₁) =
      L78 (R'.col (R'.prv v₂)) (R'.col v₂)
  . exact cornerWedge_disjoint R' hconv' hC'_sub hC'ne hP'_sub hall3' hno_adj' hne hm
  . exact (D_of_disjoint hm).mono
      (L90 R' hconv' hP'_sub hno_adj' v₁)
      (L90 R' hconv' hP'_sub hno_adj' v₂)
 have hW_meas : ∀ v : Fin R'.N,NMeaS (L89 P' R' v) vol:=fun v => by
  have:=L4;have h1 : NMeaS (convexHull ℝ (L82 P' (R'.col (R'.prv v)) ∪ L82 P' (R'.col v))) vol :=
    (convex_convexHull ℝ _).nullMeasurableSet vol
  have h2 : MeaS {x : P2 | R'.h (R'.prv v) < dot (R'.uvec (R'.prv v)) x /\ R'.h v < dot (R'.uvec v) x} :=
    (isOpen_lt cC (show Cnt (fun x : P2 => dot (R'.uvec (R'.prv v)) x) by unfold dot;fun_prop)).measurableSet.inter
      (isOpen_lt cC (show Cnt (fun x : P2 => dot (R'.uvec v) x) by unfold dot;fun_prop)).measurableSet
  exact h1.inter h2.nullMeasurableSet
 have hD_fin : ∀ c : Fin 3,vol (L83 P' c) ≠ ⊤ := fun c =>
  ne_top_of_le_ne_top (ne_of_lt (hK' c).measure_lt_top) (mM sdiff_subset)
 have hD_meas : ∀ c : Fin 3,MeaS (L83 P' c):=fun c => by
  have h1 : MeaS (P' c):=(hK' c).measurableSet;have h2 : MeaS (⋃ m : Fin 3,if m=c then (∅ : SP) else P' m) :=
    MeaS.iUnion fun m => by
      split_ifs
      . exact MeaS.empty
      . exact (hK' m).measurableSet
  exact h1.diff h2
 have hsum_t_le : ∑ k ∈ I,(tW k+tW (R'.nxt k)) <=
    (vol (L83 P' j)).toReal+(vol (L83 P' ℓ)).toReal:=by
  rw [hsum_t_eq];have hle_enn : ∑ v ∈ V,vol (L89 P' R' v)<=vol (L83 P' j)+vol (L83 P' ℓ):=by
    rw [<- measure_biUnion_finset₀ (fun a ha b hb hab => (hV_disj ha hb hab).aedisjoint) (fun v _ => hW_meas v),
      <- measure_union (D_of_disjoint hjℓ) (hD_meas ℓ)]
    exact mM (iUnion₂_subset hV_sub_Djℓ)
  have hL : oR (∑ v ∈ V,tW v) = ∑ v ∈ V,vol (L89 P' R' v):=by
    rw [ofReal_sum_of_nonneg (fun v _ => tRn)]
    exact fsCg rfl fun v _ => oRt (htW_fin v)
  have hR : oR ((vol (L83 P' j)).toReal+(vol (L83 P' ℓ)).toReal) =
      vol (L83 P' j)+vol (L83 P' ℓ):=by
    rw [oRa tRn tRn,
      oRt (hD_fin j),oRt (hD_fin ℓ)]
  rw [<- hL,<- hR] at hle_enn;exact (oRI (add_nonneg tRn tRn)).mp hle_enn
 set q : Fin R'.N -> ℝ:=fun k => L2 k*sin (α_e k)*sin (β_e k) / (2*sin (α_e k+β_e k))
 set s : Fin R'.N -> ℝ:=fun k => tW k+tW (R'.nxt k)
 have hQ_bound : ∀ k ∈ I,vol (Q_e k) <=
    oR (q k+2*sqrt (q k*(1+q k / c')*s k)+(q k / c')*s k):=by
  intro k hk
  have hcol_k : R'.col k=i:=(fmF.mp hk).2;have hαφ : α_e k<=R'.θ k:=by linarith [hθαβ k,hβp_nn k]
  have hβφ : β_e k<=R'.θ (R'.nxt k):=by linarith [hθαβ (R'.nxt k),hαc_nn (R'.nxt k)]
  have hβ1_eq : R'.θ k - α_e k=β_prev k:=by linarith [hθαβ k]
  have hα2_eq : R'.θ (R'.nxt k) - β_e k=α_curr (R'.nxt k):=by linarith [hθαβ (R'.nxt k)]
  have htri1 : 0 < α_e k -> 0 < R'.θ k - α_e k →
      M k ^ 2*sin (R'.θ k) / (2*sin (α_e k)*sin (R'.θ k - α_e k))<=tW k:=by
    intro h1 h2;rw [hβ1_eq] at h2 ⊢
    have hv:=htri_vol k h1 h2;rw [<- oRt (htW_fin k)] at hv;exact (oRI tRn).mp hv
  have htri2 : 0 < β_e k -> 0 < R'.θ (R'.nxt k) - β_e k →
      M (R'.nxt k) ^ 2*sin (R'.θ (R'.nxt k)) /
        (2*sin (R'.θ (R'.nxt k) - β_e k)*sin (β_e k))<=tW (R'.nxt k):=by
    intro h1 h2;rw [hα2_eq] at h2 ⊢
    have hv:=htri_vol (R'.nxt k) h2 h1;rw [<- oRt (htW_fin (R'.nxt k))] at hv;exact (oRI tRn).mp hv
  have hsupp1' : ∀ y ∈ L82 P' (R'.col k),
      dot (cos (R'.ψ k - α_e k),sin (R'.ψ k - α_e k)) y <=
        dot (cos (R'.ψ k - α_e k),sin (R'.ψ k - α_e k)) (R'.P k)+M k :=
    fun y hy => hsupp k y (Or.inr hy)
  have hsupp2' : ∀ y ∈ L82 P' (R'.col k),
      dot (cos (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β_e k)),
         sin (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β_e k))) y <=
        dot (cos (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β_e k)),
          sin (R'.ψ (R'.nxt k) - (R'.θ (R'.nxt k) - β_e k))) (R'.P (R'.nxt k))+M (R'.nxt k):=by
    intro y hy;rw [hα2_eq]
    exact hsupp (R'.nxt k) y (Or.inl (by rwa [R'.prv_nxt k]))
  have hres:=edge_miracle_apply R' hc' hC'_vol hP'_sub hno_adj' (hαc_nn k) hαφ
    (hβp_nn (R'.nxt k)) hβφ (hi_lt k hcol_k) (hM_nn k) (hM_nn (R'.nxt k))
    (fun h => hM_end k (by rw [<- hβ1_eq];exact h))
    (fun h => hM_end (R'.nxt k) (by rw [<- hα2_eq];exact h))
    hsupp1' hsupp2' tRn tRn htri1 htri2
  simpa only [Q_e,hcol_k,q,L2,s] using hres
 have hq_nn : ∀ k ∈ I,0<=q k:=fun k hk => by
  have hlt:=hi_lt k (fmF.mp hk).2
  rcases eL (add_nonneg (hαc_nn k) (hβp_nn (R'.nxt k))) with h0 | hpos
  . have hα0 : α_e k=0:=by linarith [hαc_nn k,hβp_nn (R'.nxt k)]
    simp [q,hα0]
  . have hs1 : 0<=sin (α_e k):=sN (hαc_nn k) (by linarith [hβp_nn (R'.nxt k)])
    have hs2 : 0<=sin (β_e k):=sN (hβp_nn (R'.nxt k)) (by linarith [hαc_nn k]);have hs3 : 0 < sin (α_e k+β_e k):=sP hpos hlt;have hL : 0<=L2 k:=sQ _;simp only [q];positivity
 have hs_nn : ∀ k ∈ I,0<=s k:=fun k _ => add_nonneg tRn tRn
 have hterm_nn : ∀ k ∈ I,0<=q k+2*sqrt (q k*(1+q k / c')*s k)+(q k / c')*s k:=fun k hk => by
  have:=hq_nn k hk;have:=hs_nn k hk;positivity
 have hC'_sub_B : C' ⊆ L82 P' i:=fun y hy => (L84 P' i y).mpr fun m _ => hC'_sub m hy
 have hC'_meas : MeaS C':=(hC_comp.image hT_cont).measurableSet;have hB'_split : vol (L82 P' i)=vol C'+vol (L82 P' i \ C'):=by
  have h1:=measure_inter_add_sdiff (μ:=vol) (L82 P' i) hC'_meas;rw [inter_eq_right.mpr hC'_sub_B] at h1;exact h1.symm
 calc vol (L82 P' i)
    = oR c'+vol (L82 P' i \ C'):=by rw [hB'_split,hC'_vol]
  _ <= oR c'+vol (⋃ k ∈ I,Q_e k):=add_le_add le_rfl (mM hdiff_sub)
  _ <= oR c' + ∑ k ∈ I,vol (Q_e k):=add_le_add le_rfl (measure_biUnion_finset_le I Q_e)
  _ <= oR c' + ∑ k ∈ I,oR (q k+2*sqrt (q k*(1+q k / c')*s k)+(q k / c')*s k) :=
      add_le_add le_rfl (fsLe hQ_bound)
  _ = oR (c' + ∑ k ∈ I,(q k+2*sqrt (q k*(1+q k / c')*s k)+(q k / c')*s k)):=by
      rw [<- ofReal_sum_of_nonneg hterm_nn,<- oRa (lL hc') (fsNn hterm_nn)]
  _ <= oR ((sqrt (2*c')+sqrt ((vol (L83 P' j)).toReal+(vol (L83 P' ℓ)).toReal)) ^ 2):=by
      apply oRL
      exact L97 I hc' (add_nonneg tRn tRn)
        hq_nn hs_nn hi_sum hsum_t_le
lemma cap_cut_tri_vol {P : Fin 3 -> SP} {C : SP} (R : PolyRep C)
  (hK : ∀ m,IsC (P m)) (hconv : ∀ m,Cvx ℝ (P m))
  (hC_def : C=P 0 ∩ P 1 ∩ P 2)
  {c' : ℝ} (hc' : 0 < c') (hC_vol : vol C=oR c')
  (hP_sub : ∀ m : Fin R.N,P (R.col m) ⊆ {x : P2 | dot (R.uvec m) x<=R.h m})
  (hN4 : 4<=R.N)
  {k : Fin R.N} (hadj : R.col k=R.col (R.nxt k)) :
  let i:=R.col k;let k1:=R.nxt k;let k2:=R.nxt k1;let w_chord:=R.P k2 - R.P k;let Hnew : SP:={x : P2 | 0<=L0 w_chord (x - R.P k)};let P' : Fin 3 -> SP:=fun m => if m=i then P i ∩ Hnew else P m
  let C' : SP:=P' 0 ∩ P' 1 ∩ P' 2
  ∃ (c'' T : ℝ),
    0 < T /\ 0 < c'' /\ c''+T=c' /\ 0 < L0 (R.v k) (R.v k1) /\
    C'=C ∩ Hnew /\ IsC C' /\ Cvx ℝ C' /\
    (∀ m,IsC (P' m)) /\ (∀ m,Cvx ℝ (P' m)) /\
    vol C'=oR c'' /\
    (∀ m : Fin 3,vol (L83 P' m)=vol (L83 P m)) /\
    (vol (L82 P i)=vol (L82 P' i)) /\
    (∀ m : Fin 3,m ≠ i -> vol (L82 P m)=vol (L82 P' m)+oR T):=by
 intro i k1 k2 w_chord Hnew P' C'
 have hN:=R.hN;have hC_mem : ∀ x ∈ C,∀ m : Fin 3,x ∈ P m:=fun x hxC m => by
  rw [hC_def] at hxC;fin_cases m <;> simp_all
 have hHnew_closed : IsClosed Hnew :=
  isClosed_le cC (by unfold L0;fun_prop)
 have hHnew_conv : Cvx ℝ Hnew:=by
  have heq : Hnew={x : P2 | w_chord.1*(R.P k).2 - w_chord.2*(R.P k).1 <=
      (-w_chord.2)*x.1+w_chord.1*x.2} := by
    ext x;simp only [Hnew,L0,mOp,fS,sdS]
    constructor <;> intro h <;> linarith
  rw [heq];exact L11 _ _ _
 have hK' : ∀ m,IsC (P' m):=fun m => by
  simp only [P'];split_ifs
  . exact (hK i).inter_right hHnew_closed
  . exact hK m
 have hconv' : ∀ m,Cvx ℝ (P' m):=fun m => by
  simp only [P'];split_ifs
  . exact (hconv i).inter hHnew_conv
  . exact hconv m
 have hC'_eq : C'=C ∩ Hnew:=by
  ext x;simp only [C',P',i,hC_def,mem_inter_iff]
  generalize R.col k=ci;fin_cases ci <;> simp <;> tauto
 have hcr_pos : 0 < L0 (R.v k) (R.v k1):=by
  rw [R.v_eq_smul k,R.v_eq_smul k1];have hcr : L0 ((R.ℓ k) • R.edir k) ((R.ℓ k1) • R.edir k1) =
      R.ℓ k*R.ℓ k1*sin (R.θ k1):=by
    have hpn:=R.prv_nxt k;simp only [L0,PolyRep.edir,smF,smS,sEm,PolyRep.θ,k1,hpn]
    split_ifs
    . have : R.ψ (R.nxt k)+2*PI - R.ψ k=(R.ψ (R.nxt k) - R.ψ k)+2*PI:=by ring
      rw [this,s2p,sSb];ring
    . rw [sSb];ring
  rw [hcr];exact mP (mP (R.hℓ_pos k) (R.hℓ_pos k1))
    (sP (R.θ_pos k1) (R.θ_lt_pi k1))
 set T : ℝ:=L0 (R.v k) (R.v k1) / 2;have hT_pos : 0 < T:=half_pos hcr_pos;set Tri : SP:=convexHull ℝ ({R.P k,R.P k1,R.P k2} : SP);have hTri_vol : vol Tri=oR T:=by
  rw [L15];have hcr_eq : L0 (R.P k1 - R.P k) (R.P k2 - R.P k)=L0 (R.v k) (R.v k1):=by
    simp only [PolyRep.v,k1,k2,L0,fS,sdS];ring
  rw [hcr_eq,aOp hcr_pos]
 have hC_conv : Cvx ℝ C:=by rw [hC_def];exact ((hconv 0).inter (hconv 1)).inter (hconv 2)
 have hTri_sub_C : Tri ⊆ C:=by
  apply convexHull_min _ hC_conv
  intro x hx;rcases hx with rfl | rfl | rfl;exacts [R.hP_in k,R.hP_in k1,R.hP_in k2]
 have hdiff_sub_Tri : P i \ P' i ⊆ Tri:=by
  intro x ⟨hxPi,hxnot⟩
  have hx_neg : L0 w_chord (x - R.P k) < 0:=by
    by_contra hge;push Not at hge
    exact hxnot (by simp only [P',↓reduceIte];exact ⟨hxPi,hge⟩)
  have h1 : 0<=L0 (R.v k) (x - R.P k):=by
    rw [R.side_iff k x];exact hP_sub k hxPi
  have h2 : 0<=L0 (R.v k1) (x - R.P k1):=by
    rw [R.side_iff k1 x];have hsub:=hP_sub k1;rw [<- hadj] at hsub;exact hsub hxPi
  set D:=L0 (R.v k) (R.v k1);have hD_ne : D ≠ 0:=nG hcr_pos;set la0:=L0 (R.v k1) (x - R.P k1) / D;set la1:=(-L0 w_chord (x - R.P k)) / D;set la2:=L0 (R.v k) (x - R.P k) / D;have hla0 : 0<=la0:=dN h2 (lL hcr_pos);have hla1 : 0<=la1:=dN (by linarith) (lL hcr_pos);have hla2 : 0<=la2:=dN h1 (lL hcr_pos);have hsum1 : la0+la1+la2=1:=by
    simp only [la0,la1,la2];rw [<- add_div,<- add_div,div_eq_one_iff_eq hD_ne];simp only [D,w_chord,PolyRep.v,k1,k2,L0,fS,sdS];ring
  have hx_bary : x=la0 • R.P k+la1 • R.P k1+la2 • R.P k2:=by
    ext
    . apply mul_left_cancel₀ hD_ne
      simp only [la0,la1,la2,fA,smF,sEm];rw [mul_add,mul_add,<- mul_assoc,<- mul_assoc,<- mul_assoc,
        mul_div_cancel₀ _ hD_ne,mul_div_cancel₀ _ hD_ne,mul_div_cancel₀ _ hD_ne]
      simp only [D,w_chord,PolyRep.v,k1,k2,L0,fS,sdS];ring
    . apply mul_left_cancel₀ hD_ne
      simp only [la0,la1,la2,sdA,smS,sEm];rw [mul_add,mul_add,<- mul_assoc,<- mul_assoc,<- mul_assoc,
        mul_div_cancel₀ _ hD_ne,mul_div_cancel₀ _ hD_ne,mul_div_cancel₀ _ hD_ne]
      simp only [D,w_chord,PolyRep.v,k1,k2,L0,fS,sdS];ring
  rw [hx_bary];have hmem0 : R.P k ∈ Tri:=subset_convexHull ℝ _ (by simp);have hmem1 : R.P k1 ∈ Tri:=subset_convexHull ℝ _ (by simp);have hmem2 : R.P k2 ∈ Tri:=subset_convexHull ℝ _ (by simp)
  rcases eL (add_nonneg hla0 hla1) with h01 | h01_pos
  . have ha0 : la0=0:=by linarith
    have ha1 : la1=0:=by linarith
    have ha2 : la2=1:=by linarith
    simpa [ha0,ha1,ha2] using hmem2
  . set q:=(la0 / (la0+la1)) • R.P k+(la1 / (la0+la1)) • R.P k1
    have hq : q ∈ Tri:=(convex_convexHull ℝ _) hmem0 hmem1
      (dN hla0 (lL h01_pos)) (dN hla1 (lL h01_pos))
      (by rw [<- add_div,div_self (nG h01_pos)])
    have heq : la0 • R.P k+la1 • R.P k1+la2 • R.P k2=(la0+la1) • q+la2 • R.P k2:=by
      ext <;> simp only [q,fA,sdA,smF,smS,sEm] <;>
        field_simp [nG h01_pos]
    rw [heq];exact (convex_convexHull ℝ _) hq hmem2 (lL h01_pos) hla2 hsum1
 have hdiff_eq_C : P i \ P' i=C \ C':=by
  ext x;constructor
  . intro hx;exact ⟨hTri_sub_C (hdiff_sub_Tri hx),fun hxC' => hx.2 (by
      rw [hC'_eq] at hxC';simp only [P',↓reduceIte];exact ⟨hx.1,hxC'.2⟩)⟩
  . intro ⟨hxC,hxC'⟩
    exact ⟨hC_mem x hxC i,fun hx' => hxC' (by rw [hC'_eq];simp only [P',↓reduceIte] at hx';exact ⟨hxC,hx'.2⟩)⟩
 have hline_zero : vol {x : P2 | L0 w_chord (x - R.P k)=0} = 0:=by
  have hw_ne : w_chord ≠ (0,0):=by
    intro h0
    have : L0 (R.v k) (R.v k1)=0:=by
      have h1 : R.v k+R.v k1=w_chord:=by simp only [PolyRep.v,w_chord,k1,k2];ext <;> simp
      have h2 : R.v k1=-R.v k:=by
        ext <;> have ha:=congr_arg Prod.fst (h1.trans h0) <;> have hb:=congr_arg Prod.snd (h1.trans h0) <;>
          simp at ha hb ⊢ <;> linarith
      rw [h2];simp [L0];ring
    linarith
  have hns : 0 < L1 w_chord:=by
    by_contra hle;push Not at hle;apply hw_ne
    have : w_chord.1 ^ 2+w_chord.2 ^ 2<=0:=hle
    ext <;> nlinarith [sQ w_chord.1,sQ w_chord.2]
  set s:=sqrt (L1 w_chord);have hs : 0 < s:=sQp.mpr hns;have heq : {x : P2 | L0 w_chord (x - R.P k)=0} =
      (fun p : P2 => ((w_chord.1 / s)*p.1+(w_chord.2 / s)*p.2+(R.P k).1,
        (w_chord.2 / s)*p.1+(-w_chord.1 / s)*p.2+(R.P k).2)) '' {p : P2 | p.2=0} := by
    ext x;simp only [mOp,mem_image]
    constructor
    . intro h0
      refine ⟨(dot w_chord (x - R.P k) / s,0),rfl,?_⟩
      have hsq : w_chord.1 ^ 2+w_chord.2 ^ 2=s ^ 2:=(sqS (lL hns)).symm
      ext <;> simp only [dot,L0,fS,sdS,mul_zero,add_zero] at h0 ⊢ <;>
        field_simp [nG hs]
      . linear_combination (x.1 - (R.P k).1)*hsq+w_chord.2*h0
      . linear_combination (x.2 - (R.P k).2)*hsq - w_chord.1*h0
    . rintro ⟨p,hp,rfl⟩
      simp only [hp,mul_zero,add_zero,L0,fS,sdS];ring
  rw [heq,L9];have hv0 : vol {p : P2 | p.2=0} = 0:=by
    have hswap : {p : P2 | p.2=0} = (fun p : P2 => (p.2,p.1)) '' {p : P2 | p.1=0} := by
      ext p;simp only [mOp,mem_image]
      exact ⟨fun h => ⟨(p.2,p.1),h,rfl⟩,by rintro ⟨q,hq,rfl⟩;exact hq⟩
    rw [hswap,L8,L12]
  rw [hv0,mul_zero]
 have hTri_le_Cdiff : vol Tri<=vol (C \ C'):=by
  have hsub : Tri \ {x : P2 | L0 w_chord (x - R.P k)=0} ⊆ C \ C':=by
    intro x ⟨hxT,hxne⟩
    refine ⟨hTri_sub_C hxT,fun hxC' => ?_⟩
    rw [hC'_eq] at hxC';have hle : L0 w_chord (x - R.P k)<=0:=by
      have hsub0 : Tri ⊆ {y : P2 | L0 w_chord (y - R.P k)<=0} := by
        have hconv0 : Cvx ℝ {y : P2 | L0 w_chord (y - R.P k)<=0} := by
          have : {y : P2 | L0 w_chord (y - R.P k)<=0} =
            {y : P2 | (-w_chord.2)*y.1+w_chord.1*y.2 <=
             w_chord.1*(R.P k).2 - w_chord.2*(R.P k).1} := by
           ext y;simp only [L0,mOp,fS,sdS]
           constructor <;> intro h <;> linarith
          rw [this];exact L10 _ _ _
        apply convexHull_min _ hconv0
        intro y hy;rcases hy with rfl | rfl | rfl
        . simp [L0]
        . change L0 w_chord (R.P k1 - R.P k)<=0
          have : L0 w_chord (R.P k1 - R.P k)=-L0 (R.v k) (R.v k1):=by
           simp only [w_chord,PolyRep.v,k1,k2,L0,fS,sdS];ring
          linarith
        . change L0 w_chord (R.P k2 - R.P k)<=0
          have : L0 w_chord (R.P k2 - R.P k)=0:=by simp only [w_chord,L0];ring
          linarith
      exact hsub0 hxT
    exact hxne (le_antisymm hle hxC'.2)
  calc vol Tri<=vol (Tri \ {x : P2 | L0 w_chord (x - R.P k)=0}) +
          vol {x : P2 | L0 w_chord (x - R.P k)=0} :=
        lT (mM (subset_sdiff_union _ _)) (measure_union_le _ _)
    _ = vol (Tri \ {x : P2 | L0 w_chord (x - R.P k)=0}):=by rw [hline_zero,add_zero]
    _ <= vol (C \ C'):=mM hsub
 have hCdiff_vol : vol (C \ C')=oR T:=by
  apply le_antisymm _ (by rwa [hTri_vol] at hTri_le_Cdiff)
  rw [<- hdiff_eq_C,<- hTri_vol];exact mM hdiff_sub_Tri
 have hC_comp : IsC C:=by rw [hC_def];exact ((hK 0).inter_right (hK 1).isClosed).inter_right (hK 2).isClosed
 have hC'_comp : IsC C':=by rw [hC'_eq];exact hC_comp.inter_right hHnew_closed
 have hC'_conv : Cvx ℝ C':=by rw [hC'_eq];exact hC_conv.inter hHnew_conv
 have hC'_sub_C : C' ⊆ C:=by rw [hC'_eq];exact inter_subset_left
 have hC'_meas : MeaS C':=hC'_comp.measurableSet;have hC_split : vol C'+vol (C \ C')=vol C:=by
  have h:=measure_inter_add_sdiff (μ:=vol) C hC'_meas;rwa [inter_eq_right.mpr hC'_sub_C] at h
 set k3:=R.nxt k2;have hk3_ne : k3 ≠ k /\ k3 ≠ k1 /\ k3 ≠ k2:=by
  have hval1 : k1.val=(k.val+1) % R.N:=rfl;have hval2 : k2.val=(k.val+2) % R.N:=by
    simp only [k2,k1,PolyRep.nxt];rw [Nat.add_mod ((k.val+1) % R.N) 1,Nat.mod_mod,<- Nat.add_mod,add_assoc]
  have hval3 : k3.val=(k.val+3) % R.N:=by
    simp only [k3,PolyRep.nxt,hval2];rw [Nat.add_mod ((k.val+2) % R.N) 1,Nat.mod_mod,<- Nat.add_mod,add_assoc]
  have hk:=k.isLt
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  . have hv:=congr_arg Fin.val h;rw [hval3] at hv
    by_cases hlt : k.val+3 < R.N
    . rw [mLt hlt] at hv;omega
    . rw [show k.val+3=R.N+(k.val+3 - R.N) by omega,aMl,
        mLt (by omega)] at hv;omega
  . have hv:=congr_arg Fin.val h;rw [hval3,hval1] at hv
    by_cases h1 : k.val+3 < R.N <;> by_cases h2 : k.val+1 < R.N
    . rw [mLt h1,mLt h2] at hv;omega
    . omega
    . rw [show k.val+3=R.N+(k.val+3 - R.N) by omega,aMl,
        mLt (by omega),mLt h2] at hv;omega
    . rw [show k.val+3=R.N+(k.val+3 - R.N) by omega,
        show k.val+1=R.N+(k.val+1 - R.N) by omega,aMl,aMl,
        mLt (by omega),mLt (by omega)] at hv;omega
  . exact R.nxt_ne_self k2 h
 have hk3_strict : 0 < L0 w_chord (R.P k3 - R.P k):=by
  have hrew2 : L0 w_chord (R.P k3 - R.P k)=L0 (R.v k2) (R.P k - R.P k2):=by
    simp only [w_chord,PolyRep.v,k2,k3,L0,fS,sdS];ring
  rw [hrew2,R.cross_v_sub_eq k2 (R.P k)];have hO_ex : ∃ O : P2,∀ j : Fin R.N,dot (R.uvec j) O < R.h j:=by
    obtain ⟨O,hO_int⟩:=L19 hC_conv
      (by rw [hC_vol];exact oRp.mpr hc')
    refine ⟨O,fun j => ?_⟩
    obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior O hO_int
    have hpt : O+(ε / 2) • R.uvec j ∈ C:=by
      apply interior_subset (hball _)
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,aOp (by linarith)];have hnu : ‖R.uvec j‖ <= 1:=by
        rw [Prod.norm_def];exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
      nlinarith
    have h1:=(R.mem_C_iff _).mp hpt j;have hdu : dot (R.uvec j) (R.uvec j)=1:=by simp only [PolyRep.uvec,dot,<- sq,c2s2]
    have hlin : dot (R.uvec j) (O+(ε / 2) • R.uvec j)=dot (R.uvec j) O+(ε / 2)*dot (R.uvec j) (R.uvec j):=by
      simp only [dot,fA,sdA,smF,smS,sEm];ring
    rw [hlin,hdu] at h1;linarith
  have hk2_ne_k : k2 ≠ k:=by
    intro h;have hv:=congr_arg Fin.val h
    have hval2 : k2.val=(k.val+2) % R.N:=by
      simp only [k2,k1,PolyRep.nxt];rw [Nat.add_mod ((k.val+1) % R.N) 1,Nat.mod_mod,<- Nat.add_mod,add_assoc]
    rw [hval2] at hv;have hk:=k.isLt
    by_cases hlt : k.val+2 < R.N
    . rw [mLt hlt] at hv;omega
    . rw [show k.val+2=R.N+(k.val+2 - R.N) by omega,aMl,
        mLt (by omega)] at hv;omega
  have hk2_ne_prv : k2 ≠ R.prv k:=by
    intro h;have:=congr_arg R.nxt h;rw [R.nxt_prv] at this;exact hk3_ne.1 this
  have hle : dot (R.uvec k2) (R.P k)<=R.h k2:=(R.mem_C_iff (R.P k)).mp (R.hP_in k) k2;have hne : dot (R.uvec k2) (R.P k) ≠ R.h k2:=fun heq =>
    (L95 R hO_ex heq).elim hk2_ne_k hk2_ne_prv
  exact mP (R.hℓ_pos k2) (sub_pos.mpr (lt_of_le_of_ne hle hne))
 have hTri2_sub_C' : convexHull ℝ ({R.P k,R.P k2,R.P k3} : SP) ⊆ C':=by
  apply convexHull_min _ hC'_conv
  intro x hx;rw [hC'_eq];rcases hx with rfl | rfl | rfl
  . exact ⟨R.hP_in k,by simp [Hnew,L0]⟩
  . exact ⟨R.hP_in k2,by
      change 0<=L0 w_chord (R.P k2 - R.P k);have : L0 w_chord (R.P k2 - R.P k)=0:=by simp only [w_chord,L0];ring
      linarith⟩
  . exact ⟨R.hP_in k3,lL hk3_strict⟩
 have hC'_pos : 0 < vol C':=by
  have hvol2 : vol (convexHull ℝ ({R.P k,R.P k2,R.P k3} : SP)) =
      oR (|L0 w_chord (R.P k3 - R.P k)| / 2):=by
    rw [L15]
  calc (0 : ENNReal) < oR (|L0 w_chord (R.P k3 - R.P k)| / 2) :=
        oRp.mpr (by rw [aOp hk3_strict];linarith)
    _ = vol (convexHull ℝ ({R.P k,R.P k2,R.P k3} : SP)):=hvol2.symm
    _ <= vol C':=mM hTri2_sub_C'
 set c'' : ℝ:=(vol C').toReal;have hC'_fin : vol C' ≠ ⊤ := ne_of_lt hC'_comp.measure_lt_top;have hC'_vol : vol C'=oR c'':=(oRt hC'_fin).symm;have hc''_pos : 0 < c'':=toReal_pos (nG hC'_pos) hC'_fin
 have hc''_add : c''+T=c':=by
  rw [hC'_vol,hCdiff_vol,hC_vol,<- oRa (lL hc''_pos) (lL hT_pos)] at hC_split;exact (ofReal_eq_ofReal_iff (by linarith) (lL hc')).mp hC_split
 have hD_eq : ∀ m : Fin 3,L83 P' m=L83 P m:=by
  intro m;ext x;simp only [L85]
  constructor
  . rintro ⟨hx,hnot⟩
    have hxP : x ∈ P m:=by
      simp only [P'] at hx;split_ifs at hx with h
      . exact h ▸ hx.1
      . exact hx
    refine ⟨hxP,fun j hjm hjP => hnot j hjm ?_⟩
    simp only [P'];split_ifs with hji
    . refine ⟨hji ▸ hjP,?_⟩
      by_contra hnotH
      have hdiff : x ∈ P i \ P' i:=⟨hji ▸ hjP,fun hx' => hnotH (by simp only [P',↓reduceIte] at hx';exact hx'.2)⟩
      have hxC : x ∈ C:=hTri_sub_C (hdiff_sub_Tri hdiff);set ℓ:=L78 m j;have hℓm : ℓ ≠ m:=L79 hjm.symm;have hℓi : ℓ ≠ i:=by rw [<- hji];exact L80 hjm.symm
      exact hnot ℓ hℓm (by simp only [P',hℓi,↓reduceIte];exact hC_mem x hxC ℓ)
    . exact hjP
  . rintro ⟨hx,hnot⟩
    refine ⟨?_,fun j hjm hjP' => hnot j hjm (by
      simp only [P'] at hjP';split_ifs at hjP' with h
      . exact h ▸ hjP'.1
      . exact hjP')⟩
    simp only [P'];split_ifs with hmi
    . refine ⟨hmi ▸ hx,?_⟩
      by_contra hnotH
      have hdiff : x ∈ P i \ P' i:=⟨hmi ▸ hx,fun hx' => hnotH (by simp only [P',↓reduceIte] at hx';exact hx'.2)⟩
      have hxC : x ∈ C:=hTri_sub_C (hdiff_sub_Tri hdiff)
      obtain ⟨j,hj⟩ : ∃ j : Fin 3,j ≠ m:=by fin_cases m <;> [exact ⟨1,by decide⟩;exact ⟨0,by decide⟩;exact ⟨0,by decide⟩]
      exact hnot j hj (hC_mem x hxC j)
    . exact hx
 have hBi_eq : L82 P i=L82 P' i:=by
  ext x;simp only [L84,P']
  constructor <;> intro hx j hj
  . simp only [hj,↓reduceIte];exact hx j hj
  . have:=hx j hj;simp only [hj,↓reduceIte] at this;exact this
 have hBm_vol : ∀ m : Fin 3,m ≠ i -> vol (L82 P m)=vol (L82 P' m)+oR T:=by
  intro m hmi
  have hsub : L82 P' m ⊆ L82 P m:=fun x hx => (L84 P m x).mpr fun j hj => by
    have:=(L84 P' m x).mp hx j hj;simp only [P'] at this;split_ifs at this with h
    . exact h ▸ this.1
    . exact this
  have hdiff : L82 P m \ L82 P' m=C \ C':=by
    rw [<- hdiff_eq_C];ext x;simp only [mem_sdiff,L84]
    constructor
    . rintro ⟨hxB,hnot⟩
      have hxPi : x ∈ P i:=hxB i hmi.symm
      refine ⟨hxPi,fun hx' => hnot fun j hj => ?_⟩
      by_cases hji : j=i
      . exact hji ▸ hx'
      . simp only [P',hji,↓reduceIte];exact hxB j hj
    . rintro ⟨hxPi,hxnot⟩
      have hxC : x ∈ C:=hTri_sub_C (hdiff_sub_Tri ⟨hxPi,hxnot⟩)
      refine ⟨fun j _ => hC_mem x hxC j,fun h => hxnot (h i hmi.symm)⟩
  have hm_meas : MeaS (L82 P' m):=(L88 hK' m).measurableSet;have hsplit:=measure_inter_add_sdiff (μ:=vol) (L82 P m) hm_meas;rw [inter_eq_right.mpr hsub,hdiff,hCdiff_vol] at hsplit;exact hsplit.symm
 exact ⟨c'',T,hT_pos,hc''_pos,hc''_add,hcr_pos,hC'_eq,hC'_comp,hC'_conv,
  hK',hconv',hC'_vol,fun m => congr_arg vol (hD_eq m),congr_arg vol hBi_eq,hBm_vol⟩
lemma cap_cut_polyRep {P : Fin 3 -> SP} {C : SP} (R : PolyRep C)
  (hP_sub : ∀ m : Fin R.N,P (R.col m) ⊆ {x : P2 | dot (R.uvec m) x<=R.h m})
  (hN4 : 4<=R.N)
  {k : Fin R.N} {c'' : ℝ}
  (hcr_pos : 0 < L0 (R.v k) (R.v (R.nxt k)))
  (hc''_pos : 0 < c'') :
  let i:=R.col k;let k1:=R.nxt k;let k2:=R.nxt k1;let w_chord:=R.P k2 - R.P k;let Hnew : SP:={x : P2 | 0<=L0 w_chord (x - R.P k)};let P' : Fin 3 -> SP:=fun m => if m=i then P i ∩ Hnew else P m
  let C' : SP:=P' 0 ∩ P' 1 ∩ P' 2
  C'=C ∩ Hnew -> IsC C' -> Cvx ℝ C' -> vol C'=oR c'' →
  ∃ R' : PolyRep C',R'.N < R.N /\
    (∀ m : Fin R'.N,P' (R'.col m) ⊆ {x : P2 | dot (R'.uvec m) x<=R'.h m}):=by
 intro i k1 k2 w_chord Hnew P' C' hC'_eq hC'_comp hC'_conv hC'_vol
 have hC'_sub_C : C' ⊆ C:=by rw [hC'_eq];exact inter_subset_left
 have hC'_pos : 0 < vol C':=by rw [hC'_vol];exact oRp.mpr hc''_pos
 set n_new : P2:=(w_chord.2,-w_chord.1);set h_new : ℝ:=dot n_new (R.P k);have hHnew_hp : L72 ⟨n_new,h_new,i⟩=Hnew:=by
  ext x;simp only [L72,Hnew,n_new,h_new,dot,L0,mOp,
    fS,sdS]
  constructor <;> intro h <;> linarith
 set L_rest : List TaggedHP :=
  ((List.finRange R.N).filter (fun m => decide (m ≠ k /\ m ≠ k1))).map
    (fun m => ⟨R.uvec m,R.h m,R.col m⟩)
 set L' : List TaggedHP:=⟨n_new,h_new,i⟩ :: L_rest;have hL'_len : L'.length=R.N - 1:=by
  have hk_ne_k1 : k ≠ k1:=(R.nxt_ne_self k).symm;have hcard : ((List.finRange R.N).filter (fun m => decide (m ≠ k /\ m ≠ k1))).length=R.N - 2:=by
    have hnd : (List.finRange R.N).Nodup:=List.nodup_finRange R.N;have hfs : ((List.finRange R.N).filter (fun m => decide (m ≠ k /\ m ≠ k1))).toFinset =
        (fU.erase k).erase k1:=by
      ext m;simp [and_comm]
    have hlen_eq:=List.toFinset_card_of_nodup (hnd.filter (fun m => decide (m ≠ k /\ m ≠ k1)))
    rw [hfs,card_erase_of_mem (mem_erase.mpr ⟨hk_ne_k1.symm,fmU k1⟩),
      card_erase_of_mem (fmU k),card_univ,Fintype.card_fin] at hlen_eq
    exact hlen_eq.symm
  simp only [L',L_rest,List.length_cons,List.length_map,hcard];omega
 have hC'_L' : C' = ⋂ H ∈ L',L72 H:=by
  ext x;simp only [mem_iInter,L',List.mem_cons,L_rest,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  . intro hx H hH
    rcases hH with rfl | ⟨m,_,rfl⟩
    . rw [hHnew_hp,hC'_eq] at *;exact hx.2
    . rw [hC'_eq] at hx;exact (R.mem_C_iff x).mp hx.1 m
  . intro hx
    have hx_new : x ∈ Hnew:=by rw [<- hHnew_hp];exact hx _ (Or.inl rfl)
    have hx_rest : ∀ m : Fin R.N,m ≠ k -> m ≠ k1 -> dot (R.uvec m) x<=R.h m:=fun m h1 h2 =>
      hx ⟨R.uvec m,R.h m,R.col m⟩ (Or.inr ⟨m,⟨h1,h2⟩,rfl⟩)
    rw [hC'_eq];refine ⟨?_,hx_new⟩
    by_contra hxnotC
    rw [R.mem_C_iff] at hxnotC;push Not at hxnotC
    obtain ⟨m0,hm0_gt⟩:=hxnotC
    have hm0_cases : m0=k \/ m0=k1:=by
      by_contra hnot;push Not at hnot;exact not_le.mpr hm0_gt (hx_rest m0 hnot.1 hnot.2)
    obtain ⟨q,hq_int⟩:=L19 hC'_conv hC'_pos
    obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior q hq_int
    have hq_strict_e : ∀ m : Fin R.N,dot (R.uvec m) q < R.h m:=fun m => by
      have hpt : q+(ε / 2) • R.uvec m ∈ C':=by
        apply interior_subset (hball _)
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,aOp (by linarith)];have hnu : ‖R.uvec m‖ <= 1:=by
          rw [Prod.norm_def];exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
        nlinarith
      have h1:=(R.mem_C_iff _).mp (hC'_sub_C hpt) m;have hdu : dot (R.uvec m) (R.uvec m)=1:=by simp only [PolyRep.uvec,dot,<- sq,c2s2]
      have hlin : dot (R.uvec m) (q+(ε / 2) • R.uvec m)=dot (R.uvec m) q+(ε / 2)*dot (R.uvec m) (R.uvec m):=by
        simp only [dot,fA,sdA,smF,smS,sEm];ring
      rw [hlin,hdu] at h1;linarith
    have hq_strict_new : 0 < L0 w_chord (q - R.P k):=by
      have hnw_pos : 0 < L1 n_new:=by
        by_contra hle;push Not at hle
        have h0 : w_chord=(0,0):=by
          have : w_chord.2 ^ 2+(-w_chord.1) ^ 2<=0:=hle
          ext <;> nlinarith [sQ w_chord.1,sQ w_chord.2]
        have hcr0 : L0 (R.v k) (R.v k1)=0:=by
          have h1 : R.v k+R.v k1=w_chord:=by simp only [PolyRep.v,w_chord,k1,k2];ext <;> simp
          have h2 : R.v k1=-R.v k:=by
            ext <;> have ha:=congr_arg Prod.fst (h1.trans h0) <;> have hb:=congr_arg Prod.snd (h1.trans h0) <;>
             simp at ha hb ⊢ <;> linarith
          rw [h2];simp [L0];ring
        linarith
      set rn:=sqrt (L1 n_new);have hrn : 0 < rn:=sQp.mpr hnw_pos;set un:=(1 / rn) • n_new;have hpt : q+(ε / 2) • un ∈ C':=by
        apply interior_subset (hball _)
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,aOp (by linarith)];have hnu : ‖un‖ <= 1:=by
          have hsq : un.1 ^ 2+un.2 ^ 2=1:=by
            simp only [un,smF,smS,sEm];have hr2 : rn ^ 2=n_new.1 ^ 2+n_new.2 ^ 2:=sqS (lL hnw_pos);field_simp [nG hrn];linarith
          rw [Prod.norm_def,max_le_iff,norm_eq_abs,norm_eq_abs,abs_le,abs_le];exact ⟨⟨by nlinarith [sQ un.1,sQ un.2],by nlinarith [sQ un.1,sQ un.2]⟩,
            ⟨by nlinarith [sQ un.1,sQ un.2],by nlinarith [sQ un.1,sQ un.2]⟩⟩
        nlinarith
      rw [hC'_eq] at hpt;have h1 : 0<=L0 w_chord (q+(ε / 2) • un - R.P k):=hpt.2;have hlin : L0 w_chord (q+(ε / 2) • un - R.P k) =
          L0 w_chord (q - R.P k) - (ε / 2)*rn:=by
        have hr2 : rn ^ 2=w_chord.1 ^ 2+w_chord.2 ^ 2:=by
          have hsq:=sqS (lL hnw_pos);simp only [rn];rw [hsq];simp only [n_new,L1];ring
        simp only [un,n_new,L0,fS,sdS,fA,sdA,
          smF,smS,sEm]
        field_simp [nG hrn];linear_combination ε*hr2
      linarith [mP (show 0 < ε / 2 by linarith) hrn]
    set s1:=if R.h k < dot (R.uvec k) x then (R.h k - dot (R.uvec k) q) / (dot (R.uvec k) x - dot (R.uvec k) q) else 2;set s2:=if R.h k1 < dot (R.uvec k1) x then (R.h k1 - dot (R.uvec k1) q) / (dot (R.uvec k1) x - dot (R.uvec k1) q) else 2;set s:=min s1 s2;have hs1_pos : 0 < s1:=by
      simp only [s1];split_ifs with h
      . exact dP (by linarith [hq_strict_e k]) (by linarith [hq_strict_e k])
      . norm_num
    have hs2_pos : 0 < s2:=by
      simp only [s2];split_ifs with h
      . exact dP (by linarith [hq_strict_e k1]) (by linarith [hq_strict_e k1])
      . norm_num
    have hs_pos : 0 < s:=lt_min hs1_pos hs2_pos;have hs_lt1 : s < 1:=by
      rcases hm0_cases with hmk | hmk1
      . rw [hmk] at hm0_gt
        refine lt_of_le_of_lt (min_le_left _ _) ?_
        simp only [s1,hm0_gt,↓reduceIte];exact (div_lt_one (by linarith [hq_strict_e k])).mpr (by linarith)
      . rw [hmk1] at hm0_gt
        refine lt_of_le_of_lt (min_le_right _ _) ?_
        simp only [s2,hm0_gt,↓reduceIte];exact (div_lt_one (by linarith [hq_strict_e k1])).mpr (by linarith)
    set y:=(1 - s) • q+s • x;have hy_C : y ∈ C:=by
      rw [R.mem_C_iff];intro m;have hlin : dot (R.uvec m) y=(1 - s)*dot (R.uvec m) q+s*dot (R.uvec m) x:=by
        simp only [y,dot,fA,sdA,smF,smS,sEm];ring
      rw [hlin]
      by_cases hmk : m=k
      . rw [hmk]
        by_cases hgt : R.h k < dot (R.uvec k) x
        . have hs_le : s<=(R.h k - dot (R.uvec k) q) / (dot (R.uvec k) x - dot (R.uvec k) q):=by
            have hle : s<=s1:=min_le_left s1 s2;simpa only [s1,hgt,↓reduceIte] using hle
          have hmul:=(le_div_iff₀ (by linarith [hq_strict_e k])).mp hs_le;linarith
        . push Not at hgt;nlinarith [hq_strict_e k]
      . by_cases hmk1 : m=k1
        . rw [hmk1]
          by_cases hgt : R.h k1 < dot (R.uvec k1) x
          . have hs_le : s<=(R.h k1 - dot (R.uvec k1) q) / (dot (R.uvec k1) x - dot (R.uvec k1) q):=by
             have hle : s<=s2:=min_le_right s1 s2;simpa only [s2,hgt,↓reduceIte] using hle
            have hmul:=(le_div_iff₀ (by linarith [hq_strict_e k1])).mp hs_le;linarith
          . push Not at hgt;nlinarith [hq_strict_e k1]
        . nlinarith [hq_strict_e m,hx_rest m hmk hmk1]
    have hy_strict_new : 0 < L0 w_chord (y - R.P k):=by
      have hlin : L0 w_chord (y - R.P k) =
          (1 - s)*L0 w_chord (q - R.P k)+s*L0 w_chord (x - R.P k):=by
        simp only [y,L0,fS,sdS,fA,sdA,
          smF,smS,sEm];ring
      rw [hlin];have hx_nn : 0<=L0 w_chord (x - R.P k):=hx_new;nlinarith
    rcases min_cases s1 s2 with ⟨hs_eq,_⟩ | ⟨hs_eq,_⟩
    . have hs_s1 : s=s1:=hs_eq
      have hgt : R.h k < dot (R.uvec k) x:=by
        by_contra hle;simp only [hs_s1,s1,hle,↓reduceIte] at hs_lt1;linarith
      have hy_on : dot (R.uvec k) y=R.h k:=by
        have hlin : dot (R.uvec k) y=(1 - s)*dot (R.uvec k) q+s*dot (R.uvec k) x:=by
          simp only [y,dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin,hs_s1];simp only [s1,hgt,↓reduceIte];field_simp [show dot (R.uvec k) x - dot (R.uvec k) q ≠ 0 by linarith [hq_strict_e k]];ring
      obtain ⟨t,ht0,_,ht_eq⟩:=L94 R k hy_C hy_on
      have hcr_le : L0 w_chord (y - R.P k)<=0:=by
        rw [ht_eq];have hcalc : L0 w_chord (R.P k+t • R.edir k - R.P k)=-(t / R.ℓ k)*L0 (R.v k) (R.v k1):=by
          have hv:=R.v_eq_smul k;have h1 : R.P k+t • R.edir k - R.P k=(t / R.ℓ k) • R.v k:=by
            rw [hv,smul_smul,div_mul_cancel₀ _ (nG (R.hℓ_pos k))];simp
          rw [h1];simp only [w_chord,PolyRep.v,k1,k2,L0,smF,smS,sEm,
            fS,sdS];ring
        rw [hcalc];have:=mN (dN ht0 (lL (R.hℓ_pos k))) (lL hcr_pos);linarith
      linarith
    . have hs_s2 : s=s2:=hs_eq
      have hgt : R.h k1 < dot (R.uvec k1) x:=by
        by_contra hle;simp only [hs_s2,s2,hle,↓reduceIte] at hs_lt1;linarith
      have hy_on : dot (R.uvec k1) y=R.h k1:=by
        have hlin : dot (R.uvec k1) y=(1 - s)*dot (R.uvec k1) q+s*dot (R.uvec k1) x:=by
          simp only [y,dot,fA,sdA,smF,smS,sEm];ring
        rw [hlin,hs_s2];simp only [s2,hgt,↓reduceIte];field_simp [show dot (R.uvec k1) x - dot (R.uvec k1) q ≠ 0 by linarith [hq_strict_e k1]];ring
      obtain ⟨t,_,htℓ,ht_eq⟩:=L94 R k1 hy_C hy_on
      have hcr_le : L0 w_chord (y - R.P k)<=0:=by
        rw [ht_eq];have hcalc : L0 w_chord (R.P k1+t • R.edir k1 - R.P k) =
            -((R.ℓ k1 - t) / R.ℓ k1)*L0 (R.v k) (R.v k1):=by
          have hv:=R.v_eq_smul k1;have h1 : R.P k1+t • R.edir k1 - R.P k=R.v k+(t / R.ℓ k1) • R.v k1:=by
            rw [hv,smul_smul,div_mul_cancel₀ _ (nG (R.hℓ_pos k1))];simp only [PolyRep.v,k1];ext <;> simp <;> ring
          rw [h1];have h2 : w_chord=R.v k+R.v k1:=by
            simp only [w_chord,PolyRep.v,k1,k2];ext <;> simp
          rw [h2];simp only [L0,fA,sdA,smF,smS,sEm];field_simp [nG (R.hℓ_pos k1)];ring
        rw [hcalc];have:=mN (dN (by linarith : 0<=R.ℓ k1 - t) (lL (R.hℓ_pos k1))) (lL hcr_pos);linarith
      linarith
 obtain ⟨R',hR'_mem⟩:=L77 hC'_L' hC'_comp hC'_conv hc''_pos hC'_vol
 have hR'_N_lt : R'.N < R.N:=by
  have hmap : ∀ m : Fin R'.N,∃ H ∈ L',H.col=R'.col m /\
      L72 H={x : P2 | dot (R'.uvec m) x<=R'.h m} := hR'_mem
  choose H_of hH_mem _ hH_hp using hmap
  have hH_inj : Function.Injective H_of:=by
    intro m₁ m₂ heq
    have hhp : {x : P2 | dot (R'.uvec m₁) x<=R'.h m₁} = {x : P2 | dot (R'.uvec m₂) x<=R'.h m₂} := by
      rw [<- hH_hp m₁,<- hH_hp m₂,heq]
    have hu1 : L1 (R'.uvec m₁)=1:=by simp only [PolyRep.uvec,L1,c2s2]
    have hu2 : L1 (R'.uvec m₂)=1:=by simp only [PolyRep.uvec,L1,c2s2]
    have hs:=(L93 hu2 (by rw [hu1];norm_num) hhp).1;rw [hu1,sqrt_one,one_smul] at hs;have hcs:=Prod.mk.inj hs;exact R'.hψ_strict.injective (L70 (R'.hψ_mem m₁) (R'.hψ_mem m₂) hcs.1 hcs.2)
  have hidx : ∀ m : Fin R'.N,∃ idx : Fin L'.length,L'.get idx=H_of m:=fun m =>
    List.mem_iff_get.mp (hH_mem m)
  choose idx hidx_eq using hidx
  have hidx_inj : Function.Injective idx:=fun m₁ m₂ heq =>
    hH_inj (by rw [<- hidx_eq m₁,<- hidx_eq m₂,heq])
  have hle : R'.N<=L'.length:=by
    simpa using Fintype.card_le_of_injective idx hidx_inj
  omega
 have hP'_sub : ∀ m : Fin R'.N,P' (R'.col m) ⊆ {x : P2 | dot (R'.uvec m) x<=R'.h m} := by
  intro m
  obtain ⟨H,hHL,hcol,hhp⟩:=hR'_mem m
  change P' (R'.col m) ⊆ {x : P2 | dot (cos (R'.ψ m),sin (R'.ψ m)) x<=R'.h m};rw [<- hhp,<- hcol];simp only [L',List.mem_cons,L_rest,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq] at hHL
  rcases hHL with rfl | ⟨m0,_,rfl⟩
  . simp only [P',↓reduceIte,hHnew_hp];exact inter_subset_right
  . intro x hx
    have hxP : x ∈ P (R.col m0):=by
      simp only [P'] at hx;split_ifs at hx with h
      . rw [h];exact hx.1
      . exact hx
    exact hP_sub m0 hxP
 exact ⟨R',hR'_N_lt,hP'_sub⟩
lemma cap_cut_step {P : Fin 3 -> SP} {C : SP} (R : PolyRep C)
  (hK : ∀ m,IsC (P m)) (hconv : ∀ m,Cvx ℝ (P m))
  (hC_def : C=P 0 ∩ P 1 ∩ P 2)
  {c' : ℝ} (hc' : 0 < c') (hC_vol : vol C=oR c')
  (hP_sub : ∀ m : Fin R.N,P (R.col m) ⊆ {x : P2 | dot (R.uvec m) x<=R.h m})
  (hN4 : 4<=R.N)
  {k : Fin R.N} (hadj : R.col k=R.col (R.nxt k)) :
  let i:=R.col k;let k1:=R.nxt k;let k2:=R.nxt k1;let w_chord:=R.P k2 - R.P k;let Hnew : SP:={x : P2 | 0<=L0 w_chord (x - R.P k)};let P' : Fin 3 -> SP:=fun m => if m=i then P i ∩ Hnew else P m
  let C' : SP:=P' 0 ∩ P' 1 ∩ P' 2
  ∃ (R' : PolyRep C') (c'' T : ℝ),
   R'.N < R.N /\ 0 < T /\ 0 < c'' /\ c''+T=c' /\
   (∀ m,IsC (P' m)) /\ (∀ m,Cvx ℝ (P' m)) /\
   vol C'=oR c'' /\
   (∀ m : Fin R'.N,P' (R'.col m) ⊆ {x : P2 | dot (R'.uvec m) x<=R'.h m}) /\
   (∀ m : Fin 3,vol (L83 P' m)=vol (L83 P m)) /\
   (vol (L82 P i)=vol (L82 P' i)) /\
   (∀ m : Fin 3,m ≠ i -> vol (L82 P m)=vol (L82 P' m)+oR T):=by
 intro i k1 k2 w_chord Hnew P' C'
 obtain ⟨c'',T,hT_pos,hc''_pos,hc''_add,hcr_pos,hC'_eq,hC'_comp,hC'_conv,
  hK',hconv',hC'_vol,hD_eq,hBi_eq,hBm_vol⟩ :=
  cap_cut_tri_vol R hK hconv hC_def hc' hC_vol hP_sub hN4 hadj
 obtain ⟨R',hR'_N_lt,hP'_sub⟩ :=
  cap_cut_polyRep R hP_sub hN4 hcr_pos hc''_pos hC'_eq hC'_comp hC'_conv hC'_vol
 exact ⟨R',c'',T,hR'_N_lt,hT_pos,hc''_pos,hc''_add,hK',hconv',hC'_vol,hP'_sub,
  hD_eq,hBi_eq,hBm_vol⟩
lemma L98 :
  ∀ n : ℕ,∀ {P : Fin 3 -> SP} {C : SP} (R : PolyRep C),R.N=n →
    (∀ m,IsC (P m)) -> (∀ m,Cvx ℝ (P m)) →
    C=P 0 ∩ P 1 ∩ P 2 →
    ∀ {c' : ℝ},0 < c' -> vol C=oR c' →
    (∀ m : Fin R.N,P (R.col m) ⊆ {x : P2 | dot (R.uvec m) x<=R.h m}) →
    ∃ i : Fin 3,∀ j ℓ : Fin 3,i ≠ j -> i ≠ ℓ -> j ≠ ℓ →
      vol (L82 P i) <=
        oR ((sqrt (2*c')+sqrt ((vol (L83 P j)).toReal+(vol (L83 P ℓ)).toReal)) ^ 2):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro P C R hRn hK hconv hC_def c' hc' hC_vol hP_sub
  by_cases hall3 : ∀ c : Fin 3,∃ k : Fin R.N,R.col k=c
  . by_cases hno_adj : ∀ k : Fin R.N,R.col (R.prv k) ≠ R.col k
    . exact polygon_case3_bound R hK hconv hC_def hc' hC_vol hP_sub hall3 hno_adj
    .
      push Not at hno_adj
      obtain ⟨k_adj,hk_adj⟩:=hno_adj
      set k:=R.prv k_adj;have hadj : R.col k=R.col (R.nxt k):=by simp only [k,R.nxt_prv];exact hk_adj
      have hN4 : 4<=R.N:=by
        by_contra hlt;push Not at hlt
        have hN3 : R.N=3:=by have:=R.hN;omega
        have hne : k ≠ R.nxt k:=(R.nxt_ne_self k).symm
        obtain ⟨k2,hk2⟩ : ∃ k2 : Fin R.N,R.col k2 ≠ R.col k:=by
         obtain ⟨c,hc⟩ : ∃ c : Fin 3,c ≠ R.col k:=by
          generalize R.col k=ck;fin_cases ck <;> [exact ⟨1,by decide⟩;exact ⟨0,by decide⟩;exact ⟨0,by decide⟩]
         obtain ⟨k2,hk2⟩:=hall3 c;exact ⟨k2,by rwa [hk2]⟩
        obtain ⟨c3,hc3a,hc3b⟩ : ∃ c3 : Fin 3,c3 ≠ R.col k /\ c3 ≠ R.col k2 :=
         ⟨L78 (R.col k) (R.col k2),L79 hk2.symm,L80 hk2.symm⟩
        obtain ⟨k3,hk3⟩:=hall3 c3
        have h3ne1 : k3 ≠ k:=fun h => hc3a (by rw [<- hk3,h])
        have h3ne2 : k3 ≠ R.nxt k:=fun h => hc3a (by rw [<- hk3,h,<- hadj])
        have h3ne3 : k3 ≠ k2:=fun h => hc3b (by rw [<- hk3,h])
        have h2ne1 : k2 ≠ k:=fun h => hk2 (by rw [h])
        have h2ne2 : k2 ≠ R.nxt k:=fun h => hk2 (by rw [h,<- hadj])
        have hcard : ({k,R.nxt k,k2,k3} : Finset (Fin R.N)).card=4:=by
         rw [Finset.card_insert_of_notMem (by simp [hne,h2ne1.symm,h3ne1.symm]),
          Finset.card_insert_of_notMem (by simp [h2ne2.symm,h3ne2.symm]),
          Finset.card_insert_of_notMem (by simp [h3ne3.symm]),Finset.card_singleton]
        have hle : ({k,R.nxt k,k2,k3} : Finset (Fin R.N)).card<=R.N:=by
         simpa using Finset.card_le_univ ({k,R.nxt k,k2,k3} : Finset (Fin R.N))
        omega
      obtain ⟨R',c'',T,hN_lt,hT_pos,hc''_pos,hc''_add,hK',hconv',hC'_vol,hP'_sub,
        hD_eq,hBi_eq,hBm_vol⟩:=cap_cut_step R hK hconv hC_def hc' hC_vol hP_sub hN4 hadj
      obtain ⟨i0,hi0⟩:=ih R'.N (by omega) R' rfl hK' hconv' rfl hc''_pos hC'_vol hP'_sub
      refine ⟨i0,fun j ℓ hij hiℓ hjℓ => ?_⟩
      have hIH:=hi0 j ℓ hij hiℓ hjℓ;rw [hD_eq j,hD_eq ℓ] at hIH;set S:=(vol (L83 P j)).toReal+(vol (L83 P ℓ)).toReal;have hS_nn : 0<=S:=add_nonneg tRn tRn
      by_cases hi_eq : i0=R.col k
      . have hBi' : vol (L82 P i0) =
          vol (L82 (fun m => if m=R.col k then P (R.col k) ∩ {x : P2 | 0<=L0 (R.P (R.nxt (R.nxt k)) - R.P k) (x - R.P k)} else P m) i0) :=
         hi_eq.symm ▸ hBi_eq
        rw [hBi']
        refine lT hIH (oRL ?_)
        have hsq : sqrt (2*c'')<=sqrt (2*c'):=sQl (by linarith);exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      . rw [hBm_vol i0 hi_eq]
        refine lT (add_le_add hIH le_rfl) ?_
        rw [<- oRa (sQ _) (lL hT_pos)]
        apply oRL
        have hsq : sqrt (2*c'')<=sqrt (2*c'):=sQl (by linarith);have hdiff : (sqrt (2*c')+sqrt S) ^ 2 - (sqrt (2*c'')+sqrt S) ^ 2 =
          2*T+2*sqrt S*(sqrt (2*c') - sqrt (2*c'')):=by
         rw [add_sq,add_sq,sqS (by linarith : 0<=2*c'),sqS (by linarith : 0<=2*c''),sqS hS_nn];linear_combination -2*hc''_add
        have hterm : 0<=2*sqrt S*(sqrt (2*c') - sqrt (2*c'')) :=
         mN (by positivity) (by linarith)
        linarith
  .
    push Not at hall3
    obtain ⟨i,hi_miss⟩:=hall3
    refine ⟨i,fun j ℓ hij hiℓ hjℓ => ?_⟩
    have hBi_eq_C : L82 P i=C:=by
      apply subset_antisymm
      . intro x hxB
        rw [R.mem_C_iff];intro m;exact hP_sub m (L87 (Ne.symm (hi_miss m)) hxB)
      . intro x hxC
        rw [L84];intro m _;rw [hC_def] at hxC;fin_cases m <;> simp_all
    rw [hBi_eq_C,hC_vol]
    apply oRL
    have hS_nn : 0<=sqrt ((vol (L83 P j)).toReal+(vol (L83 P ℓ)).toReal):=sQn _;have hsq : c'<=(sqrt (2*c')) ^ 2:=by rw [sqS (by linarith)];linarith
    nlinarith [sQn (2*c')]
lemma L99 {K : SP} (hK : IsC K) (hC : Cvx ℝ K)
  (hne : K.Nonempty) {x : P2} (hx : x ∉ K) :
  ∃ φ : ℝ,0<=φ /\ φ < 2*PI /\
   hMax K (cos φ,sin φ) < dot (cos φ,sin φ) x:=by
 have hcont : Cnt (fun y : P2 => L1 (y - x)):=by unfold L1;fun_prop
 obtain ⟨y₀,hy0K,hy0min⟩:=hK.exists_isMinOn hne hcont.continuousOn
 set u:=x - y₀;have hu_pos : 0 < L1 u:=by
  by_contra hle;push Not at hle
  have h0 : x=y₀:=by
   have : (x.1 - y₀.1) ^ 2+(x.2 - y₀.2) ^ 2<=0:=hle
   ext <;> nlinarith [sQ (x.1 - y₀.1),sQ (x.2 - y₀.2)]
  exact hx (h0 ▸ hy0K)
 have hsep : ∀ y ∈ K,dot u y<=dot u y₀:=by
  intro y hyK
  by_contra hgt;push Not at hgt
  set d:=y - y₀;have hdot_pos : 0 < dot u d:=by
   simp only [d,dot,fS,sdS] at hgt ⊢;linarith
  set t:=min 1 (dot u d / (L1 d+1));have ht0 : 0 < t:=lt_min one_pos (dP hdot_pos (by unfold L1;positivity));have ht1 : t<=1:=min_le_left _ _;have hpt : (1 - t) • y₀+t • y ∈ K:=hC hy0K hyK (by linarith) (lL ht0) (by ring);have hmin : L1 (y₀ - x)<=L1 ((1 - t) • y₀+t • y - x):=hy0min hpt;have hexp : L1 ((1 - t) • y₀+t • y - x) - L1 (y₀ - x) =
    t*(t*L1 d - 2*dot u d):=by
   simp only [L1,dot,u,d,fS,sdS,fA,sdA,
    smF,smS,sEm];ring
  have htd : t*L1 d<=dot u d:=by
   have hle : t<=dot u d / (L1 d+1):=min_le_right _ _;have h1 : t*(L1 d+1)<=dot u d:=(le_div_iff₀ (by unfold L1;positivity)).mp hle;nlinarith
  have hneg : t*(t*L1 d - 2*dot u d) < 0:=mul_neg_of_pos_of_neg ht0 (by linarith);linarith
 set φ:=L67 u;set r:=sqrt (L1 u);have hr : 0 < r:=sQp.mpr hu_pos;have hu_eq : u=(r*cos φ,r*sin φ):=L69 hu_pos;have hφ_mem:=L68 u
 refine ⟨φ,hφ_mem.1,hφ_mem.2,?_⟩
 have hdot_scale : ∀ z : P2,dot u z=r*dot (cos φ,sin φ) z:=fun z => by
  rw [hu_eq];simp only [dot];ring
 have hgap : dot (cos φ,sin φ) y₀ < dot (cos φ,sin φ) x:=by
  have h1 : dot u x - dot u y₀=L1 u:=by
   simp only [u,dot,L1,fS,sdS];ring
  rw [hdot_scale x,hdot_scale y₀] at h1;nlinarith
 have hle : hMax K (cos φ,sin φ)<=dot (cos φ,sin φ) y₀:=by
  apply csSup_le (hne.image _)
  rintro _ ⟨y,hyK,rfl⟩
  have h1:=hsep y hyK;rw [hdot_scale y,hdot_scale y₀] at h1;exact le_of_mul_le_mul_left h1 hr
 linarith
lemma L100 {K : Fin 3 -> SP}
  (hK : ∀ i,IsC (K i)) (hconv : ∀ i,Cvx ℝ (K i))
  {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 < c)
  (hKA : ∀ i,vol (K i)=oR a)
  (hKB : ∀ i j,i ≠ j -> vol (K i ∩ K j)=oR b)
  (hKC : vol (K 0 ∩ K 1 ∩ K 2)=oR c) :
  b<=(sqrt (2*(a - 2*b+c))+sqrt (2*c)) ^ 2:=by
 have hKne : ∀ i,(K i).Nonempty:=fun i => by
  obtain ⟨O,hO⟩:=L19 (hconv i)
    (by rw [hKA i];exact oRp.mpr (by linarith))
  exact ⟨O,interior_subset hO⟩
 set dir : (n : ℕ) -> Fin (2 ^ (n+2)) -> P2:=fun n k =>
  (cos (2*PI*k.val / (2 ^ (n+2) : ℝ)),
   sin (2*PI*k.val / (2 ^ (n+2) : ℝ)))
 set Pn : ℕ -> Fin 3 -> SP:=fun n i =>
  ⋂ k : Fin (2 ^ (n+2)),{x : P2 | dot (dir n k) x<=hMax (K i) (dir n k)}
 set Cn : ℕ -> SP:=fun n => Pn n 0 ∩ Pn n 1 ∩ Pn n 2
 have hK_sub_Pn : ∀ n i,K i ⊆ Pn n i:=fun n i x hx => by
  simp only [Pn,mem_iInter];intro k;exact L73 (hK i) (dir n k) hx
 have hPn_conv : ∀ n i,Cvx ℝ (Pn n i):=fun n i =>
  convex_iInter fun k => L10 _ _ _
 have hPn_comp : ∀ n i,IsC (Pn n i):=by
  intro n i
  have hcl : IsClosed (Pn n i):=isClosed_iInter fun k =>
    isClosed_le (by unfold dot;fun_prop) cC
  have hpow : 0 < 2 ^ n:=Nat.two_pow_pos n;have h4 : 2 ^ (n+2)=4*2 ^ n:=by ring
  let k0 : Fin (2 ^ (n+2)):=⟨0,by omega⟩;let k1 : Fin (2 ^ (n+2)):=⟨2 ^ n,by omega⟩;let k2 : Fin (2 ^ (n+2)):=⟨2*2 ^ n,by omega⟩;let k3 : Fin (2 ^ (n+2)):=⟨3*2 ^ n,by omega⟩;have hd0 : dir n k0=(1,0):=by simp [dir,k0]
  have hd1 : dir n k1=(0,1):=by
    have harg : 2*PI*((2 ^ n : ℕ) : ℝ) / (2 ^ (n+2) : ℝ)=PI / 2:=by
      rw [cPw,cON,pow_add];norm_num;field_simp;ring
    simp only [dir,k1,harg,cos_pi_div_two,sin_pi_div_two]
  have hd2 : dir n k2=(-1,0):=by
    have harg : 2*PI*((2*2 ^ n : ℕ) : ℝ) / (2 ^ (n+2) : ℝ)=PI:=by
      rw [cast_mul,cPw,cON,pow_add];norm_num;field_simp;ring
    simp only [dir,k2,harg,cos_pi,sin_pi]
  have hd3 : dir n k3=(0,-1):=by
    have harg : 2*PI*((3*2 ^ n : ℕ) : ℝ) / (2 ^ (n+2) : ℝ)=PI+PI / 2:=by
      rw [cast_mul,cPw,cON,pow_add];norm_num;field_simp;ring
    simp only [dir,k3,harg,cos_add_pi_div_two,sin_add_pi_div_two,sin_pi,
      cos_pi,neg_zero]
  have hsub_box : Pn n i ⊆
      Icc (-hMax (K i) (-1,0)) (hMax (K i) (1,0)) ×ˢ Icc (-hMax (K i) (0,-1)) (hMax (K i) (0,1)):=by
    intro x hx
    rw [mem_iInter] at hx;have h0:=hx k0;have h1:=hx k1;have h2:=hx k2;have h3:=hx k3;simp only [hd0,hd1,hd2,hd3,dot,mOp] at h0 h1 h2 h3;exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub_box
 have hPn_anti : ∀ i,Antitone (fun n => Pn n i):=by
  intro i
  refine antitone_nat_of_succ_le fun n x hx => ?_
  simp only [Pn,mem_iInter] at hx ⊢
  intro k
  have hk2 : 2*k.val < 2 ^ (n+1+2):=by
    have hpow : 2 ^ (n+1+2)=2 ^ (n+2)*2:=by
      rw [show n+1+2=(n+2)+1 by omega,pow_succ]
    have:=k.isLt;omega
  have hdir : dir (n+1) ⟨2*k.val,hk2⟩=dir n k:=by
    simp only [dir];have harg : 2*PI*((2*k.val : ℕ) : ℝ) / (2 ^ (n+1+2) : ℝ) =
       2*PI*(k.val : ℝ) / (2 ^ (n+2) : ℝ):=by
      have hpow : (2 ^ (n+1+2) : ℝ)=(2 ^ (n+2) : ℝ)*2:=by
       rw [show n+1+2=(n+2)+1 by omega,pow_succ]
      rw [cast_mul,cON,hpow];field_simp
    rw [harg]
  have h:=hx ⟨2*k.val,hk2⟩;rwa [hdir] at h
 have hPn_iInter : ∀ i,(⋂ n : ℕ,Pn n i)=K i:=by
  intro i;apply subset_antisymm _ (subset_iInter fun n => hK_sub_Pn n i)
  intro x hx
  by_contra hnot
  obtain ⟨φ,hφ0,hφ2π,hsep⟩:=L99 (hK i) (hconv i) (hKne i) hnot
  set f : ℝ -> ℝ:=fun ψ => hMax (K i) (cos ψ,sin ψ) - dot (cos ψ,sin ψ) x
  have hf_cont : Cnt f:=by
    have hu : Cnt (fun ψ : ℝ => (cos ψ,sin ψ)):=by fun_prop
    exact ((L75 (hK i) (hKne i)).comp hu).sub (by unfold dot;fun_prop)
  have hf_neg : f φ < 0:=by simp only [f];linarith
  obtain ⟨δ,hδ_pos,hδ_neg⟩:=Metric.continuousAt_iff.mp (hf_cont.continuousAt (x:=φ)) (-f φ / 2) (by linarith)
  obtain ⟨n,hn⟩:=exists_nat_gt (2*PI / δ)
  have hstep : 2*PI / (2 ^ (n+2) : ℝ) < δ:=by
    have hpow_gt : (n : ℝ) < (2 ^ (n+2) : ℝ):=by
      have h1 : n < 2 ^ (n+2):=lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
      exact_mod_cast h1
    have hpos : (0 : ℝ) < 2 ^ (n+2):=by positivity
    rw [div_lt_iff₀ hpos];have hn':=(div_lt_iff₀ hδ_pos).mp hn;nlinarith
  set M : ℕ:=2 ^ (n+2);have hM_pos : (0 : ℝ) < (M : ℝ):=by positivity
  set t : ℝ:=φ*(M : ℝ) / (2*PI);have ht0 : 0<=t:=by positivity
  have htM : t < (M : ℝ):=by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2*PI)];nlinarith
  set k : ℕ:=Nat.floor t;have hk_lt : k < M:=by
    have : (k : ℝ)<=t:=Nat.floor_le ht0;have : (k : ℝ) < (M : ℝ):=lt_of_le_of_lt this htM
    exact_mod_cast this
  set ψ:=2*PI*(k : ℝ) / (M : ℝ);have hdist : dist ψ φ < δ:=by
    rw [dEq,abs_lt];have h1 : (k : ℝ)<=t:=Nat.floor_le ht0;have h2 : t < (k : ℝ)+1:=Nat.lt_floor_add_one t;have hψ_le : ψ<=φ:=by
      simp only [ψ];rw [div_le_iff₀ hM_pos];have:=(le_div_iff₀ (by positivity : (0 : ℝ) < 2*PI)).mp h1;nlinarith
    have hφ_lt : φ - ψ < 2*PI / (M : ℝ):=by
      have h2':=(div_lt_iff₀ (by positivity : (0 : ℝ) < 2*PI)).mp h2;have hcalc : φ - ψ=(t - k)*(2*PI / (M : ℝ)):=by
       simp only [ψ,t];field_simp [nG hM_pos,nG pi_pos]
      rw [hcalc];have hpos_step : 0 < 2*PI / (M : ℝ):=by positivity
      nlinarith
    have hstep' : 2*PI / (M : ℝ) < δ:=by simpa only [M,cPw,cON] using hstep
    exact ⟨by linarith,by linarith⟩
  have hfψ:=hδ_neg hdist;rw [dEq,abs_lt] at hfψ;have hfψ_neg : f ψ < 0:=by linarith
  have hx_n:=mem_iInter.mp hx n;rw [mem_iInter] at hx_n;have hx_k:=hx_n ⟨k,hk_lt⟩;have hdir_eq : dir n ⟨k,hk_lt⟩=(cos ψ,sin ψ):=by
    simp only [dir,ψ,M,cPw,cON]
  rw [hdir_eq] at hx_k;simp only [f,mOp] at hfψ_neg hx_k;linarith
 have hlim_P : ∀ i : Fin 3,Filter.Tendsto (fun n => (vol (Pn n i)).toReal) Filter.atTop (nhds a):=by
  intro i
  have ht : Filter.Tendsto (fun n => vol (Pn n i)) Filter.atTop (nhds (vol (K i))):=by
    rw [<- hPn_iInter i];exact tendsto_measure_iInter_atTop (fun n => (hPn_comp n i).measurableSet.nullMeasurableSet)
      (hPn_anti i) ⟨0,ne_of_lt (hPn_comp 0 i).measure_lt_top⟩
  rw [hKA i] at ht;have ht2:=(ENNReal.continuousAt_toReal oRT).tendsto.comp ht;simpa [Function.comp_def,toReal_ofReal (show 0<=a by linarith)] using ht2
 have hlim_B : ∀ i : Fin 3,Filter.Tendsto (fun n => (vol (L82 (Pn n) i)).toReal) Filter.atTop (nhds b):=by
  intro i
  obtain ⟨j,ℓ,hij,hiℓ,hjℓ⟩ : ∃ j ℓ : Fin 3,i ≠ j /\ i ≠ ℓ /\ j ≠ ℓ:=by
    fin_cases i
    . exact ⟨1,2,by decide,by decide,by decide⟩
    . exact ⟨0,2,by decide,by decide,by decide⟩
    . exact ⟨0,1,by decide,by decide,by decide⟩
  have hBi_eq : ∀ n,L82 (Pn n) i=Pn n j ∩ Pn n ℓ:=fun n => L86 hij hiℓ hjℓ
  have hBi_inter : (⋂ n : ℕ,L82 (Pn n) i)=K j ∩ K ℓ:=by
    ext x;simp only [hBi_eq,mem_iInter,mem_inter_iff]
    constructor
    . intro h;exact ⟨by rw [<- hPn_iInter j,mem_iInter];exact fun n => (h n).1,
       by rw [<- hPn_iInter ℓ,mem_iInter];exact fun n => (h n).2⟩
    . intro ⟨h1,h2⟩ n;rw [<- hPn_iInter j,mem_iInter] at h1;rw [<- hPn_iInter ℓ,mem_iInter] at h2
      exact ⟨h1 n,h2 n⟩
  have ht : Filter.Tendsto (fun n => vol (L82 (Pn n) i)) Filter.atTop (nhds (vol (K j ∩ K ℓ))):=by
    rw [<- hBi_inter];exact tendsto_measure_iInter_atTop
      (fun n => (L88 (hPn_comp n) i).measurableSet.nullMeasurableSet)
      (fun m n hmn => by rw [hBi_eq m,hBi_eq n];exact inter_subset_inter (hPn_anti j hmn) (hPn_anti ℓ hmn))
      ⟨0,ne_of_lt (L88 (hPn_comp 0) i).measure_lt_top⟩
  rw [hKB j ℓ hjℓ] at ht;have ht2:=(ENNReal.continuousAt_toReal oRT).tendsto.comp ht;simpa [Function.comp_def,toReal_ofReal (lL hb)] using ht2
 have hlim_C : Filter.Tendsto (fun n => (vol (Cn n)).toReal) Filter.atTop (nhds c):=by
  have hCn_inter : (⋂ n : ℕ,Cn n)=K 0 ∩ K 1 ∩ K 2:=by
    ext x;simp only [Cn,mem_iInter,mem_inter_iff]
    constructor
    . intro h
      exact ⟨⟨by rw [<- hPn_iInter 0,mem_iInter];exact fun n => (h n).1.1,
       by rw [<- hPn_iInter 1,mem_iInter];exact fun n => (h n).1.2⟩,
       by rw [<- hPn_iInter 2,mem_iInter];exact fun n => (h n).2⟩
    . intro ⟨⟨h0,h1⟩,h2⟩ n
      rw [<- hPn_iInter 0,mem_iInter] at h0;rw [<- hPn_iInter 1,mem_iInter] at h1;rw [<- hPn_iInter 2,mem_iInter] at h2;exact ⟨⟨h0 n,h1 n⟩,h2 n⟩
  have hCn_comp : ∀ n,IsC (Cn n):=fun n =>
    ((hPn_comp n 0).inter_right (hPn_comp n 1).isClosed).inter_right (hPn_comp n 2).isClosed
  have ht : Filter.Tendsto (fun n => vol (Cn n)) Filter.atTop (nhds (vol (K 0 ∩ K 1 ∩ K 2))):=by
    rw [<- hCn_inter];exact tendsto_measure_iInter_atTop
      (fun n => (hCn_comp n).measurableSet.nullMeasurableSet)
      (fun m n hmn => inter_subset_inter (inter_subset_inter (hPn_anti 0 hmn) (hPn_anti 1 hmn)) (hPn_anti 2 hmn))
      ⟨0,ne_of_lt (hCn_comp 0).measure_lt_top⟩
  rw [hKC] at ht;have ht2:=(ENNReal.continuousAt_toReal oRT).tendsto.comp ht;simpa [Function.comp_def,toReal_ofReal (lL hc)] using ht2
 have hlim_D : ∀ i : Fin 3,Filter.Tendsto (fun n => (vol (L83 (Pn n) i)).toReal) Filter.atTop (nhds (a - 2*b+c)):=by
  intro i
  obtain ⟨j,ℓ,hij,hiℓ,hjℓ⟩ : ∃ j ℓ : Fin 3,i ≠ j /\ i ≠ ℓ /\ j ≠ ℓ:=by
    fin_cases i
    . exact ⟨1,2,by decide,by decide,by decide⟩
    . exact ⟨0,2,by decide,by decide,by decide⟩
    . exact ⟨0,1,by decide,by decide,by decide⟩
  have hD_ie : ∀ n,(vol (L83 (Pn n) i)).toReal =
      (vol (Pn n i)).toReal - (vol (L82 (Pn n) ℓ)).toReal -
       (vol (L82 (Pn n) j)).toReal+(vol (Cn n)).toReal:=by
    intro n
    have hBi_eq : L82 (Pn n) ℓ=Pn n i ∩ Pn n j:=L86 hiℓ.symm hjℓ.symm hij;have hBj_eq : L82 (Pn n) j=Pn n i ∩ Pn n ℓ:=L86 hij.symm hjℓ hiℓ;have hDi_eq : L83 (Pn n) i=Pn n i \ (Pn n j ∪ Pn n ℓ):=D_of_eq_diff hij hiℓ hjℓ;have hC_eq3 : (Pn n i ∩ Pn n j) ∩ (Pn n i ∩ Pn n ℓ)=Cn n:=by
      ext x;simp only [Cn,mem_inter_iff]
      fin_cases i <;> fin_cases j <;> fin_cases ℓ <;> simp_all <;> tauto
    have hm1 : MeaS (Pn n i ∩ Pn n j):=(hPn_comp n i).measurableSet.inter (hPn_comp n j).measurableSet;have hm2 : MeaS (Pn n i ∩ Pn n ℓ):=(hPn_comp n i).measurableSet.inter (hPn_comp n ℓ).measurableSet;have hmU : MeaS (Pn n j ∪ Pn n ℓ):=(hPn_comp n j).measurableSet.union (hPn_comp n ℓ).measurableSet;have h1 : vol (Pn n i ∩ (Pn n j ∪ Pn n ℓ))+vol (Cn n) =
       vol (L82 (Pn n) ℓ)+vol (L82 (Pn n) j):=by
      rw [inter_union_distrib_left,<- hC_eq3,measure_union_add_inter _ hm2,hBi_eq,hBj_eq]
    have h2 : vol (Pn n i ∩ (Pn n j ∪ Pn n ℓ))+vol (L83 (Pn n) i)=vol (Pn n i):=by
      rw [hDi_eq];exact measure_inter_add_sdiff (Pn n i) hmU
    have hfP : vol (Pn n i) ≠ ⊤ := ne_of_lt (hPn_comp n i).measure_lt_top;have hfU : vol (Pn n i ∩ (Pn n j ∪ Pn n ℓ)) ≠ ⊤ := ne_top_of_le_ne_top hfP (mM inter_subset_left);have hfD : vol (L83 (Pn n) i) ≠ ⊤ := by rw [hDi_eq];exact ne_top_of_le_ne_top hfP (mM sdiff_subset)
    have hfB1 : vol (L82 (Pn n) ℓ) ≠ ⊤ := ne_of_lt (L88 (hPn_comp n) ℓ).measure_lt_top;have hfB2 : vol (L82 (Pn n) j) ≠ ⊤ := ne_of_lt (L88 (hPn_comp n) j).measure_lt_top;have hfC : vol (Cn n) ≠ ⊤ := ne_top_of_le_ne_top hfB1 (by rw [<- hC_eq3,hBi_eq];exact mM inter_subset_left);have hr1:=congr_arg ENNReal.toReal h1;have hr2:=congr_arg ENNReal.toReal h2;rw [toReal_add hfU hfC,toReal_add hfB1 hfB2] at hr1;rw [toReal_add hfU hfD] at hr2;linarith
  simp_rw [hD_ie];have ht:=(((hlim_P i).sub (hlim_B ℓ)).sub (hlim_B j)).add hlim_C;simpa [show a - b - b+c=a - 2*b+c by ring] using ht
 have hpoly_n : ∀ n : ℕ,∃ i : Fin 3,∀ j ℓ : Fin 3,i ≠ j -> i ≠ ℓ -> j ≠ ℓ →
    (vol (L82 (Pn n) i)).toReal <=
      (sqrt (2*(vol (Cn n)).toReal) +
       sqrt ((vol (L83 (Pn n) j)).toReal+(vol (L83 (Pn n) ℓ)).toReal)) ^ 2:=by
  intro n
  set L_n : List TaggedHP :=
    (List.finRange 3).flatMap fun m =>
      (List.finRange (2 ^ (n+2))).map fun k => ⟨dir n k,hMax (K m) (dir n k),m⟩
  have hCn_L : Cn n = ⋂ H ∈ L_n,L72 H:=by
    ext x;simp only [Cn,Pn,mem_inter_iff,mem_iInter,L_n,List.mem_flatMap,List.mem_finRange,
      true_and,List.mem_map,forall_exists_index,L72,mOp]
    constructor
    . rintro ⟨⟨h0,h1⟩,h2⟩ H m k rfl
      fin_cases m <;> [exact h0 k;exact h1 k;exact h2 k]
    . intro h
      exact ⟨⟨fun k => h _ 0 k rfl,fun k => h _ 1 k rfl⟩,fun k => h _ 2 k rfl⟩
  have hCn_comp : IsC (Cn n) :=
    ((hPn_comp n 0).inter_right (hPn_comp n 1).isClosed).inter_right (hPn_comp n 2).isClosed
  have hCn_conv : Cvx ℝ (Cn n):=((hPn_conv n 0).inter (hPn_conv n 1)).inter (hPn_conv n 2);have hCn_fin : vol (Cn n) ≠ ⊤ := ne_of_lt hCn_comp.measure_lt_top;have hCn_ge : oR c<=vol (Cn n):=by
    rw [<- hKC];exact mM (inter_subset_inter (inter_subset_inter (hK_sub_Pn n 0) (hK_sub_Pn n 1)) (hK_sub_Pn n 2))
  set cn:=(vol (Cn n)).toReal;have hcn_pos : 0 < cn:=lt_of_lt_of_le hc (by
    rw [<- oRt hCn_fin] at hCn_ge;exact (oRI tRn).mp hCn_ge)
  have hCn_vol : vol (Cn n)=oR cn:=(oRt hCn_fin).symm
  obtain ⟨R,hR_mem⟩:=L77 hCn_L hCn_comp hCn_conv hcn_pos hCn_vol
  have hPn_sub_R : ∀ m : Fin R.N,Pn n (R.col m) ⊆ {x : P2 | dot (R.uvec m) x<=R.h m} := by
    intro m
    obtain ⟨H,hHL,hcol,hhp⟩:=hR_mem m
    change Pn n (R.col m) ⊆ {x : P2 | dot (cos (R.ψ m),sin (R.ψ m)) x<=R.h m};rw [<- hhp,<- hcol];simp only [L_n,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map] at hHL
    obtain ⟨c0,k0,rfl⟩:=hHL
    intro x hx;rw [mem_iInter] at hx;exact hx k0
  obtain ⟨i,hi⟩:=L98 R.N R rfl (hPn_comp n) (hPn_conv n) rfl hcn_pos hCn_vol hPn_sub_R
  refine ⟨i,fun j ℓ hij hiℓ hjℓ => ?_⟩
  have h1:=hi j ℓ hij hiℓ hjℓ;have hfB : vol (L82 (Pn n) i) ≠ ⊤ := ne_of_lt (L88 (hPn_comp n) i).measure_lt_top;rw [<- oRt hfB] at h1;exact (oRI (sQ _)).mp h1
 choose i_seq hi_seq using hpoly_n
 have hpigeon : ∃ i0 : Fin 3,∀ N : ℕ,∃ n : ℕ,N<=n /\ i_seq n=i0:=by
  by_contra hall;push Not at hall
  choose N_of hN_of using hall
  set M:=max (N_of 0) (max (N_of 1) (N_of 2));have h0:=hN_of 0 M (le_max_left _ _);have h1:=hN_of 1 M (lT (le_max_left _ _) (le_max_right _ _));have h2:=hN_of 2 M (lT (le_max_right _ _) (le_max_right _ _))
  match hM : i_seq M with
  | 0 => exact h0 hM
  | 1 => exact h1 hM
  | 2 => exact h2 hM
 obtain ⟨i0,hi0_freq⟩:=hpigeon
 obtain ⟨j0,ℓ0,hij,hiℓ,hjℓ⟩ : ∃ j ℓ : Fin 3,i0 ≠ j /\ i0 ≠ ℓ /\ j ≠ ℓ:=by
  fin_cases i0
  . exact ⟨1,2,by decide,by decide,by decide⟩
  . exact ⟨0,2,by decide,by decide,by decide⟩
  . exact ⟨0,1,by decide,by decide,by decide⟩
 set RHS_n : ℕ -> ℝ:=fun n =>
  (sqrt (2*(vol (Cn n)).toReal) +
    sqrt ((vol (L83 (Pn n) j0)).toReal+(vol (L83 (Pn n) ℓ0)).toReal)) ^ 2
 set RHS_lim : ℝ:=(sqrt (2*c)+sqrt (2*(a - 2*b+c))) ^ 2;have hlim_RHS : Filter.Tendsto RHS_n Filter.atTop (nhds RHS_lim):=by
  have h1 : Filter.Tendsto (fun n => sqrt (2*(vol (Cn n)).toReal)) Filter.atTop (nhds (sqrt (2*c))) :=
    (continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hlim_C)
  have h2 : Filter.Tendsto (fun n => sqrt ((vol (L83 (Pn n) j0)).toReal+(vol (L83 (Pn n) ℓ0)).toReal))
      Filter.atTop (nhds (sqrt (2*(a - 2*b+c)))):=by
    have hsum:=(hlim_D j0).add (hlim_D ℓ0);rw [show (a - 2*b+c)+(a - 2*b+c)=2*(a - 2*b+c) by ring] at hsum;exact (continuous_sqrt.tendsto _).comp hsum
  exact (h1.add h2).pow 2
 suffices h : b<=RHS_lim by
  calc b<=RHS_lim:=h
    _ = (sqrt (2*(a - 2*b+c))+sqrt (2*c)) ^ 2:=by simp only [RHS_lim];ring
 by_contra hgt;push Not at hgt
 set ε:=(b - RHS_lim) / 3;have hε : 0 < ε:=by simp only [ε];linarith
 obtain ⟨N1,hN1⟩:=Metric.tendsto_atTop.mp (hlim_B i0) ε hε
 obtain ⟨N2,hN2⟩:=Metric.tendsto_atTop.mp hlim_RHS ε hε
 obtain ⟨n,hn_ge,hn_i⟩:=hi0_freq (max N1 N2)
 have hB_close:=hN1 n (lT (le_max_left _ _) hn_ge);have hR_close:=hN2 n (lT (le_max_right _ _) hn_ge);rw [dEq,abs_lt] at hB_close hR_close;have hle_n:=hi_seq n j0 ℓ0 (hn_i ▸ hij) (hn_i ▸ hiℓ) hjℓ;rw [hn_i] at hle_n;change (vol (L82 (Pn n) i0)).toReal<=RHS_n n at hle_n;simp only [ε] at hB_close hR_close;linarith
theorem main_proof :
   ∀ a b : ℝ,0 < b -> b < a →
    IsLeast (OMA.S_mo_93008.tripleValues a b) (OMA.S_mo_93008.minValue a b):=by
 intro a b hb hba
 refine ⟨L22 hb hba,?_⟩
 rintro x ⟨A,hconv,hA,hAB,rfl⟩
 set c : ℝ:=(vol (A 0 ∩ A 1 ∩ A 2)).toReal;have hc_nn : 0<=c:=tRn;unfold OMA.S_mo_93008.minValue
 split_ifs with h1 h2
 . exact hc_nn
 .
   push Not at h1;have hfin_C : vol (A 0 ∩ A 1 ∩ A 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hAB 0 1 (by decide)];exact oRT)
      (mM inter_subset_left)
   have hc_pos : 0 < c:=by
    rcases eL hc_nn with h0 | hpos
    . exfalso
      have hvol0 : vol (A 0 ∩ A 1 ∩ A 2)=0:=by
       have h0' : (vol (A 0 ∩ A 1 ∩ A 2)).toReal=0:=h0.symm;rw [<- oRt hfin_C,h0',oR0]
      linarith [lower_c0 hb hba hconv hA hAB hvol0]
    . exact hpos
   set K : Fin 3 -> SP:=fun i => closure (A i)
   have hKc : ∀ i,Cvx ℝ (K i):=fun i => (hconv i).closure
   have hKcomp : ∀ i,IsC (K i):=fun i =>
    L21 (hconv i)
      (by rw [hA i];exact oRp.mpr (by linarith))
      (by rw [hA i];exact ofReal_lt_top)
   have hae : ∀ i,(A i : SP) =ᵐ[vol] K i:=fun i => L18 (hconv i)
   have hKA : ∀ i,vol (K i)=oR a:=fun i => by rw [<- measure_congr (hae i),hA i]
   have hKB : ∀ i j,i ≠ j -> vol (K i ∩ K j)=oR b:=fun i j hij => by
    rw [<- measure_congr ((hae i).inter (hae j)),hAB i j hij]
   have hKC : vol (K 0 ∩ K 1 ∩ K 2)=oR c:=by
    rw [<- measure_congr (((hae 0).inter (hae 1)).inter (hae 2))];exact (oRt hfin_C).symm
   have hd_nn : 0<=a - 2*b+c :=
    (L23 hconv hb hba hA hAB 0 1 2 (by decide) (by decide) (by decide)).2
   have hsq:=L100 hKcomp hKc hb hba hc_pos hKA hKB hKC;exact L24 hb hba h1 h2 hc_nn hd_nn hsq
 .
   have hd_nn : 0<=a - 2*b+c :=
    (L23 hconv hb hba hA hAB 0 1 2 (by decide) (by decide) (by decide)).2
   linarith
end MO93008

theorem OMA.solution : type_of% @OMA.S_mo_93008.main := MO93008.main_proof
