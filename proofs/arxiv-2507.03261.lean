import OMAStatements.S_arxiv_2507_03261
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Convert
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Push
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
/- Whole-root proof. Definition: @AkiRA-COM-FP PR70118.
Sources and the new argument are credited in the PR body. -/
abbrev xt0 : type_of% @Nat.cast_nonneg := @Nat.cast_nonneg
abbrev xt1 : type_of% @mul_le_mul_of_nonneg_left := @mul_le_mul_of_nonneg_left
abbrev xt2 : type_of% @mul_le_mul_of_nonneg_right := @mul_le_mul_of_nonneg_right
abbrev xt3 : type_of% @Finset.sum_congr := @Finset.sum_congr
abbrev xt4 : type_of% @Finset.sum_nonneg := @Finset.sum_nonneg
abbrev xt5 : type_of% @mul_nonneg := @mul_nonneg
abbrev xz1(α:Sort _):=DecidableEq α
abbrev xz2{α β:Sort _}(r:α→β→Prop):=DecidableRel r
abbrev xz4(α:Type*):=Fintype α
abbrev xz5(α:Type*):=Finset α
abbrev xz6(α:Type*):=SimpleGraph α
open scoped Classical
namespace W0
open Finset
variable {α β ι:Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
 [Fintype ι] [DecidableEq ι]
def mass (w:α→ ℝ) (R:Finset α):ℝ:=∑ a∈ R,w a
def qb (g:α→ β) (R:Finset α) (b:β):Finset α:=
 R.filter (fun a=> g a= b)
def qBo (g:α→ β) (w:α→ ℝ) (F R:Finset α):ℝ:=
 ∑ b,max 0 (2*mass w (qb g R b) - mass w (qb g F b))
def qGM (T:ι→ Finset α) (R:Finset α):Finset ι:=
 univ.filter (fun i=> (R ∩ T i).Nonempty)
def qAY (T:ι→ Finset α) (c:ι→ ℝ) (R:Finset α):ℝ:=
 ∑ i∈ qGM T R,c i
noncomputable abbrev qBM {w:α→ ℝ} (hw:∀ a,0≤ w a) (R:Finset α):
  0≤ mass w R:=xt4 (fun a _=> hw a)
noncomputable abbrev qFm {w:α→ ℝ} (hw:∀ a,0≤ w a) {R S:Finset α}
  (h:R⊆ S):mass w R≤ mass w S:=
 Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _=> hw a)
noncomputable abbrev qJO (g:α→ β) {R S:Finset α} (h:R⊆ S) (b:β):
  qb g R b⊆ qb g S b:=by
 intro a ha
 obtain ⟨ha,hg⟩:=mem_filter.mp ha
 exact mem_filter.mpr ⟨h ha,hg⟩
noncomputable abbrev qw (g:α→ β) (w:α→ ℝ) (R:Finset α):
  (∑ b,mass w (qb g R b))= mass w R:=by
 simp only [mass,qb,Finset.sum_filter]
 rw [Finset.sum_comm]
 simp
noncomputable abbrev qJg (g:α→ β) {w:α→ ℝ} (hw:∀ a,0≤ w a)
  (F:Finset α):qBo g w F F= mass w F:=by
 unfold qBo
 have h:∀ b,max 0 (2*mass w (qb g F b) - mass w (qb g F b))=
   mass w (qb g F b):=by
  intro b
  have hp:=qBM hw (qb g F b)
  rw [show 2*mass w (qb g F b) - mass w (qb g F b)=
   mass w (qb g F b) by ring]
  exact max_eq_right hp
 simp_rw [h]
 exact qw g w F
noncomputable abbrev qHQ (g:α→ β) {w:α→ ℝ} (hw:∀ a,0≤ w a)
  {F R:Finset α} (hR:R⊆ F):qBo g w F R≤ mass w R:=by
 rw [← qw g w R]
 apply Finset.sum_le_sum
 intro b _
 apply max_le
 ·
  exact qBM hw _
 ·
  have hm:=qFm hw (qJO g hR b)
  linarith
noncomputable abbrev qJf (g:α→ β) {w:α→ ℝ} (hw:∀ a,0≤ w a)
  (F:Finset α) {R S:Finset α} (hS:S⊆ R):
  qBo g w F R≤ qBo g w F S+2*(mass w R - mass w S):=by
 have hpoint:∀ b,
   max 0 (2*mass w (qb g R b) - mass w (qb g F b))≤ 
    max 0 (2*mass w (qb g S b) - mass w (qb g F b))+
     2*(mass w (qb g R b) - mass w (qb g S b)):=by
  intro b
  have hmono:=qFm hw (qJO g hS b)
  have hzero:0≤ max 0 (2*mass w (qb g S b) - mass w (qb g F b)):=
   le_max_left _ _
  have hright:2*mass w (qb g S b) - mass w (qb g F b)≤ 
    max 0 (2*mass w (qb g S b) - mass w (qb g F b)):=
   le_max_right _ _
  apply max_le<;> linarith
 have hs:=Finset.sum_le_sum (s:=(univ:Finset β)) (fun b _=> hpoint b)
 simpa only [qBo,Finset.sum_add_distrib,← Finset.mul_sum,
  Finset.sum_sub_distrib,qw] using hs
noncomputable abbrev qDc (g:α→ β) (w:α→ ℝ) (hw:∀ a,0≤ w a) (F R:Finset α)
  (b:β) (hb:2*mass w (qb g R b)≤ mass w (qb g F b)):
  qBo g w F (R \ qb g R b)= qBo g w F R:=by
 apply xt3 rfl
 intro b' _
 by_cases he:b'= b
 ·
  subst b'
  have hf:qb g (R \ qb g R b) b=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro a ha
   obtain ⟨haDiff,hgb⟩:=mem_filter.mp ha
   obtain ⟨haR,hnot⟩:=mem_sdiff.mp haDiff
   exact hnot (mem_filter.mpr ⟨haR,hgb⟩)
  rw [hf]
  have hempty:mass w (∅:Finset α)=0:=by simp [mass]
  rw [hempty,mul_zero,zero_sub]
  have hR:=qBM hw (qb g F b)
  rw [max_eq_left (by change -mass w (qb g F b)≤ 0; linarith),
   max_eq_left (by linarith)]
 ·
  have hf:qb g (R \ qb g R b) b'= qb g R b':=by
   ext a
   simp only [qb,mem_filter,mem_sdiff]
   constructor
   ·
    exact fun h=> ⟨h.1.1,h.2⟩
   ·
    intro h
    refine ⟨⟨h.1,?_⟩,h.2⟩
    intro hc
    exact he (h.2.symm.trans hc.2)
  rw [hf]
noncomputable abbrev qIP (T:ι→ Finset α) {R S:Finset α} (h:S⊆ R):
  qGM T S⊆ qGM T R:=by
 intro i hi
 obtain ⟨a,ha⟩:=(mem_filter.mp hi).2
 obtain ⟨haS,haT⟩:=mem_inter.mp ha
 exact mem_filter.mpr ⟨mem_univ _,a,mem_inter.mpr ⟨h haS,haT⟩⟩
noncomputable abbrev qJx (T:ι→ Finset α) {c:ι→ ℝ} (hc:∀ i,0≤ c i)
  (R:Finset α):0≤ qAY T c R:=
 xt4 (fun i _=> hc i)
noncomputable abbrev qKz (T:ι→ Finset α) {c:ι→ ℝ} (hc:∀ i,0≤ c i)
  {R S:Finset α} (h:S⊆ R):qAY T c S≤ qAY T c R:=
 Finset.sum_le_sum_of_subset_of_nonneg (qIP T h) (fun i _ _=> hc i)
noncomputable abbrev qKy (T:ι→ Finset α) {c:ι→ ℝ} (hc:∀ i,0≤ c i)
  (R:Finset α) (i:ι) (hi:(R ∩ T i).Nonempty):
  qAY T c (R \ T i)+c i≤ qAY T c R:=by
 have hiA:i∈ qGM T R:=mem_filter.mpr ⟨mem_univ _,hi⟩
 have hsub:qGM T (R \ T i)⊆(qGM T R).erase i:=by
  intro j hj
  refine mem_erase.mpr ⟨?_,qIP T sdiff_subset hj⟩
  intro he
  subst j
  obtain ⟨a,ha⟩:=(mem_filter.mp hj).2
  obtain ⟨haR,hai⟩:=mem_inter.mp ha
  exact (mem_sdiff.mp haR).2 hai
 have hsum:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=> hc j)
 have heq:=Finset.sum_erase_add (qGM T R) c hiA
 unfold qAY
 linarith
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAX (g:α→ β) (w:α→ ℝ) (hw:∀ a,0≤ w a)
  (F:Finset α) (T:ι→ Finset α) (c:ι→ ℝ) (hc:∀ i,0≤ c i)
  (Bad:ι→ Finset α→ Prop)
  (hBad:∀ R⊆ F,∀ i,Bad i R→ mass w (R ∩ T i)≤ c i):
  ∃ R⊆ F,
   mass w F - 2*qAY T c F≤ mass w R∧
   (∀ i,(R ∩ T i).Nonempty→¬ Bad i R)∧
   (∀ b,(qb g R b).Nonempty→
    mass w (qb g F b)≤ 2*mass w (qb g R b)):=by
 classical
 let score:Finset α→ ℝ:=fun R=> qBo g w F R - 2*qAY T c R
 let choices:=F.powerset.filter (fun R=> score F≤ score R)
 have hF:F∈ choices:=by simp [choices]
 obtain ⟨R,hR,hmin⟩:=Finset.exists_min_image choices Finset.card ⟨F,hF⟩
 have hRF:R⊆ F:=mem_powerset.mp (mem_filter.mp hR).1
 have hscore:score F≤ score R:=(mem_filter.mp hR).2
 have minimal:∀ S ⊂ R,score S< score R:=by
  intro S hS
  by_contra hnot
  have hSr:score R≤ score S:=le_of_not_gt hnot
  have hSF:S⊆ F:=fun a ha=> hRF ((subset_of_ssubset hS) ha)
  have hSc:S∈ choices:=mem_filter.mpr ⟨mem_powerset.mpr hSF,hscore.trans hSr⟩
  exact (not_le_of_gt (Finset.card_lt_card hS)) (hmin S hSc)
 refine ⟨R,hRF,?_,?_,?_⟩
 ·
  have hp:=qHQ g hw hRF
  have hb:=qJx T hc R
  rw [show score F= mass w F - 2*qAY T c F by
   dsimp [score]; rw [qJg g hw]] at hscore
  dsimp [score] at hscore
  linarith
 ·
  intro i hi hbi
  have hproper:R \ T i ⊂ R:=by
   refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
   intro he
   obtain ⟨a,ha⟩:=hi
   obtain ⟨haR,haT⟩:=mem_inter.mp ha
   have ha:a∈ R \ T i:=he.symm ▸ haR
   exact (mem_sdiff.mp ha).2 haT
  have hs:=minimal _ hproper
  have hp:=qJf g hw F (show R \ T i⊆ R from sdiff_subset)
  have hb:=qKy T hc R i hi
  have hm:=hBad R hRF i hbi
  have heq:mass w (R \ T i)+mass w (R ∩ T i)= mass w R:=by
   unfold mass
   have hd:Disjoint (R \ T i) (R ∩ T i):=Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (mem_sdiff.mp ha).2 (mem_inter.mp hb).2)
   rw [← Finset.sum_union hd,Finset.sdiff_union_inter]
  dsimp [score] at hs
  linarith
 ·
  intro b hb
  by_contra hnot
  have hsmall:2*mass w (qb g R b)≤ mass w (qb g F b):=
   le_of_lt (lt_of_not_ge hnot)
  have hproper:R \ qb g R b ⊂ R:=by
   refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
   intro he
   obtain ⟨a,ha⟩:=hb
   have haR:=(mem_filter.mp ha).1
   have hdiff:a∈ R \ qb g R b:=he.symm ▸ haR
   exact (mem_sdiff.mp hdiff).2 ha
  have hs:=minimal _ hproper
  have hp:=qDc g w hw F R b hsmall
  have hbudget:=qKz T hc (show R \ qb g R b⊆ R from sdiff_subset)
  dsimp [score] at hs
  linarith
end W0
namespace W1
open Finset
variable {V:Type*} [xz4 V] [xz1 V]
def qk (P:V→ V→ ℝ):ℕ→ xz5 V→ V→ ℝ
 | 0,_,_=> 1
 | n+1,S,x=>
   ∑ y∈ univ \ insert x S,P x y*qk P n (insert x S) y
noncomputable abbrev qHW (P:V→ V→ ℝ) (hP:∀ x y,0≤ P x y)
  (hrow:∀ x,∑ y,P x y=1) (S:xz5 V) (x:V):
  (∑ y∈ S,P x y)≤ 1:=by
 rw [← hrow x]
 exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun y _ _=> hP x y)
noncomputable abbrev qEf (P:V→ V→ ℝ) (d:ℝ)
  (hbound:∀ x y,P x y≤ 1 / d) (S:xz5 V) (x:V):
  (∑ y∈ S,P x y)≤ (S.card:ℝ) / d:=by
 calc
  (∑ y∈ S,P x y)≤ ∑ _y∈ S,1 / d:=
   Finset.sum_le_sum (fun y _=> hbound x y)
  _=(S.card:ℝ) / d:=by simp [div_eq_mul_inv]
noncomputable abbrev qCu (P:V→ V→ ℝ) (hP:∀ x y,0≤ P x y)
  (hrow:∀ x,∑ y,P x y=1) (d:ℝ) (hd:0< d)
  (hbound:∀ x y,P x y≤ 1 / d)
  (n:ℕ) (S:xz5 V) (x:V):
  1 - (n:ℝ)*((S.card:ℝ)+n) / d≤ qk P n S x:=by
 induction n generalizing S x with
 | zero=> simp [qk]
 | succ n ih=>
  let B:=insert x S
  let A:=univ \ B
  let C:ℝ:=(n:ℝ)*((B.card:ℝ)+n) / d
  have hC:0≤ C:=by dsimp [C]; positivity
  have htail:∀ y,1 - qk P n B y≤ C:=by
   intro y
   have hh:=ih B y
   dsimp [C]
   linarith
  have htail_sum:(∑ y∈ A,P x y*(1 - qk P n B y))≤ C:=by
   calc
    (∑ y∈ A,P x y*(1 - qk P n B y))≤ 
      ∑ y∈ A,P x y*C:=
     Finset.sum_le_sum (fun y _=> xt1 (htail y) (hP x y))
    _=(∑ y∈ A,P x y)*C:=(Finset.sum_mul _ _ _).symm
    _≤ 1*C:=xt2 (qHW P hP hrow A x) hC
    _= C:=one_mul C
  have hpartition:(∑ y∈ A,P x y)+∑ y∈ B,P x y=1:=by
   have hb:B⊆(univ:xz5 V):=subset_univ _
   simpa only [A] using (Finset.sum_sdiff hb:
    (∑ y∈ univ \ B,P x y)+∑ y∈ B,P x y=∑ y,P x y).trans (hrow x)
  have hwalk:1 - qk P (n+1) S x=
    (∑ y∈ B,P x y)+∑ y∈ A,P x y*(1 - qk P n B y):=by
   simp only [qk]
   dsimp [A,B] at hpartition ⊢
   simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
   linarith
  have hbad:1 - qk P (n+1) S x≤ (B.card:ℝ) / d+C:=by
   rw [hwalk]
   exact add_le_add (qEf P d hbound B x) htail_sum
  have hcard:(B.card:ℝ)≤ (S.card:ℝ)+1:=by
   exact_mod_cast (card_insert_le x S)
  have hn:(0:ℝ)≤ n:=xt0 _
  have hcardn:=xt1 hcard (show (0:ℝ)≤ n+1 by positivity)
  have harith:(B.card:ℝ) / d+C≤ 
    ((n+1:ℕ):ℝ)*((S.card:ℝ)+(n+1:ℕ)) / d:=by
   dsimp [C]
   rw [← add_div,div_le_div_iff_of_pos_right hd]
   simp only [Nat.cast_add,Nat.cast_one]
   nlinarith
  have hh:=hbad.trans harith
  linarith
noncomputable abbrev qHH (P:V→ V→ ℝ) (hP:∀ x y,0≤ P x y)
  (hrow:∀ x,∑ y,P x y=1) (d:ℝ) (hd:0< d)
  (hbound:∀ x y,P x y≤ 1 / d)
  (n:ℕ) (S:xz5 V) (x:V)
  (hlarge:2*(n:ℝ)*((S.card:ℝ)+n)≤ d):
  (1 / 2:ℝ)≤ qk P n S x:=by
 have hlo:=qCu P hP hrow d hd hbound n S x
 have hdiv:(n:ℝ)*((S.card:ℝ)+n) / d≤ 1 / 2:=by
  apply (div_le_iff₀ hd).2
  linarith
 linarith
def qc (P:V→ V→ ℝ):{n:ℕ}→ V→(Fin n→ V)→ ℝ
 | 0,_,_=> 1
 | n+1,x,f=> P x (f 0)*qc P (f 0) (Fin.tail f)
def qAC:{n:ℕ}→ xz5 V→ V→(Fin n→ V)→ Bool
 | 0,_,_,_=> true
 | n+1,S,x,f=>
   if f 0∈ insert x S then false else qAC (insert x S) (f 0) (Fin.tail f)
noncomputable abbrev qBV (n:ℕ) (F:(Fin (n+1)→ V)→ ℝ):
  (∑ f,F f)=∑ x,∑ f:Fin n→ V,F (Fin.cons x f):=by
 simpa [Fintype.sum_prod_type,Fin.consEquiv] using
  ((Fin.consEquiv (fun _:Fin (n+1)=> V)).sum_comp F).symm
noncomputable abbrev qFc (P:V→ V→ ℝ) (hrow:∀ x,∑ y,P x y=1)
  (n:ℕ) (x:V):(∑ f:Fin n→ V,qc P x f)=1:=by
 induction n generalizing x with
 | zero=> simp [qc]
 | succ n ih=>
  rw [qBV]
  simp only [qc,Fin.cons_zero,Fin.tail_cons]
  simp_rw [← Finset.mul_sum,ih,mul_one]
  exact hrow x
noncomputable abbrev qGJ (P:V→ V→ ℝ) (n:ℕ) (S:xz5 V) (x:V):
  (∑ f:Fin n→ V,if qAC S x f then qc P x f else 0)=
   qk P n S x:=by
 induction n generalizing S x with
 | zero=> simp [qAC,qc,qk]
 | succ n ih=>
  rw [qBV]
  simp only [qk]
  have hset:univ \ insert x S= univ.filter (fun y=> y ∉ insert x S):=by
   ext y
   simp
  rw [hset,Finset.sum_filter]
  apply xt3 rfl
  intro y _
  by_cases hy:y∈ insert x S
  ·
   simp [qAC,hy]
  ·
   simp only [qAC,Fin.cons_zero,Fin.tail_cons,hy,if_false,qc,
    not_false_eq_true,if_true]
   rw [← ih]
   rw [Finset.mul_sum]
   apply xt3 rfl
   intro f _
   split_ifs<;> simp
noncomputable abbrev qBr (n:ℕ) (S:xz5 V) (x:V) (f:Fin n→ V)
  (hf:qAC S x f= true):
  Function.Injective (Fin.cons x f)∧∀ i,f i ∉ insert x S:=by
 induction n generalizing S x with
 | zero=>
  refine ⟨?_,fun i=> Fin.elim0 i⟩
  intro i j _
  apply Fin.ext
  have hi:=i.isLt
  have hj:=j.isLt
  omega
 | succ n ih=>
  have hfirst:f 0 ∉ insert x S:=by
   intro hc
   simp [qAC,hc] at hf
  have hrest:qAC (insert x S) (f 0) (Fin.tail f)= true:=by
   simpa only [qAC,if_neg hfirst] using hf
  obtain ⟨hinj,htail⟩:=ih (insert x S) (f 0) (Fin.tail f) hrest
  have hfinj:Function.Injective f:=by simpa only [Fin.cons_self_tail] using hinj
  have havoid:∀ i,f i ∉ insert x S:=by
   intro i
   refine Fin.cases hfirst (fun j=> ?_) i
   intro hj
   exact htail j (mem_insert_of_mem hj)
  have hx:x ∉ Set.range f:=by
   rintro ⟨i,hi⟩
   apply havoid i
   rw [hi]
   exact mem_insert_self _ _
  exact ⟨Fin.cons_injective_of_injective hx hfinj,havoid⟩
end W1
namespace W2
open Finset
variable {M N:Type*} [xz4 M] [xz4 N]
def qMM (A:M→ N→ ℝ) (x:M):ℝ:=∑ y,A x y
def qLK (A:M→ N→ ℝ) (y:N):ℝ:=∑ x,A x y
noncomputable def qMQ (A:M→ N→ ℝ) (L:ℝ) (x z:M):ℝ:=
 ∑ y,A x y*(L / qLK A y)*A z y
noncomputable def qLT (B:M→ M→ ℝ) (d:M→ ℝ) (D:ℝ):ℕ→ M→ M→ ℝ
 | 0,x,z=> B x z
 | k+1,x,z=> ∑ y,qLT B d D k x y*(D / d y)*B y z
end W2
namespace W3
open Finset
variable {α V:Type*} [DecidableEq α] [xz1 V]
def mass (w:α→ ℝ) (F:Finset α):ℝ:=∑ a∈ F,w a
def load (qO:α→ xz5 V) (w:α→ ℝ) (F:Finset α) (v:V):ℝ:=
 ∑ a∈ F.filter (fun a=> v∈ qO a),w a
noncomputable abbrev qKQ (qO:α→ xz5 V) {w:α→ ℝ} (hw:∀ a,0≤ w a)
  {F R:Finset α} (hR:R⊆ F) (v:V):
  load qO w R v≤ load qO w F v:=by
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·
  intro a ha
  obtain ⟨ha,hv⟩:=mem_filter.mp ha
  exact mem_filter.mpr ⟨hR ha,hv⟩
 ·
  exact fun a _ _=> hw a
noncomputable abbrev qIf (qO:α→ xz5 V) (w:α→ ℝ) (hw:∀ a,0≤ w a)
  (F R:Finset α) (hR:R⊆ F) (S:xz5 V)
  (hcover:∀ a∈ R,(qO a ∩ S).Nonempty):
  mass w R≤ ∑ v∈ S,load qO w F v:=by
 calc
  mass w R≤ ∑ a∈ R,∑ v∈ S,if v∈ qO a then w a else 0:=by
   apply Finset.sum_le_sum
   intro a ha
   obtain ⟨v,hv⟩:=hcover a ha
   obtain ⟨hvA,hvS⟩:=mem_inter.mp hv
   have hv:(if v∈ qO a then w a else 0)≤ 
     ∑ u∈ S,if u∈ qO a then w a else 0:=
    Finset.single_le_sum (f:=fun u=> if u∈ qO a then w a else 0)
     (fun u _=> by split_ifs<;> first | exact hw a | exact le_rfl) hvS
   simpa only [if_pos hvA] using hv
  _=∑ v∈ S,load qO w R v:=by
   rw [Finset.sum_comm]
   simp only [load,Finset.sum_filter]
  _≤ ∑ v∈ S,load qO w F v:=
   Finset.sum_le_sum (fun v _=> qKQ qO hw hR v)
noncomputable abbrev qBD (qO:α→ xz5 V) (w:α→ ℝ)
  (hw:∀ a,0≤ w a) (F R:Finset α) (hR:R⊆ F) (S:xz5 V)
  (hcover:∀ a∈ R,(qO a ∩ S).Nonempty)
  (B:ℝ) (hload:∀ v,load qO w F v≤ B):
  mass w R≤ (S.card:ℝ)*B:=by
 calc
  mass w R≤ ∑ v∈ S,load qO w F v:=
   qIf qO w hw F R hR S hcover
  _≤ ∑ _v∈ S,B:=Finset.sum_le_sum (fun v _=> hload v)
  _=(S.card:ℝ)*B:=by simp
set_option maxHeartbeats 1800000 in
noncomputable abbrev qLx (qO:α→ xz5 V) (w:α→ ℝ)
  (hw:∀ a,0≤ w a) (t:ℕ) (B:ℝ) (hB:0≤ B):
  ∀ n:ℕ,∀ F:Finset α,
   (∀ a∈ F,(qO a).Nonempty)→
   (∀ a∈ F,(qO a).card≤ t)→
   (∀ v,load qO w F v≤ B)→
   (n:ℝ)*t*B< mass w F→
   ∃ P⊆ F,P.card= n+1∧
    ∀ a∈ P,∀ b∈ P,a ≠ b→ Disjoint (qO a) (qO b):=by
 intro n
 induction n with
 | zero=>
  intro F hne hcard hload hmass
  have hF:F.Nonempty:=by
   by_contra h
   have hf:F=∅:=not_nonempty_iff_eq_empty.mp h
   simp [hf,mass] at hmass
  obtain ⟨a,ha⟩:=hF
  refine ⟨{a},singleton_subset_iff.mpr ha,by simp,?_⟩
  intro b hb c hc hbc
  simp only [mem_singleton] at hb hc
  exact (hbc (hb.trans hc.symm)).elim
 | succ n ih=>
  intro F hne hcard hload hmass
  have hF:F.Nonempty:=by
   by_contra h
   have hf:F=∅:=not_nonempty_iff_eq_empty.mp h
   have hn:(0:ℝ)≤ ((n:ℝ)+1)*(t:ℝ)*B:=by positivity
   simp [hf,mass] at hmass
   linarith
  obtain ⟨a,ha⟩:=hF
  let R:=F.filter (fun b=> Disjoint (qO a) (qO b))
  have hRF:R⊆ F:=filter_subset _ _
  have haR:a ∉ R:=by
   intro hh
   have hd:=(mem_filter.mp hh).2
   obtain ⟨v,hv⟩:=hne a ha
   exact Finset.disjoint_left.mp hd hv hv
  have hcover:∀ b∈ F \ R,(qO b ∩ qO a).Nonempty:=by
   intro b hb
   obtain ⟨hbF,hbR⟩:=mem_sdiff.mp hb
   have hn:¬ Disjoint (qO a) (qO b):=by
    intro hd
    exact hbR (mem_filter.mpr ⟨hbF,hd⟩)
   exact Finset.not_disjoint_iff_nonempty_inter.mp (fun hd=> hn hd.symm)
  have hremoved:mass w (F \ R)≤ (t:ℝ)*B:=by
   have hh:=qBD qO w hw F (F \ R)
    sdiff_subset (qO a) hcover B hload
   have hsize:((qO a).card:ℝ)≤ t:=by exact_mod_cast hcard a ha
   exact hh.trans (xt2 hsize hB)
  have heq:mass w (F \ R)+mass w R= mass w F:=by
   exact Finset.sum_sdiff hRF
  have hremaining:(n:ℝ)*t*B< mass w R:=by
   have hcast:((n+1:ℕ):ℝ)= n+1:=by simp
   rw [hcast] at hmass
   nlinarith
  obtain ⟨P,hPR,hPc,hPd⟩:=ih R
   (fun b hb=> hne b (hRF hb))
   (fun b hb=> hcard b (hRF hb))
   (fun v=> (qKQ qO hw hRF v).trans (hload v)) hremaining
  have haP:a ∉ P:=fun hp=> haR (hPR hp)
  refine ⟨insert a P,insert_subset ha (hPR.trans hRF),?_,?_⟩
  ·
   rw [card_insert_of_notMem haP,hPc]
  ·
   intro b hb c hc hbc
   by_cases hba:b= a
   ·
    subst b
    have hcP:c∈ P:=(mem_insert.mp hc).resolve_left (Ne.symm hbc)
    exact (mem_filter.mp (hPR hcP)).2
   ·
    have hbP:b∈ P:=(mem_insert.mp hb).resolve_left hba
    by_cases hca:c= a
    ·
     subst c
     exact ((mem_filter.mp (hPR hbP)).2).symm
    ·
     have hcP:c∈ P:=(mem_insert.mp hc).resolve_left hca
     exact hPd b hbP c hcP hbc
end W3
namespace W4
open Finset
variable {A V:Type*} [xz4 A] [xz1 A] [xz1 V]
def qBO (D:xz5 A) (f g:A→ V):Prop:=
 ∀ a,a ∉ D→ g a= f a
instance (D:xz5 A) (f g:A→ V):Decidable (qBO D f g):=by
 unfold qBO
 infer_instance
def qAJ (η:ℕ) (F:xz5 (A→ V)) (L:xz5 A):Prop:=
 ∀ f∈ F,∀ D⊆ L,∀ a∈ D,
  η≤ ((F.filter (fun g=> qBO D f g)).image (fun g=> g a)).card
noncomputable abbrev qCI {η:ℕ} {F:xz5 (A→ V)} {L:xz5 A}
  (h:qAJ η F L) (f:A→ V) (hf:f∈ F)
  (D:xz5 A) (hD:D⊆ L) (a:A) (ha:a∈ D)
  (S:xz5 V) (hS:S.card< η):
  ∃ g∈ F,qBO D f g∧ g a ∉ S:=by
 have hc:=h f hf D hD a ha
 obtain ⟨v,hv,hvS⟩:=Finset.exists_mem_notMem_of_card_lt_card (hS.trans_le hc)
 obtain ⟨g,hg,hga⟩:=mem_image.mp hv
 obtain ⟨hgF,hagree⟩:=mem_filter.mp hg
 exact ⟨g,hgF,hagree,hga.symm ▸ hvS⟩
noncomputable abbrev qFI {η:ℕ} {F:xz5 (A→ V)} {L:xz5 A}
  (h:qAJ η F L) (S:xz5 V) (hS:S.card< η):
  ∀ D⊆ L,∀ f∈ F,
   ∃ g∈ F,qBO D f g∧∀ a∈ D,g a ∉ S:=by
 intro D
 induction D using Finset.induction_on with
 | empty=>
  intro hD f hf
  exact ⟨f,hf,fun _ _=> rfl,by simp⟩
 | @insert a D ha ih=>
  intro hD f hf
  obtain ⟨g,hg,hagree,hnew⟩:=
   qCI h f hf (insert a D) hD a (mem_insert_self _ _) S hS
  have hDL:D⊆ L:=fun b hb=> hD (mem_insert_of_mem hb)
  obtain ⟨g',hg',hagree',hrest⟩:=ih hDL g hg
  refine ⟨g',hg',?_,?_⟩
  ·
   intro b hb
   have hbD:b ∉ D:=fun hc=> hb (mem_insert_of_mem hc)
   exact (hagree' b hbD).trans (hagree b hb)
  ·
   intro b hb
   by_cases hba:b= a
   ·
    rw [hba,hagree' a ha]
    exact hnew
   ·
    exact hrest b ((mem_insert.mp hb).resolve_left hba)
def qAh (η:ℕ) (F:xz5 (A→ V)) (L:xz5 A):Prop:=
 ∀ f∈ F,∀ S:xz5 V,S.card< η→
  ∃ g∈ F,(∀ a∈ L,g a= f a)∧∀ a,a ∉ L→ g a ∉ S
set_option maxHeartbeats 1800000 in
noncomputable abbrev qFL {η:ℕ} {F:xz5 (A→ V)} {L:xz5 A}
  (hrestore:qAJ η F L) (hfresh:qAh η F L)
  (R:V→ V→ Prop) (hsym:Symmetric R) (leaf qe:A)
  (hleaf:leaf∈ L) (hparent:qe ∉ L)
  (hadj:∀ f∈ F,R (f leaf) (f qe)) (S:xz5 V):
  ∀ t:ℕ,∀ f∈ F,∀ P:List V,
   P.head?= some (f leaf)→ P.Nodup→ P.IsChain R→
   (∀ v∈ P,v ∉ S)→ S.card+P.length+2*t+1< η→
   ∃ g∈ F,(∀ a∈ L.erase leaf,g a= f a)∧
    ∃ Q:List V,P<:+Q∧ Q.head?= some (g leaf)∧
     Q.length= P.length+2*t∧ Q.Nodup∧ Q.IsChain R∧
     ∀ v∈ Q,v ∉ S:=by
 intro t
 induction t with
 | zero=>
  intro f hf P hhead hnd hchain havoid hlarge
  refine ⟨f,hf,fun _ _=> rfl,P,⟨[],rfl⟩,hhead,?_,hnd,hchain,havoid⟩
  simp
 | succ t ih=>
  intro f hf P hhead hnd hchain havoid hlarge
  let B:=S ∪ P.toFinset
  have hBcard:B.card≤ S.card+P.length:=
   (card_union_le S P.toFinset).trans (Nat.add_le_add_left P.toFinset_card_le _)
  have hBsmall:B.card< η:=by omega
  obtain ⟨h,hh,hleaves,hinterior⟩:=hfresh f hf B hBsmall
  have hpB:h qe ∉ B:=hinterior qe hparent
  have hnewsmall:(insert (h qe) B).card< η:=by
   have hc:=card_insert_le (h qe) B
   omega
  obtain ⟨q,hq,hagree,hqnew⟩:=qFI hrestore
   (insert (h qe) B) hnewsmall {leaf} (singleton_subset_iff.mpr hleaf) h hh
  have hpne:qe ≠ leaf:=by
   intro he
   exact hparent (he.symm ▸ hleaf)
  have hqp:q qe= h qe:=hagree qe (by simpa using hpne)
  have hqfresh:q leaf ∉ insert (h qe) B:=hqnew leaf (mem_singleton_self _)
  have hpP:h qe ∉ P:=by
   intro hp
   exact hpB (mem_union_right S (List.mem_toFinset.mpr hp))
  have hqP:q leaf ∉ P:=by
   intro hp
   exact hqfresh (mem_insert_of_mem (mem_union_right S (List.mem_toFinset.mpr hp)))
  have hqpne:q leaf ≠ h qe:=by
   intro he
   apply hqfresh
   rw [he]
   exact mem_insert_self _ _
  have hqedge:R (q leaf) (h qe):=hqp ▸ hadj q hq
  have hpedge:R (h qe) (f leaf):=by
   rw [← hleaves leaf hleaf]
   exact hsym (hadj h hh)
  let P':=q leaf::h qe::P
  have hP'head:P'.head?= some (q leaf):=rfl
  have hP'nd:P'.Nodup:=by
   simp only [P',List.nodup_cons,List.mem_cons,not_or]
   exact ⟨⟨hqpne,hqP⟩,hpP,hnd⟩
  have hP'chain:P'.IsChain R:=by
   apply List.IsChain.cons
   ·
    apply List.IsChain.cons hchain
    intro y hy
    rw [hhead] at hy
    have hy':f leaf= y:=Option.mem_some_iff.mp hy
    rw [← hy']
    exact hpedge
   ·
    intro y hy
    simp only [List.head?_cons,Option.mem_some_iff] at hy
    subst y
    exact hqedge
  have hP'avoid:∀ v∈ P',v ∉ S:=by
   intro v hv
   simp only [P',List.mem_cons] at hv
   obtain rfl | rfl | hv:=hv
   ·
    intro hs
    exact hqfresh (mem_insert_of_mem (mem_union_left _ hs))
   ·
    intro hs
    exact hpB (mem_union_left _ hs)
   ·
    exact havoid v hv
  have hP'large:S.card+P'.length+2*t+1< η:=by
   simp only [P',List.length_cons]
   omega
  obtain ⟨g,hg,hgother,Q,hPQ,hQhead,hQlen,hQnd,hQchain,hQavoid⟩:=
   ih q hq P' hP'head hP'nd hP'chain hP'avoid hP'large
  refine ⟨g,hg,?_,Q,?_,hQhead,?_,hQnd,hQchain,hQavoid⟩
  ·
   intro a ha
   have haL:=(mem_erase.mp ha).2
   have haleaf:=(mem_erase.mp ha).1
   exact (hgother a ha).trans ((hagree a (by simpa using haleaf)).trans (hleaves a haL))
  ·
   exact (show P<:+P' from ⟨[q leaf,h qe],rfl⟩).trans hPQ
  ·
   simp only [P',List.length_cons] at hQlen
   omega
end W4
namespace W5
open Finset
variable {X Y:Type*} [xz4 X] [xz4 Y] [xz1 X] [xz1 Y]
def qq (R:X→ Y→ Prop) [xz2 R] (y:Y):xz5 X:=
 univ.filter (fun x=> R x y)
def qCZ (R:X→ Y→ Prop) [xz2 R] (S:xz5 X):xz5 Y:=
 univ.filter (fun y=> ∀ x∈ S,R x y)
noncomputable abbrev qFr (R:X→ Y→ Prop) [xz2 R] (s:ℕ) (y:Y):
  ((univ:xz5 X).powersetCard s).filter (fun S=> ∀ x∈ S,R x y)=
   (qq R y).powersetCard s:=by
 ext S
 constructor
 ·
  intro h
  obtain ⟨hS,hR⟩:=mem_filter.mp h
  obtain ⟨_,hcard⟩:=mem_powersetCard.mp hS
  apply mem_powersetCard.mpr
  refine ⟨?_,hcard⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,hR x hx⟩
 ·
  intro h
  obtain ⟨hS,hcard⟩:=mem_powersetCard.mp h
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,?_⟩
  intro x hx
  exact (mem_filter.mp (hS hx)).2
noncomputable abbrev qEx (R:X→ Y→ Prop) [xz2 R]
  (w:Y→ ℝ) (s:ℕ):
  (∑ S∈(univ:xz5 X).powersetCard s,∑ y∈ qCZ R S,w y)=
   ∑ y,w y*((qq R y).card.choose s:ℝ):=by
 simp only [qCZ,Finset.sum_filter]
 rw [Finset.sum_comm]
 apply xt3 rfl
 intro y _
 rw [← Finset.sum_filter,qFr]
 simp [mul_comm]
noncomputable abbrev qGN (R:X→ Y→ Prop) [xz2 R]
  (w:Y→ ℝ) (s:ℕ) (B:ℝ) (hB:0≤ B)
  (hcommon:∀ S∈(univ:xz5 X).powersetCard s,
   (∑ y∈ qCZ R S,w y)≤ B):
  (∑ y,w y*((qq R y).card.choose s:ℝ))≤ 
   B*(Fintype.card X:ℝ)^s:=by
 rw [← qEx]
 calc
  (∑ S∈(univ:xz5 X).powersetCard s,∑ y∈ qCZ R S,w y)≤ 
    ∑ _S∈(univ:xz5 X).powersetCard s,B:=
   Finset.sum_le_sum hcommon
  _= B*((Fintype.card X).choose s:ℝ):=by simp [mul_comm]
  _≤ B*(Fintype.card X:ℝ)^s:=by
   apply xt1 _ hB
   exact_mod_cast Nat.choose_le_pow (Fintype.card X) s
noncomputable abbrev qIm (w d:Y→ ℝ) (hw:∀ y,0≤ w y)
  (M q:ℝ) (hM:0< M) (hq:0< q) (hd:∀ y,d y≤ M)
  (hE:M*(∑ y,w y)≤ q*(∑ y,w y*d y)):
  (∑ y,w y)≤ 2*q*(∑ y∈ univ.filter (fun y=> M≤ 2*q*d y),w y):=by
 have hpoint:∀ y,w y*d y≤ 
   M*(if M≤ 2*q*d y then w y else 0)+M / (2*q)*w y:=by
  intro y
  have hwy:=hw y
  by_cases hy:M≤ 2*q*d y
  ·
   rw [if_pos hy]
   have hm:=xt1 (hd y) (hw y)
   have hp:0≤ M / (2*q)*w y:=by positivity
   nlinarith
  ·
   rw [if_neg hy,mul_zero,zero_add]
   have hlow:d y≤ M / (2*q):=by
    apply (le_div_iff₀ (by positivity:0< 2*q)).2
    nlinarith [lt_of_not_ge hy]
   simpa only [mul_comm] using xt1 hlow (hw y)
 have hsum:(∑ y,w y*d y)≤ 
   M*(∑ y∈ univ.filter (fun y=> M≤ 2*q*d y),w y)+
    M / (2*q)*(∑ y,w y):=by
  have hh:=Finset.sum_le_sum (s:=(univ:xz5 Y)) (fun y _=> hpoint y)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_filter] using hh
 have hqsum:q*(∑ y,w y*d y)≤ 
   q*M*(∑ y∈ univ.filter (fun y=> M≤ 2*q*d y),w y)+
    M / 2*(∑ y,w y):=by
  calc
   q*(∑ y,w y*d y)≤ q*
     (M*(∑ y∈ univ.filter (fun y=> M≤ 2*q*d y),w y)+
      M / (2*q)*(∑ y,w y)):=xt1 hsum hq.le
   _=_:=by field_simp [ne_of_gt hq]<;> ring
 apply (mul_le_mul_iff_right₀ hM).mp
 nlinarith [hE.trans hqsum]
noncomputable abbrev qEl (M q:ℝ) (hq:0< q) (s d:ℕ)
  (hlarge:4*q*s≤ M) (hdense:M≤ 2*q*d):
  (M / (4*q))^s / (s.factorial:ℝ)≤ (d.choose s:ℝ):=by
 have hds:2*(s:ℝ)≤ d:=by
  apply (mul_le_mul_iff_right₀ (by positivity:0< 2*q)).mp
  nlinarith [hlarge.trans hdense]
 have hdsN:2*s≤ d:=by exact_mod_cast hds
 have hsub:s≤ d+1:=by omega
 have hcast:((d+1 - s:ℕ):ℝ)=(d:ℝ)+1 - s:=by
  rw [Nat.cast_sub hsub,Nat.cast_add,Nat.cast_one]
 have hhalf:(d:ℝ)≤ 2*((d+1 - s:ℕ):ℝ):=by rw [hcast]; linarith
 have hbase:M / (4*q)≤ ((d+1 - s:ℕ):ℝ):=by
  apply (div_le_iff₀ (by positivity:0< 4*q)).2
  have hh:=xt1 hhalf hq.le
  nlinarith
 have hM:0≤ M:=(show 0≤ 4*q*(s:ℝ) by positivity).trans hlarge
 have hpow:(M / (4*q))^s≤ (((d+1 - s:ℕ):ℝ))^s:=
  pow_le_pow_left₀ (by positivity) hbase s
 have hfact:(0:ℝ)< s.factorial:=by exact_mod_cast s.factorial_pos
 have hc:(((d+1 - s:ℕ):ℝ))^s / (s.factorial:ℝ)≤ (d.choose s:ℝ):=by
  simpa only [Nat.cast_pow] using (Nat.pow_le_choose (α:=ℝ) s d)
 exact ((div_le_div_iff_of_pos_right hfact).2 hpow).trans hc
set_option maxHeartbeats 1800000 in
noncomputable abbrev qGP (R:X→ Y→ Prop) [xz2 R]
  (w:Y→ ℝ) (hw:∀ y,0≤ w y) (s:ℕ) (q B:ℝ)
  (hq:0< q) (hB:0≤ B) (hX:0< Fintype.card X)
  (hlarge:4*q*s≤ (Fintype.card X:ℝ))
  (hE:(Fintype.card X:ℝ)*(∑ y,w y)≤ 
   q*(∑ y,w y*(qq R y).card))
  (hcommon:∀ S∈(univ:xz5 X).powersetCard s,
   (∑ y∈ qCZ R S,w y)≤ B):
  (∑ y,w y)≤ (2*q)*B*(4*q)^s*(s.factorial:ℝ):=by
 let M:ℝ:=Fintype.card X
 let H:=univ.filter (fun y=> M≤ 2*q*(qq R y).card)
 let K:ℝ:=(M / (4*q))^s / (s.factorial:ℝ)
 let T:ℝ:=(4*q)^s*(s.factorial:ℝ)
 have hM:0< M:=by dsimp [M]; exact_mod_cast hX
 have hK:0< K:=by dsimp [K]; positivity
 have hT:0< T:=by dsimp [T]; positivity
 have hmass:(∑ y,w y)≤ 2*q*(∑ y∈ H,w y):=by
  apply qIm w (fun y=> ((qq R y).card:ℝ)) hw M q hM hq _ hE
  intro y
  dsimp [qq,M]
  exact_mod_cast (show ((univ:xz5 X).filter (fun x=> R x y)).card≤ Fintype.card X from
   by simpa only [card_univ] using card_filter_le (univ:xz5 X) (fun x=> R x y))
 have hchoose:∀ y∈ H,K≤ ((qq R y).card.choose s:ℝ):=by
  intro y hy
  exact qEl M q hq s _ hlarge (mem_filter.mp hy).2
 have hmoment:K*(∑ y∈ H,w y)≤ 
   ∑ y,w y*((qq R y).card.choose s:ℝ):=by
  calc
   K*(∑ y∈ H,w y)=∑ y∈ H,w y*K:=by rw [Finset.mul_sum]; simp [mul_comm]
   _≤ ∑ y∈ H,w y*((qq R y).card.choose s:ℝ):=
    Finset.sum_le_sum (fun y hy=> xt1 (hchoose y hy) (hw y))
   _≤ ∑ y,w y*((qq R y).card.choose s:ℝ):=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
     (fun y _ _=> xt5 (hw y) (xt0 _))
 have hupper:=qGN R w s B hB hcommon
 have htotal:K*(∑ y,w y)≤ (2*q)*B*M^s:=by
  calc
   K*(∑ y,w y)≤ K*(2*q*∑ y∈ H,w y):=
    xt1 hmass hK.le
   _=(2*q)*(K*∑ y∈ H,w y):=by ring
   _≤ (2*q)*(B*M^s):=
    xt1 (hmoment.trans hupper) (by positivity)
   _=_:=by ring
 have hKT:K*T= M^s:=by
  dsimp [K,T]
  rw [div_pow,div_div]
  exact div_mul_cancel₀ _ (ne_of_gt hT)
 have hfinal:M^s*(∑ y,w y)≤ M^s*((2*q)*B*T):=by
  calc
   M^s*(∑ y,w y)=(K*(∑ y,w y))*T:=by rw [← hKT]; ring
   _≤ ((2*q)*B*M^s)*T:=xt2 htotal hT.le
   _=_:=by ring
 have hh:=(mul_le_mul_iff_right₀ (pow_pos hM s)).mp hfinal
 simpa only [T,mul_assoc] using hh
end W5
namespace W6
open Finset
variable {V:Type*} [xz4 V] [xz1 V]
def qDd (u:V) (δ:ℝ) (x:V):ℝ:=if x= u then δ else 0
def row (A:V→ V→ ℝ) (w:V→ ℝ) (x:V):ℝ:=∑ y,A x y*w y
def qAx (A:V→ V→ ℝ) (w z:V→ ℝ):ℝ:=∑ x,w x*row A z x
def qBW (A:V→ V→ ℝ) (w:V→ ℝ):ℝ:=qAx A w w
noncomputable def qO (w:V→ ℝ):xz5 V:=univ.filter (fun x=> w x ≠ 0)
noncomputable abbrev qLm (A:V→ V→ ℝ) (w z:V→ ℝ) (x:V):
  row A (fun y=> w y+z y) x= row A w x+row A z x:=by
 simp [row,mul_add,Finset.sum_add_distrib]
noncomputable abbrev qIM (A:V→ V→ ℝ) (u:V) (δ:ℝ) (x:V):
  row A (qDd u δ) x= A x u*δ:=by
 simp [row,qDd,mul_ite]
noncomputable abbrev qGt (A:V→ V→ ℝ) (w z t:V→ ℝ):
  qAx A (fun x=> w x+z x) t= qAx A w t+qAx A z t:=by
 simp [qAx,add_mul,Finset.sum_add_distrib]
noncomputable abbrev qDO (A:V→ V→ ℝ) (w z t:V→ ℝ):
  qAx A w (fun x=> z x+t x)= qAx A w z+qAx A w t:=by
 simp [qAx,qLm,mul_add,Finset.sum_add_distrib]
noncomputable abbrev qDB (A:V→ V→ ℝ) (w:V→ ℝ) (u:V) (δ:ℝ):
  qAx A (qDd u δ) w= δ*row A w u:=by
 simp [qAx,qDd,ite_mul]
noncomputable abbrev qFB (A:V→ V→ ℝ) (hsym:∀ x y,A x y= A y x)
  (w:V→ ℝ) (u:V) (δ:ℝ):
  qAx A w (qDd u δ)= δ*row A w u:=by
 simp only [qAx,qIM]
 unfold row
 rw [Finset.mul_sum]
 apply xt3 rfl
 intro x _
 rw [hsym x u]
 ring
noncomputable abbrev qDI (A:V→ V→ ℝ) (hsym:∀ x y,A x y= A y x)
  (hdiag:∀ x,A x x=0) (w:V→ ℝ) (u:V) (δ:ℝ):
  qBW A (fun x=> w x+qDd u δ x)=
   qBW A w+2*δ*row A w u:=by
 unfold qBW
 rw [qGt,qDO,qDO,
  qDB,qFB A hsym,
  qDB,qIM,hdiag u]
 ring
def qCd (w:V→ ℝ) (u v:V):V→ ℝ:=
 fun x=> (w x+qDd u (w v) x)+qDd v (-w v) x
noncomputable abbrev qKF (w:V→ ℝ) (hw:∀ x,0≤ w x) (u v:V) (huv:u ≠ v):
  ∀ x,0≤ qCd w u v x:=by
 intro x
 by_cases hxv:x= v
 ·
  subst x
  simp [qCd,qDd,Ne.symm huv]
 ·
  by_cases hxu:x= u
  ·
   subst x
   simpa [qCd,qDd,huv] using add_nonneg (hw u) (hw v)
  ·
   simpa [qCd,qDd,hxv,hxu] using hw x
noncomputable abbrev qLh (w:V→ ℝ) (u v:V):
  (∑ x,qCd w u v x)=∑ x,w x:=by
 simp [qCd,qDd,Finset.sum_add_distrib]
noncomputable abbrev qJo (w:V→ ℝ) (hw:∀ x,0≤ w x) (u v:V)
  (hu:w u ≠ 0) (huv:u ≠ v):qO (qCd w u v)=(qO w).erase v:=by
 have hwu:0< w u:=lt_of_le_of_ne (hw u) (Ne.symm hu)
 have hwuv:w u+w v ≠ 0:=ne_of_gt (add_pos_of_pos_of_nonneg hwu (hw v))
 ext x
 simp only [qO,mem_filter,mem_univ,true_and,mem_erase]
 by_cases hxv:x= v
 ·
  subst x
  simp [qO,qCd,qDd,Ne.symm huv]
 ·
  by_cases hxu:x= u
  ·
   subst x
   simp [qO,qCd,qDd,huv,hu,hwuv]
  ·
   simp [qO,qCd,qDd,hxv,hxu]
noncomputable abbrev qIK (A:V→ V→ ℝ) (hsym:∀ x y,A x y= A y x)
  (hdiag:∀ x,A x x=0) (w:V→ ℝ) (u v:V) (huv:A u v=0):
  qBW A (qCd w u v)=
   qBW A w+2*w v*(row A w u - row A w v):=by
 unfold qCd
 rw [qDI A hsym hdiag,qDI A hsym hdiag,
  qLm,qIM,hsym v u,huv]
 ring
def qAK (R:V→ V→ Prop) [xz2 R] (x y:V):ℝ:=if R x y then 1 else 0
def qy (R:V→ V→ Prop) [xz2 R] (w:V→ ℝ):ℝ:=
 ∑ x,∑ y,if R x y then 0 else w x*w y
noncomputable abbrev qIz (w:V→ ℝ):(∑ x,∑ y,w x*w y)=(∑ x,w x)^2:=by
 simp_rw [← Finset.mul_sum]
 rw [← Finset.sum_mul]
 ring
noncomputable abbrev qFT (R:V→ V→ Prop) [xz2 R] (w:V→ ℝ):
  qy R w=(∑ x,w x)^2 - qBW (qAK R) w:=by
 have hp:qBW (qAK R) w+qy R w=(∑ x,w x)^2:=by
  rw [← qIz]
  simp only [qBW,qAx,row,qAK,qy,Finset.mul_sum,
   ← Finset.sum_add_distrib]
  apply xt3 rfl
  intro x _
  apply xt3 rfl
  intro y _
  split_ifs<;> ring
 linarith
noncomputable abbrev qCq (R:V→ V→ Prop) [xz2 R]
  (hirr:∀ x,¬ R x x) (w:V→ ℝ)
  (hclique:∀ x∈ qO w,∀ y∈ qO w,x ≠ y→ R x y):
  qy R w=∑ x,w x^2:=by
 have hpoint:∀ x y,(if R x y then 0 else w x*w y)=
   if y= x then w x^2 else 0:=by
  intro x y
  by_cases hyx:y= x
  ·
   subst y
   simp [hirr,sq]
  ·
   by_cases hx:w x=0
   ·
    simp [hx]
   ·
    by_cases hy:w y=0
    ·
     simp [hy,hyx]
    ·
     have hr:=hclique x (by simp [qO,hx]) y (by simp [qO,hy]) (Ne.symm hyx)
     simp [hr,hyx]
 unfold qy
 simp_rw [hpoint]
 simp
noncomputable abbrev qFF (R:V→ V→ Prop) [xz2 R]
  (hirr:∀ x,¬ R x x) (w:V→ ℝ) (r:ℕ)
  (hclique:∀ x∈ qO w,∀ y∈ qO w,x ≠ y→ R x y)
  (hcard:(qO w).card≤ r):
  (∑ x,w x)^2≤ r*qy R w:=by
 have hsum:(∑ x∈ qO w,w x)=∑ x,w x:=by
  apply Finset.sum_subset (filter_subset _ _)
  intro x _ hx
  simpa [qO] using hx
 have hsumSq:(∑ x∈ qO w,w x^2)=∑ x,w x^2:=by
  apply Finset.sum_subset (filter_subset _ _)
  intro x _ hx
  have hz:w x=0:=by simpa [qO] using hx
  simp [hz]
 have hcauchy:=sq_sum_le_card_mul_sum_sq (s:=qO w) (f:=w)
 rw [hsum,hsumSq] at hcauchy
 rw [qCq R hirr w hclique]
 exact hcauchy.trans (xt2 (by exact_mod_cast hcard)
  (xt4 (fun x _=> sq_nonneg (w x))))
set_option maxHeartbeats 1800000 in
noncomputable abbrev qJt (R:V→ V→ Prop) [xz2 R]
  (hsym:Symmetric R) (hirr:∀ x,¬ R x x) (r:ℕ)
  (hclique:∀ S:xz5 V,
   (∀ x∈ S,∀ y∈ S,x ≠ y→ R x y)→ S.card≤ r)
  (w:V→ ℝ) (hw:∀ x,0≤ w x):
  (∑ x,w x)^2≤ r*qy R w:=by
 have hA:∀ x y,qAK R x y= qAK R y x:=by
  intro x y
  have he:R x y↔ R y x:=⟨fun h=> hsym h,fun h=> hsym h⟩
  simp [qAK,he]
 have hdiag:∀ x,qAK R x x=0:=by intro x; simp [qAK,hirr x]
 suffices hmain:∀ n:ℕ,∀ z:V→ ℝ,(qO z).card= n→(∀ x,0≤ z x)→
   (∑ x,z x)^2≤ r*qy R z by
  exact hmain _ w rfl hw
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro z hzn hz
  by_cases hc:∀ x∈ qO z,∀ y∈ qO z,x ≠ y→ R x y
  ·
   exact qFF R hirr z r hc (hclique _ hc)
  ·
   push_neg at hc
   obtain ⟨u,hu,v,hv,huv,hnot⟩:=hc
   have hu0:z u ≠ 0:=(mem_filter.mp hu).2
   have hv0:z v ≠ 0:=(mem_filter.mp hv).2
   have merge_case:∀ a b,a∈ qO z→ b∈ qO z→ a ≠ b→¬ R a b→
     row (qAK R) z b≤ row (qAK R) z a→
     (∑ x,z x)^2≤ r*qy R z:=by
    intro a b ha hb hab hR hrow
    let z':=qCd z a b
    have ha0:z a ≠ 0:=(mem_filter.mp ha).2
    have hsupport:qO z'=(qO z).erase b:=qJo z hz a b ha0 hab
    have hlt:(qO z').card< n:=by
     rw [hsupport,← hzn]
     exact card_erase_lt_of_mem hb
    have hIH:=ih _ hlt z' rfl (qKF z hz a b hab)
    have htotal:(∑ x,z' x)=∑ x,z x:=qLh z a b
    have hq:qBW (qAK R) z≤ qBW (qAK R) z':=by
     have heq:=qIK (qAK R) hA hdiag z a b (by simp [qAK,hR])
     have hp:0≤ 2*z b*(row (qAK R) z a - row (qAK R) z b):=by
      have hzb:=hz b
      apply xt5 (by positivity)
      linarith
     dsimp [z']
     linarith
    have hn:qy R z'≤ qy R z:=by
     rw [qFT,qFT,htotal]
     linarith
    rw [htotal] at hIH
    exact hIH.trans (xt1 hn (xt0 _))
   rcases le_total (row (qAK R) z v) (row (qAK R) z u) with h | h
   ·
    exact merge_case u v hu hv huv hnot h
   ·
    exact merge_case v u hv hu huv.symm (fun hR=> hnot (hsym hR)) h
end W6
namespace W7
open Finset
variable {α β V:Type*} [DecidableEq α] [Fintype β] [DecidableEq β] [xz1 V]
noncomputable abbrev qEn (key:α→ β) (qO:α→ xz5 V)
  (w:α→ ℝ) (hw:∀ a,0≤ w a) (F R:Finset α) (hRF:R⊆ F)
  (H B:ℝ) (hB:0≤ B) (η:ℕ) (hH:2*η*B< H)
  (hheavy:∀ a∈ F,H≤ W3.mass w (F.filter (fun b=> key b= key a)))
  (hclean:∀ a∈ R,
   W3.mass w (F.filter (fun b=> key b= key a))≤ 
    2*W3.mass w (R.filter (fun b=> key b= key a)))
  (hload:∀ a∈ F,∀ v,
   W3.load qO w (F.filter (fun b=> key b= key a)) v≤ B)
  (a:α) (ha:a∈ R) (S:xz5 V) (hS:S.card< η):
  ∃ b∈ R,key b= key a∧ Disjoint (qO b) S:=by
 classical
 let F':=F.filter (fun b=> key b= key a)
 let R':=R.filter (fun b=> key b= key a)
 have hR'F':R'⊆ F':=by
  intro b hb
  obtain ⟨hbR,hbkey⟩:=mem_filter.mp hb
  exact mem_filter.mpr ⟨hRF hbR,hbkey⟩
 by_contra hnot
 have hcover:∀ b∈ R',(qO b ∩ S).Nonempty:=by
  intro b hb
  have hbR:=(mem_filter.mp hb).1
  have hbkey:=(mem_filter.mp hb).2
  apply Finset.not_disjoint_iff_nonempty_inter.mp
  intro hd
  exact hnot ⟨b,hbR,hbkey,hd⟩
 have hm:=W3.qBD qO w hw F' R'
  hR'F' S hcover B (hload a (hRF ha))
 have hs:(S.card:ℝ)≤ η:=by exact_mod_cast hS.le
 have hm':W3.mass w R'≤ (η:ℝ)*B:=
  hm.trans (xt2 hs hB)
 have hh:=hheavy a (hRF ha)
 have hc:=hclean a ha
 change H≤ W3.mass w F' at hh
 change W3.mass w F'≤ 2*W3.mass w R' at hc
 linarith
variable {A:Type*} [xz4 A] [xz1 A] [xz4 V]
def qU (L:xz5 A) (f:A→ V):L→ V:=fun a=> f a
def qBF (L:xz5 A) (f:A→ V):xz5 V:=
 (univ \ L).image f
noncomputable abbrev qBe
  (F R:xz5 (A→ V)) (L:xz5 A) (w:(A→ V)→ ℝ)
  (hw:∀ f,0≤ w f) (hRF:R⊆ F) (H B:ℝ) (hB:0≤ B)
  (η:ℕ) (hH:2*η*B< H)
  (hheavy:∀ f∈ F,H≤ W3.mass w
   (F.filter (fun g=> qU L g= qU L f)))
  (hclean:∀ f∈ R,W3.mass w
   (F.filter (fun g=> qU L g= qU L f))≤ 2*W3.mass w
    (R.filter (fun g=> qU L g= qU L f)))
  (hload:∀ f∈ F,∀ v,W3.load (qBF L) w
   (F.filter (fun g=> qU L g= qU L f)) v≤ B):
  W4.qAh η R L:=by
 intro f hf S hS
 obtain ⟨g,hg,hkey,hdisj⟩:=qEn (qU L) (qBF L)
  w hw F R hRF H B hB η hH hheavy hclean hload f hf S hS
 refine ⟨g,hg,?_,?_⟩
 ·
  intro a ha
  exact congrFun hkey (⟨a,ha⟩:L)
 ·
  intro a ha hga
  apply Finset.disjoint_left.mp hdisj _ hga
  exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩,rfl⟩
noncomputable abbrev qDZ (key:α→ β) (w:α→ ℝ) (F:Finset α) (H:ℝ)
  (hbound:∀ b∈ F.image key,
   W0.mass w (W0.qb key F b)≤ H):
  W0.mass w F≤ (F.image key).card*H:=by
 classical
 rw [← W0.qw key w F]
 have hpoint:∀ b,
   W0.mass w (W0.qb key F b)≤ 
    if b∈ F.image key then H else 0:=by
  intro b
  by_cases hb:b∈ F.image key
  ·
   simpa only [if_pos hb] using hbound b hb
  ·
   have hf:W0.qb key F b=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨haF,hkey⟩:=mem_filter.mp ha
    exact hb (mem_image.mpr ⟨a,haF,hkey⟩)
   simp [hf,W0.mass,hb]
 have hs:=Finset.sum_le_sum (s:=(univ:Finset β)) (fun b _=> hpoint b)
 have hfilter:(univ:Finset β).filter (fun b=> b∈ F.image key)= F.image key:=by
  ext b
  simp
 simpa only [← Finset.sum_filter,hfilter,
  Finset.sum_const,nsmul_eq_mul] using hs
end W7
namespace W8
open Finset
variable {V:Type*} [xz4 V] [xz1 V]
def degree (R:V→ V→ Prop) [xz2 R] (x:V):ℕ:=
 (univ.filter (R x)).card
noncomputable def qAD (R:V→ V→ Prop) [xz2 R] (x y:V):ℝ:=
 if R x y then 1 / (degree R x:ℝ) else 0
def qI (D L:ℝ) (b:Bool):ℝ:=if b then D else L
noncomputable def qN (D L:ℝ):ℕ→ Bool→ ℝ
 | 0,b=> 1 / qI D L b
 | n+1,b=> qI D L (!b)*qN D L n (!b)
noncomputable def qR (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ):{n:ℕ}→ V→(Fin n→ V)→ ℝ
 | 0,x,_=> (degree R x:ℝ) / qI D L (qA x)
 | n+1,x,f=> if R x (f 0) then
   (qI D L (qA (f 0)) / (degree R (f 0):ℝ))*
    qR R qA D L (f 0) (Fin.tail f) else 0
noncomputable abbrev qCS (R:V→ V→ Prop) [xz2 R] (x y:V):
  0≤ qAD R x y:=by
 unfold qAD
 split_ifs<;> positivity
noncomputable abbrev qCT (R:V→ V→ Prop) [xz2 R]
  (hdeg:∀ x,0< degree R x) (x:V):(∑ y,qAD R x y)=1:=by
 unfold qAD
 rw [← Finset.sum_filter]
 simp only [Finset.sum_const,nsmul_eq_mul]
 change (degree R x:ℝ)*(1 / (degree R x:ℝ))=1
 have hd:(degree R x:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt (hdeg x))
 field_simp
noncomputable abbrev qEA (R:V→ V→ Prop) [xz2 R]
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ)) (x y:V):
  qAD R x y≤ 1 / d:=by
 unfold qAD
 split_ifs
 ·
  exact one_div_le_one_div_of_le hd (hmin x)
 ·
  positivity
noncomputable abbrev qf (D L:ℝ) (hD:0< D) (hL:0< L) (b:Bool):0< qI D L b:=by
 cases b<;> assumption
noncomputable abbrev qBE (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (b:Bool):
  0< qN D L n b:=by
 induction n generalizing b with
 | zero=> exact one_div_pos.mpr (qf D L hD hL b)
 | succ n ih=> exact mul_pos (qf D L hD hL _) (ih _)
noncomputable abbrev qDX (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0) (b:Bool):
  qN D L 1 b=1:=by
 cases b<;> simp [qN,qI,hD,hL]
noncomputable abbrev qJM (D L:ℝ) (n:ℕ) (b:Bool):
  qN D L (n+2) b= D*L*qN D L n b:=by
 simp only [qN,Bool.not_not]
 cases b<;> simp only [qI,Bool.not_false,Bool.not_true,Bool.false_eq_true,
  ↓reduceIte]<;> ring
noncomputable abbrev qLU (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0) (k:ℕ) (b:Bool):
  qN D L (2*k+1) b=(D*L)^k:=by
 induction k with
 | zero=> simpa using qDX D L hD hL b
 | succ k ih=>
  have hn:2*(k+1)+1=(2*k+1)+2:=by omega
  rw [hn,qJM,ih,pow_succ]
  ring
noncomputable abbrev qFK (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0) (k:ℕ) (b:Bool):
  qN D L (2*(k+1)) b= qI D L (!b)*(D*L)^k:=by
 have hn:2*(k+1)=(2*k+1)+1:=by omega
 rw [hn,qN,qLU D L hD hL]
noncomputable abbrev qBj (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ)
  (n:ℕ) (x:V) (f:Fin n→ V):
  qR R qA D L x f=
   (degree R x:ℝ)*qN D L n (qA x)*
    W1.qc (qAD R) x f:=by
 induction n generalizing x with
 | zero=> simp [qR,qN,W1.qc,div_eq_mul_inv]
 | succ n ih=>
  simp only [qR,W1.qc]
  by_cases hxy:R x (f 0)
  ·
   rw [if_pos hxy,ih,qN]
   simp only [qAD,if_pos hxy]
   rw [hcolor x (f 0) hxy]
   have hx:(degree R x:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt (hdeg x))
   have hy:(degree R (f 0):ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt (hdeg (f 0)))
   field_simp [hx,hy]
   <;> ring
  ·
   simp [hxy,qAD]
noncomputable abbrev qAc (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (n:ℕ) (x:V):
  (∑ f:Fin n→ V,qR R qA D L x f)=
   (degree R x:ℝ)*qN D L n (qA x):=by
 simp_rw [qBj R qA hcolor hdeg D L n x]
 rw [← Finset.mul_sum,W1.qFc (qAD R) (qCT R hdeg)]
 ring
noncomputable abbrev qDo (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (n:ℕ) (S:xz5 V) (x:V):
  (∑ f:Fin n→ V,if W1.qAC S x f then
   qR R qA D L x f else 0)=
   (degree R x:ℝ)*qN D L n (qA x)*
    W1.qk (qAD R) n S x:=by
 simp_rw [qBj R qA hcolor hdeg D L n x]
 rw [← W1.qGJ,Finset.mul_sum]
 apply xt3 rfl
 intro f _
 split_ifs<;> simp
noncomputable abbrev qBK (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ))
  (n:ℕ) (S:xz5 V) (x:V)
  (hlarge:2*(n:ℝ)*((S.card:ℝ)+n)≤ d):
  ((degree R x:ℝ)*qN D L n (qA x)) / 2≤ 
   ∑ f:Fin n→ V,if W1.qAC S x f then
    qR R qA D L x f else 0:=by
 rw [qDo R qA hcolor hdeg]
 have hh:=W1.qHH (qAD R) (qCS R)
  (qCT R hdeg) d hd (qEA R d hd hmin) n S x hlarge
 have hc:0≤ (degree R x:ℝ)*qN D L n (qA x):=
  xt5 (xt0 _) (qBE D L hD hL n _).le
 have hm:=xt1 hh hc
 simpa only [div_eq_mul_inv,one_mul] using hm
noncomputable abbrev qJs (R:V→ V→ Prop) [xz2 R] (qA:V→ Bool)
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (x:V) (f:Fin 1→ V):
  qR R qA D L x f= if R x (f 0) then 1 else 0:=by
 simp only [qR]
 split_ifs
 ·
  have hd:(degree R (f 0):ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt (hdeg (f 0)))
  have hs:=ne_of_gt (qf D L hD hL (qA (f 0)))
  field_simp
 ·
  rfl
noncomputable abbrev qGL (R:V→ V→ Prop) [xz2 R] (qA:V→ Bool)
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree R x:ℝ)):
  ∀ n:ℕ,∀ x (f:Fin (n+1)→ V),qR R qA D L x f≤ 1:=by
 intro n
 induction n with
 | zero=>
  intro x f
  rw [qJs R qA hdeg D L hD hL]
  split_ifs<;> norm_num
 | succ n ih=>
  intro x f
  change (if R x (f 0) then
   (qI D L (qA (f 0)) / (degree R (f 0):ℝ))*
    qR R qA D L (f 0) (Fin.tail f) else 0)≤ 1
  by_cases hxy:R x (f 0)
  ·
   rw [if_pos hxy]
   have hq0:0≤ qI D L (qA (f 0)) / (degree R (f 0):ℝ):=
    div_nonneg (qf D L hD hL _).le (xt0 _)
   have hd:(0:ℝ)< degree R (f 0):=by exact_mod_cast hdeg (f 0)
   have hq1:qI D L (qA (f 0)) / (degree R (f 0):ℝ)≤ 1:=
    (div_le_one hd).mpr (hmin _)
   exact (xt1 (ih (f 0) (Fin.tail f)) hq0).trans (by simpa using hq1)
  ·
   rw [if_neg hxy]
   norm_num
noncomputable abbrev qP (R:V→ V→ Prop) [xz2 R] (qA:V→ Bool)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (x:V) (f:Fin n→ V):
  0≤ qR R qA D L x f:=by
 induction n generalizing x with
 | zero=> exact div_nonneg (xt0 _) (qf D L hD hL _).le
 | succ n ih=>
  change 0≤ if R x (f 0) then
   (qI D L (qA (f 0)) / (degree R (f 0):ℝ))*
    qR R qA D L (f 0) (Fin.tail f) else 0
  split_ifs
  ·
   exact xt5 (div_nonneg (qf D L hD hL _).le (xt0 _)) (ih _ _)
  ·
   exact le_rfl
noncomputable abbrev qBk (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (x:V) (f:Fin n→ V):
  0< qR R qA D L x f↔(x::List.ofFn f).IsChain R:=by
 induction n generalizing x with
 | zero=>
  have hd:(0:ℝ)< degree R x:=by exact_mod_cast hdeg x
  simp [qR,div_pos hd (qf D L hD hL _)]
 | succ n ih=>
  change (0< if R x (f 0) then
   (qI D L (qA (f 0)) / (degree R (f 0):ℝ))*
    qR R qA D L (f 0) (Fin.tail f) else 0)↔_
  rw [List.ofFn_succ,List.isChain_cons_cons]
  by_cases hxy:R x (f 0)
  ·
   rw [if_pos hxy]
   have hd:(0:ℝ)< degree R (f 0):=by exact_mod_cast hdeg (f 0)
   have hq:0< qI D L (qA (f 0)) / (degree R (f 0):ℝ):=
    div_pos (qf D L hD hL _) hd
   rw [mul_pos_iff_of_pos_left hq,ih]
   constructor
   ·
    intro hc
    exact ⟨hxy,hc⟩
   ·
    exact fun hc=> hc.2
  ·
   simp [hxy]
noncomputable def qB (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ) (f:Fin (n+1)→ V):ℝ:=
 qR R qA D L (f 0) (Fin.tail f)
noncomputable def qAI (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (n:ℕ) (b:Bool):xz5 (Fin (n+1)→ V):=by
 classical
 exact univ.filter (fun f=> qA (f 0)= b∧ Function.Injective f∧(List.ofFn f).IsChain R)
noncomputable abbrev qJl (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ) (b:Bool):
  (∑ f∈ qAI R qA n b,qB R qA D L n f)=
   ∑ x∈ univ.filter (fun x=> qA x= b),∑ f:Fin n→ V,
    if Function.Injective (Fin.cons x f)∧(x::List.ofFn f).IsChain R then
     qR R qA D L x f else 0:=by
 classical
 unfold qAI
 rw [Finset.sum_filter,W1.qBV,Finset.sum_filter]
 apply xt3 rfl
 intro x _
 by_cases hx:qA x= b
 ·
  simp [hx,qB,List.ofFn_cons]
 ·
  simp [hx,qB]
noncomputable abbrev qDL (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (x:V) (f:Fin n→ V):
  (if W1.qAC ∅ x f then qR R qA D L x f else 0)≤ 
   (if Function.Injective (Fin.cons x f)∧(x::List.ofFn f).IsChain R then
    qR R qA D L x f else 0):=by
 classical
 by_cases hf:W1.qAC ∅ x f= true
 ·
  rw [if_pos hf]
  have hinj:=(W1.qBr n ∅ x f hf).1
  by_cases hc:(x::List.ofFn f).IsChain R
  ·
   rw [if_pos ⟨hinj,hc⟩]
  ·
   have hn:¬ 0< qR R qA D L x f:=by
    rw [qBk R qA hdeg D L hD hL]
    exact hc
   have hz:qR R qA D L x f=0:=
    le_antisymm (le_of_not_gt hn) (qP R qA D L hD hL n x f)
   simp [hz]
 ·
  rw [if_neg hf]
  split_ifs
  ·
   exact qP R qA D L hD hL n x f
  ·
   exact le_rfl
noncomputable abbrev qDh (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ))
  (n:ℕ) (b:Bool) (hlarge:2*(n:ℝ)*n≤ d):
  (qN D L n b*(∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ))) / 2≤ 
   ∑ f∈ qAI R qA n b,qB R qA D L n f:=by
 classical
 rw [qJl]
 have hpoint:∀ x∈ univ.filter (fun x=> qA x= b),
   ((degree R x:ℝ)*qN D L n b) / 2≤ 
    ∑ f:Fin n→ V,
     if Function.Injective (Fin.cons x f)∧(x::List.ofFn f).IsChain R then
      qR R qA D L x f else 0:=by
  intro x hx
  have hc:=(mem_filter.mp hx).2
  have hfresh:=qBK R qA hcolor hdeg D L hD hL d hd hmin n ∅ x
   (by simpa using hlarge)
  rw [hc] at hfresh
  exact hfresh.trans (Finset.sum_le_sum (fun f _=>
   qDL R qA hdeg D L hD hL n x f))
 calc
  (qN D L n b*(∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ))) / 2=
    ∑ x∈ univ.filter (fun x=> qA x= b),((degree R x:ℝ)*qN D L n b) / 2:=by
   simp only [div_eq_mul_inv,← Finset.sum_mul]
   ring
  _≤ _:=Finset.sum_le_sum hpoint
noncomputable def qD (R:V→ V→ Prop) [xz2 R]
  (q:V→ ℝ) (p:List V):ℝ:=
 if p.IsChain R then ((p.tail.dropLast).map q).prod else 0
noncomputable abbrev qDg (R:V→ V→ Prop) [xz2 R] (qA:V→ Bool)
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L):
  ∀ n:ℕ,∀ x (f:Fin (n+1)→ V),
   qR R qA D L x f= qD R
    (fun v=> qI D L (qA v) / (degree R v:ℝ)) (x::List.ofFn f):=by
 intro n
 induction n with
 | zero=>
  intro x f
  rw [qJs R qA hdeg D L hD hL]
  simp [qD,List.ofFn_succ]
 | succ n ih=>
  intro x f
  let T:=List.ofFn (Fin.tail f)
  have hT:T ≠ []:=by
   intro he
   have hh:=congrArg List.length he
   simp [T] at hh
  have hof:List.ofFn f= f 0::T:=List.ofFn_succ (f:=f)
  change (if R x (f 0) then (qI D L (qA (f 0)) / (degree R (f 0):ℝ))*
   qR R qA D L (f 0) (Fin.tail f) else 0)=_
  rw [ih]
  unfold qD
  rw [hof]
  simp only [List.isChain_cons_cons,List.tail_cons,
   List.dropLast_cons_of_ne_nil hT,List.map_cons,List.prod_cons]
  by_cases hxy:R x (f 0)
  ·
   by_cases hc:(f 0::T).IsChain R<;> simp [hxy,hc,T]
  ·
   simp [hxy]
noncomputable abbrev qAW (R:V→ V→ Prop) [xz2 R]
  (hsym:Symmetric R) (q:V→ ℝ) (p:List V):
  qD R q p.reverse= qD R q p:=by
 have hrel:(fun x y=> R y x)= R:=by
  funext x y
  exact propext ⟨fun h=> hsym h,fun h=> hsym h⟩
 have hint:p.reverse.tail.dropLast= p.tail.dropLast.reverse:=by
  rw [List.tail_reverse,List.dropLast_reverse,List.tail_dropLast]
 unfold qD
 simp only [List.isChain_reverse,hrel,hint,List.map_reverse,List.prod_reverse]
noncomputable abbrev qCQ {n:ℕ} (f:Fin n→ V):
  List.ofFn (fun i=> f i.rev)=(List.ofFn f).reverse:=by
 apply List.ext_getElem
 ·
  simp
 ·
  intro i hi hj
  simp only [List.getElem_ofFn,List.getElem_reverse,List.length_ofFn]
  apply congrArg f
  apply Fin.ext
  simp [Fin.rev]<;> omega
noncomputable abbrev qDS (R:V→ V→ Prop) [xz2 R]
  (hsym:Symmetric R) (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (f:Fin (n+2)→ V):
  qB R qA D L (n+1) (fun i=> f i.rev)= qB R qA D L (n+1) f:=by
 have hnat:∀ g:Fin (n+2)→ V,
   qB R qA D L (n+1) g= qD R
    (fun v=> qI D L (qA v) / (degree R v:ℝ)) (List.ofFn g):=by
  intro g
  unfold qB
  rw [qDg R qA hdeg D L hD hL]
  exact congrArg (qD R
   (fun v=> qI D L (qA v) / (degree R v:ℝ))) (List.ofFn_succ (f:=g)).symm
 rw [hnat,hnat,qCQ,qAW R hsym]
noncomputable abbrev qCE (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (f:Fin (n+2)→ V):
  qB R qA D L (n+1) f= qD R
   (fun v=> qI D L (qA v) / (degree R v:ℝ)) (List.ofFn f):=by
 unfold qB
 rw [qDg R qA hdeg D L hD hL]
 exact congrArg (qD R
  (fun v=> qI D L (qA v) / (degree R v:ℝ))) (List.ofFn_succ (f:=f)).symm
end W8
namespace W9
open Finset
variable {M N:Type*} [xz4 M] [xz4 N] [xz1 M] [xz1 N]
def qo (R:M→ N→ Prop) [xz2 R] (B:xz5 N) (x:M):ℝ:=
 ∑ y∈ B,if R x y then 1 else 0
def qF (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N):ℝ:=
 ∑ x∈ A,qo R B x
noncomputable abbrev qIt (R:M→ N→ Prop) [xz2 R] (B:xz5 N) (x:M):
  0≤ qo R B x:=by
 apply xt4
 intro y _
 split_ifs<;> norm_num
noncomputable abbrev qBl (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N):
  0≤ qF R A B:=xt4 (fun x _=> qIt R B x)
noncomputable abbrev qDW (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N):
  qF R A B= qF (fun y x=> R x y) B A:=by
 unfold qF qo
 exact Finset.sum_comm
noncomputable abbrev qKO (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N)
  (x:M) (hx:x∈ A):
  qF R (A.erase x) B+qo R B x= qF R A B:=
 Finset.sum_erase_add A (qo R B) hx
noncomputable abbrev qLq (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N)
  (y:N) (hy:y∈ B):
  qF R A (B.erase y)+qo (fun y x=> R x y) A y= qF R A B:=by
 rw [qDW R A (B.erase y),qDW R A B]
 exact qKO (fun y x=> R x y) B A y hy
noncomputable abbrev qGR (R:M→ N→ Prop) [xz2 R]
  (D L:ℝ) (hD:0≤ D) (hL:0≤ L):
  ∃ A:xz5 M,∃ B:xz5 N,
   qF R univ univ - D*Fintype.card M - L*Fintype.card N≤ qF R A B∧
   (∀ x∈ A,D≤ qo R B x)∧
   (∀ y∈ B,L≤ qo (fun y x=> R x y) A y):=by
 classical
 let score:xz5 M→ xz5 N→ ℝ:=fun A B=>
  qF R A B - D*A.card - L*B.card
 let C:=(univ:xz5 M).powerset ×ˢ (univ:xz5 N).powerset
 have hC:(univ,univ)∈ C:=by simp [C]
 obtain ⟨p,hp,hmax⟩:=Finset.exists_max_image C (fun p=> score p.1 p.2) ⟨_,hC⟩
 let A:=p.1
 let B:=p.2
 have hmaximum:∀ A' B',score A' B'≤ score A B:=by
  intro A' B'
  exact hmax (A',B') (by simp [C])
 refine ⟨A,B,?_,?_,?_⟩
 ·
  have hstart:=hmaximum univ univ
  have hcostA:0≤ D*(A.card:ℝ):=xt5 hD (xt0 _)
  have hcostB:0≤ L*(B.card:ℝ):=xt5 hL (xt0 _)
  dsimp [score] at hstart
  linarith
 ·
  intro x hx
  have hm:=hmaximum (A.erase x) B
  have he:=qKO R A B x hx
  have hc:((A.erase x).card:ℝ)+1= A.card:=by
   exact_mod_cast (card_erase_add_one hx)
  dsimp [score] at hm
  linear_combination hm - he+D*hc
 ·
  intro y hy
  have hm:=hmaximum A (B.erase y)
  have he:=qLq R A B y hy
  have hc:((B.erase y).card:ℝ)+1= B.card:=by
   exact_mod_cast (card_erase_add_one hy)
  dsimp [score] at hm
  linear_combination hm - he+L*hc
noncomputable abbrev qAs (R:M→ N→ Prop) [xz2 R]
  (hM:0< Fintype.card M) (hN:0< Fintype.card N):
  ∃ A:xz5 M,∃ B:xz5 N,
   qF R univ univ / 2≤ qF R A B∧
   (∀ x∈ A,qF R univ univ / (4*Fintype.card M)≤ qo R B x)∧
   (∀ y∈ B,qF R univ univ / (4*Fintype.card N)≤ 
    qo (fun y x=> R x y) A y):=by
 have hM':(0:ℝ)< Fintype.card M:=by exact_mod_cast hM
 have hN':(0:ℝ)< Fintype.card N:=by exact_mod_cast hN
 have he:=qBl R univ univ
 obtain ⟨A,B,hE,hrow,hcol⟩:=qGR R
  (qF R univ univ / (4*Fintype.card M))
  (qF R univ univ / (4*Fintype.card N)) (by positivity) (by positivity)
 refine ⟨A,B,?_,hrow,hcol⟩
 have heq:qF R univ univ -
   qF R univ univ / (4*Fintype.card M)*Fintype.card M -
   qF R univ univ / (4*Fintype.card N)*Fintype.card N=
    qF R univ univ / 2:=by
  field_simp
  <;> ring
 rwa [heq] at hE
end W9
namespace WA
open Finset
variable {M N:Type*} [xz4 M] [xz4 N] [xz1 M] [xz1 N]
def qm (R:M→ N→ Prop):M ⊕ N→ M ⊕ N→ Prop
 | .inl x,.inr y=> R x y
 | .inr y,.inl x=> R x y
 | _,_=> False
instance (R:M→ N→ Prop) [xz2 R]:xz2 (qm R):=by
 intro v w
 cases v<;> cases w<;> dsimp [qm]<;> infer_instance
def qA:M ⊕ N→ Bool
 | .inl _=> true
 | .inr _=> false
noncomputable abbrev qCH (R:M→ N→ Prop) (v w:M ⊕ N) (h:qm R v w):
  qA w=!(qA v):=by
 cases v<;> cases w<;> simp_all [qm,qA]
def qn (R:M→ N→ Prop):xz6 (M ⊕ N) where
 Adj:=qm R
 symm:=⟨by intro v w h; cases v<;> cases w<;> simp_all [qm]⟩
 loopless:=⟨by intro v; cases v<;> simp [qm]⟩
instance (R:M→ N→ Prop) [xz2 R]:xz2 (qn R).Adj:=
 inferInstanceAs (xz2 (qm R))
noncomputable abbrev qIQ (R:M→ N→ Prop) [xz2 R] (v:M ⊕ N):
  (W8.degree (qm R) v:ℝ)=
   ∑ w,if qm R v w then 1 else 0:=by
 rw [← Finset.sum_filter]
 simp [W8.degree]
noncomputable abbrev qCb (R:M→ N→ Prop) [xz2 R] (x:M):
  (W8.degree (qm R) (.inl x):ℝ)=
   W9.qo R univ x:=by
 rw [qIQ,Fintype.sum_sum_type]
 simp [qm,W9.qo]
noncomputable abbrev qDV (R:M→ N→ Prop) [xz2 R] (y:N):
  (W8.degree (qm R) (.inr y):ℝ)=
   W9.qo (fun y x=> R x y) univ y:=by
 rw [qIQ,Fintype.sum_sum_type]
 simp [qm,W9.qo]
noncomputable abbrev qKd (R:M→ N→ Prop) [xz2 R] (v:M ⊕ N):
  (qn R).degree v= W8.degree (qm R) v:=by
 unfold SimpleGraph.degree
 rw [SimpleGraph.neighborFinset_eq_filter]
 rfl
noncomputable abbrev qER (R:M→ N→ Prop) [xz2 R]:
  ((qn R).edgeFinset.card:ℝ)= W9.qF R univ univ:=by
 have hs:(∑ v:M ⊕ N,((qn R).degree v:ℝ))=
   2*((qn R).edgeFinset.card:ℝ):=by
  exact_mod_cast (qn R).sum_degrees_eq_twice_card_edges
 simp_rw [qKd] at hs
 rw [Fintype.sum_sum_type] at hs
 simp_rw [qCb,qDV] at hs
 change W9.qF R univ univ+
  W9.qF (fun y x=> R x y) univ univ=
   2*((qn R).edgeFinset.card:ℝ) at hs
 have hflip:W9.qF (fun y x=> R x y) univ univ=
   W9.qF R univ univ:=(W9.qDW R univ univ).symm
 rw [hflip] at hs
 linarith
noncomputable abbrev qBR (H:xz6 (M ⊕ N))
  (hM:∀ x y:M,¬ H.Adj (.inl x) (.inl y))
  (hN:∀ x y:N,¬ H.Adj (.inr x) (.inr y)):
  qn (fun x y=> H.Adj (.inl x) (.inr y))= H:=by
 ext v w
 cases v<;> cases w<;> simp [qn,qm,hM,hN,H.adj_comm]
def qAN (R:M→ N→ Prop) (A:xz5 M) (B:xz5 N):A→ B→ Prop:=
 fun x y=> R x y
instance (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N):
  xz2 (qAN R A B):=fun x y=> inferInstanceAs (Decidable (R x y))
noncomputable abbrev qDU (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N) (x:A):
  W9.qo (qAN R A B) univ x=
   W9.qo R B x:=by
 simp only [W9.qo,qAN]
 exact Finset.sum_coe_sort B (fun y=> if R x y then (1:ℝ) else 0)
noncomputable abbrev qGz (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N) (y:B):
  W9.qo (fun y x=> qAN R A B x y) univ y=
   W9.qo (fun y x=> R x y) A y:=by
 simp only [W9.qo,qAN]
 exact Finset.sum_coe_sort A (fun x=> if R x y then (1:ℝ) else 0)
noncomputable abbrev qEU (R:M→ N→ Prop) [xz2 R] (A:xz5 M) (B:xz5 N):
  W9.qF (qAN R A B) univ univ=
   W9.qF R A B:=by
 simp only [W9.qF]
 simp_rw [qDU]
 exact Finset.sum_coe_sort A (fun x=> W9.qo R B x)
end WA
namespace WB
open Finset
variable {A P V:Type*} [xz4 A] [xz1 A] [xz1 V] [Nonempty P]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBq (qO:P→ xz5 V) (Avail:A→ P→ Prop)
  (S₀:xz5 V) (t B:ℕ) (hB:S₀.card+Fintype.card A*t≤ B)
  (hAvail:∀ a,∀ S:xz5 V,S.card≤ B→
   ∃ p,Avail a p∧(qO p).card≤ t∧ Disjoint (qO p) S):
  ∃ p:A→ P,
   (∀ a,Avail a (p a)∧(qO (p a)).card≤ t∧ Disjoint (qO (p a)) S₀)∧
   ∀ a b,a ≠ b→ Disjoint (qO (p a)) (qO (p b)):=by
 classical
 have hmain:∀ F:xz5 A,∃ p:A→ P,
   (∀ a∈ F,Avail a (p a)∧(qO (p a)).card≤ t∧ Disjoint (qO (p a)) S₀)∧
   ∀ a∈ F,∀ b∈ F,a ≠ b→ Disjoint (qO (p a)) (qO (p b)):=by
  intro F
  induction F using Finset.induction_on with
  | empty=>
   exact ⟨fun _=> Classical.choice (inferInstance:Nonempty P),by simp,by simp⟩
  | @insert a F ha ih=>
   obtain ⟨p,hp,hdisj⟩:=ih
   let W:=F.biUnion (fun b=> qO (p b))
   have hW:W.card≤ F.card*t:=by
    calc
     W.card≤ ∑ b∈ F,(qO (p b)).card:=card_biUnion_le
     _≤ ∑ _b∈ F,t:=Finset.sum_le_sum (fun b hb=> (hp b hb).2.1)
     _= F.card*t:=by simp
   have hbound:(S₀ ∪ W).card≤ B:=by
    calc
     (S₀ ∪ W).card≤ S₀.card+W.card:=card_union_le _ _
     _≤ S₀.card+F.card*t:=Nat.add_le_add_left hW _
     _≤ S₀.card+Fintype.card A*t:=
      Nat.add_le_add_left (Nat.mul_le_mul_right t (card_le_univ F)) _
     _≤ B:=hB
   obtain ⟨q,hqA,hqcard,hqdisj⟩:=hAvail a (S₀ ∪ W) hbound
   have hqS:Disjoint (qO q) S₀:=
    hqdisj.mono_right (subset_union_left)
   have hqold:∀ b∈ F,Disjoint (qO q) (qO (p b)):=by
    intro b hb
    apply Finset.disjoint_left.mpr
    intro v hvq hvp
    exact Finset.disjoint_left.mp hqdisj hvq
     (mem_union_right S₀ (mem_biUnion.mpr ⟨b,hb,hvp⟩))
   refine ⟨Function.update p a q,?_,?_⟩
   ·
    intro b hb
    by_cases hba:b= a
    ·
     subst b
     simpa only [Function.update_self] using And.intro hqA (And.intro hqcard hqS)
    ·
     have hbF:b∈ F:=(mem_insert.mp hb).resolve_left hba
     simpa only [Function.update_of_ne hba] using hp b hbF
   ·
    intro b hb c hc hbc
    by_cases hba:b= a
    ·
     subst b
     have hca:c ≠ a:=Ne.symm hbc
     have hcF:c∈ F:=(mem_insert.mp hc).resolve_left hca
     simpa only [Function.update_self,Function.update_of_ne hca] using hqold c hcF
    ·
     have hbF:b∈ F:=(mem_insert.mp hb).resolve_left hba
     by_cases hca:c= a
     ·
      subst c
      simpa only [Function.update_self,Function.update_of_ne hba] using (hqold b hbF).symm
     ·
      have hcF:c∈ F:=(mem_insert.mp hc).resolve_left hca
      simpa only [Function.update_of_ne hba,Function.update_of_ne hca] using
       hdisj b hbF c hcF hbc
 obtain ⟨p,hp,hd⟩:=hmain univ
 exact ⟨p,fun a=> hp a (mem_univ _),fun a b=> hd a (mem_univ _) b (mem_univ _)⟩
end WB
namespace WC
def qGG {B I V:Type} (qZ:B ↪ V) (internal:I ↪ V)
  (hdisj:∀ z b,internal z ≠ qZ b):B ⊕ I ↪ V where
 toFun:=Sum.elim qZ internal
 inj':=by
  intro x y hxy
  cases x with
  | inl b=>
   cases y with
   | inl b'=> exact congrArg Sum.inl (qZ.injective hxy)
   | inr z=> exact (hdisj z b hxy.symm).elim
  | inr z=>
   cases y with
   | inl b=> exact (hdisj z b hxy).elim
   | inr z'=> exact congrArg Sum.inr (internal.injective hxy)
def qL {B E V:Type} (H:xz6 V) (ends:E→ B × B)
  (length copies:ℕ):Prop:=
 ∃ f:(B ⊕ (E × Fin copies × Fin (length - 1))) ↪ V,
  ∀ (e:E) (i:Fin copies),
   (f (Sum.inl (ends e).1)::
    (List.ofFn (fun j:Fin (length - 1)=> f (Sum.inr (e,i,j)))++
     [f (Sum.inl (ends e).2)])).IsChain H.Adj
noncomputable abbrev qEH {B E V:Type} (H:xz6 V)
  (ends:E→ B × B) (length copies:ℕ) (qZ:B ↪ V)
  (internal:E × Fin copies × Fin (length - 1) ↪ V)
  (hdisj:∀ z b,internal z ≠ qZ b)
  (hchain:∀ e i,(qZ (ends e).1::
   (List.ofFn (fun j:Fin (length - 1)=> internal (e,i,j))++
    [qZ (ends e).2])).IsChain H.Adj):
  qL H ends length copies:=by
 let f:B ⊕ (E × Fin copies × Fin (length - 1))→ V:=Sum.elim qZ internal
 have hf:Function.Injective f:=by
  intro x y hxy
  cases x with
  | inl b=>
   cases y with
   | inl b'=> exact congrArg Sum.inl (qZ.injective hxy)
   | inr z=> exact (hdisj z b hxy.symm).elim
  | inr z=>
   cases y with
   | inl b=> exact (hdisj z b hxy).elim
   | inr z'=> exact congrArg Sum.inr (internal.injective hxy)
 exact ⟨⟨f,hf⟩,hchain⟩
noncomputable abbrev qAa {V:Type*} (n:ℕ) (p:Fin (n+2)→ V):
  List.ofFn p= p 0::
   (List.ofFn (fun j:Fin n=> p ⟨j.val+1,by omega⟩)++[p (Fin.last (n+1))]):=by
 rw [List.ofFn_succ,List.ofFn_succ']
 simp only [List.concat_eq_append,Fin.tail]
 congr 2
noncomputable abbrev qDH {B E V:Type} (H:xz6 V)
  (ends:E→ B × B) (n copies:ℕ) (qZ:B ↪ V)
  (path:E→ Fin copies→ Fin (n+2)→ V)
  (hstart:∀ e i,path e i 0= qZ (ends e).1)
  (hend:∀ e i,path e i (Fin.last (n+1))= qZ (ends e).2)
  (hinj:Function.Injective (fun z:E × Fin copies × Fin n=>
   path z.1 z.2.1 ⟨z.2.2.val+1,by omega⟩))
  (hdisj:∀ (z:E × Fin copies × Fin n) b,
   path z.1 z.2.1 ⟨z.2.2.val+1,by omega⟩ ≠ qZ b)
  (hchain:∀ e i,(List.ofFn (path e i)).IsChain H.Adj):
  qL H ends (n+1) copies:=by
 have hsub:(n+1) - 1= n:=by omega
 unfold qL
 rw [hsub]
 let internal:E × Fin copies × Fin n ↪ V:=
  ⟨fun z=> path z.1 z.2.1 ⟨z.2.2.val+1,by omega⟩,hinj⟩
 refine ⟨qGG qZ internal hdisj,?_⟩
 intro e i
 have hc:=hchain e i
 rw [qAa,hstart,hend] at hc
 exact hc
end WC
namespace WD
open Finset
variable {V:Type*} [xz4 V] [xz1 V]
def qM {n:ℕ} (f:Fin (n+1)→ V) (a ℓ:ℕ) (h:a+ℓ≤ n):Fin (ℓ+1)→ V:=
 fun j=> f ⟨a+j.val,by omega⟩
noncomputable abbrev qHY {n:ℕ} (f:Fin (n+1)→ V) (h:0+n≤ n):
  qM f 0 n h= f:=by
 funext j
 apply congrArg f
 apply Fin.ext
 simp [qM]
noncomputable abbrev qKm {n:ℕ} (f:Fin (n+1)→ V)
  (a ℓ:ℕ) (h:a+ℓ≤ n) (b j:ℕ) (h':b+j≤ ℓ)
  (hfull:(a+b)+j≤ n):
  qM (qM f a ℓ h) b j h'= qM f (a+b) j hfull:=by
 funext v
 apply congrArg f
 apply Fin.ext
 simp only [qM]
 omega
noncomputable abbrev qCR {n:ℕ} (f:Fin (n+1)→ V) (hf:Function.Injective f)
  (a ℓ:ℕ) (h:a+ℓ≤ n):Function.Injective (qM f a ℓ h):=by
 intro i j hij
 have hh:=congrArg Fin.val (hf hij)
 apply Fin.ext
 dsimp [qM] at hh
 omega
noncomputable abbrev qCi (R:V→ V→ Prop) {n:ℕ} (f:Fin (n+1)→ V)
  (hf:(List.ofFn f).IsChain R) (a ℓ:ℕ) (h:a+ℓ≤ n):
  (List.ofFn (qM f a ℓ h)).IsChain R:=by
 rw [List.isChain_ofFn] at hf ⊢
 intro i hi
 have hidx:a+i+1< n+1:=by omega
 have hh:=hf (a+i) hidx
 simpa only [qM,Nat.add_assoc] using hh
def qK (η n:ℕ):ℝ:=(η:ℝ)^(n*n)
noncomputable def qS (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ)
  (F:xz5 (Fin (n+1)→ V)) (p:Fin (n+1)→ V):ℝ:=
 ∑ q∈ F.filter (fun q=> q 0= p 0∧ q (Fin.last n)= p (Fin.last n)),
  W8.qB R qA D L n q
noncomputable def qAH (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ)
  (F:xz5 (Fin (n+1)→ V)) (p:Fin (n+1)→ V):Prop:=
 p∈ F∧ qS R qA D L n F p< qK η n
noncomputable def qE (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η:ℕ) (n:ℕ):xz5 (Fin (n+1)→ V):=by
 classical
 exact univ.filter (fun f=> Function.Injective f∧(List.ofFn f).IsChain R∧
  ∀ ℓ:Fin n,0< ℓ.val→∀ a:Fin (n+1),∀ h:a.val+ℓ.val≤ n,
   qAH R qA D L η ℓ.val (qE R qA D L η ℓ.val)
    (qM f a.val ℓ.val h))
termination_by n
decreasing_by all_goals exact Fin.isLt _
noncomputable abbrev qa (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (f:Fin (n+1)→ V):
  f∈ qE R qA D L η n↔
   Function.Injective f∧(List.ofFn f).IsChain R∧
   ∀ ℓ:Fin n,0< ℓ.val→∀ a:Fin (n+1),∀ h:a.val+ℓ.val≤ n,
    qAH R qA D L η ℓ.val (qE R qA D L η ℓ.val)
     (qM f a.val ℓ.val h):=by
 classical
 rw [qE]
 simp only [Finset.mem_filter,Finset.mem_univ,true_and]
noncomputable def qg (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ):xz5 (Fin (n+1)→ V):=by
 classical
 exact (qE R qA D L η n).filter (fun f=>
  qK η n≤ qS R qA D L n (qE R qA D L η n) f)
noncomputable abbrev qCt (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ)
  (F:xz5 (Fin (n+1)→ V)) (p q:Fin (n+1)→ V)
  (h0:p 0= q 0) (hlast:p (Fin.last n)= q (Fin.last n)):
  qS R qA D L n F p= qS R qA D L n F q:=by
 unfold qS
 rw [h0,hlast]
noncomputable abbrev qAt (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (p:Fin (n+1)→ V)
  (hp:p∈ qg R qA D L η n):
  (qg R qA D L η n).filter (fun q=> q 0= p 0∧ q (Fin.last n)= p (Fin.last n))=
   (qE R qA D L η n).filter (fun q=> q 0= p 0∧ q (Fin.last n)= p (Fin.last n)):=by
 classical
 have hheavy:=(mem_filter.mp hp).2
 ext q
 constructor
 ·
  intro hq
  obtain ⟨hqH,hqend⟩:=mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_filter.mp hqH).1,hqend⟩
 ·
  intro hq
  obtain ⟨hqG,hqend⟩:=mem_filter.mp hq
  have heq:=qCt R qA D L n (qE R qA D L η n)
   q p hqend.1 hqend.2
  refine mem_filter.mpr ⟨?_,hqend⟩
  apply mem_filter.mpr
  refine ⟨hqG,?_⟩
  rw [heq]
  exact hheavy
noncomputable abbrev qBU (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (p:Fin (n+1)→ V)
  (hp:p∈ qg R qA D L η n):
  qK η n≤ qS R qA D L n (qg R qA D L η n) p:=by
 have hheavy:=(mem_filter.mp hp).2
 unfold qS
 rw [qAt R qA D L η n p hp]
 exact hheavy
noncomputable abbrev qBX (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η:ℕ):
  ∀ n:ℕ,∀ f:Fin (n+1)→ V,Function.Injective f→(List.ofFn f).IsChain R→0< n→
   ¬ qAH R qA D L η n (qE R qA D L η n) f→
   ∃ ℓ a:ℕ,∃ h:a+ℓ≤ n,0< ℓ∧ qM f a ℓ h∈ qg R qA D L η ℓ:=by
 classical
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro f hinj hchain hn hbad
  by_cases hg:f∈ qE R qA D L η n
  ·
   have hm:qK η n≤ qS R qA D L n (qE R qA D L η n) f:=by
    by_contra hh
    exact hbad ⟨hg,lt_of_not_ge hh⟩
   refine ⟨n,0,by omega,hn,?_⟩
   rw [qHY]
   exact mem_filter.mpr ⟨hg,hm⟩
  ·
   have hproper:¬ (∀ ℓ:Fin n,0< ℓ.val→∀ a:Fin (n+1),∀ h:a.val+ℓ.val≤ n,
     qAH R qA D L η ℓ.val (qE R qA D L η ℓ.val)
      (qM f a.val ℓ.val h)):=by
    intro hh
    exact hg ((qa R qA D L η n f).mpr ⟨hinj,hchain,hh⟩)
   push_neg at hproper
   obtain ⟨ℓ,hℓ,a,hbound,hnot⟩:=hproper
   obtain ⟨j,b,hbj,hj,hmem⟩:=ih ℓ.val ℓ.isLt
    (qM f a.val ℓ.val hbound) (qCR f hinj _ _ hbound)
    (qCi R f hchain _ _ hbound) hℓ hnot
   have hfull:(a.val+b)+j≤ n:=by omega
   rw [qKm f a.val ℓ.val hbound b j hbj hfull] at hmem
   exact ⟨j,a.val+b,hfull,hj,hmem⟩
end WD
namespace WE
open W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qDx (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ)
  (x y z:V) (A B:List V):
  qD R q (x::((A++y::B)++[z]))=
   q y*qD R q (x::(A++[y]))*
    qD R q (y::(B++[z])):=by
 have hc:(x::((A++y::B)++[z])).IsChain R↔
   (x::(A++[y])).IsChain R∧(y::(B++[z])).IsChain R:=by
  simpa only [List.append_assoc,List.cons_append] using
   (List.isChain_cons_split (R:=R) (a:=x) (c:=y) (l₁:=A) (l₂:=B++[z]))
 unfold qD
 simp only [List.tail_cons,List.dropLast_concat,List.map_append,
  List.map_cons,List.prod_append,List.prod_cons]
 by_cases hleft:(x::(A++[y])).IsChain R
 ·
  by_cases hright:(y::(B++[z])).IsChain R
  ·
   have hfull:=hc.mpr ⟨hleft,hright⟩
   simp only [if_pos hfull,if_pos hleft,if_pos hright]
   ring
  ·
   have hfull:¬(x::((A++y::B)++[z])).IsChain R:=fun h=> hright (hc.mp h).2
   simp only [if_neg hfull,if_pos hleft,if_neg hright,mul_zero,zero_mul]
 ·
  have hfull:¬(x::((A++y::B)++[z])).IsChain R:=fun h=> hleft (hc.mp h).1
  simp only [if_neg hfull,if_neg hleft,mul_zero,zero_mul]
noncomputable abbrev qIq (q:V→ ℝ) (hq:∀ v,0≤ q v) (A:List V):
  0≤ (A.map q).prod:=by
 induction A with
 | nil=> simp
 | cons a A ih=> simpa only [List.map_cons,List.prod_cons] using xt5 (hq a) ih
noncomputable abbrev qFR (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ)
  (hq:∀ v,0≤ q v) (A:List V):0≤ qD R q A:=by
 unfold qD
 split_ifs
 ·
  exact qIq q hq _
 ·
  exact le_rfl
noncomputable abbrev qID (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ)
  (hq:∀ v,0≤ q v) (hqu:∀ v,q v≤ 1) (x y z:V) (A B:List V):
  qD R q (x::((A++y::B)++[z]))≤ 
   qD R q (x::(A++[y]))*qD R q (y::(B++[z])):=by
 rw [qDx]
 have hprod:=xt5 (qFR R q hq (x::(A++[y])))
  (qFR R q hq (y::(B++[z])))
 calc
  q y*qD R q (x::(A++[y]))*qD R q (y::(B++[z]))=
    q y*(qD R q (x::(A++[y]))*qD R q (y::(B++[z]))):=by ring
  _≤ 1*(qD R q (x::(A++[y]))*qD R q (y::(B++[z]))):=
   xt2 (hqu y) hprod
  _=_:=one_mul _
end WE
namespace WF
open Finset
variable {α β:Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
noncomputable abbrev qGH (w:α→ ℝ) (F:Finset α) (c:ℝ)
  (hc:∀ a∈ F,w a= c):W0.mass w F=(F.card:ℝ)*c:=by
 unfold W0.mass
 calc
  (∑ a∈ F,w a)=∑ _a∈ F,c:=xt3 rfl hc
  _=(F.card:ℝ)*c:=by simp
noncomputable abbrev qEB (key:α→ β) (w:α→ ℝ)
  (hw:∀ a,0≤ w a) (U R:Finset α) (hRU:R⊆ U) (small large:ℕ)
  (hsmall:∀ b,(W0.qb key R b).card≤ small)
  (hlarge:∀ b,(W0.qb key R b).Nonempty→
   large≤ (W0.qb key U b).card)
  (hconst:∀ a∈ U,∀ b∈ U,key a= key b→ w a= w b):
  (large:ℝ)*W0.mass w R≤ (small:ℝ)*W0.mass w U:=by
 have hpoint:∀ b,(large:ℝ)*W0.mass w (W0.qb key R b)≤ 
   (small:ℝ)*W0.mass w (W0.qb key U b):=by
  intro b
  by_cases hn:(W0.qb key R b).Nonempty
  ·
   obtain ⟨a,ha⟩:=hn
   obtain ⟨haR,hakey⟩:=mem_filter.mp ha
   have haU:=hRU haR
   have hmassR:W0.mass w (W0.qb key R b)=
     ((W0.qb key R b).card:ℝ)*w a:=by
    apply qGH
    intro c hc
    obtain ⟨hcR,hckey⟩:=mem_filter.mp hc
    exact hconst c (hRU hcR) a haU (hckey.trans hakey.symm)
   have hmassU:W0.mass w (W0.qb key U b)=
     ((W0.qb key U b).card:ℝ)*w a:=by
    apply qGH
    intro c hc
    obtain ⟨hcU,hckey⟩:=mem_filter.mp hc
    exact hconst c hcU a haU (hckey.trans hakey.symm)
   have hcard:large*(W0.qb key R b).card≤ 
     small*(W0.qb key U b).card:=by
    calc
     large*(W0.qb key R b).card≤ large*small:=
      Nat.mul_le_mul_left large (hsmall b)
     _≤ (W0.qb key U b).card*small:=
      Nat.mul_le_mul_right small (hlarge b ⟨a,ha⟩)
     _=_:=Nat.mul_comm _ _
   have hcardR:(large:ℝ)*(W0.qb key R b).card≤ 
     (small:ℝ)*(W0.qb key U b).card:=by exact_mod_cast hcard
   rw [hmassR,hmassU]
   simpa only [mul_assoc] using xt2 hcardR (hw a)
  ·
   have he:W0.qb key R b=∅:=not_nonempty_iff_eq_empty.mp hn
   rw [he]
   simp only [W0.mass,Finset.sum_empty,mul_zero]
   exact xt5 (xt0 _) (W0.qBM hw _)
 have hs:=Finset.sum_le_sum (s:=(univ:Finset β)) (fun b _=> hpoint b)
 simpa only [← Finset.mul_sum,W0.qw] using hs
variable {A V:Type*} [xz4 A] [xz1 A] [xz4 V] [xz1 V]
def qAF (a:A) (f:A→ V):{b:A // b ≠ a}→ V:=fun b=> f b
noncomputable abbrev qHP (a:A) (f:A→ V) (v:V):
  qAF a (Function.update f a v)= qAF a f:=by
 funext b
 exact Function.update_of_ne b.property _ _
noncomputable abbrev qCk (a:A) (F:xz5 (A→ V))
  (key:{b:A // b ≠ a}→ V):
  Set.InjOn (fun f:A→ V=> f a) (W0.qb (qAF a) F key):=by
 intro f hf g hg heq
 obtain ⟨_,hfkey⟩:=mem_filter.mp hf
 obtain ⟨_,hgkey⟩:=mem_filter.mp hg
 have hk:qAF a f= qAF a g:=hfkey.trans hgkey.symm
 funext b
 by_cases hb:b= a
 ·
  simpa only [hb] using heq
 ·
  exact congrFun hk ⟨b,hb⟩
noncomputable abbrev qDR (a:A) (w:(A→ V)→ ℝ)
  (hw:∀ f,0≤ w f) (U R:xz5 (A→ V)) (hRU:R⊆ U)
  (qAr:(A→ V)→ xz5 V) (small large:ℕ)
  (hsmall:(R.image (fun f=> f a)).card≤ small)
  (hlarge:∀ f∈ R,large≤ (qAr f).card)
  (hupdate:∀ f∈ R,∀ v∈ qAr f,Function.update f a v∈ U)
  (hconst:∀ f∈ U,∀ g∈ U,qAF a f= qAF a g→ w f= w g):
  (large:ℝ)*W0.mass w R≤ (small:ℝ)*W0.mass w U:=by
 classical
 apply qEB (qAF a) w hw U R hRU small large
 ·
  intro key
  have hinj:=qCk a R key
  have hcard:=Finset.card_image_iff.mpr hinj
  calc
   (W0.qb (qAF a) R key).card=
     ((W0.qb (qAF a) R key).image (fun f=> f a)).card:=hcard.symm
   _≤ (R.image (fun f=> f a)).card:=
    Finset.card_le_card (Finset.image_subset_image (filter_subset _ _))
   _≤ small:=hsmall
 ·
  intro key hne
  obtain ⟨f,hf⟩:=hne
  obtain ⟨hfR,hfkey⟩:=mem_filter.mp hf
  have hmap:Set.InjOn (fun v=> Function.update f a v) (qAr f):=by
   intro v hv z hz hvz
   have hh:=congrFun hvz a
   simpa only [Function.update_self] using hh
  have hsub:(qAr f).image (fun v=> Function.update f a v)⊆
    W0.qb (qAF a) U key:=by
   intro g hg
   obtain ⟨v,hv,rfl⟩:=mem_image.mp hg
   exact mem_filter.mpr ⟨hupdate f hfR v hv,(qHP a f v).trans hfkey⟩
  calc
   large≤ (qAr f).card:=hlarge f hfR
   _=((qAr f).image (fun v=> Function.update f a v)).card:=
    (Finset.card_image_iff.mpr hmap).symm
   _≤ (W0.qb (qAF a) U key).card:=Finset.card_le_card hsub
 ·
  exact hconst
end WF
namespace WG
open Finset
variable {A V:Type*} [xz4 A] [xz1 A] [xz4 V] [xz1 V]
def qDM (D:xz5 A) (f:A→ V):↥((univ:xz5 A) \ D)→ V:=fun b=> f b
noncomputable abbrev qFP (D:xz5 A) (f g:A→ V):
  qDM D g= qDM D f↔ W4.qBO D f g:=by
 constructor
 ·
  intro h a ha
  exact congrFun h (⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩:↥((univ:xz5 A) \ D))
 ·
  intro h
  funext b
  exact h b ((mem_sdiff.mp b.property).2)
noncomputable abbrev qJW (D:xz5 A) (a:A) (ha:a∈ D) (f:A→ V) (v:V):
  qDM D (Function.update f a v)= qDM D f:=by
 funext b
 have hb:b.val ≠ a:=by
  intro he
  exact (mem_sdiff.mp b.property).2 (he.symm ▸ ha)
 exact Function.update_of_ne hb _ _
set_option maxHeartbeats 1800000 in
noncomputable abbrev qDm
  (U F:xz5 (A→ V)) (hFU:F⊆ U) (L:xz5 A)
  (w:(A→ V)→ ℝ) (hw:∀ f,0≤ w f)
  (η δ:ℕ) (hδ:0< δ) (qAr:A→(A→ V)→ xz5 V)
  (hdegree:∀ a∈ L,∀ f∈ U,δ≤ (qAr a f).card)
  (hupdate:∀ a∈ L,∀ f∈ U,∀ v∈ qAr a f,Function.update f a v∈ U)
  (hconst:∀ a∈ L,∀ f∈ U,∀ g∈ U,
   WF.qAF a f= WF.qAF a g→ w f= w g):
  ∃ R⊆ F,
   W0.mass w F - 2*
    ((Fintype.card (xz5 A × A):ℝ)*((η:ℝ) / δ)*W0.mass w U)≤ 
     W0.mass w R∧
   W4.qAJ η R L∧
   (∀ b,(W0.qb (W7.qU L) R b).Nonempty→
    W0.mass w (W0.qb (W7.qU L) F b)≤ 
     2*W0.mass w (W0.qb (W7.qU L) R b)):=by
 classical
 let J:=xz5 A × A
 let I:=Σ j:J,↥((univ:xz5 A) \ j.1)→ V
 let Ufib:I→ xz5 (A→ V):=fun i=> W0.qb (qDM i.1.1) U i.2
 let T:I→ xz5 (A→ V):=fun i=> W0.qb (qDM i.1.1) F i.2
 let c:I→ ℝ:=fun i=> ((η:ℝ) / δ)*W0.mass w (Ufib i)
 let Bad:I→ xz5 (A→ V)→ Prop:=fun i R=>
  i.1.1⊆ L∧ i.1.2∈ i.1.1∧((R ∩ T i).image (fun f=> f i.1.2)).card< η
 have hdR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hc:∀ i,0≤ c i:=by
  intro i
  exact xt5 (div_nonneg (xt0 _) hdR.le) (W0.qBM hw _)
 have hBad:∀ R⊆ F,∀ i,Bad i R→ W0.mass w (R ∩ T i)≤ c i:=by
  intro R hRF i hi
  obtain ⟨hDL,haD,hsmall⟩:=hi
  have haL:=hDL haD
  have hsub:R ∩ T i⊆ Ufib i:=by
   intro f hf
   obtain ⟨_,hfT⟩:=mem_inter.mp hf
   obtain ⟨hfF,hfkey⟩:=mem_filter.mp hfT
   exact mem_filter.mpr ⟨hFU hfF,hfkey⟩
  have hratio:=WF.qDR i.1.2 w hw (Ufib i) (R ∩ T i)
   hsub (qAr i.1.2) η δ hsmall.le
   (fun f hf=> hdegree i.1.2 haL f (mem_filter.mp (hsub hf)).1)
   (by
    intro f hf v hv
    have hfU:=(mem_filter.mp (hsub hf)).1
    have hfkey:=(mem_filter.mp (hsub hf)).2
    exact mem_filter.mpr ⟨hupdate i.1.2 haL f hfU v hv,
     (qJW i.1.1 i.1.2 haD f v).trans hfkey⟩)
   (by
    intro f hf g hg heq
    exact hconst i.1.2 haL f (mem_filter.mp hf).1 g (mem_filter.mp hg).1 heq)
  calc
   W0.mass w (R ∩ T i)≤ 
     ((η:ℝ)*W0.mass w (Ufib i)) / δ:=by
    apply (le_div_iff₀ hdR).2
    nlinarith
   _= c i:=by dsimp [c]; ring
 have hbudget:W0.qAY T c F≤ 
   (Fintype.card J:ℝ)*((η:ℝ) / δ)*W0.mass w U:=by
  have hmono:W0.qAY T c F≤ ∑ i:I,c i:=
   Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=> hc i)
  have hsum:(∑ i:I,c i)=
    (Fintype.card J:ℝ)*((η:ℝ) / δ)*W0.mass w U:=by
   change (∑ i:I,((η:ℝ) / δ)*W0.mass w
    (W0.qb (qDM i.1.1) U i.2))=_
   rw [Fintype.sum_sigma]
   have hfiber:∀ j:J,
     (∑ key:↥((univ:xz5 A) \ j.1)→ V,
      ((η:ℝ) / δ)*W0.mass w
       (W0.qb (qDM j.1) U key))=
        ((η:ℝ) / δ)*W0.mass w U:=by
    intro j
    rw [← Finset.mul_sum,W0.qw]
   simp_rw [hfiber]
   simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
   ring
  exact hmono.trans_eq hsum
 obtain ⟨R,hRF,hmass,hstable,hleaf⟩:=W0.qAX
  (W7.qU L) w hw F T c hc Bad hBad
 refine ⟨R,hRF,?_,?_,hleaf⟩
 ·
  change W0.mass w F - 2*
   ((Fintype.card J:ℝ)*((η:ℝ) / δ)*W0.mass w U)≤ 
    W0.mass w R
  linarith
 ·
  intro f hf D hDL a haD
  let i:I:=⟨(D,a),qDM D f⟩
  have hnonempty:(R ∩ T i).Nonempty:=by
   refine ⟨f,mem_inter.mpr ⟨hf,?_⟩⟩
   exact mem_filter.mpr ⟨hRF hf,rfl⟩
  have hnot:¬((R ∩ T i).image (fun g=> g a)).card< η:=by
   intro hh
   exact hstable i hnonempty ⟨hDL,haD,hh⟩
  have hset:R ∩ T i= R.filter (fun g=> W4.qBO D f g):=by
   ext g
   constructor
   ·
    intro hg
    obtain ⟨hgR,hgT⟩:=mem_inter.mp hg
    obtain ⟨_,hgkey⟩:=mem_filter.mp hgT
    exact mem_filter.mpr ⟨hgR,(qFP D f g).mp hgkey⟩
   ·
    intro hg
    obtain ⟨hgR,hagree⟩:=mem_filter.mp hg
    exact mem_inter.mpr ⟨hgR,mem_filter.mpr ⟨hRF hgR,(qFP D f g).mpr hagree⟩⟩
  rw [hset] at hnot
  exact Nat.le_of_not_gt hnot
end WG
namespace WH
open Finset W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qG (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (n:ℕ) (b:Bool):xz5 (Fin (n+1)→ V):=by
 classical
 exact univ.filter (fun f=> (List.ofFn f).IsChain R∧ qA (f 0)= b)
def qV (n:ℕ):xz5 (Fin (n+3)):={0,Fin.last (n+2)}
def qe (n:ℕ) (a:Fin (n+3)):Fin (n+3):=
 if a=0 then ⟨1,by omega⟩ else ⟨n+1,by omega⟩
def qAr (R:V→ V→ Prop) [xz2 R] (n:ℕ)
  (a:Fin (n+3)) (f:Fin (n+3)→ V):xz5 V:=
 univ.filter (R (f (qe n a)))
noncomputable abbrev qEQ (R:V→ V→ Prop) [xz2 R] (n:ℕ)
  (a:Fin (n+3)) (f:Fin (n+3)→ V):
  (qAr R n a f).card= degree R (f (qe n a)):=rfl
set_option maxHeartbeats 1800000 in
noncomputable abbrev qEv (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (n:ℕ) (f:Fin (n+3)→ V) (hf:(List.ofFn f).IsChain R)
  (a:Fin (n+3)) (ha:a∈ qV n) (v:V) (hv:v∈ qAr R n a f):
  (List.ofFn (Function.update f a v)).IsChain R:=by
 have hneighbor:=(mem_filter.mp hv).2
 rw [List.isChain_ofFn] at hf ⊢
 have hcases:a=0∨ a= Fin.last (n+2):=by simpa only [qV,mem_insert,mem_singleton] using ha
 rcases hcases with rfl | rfl
 ·
  simp [qe] at hneighbor
  intro i hi
  by_cases hi0:i=0
  ·
   subst i
   have h1:(⟨1,by omega⟩:Fin (n+3)) ≠ 0:=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
    omega
   simpa [Function.update,h1] using hsym hneighbor
  ·
   have h0:(⟨i,by omega⟩:Fin (n+3)) ≠ 0:=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
    omega
   have h1:(⟨i+1,hi⟩:Fin (n+3)) ≠ 0:=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
    omega
   simpa only [Function.update_of_ne h0,Function.update_of_ne h1] using hf i hi
 ·
  have hlast0:(Fin.last (n+2):Fin (n+3)) ≠ 0:=by
   intro hh
   have heq:=congrArg Fin.val hh
   simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
   omega
  simp [qe,hlast0] at hneighbor
  intro i hi
  by_cases hilast:i+1= n+2
  ·
   have h0:(⟨i,by omega⟩:Fin (n+3)) ≠ Fin.last (n+2):=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
    omega
   have h1:(⟨i+1,hi⟩:Fin (n+3))= Fin.last (n+2):=by
    apply Fin.ext
    exact hilast
   have hip:(⟨i,by omega⟩:Fin (n+3))=⟨n+1,by omega⟩:=by
    apply Fin.ext
    change i= n+1
    omega
   have hp:(⟨n+1,by omega⟩:Fin (n+3)) ≠ Fin.last (n+2):=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_mk,Fin.val_last] at heq
    omega
   simpa only [h1,hip,Function.update_self,Function.update_of_ne hp] using hneighbor
  ·
   have h0:(⟨i,by omega⟩:Fin (n+3)) ≠ Fin.last (n+2):=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
    omega
   have h1:(⟨i+1,hi⟩:Fin (n+3)) ≠ Fin.last (n+2):=by
    intro hh
    have heq:=congrArg Fin.val hh
    simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
    omega
   simpa only [Function.update_of_ne h0,Function.update_of_ne h1] using hf i hi
noncomputable abbrev qBi (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (n:ℕ) (b:Bool) (f:Fin (n+3)→ V) (hf:f∈ qG R qA (n+2) b)
  (a:Fin (n+3)) (ha:a∈ qV n) (v:V) (hv:v∈ qAr R n a f):
  Function.update f a v∈ qG R qA (n+2) b:=by
 classical
 obtain ⟨hchain,hstart⟩:=(mem_filter.mp hf).2
 refine mem_filter.mpr ⟨mem_univ _,qEv R hsym n f hchain a ha v hv,?_⟩
 have hneighbor:=(mem_filter.mp hv).2
 have hcases:a=0∨ a= Fin.last (n+2):=by simpa only [qV,mem_insert,mem_singleton] using ha
 rcases hcases with rfl | rfl
 ·
  rw [Function.update_self]
  simp [qe] at hneighbor
  have hedge:=List.isChain_ofFn.mp hchain 0 (by omega)
  have hc1:=hcolor (f 0) (f ⟨1,by omega⟩) hedge
  have hcv:=hcolor (f ⟨1,by omega⟩) v hneighbor
  rw [hcv,hc1,hstart,Bool.not_not]
 ·
  have h0:(0:Fin (n+3)) ≠ Fin.last (n+2):=by
   intro hh
   have heq:=congrArg Fin.val hh
   simp only [Fin.val_zero,Fin.val_last,Fin.val_mk] at heq
   omega
  simpa only [Function.update_of_ne h0] using hstart
noncomputable abbrev qAv (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (f:Fin (n+3)→ V) (hf:(List.ofFn f).IsChain R):
  qB R qA D L (n+2) f=
   ((List.ofFn (fun j:Fin (n+1)=> f ⟨j.val+1,by omega⟩)).map
    (fun v=> qI D L (qA v) / (degree R v:ℝ))).prod:=by
 rw [qCE R qA hdeg D L hD hL (n+1) f]
 unfold qD
 rw [if_pos hf]
 have hl:=WC.qAa (n+1) f
 rw [hl]
 simp only [List.tail_cons,List.dropLast_concat]
noncomputable abbrev qAb (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (a:Fin (n+3)) (ha:a∈ qV n) (f g:Fin (n+3)→ V)
  (hf:(List.ofFn f).IsChain R) (hg:(List.ofFn g).IsChain R)
  (hkey:WF.qAF a f= WF.qAF a g):
  qB R qA D L (n+2) f= qB R qA D L (n+2) g:=by
 rw [qAv R qA hdeg D L hD hL n f hf,qAv R qA hdeg D L hD hL n g hg]
 apply congrArg List.prod
 apply congrArg (List.map (fun v=> qI D L (qA v) / (degree R v:ℝ)))
 apply congrArg List.ofFn
 funext j
 let idx:Fin (n+3):=⟨j.val+1,by omega⟩
 have hidx:idx ≠ a:=by
  have hcases:a=0∨ a= Fin.last (n+2):=by simpa only [qV,mem_insert,mem_singleton] using ha
  intro he
  have hh:=congrArg Fin.val he
  dsimp [idx] at hh
  rcases hcases with rfl | rfl<;> simp only [Fin.val_zero,Fin.val_last] at hh<;> omega
 exact congrFun hkey ⟨idx,hidx⟩
end WH
namespace WI
open Finset W8
variable {V:Type*} [xz4 V] [xz1 V]
def qQ (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ):
  {n:ℕ}→ V→(Fin n→ V)→ ℝ
 | 0,_,_=> 1
 | n+1,x,f=> if R (f 0) x then q x*qQ R q (f 0) (Fin.tail f) else 0
def qJ (D L:ℝ):ℕ→ Bool→ ℝ
 | 0,_=> 1
 | n+1,b=> qI D L b*qJ D L n (!b)
noncomputable abbrev qAP (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (n:ℕ) (x:V):
  (∑ f:Fin n→ V,qQ R (fun v=> qI D L (qA v) / (degree R v:ℝ)) x f)=
   qJ D L n (qA x):=by
 induction n generalizing x with
 | zero=> simp [qQ,qJ]
 | succ n ih=>
  rw [W1.qBV]
  have hinner:∀ y,
    (∑ f:Fin n→ V,qQ R (fun v=> qI D L (qA v) / (degree R v:ℝ))
     x (Fin.cons y f))=
    if R x y then (qI D L (qA x) / (degree R x:ℝ))*
     qJ D L n (!(qA x)) else 0:=by
   intro y
   by_cases hy:R x y
   ·
    have hyr:=hsym hy
    simp only [qQ,Fin.cons_zero,Fin.tail_cons,if_pos hyr]
    rw [← Finset.mul_sum,ih,hcolor x y hy,if_pos hy]
   ·
    have hyr:¬ R y x:=fun h=> hy (hsym h)
    simp [qQ,hyr,hy]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (degree R x:ℝ)*((qI D L (qA x) / (degree R x:ℝ))*
   qJ D L n (!(qA x)))=_
  have hd:(degree R x:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt (hdeg x))
  rw [qJ]
  field_simp [hd]
  <;> ring
noncomputable abbrev qIo (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ)
  (x y:V) (T:List V) (hT:T ≠ []):
  qD R q (y::x::T)=
   if R y x then q x*qD R q (x::T) else 0:=by
 unfold qD
 simp only [List.isChain_cons_cons,List.tail_cons,List.dropLast_cons_of_ne_nil hT,
  List.map_cons,List.prod_cons]
 by_cases he:R y x
 ·
  by_cases hc:(x::T).IsChain R<;> simp [he,hc]
 ·
  simp [he]
noncomputable abbrev qDG (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ):
  ∀ n:ℕ,∀ x (T:List V),T ≠ []→∀ f:Fin n→ V,
   qD R q ((List.ofFn f).reverse++(x::T))=
    qQ R q x f*qD R q (x::T):=by
 intro n
 induction n with
 | zero=> intro x T hT f; simp [qQ]
 | succ n ih=>
  intro x T hT f
  rw [List.ofFn_succ,List.reverse_cons,List.append_assoc]
  simp only [List.singleton_append]
  change qD R q ((List.ofFn (Fin.tail f)).reverse++(f 0::x::T))=_
  rw [ih (f 0) (x::T) (by simp) (Fin.tail f),qIo R q x (f 0) T hT]
  change _=(if R (f 0) x then q x*qQ R q (f 0) (Fin.tail f) else 0)*_
  by_cases he:R (f 0) x
  ·
   simp only [if_pos he]
   ring
  ·
   simp only [if_neg he,mul_zero,zero_mul]
noncomputable abbrev qCp (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (q:V→ ℝ) (n:ℕ) (x z:V) (A:List V) (f:Fin n→ V):
  qD R q ((x::(A++[z]))++List.ofFn f)=
   qQ R q z f*qD R q (x::(A++[z])):=by
 calc
  qD R q ((x::(A++[z]))++List.ofFn f)=
    qD R q (((x::(A++[z]))++List.ofFn f).reverse):=
   (qAW R hsym q _).symm
  _= qD R q ((List.ofFn f).reverse++(z::(A.reverse++[x]))):=by
   simp only [List.reverse_append,List.reverse_cons,List.reverse_singleton,
    List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append,List.cons_append]
  _= qQ R q z f*qD R q (z::(A.reverse++[x])):=
   qDG R q n z _ (by simp) f
  _= qQ R q z f*qD R q (x::(A++[z])):=by
   have he:z::(A.reverse++[x])=(x::(A++[z])).reverse:=by
    simp only [List.reverse_cons,List.reverse_append,List.reverse_singleton,
     List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append,List.cons_append]
   rw [he,qAW R hsym]
end WI
namespace WJ
open Finset
variable {A B C:Type*} [xz1 A] [xz1 B] [xz1 C]
noncomputable abbrev qAu (F:xz5 A) (U:xz5 B) (W:xz5 C)
  (left:A→ B) (right:A→ C) (w:A→ ℝ) (u:B→ ℝ) (v:C→ ℝ)
  (hu:∀ b,0≤ u b) (hv:∀ c,0≤ v c)
  (hleft:∀ a∈ F,left a∈ U) (hright:∀ a∈ F,right a∈ W)
  (hinj:Set.InjOn (fun a=> (left a,right a)) F)
  (hsplit:∀ a∈ F,w a≤ u (left a)*v (right a)):
  (∑ a∈ F,w a)≤ (∑ b∈ U,u b)*(∑ c∈ W,v c):=by
 calc
  (∑ a∈ F,w a)≤ ∑ a∈ F,u (left a)*v (right a):=sum_le_sum hsplit
  _=∑ p∈ F.image (fun a=> (left a,right a)),u p.1*v p.2:=
   (Finset.sum_image (f:=fun p:B × C=> u p.1*v p.2) hinj).symm
  _≤ ∑ p∈ U ×ˢ W,u p.1*v p.2:=by
   apply sum_le_sum_of_subset_of_nonneg
   ·
    intro p hp
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    exact mem_product.mpr ⟨hleft a ha,hright a ha⟩
   ·
    intro p _ _
    exact xt5 (hu _) (hv _)
  _=(∑ b∈ U,u b)*(∑ c∈ W,v c):=by
   rw [sum_product]
   simp_rw [← mul_sum]
   rw [← sum_mul]
noncomputable abbrev qFQ (F:xz5 A) (U:xz5 B) (W:xz5 C)
  (left:A→ B) (right:A→ C) (w:A→ ℝ) (u:B→ ℝ) (v:C→ ℝ)
  (hu:∀ b,0≤ u b) (hv:∀ c,0≤ v c)
  (hleft:∀ a∈ F,left a∈ U) (hright:∀ a∈ F,right a∈ W)
  (hinj:Set.InjOn (fun a=> (left a,right a)) F)
  (hsplit:∀ a∈ F,w a≤ u (left a)*v (right a))
  (H K:ℝ) (hU:(∑ b∈ U,u b)≤ H) (hW:(∑ c∈ W,v c)≤ K):
  (∑ a∈ F,w a)≤ H*K:=by
 have hUn:(0:ℝ)≤ ∑ b∈ U,u b:=xt4 (fun b _=> hu b)
 have hWn:(0:ℝ)≤ ∑ c∈ W,v c:=xt4 (fun c _=> hv c)
 exact (qAu F U W left right w u v hu hv hleft hright hinj hsplit).trans
  (mul_le_mul hU hW hWn (hUn.trans hU))
end WJ
namespace WK
open Finset W8 WH
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qAX (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (δ η:ℕ) (hδ:0< δ) (hmin:∀ x,δ≤ degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (b:Bool)
  (F:xz5 (Fin (n+3)→ V)) (hF:F⊆ qG R qA (n+2) b):
  ∃ P⊆ F,
   W0.mass (qB R qA D L (n+2)) F -
    2*((Fintype.card (xz5 (Fin (n+3)) × Fin (n+3)):ℝ)*
     ((η:ℝ) / δ)*W0.mass (qB R qA D L (n+2))
      (qG R qA (n+2) b))≤ 
       W0.mass (qB R qA D L (n+2)) P∧
   W4.qAJ η P (qV n)∧
   ∀ f∈ P,
    W0.mass (qB R qA D L (n+2))
     (F.filter (fun g=> W7.qU (qV n) g=
      W7.qU (qV n) f))≤ 
     2*W0.mass (qB R qA D L (n+2))
      (P.filter (fun g=> W7.qU (qV n) g=
       W7.qU (qV n) f)):=by
 classical
 have hdeg:∀ x,0< degree R x:=fun x=> hδ.trans_le (hmin x)
 have hw:∀ f:Fin (n+3)→ V,0≤ qB R qA D L (n+2) f:=by
  intro f
  exact qP R qA D L hD hL (n+2) (f 0) (Fin.tail f)
 obtain ⟨P,hPF,hmass,hrest,hhalf⟩:=WG.qDm
  (qG R qA (n+2) b) F hF (qV n) (qB R qA D L (n+2)) hw
  η δ hδ (qAr R n)
  (by intro a ha f hf; rw [qEQ]; exact hmin _)
  (by
   intro a ha f hf v hv
   exact qBi R hsym qA hcolor n b f hf a ha v hv)
  (by
   intro a ha f hf g hg heq
   exact qAb R qA hdeg D L hD hL n a ha f g
    (mem_filter.mp hf).2.1 (mem_filter.mp hg).2.1 heq)
 refine ⟨P,hPF,hmass,hrest,?_⟩
 intro f hf
 exact hhalf (W7.qU (qV n) f)
  ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩
end WK
namespace WL
open Finset
variable {A V I:Type*} [xz4 A] [xz1 A] [xz1 V]
 [xz4 I] [xz1 I]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qLz {η:ℕ} {F:xz5 (A→ V)} {L:xz5 A}
  (hrestore:W4.qAJ η F L)
  (hfresh:W4.qAh η F L)
  (R:V→ V→ Prop) (hsym:Symmetric R) (leaf:I ↪ A) (qe:I→ A)
  (hleaf:∀ i,leaf i∈ L) (hparent:∀ i,qe i ∉ L)
  (hadj:∀ f∈ F,∀ i,R (f (leaf i)) (f (qe i))) (S:xz5 V)
  (t:I→ ℕ):
  ∀ D:xz5 I,∀ f∈ F,∀ P:I→ List V,
   (∀ i,(P i).head?= some (f (leaf i)))→
   (∀ i,(P i).Nodup)→(∀ i,(P i).IsChain R)→
   (∀ i,∀ v∈ P i,v ∉ S)→
   (∀ i j,i ≠ j→ Disjoint (P i).toFinset (P j).toFinset)→
   S.card+(∑ i,(P i).length)+2*(∑ i∈ D,t i)+1< η→
   ∃ g∈ F,∃ Q:I→ List V,
    (∀ i,P i<:+Q i)∧
    (∀ i,(Q i).head?= some (g (leaf i)))∧
    (∀ i,(Q i).length=(P i).length+2*(if i∈ D then t i else 0))∧
    (∀ i,(Q i).Nodup)∧(∀ i,(Q i).IsChain R)∧
    (∀ i,∀ v∈ Q i,v ∉ S)∧
    (∀ i j,i ≠ j→ Disjoint (Q i).toFinset (Q j).toFinset):=by
 classical
 intro D
 induction D using Finset.induction_on with
 | empty=>
  intro f hf P hhead hnd hchain havoid hdisj hlarge
  exact ⟨f,hf,P,fun _=> List.suffix_refl _,hhead,by simp,hnd,hchain,havoid,hdisj⟩
 | @insert i D hi ih=>
  intro f hf P hhead hnd hchain havoid hdisj hlarge
  have hsum_insert:∑ j∈ insert i D,t j= t i+∑ j∈ D,t j:=sum_insert hi
  have hlargeD:S.card+(∑ j,(P j).length)+2*(∑ j∈ D,t j)+1< η:=by
   rw [hsum_insert] at hlarge
   omega
  obtain ⟨g,hg,Q,hPQ,hQhead,hQlen,hQnd,hQchain,hQavoid,hQdisj⟩:=
   ih f hf P hhead hnd hchain havoid hdisj hlargeD
  let B:xz5 V:=S ∪ (univ.erase i).biUnion (fun j=> (Q j).toFinset)
  have hsumQ:(∑ j,(Q j).length)=(∑ j,(P j).length)+2*(∑ j∈ D,t j):=by
   simp_rw [hQlen]
   rw [sum_add_distrib,← mul_sum]
   simp
  have hcardB:B.card+(Q i).length≤ S.card+∑ j,(Q j).length:=by
   have h1:=card_union_le S ((univ.erase i).biUnion (fun j=> (Q j).toFinset))
   have h2:=card_biUnion_le (s:=univ.erase i) (t:=fun j=> (Q j).toFinset)
   have h3:(∑ j∈ univ.erase i,(Q j).toFinset.card)≤ 
     ∑ j∈ univ.erase i,(Q j).length:=sum_le_sum (fun j _=> List.toFinset_card_le _)
   have h4:=sum_erase_add (univ:xz5 I) (fun j=> (Q j).length) (mem_univ i)
   dsimp [B]
   omega
  have hQavoidB:∀ v∈ Q i,v ∉ B:=by
   intro v hv hvB
   rcases mem_union.mp hvB with hvS | hvother
   ·
    exact hQavoid i v hv hvS
   ·
    obtain ⟨j,hj,hvj⟩:=mem_biUnion.mp hvother
    have hji:=(mem_erase.mp hj).1
    exact Finset.disjoint_left.mp (hQdisj i j hji.symm) (List.mem_toFinset.mpr hv) hvj
  have hlargei:B.card+(Q i).length+2*t i+1< η:=by
   rw [hsum_insert] at hlarge
   omega
  obtain ⟨g',hg',hother,Q',hQQ',hQ'head,hQ'len,hQ'nd,hQ'chain,hQ'avoid⟩:=
   W4.qFL hrestore hfresh R hsym (leaf i) (qe i)
    (hleaf i) (hparent i) (fun f hf=> hadj f hf i) B (t i)
    g hg (Q i) (hQhead i) (hQnd i) (hQchain i) hQavoidB hlargei
  let Qnew:=Function.update Q i Q'
  have hnewi:Qnew i= Q':=Function.update_self _ _ _
  have hnewother:∀ j,j ≠ i→ Qnew j= Q j:=fun j hj=> Function.update_of_ne hj _ _
  have hnewdisj:∀ j,j ≠ i→ Disjoint Q'.toFinset (Q j).toFinset:=by
   intro j hj
   apply Finset.disjoint_left.mpr
   intro v hv hvj
   exact hQ'avoid v (List.mem_toFinset.mp hv)
    (mem_union_right S (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,hvj⟩))
  refine ⟨g',hg',Qnew,?_,?_,?_,?_,?_,?_,?_⟩
  ·
   intro j
   by_cases hj:j= i
   ·
    subst j
    rw [hnewi]
    exact (hPQ i).trans hQQ'
   ·
    rw [hnewother j hj]
    exact hPQ j
  ·
   intro j
   by_cases hj:j= i
   ·
    subst j
    rw [hnewi]
    exact hQ'head
   ·
    rw [hnewother j hj,hQhead j]
    have hne:leaf j ≠ leaf i:=fun h=> hj (leaf.injective h)
    rw [hother (leaf j) (mem_erase.mpr ⟨hne,hleaf j⟩)]
  ·
   intro j
   by_cases hj:j= i
   ·
    subst j
    rw [hnewi,hQ'len,hQlen i]
    simp [hi]
   ·
    rw [hnewother j hj,hQlen j]
    simp [hj]
  ·
   intro j
   by_cases hj:j= i
   ·
    subst j; rw [hnewi]; exact hQ'nd
   ·
    rw [hnewother j hj]; exact hQnd j
  ·
   intro j
   by_cases hj:j= i
   ·
    subst j; rw [hnewi]; exact hQ'chain
   ·
    rw [hnewother j hj]; exact hQchain j
  ·
   intro j v hv hvS
   by_cases hj:j= i
   ·
    subst j
    rw [hnewi] at hv
    exact hQ'avoid v hv (mem_union_left _ hvS)
   ·
    rw [hnewother j hj] at hv
    exact hQavoid j v hv hvS
  ·
   intro j l hjl
   by_cases hji:j= i
   ·
    subst j
    rw [hnewi,hnewother l hjl.symm]
    exact hnewdisj l hjl.symm
   ·
    by_cases hli:l= i
    ·
     subst l
     rw [hnewother j hji,hnewi]
     exact (hnewdisj j hji).symm
    ·
     rw [hnewother j hji,hnewother l hli]
     exact hQdisj j l hjl
end WL
namespace WM
variable {V:Type*} [xz1 V]
noncomputable abbrev qBm (R:V→ V→ Prop) (P Q:List V) (x:V)
  (hP:P.IsChain R) (hQ:Q.IsChain R)
  (hlast:P.getLast?= some x) (hhead:Q.head?= some x):
  (P.dropLast++Q).IsChain R:=by
 have hx:x∈ P.getLast?:=by simp [hlast]
 have heq:=List.dropLast_append_getLast? x hx
 have hPend:(P.dropLast++[x]).IsChain R:=by rwa [heq]
 have hlink:=(List.isChain_append.mp hPend).2.2
 apply hP.dropLast.append hQ
 intro a ha b hb
 rw [hhead] at hb
 have hb':x= b:=Option.mem_some_iff.mp hb
 subst b
 exact hlink a ha x (by simp)
noncomputable abbrev qEb (P Q:List V) (hP:P.Nodup) (hQ:Q.Nodup)
  (hdisj:∀ v∈ P.dropLast,v ∉ Q):(P.dropLast++Q).Nodup:=by
 rw [List.nodup_append']
 exact ⟨hP.sublist (List.dropLast_sublist P),hQ,List.disjoint_left.mpr hdisj⟩
noncomputable abbrev qFk (P Q:List V) (x:V)
  (hP:2≤ P.length) (hhead:P.head?= some x):
  (P.dropLast++Q).head?= some x:=by
 cases P with
 | nil=> simp at hP
 | cons a T=>
  cases T with
  | nil=> simp at hP
  | cons b T=> simpa using hhead
noncomputable abbrev qFl (P Q:List V) (x:V) (hlast:Q.getLast?= some x):
  (P.dropLast++Q).getLast?= some x:=by
 have hQ:Q ≠ []:=by intro he; simp [he] at hlast
 simpa only [List.getLast?_append_of_ne_nil _ hQ] using hlast
end WM
namespace WN
open Finset WD W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qCe (a b:ℕ):
  Function.Injective (fun f:Fin (a+b+1)→ V=>
   (qM f 0 a (by omega),qM f a b (by omega))):=by
 intro f g h
 have hl:=congrArg Prod.fst h
 have hr:=congrArg Prod.snd h
 funext i
 by_cases hi:i.val≤ a
 ·
  have hh:=congrFun hl ⟨i.val,by omega⟩
  simpa only [qM,Nat.zero_add] using hh
 ·
  have hh:=congrFun hr ⟨i.val - a,by omega⟩
  have hh':a+(i.val - a)= i.val:=by omega
  simpa only [qM,hh'] using hh
def qLC (a b:ℕ) (f:Fin (a+b+1)→ V):Fin a→ V:=
 fun i=> f ⟨i.val,by omega⟩
noncomputable abbrev qJa (a b:ℕ) (f:Fin (a+b+1)→ V):
  List.ofFn f= List.ofFn (qLC a b f)++
   List.ofFn (qM f a b (by omega)):=by
 apply List.ext_getElem
 ·
  simp only [List.length_ofFn,List.length_append]
  omega
 ·
  intro i hi hj
  simp only [List.getElem_append,List.length_ofFn]
  split_ifs with ha
  ·
   simp only [List.getElem_ofFn,qLC]
  ·
   simp only [List.getElem_ofFn,qM]
   apply congrArg f
   apply Fin.ext
   simp only
   omega
noncomputable abbrev qIF (a b:ℕ) (f:Fin (a+b+1)→ V):
  List.ofFn (qM f 0 a (by omega))=
   List.ofFn (qLC a b f)++[f ⟨a,by omega⟩]:=by
 rw [List.ofFn_succ_last]
 simp only [qM,Nat.zero_add,Fin.val_last,Fin.val_castSucc]
 rfl
noncomputable abbrev qEr (R:V→ V→ Prop) [xz2 R]
  (q:V→ ℝ) (hq:∀ v,0≤ q v) (hqu:∀ v,q v≤ 1)
  (a b:ℕ) (ha:0< a) (hb:0< b) (f:Fin (a+b+1)→ V):
  qD R q (List.ofFn f)≤ 
   qD R q (List.ofFn (qM f 0 a (by omega)))*
   qD R q (List.ofFn (qM f a b (by omega))):=by
 let P:=List.ofFn (qLC a b f)
 let Q:=List.ofFn (Fin.tail (qM f a b (by omega)))
 let y:=f ⟨a,by omega⟩
 have hP:P ≠ []:=by
  intro h
  have hh:=congrArg List.length h
  simp [P] at hh
  omega
 have hQ:Q ≠ []:=by
  intro h
  have hh:=congrArg List.length h
  simp [Q] at hh
  omega
 obtain ⟨x,A,hA⟩:=List.exists_cons_of_ne_nil hP
 let z:=Q.getLast hQ
 let B:=Q.dropLast
 have hB:Q= B++[z]:=(List.dropLast_append_getLast hQ).symm
 have hr:List.ofFn (qM f a b (by omega))= y::Q:=by
  rw [List.ofFn_succ]
  rfl
 rw [qJa,qIF,hr]
 change qD R q (P++y::Q)≤ 
  qD R q (P++[y])*qD R q (y::Q)
 rw [hA,hB]
 simpa only [List.cons_append,List.append_assoc] using
  WE.qID R q hq hqu x y z A B
noncomputable abbrev qAM (R:V→ V→ Prop) [xz2 R] (qA:V→ Bool)
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (hn:0< n) (f:Fin (n+1)→ V):
  qB R qA D L n f= qD R
   (fun v=> qI D L (qA v) / (degree R v:ℝ)) (List.ofFn f):=by
 cases n with
 | zero=> omega
 | succ n=>
  unfold qB
  rw [qDg R qA hdeg D L hD hL]
  exact congrArg (qD R
   (fun v=> qI D L (qA v) / (degree R v:ℝ)))
   (List.ofFn_succ (f:=f)).symm
noncomputable abbrev qDT (R:V→ V→ Prop) [xz2 R] (qA:V→ Bool)
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (a b:ℕ) (ha:0< a) (hb:0< b) (f:Fin (a+b+1)→ V):
  qB R qA D L (a+b) f≤ 
   qB R qA D L a (qM f 0 a (by omega))*
    qB R qA D L b (qM f a b (by omega)):=by
 rw [qAM R qA hdeg D L hD hL (a+b) (by omega),
  qAM R qA hdeg D L hD hL a ha,
  qAM R qA hdeg D L hD hL b hb]
 apply qEr R _ _ _ a b ha hb f
 ·
  intro v
  exact div_nonneg (qf D L hD hL _).le (xt0 _)
 ·
  intro v
  have hd:(0:ℝ)< degree R v:=by exact_mod_cast hdeg v
  exact (div_le_one hd).mpr (hmin v)
set_option maxHeartbeats 1800000 in
noncomputable abbrev qFt (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (η a b:ℕ) (ha:0< a) (hb:0< b)
  (p:Fin (a+b+1)→ V)
  (hp:p∈ qE R qA D L η (a+b))
  (F:xz5 (Fin (a+b+1)→ V))
  (hgood:F⊆ qE R qA D L η (a+b))
  (hagree:∀ f∈ F,f 0= p 0∧ f (Fin.last (a+b))= p (Fin.last (a+b))∧
   f ⟨a,by omega⟩= p ⟨a,by omega⟩):
  (∑ f∈ F,qB R qA D L (a+b) f)≤ 
   qK η a*qK η b:=by
 classical
 let left:=fun f:Fin (a+b+1)→ V=> qM f 0 a (by omega)
 let right:=fun f:Fin (a+b+1)→ V=> qM f a b (by omega)
 let U:=(qE R qA D L η a).filter
  (fun u=> u 0= left p 0∧ u (Fin.last a)= left p (Fin.last a))
 let W:=(qE R qA D L η b).filter
  (fun u=> u 0= right p 0∧ u (Fin.last b)= right p (Fin.last b))
 have hpp:=(qa R qA D L η (a+b) p).mp hp
 have hlp:qAH R qA D L η a (qE R qA D L η a) (left p):=
  hpp.2.2 ⟨a,by omega⟩ ha 0 (by change 0+a≤ a+b; omega)
 have hrp:qAH R qA D L η b (qE R qA D L η b) (right p):=
  hpp.2.2 ⟨b,by omega⟩ hb ⟨a,by omega⟩ (by change a+b≤ a+b; omega)
 have hleft:∀ f∈ F,left f∈ U:=by
  intro f hf
  have hff:=(qa R qA D L η (a+b) f).mp (hgood hf)
  have hh:=(hff.2.2 ⟨a,by omega⟩ ha 0 (by change 0+a≤ a+b; omega)).1
  rcases hagree f hf with ⟨hx,hy,hm⟩
  apply Finset.mem_filter.mpr
  refine ⟨hh,?_,?_⟩
  ·
   calc
    left f 0= f 0:=by apply congrArg f; apply Fin.ext; simp [left,qM]
    _= p 0:=hx
    _= left p 0:=by apply congrArg p; apply Fin.ext; simp [left,qM]
  ·
   simpa only [left,qM,Fin.val_last,Nat.zero_add] using hm
 have hright:∀ f∈ F,right f∈ W:=by
  intro f hf
  have hff:=(qa R qA D L η (a+b) f).mp (hgood hf)
  have hh:=(hff.2.2 ⟨b,by omega⟩ hb ⟨a,by omega⟩ (by change a+b≤ a+b; omega)).1
  rcases hagree f hf with ⟨hx,hy,hm⟩
  apply Finset.mem_filter.mpr
  refine ⟨hh,?_,?_⟩
  ·
   simpa only [right,qM,Fin.val_zero,Fin.val_last,Fin.val_mk,Nat.add_zero] using hm
  ·
   calc
    right f (Fin.last b)= f (Fin.last (a+b)):=by
     apply congrArg f; apply Fin.ext; simp [right,qM]
    _= p (Fin.last (a+b)):=hy
    _= right p (Fin.last b):=by
     apply congrArg p; apply Fin.ext; simp [right,qM]
 have hu:∀ u:Fin (a+1)→ V,0≤ qB R qA D L a u:=by
  intro u
  exact qP R qA D L hD hL a (u 0) (Fin.tail u)
 have hv:∀ u:Fin (b+1)→ V,0≤ qB R qA D L b u:=by
  intro u
  exact qP R qA D L hD hL b (u 0) (Fin.tail u)
 apply WJ.qFQ F U W left right
  (qB R qA D L (a+b)) (qB R qA D L a)
  (qB R qA D L b) hu hv hleft hright
 ·
  intro f hf g hg hfg
  exact qCe a b hfg
 ·
  intro f hf
  exact qDT R qA hdeg D L hD hL hmin a b ha hb f
 ·
  simpa only [U,qS] using hlp.2.le
 ·
  simpa only [W,qS] using hrp.2.le
end WN
namespace WN
open Finset WD W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qh (η n:ℕ):0≤ qK η n:=by
 unfold qK
 positivity
noncomputable abbrev qDK (η a b:ℕ) (hη:1≤ η) (ha:0< a) (hb:0< b):
  qK η a*qK η b≤ (η:ℝ)^((a+b)*(a+b) - 2):=by
 have hab:1≤ a*b:=Nat.succ_le_iff.mpr (Nat.mul_pos ha hb)
 have hsmall:a*a+b*b+2≤ (a+b)*(a+b):=by nlinarith
 have htwo:2≤ (a+b)*(a+b):=by omega
 have hsub:=Nat.sub_add_cancel htwo
 have hexp:a*a+b*b≤ (a+b)*(a+b) - 2:=by omega
 unfold qK
 rw [← pow_add]
 exact pow_le_pow_right₀ (by exact_mod_cast hη) hexp
noncomputable abbrev qFz (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (η n:ℕ) (F:xz5 (Fin (n+1)→ V))
  (hgood:F⊆ qE R qA D L η n)
  (x y:V) (hends:∀ f∈ F,f 0= x∧ f (Fin.last n)= y)
  (i:Fin (n+1)) (hi0:0< i.val) (hin:i.val< n) (v:V):
  (∑ f∈ F.filter (fun f=> f i= v),qB R qA D L n f)≤ 
   qK η i.val*qK η (n - i.val):=by
 classical
 rcases i with ⟨a,hai⟩
 change 0< a at hi0
 change a< n at hin
 obtain ⟨b,hn⟩:∃ b,n= a+b:=⟨n - a,by omega⟩
 subst n
 have hb:0< b:=by omega
 simp only [Fin.val_mk,Nat.add_sub_cancel_left]
 let G:=F.filter (fun f=> f ⟨a,hai⟩= v)
 change (∑ f∈ G,qB R qA D L (a+b) f)≤ qK η a*qK η b
 by_cases hG:G.Nonempty
 ·
  obtain ⟨p,hp⟩:=hG
  apply qFt R qA hdeg D L hD hL hmin η a b hi0 hb p
   (hgood (mem_filter.mp hp).1) G
  ·
   intro f hf
   exact hgood (mem_filter.mp hf).1
  ·
   intro f hf
   rcases hends f (mem_filter.mp hf).1 with ⟨hfx,hfy⟩
   rcases hends p (mem_filter.mp hp).1 with ⟨hpx,hpy⟩
   exact ⟨hfx.trans hpx.symm,hfy.trans hpy.symm,
    ((mem_filter.mp hf).2).trans ((mem_filter.mp hp).2).symm⟩
 ·
  have he:G=∅:=Finset.not_nonempty_iff_eq_empty.mp hG
  rw [he]
  simpa using xt5 (qh η a) (qh η b)
def qAA (n:ℕ):xz5 (Fin (n+1)):=
 univ.filter (fun i=> 0< i.val∧ i.val< n)
def qBy {n:ℕ} (f:Fin (n+1)→ V):xz5 V:=
 (qAA n).image f
noncomputable def qFn (n:ℕ) (F:xz5 (Fin (n+1)→ V))
  (w:(Fin (n+1)→ V)→ ℝ) (v:V):ℝ:=
 ∑ f∈ F.filter (fun f=> v∈ qBy f),w f
noncomputable abbrev qEd (n:ℕ) (F:xz5 (Fin (n+1)→ V))
  (w:(Fin (n+1)→ V)→ ℝ) (hw:∀ f∈ F,0≤ w f) (v:V):
  qFn n F w v≤ 
   ∑ i∈ qAA n,∑ f∈ F.filter (fun f=> f i= v),w f:=by
 classical
 unfold qFn
 rw [Finset.sum_filter]
 calc
  (∑ f∈ F,if v∈ qBy f then w f else 0)≤ 
    ∑ f∈ F,∑ i∈ qAA n,if f i= v then w f else 0:=by
   apply Finset.sum_le_sum
   intro f hf
   have hwf:=hw f hf
   have hterms:∀ i∈ qAA n,0≤ if f i= v then w f else 0:=by
    intro i hi
    split_ifs<;> positivity
   split_ifs with hmem
   ·
    obtain ⟨i,hi,hiv⟩:=Finset.mem_image.mp hmem
    calc
     w f=(if f i= v then w f else 0):=(if_pos hiv).symm
     _≤ _:=Finset.single_le_sum hterms hi
   ·
    exact xt4 hterms
  _=∑ i∈ qAA n,∑ f∈ F,if f i= v then w f else 0:=
   Finset.sum_comm
  _=_:=by simp_rw [Finset.sum_filter]
noncomputable abbrev qEo (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (η n:ℕ) (hη:1≤ η) (F:xz5 (Fin (n+1)→ V))
  (hgood:F⊆ qE R qA D L η n)
  (x y:V) (hends:∀ f∈ F,f 0= x∧ f (Fin.last n)= y) (v:V):
  qFn n F (qB R qA D L n) v≤ 
   ((n+1:ℕ):ℝ)*(η:ℝ)^(n*n - 2):=by
 classical
 let T:ℝ:=(η:ℝ)^(n*n - 2)
 have hT:0≤ T:=by dsimp [T]; positivity
 have hw:∀ f∈ F,0≤ qB R qA D L n f:=by
  intro f hf
  exact qP R qA D L hD hL n (f 0) (Fin.tail f)
 calc
  qFn n F (qB R qA D L n) v≤ 
    ∑ i∈ qAA n,
     ∑ f∈ F.filter (fun f=> f i= v),qB R qA D L n f:=
   qEd n F _ hw v
  _≤ ∑ _i∈ qAA n,T:=by
   apply Finset.sum_le_sum
   intro i hi
   rcases (Finset.mem_filter.mp hi).2 with ⟨hi0,hin⟩
   have hpos:=qFz R qA hdeg D L hD hL hmin η n F hgood x y hends i hi0 hin v
   have hgap:=qDK η i.val (n - i.val) hη hi0 (by omega)
   have heq:i.val+(n - i.val)= n:=by omega
   rw [heq] at hgap
   exact hpos.trans hgap
  _=((qAA n).card:ℝ)*T:=by simp
  _≤ ((n+1:ℕ):ℝ)*T:=by
   apply xt2 _ hT
   have hh:(qAA n).card≤ n+1:=by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (qAA n)
   exact_mod_cast hh
end WN
namespace WO
open Finset W8 WD WH
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qFN (n:ℕ) (f g:Fin (n+3)→ V):
  W7.qU (qV n) f= W7.qU (qV n) g↔
   f 0= g 0∧ f (Fin.last (n+2))= g (Fin.last (n+2)):=by
 constructor
 ·
  intro h
  exact ⟨congrFun h ⟨0,by simp [qV]⟩,
   congrFun h ⟨Fin.last (n+2),by simp [qV]⟩⟩
 ·
  intro h
  funext a
  have ha:=a.property
  simp only [qV,mem_insert,mem_singleton] at ha
  rcases ha with ha | ha
  ·
   simpa [W7.qU,ha] using h.1
  ·
   simpa [W7.qU,ha] using h.2
noncomputable abbrev qHx (n:ℕ) (f:Fin (n+3)→ V):
  W7.qBF (qV n) f= WN.qBy f:=by
 have hidx:(univ \ qV n:xz5 (Fin (n+3)))=
   WN.qAA (n+2):=by
  ext i
  have hi:=i.isLt
  simp only [mem_sdiff,mem_univ,true_and,qV,mem_insert,mem_singleton,
   not_or,WN.qAA,mem_filter,mem_univ,true_and,
   Fin.ext_iff,Fin.val_zero,Fin.val_last]
  omega
 unfold W7.qBF WN.qBy
 rw [hidx]
noncomputable abbrev qAk (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ)
  (F:xz5 (Fin (n+3)→ V)) (f:Fin (n+3)→ V):
  W3.mass (qB R qA D L (n+2))
   (F.filter (fun g=> W7.qU (qV n) g=
    W7.qU (qV n) f))=
   qS R qA D L (n+2) F f:=by
 unfold W3.mass qS
 congr 1
 ext g
 simp only [mem_filter,qFN]
noncomputable abbrev qGo (η j:ℕ) (hj:2≤ j) (hη:2*(j+1)< η):
  2*(η:ℝ)*(((j+1:ℕ):ℝ)*(η:ℝ)^(j*j - 2))< qK η j:=by
 have hη0:0< (η:ℝ):=by exact_mod_cast (show 0< η by omega)
 have hT:0< (η:ℝ)^(j*j - 2):=pow_pos hη0 _
 have hjj:2≤ j*j:=by nlinarith
 have hpow:qK η j=(η:ℝ)^(j*j - 2)*(η:ℝ)^2:=by
  unfold qK
  rw [← pow_add,Nat.sub_add_cancel hjj]
 have hcoef:2*((j+1:ℕ):ℝ)< (η:ℝ):=by exact_mod_cast hη
 have hh:=mul_lt_mul_of_pos_right hcoef (mul_pos hη0 hT)
 rw [hpow,pow_two]
 nlinarith
noncomputable abbrev qBY (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (η n:ℕ) (hη:2*(n+3)< η)
  (F P:xz5 (Fin (n+3)→ V))
  (hgood:F⊆ qE R qA D L η (n+2)) (hPF:P⊆ F)
  (hheavy:∀ f∈ F,qK η (n+2)≤ qS R qA D L (n+2) F f)
  (hclean:∀ f∈ P,qS R qA D L (n+2) F f≤ 
   2*qS R qA D L (n+2) P f):
  W4.qAh η P (qV n):=by
 classical
 let B:ℝ:=((n+3:ℕ):ℝ)*(η:ℝ)^((n+2)*(n+2) - 2)
 have hB:0≤ B:=by dsimp [B]; positivity
 have hw:∀ f:Fin (n+3)→ V,0≤ qB R qA D L (n+2) f:=by
  intro f
  exact qP R qA D L hD hL (n+2) (f 0) (Fin.tail f)
 apply W7.qBe F P (qV n)
  (qB R qA D L (n+2)) hw hPF (qK η (n+2)) B hB η
  (qGo η (n+2) (by omega) hη)
 ·
  intro f hf
  rw [qAk]
  exact hheavy f hf
 ·
  intro f hf
  rw [qAk,qAk]
  exact hclean f hf
 ·
  intro f hf v
  let G:=F.filter (fun g=> W7.qU (qV n) g=
   W7.qU (qV n) f)
  have hG:G⊆ qE R qA D L η (n+2):=by
   intro g hg
   exact hgood (mem_filter.mp hg).1
  have he:∀ g∈ G,g 0= f 0∧ g (Fin.last (n+2))= f (Fin.last (n+2)):=by
   intro g hg
   exact (qFN n g f).mp (mem_filter.mp hg).2
  have hh:=WN.qEo R qA hdeg D L hD hL hmin
   η (n+2) (by omega) G hG (f 0) (f (Fin.last (n+2))) he v
  unfold W3.load
  simp_rw [qHx]
  exact hh
noncomputable def qX (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (b:Bool):xz5 (Fin (n+1)→ V):=by
 classical
 exact (qg R qA D L η n).filter (fun f=> qA (f 0)= b)
noncomputable abbrev qBp (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ) (A:xz5 (Fin (n+1)→ V))
  (p:Fin (n+1)→ V) (b:Bool) (hp:qA (p 0)= b):
  qS R qA D L n (A.filter (fun f=> qA (f 0)= b)) p=
   qS R qA D L n A p:=by
 classical
 unfold qS
 apply xt3
 ·
  ext f
  simp only [mem_filter]
  constructor
  ·
   intro h
   exact ⟨h.1.1,h.2⟩
  ·
   intro h
   refine ⟨⟨h.1,?_⟩,h.2⟩
   rw [h.2.1,hp]
 ·
  intro f hf
  rfl
noncomputable abbrev qDE (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (δ η:ℕ) (hδ:0< δ) (hminδ:∀ x,δ≤ degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (n:ℕ) (b:Bool) (hη:2*(n+3)< η):
  let F:=qX R qA D L η (n+2) b
  ∃ P⊆ F,
   W0.mass (qB R qA D L (n+2)) F -
    2*((Fintype.card (xz5 (Fin (n+3)) × Fin (n+3)):ℝ)*
     ((η:ℝ) / δ)*W0.mass (qB R qA D L (n+2))
      (qG R qA (n+2) b))≤ 
       W0.mass (qB R qA D L (n+2)) P∧
   W4.qAJ η P (qV n)∧
   W4.qAh η P (qV n):=by
 classical
 let F:=qX R qA D L η (n+2) b
 have hdeg:∀ x,0< degree R x:=fun x=> hδ.trans_le (hminδ x)
 have hgood:F⊆ qE R qA D L η (n+2):=by
  intro f hf
  exact (mem_filter.mp (mem_filter.mp hf).1).1
 have hhom:F⊆ qG R qA (n+2) b:=by
  intro f hf
  have hchain:=((qa R qA D L η (n+2) f).mp (hgood hf)).2.1
  exact mem_filter.mpr ⟨mem_univ _,hchain,(mem_filter.mp hf).2⟩
 obtain ⟨P,hPF,hmass,hrest,hhalf⟩:=WK.qAX R hsym qA hcolor
  δ η hδ hminδ D L hD hL n b F hhom
 have hhvy:∀ f∈ F,qK η (n+2)≤ qS R qA D L (n+2) F f:=by
  intro f hf
  have hfH:=(mem_filter.mp hf).1
  have hfcolor:=(mem_filter.mp hf).2
  have heq:=qBp R qA D L (n+2)
   (qg R qA D L η (n+2)) f b hfcolor
  change qS R qA D L (n+2) F f=_ at heq
  rw [heq]
  exact qBU R qA D L η (n+2) f hfH
 have hhclean:∀ f∈ P,qS R qA D L (n+2) F f≤ 
   2*qS R qA D L (n+2) P f:=by
  intro f hf
  have hh:=hhalf f hf
  change W3.mass (qB R qA D L (n+2))
   (F.filter (fun g=> W7.qU (qV n) g=
    W7.qU (qV n) f))≤ 
   2*W3.mass (qB R qA D L (n+2))
    (P.filter (fun g=> W7.qU (qV n) g=
     W7.qU (qV n) f)) at hh
  simpa only [qAk] using hh
 have hFresh:=qBY R qA hdeg D L hD hL hmin η n hη F P
  hgood hPF hhvy hhclean
 exact ⟨P,hPF,hmass,hrest,hFresh⟩
end WO
namespace WP
open Finset W8 WH
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qJZ (P:List V) (x:V) (h:P.head?= some x):x∈ P:=by
 cases P<;> simp_all
set_option maxHeartbeats 1800000 in
noncomputable abbrev qCW (R:V→ V→ Prop) (hsym:Symmetric R)
  (n η:ℕ) (F:xz5 (Fin (n+3)→ V))
  (hrestore:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hcopy:∀ f∈ F,Function.Injective f∧(List.ofFn f).IsChain R)
  (f:Fin (n+3)→ V) (hf:f∈ F) (S:xz5 V)
  (hfirstS:f 0 ∉ S) (Q₀:List V) (z:V)
  (hhead₀:Q₀.head?= some (f (Fin.last (n+2))))
  (hlast₀:Q₀.getLast?= some z) (hnd₀:Q₀.Nodup) (hchain₀:Q₀.IsChain R)
  (havoid₀:∀ v∈ Q₀,v ∉ S) (hfirst₀:f 0 ∉ Q₀)
  (t:ℕ) (hlarge:S.card+Q₀.length+2*t+3< η):
  ∃ P:List V,P.Nodup∧ P.IsChain R∧ P.head?= some (f 0)∧
   P.getLast?= some z∧ P.length=(n+2)+Q₀.length+2*t∧
   ∀ v∈ P,v ∉ S:=by
 classical
 let leaf:Fin (n+3):=Fin.last (n+2)
 let qe:Fin (n+3):=⟨n+1,by omega⟩
 let B:=insert (f 0) S
 have hleaf:leaf∈ qV n:=by simp [leaf,qV]
 have hparent:qe ∉ qV n:=by
  simp only [qe,qV,mem_insert,mem_singleton,not_or,Fin.ext_iff,
   Fin.val_mk,Fin.val_zero,Fin.val_last]
  omega
 have hzero:(0:Fin (n+3))∈ qV n:=by simp [qV]
 have hzeroerase:(0:Fin (n+3))∈(qV n).erase leaf:=by
  simp only [mem_erase,hzero,and_true]
  simp [leaf,Fin.ext_iff]<;> omega
 have hadj:∀ g∈ F,R (g leaf) (g qe):=by
  intro g hg
  have hc:=(hcopy g hg).2
  rw [List.isChain_ofFn] at hc
  have hh:=hc (n+1) (by omega)
  exact hsym hh
 have hB:B.card≤ S.card+1:=Finset.card_insert_le _ _
 have hQavoidB:∀ v∈ Q₀,v ∉ B:=by
  intro v hv hmem
  rcases mem_insert.mp hmem with he | he
  ·
   exact hfirst₀ (he ▸ hv)
  ·
   exact havoid₀ v hv he
 obtain ⟨g,hg,hother,Q,hsuffix,hheadQ,hlenQ,hndQ,hchainQ,havoidQ⟩:=
  W4.qFL hrestore hfresh R hsym leaf qe hleaf hparent hadj B
   t f hf Q₀ hhead₀ hnd₀ hchain₀ hQavoidB (by omega)
 have hxQ:f 0 ∉ Q:=by
  intro h
  exact havoidQ (f 0) h (mem_insert_self _ _)
 have hQS:∀ v∈ Q,v ∉ S:=by
  intro v hv hmem
  exact havoidQ v hv (mem_insert_of_mem hmem)
 have hQnonempty:Q₀ ≠ []:=by
  intro h
  simp [h] at hhead₀
 have hlastQ:Q.getLast?= some z:=by
  obtain ⟨A,hA⟩:=hsuffix
  rw [← hA,List.getLast?_append_of_ne_nil A hQnonempty]
  exact hlast₀
 let A:=S ∪ Q.toFinset
 have hA:A.card< η:=by
  have hh:A.card≤ S.card+Q.length:=
   (card_union_le S Q.toFinset).trans (Nat.add_le_add_left Q.toFinset_card_le _)
  omega
 obtain ⟨h,hh,hleaves,hinterior⟩:=hfresh g hg A hA
 let P:=List.ofFn h
 have hfirst:h 0= f 0:=(hleaves 0 hzero).trans (hother 0 hzeroerase)
 have hlast:h leaf= g leaf:=hleaves leaf hleaf
 have hPhead:P.head?= some (f 0):=by
  dsimp [P]
  rw [List.ofFn_succ]
  simpa only [List.head?_cons,hfirst]
 have hPlast:P.getLast?= some (g leaf):=by
  dsimp [P]
  rw [List.ofFn_succ_last]
  simpa only [List.getLast?_concat,leaf,hlast]
 have hPnd:P.Nodup:=List.nodup_ofFn.mpr (hcopy h hh).1
 have hPchain:P.IsChain R:=(hcopy h hh).2
 have hdisj:∀ v∈ P.dropLast,v ∉ Q:=by
  intro v hv
  have hdrop:P.dropLast= List.ofFn (fun i:Fin (n+2)=> h i.castSucc):=by
   dsimp [P]
   rw [List.ofFn_succ_last,List.dropLast_concat]
  rw [hdrop] at hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  have hi:=i.isLt
  by_cases hi0:i.val=0
  ·
   have hieq:i.castSucc=(0:Fin (n+3)):=Fin.ext hi0
   rw [hieq,hfirst]
   exact hxQ
  ·
   have hinot:(i.castSucc:Fin (n+3)) ∉ qV n:=by
    simp only [qV,mem_insert,mem_singleton,not_or,Fin.ext_iff,
     Fin.val_castSucc,Fin.val_zero,Fin.val_last]
    omega
   intro hmem
   exact hinterior i.castSucc hinot (mem_union_right S (List.mem_toFinset.mpr hmem))
 have hPavoid:∀ v∈ P,v ∉ S:=by
  intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  by_cases hi:i∈ qV n
  ·
   simp only [qV,mem_insert,mem_singleton] at hi
   rcases hi with hi | hi
   ·
    rw [hi,hfirst]
    exact hfirstS
   ·
    change i= leaf at hi
    rw [hi,hlast]
    exact hQS _ (qJZ Q (g leaf) hheadQ)
  ·
   intro hmem
   exact hinterior i hi (mem_union_left _ hmem)
 refine ⟨P.dropLast++Q,WM.qEb P Q hPnd hndQ hdisj,
  WM.qBm R P Q (g leaf) hPchain hchainQ hPlast hheadQ,
  WM.qFk P Q (f 0) (by simp only [P,List.length_ofFn]; omega) hPhead,
  WM.qFl P Q z hlastQ,?_,?_⟩
 ·
  simp only [List.length_append,List.length_dropLast,P,List.length_ofFn,hlenQ]
  omega
 ·
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  ·
   exact hPavoid v ((List.dropLast_sublist P).subset hv)
  ·
   exact hQS v hv
def qAS (R:V→ V→ Prop) (k h:ℕ) (x y:V):Prop:=
 x ≠ y∧∀ S:xz5 V,S.card< h→ x ∉ S→ y ∉ S→
  ∃ P:List V,P.Nodup∧ P.IsChain R∧ P.head?= some x∧
   P.getLast?= some y∧ P.length= k+1∧∀ v∈ P,v ∉ S
end WP
namespace WP
open Finset W8 WH
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qIL (R:V→ V→ Prop) (hsym:Symmetric R)
  (n η h t:ℕ) (F:xz5 (Fin (n+3)→ V))
  (hrestore:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hcopy:∀ f∈ F,Function.Injective f∧(List.ofFn f).IsChain R)
  (hlarge:h+2*((n+2)+2*t)+10≤ η)
  (f:Fin (n+3)→ V) (hf:f∈ F):
  qAS R ((n+2)+2*t) h (f 0) (f (Fin.last (n+2))):=by
 have hne:f 0 ≠ f (Fin.last (n+2)):=by
  intro he
  have hh:=congrArg Fin.val ((hcopy f hf).1 he)
  simp only [Fin.val_zero,Fin.val_last] at hh
  omega
 refine ⟨hne,?_⟩
 intro S hS hxS hyS
 obtain ⟨P,hnd,hchain,hhead,hlast,hlen,havoid⟩:=
  qCW R hsym n η F hrestore hfresh hcopy f hf S hxS
   [f (Fin.last (n+2))] (f (Fin.last (n+2))) rfl (by simp)
   (by simp) (by simp) (by simpa using hyS) (by simpa using hne)
   t (by simp only [List.length_singleton]; omega)
 refine ⟨P,hnd,hchain,hhead,hlast,?_,havoid⟩
 simp only [List.length_singleton] at hlen
 omega
set_option maxHeartbeats 1800000 in
noncomputable abbrev qIr (R:V→ V→ Prop) (hsym:Symmetric R)
  (n η h t:ℕ) (F:xz5 (Fin (n+3)→ V))
  (hrestore:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hcopy:∀ f∈ F,Function.Injective f∧(List.ofFn f).IsChain R)
  (hlarge:h+2*((n+3)+2*t)+20≤ η)
  (f:Fin (n+3)→ V) (hf:f∈ F):
  qAS R ((n+3)+2*t) h (f 0) (f ⟨n+1,by omega⟩):=by
 classical
 let leaf:Fin (n+3):=Fin.last (n+2)
 let qe:Fin (n+3):=⟨n+1,by omega⟩
 have hleaf:leaf∈ qV n:=by simp [leaf,qV]
 have h0ne:(0:Fin (n+3)) ≠ leaf:=by
  simp [leaf,Fin.ext_iff]<;> omega
 have hpne:qe ≠ leaf:=by
  simp [qe,leaf,Fin.ext_iff]<;> omega
 have hne:f 0 ≠ f qe:=by
  intro he
  have hh:=congrArg Fin.val ((hcopy f hf).1 he)
  simp only [qe,Fin.val_zero,Fin.val_mk] at hh
  omega
 refine ⟨hne,?_⟩
 intro S hS hxS hzS
 let B:=insert (f 0) (insert (f qe) S)
 have hB:B.card< η:=by
  have h₁:=card_insert_le (f qe) S
  have h₂:=card_insert_le (f 0) (insert (f qe) S)
  dsimp only [B]
  omega
 obtain ⟨g,hg,hagree,hnew⟩:=W4.qCI hrestore f hf
  {leaf} (singleton_subset_iff.mpr hleaf) leaf (mem_singleton_self _) B hB
 have hg0:g 0= f 0:=hagree 0 (by simpa using h0ne)
 have hgp:g qe= f qe:=hagree qe (by simpa using hpne)
 have hnewS:g leaf ∉ S:=by
  intro hm
  exact hnew (mem_insert_of_mem (mem_insert_of_mem hm))
 have hnew0:g leaf ≠ f 0:=by
  intro he
  apply hnew
  rw [he]
  exact mem_insert_self _ _
 have hnewp:g leaf ≠ f qe:=by
  intro he
  apply hnew
  rw [he]
  exact mem_insert_of_mem (mem_insert_self _ _)
 have hedge:R (g leaf) (f qe):=by
  have hc:=(hcopy g hg).2
  rw [List.isChain_ofFn] at hc
  have hh:=hsym (hc (n+1) (by omega))
  have hidx:(⟨n+1+1,by omega⟩:Fin (n+3))= leaf:=by
   apply Fin.ext
   simp only [leaf,Fin.val_last,Fin.val_mk]
  change R (g ⟨n+1+1,by omega⟩) (g qe) at hh
  rw [hidx,hgp] at hh
  exact hh
 obtain ⟨P,hnd,hchain,hhead,hlast,hlen,havoid⟩:=
  qCW R hsym n η F hrestore hfresh hcopy g hg S
   (by simpa only [hg0] using hxS) [g leaf,f qe] (f qe) rfl (by simp)
   (by simpa using hnewp) (by simpa using hedge)
   (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    ·
     exact hnewS
    ·
     exact hzS)
   (by
    rw [hg0]
    simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
     (show f 0 ≠ g leaf∧ f 0 ≠ f qe from ⟨Ne.symm hnew0,hne⟩))
   t (by simp only [List.length_cons,List.length_nil]; omega)
 refine ⟨P,hnd,hchain,?_,hlast,?_,havoid⟩
 ·
  simpa only [hg0] using hhead
 ·
  simp only [List.length_cons,List.length_nil] at hlen
  omega
end WP
namespace WQ
open Finset
variable {V:Type} [xz4 V] [xz1 V]
def qAV (P:List V):xz5 V:=P.tail.dropLast.toFinset
def qDv (n:ℕ) (P:List V) (hlen:P.length= n+2):Fin (n+2)→ V:=
 fun i=> P[i.val]'(by omega)
noncomputable abbrev qBN (n:ℕ) (P:List V) (hlen:P.length= n+2):
  List.ofFn (qDv n P hlen)= P:=by
 apply List.ext_getElem
 ·
  simp [hlen]
 ·
  intro i hi hj
  simp only [List.getElem_ofFn,qDv]
noncomputable abbrev qCc (n:ℕ) (P:List V) (hlen:P.length= n+2)
  (hnd:P.Nodup):Function.Injective (qDv n P hlen):=by
 apply List.nodup_ofFn.mp
 rw [qBN]
 exact hnd
noncomputable abbrev qEa (n:ℕ) (P:List V) (hlen:P.length= n+2)
  (x:V) (hx:P.head?= some x):qDv n P hlen 0= x:=by
 rw [← qBN n P hlen,List.ofFn_succ] at hx
 simpa only [List.head?_cons,Option.some.injEq] using hx
noncomputable abbrev qGc (n:ℕ) (P:List V) (hlen:P.length= n+2)
  (y:V) (hy:P.getLast?= some y):qDv n P hlen (Fin.last (n+1))= y:=by
 rw [← qBN n P hlen,List.ofFn_succ_last] at hy
 simpa only [List.getLast?_concat,Option.some.injEq] using hy
noncomputable abbrev qCC (n:ℕ) (P:List V) (hlen:P.length= n+2) (v:V):
  v∈ qAV P↔∃ i:Fin n,qDv n P hlen ⟨i.val+1,by omega⟩= v:=by
 have h:=WC.qAa n (qDv n P hlen)
 rw [qBN] at h
 have hh:=congrArg (fun Q:List V=> Q.tail.dropLast) h
 simp only [List.tail_cons,List.dropLast_concat] at hh
 unfold qAV
 rw [hh]
 simp only [List.mem_toFinset,List.mem_ofFn]
noncomputable abbrev qIy (n:ℕ) (P:List V) (hlen:P.length= n+2):
  (qAV P).card≤ n:=by
 calc
  (qAV P).card≤ P.tail.dropLast.length:=List.toFinset_card_le P.tail.dropLast
  _= n:=by simp only [List.length_dropLast,List.length_tail,hlen]; omega
structure qLj (R:V→ V→ Prop) (n:ℕ) (x y:V) (P:List V):Prop where
 nodup:P.Nodup
 chain:P.IsChain R
 start:P.head?= some x
 finish:P.getLast?= some y
 length:P.length= n+2
noncomputable abbrev qJn (R:V→ V→ Prop) (n:ℕ) (x y:V) (P:List V)
  (hw:qLj R n x y P) (S:xz5 V)
  (havoid:∀ v∈ P,v ∉ (S.erase y).erase x):Disjoint (qAV P) S:=by
 apply Finset.disjoint_left.mpr
 intro v hv hvS
 obtain ⟨i,hi⟩:=(qCC n P hw.length v).mp hv
 have hI:=qCc n P hw.length hw.nodup
 have hx:=qEa n P hw.length x hw.start
 have hy:=qGc n P hw.length y hw.finish
 have hvi:v∈ P:=by
  rw [← qBN n P hw.length]
  exact List.mem_ofFn.mpr ⟨⟨i.val+1,by omega⟩,hi⟩
 have hvx:v ≠ x:=by
  intro he
  have hh:=congrArg Fin.val (hI ((hi.trans he).trans hx.symm))
  simp only [Fin.val_mk,Fin.val_zero] at hh
  omega
 have hvy:v ≠ y:=by
  intro he
  have hh:=congrArg Fin.val (hI ((hi.trans he).trans hy.symm))
  have hii:=i.isLt
  simp only [Fin.val_mk,Fin.val_last] at hh
  omega
 exact havoid v hvi (mem_erase.mpr ⟨hvx,mem_erase.mpr ⟨hvy,hvS⟩⟩)
set_option maxHeartbeats 1800000 in
noncomputable abbrev qCY {B E:Type} [xz4 B] [xz4 E]
  [xz1 B] [xz1 E]
  (H:xz6 V) (ends:E→ B × B) (n copies:ℕ) (qZ:B ↪ V)
  (hlink:∀ e,WP.qAS H.Adj (n+1)
   (Fintype.card B+Fintype.card (E × Fin copies)*n+1)
   (qZ (ends e).1) (qZ (ends e).2)):
  WC.qL H ends (n+1) copies:=by
 classical
 let S₀:xz5 V:=univ.image qZ
 let qAY:=Fintype.card B+Fintype.card (E × Fin copies)*n
 let Avail:=fun a:E × Fin copies=>
  qLj H.Adj n (qZ (ends a.1).1) (qZ (ends a.1).2)
 have hS₀:S₀.card≤ Fintype.card B:=by
  calc
   S₀.card≤ (univ:xz5 B).card:=Finset.card_image_le
   _= Fintype.card B:=Finset.card_univ
 have hB:S₀.card+Fintype.card (E × Fin copies)*n≤ qAY:=by dsimp [qAY]; omega
 have havail:∀ a:E × Fin copies,∀ S:xz5 V,S.card≤ qAY→
   ∃ P,Avail a P∧(qAV P).card≤ n∧ Disjoint (qAV P) S:=by
  intro a S hS
  let x:=qZ (ends a.1).1
  let y:=qZ (ends a.1).2
  let S':=(S.erase y).erase x
  have hsub:S'⊆ S:=by
   intro v hv
   exact (mem_erase.mp (mem_erase.mp hv).2).2
  have hc:S'.card< qAY+1:=by
   have hh:=Finset.card_le_card hsub
   omega
  obtain ⟨P,hnd,hchain,hhead,hlast,hlen,havoid⟩:=
   (hlink a.1).2 S' hc (by simp [S',x]) (by simp [S',y])
  have hw:Avail a P:=⟨hnd,hchain,hhead,hlast,hlen⟩
  exact ⟨P,hw,qIy n P hlen,qJn H.Adj n x y P hw S havoid⟩
 obtain ⟨P,hP,hdisj⟩:=WB.qBq qAV Avail S₀ n qAY hB havail
 let path:=fun e:E=> fun i:Fin copies=> qDv n (P (e,i)) (hP (e,i)).1.length
 apply WC.qDH H ends n copies qZ path
 ·
  intro e i
  exact qEa n (P (e,i)) (hP (e,i)).1.length _ (hP (e,i)).1.start
 ·
  intro e i
  exact qGc n (P (e,i)) (hP (e,i)).1.length _ (hP (e,i)).1.finish
 ·
  rintro ⟨e,i,u⟩ ⟨f,j,v⟩ heq
  by_cases hp:(e,i)=(f,j)
  ·
   rcases Prod.mk.inj hp with ⟨rfl,rfl⟩
   have hI:=qCc n (P (e,i)) (hP (e,i)).1.length (hP (e,i)).1.nodup
   have hh:=congrArg Fin.val (hI heq)
   have huv:u= v:=Fin.ext (by simp only [Fin.val_mk] at hh; omega)
   subst v
   rfl
  ·
   have ha:path e i ⟨u.val+1,by omega⟩∈ qAV (P (e,i)):=
    (qCC n _ _ _).mpr ⟨u,rfl⟩
   have hb:path f j ⟨v.val+1,by omega⟩∈ qAV (P (f,j)):=
    (qCC n _ _ _).mpr ⟨v,rfl⟩
   change path e i ⟨u.val+1,by omega⟩= path f j ⟨v.val+1,by omega⟩ at heq
   have hb':path e i ⟨u.val+1,by omega⟩∈ qAV (P (f,j)):=by
    rw [heq]
    exact hb
   exact (Finset.disjoint_left.mp (hdisj (e,i) (f,j) hp) ha hb').elim
 ·
  rintro ⟨e,i,u⟩ b heq
  have ha:path e i ⟨u.val+1,by omega⟩∈ qAV (P (e,i)):=
   (qCC n _ _ _).mpr ⟨u,rfl⟩
  have hb:qZ b∈ S₀:=mem_image.mpr ⟨b,mem_univ _,rfl⟩
  exact Finset.disjoint_left.mp (hP (e,i)).2.2 ha (heq.symm ▸ hb)
 ·
  intro e i
  change (List.ofFn (qDv n (P (e,i)) (hP (e,i)).1.length)).IsChain H.Adj
  rw [qBN]
  exact (hP (e,i)).1.chain
end WQ
namespace WQ
open Finset
noncomputable abbrev qBQ {X:Type} [xz4 X] [xz1 X]
  (S:xz5 X) (n:ℕ) (hn:n≤ S.card):
  ∃ f:Fin n ↪ X,∀ i,f i∈ S:=by
 classical
 obtain ⟨T,hTS,hT⟩:=Finset.exists_subset_card_eq hn
 let e:T ≃ Fin n:=Fintype.equivFinOfCardEq (by simpa using hT)
 let f:Fin n ↪ X:=⟨fun i=> (e.symm i).val,
  fun i j h=> e.symm.injective (Subtype.ext h)⟩
 exact ⟨f,fun i=> hTS (e.symm i).property⟩
def qr {s t:ℕ} (e:Fin s × Fin t):
  (Fin s ⊕ Fin t) × (Fin s ⊕ Fin t):=(Sum.inl e.1,Sum.inr e.2)
noncomputable abbrev qET {V X:Type} [xz4 V] [xz1 V]
  [xz4 X] [xz1 X] (H:xz6 V) (inc:X ↪ V)
  (s t n copies:ℕ) (A:X→ V→ Prop) [xz2 A]
  (hlink:∀ x y,A x y→ WP.qAS H.Adj (n+1)
   (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
   (inc x) y)
  (hfree:¬ WC.qL H (@qr s t) (n+1) copies)
  (S:xz5 X) (hS:S.card= s):(W5.qCZ A S).card< t:=by
 classical
 by_contra hnot
 have hY:t≤ (W5.qCZ A S).card:=by omega
 obtain ⟨bx,hbx⟩:=qBQ S s (by omega)
 obtain ⟨yb,hyb⟩:=qBQ (W5.qCZ A S) t hY
 have hA:∀ i j,A (bx i) (yb j):=by
  intro i j
  exact (mem_filter.mp (hyb j)).2 (bx i) (hbx i)
 let bxV:Fin s ↪ V:=bx.trans inc
 have hdisj:∀ j i,yb j ≠ bxV i:=by
  intro j i
  exact Ne.symm (hlink (bx i) (yb j) (hA i j)).1
 let qZ:=WC.qGG bxV yb hdisj
 apply hfree
 apply qCY H (@qr s t) n copies qZ
 intro e
 exact hlink (bx e.1) (yb e.2) (hA e.1 e.2)
end WQ
namespace WR
open Finset
variable {V X:Type} [xz4 V] [xz1 V] [xz4 X] [xz1 X]
noncomputable abbrev qFq (H:xz6 V) (inc:X ↪ V)
  (s t n copies:ℕ) (A:X→ V→ Prop) [xz2 A]
  (hlink:∀ x y,A x y→ WP.qAS H.Adj (n+1)
   (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
   (inc x) y)
  (hfree:¬ WC.qL H (@WQ.qr s t)
   (n+1) copies)
  (w:V→ ℝ) (C:ℝ) (hC:0≤ C) (hwC:∀ y,w y≤ C)
  (S:xz5 X) (hS:S.card= s):
  (∑ y∈ W5.qCZ A S,w y)≤ (t:ℝ)*C:=by
 have hcard:=WQ.qET H inc s t n copies A hlink hfree S hS
 have hcard':((W5.qCZ A S).card:ℝ)≤ t:=by exact_mod_cast hcard.le
 calc
  (∑ y∈ W5.qCZ A S,w y)≤ ∑ _y∈ W5.qCZ A S,C:=
   Finset.sum_le_sum (fun y hy=> hwC y)
  _=((W5.qCZ A S).card:ℝ)*C:=by simp
  _≤ (t:ℝ)*C:=xt2 hcard' hC
noncomputable abbrev qIO (H:xz6 V) (inc:X ↪ V)
  (s t n copies:ℕ) (A:X→ V→ Prop) [xz2 A]
  (hlink:∀ x y,A x y→ WP.qAS H.Adj (n+1)
   (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
   (inc x) y)
  (hfree:¬ WC.qL H (@WQ.qr s t)
   (n+1) copies)
  (w:V→ ℝ) (hw:∀ y,0≤ w y) (C q:ℝ) (hC:0≤ C)
  (hwC:∀ y,w y≤ C) (hq:0< q) (hX:0< Fintype.card X)
  (hlarge:4*q*s≤ (Fintype.card X:ℝ))
  (hE:(Fintype.card X:ℝ)*(∑ y,w y)≤ 
   q*(∑ y,w y*(W5.qq A y).card)):
  (∑ y,w y)≤ (2*q)*((t:ℝ)*C)*(4*q)^s*(s.factorial:ℝ):=by
 apply W5.qGP A w hw s q ((t:ℝ)*C) hq
  (xt5 (xt0 _) hC) hX hlarge hE
 intro S hS
 have hs:S.card= s:=(mem_powersetCard.mp hS).2
 exact qFq H inc s t n copies A hlink hfree w C hC hwC S hs
noncomputable abbrev qGQ (H:xz6 V) (inc:X ↪ V)
  (s t n copies:ℕ) (A:X→ V→ Prop) [xz2 A]
  (hlink:∀ x y,A x y→ WP.qAS H.Adj (n+1)
   (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
   (inc x) y)
  (hfree:¬ WC.qL H (@WQ.qr s t)
   (n+1) copies)
  (w:V→ ℝ) (hw:∀ y,0≤ w y) (C q Base:ℝ) (hC:0≤ C)
  (hwC:∀ y,w y≤ C) (hq:0< q) (hX:0< Fintype.card X)
  (hlarge:4*q*s≤ (Fintype.card X:ℝ))
  (hmass:(∑ y,w y)≤ Base)
  (hbase:q*((2*q)*((t:ℝ)*C)*(4*q)^s*(s.factorial:ℝ))≤ Base):
  (∑ y,w y*(W5.qq A y).card)≤ 
   (Fintype.card X:ℝ)*Base / q:=by
 let M:ℝ:=Fintype.card X
 let E:ℝ:=∑ y,w y*(W5.qq A y).card
 let K:ℝ:=(2*q)*((t:ℝ)*C)*(4*q)^s*(s.factorial:ℝ)
 have hM:0< M:=by dsimp [M]; exact_mod_cast hX
 have hEupper:E≤ M*(∑ y,w y):=by
  calc
   E≤ ∑ y,w y*M:=by
    apply Finset.sum_le_sum
    intro y hy
    apply xt1 _ (hw y)
    dsimp only [M]
    exact_mod_cast Finset.card_le_univ (W5.qq A y)
   _= M*(∑ y,w y):=by rw [← Finset.sum_mul]; ring
 have hK:K≤ Base / q:=by
  apply (le_div_iff₀ hq).mpr
  simpa only [K,mul_comm] using hbase
 by_contra hnot
 have hgt:M*Base / q< E:=lt_of_not_ge hnot
 have hE:M*(∑ y,w y)≤ q*E:=by
  have hh:=mul_lt_mul_of_pos_left hgt hq
  have heq:q*(M*Base / q)= M*Base:=by field_simp
  rw [heq] at hh
  exact (xt1 hmass hM.le).trans hh.le
 have hbound:=qIO H inc s t n copies A hlink hfree w hw C q hC hwC
  hq hX hlarge hE
 have hfinal:E≤ M*Base / q:=by
  calc
   E≤ M*(∑ y,w y):=hEupper
   _≤ M*K:=xt1 hbound hM.le
   _≤ M*(Base / q):=xt1 hK hM.le
   _= M*Base / q:=by ring
 exact hnot hfinal
end WR
namespace WS
open Finset WD W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qs (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ):xz5 (Fin (n+1)→ V):=by
 classical
 exact (qE R qA D L η n).filter (fun f=>
  qS R qA D L n (qE R qA D L η n) f< qK η n)
noncomputable def qAz (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (v y:V):ℝ:=by
 classical
 exact ∑ f∈(qs R qA D L η n).filter
  (fun f=> f 0= v∧ f (Fin.last n)= y),qB R qA D L n f
noncomputable abbrev qDD (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η n:ℕ) (v y:V):0≤ qAz R qA D L η n v y:=by
 classical
 exact xt4 (fun f hf=> qP R qA D L hD hL n (f 0) (Fin.tail f))
noncomputable abbrev qEi (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η n:ℕ) (v y:V):qAz R qA D L η n v y≤ qK η n:=by
 classical
 let F:=(qs R qA D L η n).filter
  (fun f=> f 0= v∧ f (Fin.last n)= y)
 change (∑ f∈ F,qB R qA D L n f)≤ qK η n
 by_cases hF:F.Nonempty
 ·
  obtain ⟨p,hp⟩:=hF
  have hpLight:=(mem_filter.mp hp).1
  have hpEnds:=(mem_filter.mp hp).2
  have hpSmall:=(mem_filter.mp hpLight).2
  have hsub:F⊆(qE R qA D L η n).filter
    (fun f=> f 0= p 0∧ f (Fin.last n)= p (Fin.last n)):=by
   intro f hf
   have hfLight:=(mem_filter.mp hf).1
   have hfEnds:=(mem_filter.mp hf).2
   exact mem_filter.mpr ⟨(mem_filter.mp hfLight).1,
    hfEnds.1.trans hpEnds.1.symm,hfEnds.2.trans hpEnds.2.symm⟩
  have hmass:(∑ f∈ F,qB R qA D L n f)≤ 
    qS R qA D L n (qE R qA D L η n) p:=
   Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun f hf hnot=> qP R qA D L hD hL n (f 0) (Fin.tail f))
  exact hmass.trans hpSmall.le
 ·
  rw [Finset.not_nonempty_iff_eq_empty.mp hF]
  simpa using WN.qh η n
noncomputable abbrev qGC (n:ℕ) (F:xz5 (Fin (n+1)→ V))
  (w:(Fin (n+1)→ V)→ ℝ) (v:V):
  (∑ y,∑ f∈ F.filter (fun f=> f 0= v∧ f (Fin.last n)= y),w f)=
   ∑ f∈ F.filter (fun f=> f 0= v),w f:=by
 classical
 simpa only [W0.mass,W0.qb,Finset.filter_filter]
  using W0.qw (fun f:Fin (n+1)→ V=> f (Fin.last n))
   w (F.filter (fun f=> f 0= v))
noncomputable abbrev qCL (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (n:ℕ) (v:V):
  (∑ f∈(univ:xz5 (Fin (n+1)→ V)).filter (fun f=> f 0= v),
   qB R qA D L n f)=(degree R v:ℝ)*qN D L n (qA v):=by
 classical
 rw [Finset.sum_filter,W1.qBV]
 simp only [Fin.cons_zero,qB,Fin.tail_cons]
 simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true]
 exact qAc R qA hcolor hdeg D L n v
noncomputable abbrev qGB (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η n:ℕ) (v:V):
  (∑ y,qAz R qA D L η n v y)≤ 
   (degree R v:ℝ)*qN D L n (qA v):=by
 classical
 unfold qAz
 rw [qGC]
 rw [← qCL R qA hcolor hdeg D L n v]
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
 ·
  intro f hf hnot
  exact qP R qA D L hD hL n (f 0) (Fin.tail f)
noncomputable def qBh (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (v y:V):ℝ:=
 (qI D L (qA v) / (degree R v:ℝ))*qAz R qA D L η n v y
noncomputable abbrev qHX (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree R x:ℝ))
  (η n:ℕ) (v:V):
  (∀ y,0≤ qBh R qA D L η n v y)∧
  (∀ y,qBh R qA D L η n v y≤ qK η n)∧
  (∑ y,qBh R qA D L η n v y)≤ qI D L (qA v)*qN D L n (qA v):=by
 have hd:(0:ℝ)< degree R v:=by exact_mod_cast hdeg v
 have hq:0≤ qI D L (qA v) / (degree R v:ℝ):=
  div_nonneg (qf D L hD hL _).le hd.le
 have hqu:qI D L (qA v) / (degree R v:ℝ)≤ 1:=(div_le_one hd).mpr (hmin v)
 refine ⟨?_,?_,?_⟩
 ·
  intro y
  exact xt5 hq (qDD R qA D L hD hL η n v y)
 ·
  intro y
  unfold qBh
  calc
   _≤ 1*qAz R qA D L η n v y:=
    xt2 hqu (qDD R qA D L hD hL η n v y)
   _≤ qK η n:=by simpa using qEi R qA D L hD hL η n v y
 ·
  unfold qBh
  rw [← Finset.mul_sum]
  have hh:=xt1 (qGB R qA hcolor hdeg D L hD hL η n v) hq
  have heq:(qI D L (qA v) / (degree R v:ℝ))*
    ((degree R v:ℝ)*qN D L n (qA v))=
     qI D L (qA v)*qN D L n (qA v):=by
   field_simp
  exact heq ▸ hh
end WS
namespace WT
open Finset WD W8 WS
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qIl (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (f:Fin (n+3)→ V)
  (hf:f∈ qE R qA D L η (n+2)):
  Fin.tail f∈ qs R qA D L η (n+1):=by
 classical
 have hgood:=(qa R qA D L η (n+2) f).mp hf
 have hh:=hgood.2.2 ⟨n+1,by omega⟩ (by change 0< n+1; omega)
  ⟨1,by omega⟩ (by change 1+(n+1)≤ n+2; omega)
 have ht:qM f 1 (n+1) (by omega)= Fin.tail f:=by
  funext i
  apply congrArg f
  apply Fin.ext
  simp only [qM,Fin.tail,Fin.val_succ]
  omega
 change qAH R qA D L η (n+1) (qE R qA D L η (n+1))
  (qM f 1 (n+1) (by omega)) at hh
 rw [ht] at hh
 exact mem_filter.mpr hh
noncomputable abbrev qFu (n:ℕ):
  Function.Injective (fun f:Fin (n+3)→ V=> (f 0,Fin.tail f)):=by
 intro f g h
 have hhead:=congrArg Prod.fst h
 have htail:=congrArg Prod.snd h
 funext i
 exact Fin.cases hhead (fun j=> congrFun htail j) i
noncomputable abbrev qId (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:ℕ) (f:Fin (n+3)→ V):
  qB R qA D L (n+2) f=
   if R (f 0) (Fin.tail f 0) then
    (qI D L (qA (Fin.tail f 0)) / (degree R (Fin.tail f 0):ℝ))*
     qB R qA D L (n+1) (Fin.tail f) else 0:=by rfl
noncomputable abbrev qGj (R:V→ V→ Prop) (n:ℕ) (f:Fin (n+3)→ V)
  (hc:(List.ofFn f).IsChain R):R (f 0) (Fin.tail f 0):=by
 rw [List.isChain_ofFn] at hc
 exact hc 0 (by omega)
noncomputable abbrev qHe (n:ℕ) (G:xz5 (Fin (n+2)→ V))
  (w:(Fin (n+2)→ V)→ ℝ) (q:ℝ) (v:V)
  (R A:V→ V→ Prop) [xz2 R] [xz2 A]:
  (∑ p∈((univ:xz5 V) ×ˢ G).filter
   (fun p=> R p.1 v∧ A p.1 (p.2 (Fin.last (n+1)))),q*w p.2)=
   ∑ y,(∑ g∈ G.filter (fun g=> g (Fin.last (n+1))= y),q*w g)*
    ((univ.filter (fun x=> R x v∧ A x y)).card:ℝ):=by
 classical
 let c:V→ ℝ:=fun y=> (univ.filter (fun x=> R x v∧ A x y)).card
 have hcount (g:Fin (n+2)→ V):
   (∑ x:V,if R x v∧ A x (g (Fin.last (n+1))) then q*w g else 0)=
    q*w g*c (g (Fin.last (n+1))):=by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,c]
  ring
 calc
  _=∑ x:V,∑ g∈ G,
    if R x v∧ A x (g (Fin.last (n+1))) then q*w g else 0:=by
   rw [Finset.sum_filter,Finset.sum_product]
  _=∑ g∈ G,∑ x:V,
    if R x v∧ A x (g (Fin.last (n+1))) then q*w g else 0:=Finset.sum_comm
  _=∑ g∈ G,q*w g*c (g (Fin.last (n+1))):=xt3 rfl (fun g hg=> hcount g)
  _=_:=by
   have hgroup:(∑ g∈ G,q*w g*c (g (Fin.last (n+1))))=
     ∑ y,∑ g∈ G.filter (fun g=> g (Fin.last (n+1))= y),
      q*w g*c (g (Fin.last (n+1))):=by
    simpa only [W0.mass,W0.qb] using
     (W0.qw (fun g:Fin (n+2)→ V=> g (Fin.last (n+1)))
      (fun g=> q*w g*c (g (Fin.last (n+1)))) G).symm
   rw [hgroup]
   apply xt3 rfl
   intro y hy
   rw [Finset.sum_mul]
   apply xt3 rfl
   intro g hg
   rw [(mem_filter.mp hg).2]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qEW (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η n:ℕ) (v:V) (A:V→ V→ Prop) [xz2 A]
  (F:xz5 (Fin (n+3)→ V))
  (hgood:F⊆ qE R qA D L η (n+2))
  (hsecond:∀ f∈ F,Fin.tail f 0= v)
  (hA:∀ f∈ F,A (f 0) (f (Fin.last (n+2)))):
  (∑ f∈ F,qB R qA D L (n+2) f)≤ 
   ∑ y,qBh R qA D L η (n+1) v y*
    ((univ.filter (fun x=> R x v∧ A x y)).card:ℝ):=by
 classical
 let G:=(qs R qA D L η (n+1)).filter (fun g=> g 0= v)
 let T:=((univ:xz5 V) ×ˢ G).filter
  (fun p=> R p.1 v∧ A p.1 (p.2 (Fin.last (n+1))))
 let q:ℝ:=qI D L (qA v) / (degree R v:ℝ)
 let w:=qB R qA D L (n+1)
 have hq:0≤ q:=div_nonneg (qf D L hD hL _).le (xt0 _)
 have hw:∀ g,0≤ w g:=fun g=> qP R qA D L hD hL (n+1) (g 0) (Fin.tail g)
 have hmem:∀ f∈ F,(f 0,Fin.tail f)∈ T:=by
  intro f hf
  have hc:=((qa R qA D L η (n+2) f).mp (hgood hf)).2.1
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_univ _,mem_filter.mpr
   ⟨qIl R qA D L η n f (hgood hf),hsecond f hf⟩⟩,?_,?_⟩
  ·
   simpa only [hsecond f hf] using qGj R n f hc
  ·
   simpa only [Fin.tail,Fin.succ_last] using hA f hf
 have hweight:∀ f∈ F,qB R qA D L (n+2) f= q*w (Fin.tail f):=by
  intro f hf
  have hc:=((qa R qA D L η (n+2) f).mp (hgood hf)).2.1
  rw [qId R qA D L n f,if_pos (qGj R n f hc),hsecond f hf]
 calc
  _=∑ f∈ F,q*w (Fin.tail f):=xt3 rfl hweight
  _=∑ p∈ F.image (fun f=> (f 0,Fin.tail f)),q*w p.2:=
   (Finset.sum_image (f:=fun p=> q*w p.2)
    (fun f hf g hg hfg=> qFu n hfg)).symm
  _≤ ∑ p∈ T,q*w p.2:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·
    intro p hp
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hp
    exact hmem f hf
   ·
    intro p hp hnot
    exact xt5 hq (hw p.2)
  _=∑ y,(∑ g∈ G.filter (fun g=> g (Fin.last (n+1))= y),q*w g)*
    ((univ.filter (fun x=> R x v∧ A x y)).card:ℝ):=qHe n G w q v R A
  _=_:=by
   apply xt3 rfl
   intro y hy
   congr 1
   rw [← Finset.mul_sum]
   simp only [qBh,qAz,G,Finset.filter_filter]
   rfl
end WT
namespace WU
open Finset W8 WD WS
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qEs (H:xz6 V) [xz2 H.Adj]
  (v y:V) (A:V→ V→ Prop) [xz2 A]:
  (W5.qq (fun x:{x // H.Adj x v}=> fun y=> A x.val y) y).card=
   (univ.filter (fun x=> H.Adj x v∧ A x y)).card:=by
 apply Finset.card_bij (fun x hx=> x.val)
 ·
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,x.property,(mem_filter.mp hx).2⟩
 ·
  intro x hx z hz h
  exact Subtype.ext h
 ·
  intro x hx
  have hh:=(mem_filter.mp hx).2
  exact ⟨⟨x,hh.1⟩,mem_filter.mpr ⟨mem_univ _,hh.2⟩,rfl⟩
noncomputable abbrev qBS (H:xz6 V) [xz2 H.Adj] (v:V):
  Fintype.card {x // H.Adj x v}= degree H.Adj v:=by
 rw [Fintype.card_subtype]
 unfold degree
 congr 1
 ext x
 simp only [mem_filter,mem_univ,true_and,H.adj_comm]
noncomputable abbrev qIB (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η j s t n copies:ℕ) (v:V) (q:ℝ) (hq:0< q)
  (hlarge:4*q*s≤ (degree H.Adj v:ℝ))
  (hbase:q*((2*q)*((t:ℝ)*qK η (j+1))*
   (4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L (j+1) (qA v))
  (hfree:¬ WC.qL H (@WQ.qr s t)
   (n+1) copies)
  (F:xz5 (Fin (j+3)→ V))
  (hgood:F⊆ qE H.Adj qA D L η (j+2))
  (hsecond:∀ f∈ F,Fin.tail f 0= v)
  (hlinked:∀ f∈ F,WP.qAS H.Adj (n+1)
   (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
   (f 0) (f (Fin.last (j+2)))):
  (∑ f∈ F,qB H.Adj qA D L (j+2) f)≤ 
   (degree H.Adj v:ℝ)*
    (qI D L (qA v)*qN D L (j+1) (qA v)) / q:=by
 classical
 let A:V→ V→ Prop:=WP.qAS H.Adj (n+1)
  (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
 let X:={x // H.Adj x v}
 let inc:X ↪ V:=⟨Subtype.val,Subtype.val_injective⟩
 let A':X→ V→ Prop:=fun x y=> A x.val y
 let w:V→ ℝ:=qBh H.Adj qA D L η (j+1) v
 have hweights:=qHX H.Adj qA hcolor hdeg D L hD hL hmin η (j+1) v
 have hX:0< Fintype.card X:=by
  simpa only [X,qBS] using hdeg v
 have hXlarge:4*q*s≤ (Fintype.card X:ℝ):=by
  simpa only [X,qBS] using hlarge
 have hdensity:=WR.qGQ H inc s t n copies A'
  (fun x y h=> h) hfree w hweights.1 (qK η (j+1)) q
  (qI D L (qA v)*qN D L (j+1) (qA v))
  (WN.qh η (j+1)) hweights.2.1 hq hX hXlarge
  hweights.2.2 hbase
 have hfamily:=WT.qEW H.Adj qA D L hD hL
  η j v A F hgood hsecond hlinked
 have hneigh (y:V):(W5.qq A' y).card=
   (univ.filter (fun x=> H.Adj x v∧ A x y)).card:=qEs H v y A
 have hxcard:Fintype.card X= degree H.Adj v:=qBS H v
 simp_rw [hneigh] at hdensity
 rw [hxcard] at hdensity
 exact hfamily.trans hdensity
end WU
namespace WV
open Finset W8 WH
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qKn (D L:ℝ) (hD:1≤ D) (hL:1≤ L) (b:Bool):
  1≤ qI D L b:=by cases b<;> assumption
noncomputable abbrev qJz (D L:ℝ) (hD:1≤ D) (hL:1≤ L) (n:ℕ) (b:Bool):
  1≤ qN D L (n+1) b:=by
 have hD0:D ≠ 0:=ne_of_gt (lt_of_lt_of_le zero_lt_one hD)
 have hL0:L ≠ 0:=ne_of_gt (lt_of_lt_of_le zero_lt_one hL)
 induction n generalizing b with
 | zero=> rw [qDX D L hD0 hL0]
 | succ n ih=>
  change 1≤ qI D L (!b)*qN D L (n+1) (!b)
  have hs:=qKn D L hD hL (!b)
  have hf:=ih (!b)
  nlinarith
noncomputable abbrev qKx (D L δ:ℝ) (hδ:1≤ δ) (hD:δ≤ D) (hL:δ≤ L)
  (n:ℕ) (b:Bool):δ≤ qI D L b*qN D L (n+1) b:=by
 have hshade:δ≤ qI D L b:=by cases b<;> assumption
 have hfactor:=qJz D L (hδ.trans hD) (hδ.trans hL) n b
 have hδ0:0≤ δ:=zero_le_one.trans hδ
 nlinarith
noncomputable abbrev qIg (R:V→ V→ Prop) [xz2 R] (x:V):
  (degree R x:ℝ)=∑ y,if R x y then 1 else 0:=by
 rw [← Finset.sum_filter]
 simp only [Finset.sum_const,nsmul_eq_mul,mul_one,degree]
noncomputable abbrev qBv (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (b:Bool):
  (∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ))=
   ∑ x,∑ y,if qA x= b∧ R x y then (1:ℝ) else 0:=by
 rw [Finset.sum_filter]
 apply xt3 rfl
 intro x hx
 by_cases hc:qA x= b
 ·
  simp only [hc,if_pos,true_and]
  exact qIg R x
 ·
  simp [hc]
noncomputable abbrev qAj (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x)) (b:Bool):
  (∑ x∈ univ.filter (fun x=> qA x= b),(degree H.Adj x:ℝ))=
   ∑ y∈ univ.filter (fun y=> qA y=!b),(degree H.Adj y:ℝ):=by
 rw [qBv,qBv,Finset.sum_comm]
 apply xt3 rfl
 intro y hy
 apply xt3 rfl
 intro x hx
 by_cases hadj:H.Adj x y
 ·
  have hadjr:=H.adj_symm hadj
  have hcy:=hcolor x y hadj
  cases hcx:qA x<;> cases hcy':qA y<;> cases b<;>
   simp_all
 ·
  have hadjr:¬ H.Adj y x:=fun h=> hadj (H.adj_symm h)
  simp [hadj,hadjr]
noncomputable abbrev qBT (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (f:Fin (n+1)→ V)
  (hc:¬ (List.ofFn f).IsChain R):qB R qA D L n f=0:=by
 have hn:¬ 0< qB R qA D L n f:=by
  intro hp
  have hh:=(qBk R qA hdeg D L hD hL n (f 0) (Fin.tail f)).mp hp
  apply hc
  rw [List.ofFn_succ (f:=f)]
  exact hh
 exact le_antisymm (le_of_not_gt hn) (qP R qA D L hD hL n (f 0) (Fin.tail f))
noncomputable abbrev qu (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (b:Bool):
  (∑ f∈ qG R qA n b,qB R qA D L n f)=
   qN D L n b*∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ):=by
 classical
 have hmask (f:Fin (n+1)→ V):
   (if (List.ofFn f).IsChain R∧ qA (f 0)= b then qB R qA D L n f else 0)=
    if qA (f 0)= b then qB R qA D L n f else 0:=by
  by_cases hc:(List.ofFn f).IsChain R
  ·
   simp only [hc,true_and]
  ·
   simp only [hc,false_and,if_false,
    qBT R qA hdeg D L hD hL n f hc,ite_self]
 unfold qG
 rw [Finset.sum_filter]
 simp only [hmask]
 rw [W1.qBV]
 simp only [Fin.cons_zero,qB,Fin.tail_cons]
 simp_rw [Finset.sum_ite_irrel]
 simp only [Finset.sum_const_zero]
 rw [← Finset.sum_filter]
 calc
  _=∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ)*qN D L n b:=by
   apply xt3 rfl
   intro x hx
   rw [qAc R qA hcolor hdeg D L n x,(mem_filter.mp hx).2]
  _=_:=by rw [← Finset.sum_mul]; ring
end WV
namespace WW
open Finset W8 WD WV
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qDn (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η j s t n copies:ℕ) (b:Bool) (q:ℝ) (hq:0< q)
  (hlarge:∀ v,4*q*s≤ (degree H.Adj v:ℝ))
  (hbase:∀ v,q*((2*q)*((t:ℝ)*WD.qK η (j+1))*
   (4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L (j+1) (qA v))
  (hfree:¬ WC.qL H (@WQ.qr s t)
   (n+1) copies)
  (F:xz5 (Fin (j+3)→ V))
  (hgood:F⊆ qE H.Adj qA D L η (j+2))
  (hstart:∀ f∈ F,qA (f 0)= b)
  (hlinked:∀ f∈ F,WP.qAS H.Adj (n+1)
   (Fintype.card (Fin s ⊕ Fin t)+Fintype.card ((Fin s × Fin t) × Fin copies)*n+1)
   (f 0) (f (Fin.last (j+2)))):
  (∑ f∈ F,qB H.Adj qA D L (j+2) f)≤ 
   (∑ f∈ WH.qG H.Adj qA (j+2) b,
    qB H.Adj qA D L (j+2) f) / q:=by
 classical
 let w:=qB H.Adj qA D L (j+2)
 let slice:=fun v=> F.filter (fun f=> Fin.tail f 0= v)
 have hslices:(∑ v,∑ f∈ slice v,w f)=∑ f∈ F,w f:=by
  exact W0.qw (fun f:Fin (j+3)→ V=> Fin.tail f 0) w F
 have hpoint (v:V):(∑ f∈ slice v,w f)≤ 
   if qA v=!b then (degree H.Adj v:ℝ)*qN D L (j+2) b / q else 0:=by
  by_cases hc:qA v=!b
  ·
   rw [if_pos hc]
   have hbound:=WU.qIB H qA hcolor hdeg D L hD hL hmin
    η j s t n copies v q hq (hlarge v) (hbase v) hfree (slice v)
    (fun f hf=> hgood (mem_filter.mp hf).1)
    (fun f hf=> (mem_filter.mp hf).2)
    (fun f hf=> hlinked f (mem_filter.mp hf).1)
   have heq:qI D L (qA v)*qN D L (j+1) (qA v)=
     qN D L (j+2) b:=by rw [hc]; rfl
   simpa only [heq] using hbound
  ·
   have hempty:slice v=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hfF:=(mem_filter.mp hf).1
    have hv:=(mem_filter.mp hf).2
    have hadj:=WT.qGj H.Adj j f
     ((qa H.Adj qA D L η (j+2) f).mp (hgood hfF)).2.1
    have hh:=hcolor (f 0) (Fin.tail f 0) hadj
    rw [hv,hstart f hfF] at hh
    exact hc hh
   simp only [hempty,sum_empty,if_neg hc,le_refl]
 calc
  (∑ f∈ F,w f)=∑ v,∑ f∈ slice v,w f:=hslices.symm
  _≤ ∑ v,if qA v=!b then (degree H.Adj v:ℝ)*qN D L (j+2) b / q else 0:=
   Finset.sum_le_sum (fun v hv=> hpoint v)
  _=(qN D L (j+2) b*
    ∑ v∈ univ.filter (fun v=> qA v=!b),(degree H.Adj v:ℝ)) / q:=by
   rw [← Finset.sum_filter]
   simp only [div_eq_mul_inv,mul_assoc,← Finset.sum_mul]
   ring
  _=(qN D L (j+2) b*
    ∑ v∈ univ.filter (fun v=> qA v= b),(degree H.Adj v:ℝ)) / q:=by
   rw [← qAj H qA hcolor b]
  _=_:=by rw [qu H.Adj qA hcolor hdeg D L hD hL]
end WW
namespace WX
open Finset W8 WD WH
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBG (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (δ η:ℕ) (hδ:0< δ) (hminδ:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (j s t copies stretch:ℕ) (b:Bool) (q:ℝ) (hq:0< q)
  (hη:2*(j+3)< η)
  (hpad:(Fintype.card (Fin s ⊕ Fin t)+
   Fintype.card ((Fin s × Fin t) × Fin copies)*(j+1+2*stretch)+1)+
    2*((j+2)+2*stretch)+10≤ η)
  (hlarge:∀ v,4*q*s≤ (degree H.Adj v:ℝ))
  (hbase:∀ v,q*((2*q)*((t:ℝ)*qK η (j+1))*
   (4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L (j+1) (qA v))
  (hbudget:2*(Fintype.card (xz5 (Fin (j+3)) × Fin (j+3)):ℝ)*
   ((η:ℝ) / δ)≤ 1 / q)
  (hfree:¬ WC.qL H (@WQ.qr s t)
   ((j+1+2*stretch)+1) copies):
  (∑ f∈ WO.qX H.Adj qA D L η (j+2) b,
   qB H.Adj qA D L (j+2) f)≤ 
   2*(∑ f∈ qG H.Adj qA (j+2) b,
    qB H.Adj qA D L (j+2) f) / q:=by
 classical
 let F:=WO.qX H.Adj qA D L η (j+2) b
 let w:=qB H.Adj qA D L (j+2)
 let T:=∑ f∈ qG H.Adj qA (j+2) b,w f
 let K:ℝ:=Fintype.card (xz5 (Fin (j+3)) × Fin (j+3))
 have hdeg:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hminδ v)
 have hgoodF:F⊆ qE H.Adj qA D L η (j+2):=by
  intro f hf
  exact (mem_filter.mp (mem_filter.mp hf).1).1
 obtain ⟨P,hPF,hmass,hrestore,hfresh⟩:=WO.qDE
  H.Adj (by intro x y h; exact H.adj_symm h) qA hcolor δ η hδ hminδ D L hD hL hmin j b hη
 have hgoodP:P⊆ qE H.Adj qA D L η (j+2):=hPF.trans hgoodF
 have hcopy:∀ f∈ P,Function.Injective f∧(List.ofFn f).IsChain H.Adj:=by
  intro f hf
  have hh:=(qa H.Adj qA D L η (j+2) f).mp (hgoodP hf)
  exact ⟨hh.1,hh.2.1⟩
 have hstart:∀ f∈ P,qA (f 0)= b:=by
  intro f hf
  exact (mem_filter.mp (hPF hf)).2
 have hlinked:∀ f∈ P,WP.qAS H.Adj ((j+1+2*stretch)+1)
   (Fintype.card (Fin s ⊕ Fin t)+
    Fintype.card ((Fin s × Fin t) × Fin copies)*(j+1+2*stretch)+1)
   (f 0) (f (Fin.last (j+2))):=by
  intro f hf
  have hh:=WP.qIL H.Adj (by intro x y h; exact H.adj_symm h) j η
   (Fintype.card (Fin s ⊕ Fin t)+
    Fintype.card ((Fin s × Fin t) × Fin copies)*(j+1+2*stretch)+1)
   stretch P hrestore hfresh hcopy hpad f hf
  convert hh using 1<;> omega
 have hupper:=WW.qDn H qA hcolor hdeg D L hD hL hmin
  η j s t (j+1+2*stretch) copies b q hq hlarge hbase hfree P hgoodP hstart hlinked
 have hT:0≤ T:=xt4 (fun f hf=>
  qP H.Adj qA D L hD hL (j+2) (f 0) (Fin.tail f))
 have hloss:2*(K*((η:ℝ) / δ)*T)≤ T / q:=by
  calc
   _=(2*K*((η:ℝ) / δ))*T:=by ring
   _≤ (1 / q)*T:=xt2 hbudget hT
   _= T / q:=by ring
 change (∑ f∈ F,w f) - 2*(K*((η:ℝ) / δ)*T)≤ ∑ f∈ P,w f at hmass
 change (∑ f∈ P,w f)≤ T / q at hupper
 change (∑ f∈ F,w f)≤ 2*T / q
 calc
  _≤ (∑ f∈ P,w f)+2*(K*((η:ℝ) / δ)*T):=(sub_le_iff_le_add).mp hmass
  _≤ T / q+T / q:=add_le_add hupper hloss
  _=2*T / q:=by ring
end WX
namespace WY
open Finset W8 WD
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qLu (n:ℕ) (g:Fin (n+2)→ V) (z:V):
  List.ofFn (Fin.snoc g z)= List.ofFn g++[z]:=by
 rw [List.ofFn_succ_last]
 simp only [Fin.snoc_castSucc,Fin.snoc_last]
noncomputable abbrev qLN (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (g:Fin (n+2)→ V) (z:V):
  qB R qA D L (n+2) (Fin.snoc g z)=
   (if R z (g (Fin.last (n+1))) then
    qI D L (qA (g (Fin.last (n+1)))) / (degree R (g (Fin.last (n+1))):ℝ)
     else 0)*qB R qA D L (n+1) g:=by
 let q:V→ ℝ:=fun x=> qI D L (qA x) / (degree R x:ℝ)
 rw [qCE R qA hdeg D L hD hL (n+1),
  qCE R qA hdeg D L hD hL n,qLu]
 have hend:=WC.qAa n g
 rw [hend]
 have hh:=WI.qCp R hsym q 1 (g 0) (g (Fin.last (n+1)))
  (List.ofFn (fun i:Fin n=> g ⟨i.val+1,by omega⟩)) (fun _:Fin 1=> z)
 simpa only [List.ofFn_succ,List.ofFn_zero,
  WI.qQ,Fin.val_zero,mul_one,q] using hh
noncomputable abbrev qIx (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (g:Fin (n+2)→ V):
  (∑ z,qB R qA D L (n+2) (Fin.snoc g z))=
   qI D L (qA (g (Fin.last (n+1))))*qB R qA D L (n+1) g:=by
 simp_rw [qLN R hsym qA hdeg D L hD hL n g]
 rw [← Finset.sum_mul,← Finset.sum_filter]
 simp only [Finset.sum_const,nsmul_eq_mul]
 have hset:univ.filter (fun z=> R z (g (Fin.last (n+1))))=
   univ.filter (R (g (Fin.last (n+1)))):=by
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h=> hsym h,fun h=> hsym h⟩
 rw [hset]
 change ((degree R (g (Fin.last (n+1))):ℝ)*
  (qI D L (qA (g (Fin.last (n+1)))) / (degree R (g (Fin.last (n+1))):ℝ)))*
   qB R qA D L (n+1) g=_
 have hd:(degree R (g (Fin.last (n+1))):ℝ) ≠ 0:=by
  exact_mod_cast ne_of_gt (hdeg (g (Fin.last (n+1))))
 field_simp
noncomputable abbrev qFv (n:ℕ):
  Function.Injective (fun f:Fin (n+3)→ V=> (Fin.init f,f (Fin.last (n+2)))):=by
 intro f g h
 have hi:=congrArg Prod.fst h
 have hl:=congrArg Prod.snd h
 change Fin.init f= Fin.init g at hi
 change f (Fin.last (n+2))= g (Fin.last (n+2)) at hl
 calc
  f= Fin.snoc (Fin.init f) (f (Fin.last (n+2))):=(Fin.snoc_init_self f).symm
  _= Fin.snoc (Fin.init g) (g (Fin.last (n+2))):=by rw [hi,hl]
  _= g:=Fin.snoc_init_self g
noncomputable abbrev qJX (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ)
  (F:xz5 (Fin (n+3)→ V)):
  (∑ f∈ F,qB R qA D L (n+2) f)≤ 
   ∑ g∈ F.image Fin.init,
    qI D L (qA (g (Fin.last (n+1))))*qB R qA D L (n+1) g:=by
 classical
 let key:=fun f:Fin (n+3)→ V=> (Fin.init f,f (Fin.last (n+2)))
 let W:=fun p:(Fin (n+2)→ V) × V=> qB R qA D L (n+2) (Fin.snoc p.1 p.2)
 have hW:∀ p:(Fin (n+2)→ V) × V,0≤ W p:=by
  intro p
  let g:Fin (n+3)→ V:=Fin.snoc p.1 p.2
  change 0≤ qR R qA D L (g 0) (Fin.tail g)
  exact qP R qA D L hD hL (n+2) (g 0) (Fin.tail g)
 calc
  _=∑ f∈ F,W (key f):=by
   apply xt3 rfl
   intro f hf
   simp only [W,key,Fin.snoc_init_self]
  _=∑ p∈ F.image key,W p:=
   (Finset.sum_image (f:=W) (fun f hf g hg h=> qFv n h)).symm
  _≤ ∑ p∈(F.image Fin.init) ×ˢ (univ:xz5 V),W p:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·
    intro p hp
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨f,hf,rfl⟩,mem_univ _⟩
   ·
    intro p hp hnot
    exact hW p
  _=_:=by
   rw [Finset.sum_product]
   apply xt3 rfl
   intro g hg
   exact qIx R hsym qA hdeg D L hD hL n g
end WY
namespace WZ
open Finset WD WS
variable {V:Type*} [xz4 V] [xz1 V]
def qC:ℕ→ Bool→ Bool
 | 0,b=> b
 | n+1,b=> !(qC n b)
noncomputable abbrev qFo (n:ℕ) (b:Bool):qC (n+2) b= qC n b:=by
 simp only [qC,Bool.not_not]
noncomputable abbrev qBI (k:ℕ) (b:Bool):qC (2*k) b= b:=by
 induction k with
 | zero=> rfl
 | succ k ih=>
  have heq:2*(k+1)=2*k+2:=by omega
  rw [heq,qFo,ih]
noncomputable abbrev qAO (R:V→ V→ Prop) (qA:V→ Bool)
  (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (n:ℕ) (f:Fin (n+1)→ V) (hchain:(List.ofFn f).IsChain R):
  qA (f (Fin.last n))= qC n (qA (f 0)):=by
 rw [List.isChain_ofFn] at hchain
 have hpoint:∀ i:ℕ,∀ hi:i< n+1,
   qA (f ⟨i,hi⟩)= qC i (qA (f 0)):=by
  intro i
  induction i with
  | zero=>
   intro hi
   have hz:(⟨0,hi⟩:Fin (n+1))=0:=by apply Fin.ext; simp
   rw [hz]
   rfl
  | succ i ih=>
   intro hi
   have hp:=ih (by omega)
   have hadj:=hchain i hi
   have hc:=hcolor (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩) hadj
   rw [hc,hp]
   rfl
 have hn:=hpoint n (by omega)
 have hl:(⟨n,by omega⟩:Fin (n+1))= Fin.last n:=by apply Fin.ext; rfl
 rw [hl] at hn
 exact hn
noncomputable abbrev qDP (R:V→ V→ Prop) (qA:V→ Bool)
  (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (n:ℕ) (f:Fin (n+1)→ V) (hchain:(List.ofFn f).IsChain R) (i:Fin (n+1)):
  qA (f i)= qC i.val (qA (f 0)):=by
 let g:=qM f 0 i.val (by have hi:=i.isLt; omega)
 have hgc:=qCi R f hchain 0 i.val (by have hi:=i.isLt; omega)
 have hh:=qAO R qA hcolor i.val g hgc
 have hfirst:g 0= f 0:=by
  apply congrArg f
  apply Fin.ext
  simp [g,qM]
 have hlast:g (Fin.last i.val)= f i:=by
  apply congrArg f
  apply Fin.ext
  simp [g,qM]
 rw [hfirst,hlast] at hh
 exact hh
noncomputable abbrev qIk (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (f:Fin (n+3)→ V)
  (hf:f∈ qE R qA D L η (n+2)):
  Fin.init f∈ qs R qA D L η (n+1):=by
 classical
 have hgood:=(qa R qA D L η (n+2) f).mp hf
 have hh:=hgood.2.2 ⟨n+1,by omega⟩ (by change 0< n+1; omega)
  0 (by change 0+(n+1)≤ n+2; omega)
 have ht:qM f 0 (n+1) (by omega)= Fin.init f:=by
  funext i
  apply congrArg f
  apply Fin.ext
  simp only [qM,Fin.init,Fin.val_castSucc,Nat.zero_add]
 change qAH R qA D L η (n+1) (qE R qA D L η (n+1))
  (qM f 0 (n+1) (by omega)) at hh
 rw [ht] at hh
 exact mem_filter.mpr hh
noncomputable abbrev qGs (n:ℕ) (b:Bool):qC n (!b)= qC (n+1) b:=by
 induction n with
 | zero=> rfl
 | succ n ih=> simp only [qC,ih]
noncomputable abbrev qDs (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0) (n:ℕ) (b:Bool):
  W8.qN D L (n+1) b=
   W8.qI D L (qC n b)*W8.qN D L n b:=by
 induction n generalizing b with
 | zero=>
  rw [W8.qDX D L hD hL]
  cases b<;> simp [qC,W8.qN,W8.qI,hD,hL]
 | succ n ih=>
  change W8.qI D L (!b)*W8.qN D L (n+1) (!b)=
   W8.qI D L (qC (n+1) b)*
    W8.qN D L (n+1) b
  rw [ih (!b),W8.qN]
  rw [qGs]
  ring
end WZ
namespace Wa
open Finset W8 WD WH WZ
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBG (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (δ η:ℕ) (hδ:0< δ) (hminδ:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (j s t copies stretch:ℕ) (b:Bool) (q:ℝ) (hq:0< q)
  (hη:2*(j+4)< η)
  (hpad:(Fintype.card (Fin s ⊕ Fin t)+
   Fintype.card ((Fin s × Fin t) × Fin copies)*(j+3+2*stretch)+1)+
    2*((j+4)+2*stretch)+20≤ η)
  (hlarge:∀ v,4*q*s≤ (degree H.Adj v:ℝ))
  (hbase:∀ v,q*((2*q)*((t:ℝ)*qK η (j+1))*
   (4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L (j+1) (qA v))
  (hbudget:2*(Fintype.card (xz5 (Fin (j+4)) × Fin (j+4)):ℝ)*
   ((η:ℝ) / δ)≤ 1 / q)
  (hfree:¬ WC.qL H (@WQ.qr s t)
   ((j+3+2*stretch)+1) copies):
  (∑ f∈ WO.qX H.Adj qA D L η (j+3) b,
   qB H.Adj qA D L (j+3) f)≤ 
   2*(∑ f∈ qG H.Adj qA (j+3) b,
    qB H.Adj qA D L (j+3) f) / q:=by
 classical
 let F:=WO.qX H.Adj qA D L η (j+3) b
 let w:=qB H.Adj qA D L (j+3)
 let T:=∑ f∈ qG H.Adj qA (j+3) b,w f
 let K:ℝ:=Fintype.card (xz5 (Fin (j+4)) × Fin (j+4))
 have hdeg:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hminδ v)
 have hgoodF:F⊆ qE H.Adj qA D L η (j+3):=by
  intro f hf
  exact (mem_filter.mp (mem_filter.mp hf).1).1
 obtain ⟨P,hPF,hmass,hrestore,hfresh⟩:=WO.qDE
  H.Adj (by intro x y h; exact H.adj_symm h) qA hcolor δ η hδ hminδ D L hD hL hmin (j+1) b hη
 have hgoodP:P⊆ qE H.Adj qA D L η (j+3):=hPF.trans hgoodF
 have hcopy:∀ f∈ P,Function.Injective f∧(List.ofFn f).IsChain H.Adj:=by
  intro f hf
  have hh:=(qa H.Adj qA D L η (j+3) f).mp (hgoodP hf)
  exact ⟨hh.1,hh.2.1⟩
 let G:=P.image Fin.init
 have hGgood:G⊆ qE H.Adj qA D L η (j+2):=by
  intro g hg
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hg
  exact (mem_filter.mp (qIk H.Adj qA D L η (j+1) f (hgoodP hf))).1
 have hstart:∀ g∈ G,qA (g 0)= b:=by
  intro g hg
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hg
  have hh:=(mem_filter.mp (hPF hf)).2
  simpa only [Fin.init,Fin.castSucc_zero] using hh
 have hlinked:∀ g∈ G,WP.qAS H.Adj ((j+3+2*stretch)+1)
   (Fintype.card (Fin s ⊕ Fin t)+
    Fintype.card ((Fin s × Fin t) × Fin copies)*(j+3+2*stretch)+1)
   (g 0) (g (Fin.last (j+2))):=by
  intro g hg
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hg
  have hh:=WP.qIr H.Adj (by intro x y h; exact H.adj_symm h) (j+1) η
   (Fintype.card (Fin s ⊕ Fin t)+
    Fintype.card ((Fin s × Fin t) × Fin copies)*(j+3+2*stretch)+1)
   stretch P hrestore hfresh hcopy hpad f hf
  have hlen:((j+1)+3)+2*stretch=(j+3+2*stretch)+1:=by omega
  have hend:(⟨(j+1)+1,by omega⟩:Fin (j+4))=(Fin.last (j+2)).castSucc:=by
   apply Fin.ext
   simp only [Fin.val_mk,Fin.val_castSucc,Fin.val_last]
  rw [hlen,hend] at hh
  simpa only [Fin.init,Fin.castSucc_zero] using hh
 have hGbound:=WW.qDn H qA hcolor hdeg D L hD hL hmin
  η j s t (j+3+2*stretch) copies b q hq hlarge hbase hfree G hGgood hstart hlinked
 let C:=qI D L (qC (j+2) b)
 have hC:0≤ C:=(qf D L hD hL _).le
 have hGend:∀ g∈ G,qI D L (qA (g (Fin.last (j+2))))= C:=by
  intro g hg
  have hh:=qAO H.Adj qA hcolor (j+2) g
   ((qa H.Adj qA D L η (j+2) g).mp (hGgood hg)).2.1
  rw [hstart g hg] at hh
  rw [hh]
 have hproj:=WY.qJX H.Adj (by intro x y h; exact H.adj_symm h) qA hdeg D L hD hL
  (j+1) P
 have hproj':(∑ f∈ P,w f)≤ C*∑ g∈ G,qB H.Adj qA D L (j+2) g:=by
  calc
   _≤ ∑ g∈ G,qI D L (qA (g (Fin.last (j+2))))*
     qB H.Adj qA D L (j+2) g:=hproj
   _=_:=by rw [Finset.mul_sum]; exact xt3 rfl (fun g hg=> by rw [hGend g hg])
 have hhom:C*(∑ g∈ qG H.Adj qA (j+2) b,
    qB H.Adj qA D L (j+2) g)= T:=by
  dsimp only [T,w]
  rw [WV.qu H.Adj qA hcolor hdeg D L hD hL,
   WV.qu H.Adj qA hcolor hdeg D L hD hL,
   qDs D L (ne_of_gt hD) (ne_of_gt hL) (j+2) b]
  ring
 have hupper:(∑ f∈ P,w f)≤ T / q:=by
  calc
   _≤ C*(∑ g∈ G,qB H.Adj qA D L (j+2) g):=hproj'
   _≤ C*((∑ g∈ qG H.Adj qA (j+2) b,
     qB H.Adj qA D L (j+2) g) / q):=xt1 hGbound hC
   _= T / q:=by rw [← mul_div_assoc,hhom]
 have hT:0≤ T:=xt4 (fun f hf=>
  qP H.Adj qA D L hD hL (j+3) (f 0) (Fin.tail f))
 have hloss:2*(K*((η:ℝ) / δ)*T)≤ T / q:=by
  calc
   _=(2*K*((η:ℝ) / δ))*T:=by ring
   _≤ (1 / q)*T:=xt2 hbudget hT
   _= T / q:=by ring
 change (∑ f∈ F,w f) - 2*(K*((η:ℝ) / δ)*T)≤ ∑ f∈ P,w f at hmass
 change (∑ f∈ F,w f)≤ 2*T / q
 calc
  _≤ (∑ f∈ P,w f)+2*(K*((η:ℝ) / δ)*T):=(sub_le_iff_le_add).mp hmass
  _≤ T / q+T / q:=add_le_add hupper hloss
  _=2*T / q:=by ring
end Wa
namespace Wb
open Finset
variable {X:Type*} [xz4 X] [xz1 X]
def row (K:X→ X→ ℝ) (A:xz5 X) (x:X):ℝ:=∑ y∈ A,K x y
def mass (K:X→ X→ ℝ) (A B:xz5 X):ℝ:=∑ x∈ A,row K B x
noncomputable def word (K:X→ X→ ℝ) (q:X→ ℝ):
  {n:ℕ}→ X→(Fin n→ X)→ ℝ
 | 0,x,_=> 1 / q x
 | n+1,x,f=> K x (f 0)*q (f 0)*word K q (f 0) (Fin.tail f)
end Wb
namespace Wc
open Finset W8 WI
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qHp (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (n:ℕ) (x y:V):
  (∑ f∈(univ:xz5 (Fin (n+1)→ V)).filter (fun f=> f 0= y),
   qQ R (fun z=> qI D L (qA z) / (degree R z:ℝ)) x f)=
   if R y x then (qI D L (qA x) / (degree R x:ℝ))*
    qJ D L n (!(qA x)) else 0:=by
 classical
 rw [Finset.sum_filter,W1.qBV]
 simp only [Fin.cons_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
  Finset.sum_ite_eq',mem_univ,if_true]
 by_cases hy:R y x
 ·
  have hc:=hcolor x y (hsym hy)
  simp only [qQ,Fin.cons_zero,Fin.tail_cons,if_pos hy]
  rw [← Finset.mul_sum,qAP R hsym qA hcolor hdeg D L n y,hc]
 ·
  simp [qQ,hy]
noncomputable abbrev qFs (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (n:ℕ) (x:V):
  (∑ f:Fin (n+1)→ V,
   qQ R (fun z=> qI D L (qA z) / (degree R z:ℝ)) x f)=
   (degree R x:ℝ)*((qI D L (qA x) / (degree R x:ℝ))*
    qJ D L n (!(qA x))):=by
 rw [qAP R hsym qA hcolor hdeg D L]
 have hd:(degree R x:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt (hdeg x)
 rw [qJ]
 field_simp
noncomputable abbrev qHF (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (x:V) (S:xz5 V) (η δ:ℕ) (hS:S.card≤ η)
  (hδ:0< δ) (hd:δ≤ degree R x):
  (∑ f∈(univ:xz5 (Fin (n+1)→ V)).filter (fun f=> f 0∈ S),
   qQ R (fun z=> qI D L (qA z) / (degree R z:ℝ)) x f)≤ 
   ((η:ℝ) / δ)*(∑ f:Fin (n+1)→ V,
    qQ R (fun z=> qI D L (qA z) / (degree R z:ℝ)) x f):=by
 classical
 let w:=fun f:Fin (n+1)→ V=>
  qQ R (fun z=> qI D L (qA z) / (degree R z:ℝ)) x f
 let C:ℝ:=(qI D L (qA x) / (degree R x:ℝ))*qJ D L n (!(qA x))
 have hfringe:∀ m b,0≤ qJ D L m b:=by
  intro m
  induction m with
  | zero=> intro b; norm_num [qJ]
  | succ m ih=> intro b; exact xt5 (qf D L hD hL _).le (ih _)
 have hC:0≤ C:=xt5
  (div_nonneg (qf D L hD hL _).le (xt0 _)) (hfringe _ _)
 have hpart:(∑ f∈(univ:xz5 (Fin (n+1)→ V)).filter (fun f=> f 0∈ S),w f)=
   ∑ y∈ S,∑ f∈(univ:xz5 (Fin (n+1)→ V)).filter (fun f=> f 0= y),w f:=by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply xt3 rfl
  intro f hf
  simp
 rw [hpart,qFs R hsym qA hcolor hdeg D L n x]
 calc
  _≤ ∑ _y∈ S,C:=by
   apply Finset.sum_le_sum
   intro y hy
   rw [qHp R hsym qA hcolor hdeg D L n x y]
   split_ifs
   ·
    exact le_refl C
   ·
    exact hC
  _=(S.card:ℝ)*C:=by simp
  _≤ (η:ℝ)*C:=xt2 (by exact_mod_cast hS) hC
  _≤ ((η:ℝ) / δ)*((degree R x:ℝ)*C):=by
   have hdR:(0:ℝ)< δ:=by exact_mod_cast hδ
   have hdegR:(δ:ℝ)≤ degree R x:=by exact_mod_cast hd
   have hη:(0:ℝ)≤ η:=xt0 _
   have hh:=xt2 hdegR (xt5 hη hC)
   have heq:((η:ℝ) / δ)*((degree R x:ℝ)*C)=
     ((η:ℝ)*(degree R x:ℝ)*C) / δ:=by ring
   rw [heq]
   apply (le_div_iff₀ hdR).mpr
   nlinarith
end Wc
namespace Wd
open Finset W8 WZ
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qMP (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (b:Bool) (x:V):ℝ:=
 if qA x= b then degree R x else 0
def qMF (P:V→ V→ ℝ) (Φ:V→ ℝ):ℕ→ V→ ℝ
 | 0,x=> Φ x
 | n+1,x=> ∑ y,P x y*qMF P Φ n y
noncomputable abbrev qIb (n:ℕ) (b:Bool):qC n (!b)=!(qC n b):=by
 induction n with
 | zero=> rfl
 | succ n ih=> simp only [qC,ih]
end Wd
namespace We
open Finset
variable {X:Type*} [xz1 X]
def qKJ (c:ℕ):ℕ→ ℕ
 | 0=> 0
 | n+1=> 1+c*qKJ c n
end We
namespace Wf
open Finset
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qIS (R:V→ V→ Prop) (n h₁ h₂:ℕ) (hh:h₁≤ h₂)
  (x y:V) (h:WP.qAS R n h₂ x y):
  WP.qAS R n h₁ x y:=by
 refine ⟨h.1,?_⟩
 intro S hS hx hy
 exact h.2 S (hS.trans_le hh) hx hy
noncomputable abbrev qIA (R:V→ V→ Prop) (hsym:Symmetric R)
  (n h:ℕ) (x y:V) (hxy:WP.qAS R n h x y):
  WP.qAS R n h y x:=by
 refine ⟨Ne.symm hxy.1,?_⟩
 intro S hS hy hx
 obtain ⟨P,hnd,hchain,hfirst,hlast,hlen,havoid⟩:=hxy.2 S hS hx hy
 have hrel:(fun x y=> R y x)= R:=by
  funext x y
  exact propext ⟨fun h=> hsym h,fun h=> hsym h⟩
 refine ⟨P.reverse,?_,?_,?_,?_,?_,?_⟩
 ·
  simpa using hnd
 ·
  simpa only [List.isChain_reverse,hrel] using hchain
 ·
  simpa only [List.head?_reverse] using hlast
 ·
  simpa only [List.getLast?_reverse] using hfirst
 ·
  simpa only [List.length_reverse] using hlen
 ·
  intro v hv
  exact havoid v (List.mem_reverse.mp hv)
def qz {p:ℕ} (e:{x:Fin p × Fin p // x.1< x.2}):Fin p × Fin p:=e.val
noncomputable abbrev qBa (H:xz6 V) (p n copies:ℕ) (qZ:Fin p ↪ V)
  (hlink:∀ i j,i ≠ j→ WP.qAS H.Adj (n+1)
   (p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin copies)*n+1)
   (qZ i) (qZ j)):
  WC.qL H (@qz p) (n+1) copies:=by
 apply WQ.qCY H (@qz p) n copies qZ
 intro e
 simpa only [Fintype.card_fin,qz] using hlink e.val.1 e.val.2 (ne_of_lt e.property)
end Wf
namespace Wg
open Finset
variable {X:Type*} [xz4 X] [xz1 X]
end Wg
namespace Wh
open Finset W8 WD WI
variable {V:Type*} [xz4 V] [xz1 V]
def qBA (a ℓ b:ℕ) (f:Fin (a+ℓ+b+1)→ V):Fin a→ V:=
 fun i=> f ⟨a - 1 - i.val,by have hi:=i.isLt; omega⟩
def qt (a ℓ b:ℕ) (f:Fin (a+ℓ+b+1)→ V):Fin (ℓ+1)→ V:=
 qM f a ℓ (by omega)
def qAB (a ℓ b:ℕ) (f:Fin (a+ℓ+b+1)→ V):Fin b→ V:=
 fun i=> f ⟨a+ℓ+1+i.val,by have hi:=i.isLt; omega⟩
noncomputable abbrev qCG (a ℓ b:ℕ) (f:Fin (a+ℓ+b+1)→ V):
  List.ofFn f=(List.ofFn (qBA a ℓ b f)).reverse++
   List.ofFn (qt a ℓ b f)++List.ofFn (qAB a ℓ b f):=by
 apply List.ext_getElem
 ·
  simp only [List.length_append,List.length_reverse,List.length_ofFn]
  omega
 ·
  intro i hi hj
  simp only [List.getElem_append,List.length_append,List.length_reverse,List.length_ofFn]
  split_ifs<;>
   simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn,
    qBA,qt,qAB,qM]<;>
   apply congrArg f<;> apply Fin.ext<;> simp only<;> omega
noncomputable abbrev qCV (a ℓ b:ℕ):
  Function.Injective (fun f:Fin (a+ℓ+b+1)→ V=>
   (qt a ℓ b f,qBA a ℓ b f,qAB a ℓ b f)):=by
 intro f g h
 have hm:=congrArg Prod.fst h
 have hl:=congrArg (fun p=> p.2.1) h
 have hr:=congrArg (fun p=> p.2.2) h
 change qt a ℓ b f= qt a ℓ b g at hm
 change qBA a ℓ b f= qBA a ℓ b g at hl
 change qAB a ℓ b f= qAB a ℓ b g at hr
 apply List.ofFn_injective
 rw [qCG a ℓ b f,qCG a ℓ b g,hm,hl,hr]
noncomputable abbrev qKX (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (q:V→ ℝ) (a b:ℕ) (u:Fin a→ V) (v:Fin b→ V)
  (x z:V) (A:List V):
  qD R q (((List.ofFn u).reverse++(x::(A++[z])))++List.ofFn v)=
   qQ R q x u*qQ R q z v*qD R q (x::(A++[z])):=by
 calc
  _= qQ R q x u*qD R q ((x::(A++[z]))++List.ofFn v):=by
   simpa only [List.append_assoc,List.cons_append] using
    qDG R q a x ((A++[z])++List.ofFn v) (by simp) u
  _=_:=by rw [qCp R hsym]; ring
noncomputable abbrev qCr (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (f:Fin (a+(n+1)+b+1)→ V):
  qB R qA D L (a+(n+1)+b) f=
   qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ))
    (qt a (n+1) b f 0) (qBA a (n+1) b f)*
   qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ))
    (qt a (n+1) b f (Fin.last (n+1))) (qAB a (n+1) b f)*
   qB R qA D L (n+1) (qt a (n+1) b f):=by
 rw [WN.qAM R qA hdeg D L hD hL (a+(n+1)+b) (by omega),
  WN.qAM R qA hdeg D L hD hL (n+1) (by omega),
  qCG]
 rw [WC.qAa n (qt a (n+1) b f)]
 exact qKX R hsym _ a b _ _ _ _ _
noncomputable abbrev qGF (R:V→ V→ Prop) [xz2 R]
  (q:V→ ℝ) (hq:∀ x,0≤ q x) (n:ℕ) (x:V) (f:Fin n→ V):
  0≤ qQ R q x f:=by
 induction n generalizing x with
 | zero=> norm_num [qQ]
 | succ n ih=>
  change 0≤ if R (f 0) x then q x*qQ R q (f 0) (Fin.tail f) else 0
  split_ifs
  ·
   exact xt5 (hq x) (ih (f 0) (Fin.tail f))
  ·
   rfl
set_option maxHeartbeats 1800000 in
noncomputable abbrev qGd (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (F:xz5 (Fin (a+(n+1)+b+1)→ V))
  (B:xz5 (Fin (n+2)→ V)) (c d:Bool)
  (hB:∀ f∈ F,qt a (n+1) b f∈ B)
  (hcolors:∀ p∈ B,qA (p 0)= c∧ qA (p (Fin.last (n+1)))= d):
  (∑ f∈ F,qB R qA D L (a+(n+1)+b) f)≤ 
   qJ D L a c*qJ D L b d*
    ∑ p∈ B,qB R qA D L (n+1) p:=by
 classical
 let q:V→ ℝ:=fun x=> qI D L (qA x) / (degree R x:ℝ)
 let key:=fun f:Fin (a+(n+1)+b+1)→ V=>
  (qt a (n+1) b f,qBA a (n+1) b f,qAB a (n+1) b f)
 let W:=fun p:(Fin (n+2)→ V) × (Fin a→ V) × (Fin b→ V)=>
  qQ R q (p.1 0) p.2.1*qQ R q (p.1 (Fin.last (n+1))) p.2.2*
   qB R qA D L (n+1) p.1
 have hq:∀ x,0≤ q x:=fun x=>
  div_nonneg (qf D L hD hL _).le (xt0 _)
 have hW:∀ p,0≤ W p:=by
  intro p
  exact xt5 (xt5 (qGF R q hq a (p.1 0) p.2.1)
   (qGF R q hq b (p.1 (Fin.last (n+1))) p.2.2))
   (qP R qA D L hD hL (n+1) (p.1 0) (Fin.tail p.1))
 calc
  _=∑ f∈ F,W (key f):=by
   apply xt3 rfl
   intro f hf
   exact qCr R hsym qA hdeg D L hD hL a n b f
  _=∑ p∈ F.image key,W p:=
   (Finset.sum_image (f:=W) (fun f hf g hg hfg=> qCV a (n+1) b hfg)).symm
  _≤ ∑ p∈ B ×ˢ ((univ:xz5 (Fin a→ V)) ×ˢ (univ:xz5 (Fin b→ V))),W p:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·
    intro p hp
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hp
    exact mem_product.mpr ⟨hB f hf,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
   ·
    intro p hp hnot
    exact hW p
  _=∑ p∈ B,qJ D L a (qA (p 0))*
    qJ D L b (qA (p (Fin.last (n+1))))*qB R qA D L (n+1) p:=by
   rw [Finset.sum_product]
   apply xt3 rfl
   intro p hp
   rw [Finset.sum_product]
   change (∑ u:Fin a→ V,∑ v:Fin b→ V,
    qQ R q (p 0) u*qQ R q (p (Fin.last (n+1))) v*
     qB R qA D L (n+1) p)=_
   simp_rw [← Finset.sum_mul,← Finset.mul_sum]
   rw [qAP R hsym qA hcolor hdeg D L]
   rw [← Finset.sum_mul]
   rw [qAP R hsym qA hcolor hdeg D L]
  _=_:=by
   rw [Finset.mul_sum]
   apply xt3 rfl
   intro p hp
   rw [(hcolors p hp).1,(hcolors p hp).2]
end Wh
namespace Wi
open W8 WI WZ
noncomputable abbrev qCs (n m:ℕ) (b:Bool):
  qC (n+m) b= qC m (qC n b):=by
 induction m with
 | zero=> rfl
 | succ m ih=>
  change Bool.not (qC (n+m) b)= Bool.not (qC m (qC n b))
  exact congrArg Bool.not ih
noncomputable abbrev qAi (n:ℕ) (b:Bool):qC n (qC n b)= b:=by
 rw [← qCs]
 have heq:n+n=2*n:=by omega
 rw [heq,qBI]
noncomputable abbrev qDF (D L:ℝ) (n:ℕ) (b:Bool):
  qJ D L (n+1) b= qI D L (qC n b)*qJ D L n b:=by
 induction n generalizing b with
 | zero=> simp [qJ,qC]
 | succ n ih=>
  change qI D L b*qJ D L (n+1) (!b)=
   qI D L (qC (n+1) b)*(qI D L b*qJ D L n (!b))
  rw [ih (!b),Wd.qIb]
  simp only [qC]
  ring
noncomputable abbrev qEF (D L:ℝ) (a n:ℕ) (c:Bool):
  qJ D L a c*qN D L (n+1) c=
   qN D L (a+(n+1)) (qC a c):=by
 induction a with
 | zero=> simp only [qJ,qC,Nat.zero_add,one_mul]
 | succ a ih=>
  have heq:(a+1)+(n+1)=(a+(n+1))+1:=by omega
  calc
   _= qI D L (qC a c)*(qJ D L a c*qN D L (n+1) c):=by
    rw [qDF]
    ring
   _= qI D L (qC a c)*qN D L (a+(n+1)) (qC a c):=by rw [ih]
   _=_:=by rw [heq]; simp only [qC,qN,Bool.not_not]
noncomputable abbrev qBb (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0) (n b:ℕ) (c:Bool):
  qN D L ((n+1)+b) c=
   qJ D L b (qC (n+1) c)*qN D L (n+1) c:=by
 induction b with
 | zero=> simp only [Nat.add_zero,qJ,one_mul]
 | succ b ih=>
  have heq:(n+1)+(b+1)=((n+1)+b)+1:=by omega
  rw [heq,qDs D L hD hL,ih,qDF,qCs]
  ring
noncomputable abbrev qFG (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0)
  (a n b:ℕ) (start c:Bool) (hc:c= qC a start):
  qJ D L a c*qJ D L b (qC (n+1) c)*qN D L (n+1) c=
   qN D L (a+(n+1)+b) start:=by
 have hstart:qC a c= start:=by rw [hc,qAi]
 have hend:qC (a+(n+1)) start= qC (n+1) c:=by
  rw [qCs,← hc]
 have hright:qN D L (a+(n+1)+b) start=
   qJ D L b (qC (n+1) c)*qN D L (a+(n+1)) start:=by
  simpa only [Nat.add_assoc,hend] using qBb D L hD hL (a+n) b start
 calc
  _= qJ D L b (qC (n+1) c)*
    (qJ D L a c*qN D L (n+1) c):=by ring
  _= qJ D L b (qC (n+1) c)*qN D L (a+(n+1)) start:=by
   rw [qEF,hstart]
  _=_:=hright.symm
end Wi
namespace Wi
open Finset W8 WI WZ
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qAf (D L:ℝ) (hD:0≤ D) (hL:0≤ L) (n:ℕ) (b:Bool):
  0≤ qJ D L n b:=by
 have hs:∀ b,0≤ qI D L b:=by intro b; cases b<;> assumption
 induction n generalizing b with
 | zero=> norm_num [qJ]
 | succ n ih=> exact xt5 (hs b) (ih (!b))
noncomputable abbrev qDQ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x)) (c d:Bool):
  (∑ x∈ univ.filter (fun x=> qA x= c),(degree H.Adj x:ℝ))=
   ∑ x∈ univ.filter (fun x=> qA x= d),(degree H.Adj x:ℝ):=by
 cases c<;> cases d
 ·
  rfl
 ·
  exact WV.qAj H qA hcolor false
 ·
  exact WV.qAj H qA hcolor true
 ·
  rfl
noncomputable abbrev qBH (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (start c:Bool) (hc:c= qC a start)
  (F:xz5 (Fin (a+(n+1)+b+1)→ V))
  (B:xz5 (Fin (n+2)→ V))
  (hB:∀ f∈ F,Wh.qt a (n+1) b f∈ B)
  (hchain:∀ p∈ B,(List.ofFn p).IsChain H.Adj)
  (hstart:∀ p∈ B,qA (p 0)= c)
  (ε:ℝ)
  (hsmall:(∑ p∈ B,qB H.Adj qA D L (n+1) p)≤ 
   ε*(∑ p∈ WH.qG H.Adj qA (n+1) c,
    qB H.Adj qA D L (n+1) p)):
  (∑ f∈ F,qB H.Adj qA D L (a+(n+1)+b) f)≤ 
   ε*(∑ f∈ WH.qG H.Adj qA (a+(n+1)+b) start,
    qB H.Adj qA D L (a+(n+1)+b) f):=by
 let C:=qJ D L a c*qJ D L b (qC (n+1) c)
 have hC:0≤ C:=xt5 (qAf D L hD.le hL.le a c)
  (qAf D L hD.le hL.le b _)
 have hcolors:∀ p∈ B,qA (p 0)= c∧
   qA (p (Fin.last (n+1)))= qC (n+1) c:=by
  intro p hp
  refine ⟨hstart p hp,?_⟩
  have hh:=qAO H.Adj qA hcolor (n+1) p (hchain p hp)
  rw [hstart p hp] at hh
  exact hh
 have hcomp:=Wh.qGd H.Adj
  (by intro x y h; exact H.adj_symm h) qA hcolor hdeg D L hD hL a n b F B c
  (qC (n+1) c) hB hcolors
 have hnorm:C*(∑ p∈ WH.qG H.Adj qA (n+1) c,
    qB H.Adj qA D L (n+1) p)=
   ∑ f∈ WH.qG H.Adj qA (a+(n+1)+b) start,
    qB H.Adj qA D L (a+(n+1)+b) f:=by
  rw [WV.qu H.Adj qA hcolor hdeg D L hD hL,
   WV.qu H.Adj qA hcolor hdeg D L hD hL,
   qDQ H qA hcolor c start]
  change (qJ D L a c*qJ D L b (qC (n+1) c))*
   (qN D L (n+1) c*_)=_
  rw [← mul_assoc,qFG D L (ne_of_gt hD) (ne_of_gt hL) a n b start c hc]
 calc
  _≤ C*(∑ p∈ B,qB H.Adj qA D L (n+1) p):=hcomp
  _≤ C*(ε*(∑ p∈ WH.qG H.Adj qA (n+1) c,
    qB H.Adj qA D L (n+1) p)):=xt1 hsmall hC
  _= ε*(C*(∑ p∈ WH.qG H.Adj qA (n+1) c,
    qB H.Adj qA D L (n+1) p)):=by ring
  _=_:=by rw [hnorm]
end Wi
namespace Wj
open Wh
variable {V:Type*} [xz4 V] [xz1 V]
def qBt (a ℓ b:ℕ) (p:Fin (ℓ+1)→ V) (u:Fin a→ V) (v:Fin b→ V):
  Fin (a+ℓ+b+1)→ V:=fun i=>
 if hi:i.val< a then u ⟨a - 1 - i.val,by omega⟩
 else if hm:i.val≤ a+ℓ then p ⟨i.val - a,by omega⟩
 else v ⟨i.val - (a+ℓ+1),by have hh:=i.isLt; omega⟩
noncomputable abbrev qFO (a ℓ b:ℕ) (p:Fin (ℓ+1)→ V) (u:Fin a→ V) (v:Fin b→ V):
  qBA a ℓ b (qBt a ℓ b p u v)= u:=by
 funext i
 have hi:=i.isLt
 have hleft:a - 1 - i.val< a:=by omega
 simp only [qBA,qBt,dif_pos hleft]
 apply congrArg u
 apply Fin.ext
 simp only
 omega
noncomputable abbrev qDw (a ℓ b:ℕ) (p:Fin (ℓ+1)→ V) (u:Fin a→ V) (v:Fin b→ V):
  qt a ℓ b (qBt a ℓ b p u v)= p:=by
 funext i
 have hi:=i.isLt
 have hnot:¬ a+i.val< a:=by omega
 have hmid:a+i.val≤ a+ℓ:=by omega
 simp only [qt,WD.qM,qBt,dif_neg hnot,dif_pos hmid]
 apply congrArg p
 apply Fin.ext
 simp only
 omega
noncomputable abbrev qEe (a ℓ b:ℕ) (p:Fin (ℓ+1)→ V) (u:Fin a→ V) (v:Fin b→ V):
  qAB a ℓ b (qBt a ℓ b p u v)= v:=by
 funext i
 have hi:=i.isLt
 have hnot:¬ a+ℓ+1+i.val< a:=by omega
 have hright:¬ a+ℓ+1+i.val≤ a+ℓ:=by omega
 simp only [qAB,qBt,dif_neg hnot,dif_neg hright]
 apply congrArg v
 apply Fin.ext
 simp only
 omega
noncomputable abbrev qDe (a ℓ b:ℕ) (p:Fin (ℓ+1)→ V) (u:Fin a→ V) (v:Fin b→ V):
  (qt a ℓ b (qBt a ℓ b p u v),
   qBA a ℓ b (qBt a ℓ b p u v),qAB a ℓ b (qBt a ℓ b p u v))=(p,u,v):=by
 rw [qDw,qFO,qEe]
def qHl (a ℓ b:ℕ):
  (Fin (a+ℓ+b+1)→ V) ≃ (Fin (ℓ+1)→ V) × (Fin a→ V) × (Fin b→ V) where
 toFun f:=(qt a ℓ b f,qBA a ℓ b f,qAB a ℓ b f)
 invFun p:=qBt a ℓ b p.1 p.2.1 p.2.2
 left_inv f:=by
  apply qCV a ℓ b
  exact qDe a ℓ b _ _ _
 right_inv p:=qDe a ℓ b _ _ _
end Wj
namespace Wk
open Finset W8 WI Wh Wj
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qKK (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (a n b:ℕ)
  (p:Fin (n+2)→ V) (u:Fin a→ V) (v:Fin b→ V):
  qB R qA D L (a+(n+1)+b) (qBt a (n+1) b p u v)=
   qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ)) (p 0) u*
   qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ)) (p (Fin.last (n+1))) v*
   qB R qA D L (n+1) p:=by
 simpa only [qDw,qFO,qEe] using
  qCr R hsym qA hdeg D L hD hL a n b (qBt a (n+1) b p u v)
noncomputable abbrev qED (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (a n b:ℕ)
  (p:Fin (n+2)→ V) (Obs:(Fin a→ V)→(Fin b→ V)→ ℝ):
  (∑ f:Fin (a+(n+1)+b+1)→ V,
   if qt a (n+1) b f= p then qB R qA D L (a+(n+1)+b) f*
    Obs (qBA a (n+1) b f) (qAB a (n+1) b f) else 0)=
   ∑ u:Fin a→ V,∑ v:Fin b→ V,
    qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ)) (p 0) u*
    qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ)) (p (Fin.last (n+1))) v*
    qB R qA D L (n+1) p*Obs u v:=by
 classical
 have heq:=((qHl (V:=V) a (n+1) b).symm.sum_comp
  (fun f=> if qt a (n+1) b f= p then qB R qA D L (a+(n+1)+b) f*
   Obs (qBA a (n+1) b f) (qAB a (n+1) b f) else 0)).symm
 rw [heq]
 change (∑ z:(Fin (n+2)→ V) × (Fin a→ V) × (Fin b→ V),
  if qt a (n+1) b (qBt a (n+1) b z.1 z.2.1 z.2.2)= p then
   qB R qA D L (a+(n+1)+b) (qBt a (n+1) b z.1 z.2.1 z.2.2)*
    Obs (qBA a (n+1) b (qBt a (n+1) b z.1 z.2.1 z.2.2))
     (qAB a (n+1) b (qBt a (n+1) b z.1 z.2.1 z.2.2)) else 0)=_
 simp only [qDw,qFO,qEe]
 rw [Fintype.sum_prod_type]
 simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true]
 rw [Fintype.sum_prod_type]
 simp_rw [qKK R hsym qA hdeg D L hD hL a n b]
noncomputable abbrev qJN (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (p:Fin (n+2)→ V):
  (∑ f∈(univ:xz5 (Fin (a+(n+1)+b+1)→ V)).filter
   (fun f=> qt a (n+1) b f= p),qB R qA D L (a+(n+1)+b) f)=
   qJ D L a (qA (p 0))*qJ D L b (qA (p (Fin.last (n+1))))*
    qB R qA D L (n+1) p:=by
 classical
 calc
  _=∑ u:Fin a→ V,∑ v:Fin b→ V,
    qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ)) (p 0) u*
    qQ R (fun x=> qI D L (qA x) / (degree R x:ℝ)) (p (Fin.last (n+1))) v*
    qB R qA D L (n+1) p:=by
   simpa only [Finset.sum_filter,mul_one] using
    qED R hsym qA hdeg D L hD hL a n b p (fun _ _=> 1)
  _=_:=by
   simp_rw [← Finset.sum_mul,← Finset.mul_sum]
   rw [qAP R hsym qA hcolor hdeg D L]
   rw [← Finset.sum_mul]
   rw [qAP R hsym qA hcolor hdeg D L]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qHE (R:V→ V→ Prop) [xz2 R] (hsym:Symmetric R)
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (p:Fin (n+2)→ V) (S:xz5 V) (η δ:ℕ)
  (hS:S.card≤ η) (hδ:0< δ) (hd:δ≤ degree R (p (Fin.last (n+1)))):
  (∑ f∈(univ:xz5 (Fin (a+(n+1)+(b+1)+1)→ V)).filter
   (fun f=> qt a (n+1) (b+1) f= p∧ qAB a (n+1) (b+1) f 0∈ S),
    qB R qA D L (a+(n+1)+(b+1)) f)≤ 
   ((η:ℝ) / δ)*(∑ f∈(univ:xz5 (Fin (a+(n+1)+(b+1)+1)→ V)).filter
    (fun f=> qt a (n+1) (b+1) f= p),
     qB R qA D L (a+(n+1)+(b+1)) f):=by
 classical
 let q:V→ ℝ:=fun x=> qI D L (qA x) / (degree R x:ℝ)
 let C:ℝ:=qJ D L a (qA (p 0))*qB R qA D L (n+1) p
 have hC:0≤ C:=xt5
  (Wi.qAf D L hD.le hL.le a _)
  (qP R qA D L hD hL (n+1) (p 0) (Fin.tail p))
 have hcompare:=Wc.qHF R hsym qA hcolor hdeg D L hD hL
  b (p (Fin.last (n+1))) S η δ hS hδ hd
 have hfactor:(∑ f∈(univ:xz5 (Fin (a+(n+1)+(b+1)+1)→ V)).filter
   (fun f=> qt a (n+1) (b+1) f= p∧ qAB a (n+1) (b+1) f 0∈ S),
    qB R qA D L (a+(n+1)+(b+1)) f)=
   C*(∑ v∈(univ:xz5 (Fin (b+1)→ V)).filter (fun v=> v 0∈ S),
    qQ R q (p (Fin.last (n+1))) v):=by
  rw [Finset.sum_filter]
  have hmask (f:Fin (a+(n+1)+(b+1)+1)→ V):
    (if qt a (n+1) (b+1) f= p∧ qAB a (n+1) (b+1) f 0∈ S then
     qB R qA D L (a+(n+1)+(b+1)) f else 0)=
    if qt a (n+1) (b+1) f= p then
     qB R qA D L (a+(n+1)+(b+1)) f*
      (if qAB a (n+1) (b+1) f 0∈ S then 1 else 0) else 0:=by
   split_ifs<;> simp_all
  simp_rw [hmask]
  rw [qED R hsym qA hdeg D L hD hL a n (b+1) p
   (fun _ v=> if v 0∈ S then (1:ℝ) else 0)]
  change (∑ u:Fin a→ V,∑ v:Fin (b+1)→ V,
   qQ R q (p 0) u*qQ R q (p (Fin.last (n+1))) v*
    qB R qA D L (n+1) p*(if v 0∈ S then 1 else 0))=_
  have hinner (u:Fin a→ V):
    (∑ v:Fin (b+1)→ V,qQ R q (p 0) u*qQ R q (p (Fin.last (n+1))) v*
     qB R qA D L (n+1) p*(if v 0∈ S then 1 else 0))=
    qQ R q (p 0) u*
     (∑ v∈(univ:xz5 (Fin (b+1)→ V)).filter (fun v=> v 0∈ S),
      qQ R q (p (Fin.last (n+1))) v)*qB R qA D L (n+1) p:=by
   rw [Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
   apply xt3 rfl
   intro v hv
   by_cases h:v 0∈ S<;> simp [h]<;> ring
  simp_rw [hinner]
  rw [← Finset.sum_mul,← Finset.sum_mul,qAP R hsym qA hcolor hdeg D L]
  dsimp only [C]
  ring
 rw [hfactor,qJN R hsym qA hcolor hdeg D L hD hL a n (b+1) p]
 have hh:=xt1 hcompare hC
 rw [qAP R hsym qA hcolor hdeg D L] at hh
 simpa only [C,q,mul_assoc,mul_left_comm,mul_comm] using hh
end Wk
namespace Wl
open Finset W8 WD WZ Wh
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qDa (R:V→ V→ Prop) (qA:V→ Bool)
  (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (a n b:ℕ) (f:Fin (a+(n+1)+b+1)→ V)
  (hchain:(List.ofFn f).IsChain R):
  qA (qt a (n+1) b f 0)= qC a (qA (f 0)):=by
 have hh:=qDP R qA hcolor (a+(n+1)+b) f hchain ⟨a,by omega⟩
 have hidx:qt a (n+1) b f 0= f ⟨a,by omega⟩:=by
  apply congrArg f
  apply Fin.ext
  simp [qt,qM]
 rw [hidx]
 exact hh
noncomputable abbrev qIw (R:V→ V→ Prop) (qA:V→ Bool)
  (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (a n b:ℕ) (f:Fin (a+(n+1)+b+1)→ V)
  (hchain:(List.ofFn f).IsChain R) (start:Bool):
  qA (f 0)= start↔ qA (qt a (n+1) b f 0)= qC a start:=by
 rw [qDa R qA hcolor a n b f hchain]
 constructor
 ·
  intro h
  rw [h]
 ·
  intro h
  have hh:=congrArg (qC a) h
  simpa only [Wi.qAi] using hh
noncomputable abbrev qEC (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (p:Fin (n+2)→ V) (start:Bool)
  (hp:qA (p 0)= qC a start)
  (Extra:(Fin (a+(n+1)+b+1)→ V)→ Prop) [DecidablePred Extra]:
  (∑ f∈(WH.qG R qA (a+(n+1)+b) start).filter
   (fun f=> qt a (n+1) b f= p∧ Extra f),
    qB R qA D L (a+(n+1)+b) f)=
   ∑ f∈(univ:xz5 (Fin (a+(n+1)+b+1)→ V)).filter
    (fun f=> qt a (n+1) b f= p∧ Extra f),
     qB R qA D L (a+(n+1)+b) f:=by
 classical
 unfold WH.qG
 simp only [Finset.filter_filter,Finset.sum_filter]
 apply xt3 rfl
 intro f hf
 by_cases hc:(List.ofFn f).IsChain R
 ·
  have hstart:qt a (n+1) b f= p→ qA (f 0)= start:=by
   intro hm
   apply (qIw R qA hcolor a n b f hc start).mpr
   rw [hm]
   exact hp
  by_cases hm:qt a (n+1) b f= p
  ·
   simp only [hc,hstart hm,hm,true_and]
  ·
   simp only [hm,false_and,and_false,if_false]
 ·
  have hz:=WV.qBT R qA hdeg D L hD hL
   (a+(n+1)+b) f hc
  simp only [hz,ite_self]
end Wl
namespace Wm
open Finset W8 Wh Wl
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qDz (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (δ η:ℕ) (hδ:0< δ) (hmin:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (a n b:ℕ) (start:Bool) (p:Fin (n+2)→ V)
  (G:xz5 (Fin (a+(n+1)+(b+1)+1)→ V)) (hG:G.Nonempty)
  (hsub:G⊆(WH.qG H.Adj qA (a+(n+1)+(b+1)) start).filter
   (fun f=> qt a (n+1) (b+1) f= p))
  (hsmall:(G.image (fun f=> qAB a (n+1) (b+1) f 0)).card≤ η):
  (∑ f∈ G,qB H.Adj qA D L (a+(n+1)+(b+1)) f)≤ 
   ((η:ℝ) / δ)*(∑ f∈
    (WH.qG H.Adj qA (a+(n+1)+(b+1)) start).filter
     (fun f=> qt a (n+1) (b+1) f= p),
      qB H.Adj qA D L (a+(n+1)+(b+1)) f):=by
 classical
 let S:=G.image (fun f=> qAB a (n+1) (b+1) f 0)
 have hdeg:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hmin v)
 have hp:qA (p 0)= WZ.qC a start:=by
  obtain ⟨f,hf⟩:=hG
  have hfu:=(mem_filter.mp (hsub hf)).1
  have hmid:=(mem_filter.mp (hsub hf)).2
  have hc:=(mem_filter.mp hfu).2.1
  have hs:=(mem_filter.mp hfu).2.2
  have hh:=qDa H.Adj qA hcolor a n (b+1) f hc
  rw [hmid,hs] at hh
  exact hh
 have hcolored:=qEC H.Adj qA hcolor hdeg D L hD hL a n (b+1) p start hp
  (fun f=> qAB a (n+1) (b+1) f 0∈ S)
 have hfull:=qEC H.Adj qA hcolor hdeg D L hD hL a n (b+1) p start hp
  (fun _=> True)
 simp only [and_true] at hfull
 calc
  _≤ ∑ f∈(WH.qG H.Adj qA (a+(n+1)+(b+1)) start).filter
    (fun f=> qt a (n+1) (b+1) f= p∧ qAB a (n+1) (b+1) f 0∈ S),
     qB H.Adj qA D L (a+(n+1)+(b+1)) f:=by
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·
    intro f hf
    refine mem_filter.mpr ⟨(mem_filter.mp (hsub hf)).1,
     (mem_filter.mp (hsub hf)).2,?_⟩
    exact mem_image.mpr ⟨f,hf,rfl⟩
   ·
    intro f hf hnot
    exact qP H.Adj qA D L hD hL (a+(n+1)+(b+1)) (f 0) (Fin.tail f)
  _=_:=hcolored
  _≤ ((η:ℝ) / δ)*(∑ f∈
    (univ:xz5 (Fin (a+(n+1)+(b+1)+1)→ V)).filter
     (fun f=> qt a (n+1) (b+1) f= p),
      qB H.Adj qA D L (a+(n+1)+(b+1)) f):=
   Wk.qHE H.Adj (by intro x y h; exact H.adj_symm h)
    qA hcolor hdeg D L hD hL a n b p S η δ hsmall hδ (hmin _)
  _=_:=by rw [← hfull]
end Wm
namespace Wn
open Finset
variable {A I:Type*} [xz4 A] [xz1 A] [xz4 I] [xz1 I]
noncomputable abbrev qDk (w:A→ ℝ) (hw:∀ a,0≤ w a) (F:xz5 A)
  (C:I→ xz5 A) (B:ℝ) (hC:∀ i,(∑ a∈ C i,w a)≤ B)
  (hcover:∀ a∈ F,∃ i,a∈ C i):
  (∑ a∈ F,w a)≤ (Fintype.card I:ℝ)*B:=by
 let qO:=fun a=> (univ:xz5 I).filter (fun i=> a∈ C i)
 have hload (i:I):W3.load qO w univ i≤ B:=by
  have hset:(univ:xz5 A).filter (fun a=> i∈ qO a)= C i:=by
   ext a
   simp only [qO,mem_filter,mem_univ,true_and]
  unfold W3.load
  rw [hset]
  exact hC i
 have hc:∀ a∈ F,(qO a ∩ (univ:xz5 I)).Nonempty:=by
  intro a ha
  obtain ⟨i,hi⟩:=hcover a ha
  exact ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,mem_univ _⟩⟩
 simpa only [W3.mass,card_univ] using
  W3.qBD qO w hw univ F (subset_univ _) univ hc B hload
end Wn
namespace Wo
open Finset W8 WD WS
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qCl (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L) (η n:ℕ)
  (F:xz5 (Fin (n+1)→ V)) (hF:F⊆ qs R qA D L η n)
  (X:xz5 V) (hX:∀ f∈ F,f 0∈ X∧ f (Fin.last n)∈ X):
  (∑ f∈ F,qB R qA D L n f)≤ (X.card:ℝ)^2*qK η n:=by
 classical
 let key:=fun f:Fin (n+1)→ V=> (f 0,f (Fin.last n))
 let w:=qB R qA D L n
 have hbound:∀ b∈ F.image key,
   W0.mass w (W0.qb key F b)≤ qK η n:=by
  intro b hb
  obtain ⟨p,hp,hpb⟩:=mem_image.mp hb
  have hsub:W0.qb key F b⊆
    (qs R qA D L η n).filter
     (fun f=> f 0= p 0∧ f (Fin.last n)= p (Fin.last n)):=by
   intro f hf
   have heq:=(mem_filter.mp hf).2
   have hpkey:key f= key p:=heq.trans hpb.symm
   exact mem_filter.mpr ⟨hF (mem_filter.mp hf).1,
    congrArg Prod.fst hpkey,congrArg Prod.snd hpkey⟩
  calc
   _≤ qAz R qA D L η n (p 0) (p (Fin.last n)):=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
     (fun f hf hnot=> qP R qA D L hD hL n (f 0) (Fin.tail f))
   _≤ qK η n:=qEi R qA D L hD hL η n _ _
 have hh:=W7.qDZ key w F (qK η n) hbound
 have hkey:F.image key⊆ X ×ˢ X:=by
  intro b hb
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hb
  exact mem_product.mpr (hX f hf)
 have hcard:(F.image key).card≤ X.card^2:=by
  calc
   _≤ (X ×ˢ X).card:=card_le_card hkey
   _=_:=by rw [card_product]; ring
 calc
  _≤ ((F.image key).card:ℝ)*qK η n:=hh
  _≤ ((X.card^2:ℕ):ℝ)*qK η n:=
   xt2 (by exact_mod_cast hcard) (WN.qh η n)
  _=_:=by norm_cast
noncomputable abbrev qEO:Function.Injective (fun f:Fin 2→ V=> (f 0,f (Fin.last 1))):=by
 intro f g h
 have hzero:=congrArg Prod.fst h
 have hlast:=congrArg Prod.snd h
 funext i
 refine Fin.cases hzero (fun j=> ?_) i
 have hj:j=0:=Subsingleton.elim _ _
 subst j
 exact hlast
noncomputable abbrev qCv (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree R v:ℝ))
  (η:ℕ) (hη:1< η):qg R qA D L η 1=∅:=by
 classical
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro p hp
 have hpgood:=(mem_filter.mp hp).1
 have hmass:=(mem_filter.mp hp).2
 have hset:(qE R qA D L η 1).filter
   (fun f=> f 0= p 0∧ f (Fin.last 1)= p (Fin.last 1))={p}:=by
  ext f
  constructor
  ·
   intro hf
   have hh:=(mem_filter.mp hf).2
   have heq:f= p:=qEO (Prod.ext hh.1 hh.2)
   exact mem_singleton.mpr heq
  ·
   intro hf
   have heq:=mem_singleton.mp hf
   subst f
   exact mem_filter.mpr ⟨hpgood,rfl,rfl⟩
 unfold qS at hmass
 rw [hset,sum_singleton] at hmass
 have hw:=qGL R qA hdeg D L hD hL hmin 0 (p 0) (Fin.tail p)
 have hηR:(1:ℝ)< η:=by exact_mod_cast hη
 norm_num [qK] at hmass
 change qB R qA D L 1 p≤ 1 at hw
 linarith
end Wo
namespace Wp
open WC
def qMH {n m:ℕ} (h:n≤ m):Fin n ↪ Fin m:=
 ⟨fun i=> ⟨i.val,lt_of_lt_of_le i.isLt h⟩,fun i j hij=> Fin.ext (congrArg (fun x:Fin m=> x.val) hij)⟩
noncomputable abbrev qMC {B E U V:Type} (G:xz6 U) (H:xz6 V)
  (inc:U ↪ V) (hadj:∀ x y,G.Adj x y→ H.Adj (inc x) (inc y))
  (ends:E→ B × B) (length copies:ℕ)
  (h:qL G ends length copies):qL H ends length copies:=by
 obtain ⟨f,hf⟩:=h
 refine ⟨f.trans inc,?_⟩
 intro e i
 have hc:=List.isChain_map_of_isChain inc hadj (hf e i)
 change (inc (f (Sum.inl (ends e).1))::
  (List.ofFn (fun j:Fin (length - 1)=> inc (f (Sum.inr (e,i,j))))++
   [inc (f (Sum.inl (ends e).2))])).IsChain H.Adj
 simp only [List.map_cons,List.map_append,List.map_ofFn,List.map_nil] at hc
 exact hc
end Wp
namespace Wq
noncomputable abbrev qIX (m n a b:ℝ) (hm:0≤ m) (hn:0≤ n)
  (d A B:ℕ) (ha:a*(d:ℝ)= A) (hb:b*(d:ℝ)= B):
  (m^a*n^b)^d= m^A*n^B:=by
 rw [mul_pow,← Real.rpow_mul_natCast hm a d,← Real.rpow_mul_natCast hn b d,
  ha,hb,Real.rpow_natCast,Real.rpow_natCast]
noncomputable abbrev qEJ (m n:ℝ) (hm:0≤ m) (hn:0≤ n) (k:ℕ) (hk:0< k):
  (m^((1 / 2:ℝ)+1 / (2*(k:ℝ)))*n^(1 / 2:ℝ))^(2*k)=
   m^(k+1)*n^k:=by
 have hkR:(k:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt hk
 apply qIX m n _ _ hm hn (2*k) (k+1) k
 ·
  push_cast
  field_simp [hkR]<;> ring
 ·
  push_cast
  ring
noncomputable abbrev qGl (m n:ℝ) (hm:0≤ m) (hn:0≤ n)
  (k s:ℕ) (hk:0< k) (hs:0< s):
  (m^((1 / 2:ℝ)+1 / (2*(k:ℝ)) - 1 / (2*(k:ℝ)*(s:ℝ)))*
   n^(1 / 2:ℝ))^(2*k*s)= m^(k*s+s - 1)*n^(k*s):=by
 have hkR:(k:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt hk
 have hsR:(s:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt hs
 have hsub:1≤ k*s+s:=by omega
 apply qIX m n _ _ hm hn (2*k*s) (k*s+s - 1) (k*s)
 ·
  rw [Nat.cast_sub hsub]
  push_cast
  field_simp [hkR,hsR]<;> ring
 ·
  push_cast
  ring
end Wq
namespace Wr
open Finset W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qc (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (s:ℕ) (n:Fin s→ ℕ)
  (x:V) (f:∀ i:Fin s,Fin (n i+1)→ V):ℝ:=
 (qI D L (qA x) / (degree R x:ℝ))^(s - 1)*
  ∏ i,qR R qA D L x (f i)
noncomputable abbrev qDC (u d:ℝ) (hd:d ≠ 0) (s:ℕ) (hs:0< s):
  (u / d)^(s - 1)*d^s= d*u^(s - 1):=by
 cases s with
 | zero=> omega
 | succ s=>
  simp only [Nat.add_sub_cancel,div_pow,pow_succ]
  field_simp [hd]<;> ring
noncomputable abbrev qj (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (s:ℕ) (n:Fin s→ ℕ) (x:V) (f:∀ i:Fin s,Fin (n i+1)→ V):
  0≤ qc R qA D L s n x f:=by
 unfold qc
 apply xt5
 ·
  exact pow_nonneg (div_nonneg (qf D L hD hL _).le (xt0 _)) _
 ·
  exact Finset.prod_nonneg (fun i hi=> qP R qA D L hD hL (n i+1) x (f i))
noncomputable abbrev qAc (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (s:ℕ) (hs:0< s)
  (n:Fin s→ ℕ) (x:V):
  (∑ f:∀ i:Fin s,Fin (n i+1)→ V,qc R qA D L s n x f)=
   (degree R x:ℝ)*(qI D L (qA x))^(s - 1)*
    ∏ i:Fin s,qN D L (n i+1) (qA x):=by
 unfold qc
 rw [← Finset.mul_sum,← Fintype.prod_sum]
 simp_rw [W8.qAc R qA hcolor hdeg D L]
 rw [Finset.prod_mul_distrib]
 simp only [Finset.prod_const,card_univ,Fintype.card_fin]
 have hd:(degree R x:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt (hdeg x)
 rw [← mul_assoc,qDC _ _ hd s hs]
end Wr
namespace Ws
open Finset W8
variable {V:Type*} [xz4 V] [xz1 V]
abbrev qH (s:ℕ) (n:Fin s→ ℕ):=Unit ⊕ (Σ i:Fin s,Fin (n i+1))
def center (s:ℕ) (n:Fin s→ ℕ):qH s n:=Sum.inl ()
def leaf (s:ℕ) (n:Fin s→ ℕ) (i:Fin s):qH s n:=Sum.inr ⟨i,Fin.last (n i)⟩
def qMJ (s:ℕ) (n:Fin s→ ℕ) (f:qH s n→ V):∀ i:Fin s,Fin (n i+1)→ V:=
 fun i j=> f (Sum.inr ⟨i,j⟩)
def qCP (s:ℕ) (n:Fin s→ ℕ):
  (qH s n→ V) ≃ V × (∀ i:Fin s,Fin (n i+1)→ V) where
 toFun f:=(f (center s n),qMJ s n f)
 invFun p v:=match v with
  | .inl _=> p.1
  | .inr ⟨i,j⟩=> p.2 i j
 left_inv f:=by
  funext v
  cases v with
  | inl u=> cases u; rfl
  | inr ij=> rfl
 right_inv p:=by
  apply Prod.ext
  ·
   rfl
  ·
   funext i j
   rfl
noncomputable def qT (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (s:ℕ) (n:Fin s→ ℕ) (f:qH s n→ V):ℝ:=
 Wr.qc R qA D L s n (f (center s n)) (qMJ s n f)
noncomputable def qd (s:ℕ) (n:Fin s→ ℕ) (qA:V→ Bool) (b:Bool):
  xz5 (qH s n→ V):=by
 classical
 exact univ.filter (fun f=> qA (f (center s n))= b)
noncomputable abbrev qAy (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (s:ℕ) (hs:0< s)
  (n:Fin s→ ℕ) (b:Bool):
  (∑ f∈ qd s n qA b,qT R qA D L s n f)=
   (qI D L b)^(s - 1)*(∏ i:Fin s,qN D L (n i+1) b)*
    ∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ):=by
 classical
 unfold qd
 rw [Finset.sum_filter]
 have heq:=((qCP (V:=V) s n).symm.sum_comp
  (fun f=> if qA (f (center s n))= b then qT R qA D L s n f else 0)).symm
 rw [heq]
 change (∑ p:V × (∀ i:Fin s,Fin (n i+1)→ V),
  if qA p.1= b then Wr.qc R qA D L s n p.1 p.2 else 0)=_
 rw [Fintype.sum_prod_type]
 simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
 rw [← Finset.sum_filter]
 calc
  _=∑ x∈ univ.filter (fun x=> qA x= b),
    (degree R x:ℝ)*(qI D L b)^(s - 1)*(∏ i:Fin s,qN D L (n i+1) b):=by
   apply xt3 rfl
   intro x hx
   rw [Wr.qAc R qA hcolor hdeg D L s hs n x,
    (mem_filter.mp hx).2]
  _=_:=by
   simp only [mul_assoc,← Finset.sum_mul]
   ring
end Ws
namespace Wt
open Finset W8 Ws
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qIi (D L:ℝ) (k s:ℕ) (hk:0< k) (hs:0< s):
  D^(s - 1)*(L*(D*L)^(k - 1))^s= D^(k*s - 1)*L^(k*s):=by
 have hks:s≤ k*s:=by
  have hh:=Nat.mul_le_mul_right s (Nat.succ_le_iff.mpr hk)
  simpa only [Nat.one_mul] using hh
 have hmul:(k - 1)*s= k*s - s:=by rw [Nat.sub_mul,Nat.one_mul]
 have hDexp:(s - 1)+(k - 1)*s= k*s - 1:=by rw [hmul]; omega
 have hLexp:s+(k - 1)*s= k*s:=by rw [hmul]; omega
 calc
  _= D^(s - 1)*(L^s*(D^((k - 1)*s)*L^((k - 1)*s))):=by
   rw [mul_pow,← pow_mul,mul_pow]
  _= D^((s - 1)+(k - 1)*s)*L^(s+(k - 1)*s):=by
   rw [pow_add,pow_add]
   ring
  _=_:=by rw [hDexp,hLexp]
noncomputable abbrev qAy (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0)
  (k s:ℕ) (hk:0< k) (hs:0< s):
  (∑ f∈ Ws.qd s (fun _:Fin s=> 2*k - 1) qA true,
   qT R qA D L s (fun _:Fin s=> 2*k - 1) f)=
   (∑ x∈ univ.filter (fun x=> qA x= true),(degree R x:ℝ))*D^(k*s - 1)*L^(k*s):=by
 rw [Ws.qAy R qA hcolor hdeg D L s hs]
 have hpred:(k - 1)+1= k:=Nat.sub_add_cancel (Nat.succ_le_iff.mpr hk)
 have hleg:(2*k - 1)+1=2*k:=Nat.sub_add_cancel (by omega)
 have hf:qN D L (2*k) true= L*(D*L)^(k - 1):=by
  have hh:=qFK D L hD hL (k - 1) true
  rw [hpred] at hh
  simpa only [qI,Bool.not_true,Bool.false_eq_true,if_false] using hh
 simp only [hleg,hf,qI,if_true,Finset.prod_const,card_univ,Fintype.card_fin]
 rw [qIi D L k s hk hs]
 ring
end Wt
namespace Wu
open Finset W8 WD WH
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBG (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (k s t copies δ η:ℕ) (hk:0< k) (hδ:0< δ) (hminδ:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (q:ℝ) (hq:0< q)
  (hη:(Fintype.card (Fin s ⊕ Fin t)+
   Fintype.card ((Fin s × Fin t) × Fin copies)*(2*k - 1)+1)+4*k+30≤ η)
  (hlarge:∀ v,4*q*s≤ (degree H.Adj v:ℝ))
  (hbase:∀ u:ℕ,0< u→ u≤ 2*k→∀ v,
   q*((2*q)*((t:ℝ)*qK η u)*(4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L u (qA v))
  (hbudget:∀ N:ℕ,N≤ 2*k+1→
   2*(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*((η:ℝ) / δ)≤ 1 / q)
  (hfree:¬ WC.qL H (@WQ.qr s t) (2*k) copies):
  ∀ j:ℕ,0< j→ j≤ 2*k→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,
    qB H.Adj qA D L j f)≤ 
    2*(∑ f∈ qG H.Adj qA j b,qB H.Adj qA D L j f) / q:=by
 classical
 intro j hj hjk b
 have hdeg:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hminδ v)
 let B:=Fintype.card (Fin s ⊕ Fin t)+
  Fintype.card ((Fin s × Fin t) × Fin copies)*(2*k - 1)+1
 cases j with
 | zero=> omega
 | succ j=>
  cases j with
  | zero=>
   have hη1:1< η:=by omega
   have he:=Wo.qCv H.Adj qA hdeg D L hD hL hmin η hη1
   have hnonneg:0≤ ∑ f∈ qG H.Adj qA 1 b,qB H.Adj qA D L 1 f:=
    xt4 (fun f hf=> qP H.Adj qA D L hD hL 1 (f 0) (Fin.tail f))
   simpa only [WO.qX,he,Finset.filter_empty,sum_empty] using
    div_nonneg (xt5 (by norm_num:(0:ℝ)≤ 2) hnonneg) hq.le
  | succ j=>
   by_cases heven:(j+2) % 2=0
   ·
    let stretch:=(2*k - (j+2)) / 2
    have hlen:(j+2)+2*stretch=2*k:=by dsimp only [stretch]; omega
    have hidx:j+1+2*stretch=2*k - 1:=by omega
    have hfree':¬ WC.qL H (@WQ.qr s t)
      ((j+1+2*stretch)+1) copies:=by
     have hh:(j+1+2*stretch)+1=2*k:=by omega
     simpa only [hh] using hfree
    apply WX.qBG H qA hcolor δ η hδ hminδ D L hD hL hmin
     j s t copies stretch b q hq (by omega) _ hlarge (hbase (j+1) (by omega) (by omega))
     (hbudget (j+3) (by omega)) hfree'
    rw [hidx]
    change B+2*((j+2)+2*stretch)+10≤ η
    change B+4*k+30≤ η at hη
    omega
   ·
    cases j with
    | zero=> simp at heven
    | succ j=>
     let stretch:=(2*k - (j+4)) / 2
     have hlen:(j+4)+2*stretch=2*k:=by dsimp only [stretch]; omega
     have hidx:j+3+2*stretch=2*k - 1:=by omega
     have hfree':¬ WC.qL H (@WQ.qr s t)
       ((j+3+2*stretch)+1) copies:=by
      have hh:(j+3+2*stretch)+1=2*k:=by omega
      simpa only [hh] using hfree
     apply Wa.qBG H qA hcolor δ η hδ hminδ D L hD hL hmin
      j s t copies stretch b q hq (by omega) _ hlarge (hbase (j+1) (by omega) (by omega))
      (hbudget (j+4) (by omega)) hfree'
     rw [hidx]
     change B+2*((j+4)+2*stretch)+20≤ η
     change B+4*k+30≤ η at hη
     omega
end Wu
namespace Wv
open Finset W8 WD
noncomputable abbrev qJq (η n m:ℕ) (hη:1≤ η) (hnm:n≤ m):
  qK η n≤ qK η m:=by
 unfold qK
 exact pow_le_pow_right₀ (by exact_mod_cast hη) (Nat.mul_self_le_mul_self hnm)
noncomputable abbrev qIn (N M:ℕ) (hNM:N≤ M):
  Fintype.card (xz5 (Fin N) × Fin N)≤ 2^M*M:=by
 simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
 exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hNM) hNM
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBJ (k s t η:ℕ) (hη:1≤ η) (q:ℝ) (hq:0< q):
  ∃ δ:ℕ,0< δ∧
   (4*q*s≤ (δ:ℝ))∧
   (2*((2*k:ℕ):ℝ)*((2*k:ℕ):ℝ)≤ (δ:ℝ))∧
   (∀ u:ℕ,0< u→ u≤ 2*k→∀ D L:ℝ,(δ:ℝ)≤ D→(δ:ℝ)≤ L→∀ c:Bool,
    q*((2*q)*((t:ℝ)*qK η u)*(4*q)^s*(s.factorial:ℝ))≤ 
     qI D L c*qN D L u c)∧
   (∀ N:ℕ,N≤ 2*k+1→
    2*(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*((η:ℝ) / δ)≤ 1 / q):=by
 let M:ℕ:=2^(2*k+1)*(2*k+1)
 let A:ℝ:=4*q*s
 let Rest:ℝ:=q*(2*q)*t*(4*q)^s*(s.factorial:ℝ)
 let K:ℝ:=Rest*qK η (2*k)
 let B:ℝ:=2*M*(η:ℝ)*q
 let I:ℝ:=2*((2*k:ℕ):ℝ)*((2*k:ℕ):ℝ)
 have hA:0≤ A:=by dsimp [A]; positivity
 have hRest:0≤ Rest:=by dsimp [Rest]; positivity
 have hK:0≤ K:=xt5 hRest (WN.qh η (2*k))
 have hB:0≤ B:=by dsimp [B]; positivity
 have hI:0≤ I:=by dsimp [I]; positivity
 obtain ⟨δ,hδR⟩:=exists_nat_gt (1+A+K+B+I)
 have hδ1:(1:ℝ)≤ δ:=by linarith
 have hδA:A≤ (δ:ℝ):=by linarith
 have hδK:K≤ (δ:ℝ):=by linarith
 have hδB:B≤ (δ:ℝ):=by linarith
 have hδI:I≤ (δ:ℝ):=by linarith
 have hδnat:0< δ:=by
  have hh:1≤ δ:=by exact_mod_cast hδ1
  omega
 have hδpos:(0:ℝ)< δ:=by exact_mod_cast hδnat
 refine ⟨δ,hδnat,hδA,hδI,?_,?_⟩
 ·
  intro u hu huk D L hD hL c
  have ht:=qJq η u (2*k) hη huk
  have hbase:(δ:ℝ)≤ qI D L c*qN D L u c:=by
   cases u with
   | zero=> omega
   | succ u=> exact WV.qKx D L δ hδ1 hD hL u c
  calc
   _= Rest*qK η u:=by dsimp [Rest]; ring
   _≤ Rest*qK η (2*k):=xt1 ht hRest
   _= K:=rfl
   _≤ (δ:ℝ):=hδK
   _≤ _:=hbase
 ·
  intro N hN
  have hcard:(Fintype.card (xz5 (Fin N) × Fin N):ℝ)≤ M:=by
   dsimp only [M]
   exact_mod_cast qIn N (2*k+1) hN
  have hcoef:0≤ 2*(η:ℝ)*q:=by positivity
  have hsmall:2*(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*(η:ℝ)*q≤ (δ:ℝ):=by
   calc
    _=(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*(2*(η:ℝ)*q):=by ring
    _≤ (M:ℝ)*(2*(η:ℝ)*q):=xt2 hcard hcoef
    _= B:=by dsimp [B]; ring
    _≤ (δ:ℝ):=hδB
  apply (le_div_iff₀ hq).mpr
  have hh:=(div_le_one hδpos).mpr hsmall
  convert hh using 1<;> ring
end Wv
namespace Ww
open Finset W8 WD WZ
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBc (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η n:ℕ) (hn:0< n) (start:Bool) (ε:ℝ) (hε:0≤ ε)
  (hsmall:∀ j:ℕ,0< j→ j≤ n→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,
    qB H.Adj qA D L j f)≤ 
   ε*(∑ f∈ WH.qG H.Adj qA j b,
    qB H.Adj qA D L j f)):
  let P:=qAI H.Adj qA n start
  let Lgt:=P.filter (fun f=> f∈ WS.qs H.Adj qA D L η n)
  (∑ f∈ P \ Lgt,qB H.Adj qA D L n f)≤ 
   (((n+1:ℕ):ℝ)^2)*ε*(∑ f∈ WH.qG H.Adj qA n start,
    qB H.Adj qA D L n f):=by
 classical
 let P:=qAI H.Adj qA n start
 let Lgt:=P.filter (fun f=> f∈ WS.qs H.Adj qA D L η n)
 let T:=∑ f∈ WH.qG H.Adj qA n start,qB H.Adj qA D L n f
 let I:=Fin (n+1) × Fin (n+1)
 let C:I→ xz5 (Fin (n+1)→ V):=fun i=>
  if h:0< i.1.val∧ i.2.val+i.1.val≤ n then
   P.filter (fun f=> qM f i.2.val i.1.val h.2∈
    WO.qX H.Adj qA D L η i.1.val (qC i.2.val start))
  else ∅
 have hT:0≤ T:=xt4 (fun f hf=>
  qP H.Adj qA D L hD hL n (f 0) (Fin.tail f))
 have hC:∀ i:I,(∑ f∈ C i,qB H.Adj qA D L n f)≤ ε*T:=by
  intro i
  dsimp only [C]
  split_ifs with hi
  ·
   rcases i with ⟨⟨ℓ,hℓ⟩,⟨a,ha⟩⟩
   change 0< ℓ∧ a+ℓ≤ n at hi
   cases ℓ with
   | zero=> omega
   | succ ℓ=>
    obtain ⟨b,hfull⟩:∃ b,n= a+(ℓ+1)+b:=⟨n - (a+(ℓ+1)),by omega⟩
    subst n
    apply Wi.qBH H qA hcolor hdeg D L hD hL
     a ℓ b start (qC a start) rfl
     (P.filter (fun f=> qM f a (ℓ+1) hi.2∈
      WO.qX H.Adj qA D L η (ℓ+1) (qC a start)))
     (WO.qX H.Adj qA D L η (ℓ+1) (qC a start))
    ·
     intro f hf
     exact (mem_filter.mp hf).2
    ·
     intro p hp
     have hg:=(mem_filter.mp (mem_filter.mp hp).1).1
     exact ((qa H.Adj qA D L η (ℓ+1) p).mp hg).2.1
    ·
     intro p hp
     exact (mem_filter.mp hp).2
    ·
     exact hsmall (ℓ+1) (by omega) (by omega) (qC a start)
  ·
   simpa only [sum_empty] using xt5 hε hT
 have hcover:∀ f∈ P \ Lgt,∃ i:I,f∈ C i:=by
  intro f hf
  have hfP:=(mem_sdiff.mp hf).1
  have hfL:=(mem_sdiff.mp hf).2
  have hp:=(mem_filter.mp hfP).2
  have hnot:¬ qAH H.Adj qA D L η n (qE H.Adj qA D L η n) f:=by
   intro hh
   apply hfL
   exact mem_filter.mpr ⟨hfP,mem_filter.mpr hh⟩
  obtain ⟨ℓ,a,hab,hℓ,hheavy⟩:=qBX H.Adj qA D L η n f hp.2.1 hp.2.2 hn hnot
  let i:I:=(⟨ℓ,by omega⟩,⟨a,by omega⟩)
  have hi:0< i.1.val∧ i.2.val+i.1.val≤ n:=⟨hℓ,hab⟩
  refine ⟨i,?_⟩
  dsimp only [C]
  rw [dif_pos hi]
  apply mem_filter.mpr
  refine ⟨hfP,mem_filter.mpr ⟨hheavy,?_⟩⟩
  have hc:=qDP H.Adj qA hcolor n f hp.2.2 ⟨a,by omega⟩
  rw [hp.1] at hc
  have hidx:qM f a ℓ hab 0= f ⟨a,by omega⟩:=by
   apply congrArg f
   apply Fin.ext
   simp [qM]
  change qA (qM f a ℓ hab 0)= qC a start
  rw [hidx]
  exact hc
 have hh:=Wn.qDk (qB H.Adj qA D L n)
  (fun f=> qP H.Adj qA D L hD hL n (f 0) (Fin.tail f)) (P \ Lgt) C (ε*T) hC hcover
 simpa only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two,mul_assoc] using hh
end Ww
namespace Wx
open Finset W8 WD
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qBZ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree H.Adj x:ℝ))
  (η n:ℕ) (hn:0< n) (start:Bool) (hlarge:2*(n:ℝ)*n≤ d)
  (ε:ℝ) (hε:0≤ ε) (herror:(((n+1:ℕ):ℝ)^2)*ε≤ 1 / 4)
  (hsmall:∀ j:ℕ,0< j→ j≤ n→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,
    qB H.Adj qA D L j f)≤ 
   ε*(∑ f∈ WH.qG H.Adj qA j b,
    qB H.Adj qA D L j f)):
  let P:=qAI H.Adj qA n start
  let Lgt:=P.filter (fun f=> f∈ WS.qs H.Adj qA D L η n)
  (∑ f∈ WH.qG H.Adj qA n start,qB H.Adj qA D L n f) / 4≤ 
   ∑ f∈ Lgt,qB H.Adj qA D L n f:=by
 classical
 let P:=qAI H.Adj qA n start
 let Lgt:=P.filter (fun f=> f∈ WS.qs H.Adj qA D L η n)
 let T:=∑ f∈ WH.qG H.Adj qA n start,qB H.Adj qA D L n f
 let w:=qB H.Adj qA D L n
 have hT:0≤ T:=xt4 (fun f hf=>
  qP H.Adj qA D L hD hL n (f 0) (Fin.tail f))
 have hbad:=Ww.qBc H qA hcolor hdeg D L hD hL η n hn start ε hε hsmall
 change (∑ f∈ P \ Lgt,w f)≤ (((n+1:ℕ):ℝ)^2)*ε*T at hbad
 have hbad':(∑ f∈ P \ Lgt,w f)≤ T / 4:=by
  have hh:=xt2 herror hT
  calc
   _≤ (((n+1:ℕ):ℝ)^2)*ε*T:=hbad
   _≤ (1 / 4:ℝ)*T:=hh
   _= T / 4:=by ring
 have hpath:=qDh H.Adj qA hcolor hdeg D L hD hL d hd hmin n start hlarge
 rw [← WV.qu H.Adj qA hcolor hdeg D L hD hL n start] at hpath
 have hsub:Lgt⊆ P:=filter_subset _ _
 have hsum:(∑ f∈ P \ Lgt,w f)+(∑ f∈ Lgt,w f)=∑ f∈ P,w f:=
  Finset.sum_sdiff hsub
 change T / 4≤ ∑ f∈ Lgt,w f
 change T / 2≤ ∑ f∈ P,w f at hpath
 linarith only [hbad',hpath,hsum]
noncomputable abbrev qEp (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree H.Adj x:ℝ))
  (η n:ℕ) (hn:0< n) (start:Bool) (hlarge:2*(n:ℝ)*n≤ d)
  (ε:ℝ) (hε:0≤ ε) (herror:(((n+1:ℕ):ℝ)^2)*ε≤ 1 / 4)
  (hsmall:∀ j:ℕ,0< j→ j≤ n→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,
    qB H.Adj qA D L j f)≤ 
   ε*(∑ f∈ WH.qG H.Adj qA j b,
    qB H.Adj qA D L j f))
  (X:xz5 V) (hX:∀ f∈ qAI H.Adj qA n start,f 0∈ X∧ f (Fin.last n)∈ X):
  (∑ f∈ WH.qG H.Adj qA n start,qB H.Adj qA D L n f)≤ 
   4*(X.card:ℝ)^2*qK η n:=by
 classical
 let P:=qAI H.Adj qA n start
 let Lgt:=P.filter (fun f=> f∈ WS.qs H.Adj qA D L η n)
 have hlower:=qBZ H qA hcolor hdeg D L hD hL d hd hmin η n hn start
  hlarge ε hε herror hsmall
 have hupper:=Wo.qCl H.Adj qA D L hD hL η n Lgt
  (fun f hf=> (mem_filter.mp hf).2) X (fun f hf=> hX f (mem_filter.mp hf).1)
 linarith only [hlower,hupper]
end Wx
namespace Wy
open Finset W8 WD
set_option maxHeartbeats 1800000 in
noncomputable abbrev qp (k s t copies:ℕ) (hk:0< k):
  ∃ η δ:ℕ,1< η∧0< δ∧
   ∀ (V:Type) [xz4 V] [xz1 V] (H:xz6 V) [xz2 H.Adj],
   ∀ (qA:V→ Bool),
   (∀ x y,H.Adj x y→ qA y=!(qA x))→
   ∀ D L:ℝ,(δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))→
   ¬ WC.qL H (@WQ.qr s t) (2*k) copies→
   ∀ (start:Bool) (X:xz5 V),
   (∀ f∈ qAI H.Adj qA (2*k) start,f 0∈ X∧ f (Fin.last (2*k))∈ X)→
   (∑ f∈ WH.qG H.Adj qA (2*k) start,
    qB H.Adj qA D L (2*k) f)≤ 4*(X.card:ℝ)^2*qK η (2*k):=by
 classical
 let B:=Fintype.card (Fin s ⊕ Fin t)+
  Fintype.card ((Fin s × Fin t) × Fin copies)*(2*k - 1)+1
 let η:=B+4*k+30
 let q:ℝ:=8*(((2*k+1:ℕ):ℝ)^2)
 have hN:(0:ℝ)< ((2*k+1:ℕ):ℝ):=by exact_mod_cast (show 0< 2*k+1 by omega)
 have hq:0< q:=by dsimp only [q]; positivity
 have hη:1< η:=by dsimp only [η]; omega
 obtain ⟨δ,hδ,hlarge,hwalk,hbase,hbudget⟩:=
  Wv.qBJ k s t η (by omega) q hq
 refine ⟨η,δ,hη,hδ,?_⟩
 intro V _ _ H _ qA hcolor D L hDδ hLδ hmin hfree start X hX
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hscale (v:V):(δ:ℝ)≤ qI D L (qA v):=by
  cases hv:qA v
  ·
   simpa only [qI,hv,Bool.false_eq_true,if_false] using hLδ
  ·
   simpa only [qI,hv,if_true] using hDδ
 have hminδ:∀ v,δ≤ degree H.Adj v:=by
  intro v
  exact_mod_cast (hscale v).trans (hmin v)
 have hdeg:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hminδ v)
 have hlarge':∀ v,4*q*s≤ (degree H.Adj v:ℝ):=by
  intro v
  have hv:(δ:ℝ)≤ degree H.Adj v:=by exact_mod_cast hminδ v
  exact hlarge.trans hv
 have hbase':∀ u:ℕ,0< u→ u≤ 2*k→∀ v,
   q*((2*q)*((t:ℝ)*qK η u)*(4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L u (qA v):=by
  intro u hu huk v
  exact hbase u hu huk D L hDδ hLδ (qA v)
 have hηpad:(Fintype.card (Fin s ⊕ Fin t)+
   Fintype.card ((Fin s × Fin t) × Fin copies)*(2*k - 1)+1)+4*k+30≤ η:=by rfl
 have huniform:=Wu.qBG H qA hcolor k s t copies δ η hk hδ hminδ
  D L hD hL hmin q hq hηpad hlarge' hbase' hbudget hfree
 have hsmall:∀ j:ℕ,0< j→ j≤ 2*k→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,
    qB H.Adj qA D L j f)≤ 
   (2 / q)*(∑ f∈ WH.qG H.Adj qA j b,
    qB H.Adj qA D L j f):=by
  intro j hj hjk b
  calc
   _≤ 2*(∑ f∈ WH.qG H.Adj qA j b,
     qB H.Adj qA D L j f) / q:=huniform j hj hjk b
   _=_:=by ring
 have herror:(((2*k+1:ℕ):ℝ)^2)*(2 / q)≤ 1 / 4:=by
  have heq:(((2*k+1:ℕ):ℝ)^2)*(2 / q)=1 / 4:=by
   dsimp only [q]
   field_simp [ne_of_gt hN]<;> ring
  exact heq.le
 apply Wx.qEp H qA hcolor hdeg D L hD hL δ hδR
  (fun v=> by exact_mod_cast hminδ v) η (2*k) (by omega) start hwalk (2 / q)
  (div_nonneg (by norm_num) hq.le) herror hsmall X hX
end Wy
namespace Wz
open Finset W8 WD
noncomputable abbrev qEZ {M N:Type} [xz4 M] [xz1 M] [xz1 N]
  (v:M ⊕ N) (h:WA.qA v= true):
  v∈(univ:xz5 M).image (Sum.inl:M→ M ⊕ N):=by
 cases v with
 | inl x=> exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
 | inr y=> simp [WA.qA] at h
noncomputable abbrev qCA {M N:Type} [xz4 M] [xz4 N] [xz1 M] [xz1 N]
  (R:M→ N→ Prop) [xz2 R]:
  (∑ v∈ univ.filter (fun v:M ⊕ N=> WA.qA v= true),
   (degree (WA.qm R) v:ℝ))= W9.qF R univ univ:=by
 rw [Finset.sum_filter,Fintype.sum_sum_type]
 simp only [WA.qA,if_true,Bool.false_eq_true,if_false,sum_const_zero,add_zero]
 simp_rw [WA.qCb]
 rfl
set_option maxHeartbeats 1800000 in
noncomputable abbrev qp (k s t copies:ℕ) (hk:0< k):
  ∃ η δ:ℕ,1< η∧0< δ∧
   ∀ (M N:Type) [xz4 M] [xz4 N] [xz1 M] [xz1 N],
   ∀ (R:M→ N→ Prop) [xz2 R],∀ D L:ℝ,
   (δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ x,D≤ W9.qo R univ x)→
   (∀ y,L≤ W9.qo (fun y x=> R x y) univ y)→
   ¬ WC.qL (WA.qn R) (@WQ.qr s t) (2*k) copies→
   W9.qF R univ univ*D^(k - 1)*L^k≤ 
    4*(Fintype.card M:ℝ)^2*qK η (2*k):=by
 classical
 obtain ⟨η,δ,hη,hδ,hmain⟩:=Wy.qp k s t copies hk
 refine ⟨η,δ,hη,hδ,?_⟩
 intro M N _ _ _ _ R _ D L hDδ hLδ hrow hcol hfree
 let X:xz5 (M ⊕ N):=(univ:xz5 M).image Sum.inl
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hscale (v:M ⊕ N):qI D L (WA.qA v)≤ 
   (degree (WA.qm R) v:ℝ):=by
  cases v with
  | inl x=> simpa only [WA.qA,qI,if_true,WA.qCb] using hrow x
  | inr y=> simpa only [WA.qA,qI,Bool.false_eq_true,if_false,WA.qDV] using hcol y
 have hdeg:∀ v,0< degree (WA.qm R) v:=by
  intro v
  have hs:=qf D L hD hL (WA.qA v)
  have hd:=hs.trans_le (hscale v)
  exact_mod_cast hd
 have hends:∀ f∈ qAI (WA.qm R) WA.qA (2*k) true,
   f 0∈ X∧ f (Fin.last (2*k))∈ X:=by
  intro f hf
  have hp:=(mem_filter.mp hf).2
  refine ⟨qEZ (f 0) hp.1,?_⟩
  have hh:=WZ.qAO (WA.qm R) WA.qA
   (WA.qCH R) (2*k) f hp.2.2
  rw [WZ.qBI,hp.1] at hh
  exact qEZ _ hh
 have hbound:=hmain (M ⊕ N) (WA.qn R) WA.qA
  (WA.qCH R) D L hDδ hLδ hscale hfree true X hends
 change (∑ f∈ WH.qG (WA.qm R) WA.qA (2*k) true,
  qB (WA.qm R) WA.qA D L (2*k) f)≤ 
  4*(X.card:ℝ)^2*qK η (2*k) at hbound
 rw [WV.qu (WA.qm R) WA.qA
  (WA.qCH R) hdeg D L hD hL,qCA] at hbound
 have hX:X.card= Fintype.card M:=by
  dsimp only [X]
  rw [Finset.card_image_of_injective _ Sum.inl_injective,card_univ]
 rw [hX] at hbound
 have hpred:(k - 1)+1= k:=Nat.sub_add_cancel (Nat.succ_le_iff.mpr hk)
 have hf:qN D L (2*k) true= L*(D*L)^(k - 1):=by
  have hh:=qFK D L (ne_of_gt hD) (ne_of_gt hL) (k - 1) true
  rw [hpred] at hh
  simpa only [qI,Bool.not_true,Bool.false_eq_true,if_false] using hh
 have heq:qN D L (2*k) true*W9.qF R univ univ=
   W9.qF R univ univ*D^(k - 1)*L^k:=by
  rw [hf,mul_pow]
  calc
   _= W9.qF R univ univ*D^(k - 1)*(L^(k - 1)*L):=by ring
   _=_:=by rw [← pow_succ,hpred]
 rw [heq] at hbound
 exact hbound
end Wz
namespace V0
noncomputable abbrev qDb (E m n:ℝ) (hm:m ≠ 0) (hn:n ≠ 0) (k:ℕ) (hk:0< k):
  ((E / 2)*(E / (4*m))^(k - 1)*(E / (4*n))^k)*
   ((4*m)^(k - 1)*(4*n)^k)= E^(2*k) / 2:=by
 have hpred:(k - 1)+1= k:=Nat.sub_add_cancel (Nat.succ_le_iff.mpr hk)
 have heq:E^(2*k)= E*E^(k - 1)*E^k:=by
  calc
   _= E^(k+k):=by congr 1; omega
   _= E^k*E^k:=pow_add E k k
   _=_:=by rw [← pow_succ',hpred]
 rw [heq,div_pow,div_pow]
 field_simp [hm,hn]<;> ring
noncomputable abbrev qDl (m n:ℝ) (hm:0≤ m) (hn:0≤ n) (k:ℕ):
  (4*m)^(k - 1)*(4*n)^k≤ (4:ℝ)^(2*k)*m^(k - 1)*n^k:=by
 have he:(k - 1)+k≤ 2*k:=by omega
 have hh:(4:ℝ)^((k - 1)+k)≤ 4^(2*k):=pow_le_pow_right₀ (by norm_num) he
 calc
  _=(4:ℝ)^((k - 1)+k)*m^(k - 1)*n^k:=by
   rw [mul_pow,mul_pow,pow_add]
   ring
  _≤ _:=xt2
   (xt2 hh (pow_nonneg hm _)) (pow_nonneg hn _)
noncomputable abbrev qIV (E E₀ m n T:ℝ) (hE:0≤ E) (hm:0< m) (hn:0< n)
  (hT:0≤ T) (k:ℕ) (hk:0< k) (hcore:E / 2≤ E₀)
  (hcount:E₀*(E / (4*m))^(k - 1)*(E / (4*n))^k≤ 4*m^2*T):
  E^(2*k)≤ (8*(4:ℝ)^(2*k)*T)*m^(k+1)*n^k:=by
 have hD:0≤ E / (4*m):=div_nonneg hE (by positivity)
 have hL:0≤ E / (4*n):=div_nonneg hE (by positivity)
 have hlower:(E / 2)*(E / (4*m))^(k - 1)*(E / (4*n))^k≤ 4*m^2*T:=
  (xt2 (xt2 hcore (pow_nonneg hD _))
   (pow_nonneg hL _)).trans hcount
 have hP:0≤ (4*m)^(k - 1)*(4*n)^k:=by positivity
 have hmul:=xt2 hlower hP
 rw [qDb E m n (ne_of_gt hm) (ne_of_gt hn) k hk] at hmul
 have hdenom:=qDl m n hm.le hn.le k
 have hright:=xt1 hdenom (by positivity:0≤ 4*m^2*T)
 have hboth:=hmul.trans hright
 have hpow:m^2*m^(k - 1)= m^(k+1):=by
  rw [← pow_add]
  congr 1
  omega
 have hh:=xt1 hboth (by norm_num:(0:ℝ)≤ 2)
 have hl:2*(E^(2*k) / 2)= E^(2*k):=by ring
 have hr:2*(4*m^2*T*((4:ℝ)^(2*k)*m^(k - 1)*n^k))=
   (8*(4:ℝ)^(2*k)*T)*m^(k+1)*n^k:=by
  rw [← hpow]
  ring
 rw [hl,hr] at hh
 exact hh
end V0
namespace V1
open Finset
variable {M N:Type} [xz4 M] [xz4 N] [xz1 M] [xz1 N]
def qHw (A:xz5 M) (B:xz5 N):A ⊕ B ↪ M ⊕ N:=
 (⟨Subtype.val,Subtype.val_injective⟩:A ↪ M).sumMap
  (⟨Subtype.val,Subtype.val_injective⟩:B ↪ N)
noncomputable abbrev qLo (R:M→ N→ Prop) (A:xz5 M) (B:xz5 N)
  (x y:A ⊕ B) (h:(WA.qn (WA.qAN R A B)).Adj x y):
  (WA.qn R).Adj (qHw A B x) (qHw A B y):=by
 cases x<;> cases y<;> exact h
noncomputable abbrev qFj (R:M→ N→ Prop) (A:xz5 M) (B:xz5 N)
  {U E:Type} (ends:E→ U × U) (length copies:ℕ)
  (hfree:¬ WC.qL (WA.qn R) ends length copies):
  ¬ WC.qL (WA.qn (WA.qAN R A B))
   ends length copies:=by
 intro h
 apply hfree
 exact Wp.qMC _ _ (qHw A B) (qLo R A B) ends length copies h
end V1
namespace V2
open Finset W8 WD
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAq (k s t copies:ℕ) (hk:0< k):
  ∃ C:ℝ,0< C∧∀ m n:ℕ,0< m→ m≤ n→
   ∀ (R:Fin m→ Fin n→ Prop) [xz2 R],
   ¬ WC.qL (WA.qn R) (@WQ.qr s t) (2*k) copies→
   W9.qF R univ univ≤ 
    C*((m:ℝ)^((1 / 2:ℝ)+1 / (2*(k:ℝ)))*(n:ℝ)^(1 / 2:ℝ)+n):=by
 classical
 obtain ⟨η,δ,hη,hδ,hcorecount⟩:=Wz.qp k s t copies hk
 let T:ℝ:=qK η (2*k)
 let K:ℝ:=8*(4:ℝ)^(2*k)*T
 let C:ℝ:=4*(δ:ℝ)+K+1
 have hT:0≤ T:=WN.qh η (2*k)
 have hK:0≤ K:=by dsimp only [K]; positivity
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hC:0< C:=by dsimp only [C]; linarith
 have hC1:1≤ C:=by dsimp only [C]; linarith
 have hCδ:4*(δ:ℝ)≤ C:=by dsimp only [C]; linarith
 have hKC:K≤ C:=by dsimp only [C]; linarith
 refine ⟨C,hC,?_⟩
 intro m n hm hmn R _ hfree
 have hnp:0< n:=hm.trans_le hmn
 have hmR:(0:ℝ)< m:=by exact_mod_cast hm
 have hnR:(0:ℝ)< n:=by exact_mod_cast hnp
 have hmnR:(m:ℝ)≤ n:=by exact_mod_cast hmn
 let E:=W9.qF R univ univ
 let base:=(m:ℝ)^((1 / 2:ℝ)+1 / (2*(k:ℝ)))*(n:ℝ)^(1 / 2:ℝ)
 have hE:0≤ E:=W9.qBl R univ univ
 have hbase:0≤ base:=xt5 (Real.rpow_nonneg hmR.le _) (Real.rpow_nonneg hnR.le _)
 change E≤ C*(base+n)
 by_cases hlow:E≤ 4*(δ:ℝ)*n
 ·
  calc
   E≤ 4*(δ:ℝ)*n:=hlow
   _≤ C*n:=xt2 hCδ hnR.le
   _≤ C*(base+n):=xt1 (by linarith) hC.le
 ·
  have hlarge:4*(δ:ℝ)*n< E:=lt_of_not_ge hlow
  let D:=E / (4*m)
  let L:=E / (4*n)
  have hDδ:(δ:ℝ)≤ D:=by
   dsimp only [D]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*m)).mpr
   have hh:=xt1 hmnR (by positivity:0≤ 4*(δ:ℝ))
   nlinarith only [hh,hlarge]
  have hLδ:(δ:ℝ)≤ L:=by
   dsimp only [L]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*n)).mpr
   nlinarith only [hlarge]
  obtain ⟨A,B,hcore,hrow,hcol⟩:=W9.qAs R
   (by simpa only [Fintype.card_fin] using hm) (by simpa only [Fintype.card_fin] using hnp)
  let R₀:=WA.qAN R A B
  have hrow₀:∀ x:A,D≤ W9.qo R₀ univ x:=by
   intro x
   dsimp only [R₀]
   rw [WA.qDU]
   simpa only [D,E,Fintype.card_fin] using hrow x x.property
  have hcol₀:∀ y:B,L≤ W9.qo (fun y x=> R₀ x y) univ y:=by
   intro y
   dsimp only [R₀]
   rw [WA.qGz]
   simpa only [L,E,Fintype.card_fin] using hcol y y.property
  have hfree₀:=V1.qFj R A B (@WQ.qr s t) (2*k) copies hfree
  have hcount:=hcorecount A B R₀ D L hDδ hLδ hrow₀ hcol₀ hfree₀
  dsimp only [R₀] at hcount
  rw [WA.qEU] at hcount
  simp only [Fintype.card_coe] at hcount
  have hAN:A.card≤ m:=by simpa only [Fintype.card_fin] using card_le_univ A
  have hAR:(A.card:ℝ)≤ m:=by exact_mod_cast hAN
  have hAsq:(A.card:ℝ)^2≤ (m:ℝ)^2:=by
   have hh:=xt5 (sub_nonneg.mpr hAR) (add_nonneg hmR.le (xt0 A.card))
   nlinarith only [hh]
  have hcount':W9.qF R A B*D^(k - 1)*L^k≤ 4*(m:ℝ)^2*T:=
   hcount.trans (xt2
    (xt1 hAsq (by norm_num:(0:ℝ)≤ 4)) hT)
  have hpower:=V0.qIV E (W9.qF R A B) m n T
   hE hmR hnR hT k hk hcore hcount'
  have hCpow:C≤ C^(2*k):=by
   have hh:=pow_le_pow_right₀ hC1 (show 1≤ 2*k by omega)
   simpa only [pow_one] using hh
  have hEbound:E≤ C*base:=by
   apply le_of_pow_le_pow_left₀ (by omega:2*k ≠ 0) (xt5 hC.le hbase)
   calc
    E^(2*k)≤ K*(m:ℝ)^(k+1)*(n:ℝ)^k:=hpower
    _≤ C^(2*k)*(m:ℝ)^(k+1)*(n:ℝ)^k:=
     xt2 (xt2 (hKC.trans hCpow)
      (pow_nonneg hmR.le _)) (pow_nonneg hnR.le _)
    _=(C*base)^(2*k):=by
     dsimp only [base]
     rw [mul_pow,Wq.qEJ m n hmR.le hnR.le k hk]
     ring
  exact hEbound.trans (xt1 (by linarith only [hnR]) hC.le)
def qCj {B E:Type} (ends:E→ B × B) (length copies:ℕ) (a:ℝ):Prop:=
 ∃ C:ℝ,0< C∧∀ m n:ℕ,0< m→ m≤ n→
  ∀ (H:xz6 (Fin m ⊕ Fin n)) [xz2 H.Adj],
   (∀ x y:Fin m,¬ H.Adj (Sum.inl x) (Sum.inl y))→
   (∀ x y:Fin n,¬ H.Adj (Sum.inr x) (Sum.inr y))→
   ¬ WC.qL H ends length copies→
   (H.edgeFinset.card:ℝ)≤ C*((m:ℝ)^a*(n:ℝ)^(1 / 2:ℝ)+n)
noncomputable abbrev qJP (k r s t:ℕ) (hk:0< k):
  qCj (@WQ.qr s t) (2*k) r ((1 / 2:ℝ)+1 / (2*(k:ℝ))):=by
 obtain ⟨C,hC,hcount⟩:=qAq k s t r hk
 refine ⟨C,hC,?_⟩
 intro m n hm hmn H _ hM hN hfree
 let R:=fun x:Fin m=> fun y:Fin n=> H.Adj (Sum.inl x) (Sum.inr y)
 have hgraph:WA.qn R= H:=WA.qBR H hM hN
 have hfree':¬ WC.qL (WA.qn R)
   (@WQ.qr s t) (2*k) r:=by rw [hgraph]; exact hfree
 have hh:=hcount m n hm hmn R hfree'
 have he:=WA.qER R
 let e:WA.qn R ≃g H:=
  {toEquiv:=Equiv.refl _
   map_rel_iff':=by
    intro x y
    change H.Adj x y↔(WA.qn R).Adj x y
    rw [hgraph]}
 have hcard:=SimpleGraph.Iso.card_edgeFinset_eq e
 calc
  (H.edgeFinset.card:ℝ)=((WA.qn R).edgeFinset.card:ℝ):=by
   exact_mod_cast hcard.symm
  _= W9.qF R univ univ:=he
  _≤ _:=hh
end V2
namespace V3
open Finset W1
variable {V:Type*} [xz4 V] [xz1 V]
def qAd (ℓ:ℕ) (f:Fin ℓ→ V):xz5 V:=univ.image f
noncomputable def qk (P:V→ V→ ℝ) (ℓ:ℕ):ℕ→ xz5 V→ V→ ℝ
 | 0,_,_=> 1
 | s+1,S,x=> ∑ f∈(univ:xz5 (Fin ℓ→ V)).filter (fun f=> qAC S x f= true),
   qc P x f*qk P ℓ s (S ∪ qAd ℓ f) x
noncomputable abbrev qIa (P:V→ V→ ℝ) (hP:∀ x y,0≤ P x y) (ℓ:ℕ) (x:V) (f:Fin ℓ→ V):
  0≤ qc P x f:=by
 induction ℓ generalizing x with
 | zero=> norm_num [qc]
 | succ ℓ ih=> exact xt5 (hP x (f 0)) (ih (f 0) (Fin.tail f))
noncomputable abbrev qKC (ℓ:ℕ) (f:Fin ℓ→ V):(qAd ℓ f).card≤ ℓ:=by
 calc
  _≤ (univ:xz5 (Fin ℓ)).card:=Finset.card_image_le
  _= ℓ:=by simp
set_option maxHeartbeats 1800000 in
noncomputable abbrev qLa (P:V→ V→ ℝ) (hP:∀ x y,0≤ P x y)
  (hrow:∀ x,∑ y,P x y=1) (d:ℝ) (hd:0< d)
  (hbound:∀ x y,P x y≤ 1 / d) (ℓ s:ℕ) (S:xz5 V) (x:V):
  1 - ((s*ℓ:ℕ):ℝ)*((S.card:ℝ)+((s*ℓ:ℕ):ℝ)) / d≤ qk P ℓ s S x:=by
 induction s generalizing S with
 | zero=> simp [qk]
 | succ s ih=>
  let A:=(univ:xz5 (Fin ℓ→ V)).filter (fun f=> qAC S x f= true)
  let C:ℝ:=((s*ℓ:ℕ):ℝ)*((S.card:ℝ)+(((s+1)*ℓ:ℕ):ℝ)) / d
  have hC:0≤ C:=by dsimp only [C]; positivity
  have hAsum:(∑ f∈ A,qc P x f)= W1.qk P ℓ S x:=by
   dsimp only [A]
   rw [Finset.sum_filter]
   exact qGJ P ℓ S x
  have hAone:(∑ f∈ A,qc P x f)≤ 1:=by
   calc
    _≤ ∑ f:Fin ℓ→ V,qc P x f:=Finset.sum_le_sum_of_subset_of_nonneg
     (subset_univ _) (fun f hf hnot=> qIa P hP ℓ x f)
    _=1:=qFc P hrow ℓ x
  have htail:∀ f:Fin ℓ→ V,1 - qk P ℓ s (S ∪ qAd ℓ f) x≤ C:=by
   intro f
   have hh:=ih (S ∪ qAd ℓ f)
   have hcard:((S ∪ qAd ℓ f).card:ℝ)≤ (S.card:ℝ)+ℓ:=by
    exact_mod_cast (card_union_le S (qAd ℓ f)).trans (Nat.add_le_add_left (qKC ℓ f) _)
   have hmul:=xt1 hcard (xt0 (s*ℓ))
   have hcoeff:((s*ℓ:ℕ):ℝ)*(((S ∪ qAd ℓ f).card:ℝ)+((s*ℓ:ℕ):ℝ)) / d≤ C:=by
    dsimp only [C]
    apply (div_le_div_iff_of_pos_right hd).mpr
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hmul ⊢
    nlinarith only [hmul]
   linarith only [hh,hcoeff]
  have htailsum:(∑ f∈ A,qc P x f*(1 - qk P ℓ s (S ∪ qAd ℓ f) x))≤ C:=by
   calc
    _≤ ∑ f∈ A,qc P x f*C:=Finset.sum_le_sum
     (fun f hf=> xt1 (htail f) (qIa P hP ℓ x f))
    _=(∑ f∈ A,qc P x f)*C:=(Finset.sum_mul _ _ _).symm
    _≤ 1*C:=xt2 hAone hC
    _= C:=one_mul C
  have hfirst:1 - (∑ f∈ A,qc P x f)≤ (ℓ:ℝ)*((S.card:ℝ)+ℓ) / d:=by
   rw [hAsum]
   have hh:=W1.qCu P hP hrow d hd hbound ℓ S x
   linarith
  have hdecomp:1 - qk P ℓ (s+1) S x=
    (1 - (∑ f∈ A,qc P x f))+
     ∑ f∈ A,qc P x f*(1 - qk P ℓ s (S ∪ qAd ℓ f) x):=by
   simp only [qk]
   change 1 - (∑ f∈ A,qc P x f*qk P ℓ s (S ∪ qAd ℓ f) x)=_
   simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
   ring
  have hbad:1 - qk P ℓ (s+1) S x≤ (ℓ:ℝ)*((S.card:ℝ)+ℓ) / d+C:=by
   rw [hdecomp]
   exact add_le_add hfirst htailsum
  have harith:(ℓ:ℝ)*((S.card:ℝ)+ℓ) / d+C≤ 
    (((s+1)*ℓ:ℕ):ℝ)*((S.card:ℝ)+(((s+1)*ℓ:ℕ):ℝ)) / d:=by
   have heq:(((s+1)*ℓ:ℕ):ℝ)*((S.card:ℝ)+(((s+1)*ℓ:ℕ):ℝ)) / d -
     ((ℓ:ℝ)*((S.card:ℝ)+ℓ) / d+C)=(s:ℝ)*(ℓ:ℝ)^2 / d:=by
    dsimp only [C]
    push_cast
    ring
   have hnonneg:0≤ (s:ℝ)*(ℓ:ℝ)^2 / d:=by positivity
   linarith only [heq,hnonneg]
  linarith only [hbad,harith]
noncomputable abbrev qKj (P:V→ V→ ℝ) (hP:∀ x y,0≤ P x y)
  (hrow:∀ x,∑ y,P x y=1) (d:ℝ) (hd:0< d)
  (hbound:∀ x y,P x y≤ 1 / d) (ℓ s:ℕ) (S:xz5 V) (x:V)
  (hlarge:2*((s*ℓ:ℕ):ℝ)*((S.card:ℝ)+((s*ℓ:ℕ):ℝ))≤ d):
  (1 / 2:ℝ)≤ qk P ℓ s S x:=by
 have hh:=qLa P hP hrow d hd hbound ℓ s S x
 have hsmall:((s*ℓ:ℕ):ℝ)*((S.card:ℝ)+((s*ℓ:ℕ):ℝ)) / d≤ 1 / 2:=by
  apply (div_le_iff₀ hd).mpr
  linarith only [hlarge]
 linarith only [hh,hsmall]
end V3
namespace V4
open Finset W1 V3
variable {V:Type*} [xz4 V] [xz1 V]
def qAU (ℓ:ℕ):(s:ℕ)→ xz5 V→ V→(Fin s→ Fin ℓ→ V)→ Bool
 | 0,_,_,_=> true
 | s+1,S,x,f=> if qAC S x (f 0) then
   qAU ℓ s (S ∪ qAd ℓ (f 0)) x (Fin.tail f) else false
noncomputable abbrev qMD (P:V→ V→ ℝ) (ℓ s:ℕ) (S:xz5 V) (x:V):
  (∑ f:Fin s→ Fin ℓ→ V,
   if qAU ℓ s S x f then ∏ i:Fin s,qc P x (f i) else 0)=
   V3.qk P ℓ s S x:=by
 classical
 induction s generalizing S with
 | zero=> simp [qAU,V3.qk]
 | succ s ih=>
  rw [W1.qBV]
  rw [V3.qk,Finset.sum_filter]
  apply xt3 rfl
  intro first hfirst
  by_cases hf:qAC S x first= true
  ·
   simp only [qAU,Fin.cons_zero,Fin.tail_cons,if_pos hf]
   rw [← ih (S ∪ qAd ℓ first),Finset.mul_sum]
   apply xt3 rfl
   intro rest hrest
   rw [Fin.prod_univ_succ]
   simp only [Fin.cons_zero,Fin.cons_succ]
   split_ifs<;> simp
  ·
   simp only [qAU,Fin.cons_zero,if_neg hf,Bool.false_eq_true,if_false,sum_const_zero]
noncomputable abbrev qLe (ℓ s:ℕ) (S:xz5 V) (x:V) (f:Fin s→ Fin ℓ→ V)
  (hf:qAU ℓ s S x f= true):
  (∀ i,Function.Injective (Fin.cons x (f i)))∧
  (∀ i j,f i j ∉ insert x S)∧
  (∀ i j,i< j→∀ a b:Fin ℓ,f i a ≠ f j b):=by
 classical
 induction s generalizing S with
 | zero=> exact ⟨fun i=> Fin.elim0 i,fun i=> Fin.elim0 i,fun i=> Fin.elim0 i⟩
 | succ s ih=>
  have hfirst:qAC S x (f 0)= true:=by
   by_contra h
   simp only [qAU,if_neg h,Bool.false_eq_true] at hf
  have hrest:qAU ℓ s (S ∪ qAd ℓ (f 0)) x (Fin.tail f)= true:=by
   simpa only [qAU,if_pos hfirst] using hf
  have h₀:=qBr ℓ S x (f 0) hfirst
  have ht:=ih (S ∪ qAd ℓ (f 0)) (Fin.tail f) hrest
  refine ⟨?_,?_,?_⟩
  ·
   intro i
   exact Fin.cases h₀.1 (fun j=> ht.1 j) i
  ·
   intro i
   refine Fin.cases ?_ (fun i'=> ?_) i
   ·
    intro a
    exact h₀.2 a
   ·
    intro a ha
    apply ht.2.1 i' a
    rcases mem_insert.mp ha with h | h
    ·
     exact mem_insert.mpr (Or.inl h)
    ·
     exact mem_insert_of_mem (mem_union_left _ h)
  ·
   intro i
   refine Fin.cases ?_ (fun i'=> ?_) i
   ·
    intro j hij
    cases j using Fin.cases with
    | zero=> simp at hij
    | succ j'=>
     intro a b hab
     apply ht.2.1 j' b
     apply mem_insert_of_mem
     apply mem_union_right S
     exact mem_image.mpr ⟨a,mem_univ _,hab⟩
   ·
    intro j hij
    cases j using Fin.cases with
    | zero=> simp at hij
    | succ j'=> exact ht.2.2 i' j' (Fin.succ_lt_succ_iff.mp hij)
end V4
namespace V5
open Finset W8
variable {V:Type*} [xz4 V] [xz1 V]
end V5
namespace V6
open Finset W8 Ws
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qHU (s n:ℕ) (x:V) (f:Fin s→ Fin (n+1)→ V)
  (hf:V4.qAU (n+1) s ∅ x f= true):
  Function.Injective ((qCP s (fun _=> n)).symm (x,f)):=by
 have hp:=V4.qLe (n+1) s ∅ x f hf
 intro v w h
 cases v with
 | inl u=>
  cases w with
  | inl u'=> cases u; cases u'; rfl
  | inr j=>
   rcases j with ⟨j,b⟩
   change x= f j b at h
   exact False.elim (hp.2.1 j b (by simp [h]))
 | inr i=>
  rcases i with ⟨i,a⟩
  cases w with
  | inl u=>
   change f i a= x at h
   exact False.elim (hp.2.1 i a (by simp [h]))
  | inr j=>
   rcases j with ⟨j,b⟩
   change f i a= f j b at h
   by_cases hij:i= j
   ·
    subst j
    have hab':a.succ= b.succ:=(hp.1 i) (by simpa only [Fin.cons_succ] using h)
    have hab:a= b:=by simpa only [Fin.succ_inj] using hab'
    subst b
    rfl
   ·
    rcases lt_or_gt_of_ne hij with hij | hji
    ·
     exact False.elim (hp.2.2 i j hij a b h)
    ·
     exact False.elim (hp.2.2 j i hji b a h.symm)
noncomputable abbrev qGr (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (s n:ℕ) (hs:0< s)
  (x:V) (f:Fin s→ Fin (n+1)→ V):
  Wr.qc R qA D L s (fun _=> n) x f=
   ((degree R x:ℝ)*(qI D L (qA x))^(s - 1)*
    (qN D L (n+1) (qA x))^s)*
     ∏ i:Fin s,W1.qc (qAD R) x (f i):=by
 unfold Wr.qc
 simp_rw [W8.qBj R qA hcolor hdeg D L]
 rw [Finset.prod_mul_distrib]
 simp only [Finset.prod_const,card_univ,Fintype.card_fin,mul_pow]
 have hd:(degree R x:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt (hdeg x)
 calc
  _=((qI D L (qA x) / (degree R x:ℝ))^(s - 1)*
    (degree R x:ℝ)^s)*(qN D L (n+1) (qA x))^s*
     ∏ i:Fin s,W1.qc (qAD R) x (f i):=by ring
  _=_:=by rw [Wr.qDC _ _ hd s hs]
noncomputable abbrev qBK (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ))
  (s n:ℕ) (hs:0< s) (x:V)
  (hlarge:2*((s*(n+1):ℕ):ℝ)^2≤ d):
  ((degree R x:ℝ)*(qI D L (qA x))^(s - 1)*
    (qN D L (n+1) (qA x))^s) / 2≤ 
   ∑ f:Fin s→ Fin (n+1)→ V,
    if V4.qAU (n+1) s ∅ x f then
     Wr.qc R qA D L s (fun _=> n) x f else 0:=by
 classical
 let C:ℝ:=(degree R x:ℝ)*(qI D L (qA x))^(s - 1)*
  (qN D L (n+1) (qA x))^s
 have hC:0≤ C:=by
  exact xt5 (xt5 (xt0 _) (pow_nonneg (qf D L hD hL _).le _))
   (pow_nonneg (qBE D L hD hL _ _).le _)
 have hh:=V3.qKj (qAD R) (qCS R)
  (qCT R hdeg) d hd (qEA R d hd hmin) (n+1) s ∅ x
  (by simpa only [card_empty,Nat.cast_zero,zero_add,pow_two,mul_assoc] using hlarge)
 have hnorm:(∑ f:Fin s→ Fin (n+1)→ V,
   if V4.qAU (n+1) s ∅ x f then
    Wr.qc R qA D L s (fun _=> n) x f else 0)=
   C*V3.qk (qAD R) (n+1) s ∅ x:=by
  rw [← V4.qMD,Finset.mul_sum]
  apply xt3 rfl
  intro f hf
  by_cases h:V4.qAU (n+1) s ∅ x f= true
  ·
   rw [if_pos h,if_pos h]
   exact qGr R qA hcolor hdeg D L s n hs x f
  ·
   simp only [if_neg h,mul_zero]
 rw [hnorm]
 have h:=xt1 hh hC
 simpa only [C,div_eq_mul_inv,one_mul] using h
noncomputable def qAe (s n:ℕ) (qA:V→ Bool) (b:Bool):
  xz5 (qH s (fun _=> n)→ V):=by
 classical
 exact (qd s (fun _=> n) qA b).filter Function.Injective
noncomputable abbrev qCm (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ))
  (s n:ℕ) (hs:0< s) (b:Bool)
  (hlarge:2*((s*(n+1):ℕ):ℝ)^2≤ d):
  ((qI D L b)^(s - 1)*(qN D L (n+1) b)^s*
   ∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ)) / 2≤ 
   ∑ f∈ qAe s n qA b,qT R qA D L s (fun _=> n) f:=by
 classical
 unfold qAe qd
 conv_rhs=> simp only [Finset.filter_filter,Finset.sum_filter]
 have heq:=((qCP (V:=V) s (fun _=> n)).symm.sum_comp
  (fun f=> if qA (f (center s (fun _=> n)))= b∧ Function.Injective f then
   qT R qA D L s (fun _=> n) f else 0)).symm
 rw [heq]
 change _≤ ∑ z:V × (Fin s→ Fin (n+1)→ V),
  if qA z.1= b∧ Function.Injective ((qCP s (fun _=> n)).symm z) then
   Wr.qc R qA D L s (fun _=> n) z.1 z.2 else 0
 rw [Fintype.sum_prod_type]
 have hpoint (x:V):
   (if qA x= b then ((degree R x:ℝ)*(qI D L b)^(s - 1)*
    (qN D L (n+1) b)^s) / 2 else 0)≤ 
   ∑ f:Fin s→ Fin (n+1)→ V,
    if qA x= b∧ Function.Injective ((qCP s (fun _=> n)).symm (x,f)) then
     Wr.qc R qA D L s (fun _=> n) x f else 0:=by
  by_cases hx:qA x= b
  ·
   rw [if_pos hx]
   have hh:=qBK R qA hcolor hdeg D L hD hL d hd hmin s n hs x hlarge
   rw [hx] at hh
   refine hh.trans (Finset.sum_le_sum fun f hf=> ?_)
   by_cases hg:V4.qAU (n+1) s ∅ x f= true
   ·
    rw [if_pos hg,if_pos ⟨hx,qHU s n x f hg⟩]
   ·
    rw [if_neg hg]
    split_ifs
    ·
     exact Wr.qj R qA D L hD hL s (fun _=> n) x f
    ·
     exact le_rfl
  ·
   simp only [hx,false_and,if_false,sum_const_zero,le_refl]
 calc
  _=∑ x:V,if qA x= b then ((degree R x:ℝ)*(qI D L b)^(s - 1)*
    (qN D L (n+1) b)^s) / 2 else 0:=by
   conv_rhs=> rw [← Finset.sum_filter]
   simp only [div_eq_mul_inv]
   rw [Finset.mul_sum,Finset.sum_mul]
   apply xt3 rfl
   intro x hx
   ring
  _≤ _:=Finset.sum_le_sum (fun x hx=> hpoint x)
end V6
namespace V7
open Finset Ws
variable {s:ℕ}
def qY (n:Fin s→ ℕ) (i:Fin s):Fin (n i+2)→ qH s n:=
 Fin.cons (center s n) (fun j=> Sum.inr ⟨i,j⟩)
noncomputable abbrev qAg (n:Fin s→ ℕ) (i:Fin s):
  Function.Injective (qY n i):=by
 intro a b h
 cases a using Fin.cases with
 | zero=>
  cases b using Fin.cases with
  | zero=> rfl
  | succ b=> simp [qY,center] at h
 | succ a=>
  cases b using Fin.cases with
  | zero=> simp [qY,center] at h
  | succ b=>
   have hab:a= b:=by
    have he:(⟨i,a⟩:Σ i:Fin s,Fin (n i+1))=⟨i,b⟩:=Sum.inr.inj h
    exact eq_of_heq (Sigma.mk.inj he).2
   exact congrArg Fin.succ hab
def qJB (n:Fin s→ ℕ):qH s n→ qH s n→ Prop
 | .inl _,.inl _=> False
 | .inl _,.inr ⟨_,j⟩=> j.val=0
 | .inr ⟨_,j⟩,.inl _=> j.val=0
 | .inr ⟨i,a⟩,.inr ⟨j,b⟩=> i= j∧ Nat.dist a.val b.val=1
def qn (n:Fin s→ ℕ):xz6 (qH s n) where
 Adj:=qJB n
 symm:=⟨by
  intro u v h
  cases u with
  | inl u=> cases v with
   | inl v=> exact False.elim h
   | inr v=> exact h
  | inr u=> cases v with
   | inl v=> exact h
   | inr v=> exact ⟨h.1.symm,(Nat.dist_comm _ _).trans h.2⟩⟩
 loopless:=⟨by intro v; cases v<;> simp [qJB]⟩
noncomputable instance (n:Fin s→ ℕ):xz2 (qn n).Adj:=by
 classical
 exact Classical.decRel _
noncomputable abbrev qLk (n:Fin s→ ℕ) (i:Fin s) (j:Fin (n i+1)):
  (qn n).Adj (qY n i j.castSucc) (qY n i j.succ):=by
 cases j using Fin.cases with
 | zero=> simp [qn,qJB,qY,center]
 | succ j=>
  change i= i∧ Nat.dist j.val (j.val+1)=1
  refine ⟨rfl,?_⟩
  rw [Nat.dist_eq_sub_of_le (Nat.le_succ _)]
  omega
noncomputable abbrev qLt (n:Fin s→ ℕ) (i:Fin s):
  (List.ofFn (qY n i)).IsChain (qn n).Adj:=by
 rw [List.isChain_ofFn]
 intro j hj
 exact qLk n i ⟨j,by omega⟩
def qKP {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i) (i:Fin s):
  Fin (m i+1) ↪ Fin (n i+1):=
 ⟨fun j=> ⟨j.val,lt_of_lt_of_le j.isLt (Nat.add_le_add_right (h i) 1)⟩,
  fun a b hab=> Fin.ext (congrArg (fun j:Fin (n i+1)=> j.val) hab)⟩
def qi {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i):
  qH s m ↪ qH s n:=
 (Function.Embedding.refl Unit).sumMap
  (Function.Embedding.sigmaMap (Function.Embedding.refl (Fin s)) (qKP h))
@[simp] noncomputable abbrev qKI {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i):
  qi h (center s m)= center s n:=rfl
@[simp] noncomputable abbrev qMO {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i)
  (i:Fin s) (j:Fin (m i+1)):
  qi h (Sum.inr ⟨i,j⟩)= Sum.inr ⟨i,qKP h i j⟩:=rfl
@[simp] noncomputable abbrev qLJ (n:Fin s→ ℕ):
  qi (fun i=> le_refl (n i))= Function.Embedding.refl (qH s n):=by
 ext v
 cases v<;> rfl
noncomputable abbrev qKl {m n p:Fin s→ ℕ} (h:∀ i,m i≤ n i) (g:∀ i,n i≤ p i):
  (qi h).trans (qi g)= qi (fun i=> (h i).trans (g i)):=by
 ext v
 cases v<;> rfl
noncomputable abbrev qJi {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i) (u v:qH s m):
  (qn n).Adj (qi h u) (qi h v)↔(qn m).Adj u v:=by
 cases u<;> cases v<;> rfl
def ql {V:Type*} {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i) (f:qH s n→ V):
  qH s m→ V:=f ∘ qi h
@[simp] noncomputable abbrev qJh {V:Type*} (n:Fin s→ ℕ) (f:qH s n→ V):
  ql (fun i=> le_refl (n i)) f= f:=by
 funext v
 simp only [ql,qLJ,Function.Embedding.refl_apply,Function.comp_apply]
noncomputable abbrev qIp {V:Type*} {m n p:Fin s→ ℕ}
  (h:∀ i,m i≤ n i) (g:∀ i,n i≤ p i) (f:qH s p→ V):
  ql h (ql g f)= ql (fun i=> (h i).trans (g i)) f:=by
 have hh:=congrArg (fun e:qH s m ↪ qH s p=> f ∘ e) (qKl h g)
 exact hh
def qCf (n:Fin s→ ℕ):ℕ:=∑ i,n i
def qF (n:Fin s→ ℕ):ℕ:=∑ i,(n i+1)
noncomputable abbrev qHR {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i) (hne:m ≠ n):
  qCf m< qCf n:=by
 classical
 have hex:∃ i,m i< n i:=by
  by_contra he
  apply hne
  funext i
  exact Nat.le_antisymm (h i) (Nat.le_of_not_gt (fun hi=> he ⟨i,hi⟩))
 obtain ⟨i,hi⟩:=hex
 exact Finset.sum_lt_sum (fun j hj=> h j) ⟨i,mem_univ _,hi⟩
noncomputable abbrev qBf (n:Fin s→ ℕ):Function.Injective (leaf s n):=by
 intro i j h
 have hh:(⟨i,Fin.last (n i)⟩:Σ i:Fin s,Fin (n i+1))=⟨j,Fin.last (n j)⟩:=Sum.inr.inj h
 exact congrArg (fun z:Σ i:Fin s,Fin (n i+1)=> z.1) hh
noncomputable def qV (n:Fin s→ ℕ):xz5 (qH s n):=by
 classical
 exact univ.image (leaf s n)
def qe (n:Fin s→ ℕ) (i:Fin s):qH s n:=
 qY n i (Fin.last (n i)).castSucc
noncomputable abbrev qCy (n:Fin s→ ℕ) (i:Fin s):
  (qn n).Adj (qe n i) (leaf s n i):=qLk n i (Fin.last (n i))
def Hom {V:Type*} (H:xz6 V) (n:Fin s→ ℕ) (f:qH s n→ V):Prop:=
 ∀ u v,(qn n).Adj u v→ H.Adj (f u) (f v)
noncomputable abbrev qLW {V:Type*} (H:xz6 V) {m n:Fin s→ ℕ}
  (h:∀ i,m i≤ n i) (f:qH s n→ V) (hf:Hom H n f):
  Hom H m (ql h f):=by
 intro u v huv
 exact hf _ _ ((qJi h u v).mpr huv)
noncomputable abbrev qAn {V:Type*} (H:xz6 V) (n:Fin s→ ℕ)
  (f:qH s n→ V) (hf:Hom H n f) (i:Fin s):
  (List.ofFn (f ∘ qY n i)).IsChain H.Adj:=by
 have hh:=List.isChain_map_of_isChain f (fun u v huv=> hf u v huv) (qLt n i)
 simpa only [List.map_ofFn] using hh
end V7
namespace V7
open Ws
variable {s:ℕ}
noncomputable abbrev qEK {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i)
  (i:Fin s) (a:Fin (m i+2)):
  qi h (qY m i a)=
   qY n i ⟨a.val,by have hi:=h i; omega⟩:=by
 cases a using Fin.cases<;> rfl
end V7
namespace V8
open Finset Ws V7
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qU (n:Fin s→ ℕ) (f:qH s n→ V):Fin s→ V:=fun i=> f (leaf s n i)
noncomputable def qS (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (n:Fin s→ ℕ)
  (F:xz5 (qH s n→ V)) (f:qH s n→ V):ℝ:=
 ∑ g∈ F.filter (fun g=> qU n g= qU n f),qT H.Adj qA D L s n g
noncomputable def qAH (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η:ℕ) (n:Fin s→ ℕ)
  (F:xz5 (qH s n→ V)) (f:qH s n→ V):Prop:=
 f∈ F∧ qS H qA D L n F f< WD.qK η (qF n)
def qBP (n:Fin s→ ℕ) (f:qH s n→ V) (i j:Fin s):Fin 3→ V:=
 Fin.cons (f (Sum.inr ⟨i,0⟩))
  (Fin.cons (f (center s n)) (fun _:Fin 1=> f (Sum.inr ⟨j,0⟩)))
structure qAR (H:xz6 V) [xz2 H.Adj] (qA:V→ Bool)
  (D L:ℝ) (η k:ℕ) (b:Bool) (n:Fin s→ ℕ) (f:qH s n→ V):Prop where
 injective:Function.Injective f
 hom:Hom H n f
 center_color:qA (f (center s n))= b
 leg_paths:∀ i:Fin s,∀ ℓ:ℕ,0< ℓ→ ℓ≤ 2*k→
  ∀ a:ℕ,∀ ha:a+ℓ≤ n i+1,
   WD.qAH H.Adj qA D L η ℓ
    (WD.qE H.Adj qA D L η ℓ)
    (WD.qM (f ∘ qY n i) a ℓ ha)
 center_pairs:∀ i j:Fin s,i ≠ j→
  WD.qAH H.Adj qA D L η 2
   (WD.qE H.Adj qA D L η 2) (qBP n f i j)
noncomputable abbrev qAR.leg_light {H:xz6 V} [xz2 H.Adj]
  {qA:V→ Bool} {D L:ℝ} {η k:ℕ} {b:Bool}
  {n:Fin s→ ℕ} {f:qH s n→ V}
  (hf:qAR H qA D L η k b n f) (i:Fin s) (hn:n i+1≤ 2*k):
  WD.qAH H.Adj qA D L η (n i+1)
   (WD.qE H.Adj qA D L η (n i+1)) (f ∘ qY n i):=by
 have hh:=hf.leg_paths i (n i+1) (by omega) hn 0 (by omega)
 have he:WD.qM (f ∘ qY n i) 0 (n i+1) (by omega)=
   f ∘ qY n i:=by
  funext j
  change f (qY n i ⟨0+j.val,_⟩)= f (qY n i j)
  simp only [Nat.zero_add]
 rwa [he] at hh
noncomputable abbrev qJC (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool)
  {m n:Fin s→ ℕ} (h:∀ i,m i≤ n i) (f:qH s n→ V)
  (hf:qAR H qA D L η k b n f):
  qAR H qA D L η k b m (ql h f):=by
 refine ⟨hf.injective.comp (qi h).injective,
  qLW H h f hf.hom,?_,?_,?_⟩
 ·
  simpa only [ql,Function.comp_apply,qKI] using hf.center_color
 ·
  intro i ℓ hℓ hℓk a ha
  have han:a+ℓ≤ n i+1:=by have hi:=h i; omega
  have hh:=hf.leg_paths i ℓ hℓ hℓk a han
  have he:WD.qM ((ql h f) ∘ qY m i) a ℓ ha=
    WD.qM (f ∘ qY n i) a ℓ han:=by
   funext j
   change f (qi h (qY m i ⟨a+j.val,_⟩))= f (qY n i ⟨a+j.val,_⟩)
   rw [qEK]
  rwa [he]
 ·
  intro i j hij
  exact hf.center_pairs i j hij
noncomputable def qE (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool) (n:Fin s→ ℕ):
  xz5 (qH s n→ V):=by
 classical
 exact univ.filter (fun f=> qAR H qA D L η k b n f∧
  ∀ m:Fin s→ ℕ,∀ h:∀ i,m i≤ n i,m ≠ n→
   qAH H qA D L η m (qE H qA D L η k b m) (ql h f))
termination_by qCf n
decreasing_by all_goals apply qHR<;> assumption
noncomputable abbrev qa (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool)
  (n:Fin s→ ℕ) (f:qH s n→ V):
  f∈ qE H qA D L η k b n↔
   qAR H qA D L η k b n f∧
   ∀ m:Fin s→ ℕ,∀ h:∀ i,m i≤ n i,m ≠ n→
    qAH H qA D L η m (qE H qA D L η k b m) (ql h f):=by
 classical
 rw [qE]
 simp only [mem_filter,mem_univ,true_and]
noncomputable def qg (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool) (n:Fin s→ ℕ):
  xz5 (qH s n→ V):=by
 classical
 exact (qE H qA D L η k b n).filter (fun f=>
  WD.qK η (qF n)≤ 
   qS H qA D L n (qE H qA D L η k b n) f)
noncomputable abbrev qCt (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (n:Fin s→ ℕ)
  (F:xz5 (qH s n→ V)) (f g:qH s n→ V)
  (h:qU n f= qU n g):
  qS H qA D L n F f= qS H qA D L n F g:=by
 unfold qS
 rw [h]
noncomputable abbrev qAt (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool)
  (n:Fin s→ ℕ) (f:qH s n→ V) (hf:f∈ qg H qA D L η k b n):
  (qg H qA D L η k b n).filter (fun g=> qU n g= qU n f)=
   (qE H qA D L η k b n).filter (fun g=> qU n g= qU n f):=by
 classical
 have hh:=(mem_filter.mp hf).2
 ext g
 constructor
 ·
  intro hg
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩
 ·
  intro hg
  obtain ⟨hgood,hkey⟩:=mem_filter.mp hg
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hgood,?_⟩,hkey⟩
  rw [qCt H qA D L n (qE H qA D L η k b n) g f hkey]
  exact hh
noncomputable abbrev qBU (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool)
  (n:Fin s→ ℕ) (f:qH s n→ V) (hf:f∈ qg H qA D L η k b n):
  WD.qK η (qF n)≤ 
   qS H qA D L n (qg H qA D L η k b n) f:=by
 have hh:=(mem_filter.mp hf).2
 unfold qS
 rw [qAt H qA D L η k b n f hf]
 exact hh
noncomputable abbrev qFA (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool):
  ∀ n:Fin s→ ℕ,∀ f:qH s n→ V,qAR H qA D L η k b n f→
   ¬ qAH H qA D L η n (qE H qA D L η k b n) f→
   ∃ m:Fin s→ ℕ,∃ h:∀ i,m i≤ n i,
    ql h f∈ qg H qA D L η k b m:=by
 classical
 have aux:∀ N:ℕ,∀ n:Fin s→ ℕ,qCf n= N→
   ∀ f:qH s n→ V,qAR H qA D L η k b n f→
   ¬ qAH H qA D L η n (qE H qA D L η k b n) f→
   ∃ m:Fin s→ ℕ,∃ h:∀ i,m i≤ n i,
    ql h f∈ qg H qA D L η k b m:=by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih=>
   intro n hn f hallowed hbad
   by_cases hgood:f∈ qE H qA D L η k b n
   ·
    have hh:WD.qK η (qF n)≤ 
      qS H qA D L n (qE H qA D L η k b n) f:=by
     by_contra h
     exact hbad ⟨hgood,lt_of_not_ge h⟩
    refine ⟨n,fun i=> le_refl (n i),?_⟩
    rw [qJh]
    exact mem_filter.mpr ⟨hgood,hh⟩
   ·
    have hproper:¬ (∀ m:Fin s→ ℕ,∀ h:∀ i,m i≤ n i,m ≠ n→
      qAH H qA D L η m (qE H qA D L η k b m) (ql h f)):=by
     intro h
     exact hgood ((qa H qA D L η k b n f).mpr ⟨hallowed,h⟩)
    push_neg at hproper
    obtain ⟨m,hm,hmne,hnot⟩:=hproper
    have hlt:qCf m< N:=by simpa only [hn] using qHR hm hmne
    obtain ⟨p,hp,hheavy⟩:=ih (qCf m) hlt m rfl (ql hm f)
     (qJC H qA D L η k b hm f hallowed) hnot
    refine ⟨p,fun i=> (hp i).trans (hm i),?_⟩
    rw [qIp] at hheavy
    exact hheavy
 intro n f hallowed hbad
 exact aux (qCf n) n rfl f hallowed hbad
end V8
namespace V9
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qKE (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (η n:ℕ) (p:Fin (n+1)→ V)
  (hp:WD.qAH R qA D L η n (WD.qE R qA D L η n) p)
  (ℓ a:ℕ) (hℓ:0< ℓ) (ha:a+ℓ≤ n):
  WD.qAH R qA D L η ℓ (WD.qE R qA D L η ℓ)
   (WD.qM p a ℓ ha):=by
 by_cases he:ℓ= n
 ·
  subst ℓ
  have ha0:a=0:=by omega
  subst a
  have hid:WD.qM p 0 n ha= p:=by
   funext j
   simp only [WD.qM,Nat.zero_add]
  simpa only [hid] using hp
 ·
  have hlt:ℓ< n:=by omega
  have hh:=(WD.qa R qA D L η n p).mp hp.1
  exact hh.2.2 ⟨ℓ,hlt⟩ hℓ ⟨a,by omega⟩ ha
noncomputable abbrev qKk (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (b:Bool)
  (n:Fin s→ ℕ) (f:qH s n→ V) (hinj:Function.Injective f) (hhom:Hom H n f)
  (hb:qA (f (center s n))= b)
  (hlegs:∀ i,WD.qAH H.Adj qA D L η (n i+1)
   (WD.qE H.Adj qA D L η (n i+1)) (f ∘ qY n i))
  (hpairs:∀ i j,i ≠ j→ WD.qAH H.Adj qA D L η 2
   (WD.qE H.Adj qA D L η 2) (qBP n f i j)):
  qAR H qA D L η k b n f:=by
 refine ⟨hinj,hhom,hb,?_,hpairs⟩
 intro i ℓ hℓ hℓk a ha
 exact qKE H.Adj qA D L η (n i+1) (f ∘ qY n i) (hlegs i) ℓ a hℓ ha
end V9
namespace VA
open Finset
variable {A I:Type*} [xz1 A] [xz4 I]
 {B:I→ Type*} [∀ i,xz1 (B i)]
noncomputable abbrev qAu (F:xz5 A) (U:∀ i,xz5 (B i))
  (part:A→∀ i,B i) (w:A→ ℝ) (u:∀ i,B i→ ℝ)
  (hu:∀ i b,0≤ u i b) (hpart:∀ a∈ F,∀ i,part a i∈ U i)
  (hinj:Set.InjOn part F) (hsplit:∀ a∈ F,w a≤ ∏ i,u i (part a i)):
  (∑ a∈ F,w a)≤ ∏ i,∑ b∈ U i,u i b:=by
 classical
 calc
  (∑ a∈ F,w a)≤ ∑ a∈ F,∏ i,u i (part a i):=sum_le_sum hsplit
  _=∑ p∈ F.image part,∏ i,u i (p i):=(Finset.sum_image (f:=fun p:∀ i,B i=> ∏ i,u i (p i)) hinj).symm
  _≤ ∑ p∈ Fintype.piFinset U,∏ i,u i (p i):=by
   apply sum_le_sum_of_subset_of_nonneg
   ·
    intro p hp
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    exact Fintype.mem_piFinset.mpr (hpart a ha)
   ·
    intro p hp hnot
    exact prod_nonneg (fun i hi=> hu i (p i))
  _=_:=(Finset.prod_univ_sum U u).symm
end VA
namespace VB
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qW (n:Fin s→ ℕ) (f:qH s n→ V) (i:Fin s):Fin (n i+2)→ V:=
 f ∘ qY n i
@[simp] noncomputable abbrev qBL (n:Fin s→ ℕ) (f:qH s n→ V) (i:Fin s):
  qW n f i 0= f (center s n):=rfl
@[simp] noncomputable abbrev qCJ (n:Fin s→ ℕ) (f:qH s n→ V) (i:Fin s):
  qW n f i (Fin.last (n i+1))= f (leaf s n i):=rfl
noncomputable abbrev qBB (n:Fin s→ ℕ) (F:xz5 (qH s n→ V)) (x:V)
  (hx:∀ f∈ F,f (center s n)= x):Set.InjOn (qW (V:=V) n) (F:Set (qH s n→ V)):=by
 intro f hf g hg heq
 funext v
 cases v with
 | inl a=>
  cases a
  exact (hx f hf).trans (hx g hg).symm
 | inr ij=>
  obtain ⟨i,j⟩:=ij
  exact congrFun (congrFun heq i) j.succ
noncomputable abbrev qAE (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:Fin s→ ℕ) (f:qH s n→ V):
  qT R qA D L s n f=
   (qI D L (qA (f (center s n))) / (degree R (f (center s n)):ℝ))^(s-1)*
    ∏ i,qB R qA D L (n i+1) (qW n f i):=rfl
noncomputable abbrev qEw (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hdeg:∀ x,0< degree R x)
  (hmin:∀ x,qI D L (qA x)≤ (degree R x:ℝ))
  (n:Fin s→ ℕ) (f:qH s n→ V):
  qT R qA D L s n f≤ ∏ i,qB R qA D L (n i+1) (qW n f i):=by
 rw [qAE]
 have hq:qI D L (qA (f (center s n))) / (degree R (f (center s n)):ℝ)≤ 1:=
  (div_le_one (by exact_mod_cast hdeg _)).mpr (hmin _)
 have hqn:0≤ qI D L (qA (f (center s n))) / (degree R (f (center s n)):ℝ):=
  div_nonneg (qf D L hD hL _).le (xt0 _)
 exact mul_le_of_le_one_left (prod_nonneg (fun i hi=>
  qP R qA D L hD hL (n i+1) _ _)) (pow_le_one₀ hqn hq)
noncomputable abbrev qGu (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hdeg:∀ x,0< degree H.Adj x)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (b:Bool) (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (F:xz5 (qH s n→ V))
  (hgood:F⊆ qE H qA D L η k b n)
  (x:V) (z:Fin s→ V)
  (hx:∀ f∈ F,f (center s n)= x)
  (hz:∀ f∈ F,qU n f= z):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   ∏ i,WD.qK η (n i+1):=by
 classical
 let U:=fun i:Fin s=> (WD.qE H.Adj qA D L η (n i+1)).filter
  (fun p=> p 0= x∧ p (Fin.last (n i+1))= z i)
 have hlight:∀ f∈ F,∀ i:Fin s,
   WD.qAH H.Adj qA D L η (n i+1)
    (WD.qE H.Adj qA D L η (n i+1)) (qW n f i):=by
  intro f hf i
  have ha:=((qa H qA D L η k b n f).mp (hgood hf)).1
  exact ha.leg_light i (hn i)
 have hpart:∀ f∈ F,∀ i,qW n f i∈ U i:=by
  intro f hf i
  apply mem_filter.mpr
  refine ⟨(hlight f hf i).1,?_,?_⟩
  ·
   simpa only [qBL] using hx f hf
  ·
   simpa only [qCJ,qU] using congrFun (hz f hf) i
 have hU (hF:F.Nonempty):∀ i,
   (∑ p∈ U i,qB H.Adj qA D L (n i+1) p)≤ 
    WD.qK η (n i+1):=by
  intro i
  obtain ⟨f,hf⟩:=hF
  have hl:=(hlight f hf i).2.le
  have hends:=(mem_filter.mp (hpart f hf i)).2
  unfold WD.qS at hl
  simpa only [U,hends.1,hends.2] using hl
 by_cases hF:F.Nonempty
 ·
  calc
   (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
     ∏ i,∑ p∈ U i,qB H.Adj qA D L (n i+1) p:=
    VA.qAu F U (qW n) _ _
     (fun i p=> qP H.Adj qA D L hD hL _ _ _) hpart
     (qBB n F x hx)
     (fun f hf=> qEw H.Adj qA D L hD hL hdeg hmin n f)
   _≤ _:=Finset.prod_le_prod (fun i hi=> xt4 (fun p hp=>
    qP H.Adj qA D L hD hL _ _ _)) (fun i hi=> hU hF i)
 ·
  rw [not_nonempty_iff_eq_empty.mp hF]
  simpa only [sum_empty] using prod_nonneg (fun i hi=>
   WN.qh η (n i+1))
end VB
namespace VC
open Finset V7 WD
variable {s:ℕ}
noncomputable abbrev qJI (hs:2≤ s) (i:Fin s):∃ j:Fin s,j ≠ i:=by
 by_cases hi:i.val=0
 ·
  refine ⟨⟨1,by omega⟩,?_⟩
  intro h
  have hh:=congrArg Fin.val h
  simp only [Fin.val_mk] at hh
  omega
 ·
  refine ⟨⟨0,by omega⟩,?_⟩
  intro h
  have hh:=congrArg Fin.val h
  simp only [Fin.val_mk] at hh
  omega
noncomputable abbrev qFb (a:Fin s→ ℕ) (hs:2≤ s) (ha:∀ i,0< a i):
  (∑ i,a i*a i)+2≤ (∑ i,a i)*(∑ i,a i):=by
 have hp:∀ i,a i+1≤ ∑ j,a j:=by
  intro i
  obtain ⟨j,hji⟩:=qJI hs i
  have hh:=Finset.sum_le_sum_of_subset (f:=a) (Finset.subset_univ ({i,j}:xz5 (Fin s)))
  have hsum:a i+a j≤ ∑ j,a j:=by
   simpa only [Finset.sum_pair hji.symm] using hh
  have haj:=ha j
  omega
 have htwo:2≤ ∑ i,a i:=by
  have hh:=hp ⟨0,by omega⟩
  have h0:=ha ⟨0,by omega⟩
  omega
 have hh:=Finset.sum_le_sum (s:=(univ:xz5 (Fin s)))
  (fun i hi=> Nat.mul_le_mul_left (a i) (hp i))
 simp only [mul_add,mul_one,Finset.sum_add_distrib,← Finset.sum_mul] at hh
 omega
noncomputable abbrev qLR (η:ℕ) (hη:1≤ η) (n:Fin s→ ℕ) (hs:2≤ s):
  (∏ i,qK η (n i+1))≤ (η:ℝ)^((qF n)*(qF n)-2):=by
 have hh:=qFb (fun i=> n i+1) hs (fun i=> by omega)
 have hexp:(∑ i,(n i+1)*(n i+1))≤ qF n*qF n - 2:=by
  dsimp only [qF]
  omega
 unfold qK
 rw [Finset.prod_pow_eq_pow_sum]
 exact pow_le_pow_right₀ (by exact_mod_cast hη) hexp
end VC
namespace VD
open Finset W8 Ws V7 VB
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qCn (n:Fin s→ ℕ) (i:Fin s) (j:Fin (n i)):qH s n:=
 Sum.inr ⟨i,j.castSucc⟩
noncomputable abbrev qCN (n:Fin s→ ℕ) (i:Fin s):center s n ≠ leaf s n i:=by
 intro h
 cases h
noncomputable abbrev qHy (n:Fin s→ ℕ) (i l:Fin s) (j:Fin (n i)):
  qCn n i j ≠ leaf s n l:=by
 intro h
 have hi:=congrArg (Sum.elim (fun _:Unit=> 0)
  (fun z:Σ i:Fin s,Fin (n i+1)=> z.1.val)) h
 change i.val= l.val at hi
 have hil:i= l:=Fin.ext hi
 subst l
 have hj:=congrArg (Sum.elim (fun _:Unit=> 0)
  (fun z:Σ i:Fin s,Fin (n i+1)=> z.2.val)) h
 change j.val= n i at hj
 omega
noncomputable abbrev qCo (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (p:Fin (n+2)→ V) (hp:(List.ofFn p).IsChain R):
  qB R qA D L (n+1) p=
   ∏ j:Fin n,qI D L (qA (p ⟨j.val+1,by omega⟩)) /
    (degree R (p ⟨j.val+1,by omega⟩):ℝ):=by
 cases n with
 | zero=>
  rw [WN.qAM R qA hdeg D L hD hL 1 (by omega)]
  unfold qD
  rw [if_pos hp]
  simp only [List.ofFn_succ,List.ofFn_zero,List.tail_cons,List.dropLast_singleton,
   List.map_nil,List.prod_nil,Fin.prod_univ_zero]
 | succ n=>
  rw [WH.qAv R qA hdeg D L hD hL n p hp,
   List.map_ofFn,List.prod_ofFn]
  rfl
noncomputable abbrev qAv (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:Fin s→ ℕ) (f:qH s n→ V) (hf:Hom H n f):
  qT H.Adj qA D L s n f=
   (qI D L (qA (f (center s n))) / (degree H.Adj (f (center s n)):ℝ))^(s-1)*
    ∏ i:Fin s,∏ j:Fin (n i),
     qI D L (qA (f (qCn n i j))) / (degree H.Adj (f (qCn n i j)):ℝ):=by
 rw [qAE]
 apply congrArg (fun t:ℝ=>
  (qI D L (qA (f (center s n))) / (degree H.Adj (f (center s n)):ℝ))^(s-1)*t)
 apply Finset.prod_congr rfl
 intro i hi
 have hh:=qCo H.Adj qA hdeg D L hD hL (n i) (qW n f i)
  (qAn H n f hf i)
 exact hh
noncomputable abbrev qAb (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:Fin s→ ℕ) (a:Fin s) (f g:qH s n→ V)
  (hf:Hom H n f) (hg:Hom H n g)
  (hkey:WF.qAF (leaf s n a) f=
   WF.qAF (leaf s n a) g):
  qT H.Adj qA D L s n f= qT H.Adj qA D L s n g:=by
 rw [qAv H qA hdeg D L hD hL n f hf,
  qAv H qA hdeg D L hD hL n g hg]
 have hc:f (center s n)= g (center s n):=congrFun hkey ⟨_,qCN n a⟩
 rw [hc]
 congr 1
 apply Finset.prod_congr rfl
 intro i hi
 apply Finset.prod_congr rfl
 intro j hj
 have he:f (qCn n i j)= g (qCn n i j):=
  congrFun hkey ⟨_,qHy n i a j⟩
 rw [he]
noncomputable abbrev qFU (n:Fin s→ ℕ) (i:Fin s):qe n i ≠ leaf s n i:=by
 have he:qY n i (Fin.last (n i)).castSucc ≠
   qY n i (Fin.last (n i+1)):=
  fun h=> Fin.castSucc_ne_last _ (qAg n i h)
 exact he
noncomputable abbrev qIU (n:Fin s→ ℕ) (i:Fin s) (hni:n i=0):qe n i= center s n:=by
 have he:(Fin.last (n i)).castSucc=(0:Fin (n i+2)):=by
  apply Fin.ext
  simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,hni]
 rw [qe,he]
 rfl
noncomputable abbrev qFV (n:Fin s→ ℕ) (i:Fin s) (m:ℕ) (hni:n i= m+1):
  qe n i= Sum.inr ⟨i,⟨m,by omega⟩⟩:=by
 have he:(Fin.last (n i)).castSucc=(⟨m,by omega⟩:Fin (n i+1)).succ:=by
  apply Fin.ext
  simp only [Fin.val_castSucc,Fin.val_last,Fin.val_succ,Fin.val_mk]
  omega
 rw [qe,he]
 rfl
noncomputable abbrev qDi (n:Fin s→ ℕ) (i:Fin s) (v:qH s n):
  (qn n).Adj v (leaf s n i)↔ v= qe n i:=by
 cases v with
 | inl u=>
  cases u
  change n i=0↔ center s n= qe n i
  constructor
  ·
   intro hi
   exact (qIU n i hi).symm
  ·
   intro he
   by_contra hn
   let m:=n i-1
   have hni:n i= m+1:=by dsimp only [m]; omega
   rw [qFV n i m hni] at he
   cases he
 | inr ij=>
  obtain ⟨j,a⟩:=ij
  constructor
  ·
   intro hh
   have hij:j= i:=hh.1
   subst j
   have hd:Nat.dist a.val (n i)=1:=hh.2
   rw [Nat.dist_eq_sub_of_le (by omega:a.val≤ n i)] at hd
   let m:=n i-1
   have hni:n i= m+1:=by dsimp only [m]; omega
   have hav:a.val= m:=by dsimp only [m]; omega
   rw [qFV n i m hni]
   exact congrArg (fun b:Fin (n i+1)=> (Sum.inr ⟨i,b⟩:qH s n)) (Fin.ext hav)
  ·
   intro hv
   rw [hv]
   exact qCy n i
noncomputable abbrev qLi (H:xz6 V) (n:Fin s→ ℕ) (i:Fin s)
  (f:qH s n→ V) (hf:Hom H n f) (v:V)
  (hv:H.Adj (f (qe n i)) v):Hom H n (Function.update f (leaf s n i) v):=by
 classical
 intro a b hab
 by_cases ha:a= leaf s n i
 ·
  subst a
  have hb:b= qe n i:=(qDi n i b).mp ((qn n).adj_symm hab)
  subst b
  simpa only [Function.update_self,Function.update_of_ne (qFU n i)] using H.adj_symm hv
 ·
  by_cases hb:b= leaf s n i
  ·
   subst b
   have hap:a= qe n i:=(qDi n i a).mp hab
   subst a
   simpa only [Function.update_self,Function.update_of_ne (qFU n i)] using hv
  ·
   simpa only [Function.update_of_ne ha,Function.update_of_ne hb] using hf a b hab
noncomputable def qG (H:xz6 V) (qA:V→ Bool) (b:Bool) (n:Fin s→ ℕ):
  xz5 (qH s n→ V):=by
 classical
 exact univ.filter (fun f=> Hom H n f∧ qA (f (center s n))= b)
noncomputable abbrev qBi (H:xz6 V) (qA:V→ Bool) (b:Bool)
  (n:Fin s→ ℕ) (i:Fin s) (f:qH s n→ V)
  (hf:f∈ qG H qA b n) (v:V) (hv:H.Adj (f (qe n i)) v):
  Function.update f (leaf s n i) v∈ qG H qA b n:=by
 classical
 obtain ⟨hh,hc⟩:=(mem_filter.mp hf).2
 exact mem_filter.mpr ⟨mem_univ _,qLi H n i f hh v hv,
  by simpa only [Function.update_of_ne (qCN n i)] using hc⟩
end VD
namespace VE
open Finset W8 Ws V7
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qJU (n:Fin s→ ℕ):qH s n→ qH s n
 | .inl _=> center s n
 | .inr ⟨i,_⟩=> qe n i
def qAr (H:xz6 V) [xz2 H.Adj] (n:Fin s→ ℕ)
  (a:qH s n) (f:qH s n→ V):xz5 V:=
 univ.filter (H.Adj (f (qJU n a)))
noncomputable abbrev qEQ (H:xz6 V) [xz2 H.Adj] (n:Fin s→ ℕ)
  (a:qH s n) (f:qH s n→ V):
  (qAr H n a f).card= degree H.Adj (f (qJU n a)):=rfl
noncomputable abbrev qBz (n:Fin s→ ℕ) (f g:qH s n→ V):
  W7.qU (qV n) f= W7.qU (qV n) g↔
   V8.qU n f= V8.qU n g:=by
 classical
 constructor
 ·
  intro h
  funext i
  exact congrFun h ⟨leaf s n i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
 ·
  intro h
  funext a
  obtain ⟨i,hi,heq⟩:=mem_image.mp a.property
  have hh:=congrFun h i
  change f a.val= g a.val
  rw [← heq]
  exact hh
noncomputable abbrev qAX (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (δ η:ℕ) (hδ:0< δ) (hmin:∀ x,δ≤ degree H.Adj x)
  (n:Fin s→ ℕ) (b:Bool) (F:xz5 (qH s n→ V))
  (hF:F⊆ VD.qG H qA b n):
  ∃ P⊆ F,
   W0.mass (qT H.Adj qA D L s n) F - 2*
    ((Fintype.card (xz5 (qH s n) × qH s n):ℝ)*((η:ℝ) / δ)*
     W0.mass (qT H.Adj qA D L s n)
      (VD.qG H qA b n))≤ 
    W0.mass (qT H.Adj qA D L s n) P∧
   W4.qAJ η P (qV n)∧
   ∀ f∈ P,
    W0.mass (qT H.Adj qA D L s n)
     (F.filter (fun g=> V8.qU n g= V8.qU n f))≤ 
     2*W0.mass (qT H.Adj qA D L s n)
      (P.filter (fun g=> V8.qU n g= V8.qU n f)):=by
 classical
 have hw:∀ f:qH s n→ V,0≤ qT H.Adj qA D L s n f:=by
  intro f
  exact Wr.qj H.Adj qA D L hD hL s n _ _
 obtain ⟨P,hPF,hmass,hrestore,hfiber⟩:=WG.qDm
  (VD.qG H qA b n) F hF (qV n)
  (qT H.Adj qA D L s n) hw η δ hδ (qAr H n)
  (by
   intro a ha f hf
   rw [qEQ]
   exact hmin _)
  (by
   intro a ha f hf v hv
   obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
   exact VD.qBi H qA b n i f hf v
    (mem_filter.mp hv).2)
  (by
   intro a ha f hf g hg heq
   obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
   exact VD.qAb H qA hdeg D L hD hL n i f g
    (mem_filter.mp hf).2.1 (mem_filter.mp hg).2.1 heq)
 refine ⟨P,hPF,hmass,hrestore,?_⟩
 intro f hf
 have hh:=hfiber (W7.qU (qV n) f)
  ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩
 simpa only [W0.qb,qBz] using hh
noncomputable abbrev qDt (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:Fin s→ ℕ) (b:Bool):
  W0.mass (qT H.Adj qA D L s n)
   (VD.qG H qA b n)≤ 
  W0.mass (qT H.Adj qA D L s n) (qd s n qA b):=by
 classical
 apply W0.qFm
 ·
  intro f
  exact Wr.qj H.Adj qA D L hD hL s n _ _
 ·
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.2⟩
end VE
namespace VF
open Finset Ws V7
variable {s:ℕ} {V:Type*}
def cut (n:Fin s→ ℕ) (i:Fin s) (a:ℕ):Fin s→ ℕ:=Function.update n i a
noncomputable abbrev qDr (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  ∀ j,cut n i a j≤ n j:=by
 intro j
 by_cases hj:j= i
 ·
  subst j; simpa only [cut,Function.update_self] using ha
 ·
  simp only [cut,Function.update_of_ne hj,le_refl]
noncomputable abbrev qML (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a< n i):cut n i a ≠ n:=by
 intro h
 have hh:=congrFun h i
 simp only [cut,Function.update_self] at hh
 omega
def qFi (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):qH s n:=
 Sum.inr ⟨i,⟨a,by omega⟩⟩
def qAL (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  Fin (n i - a+1) ↪ qH s n where
 toFun j:=Sum.inr ⟨i,⟨a+j.val,by omega⟩⟩
 inj':=by
  intro j l h
  have hh:=congrArg (Sum.elim (fun _:Unit=> 0)
   (fun z:Σ i:Fin s,Fin (n i+1)=> z.2.val)) h
  change a+j.val= a+l.val at hh
  apply Fin.ext
  omega
@[simp] noncomputable abbrev qLw (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  qAL n i a ha 0= qFi n i a ha:=by
 rfl
@[simp] noncomputable abbrev qLv (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  qAL n i a ha (Fin.last (n i-a))= leaf s n i:=by
 apply congrArg (fun b:Fin (n i+1)=> (Sum.inr ⟨i,b⟩:qH s n))
 apply Fin.ext
 change a+(n i-a)= n i
 omega
@[simp] noncomputable abbrev qIJ (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  qi (qDr n i a ha) (leaf s (cut n i a) i)= qFi n i a ha:=by
 apply congrArg (fun b:Fin (n i+1)=> (Sum.inr ⟨i,b⟩:qH s n))
 apply Fin.ext
 change cut n i a i= a
 exact Function.update_self _ _ _
noncomputable abbrev qHS (n:Fin s→ ℕ) (i j:Fin s) (a:ℕ) (ha:a≤ n i) (hj:j ≠ i):
  qi (qDr n i a ha) (leaf s (cut n i a) j)= leaf s n j:=by
 apply congrArg (fun b:Fin (n j+1)=> (Sum.inr ⟨j,b⟩:qH s n))
 apply Fin.ext
 change cut n i a j= n j
 exact Function.update_of_ne hj _ _
noncomputable abbrev qIv (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  Function.Injective (fun f:qH s n→ V=>
   (ql (qDr n i a ha) f,f ∘ qAL n i a ha)):=by
 intro f g h
 have hl:=congrArg Prod.fst h
 have hr:=congrArg Prod.snd h
 funext v
 cases v with
 | inl u=>
  cases u
  exact congrFun hl (center s (cut n i a))
 | inr ij=>
  obtain ⟨j,b⟩:=ij
  by_cases hj:j= i
  ·
   subst j
   by_cases hb:b.val≤ a
   ·
    let c:Fin (cut n i a i+1):=⟨b.val,by simp only [cut,Function.update_self]; omega⟩
    have hh:=congrFun hl (Sum.inr ⟨i,c⟩)
    exact hh
   ·
    let c:Fin (n i-a+1):=⟨b.val-a,by omega⟩
    have hh:=congrFun hr c
    have hidx:a+(b.val-a)= b.val:=by omega
    change f (Sum.inr ⟨i,⟨a+(b.val-a),_⟩⟩)= g (Sum.inr ⟨i,⟨a+(b.val-a),_⟩⟩) at hh
    simpa only [hidx] using hh
  ·
   let c:Fin (cut n i a j+1):=⟨b.val,by
    simpa only [cut,Function.update_of_ne hj] using b.isLt⟩
   exact congrFun hl (Sum.inr ⟨j,c⟩)
noncomputable abbrev qHA (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a≤ n i):
  qF (cut n i a)+(n i-a)= qF n:=by
 classical
 have hm:=Finset.sum_erase_add (univ:xz5 (Fin s)) (fun j=> cut n i a j+1) (mem_univ i)
 have hn:=Finset.sum_erase_add (univ:xz5 (Fin s)) (fun j=> n j+1) (mem_univ i)
 have he:(∑ j∈(univ:xz5 (Fin s)).erase i,(cut n i a j+1))=
   ∑ j∈(univ:xz5 (Fin s)).erase i,(n j+1):=by
  apply xt3 rfl
  intro j hj
  simp only [cut,Function.update_of_ne (mem_erase.mp hj).1]
 rw [he] at hm
 have hci:cut n i a i= a:=Function.update_self _ _ _
 rw [hci] at hm
 unfold qF
 omega
end VF
namespace VG
open Finset W8
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qKM (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ)) (n:ℕ) (x:V):
  (∑ f:Fin n→ V,if ¬ Function.Injective (Fin.cons x f) then
   qR R qA D L x f else 0)≤ 
   (degree R x:ℝ)*qN D L n (qA x)*((n:ℝ)*n/d):=by
 classical
 let C:ℝ:=(degree R x:ℝ)*qN D L n (qA x)
 have hC:0≤ C:=xt5 (xt0 _) (qBE D L hD hL _ _).le
 have hlo:=W1.qCu (qAD R) (qCS R)
  (qCT R hdeg) d hd (qEA R d hd hmin) n ∅ x
 simp only [card_empty,Nat.cast_zero,zero_add] at hlo
 have hpoint:∀ f:Fin n→ V,
   (if ¬ Function.Injective (Fin.cons x f) then qR R qA D L x f else 0)≤ 
    qR R qA D L x f -
     (if W1.qAC ∅ x f then qR R qA D L x f else 0):=by
  intro f
  by_cases hi:Function.Injective (Fin.cons x f)
  ·
   simp only [hi,not_true_eq_false,if_false]
   by_cases hf:W1.qAC ∅ x f= true
   ·
    simp only [if_pos hf,sub_self,le_refl]
   ·
    simpa only [if_neg hf,sub_zero] using qP R qA D L hD hL n x f
  ·
   have hf:W1.qAC ∅ x f ≠ true:=by
    intro h
    exact hi (W1.qBr n ∅ x f h).1
   simp only [if_pos hi,if_neg hf,sub_zero,le_refl]
 calc
  _≤ ∑ f:Fin n→ V,(qR R qA D L x f -
    (if W1.qAC ∅ x f then qR R qA D L x f else 0)):=
   sum_le_sum (fun f hf=> hpoint f)
  _= C - C*W1.qk (qAD R) n ∅ x:=by
   rw [sum_sub_distrib,qAc R qA hcolor hdeg D L,
    qDo R qA hcolor hdeg D L]
  _= C*(1-W1.qk (qAD R) n ∅ x):=by ring
  _≤ C*((n:ℝ)*n/d):=xt1 (by linarith only [hlo]) hC
noncomputable def qFg (qA:V→ Bool) (n:ℕ) (b:Bool):xz5 (Fin (n+1)→ V):=by
 classical
 exact univ.filter (fun f=> qA (f 0)= b∧¬ Function.Injective f)
noncomputable abbrev qHk (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hcolor:∀ x y,R x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree R x:ℝ)) (n:ℕ) (b:Bool):
  (∑ f∈ qFg qA n b,qB R qA D L n f)≤ 
   (qN D L n b*∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ))*((n:ℝ)*n/d):=by
 classical
 have he:(∑ f∈ qFg qA n b,qB R qA D L n f)=
   ∑ x∈ univ.filter (fun x=> qA x= b),∑ f:Fin n→ V,
    if ¬ Function.Injective (Fin.cons x f) then qR R qA D L x f else 0:=by
  unfold qFg
  rw [Finset.sum_filter,W1.qBV,Finset.sum_filter]
  apply xt3 rfl
  intro x hx
  by_cases hc:qA x= b
  ·
   simp only [Fin.cons_zero,qB,Fin.tail_cons,hc,true_and,ite_true]
  ·
   simp only [Fin.cons_zero,qB,Fin.tail_cons,hc,false_and,ite_false,sum_const_zero]
 rw [he]
 calc
  _≤ ∑ x∈ univ.filter (fun x=> qA x= b),
    (degree R x:ℝ)*qN D L n b*((n:ℝ)*n/d):=by
   apply sum_le_sum
   intro x hx
   have hh:=qKM R qA hcolor hdeg D L hD hL d hd hmin n x
   rwa [(mem_filter.mp hx).2] at hh
  _=_:=by
   simp only [← Finset.sum_mul]
   ring
end VG
namespace VH
open Finset W8 Ws V7
 VB VF
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qGg (n a:ℕ) (ha:a< n) (p:Fin (n+2)→ V):Fin (a+2)→ V:=
 fun j=> p ⟨j.val,by omega⟩
def qGn (n a:ℕ) (ha:a< n) (p:Fin (n+2)→ V):Fin (n-a+1)→ V:=
 fun j=> p ⟨a+j.val+1,by omega⟩
noncomputable abbrev qCa (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) {n m:ℕ} (h:n= m)
  (p:Fin (n+1)→ V) (q:Fin (m+1)→ V)
  (hp:∀ j:Fin (n+1),p j= q ⟨j.val,by rw [← h]; exact j.isLt⟩):
  qB R qA D L n p= qB R qA D L m q:=by
 subst m
 have he:p= q:=funext hp
 rw [he]
noncomputable abbrev qLd (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree R x:ℝ))
  (n a:ℕ) (ha:a< n) (p:Fin (n+2)→ V):
  qB R qA D L (n+1) p≤ 
   qB R qA D L (a+1) (qGg n a ha p)*
    qB R qA D L (n-a) (qGn n a ha p):=by
 obtain ⟨b,hb⟩:∃ b,n=(a+1)+b:=⟨n-(a+1),by omega⟩
 subst n
 have hsub:(a+1+b)-a= b+1:=by omega
 have hh:=WN.qDT R qA hdeg D L hD hL hmin
  (a+1) (b+1) (by omega) (by omega) p
 have hleft:qGg (a+1+b) a ha p=
   WD.qM p 0 (a+1) (by omega):=by
  funext j
  apply congrArg p
  apply Fin.ext
  change j.val=0+j.val
  omega
 have hright:qB R qA D L (a+1+b-a) (qGn (a+1+b) a ha p)=
   qB R qA D L (b+1) (WD.qM p (a+1) (b+1) (by omega)):=by
  apply qCa R qA D L hsub
  intro j
  apply congrArg p
  apply Fin.ext
  change a+j.val+1=(a+1)+j.val
  omega
 rw [hleft,hright]
 exact hh
noncomputable abbrev qKL (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a< n i)
  (f:qH s n→ V):
  qGn (n i) a ha (qW n f i)= f ∘ qAL n i a ha.le:=by
 funext j
 rfl
noncomputable abbrev qHT (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:Fin s→ ℕ) (i:Fin s)
  (a:ℕ) (ha:a< n i) (f:qH s n→ V):
  qB R qA D L (cut n i a i+1)
   (qW (cut n i a) (ql (qDr n i a ha.le) f) i)=
  qB R qA D L (a+1) (qGg (n i) a ha (qW n f i)):=by
 apply qCa R qA D L (by simp only [cut,Function.update_self])
 intro j
 cases j using Fin.cases<;> rfl
noncomputable abbrev qIG (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) (n:Fin s→ ℕ) (i j:Fin s)
  (a:ℕ) (ha:a≤ n i) (hji:j ≠ i) (f:qH s n→ V):
  qB R qA D L (cut n i a j+1)
   (qW (cut n i a) (ql (qDr n i a ha) f) j)=
  qB R qA D L (n j+1) (qW n f j):=by
 apply qCa R qA D L (by simp only [cut,Function.update_of_ne hji])
 intro b
 cases b using Fin.cases<;> rfl
noncomputable abbrev qKu (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hdeg:∀ x,0< degree R x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree R x:ℝ))
  (n:Fin s→ ℕ) (i:Fin s) (a:ℕ) (ha:a< n i) (f:qH s n→ V):
  qT R qA D L s n f≤ 
   qT R qA D L s (cut n i a) (ql (qDr n i a ha.le) f)*
    qB R qA D L (n i-a) (f ∘ qAL n i a ha.le):=by
 classical
 rw [qAE,qAE]
 have hc:ql (qDr n i a ha.le) f (center s (cut n i a))= f (center s n):=rfl
 rw [hc]
 have hfront:=Finset.mul_prod_erase (univ:xz5 (Fin s))
  (fun j=> qB R qA D L (n j+1) (qW n f j)) (mem_univ i)
 have hcut:=Finset.mul_prod_erase (univ:xz5 (Fin s))
  (fun j=> qB R qA D L (cut n i a j+1)
   (qW (cut n i a) (ql (qDr n i a ha.le) f) j)) (mem_univ i)
 rw [← hfront,← hcut,qHT R qA D L n i a ha f]
 have he:(∏ j∈(univ:xz5 (Fin s)).erase i,
   qB R qA D L (cut n i a j+1)
    (qW (cut n i a) (ql (qDr n i a ha.le) f) j))=
   ∏ j∈(univ:xz5 (Fin s)).erase i,
    qB R qA D L (n j+1) (qW n f j):=by
  apply Finset.prod_congr rfl
  intro j hj
  exact qIG R qA D L n i j a ha.le (mem_erase.mp hj).1 f
 rw [he]
 have hsplit:=qLd R qA hdeg D L hD hL hmin (n i) a ha (qW n f i)
 rw [qKL] at hsplit
 have hq:0≤ (qI D L (qA (f (center s n))) /
   (degree R (f (center s n)):ℝ))^(s-1):=by
  apply pow_nonneg
  exact div_nonneg (qf D L hD hL _).le (xt0 _)
 have hp:0≤ ∏ j∈(univ:xz5 (Fin s)).erase i,
   qB R qA D L (n j+1) (qW n f j):=
  prod_nonneg (fun j hj=> qP R qA D L hD hL _ _ _)
 have hh:=xt1 (xt2 hsplit hp) hq
 simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
end VH
namespace VI
open Finset W8 Ws V7 V8
 VF VH
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qJF (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (b:Bool) (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (i:Fin s) (a:ℕ) (ha:a< n i)
  (F:xz5 (qH s n→ V)) (hgood:F⊆ qE H qA D L η k b n)
  (z:Fin s→ V) (v:V) (hz:∀ f∈ F,qU n f= z)
  (hv:∀ f∈ F,f (qFi n i a ha.le)= v):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   WD.qK η (qF (cut n i a))*
    WD.qK η (n i-a):=by
 classical
 by_cases hF:F.Nonempty
 ·
  obtain ⟨p,hp⟩:=hF
  let m:=cut n i a
  let h:=qDr n i a ha.le
  let left:=fun f:qH s n→ V=> ql h f
  let right:=fun f:qH s n→ V=> f ∘ qAL n i a ha.le
  let U:=(qE H qA D L η k b m).filter
   (fun f=> qU m f= qU m (left p))
  let W:=(WD.qE H.Adj qA D L η (n i-a)).filter
   (fun q=> q 0= right p 0∧ q (Fin.last (n i-a))= right p (Fin.last (n i-a)))
  have hleftLight:∀ f∈ F,
    qAH H qA D L η m (qE H qA D L η k b m) (left f):=by
   intro f hf
   exact ((qa H qA D L η k b n f).mp (hgood hf)).2 m h (qML n i a ha)
  have hrightLight:∀ f∈ F,
    WD.qAH H.Adj qA D L η (n i-a)
     (WD.qE H.Adj qA D L η (n i-a)) (right f):=by
   intro f hf
   have hh:=((qa H qA D L η k b n f).mp (hgood hf)).1
   have hl:=hh.leg_paths i (n i-a) (by omega) (by have hi:=hn i; omega)
    (a+1) (by omega)
   have he:WD.qM (f ∘ qY n i) (a+1) (n i-a) (by omega)=
     f ∘ qAL n i a ha.le:=by
    funext j
    change f (qY n i ⟨a+1+j.val,_⟩)= f (Sum.inr ⟨i,⟨a+j.val,_⟩⟩)
    have hfin:(⟨a+1+j.val,by omega⟩:Fin (n i+2))=⟨a+j.val+1,by omega⟩:=
     by
      apply Fin.ext
      change a+1+j.val= a+j.val+1
      omega
    rw [hfin]
    rfl
   rw [he] at hl
   exact hl
  have hleft:∀ f∈ F,left f∈ U:=by
   intro f hf
   apply mem_filter.mpr
   refine ⟨(hleftLight f hf).1,?_⟩
   funext j
   by_cases hj:j= i
   ·
    subst j
    change f (qi h (leaf s m i))= p (qi h (leaf s m i))
    rw [qIJ]
    exact (hv f hf).trans (hv p hp).symm
   ·
    change f (qi h (leaf s m j))= p (qi h (leaf s m j))
    rw [qHS n i j a ha.le hj]
    exact (congrFun (hz f hf) j).trans (congrFun (hz p hp) j).symm
  have hright:∀ f∈ F,right f∈ W:=by
   intro f hf
   apply mem_filter.mpr
   refine ⟨(hrightLight f hf).1,?_,?_⟩
   ·
    change f (qAL n i a ha.le 0)= p (qAL n i a ha.le 0)
    rw [qLw]
    exact (hv f hf).trans (hv p hp).symm
   ·
    change f (qAL n i a ha.le (Fin.last (n i-a)))=
     p (qAL n i a ha.le (Fin.last (n i-a)))
    rw [qLv]
    exact (congrFun (hz f hf) i).trans (congrFun (hz p hp) i).symm
  apply WJ.qFQ F U W left right
   (qT H.Adj qA D L s n) (qT H.Adj qA D L s m)
   (qB H.Adj qA D L (n i-a))
   (fun f=> Wr.qj H.Adj qA D L hD hL s m _ _)
   (fun p=> qP H.Adj qA D L hD hL _ _ _) hleft hright
  ·
   intro f hf g hg heq
   exact qIv n i a ha.le heq
  ·
   intro f hf
   exact qKu H.Adj qA hdeg D L hD hL hmin n i a ha f
  ·
   exact (hleftLight p hp).2.le
  ·
   exact (hrightLight p hp).2.le
 ·
  rw [not_nonempty_iff_eq_empty.mp hF]
  simpa only [sum_empty] using xt5
   (WN.qh η (qF (cut n i a)))
   (WN.qh η (n i-a))
noncomputable abbrev qKa (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (hη:1≤ η) (b:Bool) (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (i:Fin s) (a:ℕ) (ha:a< n i)
  (F:xz5 (qH s n→ V)) (hgood:F⊆ qE H qA D L η k b n)
  (z:Fin s→ V) (v:V) (hz:∀ f∈ F,qU n f= z)
  (hv:∀ f∈ F,f (qFi n i a ha.le)= v):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   (η:ℝ)^(qF n*qF n-2):=by
 have hpos:0< qF (cut n i a):=by
  have hh:=Finset.single_le_sum (s:=(univ:xz5 (Fin s)))
   (f:=fun j=> cut n i a j+1) (fun j hj=> Nat.zero_le _) (mem_univ i)
  dsimp only [qF]
  omega
 have hgap:=WN.qDK η (qF (cut n i a)) (n i-a)
  hη hpos (by omega)
 rw [qHA n i a ha.le] at hgap
 exact (qJF H qA hdeg D L hD hL hmin η k b n hn i a ha F hgood z v hz hv).trans hgap
end VI
namespace VJ
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
noncomputable abbrev qHM (n:Fin s→ ℕ) (F:xz5 (qH s n→ V))
  (w:(qH s n→ V)→ ℝ) (hw:∀ f∈ F,0≤ w f) (v:V):
  W3.load (W7.qBF (qV n)) w F v≤ 
   ∑ a∈(univ \ qV n),∑ f∈ F.filter (fun f=> f a= v),w f:=by
 classical
 unfold W3.load
 rw [Finset.sum_filter]
 calc
  (∑ f∈ F,if v∈ W7.qBF (qV n) f then w f else 0)≤ 
    ∑ f∈ F,∑ a∈ univ \ qV n,if f a= v then w f else 0:=by
   apply Finset.sum_le_sum
   intro f hf
   have ht:∀ a∈ univ \ qV n,0≤ if f a= v then w f else 0:=by
    intro a ha
    have hwf:=hw f hf
    split_ifs<;> positivity
   split_ifs with hmem
   ·
    obtain ⟨a,ha,heq⟩:=mem_image.mp hmem
    calc
     w f=(if f a= v then w f else 0):=(if_pos heq).symm
     _≤ _:=Finset.single_le_sum ht ha
   ·
    exact xt4 ht
  _=∑ a∈ univ \ qV n,∑ f∈ F,if f a= v then w f else 0:=sum_comm
  _=_:=by simp_rw [Finset.sum_filter]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qII (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (hη:1≤ η) (b:Bool) (n:Fin s→ ℕ) (hs:2≤ s)
  (hn:∀ i,n i+1≤ 2*k) (F:xz5 (qH s n→ V))
  (hgood:F⊆ qE H qA D L η k b n)
  (z:Fin s→ V) (hz:∀ f∈ F,qU n f= z) (v:V):
  W3.load (W7.qBF (qV n))
   (qT H.Adj qA D L s n) F v≤ 
   (Fintype.card (qH s n):ℝ)*(η:ℝ)^(qF n*qF n-2):=by
 classical
 let T:ℝ:=(η:ℝ)^(qF n*qF n-2)
 have hT:0≤ T:=by dsimp only [T]; positivity
 have hw:∀ f∈ F,0≤ qT H.Adj qA D L s n f:=by
  intro f hf
  exact Wr.qj H.Adj qA D L hD hL s n _ _
 have hpos:∀ a∈(univ \ qV n),
   (∑ f∈ F.filter (fun f=> f a= v),qT H.Adj qA D L s n f)≤ T:=by
  intro a ha
  let P:=F.filter (fun f=> f a= v)
  have hP:P⊆ qE H qA D L η k b n:=
   fun f hf=> hgood (mem_filter.mp hf).1
  have hPz:∀ f∈ P,qU n f= z:=fun f hf=> hz f (mem_filter.mp hf).1
  have hPv:∀ f∈ P,f a= v:=fun f hf=> (mem_filter.mp hf).2
  cases a with
  | inl u=>
   cases u
   exact (VB.qGu H qA D L hD hL hdeg hmin η k b n hn
    P hP v z hPv hPz).trans (VC.qLR η hη n hs)
  | inr ij=>
   obtain ⟨i,j⟩:=ij
   have hj:j.val< n i:=by
    by_contra hj
    have he:j= Fin.last (n i):=Fin.ext (by simp only [Fin.val_last]; omega)
    have hnleaf:=(mem_sdiff.mp ha).2
    apply hnleaf
    apply mem_image.mpr
    refine ⟨i,mem_univ _,?_⟩
    rw [he]
    rfl
   exact VI.qKa H qA hdeg D L hD hL hmin η k hη b n hn i j.val hj
    P hP z v hPz hPv
 calc
  _≤ ∑ a∈ univ \ qV n,
    ∑ f∈ F.filter (fun f=> f a= v),qT H.Adj qA D L s n f:=
   qHM n F _ hw v
  _≤ ∑ a∈ univ \ qV n,T:=sum_le_sum hpos
  _=((univ \ qV n).card:ℝ)*T:=by simp
  _≤ (Fintype.card (qH s n):ℝ)*T:=
   xt2 (by exact_mod_cast card_le_univ (univ \ qV n)) hT
noncomputable abbrev qIj (n:Fin s→ ℕ) (hs:2≤ s) (η:ℕ)
  (hη:2*Fintype.card (qH s n)< η):
  2*(η:ℝ)*((Fintype.card (qH s n):ℝ)*
   (η:ℝ)^(qF n*qF n-2))< WD.qK η (qF n):=by
 have hcard:0< Fintype.card (qH s n):=Fintype.card_pos_iff.mpr ⟨center s n⟩
 have hηpos:(0:ℝ)< η:=by exact_mod_cast (by omega:0< η)
 have hηR:2*(Fintype.card (qH s n):ℝ)< η:=by exact_mod_cast hη
 have he:2≤ qF n:=by
  have hh:=Finset.sum_le_sum (s:=(univ:xz5 (Fin s)))
   (fun i hi=> show 1≤ n i+1 by omega)
  have he0:s≤ qF n:=by simpa [qF] using hh
  exact hs.trans he0
 have he2:2≤ qF n*qF n:=by nlinarith
 have hpow:WD.qK η (qF n)=
   (η:ℝ)^(qF n*qF n-2)*(η:ℝ)^2:=by
  unfold WD.qK
  rw [← pow_add,Nat.sub_add_cancel he2]
 rw [hpow]
 have hh:=mul_lt_mul_of_pos_right hηR hηpos
 have ht:0< (η:ℝ)^(qF n*qF n-2):=pow_pos hηpos _
 have h:=mul_lt_mul_of_pos_right hh ht
 nlinarith only [h]
noncomputable abbrev qJQ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (hη:1≤ η) (b:Bool) (n:Fin s→ ℕ) (hs:2≤ s)
  (hn:∀ i,n i+1≤ 2*k) (hlarge:2*Fintype.card (qH s n)< η)
  (P:xz5 (qH s n→ V)) (hP:P⊆ qg H qA D L η k b n)
  (hclean:∀ f∈ P,
   W0.mass (qT H.Adj qA D L s n)
    ((qg H qA D L η k b n).filter (fun g=> qU n g= qU n f))≤ 
   2*W0.mass (qT H.Adj qA D L s n)
    (P.filter (fun g=> qU n g= qU n f))):
  W4.qAh η P (qV n):=by
 classical
 let F:=qg H qA D L η k b n
 have hFgood:F⊆ qE H qA D L η k b n:=fun f hf=> (mem_filter.mp hf).1
 apply W7.qBe F P (qV n)
  (qT H.Adj qA D L s n)
  (fun f=> Wr.qj H.Adj qA D L hD hL s n _ _) hP
  (WD.qK η (qF n))
  ((Fintype.card (qH s n):ℝ)*(η:ℝ)^(qF n*qF n-2))
  (by positivity) η (qIj n hs η hlarge)
 ·
  intro f hf
  have hh:=qBU H qA D L η k b n f hf
  simpa only [qS,W3.mass,VE.qBz] using hh
 ·
  intro f hf
  simpa only [W3.mass,W0.mass,VE.qBz] using hclean f hf
 ·
  intro f hf v
  apply qII H qA hdeg D L hD hL hmin η k hη b n hs hn
   (F.filter (fun g=> W7.qU (qV n) g= W7.qU (qV n) f))
   (fun g hg=> hFgood (mem_filter.mp hg).1) (qU n f)
  intro g hg
  exact (VE.qBz n g f).mp (mem_filter.mp hg).2
end VJ
namespace VK
open Finset W8 Ws V7 V8
 VB
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
noncomputable def qBn (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η:ℕ) (n:Fin s→ ℕ) (i:Fin s)
  (x:V) (z:Fin s→ V):xz5 (Fin (n i+2)→ V):=by
 classical
 exact (WD.qE H.Adj qA D L η (n i+1)).filter
  (fun p=> p 0= x∧ p (Fin.last (n i+1))= z i)
noncomputable abbrev qGv (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η:ℕ) (n:Fin s→ ℕ) (F:xz5 (qH s n→ V))
  (x:V) (z:Fin s→ V) (hx:∀ f∈ F,f (center s n)= x)
  (hz:∀ f∈ F,qU n f= z)
  (hgood:∀ f∈ F,∀ i,
   qW n f i∈ WD.qE H.Adj qA D L η (n i+1)):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   (qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)*
    ∏ i,∑ p∈ qBn H qA D L η n i x z,qB H.Adj qA D L (n i+1) p:=by
 classical
 let C:ℝ:=(qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)
 have hC:0≤ C:=pow_nonneg (div_nonneg (qf D L hD hL _).le (xt0 _)) _
 have hp:∀ f∈ F,∀ i,qW n f i∈ qBn H qA D L η n i x z:=by
  intro f hf i
  exact mem_filter.mpr ⟨hgood f hf i,by simpa only [qBL] using hx f hf,
   by simpa only [qCJ,qU] using congrFun (hz f hf) i⟩
 have hm:=VA.qAu F (fun i=> qBn H qA D L η n i x z)
  (qW n) (fun f=> ∏ i,qB H.Adj qA D L (n i+1) (qW n f i))
  (fun i=> qB H.Adj qA D L (n i+1))
  (fun i p=> qP H.Adj qA D L hD hL _ _ _) hp
  (qBB n F x hx) (fun f hf=> le_rfl)
 calc
  _= C*(∑ f∈ F,∏ i,qB H.Adj qA D L (n i+1) (qW n f i)):=by
   rw [Finset.mul_sum]
   apply xt3 rfl
   intro f hf
   rw [qAE,hx f hf]
  _≤ _:=xt1 hm hC
noncomputable abbrev qFH (n:ℕ) (hn:n=0) (p q:Fin (n+2)→ V)
  (h0:p 0= q 0) (hl:p (Fin.last (n+1))= q (Fin.last (n+1))):p= q:=by
 subst n
 funext j
 by_cases hj:j=0
 ·
  simpa only [hj] using h0
 ·
  have hjlast:j= Fin.last 1:=by
   apply Fin.ext
   have he:j.val ≠ 0:=fun h=> hj (Fin.ext h)
   simp only [Fin.val_last]
   omega
  simpa only [hjlast] using hl
def qAo (n:Fin s→ ℕ) (i:Fin s):ℕ:=if n i=0 then 0 else (n i+1)*(n i+1)
noncomputable abbrev qJV (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (b:Bool) (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (f:qH s n→ V) (hf:f∈ qE H qA D L η k b n) (i:Fin s):
  (∑ p∈ qBn H qA D L η n i (f (center s n)) (qU n f),
   qB H.Adj qA D L (n i+1) p)≤ (η:ℝ)^(qAo n i):=by
 classical
 have ha:=((qa H qA D L η k b n f).mp hf).1
 have hl:=ha.leg_light i (hn i)
 change WD.qAH H.Adj qA D L η (n i+1)
  (WD.qE H.Adj qA D L η (n i+1)) (qW n f i) at hl
 by_cases hi:n i=0
 ·
  have hset:qBn H qA D L η n i (f (center s n)) (qU n f)={qW n f i}:=by
   ext p
   constructor
   ·
    intro hp
    have hh:=(mem_filter.mp hp).2
    apply mem_singleton.mpr
    apply qFH (n i) hi
    ·
     simpa only [qBL] using hh.1
    ·
     simpa only [qCJ,qU] using hh.2
   ·
    intro hp
    rw [mem_singleton.mp hp]
    exact mem_filter.mpr ⟨hl.1,rfl,rfl⟩
  rw [hset,sum_singleton]
  simp only [qAo,if_pos hi,pow_zero]
  exact qGL H.Adj qA hdeg D L hD hL hmin (n i) _ _
 ·
  have hm:=hl.2.le
  change (∑ p∈ qBn H qA D L η n i (f (center s n)) (qU n f),
   qB H.Adj qA D L (n i+1) p)≤ WD.qK η (n i+1) at hm
  simpa only [qAo,if_neg hi,WD.qK] using hm
noncomputable abbrev qKc (n:Fin s→ ℕ) (hs:2≤ s) (i j:Fin s) (hij:i ≠ j)
  (hi:n i=0) (hj:n j=0):(∑ l,qAo n l)+4≤ qF n*qF n:=by
 have hpoint:∀ l:Fin s,qAo n l+(if l= i then 1 else 0)+
   (if l= j then 1 else 0)≤ (n l+1)*(n l+1):=by
  intro l
  by_cases hli:l= i
  ·
   subst l
   simp [qAo,hi,hij]
  ·
   by_cases hlj:l= j
   ·
    subst l
    simp [qAo,hj,hli]
   ·
    simp only [if_neg hli,if_neg hlj,add_zero]
    unfold qAo
    split_ifs<;> omega
 have hsum:=Finset.sum_le_sum (s:=(univ:xz5 (Fin s))) (fun l hl=> hpoint l)
 simp only [sum_add_distrib] at hsum
 simp only [Finset.sum_ite_eq',mem_univ,ite_true] at hsum
 have hgap:=VC.qFb (fun l=> n l+1) hs (fun l=> by omega)
 dsimp only [qF]
 omega
end VK
namespace VL
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qAm (z:Fin s→ V) (i j:Fin s) (x:V):Fin 3→ V:=
 Fin.cons (z i) (Fin.cons x (fun _:Fin 1=> z j))
@[simp] noncomputable abbrev qKt (z:Fin s→ V) (i j:Fin s) (x:V):
  qAm z i j x 0= z i:=rfl
@[simp] noncomputable abbrev qFd (z:Fin s→ V) (i j:Fin s) (x:V):
  qAm z i j x (0:Fin 2).succ= x:=by
 simp only [qAm,Fin.cons_succ,Fin.cons_zero]
@[simp] noncomputable abbrev qKs (z:Fin s→ V) (i j:Fin s) (x:V):
  qAm z i j x (Fin.last 2)= z j:=by
 change qAm z i j x (0:Fin 1).succ.succ= z j
 simp only [qAm,Fin.cons_succ]
noncomputable abbrev qHb (z:Fin s→ V) (i j:Fin s):
  Function.Injective (qAm z i j):=by
 intro x y h
 have hh:=congrFun h (0:Fin 2).succ
 simpa only [qFd] using hh
noncomputable abbrev qIY (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (η k:ℕ) (hk:0< k) (b:Bool)
  (n:Fin s→ ℕ) (f:qH s n→ V) (hf:f∈ qE H qA D L η k b n)
  (z:Fin s→ V) (hz:qU n f= z) (i j:Fin s) (hij:i ≠ j)
  (hi:n i=0) (hj:n j=0):
  WD.qAH H.Adj qA D L η 2 (WD.qE H.Adj qA D L η 2)
   (qAm z i j (f (center s n))):=by
 have ha:=((qa H qA D L η k b n f).mp hf).1
 have hh:=ha.center_pairs i j hij
 have hei:(0:Fin (n i+1))= Fin.last (n i):=Fin.ext (by simp only [Fin.val_zero,Fin.val_last,hi])
 have hej:(0:Fin (n j+1))= Fin.last (n j):=Fin.ext (by simp only [Fin.val_zero,Fin.val_last,hj])
 have hli:=congrFun hz i
 have hlj:=congrFun hz j
 change f (Sum.inr ⟨i,Fin.last (n i)⟩)= z i at hli
 change f (Sum.inr ⟨j,Fin.last (n j)⟩)= z j at hlj
 rw [← hei] at hli
 rw [← hej] at hlj
 have he:qBP n f i j= qAm z i j (f (center s n)):=by
  unfold qBP qAm
  rw [hli,hlj]
 rwa [he] at hh
noncomputable abbrev qJr (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (z:Fin s→ V) (i j:Fin s) (x:V)
  (hc:(List.ofFn (qAm z i j x)).IsChain H.Adj):
  qB H.Adj qA D L 2 (qAm z i j x)= qI D L (qA x)/(degree H.Adj x:ℝ):=by
 rw [VD.qCo H.Adj qA hdeg D L hD hL 1 _ hc]
 rw [Fin.prod_univ_one]
 change qI D L (qA (qAm z i j x (0:Fin 2).succ)) /
  (degree H.Adj (qAm z i j x (0:Fin 2).succ):ℝ)=_
 rw [qFd]
end VL
namespace VM
open Finset W8 Ws V7 V8
 VB VK
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def cap (η:ℕ) (n:Fin s→ ℕ):ℝ:=∏ i,(η:ℝ)^(qAo n i)
noncomputable abbrev qEh (η:ℕ) (n:Fin s→ ℕ):0≤ cap η n:=by
 unfold cap
 exact prod_nonneg (fun i hi=> pow_nonneg (xt0 _) _)
noncomputable abbrev qMG (η:ℕ) (hη:0< η) (n:Fin s→ ℕ):0< cap η n:=by
 unfold cap
 exact prod_pos (fun i hi=> pow_pos (by exact_mod_cast hη) _)
noncomputable abbrev qHi (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (hs:2≤ s) (x:V):
  (qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)≤ 
   qI D L (qA x)/(degree H.Adj x:ℝ):=by
 have hqn:0≤ qI D L (qA x)/(degree H.Adj x:ℝ):=
  div_nonneg (qf D L hD hL _).le (xt0 _)
 have hqu:qI D L (qA x)/(degree H.Adj x:ℝ)≤ 1:=
  (div_le_one (by exact_mod_cast hdeg x)).mpr (hmin x)
 have he:s-2+1= s-1:=by omega
 rw [← he,pow_succ]
 exact mul_le_of_le_one_left hqn (pow_le_one₀ hqn hqu)
noncomputable abbrev qGw (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (b:Bool) (n:Fin s→ ℕ) (hs:2≤ s) (hn:∀ i,n i+1≤ 2*k)
  (F:xz5 (qH s n→ V)) (hgood:F⊆ qE H qA D L η k b n)
  (x:V) (z:Fin s→ V) (hx:∀ f∈ F,f (center s n)= x) (hz:∀ f∈ F,qU n f= z):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   (qI D L (qA x)/(degree H.Adj x:ℝ))*cap η n:=by
 classical
 by_cases hF:F.Nonempty
 ·
  obtain ⟨p,hp⟩:=hF
  have hleg:∀ f∈ F,∀ i,
    qW n f i∈ WD.qE H.Adj qA D L η (n i+1):=by
   intro f hf i
   have ha:=((qa H qA D L η k b n f).mp (hgood hf)).1
   exact (ha.leg_light i (hn i)).1
  have hU:∀ i,
    (∑ q∈ qBn H qA D L η n i x z,qB H.Adj qA D L (n i+1) q)≤ 
     (η:ℝ)^(qAo n i):=by
   intro i
   have hh:=qJV H qA hdeg D L hD hL hmin η k b n hn p (hgood hp) i
   rwa [hx p hp,hz p hp] at hh
  have hprod:(∏ i,∑ q∈ qBn H qA D L η n i x z,
    qB H.Adj qA D L (n i+1) q)≤ cap η n:=
   Finset.prod_le_prod (fun i hi=> xt4 (fun q hq=> qP H.Adj qA D L hD hL _ _ _))
    (fun i hi=> hU i)
  calc
   _≤ (qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)*
     ∏ i,∑ q∈ qBn H qA D L η n i x z,qB H.Adj qA D L (n i+1) q:=
    qGv H qA D L hD hL η n F x z hx hz hleg
   _≤ (qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)*cap η n:=
    xt1 hprod (pow_nonneg
     (div_nonneg (qf D L hD hL _).le (xt0 _)) _)
   _≤ _:=xt2 (qHi H qA hdeg D L hD hL hmin hs x)
    (qEh η n)
 ·
  rw [not_nonempty_iff_eq_empty.mp hF]
  simpa only [sum_empty] using xt5
   (div_nonneg (qf D L hD hL _).le (xt0 _)) (qEh η n)
end VM
namespace VN
open Finset W8 Ws V7 V8
 VK VM VL
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qHN (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (hη:1≤ η) (hk:0< k) (b:Bool)
  (n:Fin s→ ℕ) (hs:2≤ s) (hn:∀ i,n i+1≤ 2*k)
  (i j:Fin s) (hij:i ≠ j) (hi:n i=0) (hj:n j=0)
  (F:xz5 (qH s n→ V)) (hgood:F⊆ qE H qA D L η k b n)
  (hF:F.Nonempty) (z:Fin s→ V) (hz:∀ f∈ F,qU n f= z):
  (∑ f∈ F,qT H.Adj qA D L s n f)< WD.qK η (qF n):=by
 classical
 let A:=F.image (fun f=> f (center s n))
 let q:=fun x:V=> qI D L (qA x)/(degree H.Adj x:ℝ)
 let w:=qT H.Adj qA D L s n
 obtain ⟨p,hp⟩:=hF
 have hpLight:=qIY H qA D L η k hk b n p (hgood hp) z (hz p hp) i j hij hi hj
 let U:=(WD.qE H.Adj qA D L η 2).filter
  (fun r=> r 0= z i∧ r (Fin.last 2)= z j)
 have hmassU:(∑ r∈ U,qB H.Adj qA D L 2 r)< WD.qK η 2:=by
  simpa only [U,WD.qS,qKt,qKs] using hpLight.2
 have hpath:∀ x∈ A,qAm z i j x∈ U:=by
  intro x hx
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hx
  have hh:=qIY H qA D L η k hk b n f (hgood hf) z (hz f hf) i j hij hi hj
  exact mem_filter.mpr ⟨hh.1,rfl,rfl⟩
 have hweight:∀ x∈ A,qB H.Adj qA D L 2 (qAm z i j x)= q x:=by
  intro x hx
  have hc:=(WD.qa H.Adj qA D L η 2 (qAm z i j x)).mp
   (mem_filter.mp (hpath x hx)).1
  exact qJr H qA hdeg D L hD hL z i j x hc.2.1
 have hqsum:(∑ x∈ A,q x)< WD.qK η 2:=by
  calc
   _=∑ x∈ A,qB H.Adj qA D L 2 (qAm z i j x):=
    xt3 rfl (fun x hx=> (hweight x hx).symm)
   _=∑ r∈ A.image (qAm z i j),qB H.Adj qA D L 2 r:=
    (Finset.sum_image (f:=qB H.Adj qA D L 2) (qHb z i j).injOn).symm
   _≤ ∑ r∈ U,qB H.Adj qA D L 2 r:=by
    apply sum_le_sum_of_subset_of_nonneg
    ·
     exact image_subset_iff.mpr hpath
    ·
     intro r hr hnot
     exact qP H.Adj qA D L hD hL _ _ _
   _< _:=hmassU
 have hsum:(∑ x∈ A,∑ f∈ F.filter (fun f=> f (center s n)= x),w f)=∑ f∈ F,w f:=by
  calc
   _=∑ x:V,∑ f∈ F.filter (fun f=> f (center s n)= x),w f:=by
    apply Finset.sum_subset (subset_univ _)
    intro x hx hxA
    have hempty:F.filter (fun f=> f (center s n)= x)=∅:=by
     apply eq_empty_iff_forall_notMem.mpr
     intro f hf
     obtain ⟨hfF,hfx⟩:=mem_filter.mp hf
     exact hxA (mem_image.mpr ⟨f,hfF,hfx⟩)
    rw [hempty,sum_empty]
   _=_:=W0.qw (fun f=> f (center s n)) w F
 have hmass:(∑ f∈ F,w f)≤ (∑ x∈ A,q x)*cap η n:=by
  rw [← hsum,Finset.sum_mul]
  apply sum_le_sum
  intro x hx
  exact qGw H qA hdeg D L hD hL hmin η k b n hs hn
   (F.filter (fun f=> f (center s n)= x)) (fun f hf=> hgood (mem_filter.mp hf).1)
   x z (fun f hf=> (mem_filter.mp hf).2) (fun f hf=> hz f (mem_filter.mp hf).1)
 have hcap:0< cap η n:=qMG η (by omega) n
 have hgap:=qKc n hs i j hij hi hj
 have hthreshold:WD.qK η 2*cap η n≤ 
   WD.qK η (qF n):=by
  unfold WD.qK cap
  rw [Finset.prod_pow_eq_pow_sum,← pow_add]
  apply pow_le_pow_right₀ (by exact_mod_cast hη)
  omega
 exact hmass.trans_lt ((mul_lt_mul_of_pos_right hqsum hcap).trans_le hthreshold)
noncomputable abbrev qHI (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η k:ℕ) (hη:1≤ η) (hk:0< k) (b:Bool)
  (n:Fin s→ ℕ) (hs:2≤ s) (hn:∀ i,n i+1≤ 2*k)
  (f:qH s n→ V) (hf:f∈ qg H qA D L η k b n):
  ∀ i j,n i=0→ n j=0→ i= j:=by
 classical
 intro i j hi hj
 by_contra hij
 let F:=(qE H qA D L η k b n).filter (fun g=> qU n g= qU n f)
 have hfGood:=(mem_filter.mp hf).1
 have hF:F.Nonempty:=⟨f,mem_filter.mpr ⟨hfGood,rfl⟩⟩
 have hm:=qHN H qA hdeg D L hD hL hmin η k hη hk b n hs hn i j hij hi hj
  F (filter_subset _ _) hF (qU n f) (fun g hg=> (mem_filter.mp hg).2)
 have hh:=(mem_filter.mp hf).2
 exact (not_lt_of_ge hh) hm
end VN
namespace VO
open Finset W8 Ws V7 VB
variable {V:Type} [xz4 V] [xz1 V]
def ends (t:ℕ) (e:Fin 1 × Fin t):(Fin 1 ⊕ Fin t) × (Fin 1 ⊕ Fin t):=
 (Sum.inl e.1,Sum.inr e.2)
def qFh (t n:ℕ):(Fin 1 ⊕ Fin t) ↪ qH t (fun _=> n) where
 toFun:=Sum.elim (fun _=> center t (fun _=> n)) (leaf t (fun _=> n))
 inj':=by
  intro a b h
  cases a with
  | inl a=> cases b with
   | inl b=> exact congrArg Sum.inl (Subsingleton.elim a b)
   | inr b=> cases h
  | inr a=> cases b with
   | inl b=> cases h
   | inr b=> exact congrArg Sum.inr (qBf (fun _=> n) h)
def qIR (t n:ℕ):((Fin 1 × Fin t) × Fin 1 × Fin n) ↪ qH t (fun _=> n) where
 toFun z:=Sum.inr ⟨z.1.2,z.2.2.castSucc⟩
 inj':=by
  rintro ⟨⟨a,i⟩,c,j⟩ ⟨⟨a',i'⟩,c',j'⟩ h
  have hi':=congrArg (Sum.elim (fun _:Unit=> (none:Option (Fin t)))
   (fun z:Σ i:Fin t,Fin (n+1)=> some z.1)) h
  have hi:i= i':=by
   change (some i:Option (Fin t))= some i' at hi'
   exact Option.some.inj hi'
  have hj':=congrArg (Sum.elim (fun _:Unit=> 0)
   (fun z:Σ i:Fin t,Fin (n+1)=> z.2.val)) h
  have hj:j= j':=Fin.ext hj'
  have ha:a= a':=Subsingleton.elim _ _
  have hc:c= c':=Subsingleton.elim _ _
  subst a'
  subst i'
  subst c'
  subst j'
  rfl
noncomputable abbrev qIh (t n:ℕ) (z:(Fin 1 × Fin t) × Fin 1 × Fin n) (b:Fin 1 ⊕ Fin t):
  qIR t n z ≠ qFh t n b:=by
 intro h
 cases b with
 | inl b=> cases h
 | inr b=>
  have hh:=congrArg (Sum.elim (fun _:Unit=> 0)
   (fun z:Σ i:Fin t,Fin (n+1)=> z.2.val)) h
  change z.2.2.val= n at hh
  omega
noncomputable abbrev qGm (H:xz6 V) (t n:ℕ)
  (f:qH t (fun _=> n)→ V) (hinj:Function.Injective f)
  (hchain:∀ i,(List.ofFn (qW (fun _:Fin t=> n) f i)).IsChain H.Adj):
  WC.qL H (ends t) (n+1) 1:=by
 let e:qH t (fun _=> n) ↪ V:=⟨f,hinj⟩
 apply WC.qEH H (ends t) (n+1) 1
  ((qFh t n).trans e) ((qIR t n).trans e)
 ·
  intro z b h
  exact qIh t n z b (hinj h)
 ·
  intro z c
  have hc:=hchain z.2
  rw [WC.qAa n] at hc
  exact hc
noncomputable abbrev qBw (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (t n:ℕ) (f:qH t (fun _=> n)→ V)
  (hw:0< qT H.Adj qA D L t (fun _=> n) f):
  ∀ i,(List.ofFn (qW (fun _:Fin t=> n) f i)).IsChain H.Adj:=by
 rw [qAE] at hw
 have hq:0≤ (qI D L (qA (f (center t (fun _=> n)))) /
   (degree H.Adj (f (center t (fun _=> n))):ℝ))^(t-1):=
  pow_nonneg (div_nonneg (qf D L hD hL _).le (xt0 _)) _
 have hp:0< ∏ i:Fin t,qB H.Adj qA D L (n+1) (qW (fun _=> n) f i):=by
  rcases mul_pos_iff.mp hw with h | h
  ·
   exact h.2
  ·
   exact False.elim ((not_lt_of_ge hq) h.1)
 intro i
 have hwi:0< qB H.Adj qA D L (n+1) (qW (fun _=> n) f i):=by
  by_contra h
  have hnon:=qP H.Adj qA D L hD hL (n+1)
   ((qW (fun _=> n) f i) 0) (Fin.tail (qW (fun _=> n) f i))
  have hz:qB H.Adj qA D L (n+1) (qW (fun _=> n) f i)=0:=
   le_antisymm (le_of_not_gt h) hnon
  rw [Finset.prod_eq_zero (mem_univ i) hz] at hp
  exact (lt_irrefl _ hp)
 have hc:=(qBk H.Adj qA hdeg D L hD hL (n+1)
  ((qW (fun _=> n) f i) 0) (Fin.tail (qW (fun _=> n) f i))).mp hwi
 rw [List.ofFn_succ]
 exact hc
end VO
namespace VP
open Finset W8 Ws VO
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qFJ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hdeg:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hd:0< d) (hmin:∀ x,d≤ (degree H.Adj x:ℝ))
  (t n:ℕ) (ht:0< t) (b:Bool)
  (hlarge:2*((t*(n+1):ℕ):ℝ)^2≤ d)
  (hE:0< ∑ x∈ univ.filter (fun x=> qA x= b),(degree H.Adj x:ℝ)):
  WC.qL H (ends t) (n+1) 1:=by
 classical
 have hhalf:=V6.qCm H.Adj qA hcolor hdeg D L hD hL
  d hd hmin t n ht b hlarge
 have hscale:0< (qI D L b)^(t-1)*(qN D L (n+1) b)^t*
   (∑ x∈ univ.filter (fun x=> qA x= b),(degree H.Adj x:ℝ)) / 2:=
  div_pos (mul_pos (mul_pos (pow_pos (qf D L hD hL _) _)
   (pow_pos (qBE D L hD hL _ _) _)) hE) (by norm_num)
 have hmass:0< ∑ f∈ V6.qAe t n qA b,
   qT H.Adj qA D L t (fun _=> n) f:=hscale.trans_le hhalf
 have hex:∃ f∈ V6.qAe t n qA b,
   0< qT H.Adj qA D L t (fun _=> n) f:=by
  by_contra h
  have hnon:∀ f∈ V6.qAe t n qA b,
    qT H.Adj qA D L t (fun _=> n) f≤ 0:=by
   intro f hf
   exact le_of_not_gt (fun hh=> h ⟨f,hf,hh⟩)
  exact (not_le_of_gt hmass) (sum_nonpos hnon)
 obtain ⟨f,hf,hw⟩:=hex
 exact qGm H t n f (mem_filter.mp hf).2
  (qBw H qA hdeg D L hD hL t n f hw)
end VP
namespace VQ
open Finset Ws V7
variable {s:ℕ}
noncomputable abbrev qDq (n:Fin s→ ℕ) (i l:Fin s) (a:Fin (n i+2))
  (ha:a.val< n i+1):qY n i a ≠ leaf s n l:=by
 cases a using Fin.cases with
 | zero=> exact VD.qCN n l
 | succ a=>
  intro h
  have hi:=congrArg (Sum.elim (fun _:Unit=> 0)
   (fun z:Σ i:Fin s,Fin (n i+1)=> z.1.val)) h
  change i.val= l.val at hi
  have he:i= l:=Fin.ext hi
  subst l
  have hj:=congrArg (Sum.elim (fun _:Unit=> 0)
   (fun z:Σ i:Fin s,Fin (n i+1)=> z.2.val)) h
  change a.val= n i at hj
  change a.val+1< n i+1 at ha
  omega
noncomputable abbrev qCB (n:Fin s→ ℕ) (i l:Fin s):qe n i ≠ leaf s n l:=
 qDq n i l (Fin.last (n i)).castSucc (by simp)
noncomputable abbrev qCX (n:Fin s→ ℕ) (i:Fin s):qe n i ∉ qV n:=by
 classical
 intro h
 obtain ⟨l,hl,he⟩:=mem_image.mp h
 exact qCB n i l he.symm
def qKf (n:Fin s→ ℕ):qH s n→ Option (Fin s)
 | .inl _=> none
 | .inr ⟨i,_⟩=> some i
noncomputable abbrev qJb (n:Fin s→ ℕ) (i:Fin s):
  qKf n (qe n i)= if n i=0 then none else some i:=by
 by_cases hi:n i=0
 ·
  rw [VD.qIU n i hi]
  simp only [qKf,center,if_pos hi]
 ·
  let a:=n i-1
  have ha:n i= a+1:=by dsimp only [a]; omega
  rw [VD.qFV n i a ha]
  simp only [qKf,if_neg hi]
noncomputable abbrev qEI (n:Fin s→ ℕ)
  (hzero:∀ i j,n i=0→ n j=0→ i= j):Function.Injective (qe n):=by
 intro i j h
 have ht:=congrArg (qKf n) h
 rw [qJb,qJb] at ht
 by_cases hi:n i=0
 ·
  by_cases hj:n j=0
  ·
   exact hzero i j hi hj
  ·
   simp only [if_pos hi,if_neg hj] at ht
   cases ht
 ·
  by_cases hj:n j=0
  ·
   simp only [if_neg hi,if_pos hj] at ht
   cases ht
  ·
   simpa only [if_neg hi,if_neg hj,Option.some.injEq] using ht
def trim (n:Fin s→ ℕ) (i:Fin s):ℕ:=(n i+1)%2
def qZ (n:Fin s→ ℕ) (i:Fin s):qH s n:=
 if trim n i=1 then qe n i else leaf s n i
noncomputable abbrev qHh (n:Fin s→ ℕ)
  (hzero:∀ i j,n i=0→ n j=0→ i= j):Function.Injective (qZ n):=by
 intro i j h
 unfold qZ at h
 split_ifs at h with hi hj hj
 ·
  exact qEI n hzero h
 ·
  exact False.elim (qCB n i j h)
 ·
  exact False.elim (qCB n j i h.symm)
 ·
  exact qBf n h
noncomputable abbrev qJA (n:Fin s→ ℕ) (i:Fin s) (k:ℕ) (hn:n i+1≤ 2*k):
  n i+1+trim n i≤ 2*k∧
   2*((2*k-(n i+1+trim n i))/2)+(n i+1+trim n i)=2*k:=by
 unfold trim
 omega
end VQ
namespace VR
open Finset Ws V7 VQ
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qIE (n:Fin s→ ℕ):xz5 (qH s n):=
 (univ.filter (fun i=> trim n i=1)).image (leaf s n)
noncomputable abbrev qEG (n:Fin s→ ℕ):qIE n⊆ qV n:=by
 exact image_subset_image (filter_subset _ _)
noncomputable abbrev qEE (n:Fin s→ ℕ) (i:Fin s):
  leaf s n i∈ qIE n↔ trim n i=1:=by
 constructor
 ·
  intro h
  obtain ⟨j,hj,he⟩:=mem_image.mp h
  have hji:=qBf n he
  subst j
  exact (mem_filter.mp hj).2
 ·
  intro h
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
def path (n:Fin s→ ℕ) (f g:qH s n→ V) (i:Fin s):List V:=
 if trim n i=1 then [g (leaf s n i),f (qe n i)] else [g (leaf s n i)]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qJL (H:xz6 V) (n:Fin s→ ℕ)
  (η:ℕ) (F:xz5 (qH s n→ V))
  (hrestore:W4.qAJ η F (qV n))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H n f)
  (hzero:∀ i j,n i=0→ n j=0→ i= j)
  (f:qH s n→ V) (hf:f∈ F) (S:xz5 V)
  (hS:∀ i,f (qZ n i) ∉ S)
  (hlarge:S.card+Fintype.card (qH s n)< η):
  ∃ g∈ F,
   (∀ i,(path n f g i).head?= some (g (leaf s n i)))∧
   (∀ i,(path n f g i).getLast?= some (f (qZ n i)))∧
   (∀ i,(path n f g i).length=1+trim n i)∧
   (∀ i,(path n f g i).Nodup)∧
   (∀ i,(path n f g i).IsChain H.Adj)∧
   (∀ i,∀ v∈ path n f g i,v ∉ S)∧
   (∀ i j,i ≠ j→ Disjoint (path n f g i).toFinset (path n f g j).toFinset):=by
 classical
 let W:=S ∪ univ.image f
 have hW:W.card< η:=by
  have hi:((univ:xz5 (qH s n)).image f).card≤ Fintype.card (qH s n):=
   (card_image_le).trans (by simp)
  exact (card_union_le S (univ.image f)).trans_lt (by omega)
 obtain ⟨g,hg,hagree,hnew⟩:=W4.qFI hrestore W hW
  (qIE n) (qEG n) f hf
 have hnormal:∀ i,trim n i ≠ 1→ g (leaf s n i)= f (leaf s n i):=by
  intro i hi
  exact hagree _ (fun h=> hi ((qEE n i).mp h))
 have hparent:∀ i,g (qe n i)= f (qe n i):=by
  intro i
  exact hagree _ (fun h=> qCX n i (qEG n h))
 have hodd:∀ i,trim n i=1→ g (leaf s n i) ∉ W:=
  fun i hi=> hnew _ ((qEE n i).mpr hi)
 have hleaf_parent:∀ i j,g (leaf s n i) ≠ f (qe n j):=by
  intro i j heq
  by_cases hi:trim n i=1
  ·
   apply hodd i hi
   rw [heq]
   exact mem_union_right S (mem_image.mpr ⟨qe n j,mem_univ _,rfl⟩)
  ·
   rw [hnormal i hi] at heq
   exact qCB n j i ((hinj f hf heq).symm)
 have hmem:∀ i v,v∈ path n f g i→
   v= g (leaf s n i)∨ trim n i=1∧ v= f (qe n i):=by
  intro i v hv
  unfold path at hv
  split_ifs at hv with hi
  ·
   rcases List.mem_cons.mp hv with h | h
   ·
    exact Or.inl h
   ·
    exact Or.inr ⟨hi,List.mem_singleton.mp h⟩
  ·
   exact Or.inl (List.mem_singleton.mp hv)
 refine ⟨g,hg,?_,?_,?_,?_,?_,?_,?_⟩
 ·
  intro i
  simp only [path]
  split_ifs<;> rfl
 ·
  intro i
  by_cases hi:trim n i=1
  ·
   simp [path,qZ,hi]
  ·
   simp [path,qZ,hi,hnormal i hi]
 ·
  intro i
  have ht:trim n i< 2:=Nat.mod_lt _ (by omega)
  unfold path
  split_ifs with hi<;> simp only [List.length_cons,List.length_nil]<;> omega
 ·
  intro i
  unfold path
  split_ifs with hi
  ·
   exact List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using hleaf_parent i i,
    List.nodup_singleton _⟩
  ·
   exact List.nodup_singleton _
 ·
  intro i
  unfold path
  split_ifs with hi
  ·
   have hh:=H.adj_symm (hhom g hg _ _ (qCy n i))
   rw [hparent i] at hh
   simpa only [List.isChain_pair] using hh
  ·
   exact List.isChain_singleton _
 ·
  intro i v hv
  rcases hmem i v hv with rfl | ⟨hi,rfl⟩
  ·
   by_cases hi:trim n i=1
   ·
    exact fun h=> hodd i hi (mem_union_left _ h)
   ·
    have hh:=hS i
    simpa only [qZ,if_neg hi,hnormal i hi] using hh
  ·
   have hh:=hS i
   simpa only [qZ,if_pos hi] using hh
 ·
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  rcases hmem i v (List.mem_toFinset.mp hvi) with hvi | ⟨hi,hvi⟩<;>
   rcases hmem j v (List.mem_toFinset.mp hvj) with hvj | ⟨hj,hvj⟩
  ·
   exact hij (qBf n (hinj g hg (hvi.symm.trans hvj)))
  ·
   exact hleaf_parent i j (hvi.symm.trans hvj)
  ·
   exact hleaf_parent j i (hvj.symm.trans hvi)
  ·
   exact hij (qEI n hzero (hinj f hf (hvi.symm.trans hvj)))
end VR
namespace VS
open Finset Ws V7 VQ
variable {s:ℕ} {V:Type*} [xz4 V] [xz1 V]
def qHs (n:Fin s→ ℕ) (k:ℕ) (i:Fin s):ℕ:=
 (2*k-(n i+1+trim n i))/2
noncomputable abbrev qLr (n:Fin s→ ℕ) (k:ℕ) (i:Fin s):qHs n k i≤ k:=by
 unfold qHs
 omega
set_option maxHeartbeats 1800000 in
noncomputable abbrev qHC (H:xz6 V) (n:Fin s→ ℕ) (k η:ℕ)
  (hn:∀ i,n i+1≤ 2*k) (F:xz5 (qH s n→ V))
  (hrestore:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H n f)
  (hzero:∀ i j,n i=0→ n j=0→ i= j)
  (f:qH s n→ V) (hf:f∈ F) (S:xz5 V)
  (hS:∀ i,f (qZ n i) ∉ S)
  (hlarge:S.card+Fintype.card (qH s n)+2*s+2*(k*s)+2< η):
  ∃ g∈ F,∃ Q:Fin s→ List V,
   (∀ i,(Q i).head?= some (g (leaf s n i)))∧
   (∀ i,(Q i).getLast?= some (f (qZ n i)))∧
   (∀ i,(Q i).length+(n i+1)=2*k+1)∧
   (∀ i,(Q i).Nodup)∧(∀ i,(Q i).IsChain H.Adj)∧
   (∀ i,∀ v∈ Q i,v ∉ S)∧
   (∀ i j,i ≠ j→ Disjoint (Q i).toFinset (Q j).toFinset)∧
   (∀ a,a ∉ qV n→ g a ∉ S ∪ univ.biUnion (fun i=> (Q i).toFinset)):=by
 classical
 obtain ⟨g,hg,hhead,hlast,hlen,hnd,hchain,havoid,hdisj⟩:=
  VR.qJL H n η F hrestore hinj hhom hzero f hf S hS (by omega)
 let P:=VR.path n f g
 have hsumP:(∑ i:Fin s,(P i).length)≤ 2*s:=by
  calc
   _≤ ∑ _i:Fin s,2:=sum_le_sum (fun i hi=> by
    have hh:=hlen i
    have ht:trim n i< 2:=Nat.mod_lt _ (by omega)
    dsimp only [P]
    omega)
   _=_:=by simp [Nat.mul_comm]
 have hsumGrowth:(∑ i:Fin s,qHs n k i)≤ k*s:=by
  calc
   _≤ ∑ _i:Fin s,k:=sum_le_sum (fun i hi=> qLr n k i)
   _=_:=by simp [Nat.mul_comm]
 let e:Fin s ↪ qH s n:=⟨leaf s n,qBf n⟩
 obtain ⟨g',hg',Q,hPQ,hQhead,hQlen,hQnd,hQchain,hQavoid,hQdisj⟩:=
  WL.qLz hrestore hfresh H.Adj (by intro x y h; exact H.adj_symm h) e (qe n)
   (fun i=> mem_image.mpr ⟨i,mem_univ _,rfl⟩)
   (qCX n)
   (fun f hf i=> H.adj_symm (hhom f hf _ _ (qCy n i))) S (qHs n k)
   univ g hg P hhead hnd hchain havoid hdisj (by omega)
 have hQlast:∀ i,(Q i).getLast?= some (f (qZ n i)):=by
  intro i
  have hpne:P i ≠ []:=by
   intro he
   have hh:=hhead i
   change (P i).head?= some (g (leaf s n i)) at hh
   rw [he] at hh
   simp only [List.head?_nil,reduceCtorEq] at hh
  obtain ⟨A,hA⟩:=hPQ i
  rw [← hA,List.getLast?_append_of_ne_nil _ hpne]
  exact hlast i
 have hQlength:∀ i,(Q i).length+(n i+1)=2*k+1:=by
  intro i
  have ht:=qJA n i k (hn i)
  have hh:=hQlen i
  simp only [mem_univ,ite_true] at hh
  have hp:=hlen i
  dsimp only [P] at hh
  dsimp only [qHs] at hh
  omega
 have hsumQ:(∑ i:Fin s,(Q i).length)≤ 2*s+2*(k*s):=by
  have hh:(∑ i:Fin s,(Q i).length)=
    (∑ i:Fin s,(P i).length)+2*(∑ i:Fin s,qHs n k i):=by
   simp_rw [hQlen]
   simp only [mem_univ,ite_true,sum_add_distrib,← mul_sum]
  omega
 let W:=S ∪ univ.biUnion (fun i=> (Q i).toFinset)
 have hW:W.card< η:=by
  have h1:=card_union_le S ((univ:xz5 (Fin s)).biUnion (fun i=> (Q i).toFinset))
  have h2:=card_biUnion_le (s:=(univ:xz5 (Fin s))) (t:=fun i=> (Q i).toFinset)
  have h3:(∑ i:Fin s,(Q i).toFinset.card)≤ ∑ i:Fin s,(Q i).length:=
   sum_le_sum (fun i hi=> List.toFinset_card_le _)
  dsimp only [W]
  omega
 obtain ⟨g'',hg'',hagree,hinterior⟩:=hfresh g' hg' W hW
 refine ⟨g'',hg'',Q,?_,hQlast,hQlength,hQnd,hQchain,hQavoid,hQdisj,hinterior⟩
 intro i
 rw [hQhead i]
 exact congrArg some (hagree _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).symm
end VS
namespace VT
open Finset Ws V7 VB VQ
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
structure Star (H:xz6 V) (s k:ℕ) (qZ:Fin s ↪ V) where
 center:V
 path:Fin s→ List V
 head:∀ i,(path i).head?= some center
 last:∀ i,(path i).getLast?= some (qZ i)
 length:∀ i,(path i).length=2*k+1
 nodup:∀ i,(path i).Nodup
 chain:∀ i,(path i).IsChain H.Adj
 meet:∀ i j,i ≠ j→∀ v∈ path i,v∈ path j→ v= center
 end_ne:∀ i,center ≠ qZ i
noncomputable def qO {H:xz6 V} {k:ℕ} {qZ:Fin s ↪ V}
  (T:Star H s k qZ):xz5 V:=univ.biUnion (fun i=> (T.path i).dropLast.toFinset)
noncomputable abbrev qKq {H:xz6 V} {k:ℕ} {qZ:Fin s ↪ V}
  (T:Star H s k qZ):(qO T).card≤ s*(2*k+1):=by
 calc
  _≤ ∑ i:Fin s,(T.path i).dropLast.toFinset.card:=card_biUnion_le
  _≤ ∑ i:Fin s,(T.path i).length:=sum_le_sum (fun i hi=>
   (List.toFinset_card_le _).trans (by simp only [List.length_dropLast]; omega))
  _=_:=by simp [T.length,Nat.mul_comm]
noncomputable abbrev qMB {H:xz6 V} {k:ℕ} {qZ:Fin s ↪ V}
  (T:Star H s k qZ) (i:Fin s):qZ i∈ T.path i:=by
 have hx:qZ i∈(T.path i).getLast?:=by simp only [T.last,Option.mem_some_iff]
 have he:=List.dropLast_append_getLast? (qZ i) hx
 rw [← he]
 simp
noncomputable abbrev qEV {H:xz6 V} {k:ℕ} {qZ:Fin s ↪ V}
  (T:Star H s k qZ) (i j:Fin s):qZ j ∉ (T.path i).dropLast:=by
 intro hv
 have hvfull:qZ j∈ T.path i:=(List.dropLast_sublist _).subset hv
 by_cases hij:i= j
 ·
  subst j
  have hx:qZ i∈(T.path i).getLast?:=by simp only [T.last,Option.mem_some_iff]
  have he:=List.dropLast_append_getLast? (qZ i) hx
  have hh:((T.path i).dropLast++[qZ i]).Nodup:=by rw [he]; exact T.nodup i
  have hd:=(List.nodup_append'.mp hh).2.2
  exact List.disjoint_left.mp hd hv (by simp)
 ·
  exact T.end_ne j ((T.meet i j hij (qZ j) hvfull (qMB T j)).symm)
noncomputable abbrev qCK {H:xz6 V} {k:ℕ} {qZ:Fin s ↪ V}
  (T:Star H s k qZ):Disjoint (qO T) (univ.image qZ):=by
 apply Finset.disjoint_left.mpr
 intro v hv hb
 obtain ⟨i,hi,hvi⟩:=mem_biUnion.mp hv
 obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
 exact qEV T i j (List.mem_toFinset.mp hvi)
noncomputable abbrev qCD {H:xz6 V} {k:ℕ} {qZ:Fin s ↪ V}
  (T:Star H s k qZ) (hs:0< s) (hk:0< k):T.center∈ qO T:=by
 let i:Fin s:=⟨0,hs⟩
 apply mem_biUnion.mpr
 refine ⟨i,mem_univ _,List.mem_toFinset.mpr ?_⟩
 have hh:=T.head i
 have hl:=T.length i
 cases hp:T.path i with
 | nil=> simp only [hp,List.head?_nil,reduceCtorEq] at hh
 | cons a P=>
  cases P with
  | nil=> simp only [hp,List.length_cons,List.length_nil] at hl; omega
  | cons b P=>
   have ha:a= T.center:=by simpa only [hp,List.head?_cons,Option.some.injEq] using hh
   simp [hp,List.dropLast,ha]
noncomputable abbrev qGx (n:Fin s→ ℕ):center s n ∉ qV n:=by
 intro h
 obtain ⟨i,hi,he⟩:=mem_image.mp h
 exact VD.qCN n i he.symm
noncomputable abbrev qKg (n:Fin s→ ℕ) (f:qH s n→ V) (i:Fin s):
  (List.ofFn (qW n f i)).dropLast=
   List.ofFn (fun a:Fin (n i+1)=> f (qY n i a.castSucc)):=by
 rw [List.ofFn_succ_last]
 simp only [List.dropLast_concat]
 rfl
noncomputable abbrev qCO (n:Fin s→ ℕ) (f:qH s n→ V) (i:Fin s)
  (v:V) (hv:v∈(List.ofFn (qW n f i)).dropLast):
  ∃ a:Fin (n i+1),f (qY n i a.castSucc)= v∧ qY n i a.castSucc ∉ qV n:=by
 rw [qKg] at hv
 obtain ⟨a,ha⟩:=List.mem_ofFn.mp hv
 refine ⟨a,ha,?_⟩
 intro h
 obtain ⟨j,hj,he⟩:=mem_image.mp h
 exact qDq n i j a.castSucc a.isLt he.symm
noncomputable abbrev qCx (n:Fin s→ ℕ) (i j:Fin s) (hij:i ≠ j)
  (a:Fin (n i+2)) (b:Fin (n j+2)) (he:qY n i a= qY n j b):
  qY n i a= center s n:=by
 cases a using Fin.cases with
 | zero=> rfl
 | succ a=>
  cases b using Fin.cases with
  | zero=> cases he
  | succ b=>
   have hh:=congrArg (Sum.elim (fun _:Unit=> (none:Option (Fin s)))
    (fun z:Σ i:Fin s,Fin (n i+1)=> some z.1)) he
   have hi:i= j:=Option.some.inj hh
   exact False.elim (hij hi)
def qBx (n:Fin s→ ℕ) (f:qH s n→ V) (hinj:Function.Injective f)
  (hzero:∀ i j,n i=0→ n j=0→ i= j):Fin s ↪ V:=
 ⟨fun i=> f (qZ n i),hinj.comp (qHh n hzero)⟩
set_option maxHeartbeats 1800000 in
noncomputable abbrev qFJ (H:xz6 V) (n:Fin s→ ℕ) (k η:ℕ)
  (hn:∀ i,n i+1≤ 2*k) (F:xz5 (qH s n→ V))
  (hrestore:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H n f)
  (hzero:∀ i j,n i=0→ n j=0→ i= j)
  (f:qH s n→ V) (hf:f∈ F) (S:xz5 V) (hS:∀ i,f (qZ n i) ∉ S)
  (hlarge:S.card+Fintype.card (qH s n)+2*s+2*(k*s)+2< η):
  ∃ T:Star H s k (qBx n f (hinj f hf) hzero),∀ i,∀ v∈ T.path i,v ∉ S:=by
 classical
 obtain ⟨g,hg,Q,hQhead,hQlast,hQlen,hQnd,hQchain,hQavoid,hQdisj,hgavoid⟩:=
  VS.qHC H n k η hn F hrestore hfresh hinj hhom hzero f hf S hS hlarge
 let P:=fun i=> List.ofFn (qW n g i)
 let G:=fun i=> (P i).dropLast++Q i
 have hPhead:∀ i,(P i).head?= some (g (center s n)):=by
  intro i
  simp only [P,List.ofFn_succ,List.head?_cons,qBL]
 have hPlast:∀ i,(P i).getLast?= some (g (leaf s n i)):=by
  intro i
  dsimp only [P]
  rw [List.ofFn_succ_last,List.getLast?_concat]
  exact congrArg some (qCJ n g i)
 have hPnd:∀ i,(P i).Nodup:=fun i=> List.nodup_ofFn.mpr ((hinj g hg).comp (qAg n i))
 have hPavoid:∀ i v,v∈(P i).dropLast→ v ∉ S ∪ univ.biUnion (fun j=> (Q j).toFinset):=by
  intro i v hv
  obtain ⟨a,ha,hanot⟩:=qCO n g i v hv
  rw [← ha]
  exact hgavoid _ hanot
 have hGnd:∀ i,(G i).Nodup:=by
  intro i
  apply WM.qEb (P i) (Q i) (hPnd i) (hQnd i)
  intro v hv hvQ
  exact hPavoid i v hv (mem_union_right S (mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hvQ⟩))
 have hGmeet:∀ i j,i ≠ j→∀ v∈ G i,v∈ G j→ v= g (center s n):=by
  intro i j hij v hvi hvj
  rcases List.mem_append.mp hvi with hvi | hvi<;> rcases List.mem_append.mp hvj with hvj | hvj
  ·
   obtain ⟨a,ha,hanot⟩:=qCO n g i v hvi
   obtain ⟨b,hb,hbnot⟩:=qCO n g j v hvj
   have he:=hinj g hg (ha.trans hb.symm)
   exact ha.symm.trans (congrArg g (qCx n i j hij _ _ he))
  ·
   exact False.elim (hPavoid i v hvi
    (mem_union_right S (mem_biUnion.mpr ⟨j,mem_univ _,List.mem_toFinset.mpr hvj⟩)))
  ·
   exact False.elim (hPavoid j v hvj
    (mem_union_right S (mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hvi⟩)))
  ·
   exact False.elim (Finset.disjoint_left.mp (hQdisj i j hij)
    (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj))
 have hcenterne:∀ i,g (center s n) ≠ f (qZ n i):=by
  intro i he
  have hlast:f (qZ n i)∈ Q i:=by
   have hx:f (qZ n i)∈(Q i).getLast?:=by simp only [hQlast,Option.mem_some_iff]
   have hh:=List.dropLast_append_getLast? (f (qZ n i)) hx
   rw [← hh]
   simp
  apply hgavoid _ (qGx n)
  rw [he]
  exact mem_union_right S (mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hlast⟩)
 let T:Star H s k (qBx n f (hinj f hf) hzero):=
  {center:=g (center s n)
   path:=G
   head:=fun i=> WM.qFk (P i) (Q i) _ (by simp only [P,List.length_ofFn]; omega) (hPhead i)
   last:=fun i=> WM.qFl (P i) (Q i) _ (hQlast i)
   length:=by
    intro i
    have hl:=hQlen i
    dsimp only [G,P]
    simp only [List.length_append,List.length_dropLast,List.length_ofFn]
    omega
   nodup:=hGnd
   chain:=fun i=> WM.qBm H.Adj (P i) (Q i) _
    (qAn H n g (hhom g hg) i) (hQchain i) (hPlast i) (hQhead i)
   meet:=hGmeet
   end_ne:=hcenterne}
 refine ⟨T,?_⟩
 intro i v hv
 rcases List.mem_append.mp hv with hv | hv
 ·
  exact fun hs=> hPavoid i v hv (mem_union_left _ hs)
 ·
  exact hQavoid i v hv
end VT
namespace VU
open Finset W8 WD
variable {V:Type} [xz4 V] [xz1 V]
def qCM {n m:ℕ} (h:n= m) (p:Fin (n+1)→ V):Fin (m+1)→ V:=
 fun j=> p ⟨j.val,by rw [h]; exact j.isLt⟩
def qKT {n m:ℕ} (h:n= m):(Fin (n+1)→ V) ≃ (Fin (m+1)→ V) where
 toFun:=qCM h
 invFun:=qCM h.symm
 left_inv p:=by funext j; rfl
 right_inv p:=by funext j; rfl
noncomputable abbrev qGO {n m:ℕ} (h:n= m):
  Function.Injective (qCM (V:=V) h):=by
 subst m
 intro p q hp
 exact hp
noncomputable abbrev qEk (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) {n m:ℕ} (h:n= m) (p:Fin (n+1)→ V):
  qB R qA D L m (qCM h p)= qB R qA D L n p:=by
 subst m
 rfl
noncomputable abbrev qJk (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (D L:ℝ) {n m:ℕ} (h:n= m)
  (F:xz5 (Fin (n+1)→ V)):
  (∑ p∈ F.image (qCM h),qB R qA D L m p)=
   ∑ p∈ F,qB R qA D L n p:=by
 classical
 rw [Finset.sum_image (qGO h).injOn]
 apply xt3 rfl
 intro p hp
 exact qEk R qA D L h p
noncomputable abbrev qIN {n m:ℕ} (h:n= m) (p:Fin (n+1)→ V)
  (a ℓ:ℕ) (ha:a+ℓ≤ m):
  qM (qCM h p) a ℓ ha= qM p a ℓ (by rw [h]; exact ha):=by
 subst m
 rfl
end VU
namespace VV
open Finset VT WQ
variable {V:Type} [xz4 V] [xz1 V]
def ends {s t:ℕ} (e:Fin s × Fin t):
  (Fin s ⊕ Fin t) × (Fin s ⊕ Fin t):=(Sum.inl e.1,Sum.inr e.2)
noncomputable abbrev qEq {s k:ℕ} {H:xz6 V} {b:Fin s ↪ V}
  (T:Star H s k b) (i:Fin s) (v:V) (hv:v∈ T.path i) (hne:v ≠ b i):
  v∈ qO T:=by
 have hx:b i∈(T.path i).getLast?:=by simp only [T.last,Option.mem_some_iff]
 have he:=List.dropLast_append_getLast? (b i) hx
 rw [← he] at hv
 rcases List.mem_append.mp hv with hv | hv
 ·
  exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hv⟩
 ·
  exact False.elim (hne (List.mem_singleton.mp hv))
noncomputable def qCg {s k:ℕ} {H:xz6 V} {b:Fin s ↪ V}
  (T:Star H s k b) (hk:0< k) (i:Fin s):Fin ((2*k-1)+2)→ V:=
 qDv (2*k-1) (T.path i).reverse (by rw [List.length_reverse,T.length]; omega)
noncomputable abbrev qHa {s k:ℕ} {H:xz6 V} {b:Fin s ↪ V}
  (T:Star H s k b) (hk:0< k) (i:Fin s):qCg T hk i 0= b i:=by
 apply qEa
 simpa only [List.head?_reverse] using T.last i
noncomputable abbrev qJj {s k:ℕ} {H:xz6 V} {b:Fin s ↪ V}
  (T:Star H s k b) (hk:0< k) (i:Fin s):
  qCg T hk i (Fin.last ((2*k-1)+1))= T.center:=by
 apply qGc
 simpa only [List.getLast?_reverse] using T.head i
noncomputable abbrev qCh {s k:ℕ} {H:xz6 V} {b:Fin s ↪ V}
  (T:Star H s k b) (hk:0< k) (i:Fin s):Function.Injective (qCg T hk i):=
 qCc _ _ _ (by simpa only [List.nodup_reverse] using T.nodup i)
noncomputable abbrev qDA {s k:ℕ} {H:xz6 V} {b:Fin s ↪ V}
  (T:Star H s k b) (hk:0< k) (i:Fin s) (u:Fin (2*k-1)):
  qCg T hk i ⟨u.val+1,by omega⟩∈ T.path i∧
   qCg T hk i ⟨u.val+1,by omega⟩∈ qO T∧
   qCg T hk i ⟨u.val+1,by omega⟩ ≠ T.center:=by
 let v:=qCg T hk i ⟨u.val+1,by omega⟩
 have hm:v∈ T.path i:=by
  apply List.mem_reverse.mp
  rw [← qBN (2*k-1) (T.path i).reverse (by rw [List.length_reverse,T.length]; omega)]
  exact List.mem_ofFn.mpr ⟨⟨u.val+1,by omega⟩,rfl⟩
 have hnb:v ≠ b i:=by
  intro he
  have hfin:=congrArg Fin.val (qCh T hk i (he.trans (qHa T hk i).symm))
  change u.val+1=0 at hfin
  omega
 have hnc:v ≠ T.center:=by
  intro he
  have hfin:=congrArg Fin.val (qCh T hk i (he.trans (qJj T hk i).symm))
  change u.val+1=(2*k-1)+1 at hfin
  have hu:=u.isLt
  omega
 exact ⟨hm,qEq T i v hm hnb,hnc⟩
noncomputable def qFh {s t k:ℕ} {H:xz6 V} (hs:0< s) (hk:0< k)
  (b:Fin s ↪ V) (T:Fin t→ Star H s k b)
  (hd:∀ i j,i ≠ j→ Disjoint (qO (T i)) (qO (T j))):
  (Fin s ⊕ Fin t) ↪ V where
 toFun:=Sum.elim b (fun j=> (T j).center)
 inj':=by
  intro x y he
  cases x with
  | inl i=> cases y with
   | inl j=> exact congrArg Sum.inl (b.injective he)
   | inr j=> exact False.elim ((T j).end_ne i he.symm)
  | inr i=> cases y with
   | inl j=> exact False.elim ((T i).end_ne j he)
   | inr j=>
    change (T i).center=(T j).center at he
    by_cases hij:i= j
    ·
     exact congrArg Sum.inr hij
    ·
     exact False.elim (Finset.disjoint_left.mp (hd i j hij)
      (qCD (T i) hs hk) (he.symm ▸ qCD (T j) hs hk))
noncomputable abbrev qFa {s t k:ℕ} (H:xz6 V)
  (hs:0< s) (hk:0< k) (b:Fin s ↪ V) (T:Fin t→ Star H s k b)
  (hd:∀ i j,i ≠ j→ Disjoint (qO (T i)) (qO (T j))):
  WC.qL H (@ends s t) (2*k) 1:=by
 classical
 have hlen:(2*k-1)+1=2*k:=by omega
 rw [← hlen]
 let path:=fun e:Fin s × Fin t=> fun _:Fin 1=> qCg (T e.2) hk e.1
 apply WC.qDH H (@ends s t) (2*k-1) 1
  (qFh hs hk b T hd) path
 ·
  intro e c
  exact qHa (T e.2) hk e.1
 ·
  intro e c
  exact qJj (T e.2) hk e.1
 ·
  rintro ⟨⟨i,j⟩,c,u⟩ ⟨⟨i',j'⟩,c',u'⟩ he
  have ha:=qDA (T j) hk i u
  have hb:=qDA (T j') hk i' u'
  change qCg (T j) hk i ⟨u.val+1,by omega⟩=
   qCg (T j') hk i' ⟨u'.val+1,by omega⟩ at he
  by_cases hj:j= j'
  ·
   subst j'
   by_cases hi:i= i'
   ·
    subst i'
    have hf:=congrArg Fin.val (qCh (T j) hk i he)
    have hu:u= u':=Fin.ext (by change u.val+1= u'.val+1 at hf; omega)
    have hc:c= c':=Subsingleton.elim _ _
    subst u'
    subst c'
    rfl
   ·
    have hmeet:=(T j).meet i i' hi _ ha.1 (he.symm ▸ hb.1)
    exact False.elim (ha.2.2 hmeet)
  ·
   exact False.elim (Finset.disjoint_left.mp (hd j j' hj) ha.2.1 (he.symm ▸ hb.2.1))
 ·
  rintro ⟨⟨i,j⟩,c,u⟩ q he
  have ha:=qDA (T j) hk i u
  cases q with
  | inl a=>
   change qCg (T j) hk i ⟨u.val+1,by omega⟩= b a at he
   exact Finset.disjoint_left.mp (qCK (T j)) ha.2.1
    (he.symm ▸ mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  | inr a=>
   change qCg (T j) hk i ⟨u.val+1,by omega⟩=(T a).center at he
   by_cases haj:a= j
   ·
    subst a
    exact ha.2.2 he
   ·
    exact Finset.disjoint_left.mp (hd j a (Ne.symm haj)) ha.2.1
     (he.symm ▸ qCD (T a) hs hk)
 ·
  intro e c
  dsimp only [path,qCg]
  rw [qBN,List.isChain_reverse]
  exact ((T e.2).chain e.1).imp (fun x y h=> H.adj_symm h)
open Ws V7
noncomputable abbrev qEm (H:xz6 V) (s t k η:ℕ)
  (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (F:xz5 (qH s n→ V))
  (hr:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H n f)
  (hz:∀ i j,n i=0→ n j=0→ i= j) (f:qH s n→ V) (hf:f∈ F)
  (hlarge:t*(s*(2*k+1))+Fintype.card (qH s n)+2*s+2*(k*s)+2< η):
  ∃ T:Fin t→ Star H s k (qBx n f (hinj f hf) hz),
   ∀ i j,i ≠ j→ Disjoint (qO (T i)) (qO (T j)):=by
 classical
 let b:=qBx n f (hinj f hf) hz
 let M:=s*(2*k+1)
 let B:=t*M
 have havail:∀ S:xz5 V,S.card≤ B→
   ∃ T:Star H s k b,(qO T).card≤ M∧ Disjoint (qO T) S:=by
  intro S hS
  let S':=S \ univ.image b
  have hsub:S'⊆ S:=sdiff_subset
  have hS':∀ i,f (VQ.qZ n i) ∉ S':=by
   intro i hi
   exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨T,hT⟩:=VT.qFJ H n k η hn F hr hfresh hinj hhom hz f hf S' hS'
   (by have hc:=card_le_card hsub; dsimp only [B,M] at hS; omega)
  refine ⟨T,qKq T,?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hvS
  by_cases hb:v∈ univ.image b
  ·
   exact Finset.disjoint_left.mp (qCK T) hv hb
  ·
   obtain ⟨i,hi,hvi⟩:=mem_biUnion.mp hv
   exact hT i v ((List.dropLast_sublist _).subset (List.mem_toFinset.mp hvi))
    (mem_sdiff.mpr ⟨hvS,hb⟩)
 obtain ⟨T₀,hT₀⟩:=havail ∅ (by simp)
 letI:Nonempty (Star H s k b):=⟨T₀⟩
 obtain ⟨T,hT,hd⟩:=WB.qBq qO
  (fun (_:Fin t) (_:Star H s k b)=> True) ∅ M B (by simp [B]) (by
   intro a S hS
   obtain ⟨T,hc,hd⟩:=havail S hS
   exact ⟨T,trivial,hc,hd⟩)
 exact ⟨T,hd⟩
noncomputable abbrev qDN (H:xz6 V) (s t k η:ℕ)
  (hs:0< s) (hk:0< k) (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (F:xz5 (qH s n→ V))
  (hr:W4.qAJ η F (qV n))
  (hfresh:W4.qAh η F (qV n))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H n f)
  (hz:∀ i j,n i=0→ n j=0→ i= j) (hF:F.Nonempty)
  (hlarge:t*(s*(2*k+1))+Fintype.card (qH s n)+2*s+2*(k*s)+2< η):
  WC.qL H (@ends s t) (2*k) 1:=by
 obtain ⟨f,hf⟩:=hF
 obtain ⟨T,hd⟩:=qEm H s t k η n hn F hr hfresh hinj hhom hz f hf hlarge
 exact qFa H hs hk _ T hd
end VV
namespace VW
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qHu (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hdeg:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hshade:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (δ η k t:ℕ) (hδ:0< δ) (hmin:∀ x,δ≤ degree H.Adj x)
  (hη:1≤ η) (hk:0< k) (hs:2≤ s) (b:Bool)
  (n:Fin s→ ℕ) (hn:∀ i,n i+1≤ 2*k)
  (hfreshLarge:2*Fintype.card (qH s n)< η)
  (hrouteLarge:t*(s*(2*k+1))+Fintype.card (qH s n)+2*s+2*(k*s)+2< η)
  (hfree:¬ WC.qL H (@VV.ends s t) (2*k) 1):
  W0.mass (qT H.Adj qA D L s n) (qg H qA D L η k b n)≤ 
   2*((Fintype.card (xz5 (qH s n) × qH s n):ℝ)*((η:ℝ)/δ)*
    W0.mass (qT H.Adj qA D L s n)
     (VD.qG H qA b n)):=by
 classical
 let F:=qg H qA D L η k b n
 have hgood:∀ f∈ F,qAR H qA D L η k b n f:=by
  intro f hf
  exact ((qa H qA D L η k b n f).mp (mem_filter.mp hf).1).1
 have hFhom:F⊆ VD.qG H qA b n:=by
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,(hgood f hf).hom,(hgood f hf).center_color⟩
 obtain ⟨P,hPF,hmass,hrestore,hfiber⟩:=VE.qAX H qA hdeg D L hD hL
  δ η hδ hmin n b F hFhom
 have hfresh:=VJ.qJQ H qA hdeg D L hD hL hshade
  η k hη b n hs hn hfreshLarge P hPF hfiber
 have hPempty:P=∅:=by
  by_contra hne
  have hP:P.Nonempty:=nonempty_iff_ne_empty.mpr hne
  obtain ⟨f,hf⟩:=hP
  have hz:=VN.qHI H qA hdeg D L hD hL hshade
   η k hη hk b n hs hn f (hPF hf)
  apply hfree
  exact VV.qDN H s t k η (by omega) hk n hn P
   hrestore hfresh (fun g hg=> (hgood g (hPF hg)).injective)
   (fun g hg=> (hgood g (hPF hg)).hom) hz ⟨f,hf⟩ hrouteLarge
 rw [hPempty] at hmass
 have hzero:W0.mass (qT H.Adj qA D L s n) (∅:xz5 (qH s n→ V))=0:=
  Finset.sum_empty
 rw [hzero] at hmass
 linarith only [hmass]
end VW
namespace VX
open Finset W8 Ws V7 VB
 Wh Wk WI
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
def qEN (n m:ℕ) (h:m≤ n) (p:Fin (n+2)→ V):Fin (m+2)→ V:=
 fun j=> p ⟨j.val,by omega⟩
noncomputable abbrev qKr (m n:Fin s→ ℕ) (h:∀ i,m i≤ n i)
  (f:qH s n→ V) (i:Fin s):
  qEN (n i) (m i) (h i) (qW n f i)= qW m (ql h f) i:=by
 funext j
 have hj:=j.isLt
 have hi:=h i
 change f (qY n i ⟨j.val,by omega⟩)= f (qi h (qY m i j))
 rw [V7.qEK]
noncomputable abbrev qIH (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n m:ℕ) (h:m≤ n) (p:Fin (m+2)→ V):
  (∑ q∈(univ:xz5 (Fin (n+2)→ V)).filter (fun q=> qEN n m h q= p),
   qB H.Adj qA D L (n+1) q)=
  qJ D L (n-m) (qA (p (Fin.last (m+1))))*
   qB H.Adj qA D L (m+1) p:=by
 classical
 obtain ⟨b,hb⟩:∃ b,n= m+b:=⟨n-m,by omega⟩
 subst n
 have he:m+b+1=(0+(m+1)+b):=by omega
 let e:(Fin (m+b+2)→ V) ≃ (Fin (0+(m+1)+b+1)→ V):=
  VU.qKT he
 have hpref:∀ q,qEN (m+b) m h q= qt 0 (m+1) b (e q):=by
  intro q
  funext j
  apply congrArg q
  apply Fin.ext
  simp only [qEN,qt,WD.qM,e,VU.qKT,
   Equiv.coe_fn_mk,VU.qCM,Fin.val_mk,Nat.zero_add]
 have hweight:∀ q,qB H.Adj qA D L (m+b+1) q=
   qB H.Adj qA D L (0+(m+1)+b) (e q):=by
  intro q
  exact (VU.qEk H.Adj qA D L he q).symm
 have hsum:(∑ q∈(univ:xz5 (Fin (m+b+2)→ V)).filter
   (fun q=> qEN (m+b) m h q= p),qB H.Adj qA D L (m+b+1) q)=
   ∑ q∈(univ:xz5 (Fin (0+(m+1)+b+1)→ V)).filter
    (fun q=> qt 0 (m+1) b q= p),qB H.Adj qA D L (0+(m+1)+b) q:=by
  simp_rw [Finset.sum_filter,hpref,hweight]
  exact e.sum_comp (fun q:Fin (0+(m+1)+b+1)→ V=>
   if qt 0 (m+1) b q= p then qB H.Adj qA D L (0+(m+1)+b) q else (0:ℝ))
 rw [hsum,Wk.qJN H.Adj (by intro x y h; exact H.adj_symm h)
  qA hc hd D L hD hL 0 m b p]
 simp only [WI.qJ,one_mul]
 congr 2
 omega
noncomputable abbrev qFW (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (m n:Fin s→ ℕ) (h:∀ i,m i≤ n i) (p:qH s m→ V):
  (∑ f∈(univ:xz5 (qH s n→ V)).filter (fun f=> ql h f= p),
   qT H.Adj qA D L s n f)≤ 
  (∏ i:Fin s,qJ D L (n i-m i) (qA (p (leaf s m i))))*
   qT H.Adj qA D L s m p:=by
 classical
 let F:=(univ:xz5 (qH s n→ V)).filter (fun f=> ql h f= p)
 let U:=fun i:Fin s=> (univ:xz5 (Fin (n i+2)→ V)).filter
  (fun q=> qEN (n i) (m i) (h i) q= qW m p i)
 let C:=(qI D L (qA (p (center s m))) /
  (degree H.Adj (p (center s m)):ℝ))^(s-1)
 have hC:0≤ C:=pow_nonneg
  (div_nonneg (qf D L hD hL _).le (xt0 _)) _
 have hx:∀ f∈ F,f (center s n)= p (center s m):=by
  intro f hf
  exact congrFun (mem_filter.mp hf).2 (center s m)
 have hpart:∀ f∈ F,∀ i,qW n f i∈ U i:=by
  intro f hf i
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [qKr]
  rw [(mem_filter.mp hf).2]
 have hPi:=VA.qAu F U (qW n)
  (fun f=> ∏ i:Fin s,qB H.Adj qA D L (n i+1) (qW n f i))
  (fun i q=> qB H.Adj qA D L (n i+1) q)
  (fun i q=> qP H.Adj qA D L hD hL _ _ _) hpart
  (qBB n F (p (center s m)) hx) (fun f hf=> le_rfl)
 have hsplit:(∑ f∈ F,qT H.Adj qA D L s n f)=
   C*∑ f∈ F,∏ i:Fin s,qB H.Adj qA D L (n i+1) (qW n f i):=by
  rw [Finset.mul_sum]
  apply xt3 rfl
  intro f hf
  rw [qAE,hx f hf]
 rw [hsplit]
 have hbound:=xt1 hPi hC
 have hU:∀ i:Fin s,
   (∑ q∈ U i,qB H.Adj qA D L (n i+1) q)=
   qJ D L (n i-m i) (qA (p (leaf s m i)))*
    qB H.Adj qA D L (m i+1) (qW m p i):=by
  intro i
  exact qIH H qA hc hd D L hD hL (n i) (m i) (h i) (qW m p i)
 simp_rw [hU] at hbound
 rw [Finset.prod_mul_distrib] at hbound
 simpa only [qAE,C,mul_assoc,mul_left_comm,mul_comm] using hbound
noncomputable abbrev qGe (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (m n:Fin s→ ℕ) (h:∀ i,m i≤ n i) (b:Bool)
  (F:xz5 (qH s n→ V)) (B:xz5 (qH s m→ V))
  (hB:∀ f∈ F,ql h f∈ B)
  (hcolors:∀ p∈ B,∀ i,qA (p (leaf s m i))= WZ.qC (m i+1) b):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   (∏ i:Fin s,qJ D L (n i-m i) (WZ.qC (m i+1) b))*
    ∑ p∈ B,qT H.Adj qA D L s m p:=by
 classical
 let w:=qT H.Adj qA D L s n
 have hsum:(∑ p∈ B,∑ f∈ F.filter (fun f=> ql h f= p),w f)=∑ f∈ F,w f:=by
  calc
   _=∑ p:qH s m→ V,∑ f∈ F.filter (fun f=> ql h f= p),w f:=by
    apply Finset.sum_subset (subset_univ _)
    intro p hp hpB
    have hempty:F.filter (fun f=> ql h f= p)=∅:=by
     apply eq_empty_iff_forall_notMem.mpr
     intro f hf
     obtain ⟨hfF,he⟩:=mem_filter.mp hf
     exact hpB (he ▸ hB f hfF)
    rw [hempty,sum_empty]
   _=_:=W0.qw (ql h) w F
 rw [← hsum,Finset.mul_sum]
 apply sum_le_sum
 intro p hp
 calc
  _≤ ∑ f∈(univ:xz5 (qH s n→ V)).filter (fun f=> ql h f= p),w f:=by
   apply sum_le_sum_of_subset_of_nonneg
   ·
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
   ·
    intro f hf hnot
    exact Wr.qj H.Adj qA D L hD hL s n _ _
  _≤ _:=by
   have hh:=qFW H qA hc hd D L hD hL m n h p
   simpa only [hcolors p hp] using hh
noncomputable abbrev qEc (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hc:∀ x y,R x y→ qA y=!(qA x))
  (hd:∀ x,0< degree R x) (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0)
  (hs:0< s) (m n:Fin s→ ℕ) (h:∀ i,m i≤ n i) (b:Bool):
  (∏ i:Fin s,qJ D L (n i-m i) (WZ.qC (m i+1) b))*
   (∑ p∈ qd s m qA b,qT R qA D L s m p)=
   ∑ f∈ qd s n qA b,qT R qA D L s n f:=by
 rw [qAy R qA hc hd D L s hs m b,qAy R qA hc hd D L s hs n b]
 have hprod:(∏ i:Fin s,qJ D L (n i-m i)
   (WZ.qC (m i+1) b))*
   (∏ i:Fin s,qN D L (m i+1) b)=∏ i:Fin s,qN D L (n i+1) b:=by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hh:=Wi.qBb D L hD hL (m i) (n i-m i) b
  have he:(m i+1)+(n i-m i)= n i+1:=by have hi:=h i; omega
  rw [he] at hh
  exact hh.symm
 calc
  _=(qI D L b)^(s-1)*
    ((∏ i:Fin s,qJ D L (n i-m i) (WZ.qC (m i+1) b))*
     (∏ i:Fin s,qN D L (m i+1) b))*
    ∑ x∈ univ.filter (fun x=> qA x= b),(degree R x:ℝ):=by ring
  _=_:=by rw [hprod]
end VX
namespace VY
open Finset W8 Ws V7 VB
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qFD (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:Fin s→ ℕ) (F:xz5 (qH s n→ V)) (x:V)
  (U:∀ i:Fin s,xz5 (Fin (n i+2)→ V))
  (hx:∀ f∈ F,f (center s n)= x)
  (hpart:∀ f∈ F,∀ i,qW n f i∈ U i):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   (qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)*
    ∏ i,∑ p∈ U i,qB H.Adj qA D L (n i+1) p:=by
 classical
 have hp:=VA.qAu F U (qW n)
  (fun f=> ∏ i,qB H.Adj qA D L (n i+1) (qW n f i))
  (fun i=> qB H.Adj qA D L (n i+1))
  (fun i p=> qP H.Adj qA D L hD hL _ _ _) hpart
  (qBB n F x hx) (fun f hf=> le_rfl)
 have hweight:(∑ f∈ F,qT H.Adj qA D L s n f)=
   (qI D L (qA x)/(degree H.Adj x:ℝ))^(s-1)*
    ∑ f∈ F,∏ i,qB H.Adj qA D L (n i+1) (qW n f i):=by
  rw [Finset.mul_sum]
  apply xt3 rfl
  intro f hf
  rw [qAE,hx f hf]
 rw [hweight]
 exact xt1 hp (pow_nonneg
  (div_nonneg (qf D L hD hL _).le (xt0 _)) _)
noncomputable abbrev qGE (u d A w:ℝ) (hd:d ≠ 0) (a:ℕ):
  (u/d)^a*(w*(d*A)^a)=(u*A)^a*w:=by
 rw [mul_pow,div_pow]
 field_simp [hd]
 <;> ring
noncomputable abbrev qHG (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (i:Fin s) (F:xz5 (qH s (fun _=> n)→ V))
  (p:Fin (n+2)→ V) (hp:∀ f∈ F,qW (fun _=> n) f i= p):
  (∑ f∈ F,qT H.Adj qA D L s (fun _=> n) f)≤ 
   (qI D L (qA (p 0))*qN D L (n+1) (qA (p 0)))^(s-1)*
    qB H.Adj qA D L (n+1) p:=by
 classical
 let U:=fun j:Fin s=> if j= i then {p} else
  (univ:xz5 (Fin (n+2)→ V)).filter (fun q=> q 0= p 0)
 have hx:∀ f∈ F,f (center s (fun _:Fin s=> n))= p 0:=by
  intro f hf
  exact congrFun (hp f hf) 0
 have hpart:∀ f∈ F,∀ j,qW (fun _=> n) f j∈ U j:=by
  intro f hf j
  by_cases hj:j= i
  ·
   simp only [U,if_pos hj,mem_singleton]
   simpa only [hj] using hp f hf
  ·
   simp only [U,if_neg hj,mem_filter,mem_univ,true_and]
   exact hx f hf
 have hprod:(∏ j:Fin s,∑ q∈ U j,qB H.Adj qA D L (n+1) q)=
   qB H.Adj qA D L (n+1) p*
    ((degree H.Adj (p 0):ℝ)*qN D L (n+1) (qA (p 0)))^(s-1):=by
  rw [← Finset.mul_prod_erase (univ:xz5 (Fin s))
   (fun j=> ∑ q∈ U j,qB H.Adj qA D L (n+1) q) (mem_univ i)]
  simp only [U,if_pos rfl,sum_singleton]
  congr 1
  calc
   _=∏ _j∈(univ:xz5 (Fin s)).erase i,
     ((degree H.Adj (p 0):ℝ)*qN D L (n+1) (qA (p 0))):=by
    apply prod_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1]
    exact WS.qCL H.Adj qA hc hd D L (n+1) (p 0)
   _=_:=by simp
 have hh:=qFD H qA D L hD hL (fun _=> n) F (p 0) U hx hpart
 rw [hprod,qGE _ _ _ _ (by exact_mod_cast ne_of_gt (hd (p 0))) (s-1)] at hh
 exact hh
noncomputable abbrev qEt (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (i:Fin s) (F:xz5 (qH s (fun _=> n)→ V))
  (B:xz5 (Fin (n+2)→ V)) (b:Bool)
  (hp:∀ f∈ F,qW (fun _=> n) f i∈ B)
  (hb:∀ p∈ B,qA (p 0)= b):
  (∑ f∈ F,qT H.Adj qA D L s (fun _=> n) f)≤ 
   (qI D L b*qN D L (n+1) b)^(s-1)*
    ∑ p∈ B,qB H.Adj qA D L (n+1) p:=by
 classical
 let key:=fun f:qH s (fun _=> n)→ V=> qW (fun _=> n) f i
 let w:=qT H.Adj qA D L s (fun _=> n)
 have hsum:(∑ p∈ B,∑ f∈ F.filter (fun f=> key f= p),w f)=∑ f∈ F,w f:=by
  calc
   _=∑ p:Fin (n+2)→ V,∑ f∈ F.filter (fun f=> key f= p),w f:=by
    apply Finset.sum_subset (subset_univ _)
    intro p hpuniv hpB
    have hempty:F.filter (fun f=> key f= p)=∅:=by
     apply eq_empty_iff_forall_notMem.mpr
     intro f hf
     obtain ⟨hfF,he⟩:=mem_filter.mp hf
     exact hpB (he ▸ hp f hfF)
    rw [hempty,sum_empty]
   _=_:=W0.qw key w F
 rw [← hsum,Finset.mul_sum]
 apply sum_le_sum
 intro p hpB
 have hh:=qHG H qA hc hd D L hD hL n i
  (F.filter (fun f=> key f= p)) p (fun f hf=> (mem_filter.mp hf).2)
 simpa only [hb p hpB] using hh
noncomputable abbrev qDy (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (i:Fin s) (F:xz5 (qH s (fun _=> n)→ V))
  (B:xz5 (Fin (n+2)→ V)) (b:Bool) (ε:ℝ)
  (hp:∀ f∈ F,qW (fun _=> n) f i∈ B)
  (hb:∀ p∈ B,qA (p 0)= b)
  (hsmall:(∑ p∈ B,qB H.Adj qA D L (n+1) p)≤ 
   ε*∑ p∈ WH.qG H.Adj qA (n+1) b,
    qB H.Adj qA D L (n+1) p):
  (∑ f∈ F,qT H.Adj qA D L s (fun _=> n) f)≤ 
   ε*∑ f∈ qd s (fun _=> n) qA b,
    qT H.Adj qA D L s (fun _=> n) f:=by
 have hs:0< s:=by have hi:=i.isLt; omega
 let C:=(qI D L b*qN D L (n+1) b)^(s-1)
 have hC:0≤ C:=pow_nonneg (xt5 (qf D L hD hL _).le
  (qBE D L hD hL _ _).le) _
 have hnorm:C*(∑ p∈ WH.qG H.Adj qA (n+1) b,
   qB H.Adj qA D L (n+1) p)=
   ∑ f∈ qd s (fun _=> n) qA b,
    qT H.Adj qA D L s (fun _=> n) f:=by
  rw [WV.qu H.Adj qA hc hd D L hD hL,
   qAy H.Adj qA hc hd D L s hs (fun _=> n) b]
  simp only [prod_const,card_univ,Fintype.card_fin]
  obtain ⟨a,ha⟩:∃ a,s= a+1:=⟨s-1,by omega⟩
  dsimp only [C]
  rw [ha]
  simp only [Nat.add_sub_cancel,mul_pow,pow_succ]
  ring
 calc
  _≤ C*∑ p∈ B,qB H.Adj qA D L (n+1) p:=
   qEt H qA hc hd D L hD hL n i F B b hp hb
  _≤ C*(ε*∑ p∈ WH.qG H.Adj qA (n+1) b,
    qB H.Adj qA D L (n+1) p):=xt1 hsmall hC
  _= ε*(C*∑ p∈ WH.qG H.Adj qA (n+1) b,
    qB H.Adj qA D L (n+1) p):=by ring
  _=_:=by rw [hnorm]
end VY
namespace VZ
open Finset W8 Ws V7 VB
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
def qAG (n:ℕ) (i j:Fin s) (u:Fin ((n+1)+(n+1)+1)):
  qH s (fun _=> n):=
 if hu:u.val≤ n+1 then qY (fun _=> n) i ⟨n+1-u.val,by omega⟩
 else qY (fun _=> n) j ⟨u.val-(n+1),by have hi:=u.isLt; omega⟩
def qBs (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  Fin ((n+1)+(n+1)+1)→ V:=f ∘ qAG n i j
noncomputable abbrev qBg (n:Fin s→ ℕ) (i:Fin s) (u:Fin (n i+2)):
  qY n i u= center s n↔ u=0:=by
 cases u using Fin.cases with
 | zero=> simp [qY]
 | succ u=> simp [qY,center,Fin.succ_ne_zero]
noncomputable abbrev qIZ (n:ℕ) (i j:Fin s) (u:Fin (n+2)):
  qAG n i j ⟨u.val,by have hu:=u.isLt; omega⟩=
   qY (fun _=> n) i u.rev:=by
 unfold qAG
 dsimp only [Fin.val_mk]
 split_ifs with hu
 ·
  apply congrArg (qY (fun _=> n) i)
  apply Fin.ext
  simp only [Fin.val_mk,Fin.val_rev]
  omega
 ·
  have hlt:=u.isLt
  omega
noncomputable abbrev qHd (n:ℕ) (i j:Fin s) (u:Fin (n+2)):
  qAG n i j ⟨n+1+u.val,by have hu:=u.isLt; omega⟩=
   qY (fun _=> n) j u:=by
 unfold qAG
 dsimp only [Fin.val_mk]
 split_ifs with hu
 ·
  have hu0:u=0:=Fin.ext (by simp only [Fin.val_zero]; omega)
  have hleft:qY (fun _=> n) i
    ⟨n+1-(n+1+u.val),by omega⟩= center s (fun _=> n):=
   (qBg (fun _=> n) i _).mpr (Fin.ext (by simp only [Fin.val_mk,Fin.val_zero]; omega))
  have hright:qY (fun _=> n) j u= center s (fun _=> n):=
   (qBg (fun _=> n) j u).mpr hu0
  exact hleft.trans hright.symm
 ·
  apply congrArg (qY (fun _=> n) j)
  apply Fin.ext
  dsimp only [Fin.val_mk]
  omega
noncomputable abbrev qGK (n:ℕ) (i j:Fin s):
  qAG n i j ⟨n+1,by omega⟩= center s (fun _=> n):=by
 unfold qAG
 dsimp only [Fin.val_mk]
 split_ifs with hu
 ·
  exact (qBg (fun _=> n) i _).mpr
   (Fin.ext (by simp only [Fin.val_mk,Fin.val_zero]; omega))
 ·
  omega
noncomputable abbrev qFe (n:ℕ) (i j:Fin s):
  qAG n i j ⟨n,by omega⟩= Sum.inr ⟨i,(0:Fin (n+1))⟩:=by
 have hh:=qIZ n i j (⟨n,by omega⟩:Fin (n+2))
 have hi:(⟨n,by omega⟩:Fin (n+2)).rev=(0:Fin (n+1)).succ:=
  Fin.ext (by simp only [Fin.val_rev,Fin.val_mk,Fin.val_succ,Fin.val_zero]; omega)
 exact hh.trans (congrArg (qY (fun _=> n) i) hi)
noncomputable abbrev qGD (n:ℕ) (i j:Fin s):
  qAG n i j ⟨n+2,by omega⟩= Sum.inr ⟨j,(0:Fin (n+1))⟩:=by
 have hh:=qHd n i j ((0:Fin (n+1)).succ)
 exact hh
noncomputable abbrev qEX (n:ℕ) (i j:Fin s) (hij:i ≠ j):
  Function.Injective (qAG n i j):=by
 intro u v huv
 unfold qAG at huv
 split_ifs at huv with hu hv hv
 ·
  have he:=congrArg Fin.val (qAg (fun _=> n) i huv)
  apply Fin.ext
  change n+1-u.val= n+1-v.val at he
  omega
 ·
  have hc:=VT.qCx (fun _:Fin s=> n) i j hij _ _ huv
  have hz:=(qBg (fun _:Fin s=> n) j _).mp (huv.symm.trans hc)
  have hvz:=congrArg Fin.val hz
  change v.val-(n+1)=0 at hvz
  omega
 ·
  have hc:=VT.qCx (fun _:Fin s=> n) j i (Ne.symm hij) _ _ huv
  have hz:=(qBg (fun _:Fin s=> n) j _).mp hc
  have huz:=congrArg Fin.val hz
  change u.val-(n+1)=0 at huz
  omega
 ·
  have he:=congrArg Fin.val (qAg (fun _=> n) j huv)
  apply Fin.ext
  change u.val-(n+1)= v.val-(n+1) at he
  omega
noncomputable abbrev qDp (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  WD.qM (qBs n i j f) 0 (n+1) (by omega)=
   (qW (fun _=> n) f i) ∘ Fin.rev:=by
 funext u
 change f (qAG n i j ⟨0+u.val,by have hu:=u.isLt; omega⟩)=
  f (qY (fun _=> n) i u.rev)
 have he:(⟨0+u.val,by have hu:=u.isLt; omega⟩:Fin ((n+1)+(n+1)+1))=
   ⟨u.val,by have hu:=u.isLt; omega⟩:=Fin.ext (Nat.zero_add _)
 exact congrArg f ((congrArg (qAG n i j) he).trans (qIZ n i j u))
noncomputable abbrev qEY (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  WD.qM (qBs n i j f) (n+1) (n+1) (by omega)=
   qW (fun _=> n) f j:=by
 funext u
 change f (qAG n i j ⟨n+1+u.val,by have hu:=u.isLt; omega⟩)=
  f (qY (fun _=> n) j u)
 exact congrArg f (qHd n i j u)
noncomputable abbrev qGX (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  WD.qM (qBs n i j f) n 2 (by omega)=
   V8.qBP (fun _=> n) f i j:=by
 funext u
 fin_cases u
 ·
  exact congrArg f (qFe n i j)
 ·
  exact congrArg f (qGK n i j)
 ·
  exact congrArg f (qGD n i j)
open WD WN
noncomputable abbrev qFx (R:V→ V→ Prop) [xz2 R] (q:V→ ℝ)
  (a b:ℕ) (ha:0< a) (hb:0< b) (f:Fin (a+b+1)→ V):
  qD R q (List.ofFn f)= q (f ⟨a,by omega⟩)*
   qD R q (List.ofFn (qM f 0 a (by omega)))*
   qD R q (List.ofFn (qM f a b (by omega))):=by
 let P:=List.ofFn (qLC a b f)
 let Q:=List.ofFn (Fin.tail (qM f a b (by omega)))
 let y:=f ⟨a,by omega⟩
 have hP:P ≠ []:=by
  intro h
  have hh:=congrArg List.length h
  simp only [P,List.length_ofFn,List.length_nil] at hh
  omega
 have hQ:Q ≠ []:=by
  intro h
  have hh:=congrArg List.length h
  simp only [Q,List.length_ofFn,List.length_nil] at hh
  omega
 obtain ⟨x,A,hA⟩:=List.exists_cons_of_ne_nil hP
 let z:=Q.getLast hQ
 let B:=Q.dropLast
 have hB:Q= B++[z]:=(List.dropLast_append_getLast hQ).symm
 have hr:List.ofFn (qM f a b (by omega))= y::Q:=by
  rw [List.ofFn_succ]
  rfl
 rw [qJa,qIF,hr]
 change qD R q (P++y::Q)=
  q y*qD R q (P++[y])*qD R q (y::Q)
 rw [hA,hB]
 simpa only [List.cons_append,List.append_assoc] using WE.qDx R q x y z A B
noncomputable abbrev qHm (R:V→ V→ Prop) [xz2 R]
  (qA:V→ Bool) (hd:∀ x,0< degree R x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (a b:ℕ) (ha:0< a) (hb:0< b) (f:Fin (a+b+1)→ V):
  qB R qA D L (a+b) f=
   (qI D L (qA (f ⟨a,by omega⟩))/(degree R (f ⟨a,by omega⟩):ℝ))*
   qB R qA D L a (qM f 0 a (by omega))*
   qB R qA D L b (qM f a b (by omega)):=by
 rw [qAM R qA hd D L hD hL (a+b) (by omega),
  qAM R qA hd D L hD hL a ha,qAM R qA hd D L hD hL b hb]
 exact qFx R _ a b ha hb f
noncomputable abbrev qDu (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  qBs n i j f ⟨n+1,by omega⟩= f (center s (fun _=> n)):=by
 exact congrArg f (qGK n i j)
noncomputable abbrev qKD (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  qB H.Adj qA D L ((n+1)+(n+1)) (qBs n i j f)=
   (qI D L (qA (f (center s (fun _=> n)))) /
    (degree H.Adj (f (center s (fun _=> n))):ℝ))*
   qB H.Adj qA D L (n+1) (qW (fun _=> n) f i)*
   qB H.Adj qA D L (n+1) (qW (fun _=> n) f j):=by
 rw [qHm H.Adj qA hd D L hD hL (n+1) (n+1) (by omega) (by omega),
  qDp,qEY,qDu]
 have hr:=qDS H.Adj (by intro x y h; exact H.adj_symm h) qA hd D L hD hL
  n (qW (fun _=> n) f i)
 change qB H.Adj qA D L (n+1) ((qW (fun _=> n) f i) ∘ Fin.rev)=_ at hr
 exact congrArg (fun z=> (qI D L (qA (f (center s (fun _=> n)))) /
  (degree H.Adj (f (center s (fun _=> n))):ℝ))*z*
   qB H.Adj qA D L (n+1) (qW (fun _=> n) f j)) hr
noncomputable abbrev qJT (n:ℕ) (i j:Fin s) (f g:qH s (fun _=> n)→ V)
  (h:qBs n i j f= qBs n i j g):
  qW (fun _=> n) f i= qW (fun _=> n) g i∧
   qW (fun _=> n) f j= qW (fun _=> n) g j:=by
 constructor
 ·
  have hh:=congrArg (fun p=> qM p 0 (n+1) (by omega)) h
  rw [qDp,qDp] at hh
  funext a
  have ha:=congrFun hh a.rev
  simpa only [Function.comp_apply,Fin.rev_rev] using ha
 ·
  have hh:=congrArg (fun p=> qM p (n+1) (n+1) (by omega)) h
  simpa only [qEY] using hh
noncomputable abbrev qLE (n:ℕ) (i j:Fin s) (f:qH s (fun _=> n)→ V):
  List.ofFn (qBs n i j f)=
   (List.ofFn (qW (fun _=> n) f i)).reverse.dropLast++
    List.ofFn (qW (fun _=> n) f j):=by
 have hl:=qIF (n+1) (n+1) (qBs n i j f)
 rw [qDp] at hl
 have hrev:List.ofFn ((qW (fun _=> n) f i) ∘ Fin.rev)=
   (List.ofFn (qW (fun _=> n) f i)).reverse:=qCQ _
 rw [hrev] at hl
 have hfront:=congrArg List.dropLast hl
 simp only [List.dropLast_concat] at hfront
 rw [qJa,qEY,← hfront]
noncomputable abbrev qKe (H:xz6 V) (n:ℕ) (i j:Fin s)
  (f:qH s (fun _=> n)→ V) (hf:Hom H (fun _=> n) f):
  (List.ofFn (qBs n i j f)).IsChain H.Adj:=by
 rw [qLE]
 let P:=List.ofFn (qW (fun _=> n) f i)
 let Q:=List.ofFn (qW (fun _=> n) f j)
 have hP:P.IsChain H.Adj:=qAn H (fun _=> n) f hf i
 have hQ:Q.IsChain H.Adj:=qAn H (fun _=> n) f hf j
 have hheadP:P.head?= some (f (center s (fun _=> n))):=by
  simp only [P,List.ofFn_succ,List.head?_cons,qBL]
 have hheadQ:Q.head?= some (f (center s (fun _=> n))):=by
  simp only [Q,List.ofFn_succ,List.head?_cons,qBL]
 exact WM.qBm H.Adj P.reverse Q (f (center s (fun _=> n)))
  (List.isChain_reverse.mpr (hP.imp (fun x y h=> H.adj_symm h))) hQ
  (by rw [List.getLast?_reverse]; exact hheadP) hheadQ
open VY
set_option maxHeartbeats 1800000 in
noncomputable abbrev qGU (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (i j:Fin s) (hij:i ≠ j)
  (F:xz5 (qH s (fun _=> n)→ V))
  (p:Fin ((n+1)+(n+1)+1)→ V) (hp:∀ f∈ F,qBs n i j f= p):
  (∑ f∈ F,qT H.Adj qA D L s (fun _=> n) f)≤ 
   (qI D L (qA (p ⟨n+1,by omega⟩))*
    qN D L (n+1) (qA (p ⟨n+1,by omega⟩)))^(s-2)*
   qB H.Adj qA D L ((n+1)+(n+1)) p:=by
 classical
 by_cases hF:F.Nonempty
 ·
  obtain ⟨f,hf⟩:=hF
  let x:=f (center s (fun _:Fin s=> n))
  let C:=(qI D L (qA x)/(degree H.Adj x:ℝ))
  let A:=qN D L (n+1) (qA x)
  let wi:=qB H.Adj qA D L (n+1) (qW (fun _=> n) f i)
  let wj:=qB H.Adj qA D L (n+1) (qW (fun _=> n) f j)
  let U:=fun a:Fin s=> if a= i then {qW (fun _=> n) f i} else
   if a= j then {qW (fun _=> n) f j} else
    (univ:xz5 (Fin (n+2)→ V)).filter (fun q=> q 0= x)
  have hlegs:∀ g∈ F,qW (fun _=> n) g i= qW (fun _=> n) f i∧
    qW (fun _=> n) g j= qW (fun _=> n) f j:=by
   intro g hg
   exact qJT n i j g f ((hp g hg).trans (hp f hf).symm)
  have hx:∀ g∈ F,g (center s (fun _:Fin s=> n))= x:=by
   intro g hg
   exact congrFun (hlegs g hg).1 0
  have hpart:∀ g∈ F,∀ a,qW (fun _=> n) g a∈ U a:=by
   intro g hg a
   by_cases hai:a= i
   ·
    subst a
    simpa only [U,if_pos rfl,ite_true,ite_false,mem_singleton] using (hlegs g hg).1
   ·
    by_cases haj:a= j
    ·
     subst a
     simpa only [U,if_neg (Ne.symm hij),if_pos rfl,ite_true,ite_false,mem_singleton] using (hlegs g hg).2
    ·
     simp only [U,if_neg hai,if_neg haj,mem_filter,mem_univ,true_and]
     exact hx g hg
  have hprod:(∏ a:Fin s,∑ q∈ U a,qB H.Adj qA D L (n+1) q)=
    wi*(wj*((degree H.Adj x:ℝ)*A)^(s-2)):=by
   let Fval:=fun a:Fin s=> ∑ q∈ U a,qB H.Adj qA D L (n+1) q
   let S0:=(univ:xz5 (Fin s)).erase i
   let S1:=S0.erase j
   have hi:i∈(univ:xz5 (Fin s)):=mem_univ i
   have hj:j∈ S0:=mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩
   have hfirst:(∏ a:Fin s,Fval a)= Fval i*(∏ a∈ S0,Fval a):=
    (Finset.mul_prod_erase univ Fval hi).symm
   have hsecond:(∏ a∈ S0,Fval a)= Fval j*(∏ a∈ S1,Fval a):=
    (Finset.mul_prod_erase S0 Fval hj).symm
   have hwi:Fval i= wi:=by
    simp only [Fval,U,if_pos rfl,ite_true,ite_false,sum_singleton]
    rfl
   have hwj:Fval j= wj:=by
    simp only [Fval,U,if_neg (Ne.symm hij),if_pos rfl,ite_true,ite_false,sum_singleton]
    rfl
   have hcard:S1.card= s-2:=by
    rw [Finset.card_erase_of_mem hj]
    change ((univ:xz5 (Fin s)).erase i).card-1= s-2
    rw [Finset.card_erase_of_mem hi,card_univ,Fintype.card_fin]
    omega
   have hrest:(∏ a∈ S1,Fval a)=((degree H.Adj x:ℝ)*A)^(s-2):=by
    calc
     _=∏ _a∈ S1,((degree H.Adj x:ℝ)*A):=by
      apply prod_congr rfl
      intro a ha
      have haj:a≠j:=(mem_erase.mp ha).1
      have hai:a≠i:=(mem_erase.mp (mem_erase.mp ha).2).1
      dsimp only [Fval,U]
      rw [if_neg hai,if_neg haj]
      exact WS.qCL H.Adj qA hc hd D L (n+1) x
     _=_:=by simp only [prod_const,hcard]
   change (∏ a:Fin s,Fval a)=_
   calc
    _= Fval i*(Fval j*(∏ a∈ S1,Fval a)):=
     hfirst.trans (congrArg (fun z=> Fval i*z) hsecond)
    _=_:=by rw [hwi,hwj,hrest]
  have hs:2≤ s:=by
   have hcard:(insert i ({j}:xz5 (Fin s))).card=2:=by simp [hij]
   have hh:=card_le_univ (insert i ({j}:xz5 (Fin s)))
   simp only [hcard,Fintype.card_fin] at hh
   exact hh
  have hC:C^(s-1)= C*C^(s-2):=by
   have he:s-1=(s-2)+1:=by omega
   rw [he,pow_succ,mul_comm]
  have hmass:=qFD H qA D L hD hL (fun _=> n) F x U hx hpart
  rw [hprod] at hmass
  have hw:C^(s-1)*(wi*(wj*((degree H.Adj x:ℝ)*A)^(s-2)))=
    (qI D L (qA x)*A)^(s-2)*(C*wi*wj):=by
   rw [hC]
   have hcancel:=qGE (qI D L (qA x)) (degree H.Adj x:ℝ) A (wi*wj)
    (by exact_mod_cast ne_of_gt (hd x)) (s-2)
   calc
    _= C*(C^(s-2)*((wi*wj)*((degree H.Adj x:ℝ)*A)^(s-2))):=by ring
    _= C*((qI D L (qA x)*A)^(s-2)*(wi*wj)):=by rw [hcancel]
    _=_:=by ring
  change _≤ C^(s-1)*(wi*(wj*((degree H.Adj x:ℝ)*A)^(s-2))) at hmass
  rw [hw] at hmass
  have hcenter:p ⟨n+1,by omega⟩= x:=by
   rw [← hp f hf]
   exact qDu n i j f
  have hweight:qB H.Adj qA D L ((n+1)+(n+1)) p= C*wi*wj:=by
   rw [← hp f hf]
   exact qKD H qA hd D L hD hL n i j f
  rw [hcenter,hweight]
  exact hmass
 ·
  rw [not_nonempty_iff_eq_empty.mp hF,sum_empty]
  exact xt5 (pow_nonneg (xt5 (qf D L hD hL _).le
   (qBE D L hD hL _ _).le) _) (qP H.Adj qA D L hD hL _ _ _)
noncomputable abbrev qGW (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (i j:Fin s) (hij:i ≠ j)
  (F:xz5 (qH s (fun _=> n)→ V))
  (B:xz5 (Fin ((n+1)+(n+1)+1)→ V)) (b:Bool)
  (hp:∀ f∈ F,qBs n i j f∈ B)
  (hb:∀ p∈ B,qA (p ⟨n+1,by omega⟩)= b):
  (∑ f∈ F,qT H.Adj qA D L s (fun _=> n) f)≤ 
   (qI D L b*qN D L (n+1) b)^(s-2)*
    ∑ p∈ B,qB H.Adj qA D L ((n+1)+(n+1)) p:=by
 classical
 let key:=qBs n i j (V:=V)
 let w:=qT H.Adj qA D L s (fun _=> n)
 have hsum:(∑ p∈ B,∑ f∈ F.filter (fun f=> key f= p),w f)=∑ f∈ F,w f:=by
  calc
   _=∑ p:Fin ((n+1)+(n+1)+1)→ V,
     ∑ f∈ F.filter (fun f=> key f= p),w f:=by
    apply Finset.sum_subset (subset_univ _)
    intro p hpuniv hpB
    have hempty:F.filter (fun f=> key f= p)=∅:=by
     apply eq_empty_iff_forall_notMem.mpr
     intro f hf
     obtain ⟨hfF,he⟩:=mem_filter.mp hf
     exact hpB (he ▸ hp f hfF)
    rw [hempty,sum_empty]
   _=_:=W0.qw key w F
 rw [← hsum,Finset.mul_sum]
 apply sum_le_sum
 intro p hpB
 have hh:=qGU H qA hc hd D L hD hL n i j hij
  (F.filter (fun f=> key f= p)) p (fun f hf=> (mem_filter.mp hf).2)
 simpa only [hb p hpB] using hh
noncomputable abbrev qHr (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0) (n:ℕ) (b:Bool):
  WI.qJ D L n b= qI D L b*qN D L n b:=by
 induction n generalizing b with
 | zero=>
  have hb:qI D L b ≠ 0:=by cases b<;> assumption
  simp only [WI.qJ,qN,mul_one_div_cancel hb]
 | succ n ih=>
  simp only [WI.qJ,qN,ih]
noncomputable abbrev qGS (D L:ℝ) (hD:D ≠ 0) (hL:L ≠ 0)
  (n:ℕ) (heven:(n+1)%2=0) (b:Bool):
  qN D L ((n+1)+(n+1)) b= qI D L b*(qN D L (n+1) b)^2:=by
 have hlen:n+1=2*((n+1)/2):=by omega
 have halt:WZ.qC (n+1) b= b:=by
  rw [hlen,WZ.qBI]
 rw [Wi.qBb D L hD hL n (n+1) b,halt,
  qHr D L hD hL]
 ring
noncomputable abbrev qGV (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (heven:(n+1)%2=0) (hs:2≤ s) (b:Bool):
  (qI D L b*qN D L (n+1) b)^(s-2)*
   (∑ p∈ WH.qG H.Adj qA ((n+1)+(n+1)) b,
    qB H.Adj qA D L ((n+1)+(n+1)) p)=
   ∑ f∈ qd s (fun _=> n) qA b,qT H.Adj qA D L s (fun _=> n) f:=by
 rw [WV.qu H.Adj qA hc hd D L hD hL,
  qAy H.Adj qA hc hd D L s (by omega) (fun _=> n) b,
  qGS D L (ne_of_gt hD) (ne_of_gt hL) n heven b]
 simp only [prod_const,card_univ,Fintype.card_fin,mul_pow]
 have h1:(s-2)+1= s-1:=by omega
 have h2:(s-2)+2= s:=by omega
 calc
  _=(qI D L b)^((s-2)+1)*(qN D L (n+1) b)^((s-2)+2)*
    ∑ x∈ univ.filter (fun x=> qA x= b),(degree H.Adj x:ℝ):=by
   rw [pow_add,pow_add]
   ring
  _=_:=by rw [h1,h2]
noncomputable abbrev qEu (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n:ℕ) (heven:(n+1)%2=0) (hs:2≤ s) (i j:Fin s) (hij:i ≠ j)
  (F:xz5 (qH s (fun _=> n)→ V))
  (B:xz5 (Fin ((n+1)+(n+1)+1)→ V)) (b:Bool) (ε:ℝ)
  (hp:∀ f∈ F,qBs n i j f∈ B)
  (hb:∀ p∈ B,qA (p ⟨n+1,by omega⟩)= b)
  (hsmall:(∑ p∈ B,qB H.Adj qA D L ((n+1)+(n+1)) p)≤ 
   ε*∑ p∈ WH.qG H.Adj qA ((n+1)+(n+1)) b,
    qB H.Adj qA D L ((n+1)+(n+1)) p):
  (∑ f∈ F,qT H.Adj qA D L s (fun _=> n) f)≤ 
   ε*∑ f∈ qd s (fun _=> n) qA b,qT H.Adj qA D L s (fun _=> n) f:=by
 let C:=(qI D L b*qN D L (n+1) b)^(s-2)
 have hC:0≤ C:=pow_nonneg (xt5 (qf D L hD hL _).le
  (qBE D L hD hL _ _).le) _
 have hnorm:=qGV H qA hc hd D L hD hL n heven hs b
 calc
  _≤ C*∑ p∈ B,qB H.Adj qA D L ((n+1)+(n+1)) p:=
   qGW H qA hc hd D L hD hL n i j hij F B b hp hb
  _≤ C*(ε*∑ p∈ WH.qG H.Adj qA ((n+1)+(n+1)) b,
    qB H.Adj qA D L ((n+1)+(n+1)) p):=xt1 hsmall hC
  _= ε*(C*∑ p∈ WH.qG H.Adj qA ((n+1)+(n+1)) b,
    qB H.Adj qA D L ((n+1)+(n+1)) p):=by ring
  _=_:=by rw [hnorm]
end VZ
namespace Va
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qJK (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η k:ℕ) (b:Bool) (n:Fin s→ ℕ)
  (F:xz5 (qH s n→ V))
  (hlight:∀ f∈ F,qAH H qA D L η n (qE H qA D L η k b n) f)
  (X:xz5 V) (hX:∀ f∈ F,∀ i,f (leaf s n i)∈ X):
  (∑ f∈ F,qT H.Adj qA D L s n f)≤ 
   (X.card:ℝ)^s*WD.qK η (qF n):=by
 classical
 let w:=qT H.Adj qA D L s n
 let key:=qU (V:=V) n
 have hw:∀ f,0≤ w f:=
  fun f=> Wr.qj H.Adj qA D L hD hL s n _ _
 have hbound:∀ z∈ F.image key,
   W0.mass w (W0.qb key F z)≤ 
    WD.qK η (qF n):=by
  intro z hz
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hz
  have hsub:F.filter (fun g=> key g= key f)⊆
    (qE H qA D L η k b n).filter (fun g=> key g= key f):=by
   intro g hg
   obtain ⟨hgF,hgkey⟩:=mem_filter.mp hg
   exact mem_filter.mpr ⟨(hlight g hgF).1,hgkey⟩
  calc
   _≤ W0.mass w ((qE H qA D L η k b n).filter
     (fun g=> key g= key f)):=W0.qFm hw hsub
   _≤ _:=(hlight f hf).2.le
 have hcard:(F.image key).card≤ X.card^s:=by
  calc
   _≤ (Fintype.piFinset (fun _:Fin s=> X)).card:=by
    apply card_le_card
    intro z hz
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hz
    exact Fintype.mem_piFinset.mpr (hX f hf)
   _=_:=by simp
 have hh:=W7.qDZ key w F
  (WD.qK η (qF n)) hbound
 have hscale:=xt2 (show ((F.image key).card:ℝ)≤ X.card^s by
  exact_mod_cast hcard) (WN.qh η (qF n))
 exact hh.trans hscale
end Va
namespace Vb
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBc (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η k N:ℕ) (hs:0< s) (b:Bool) (ε:ℝ) (hε:0≤ ε)
  (F:xz5 (qH s (fun _=> N)→ V))
  (hF:∀ f∈ F,qAR H qA D L η k b (fun _=> N) f)
  (hsmall:∀ m:Fin s→ ℕ,(∀ i,m i≤ N)→
   (∑ p∈ qg H qA D L η k b m,qT H.Adj qA D L s m p)≤ 
    ε*(∑ p∈ qd s m qA b,qT H.Adj qA D L s m p)):
  let Lgt:=F.filter (fun f=> qAH H qA D L η (fun _=> N)
   (qE H qA D L η k b (fun _=> N)) f)
  (∑ f∈ F \ Lgt,qT H.Adj qA D L s (fun _=> N) f)≤ 
   (((N+1)^s:ℕ):ℝ)*ε*
    (∑ f∈ qd s (fun _=> N) qA b,qT H.Adj qA D L s (fun _=> N) f):=by
 classical
 let n:=fun _:Fin s=> N
 let I:=Fin s→ Fin (N+1)
 let shape:=fun u:I=> fun i=> (u i).val
 have hshape:∀ u:I,∀ i,shape u i≤ n i:=by
  intro u i
  have hi:=(u i).isLt
  change (u i).val≤ N
  omega
 let C:=fun u:I=> F.filter (fun f=> ql (hshape u) f∈
  qg H qA D L η k b (shape u))
 let T:=∑ f∈ qd s n qA b,qT H.Adj qA D L s n f
 let Lgt:=F.filter (fun f=> qAH H qA D L η n (qE H qA D L η k b n) f)
 have hT:0≤ T:=xt4 (fun f hf=>
  Wr.qj H.Adj qA D L hD hL s n _ _)
 have hC:∀ u:I,(∑ f∈ C u,qT H.Adj qA D L s n f)≤ ε*T:=by
  intro u
  let B:=qg H qA D L η k b (shape u)
  let coeff:=∏ i:Fin s,WI.qJ D L (n i-shape u i)
   (WZ.qC (shape u i+1) b)
  have hcoeff:0≤ coeff:=prod_nonneg (fun i hi=>
   Wi.qAf D L hD.le hL.le _ _)
  have hproj:=VX.qGe H qA hc hd D L hD hL
   (shape u) n (hshape u) b (C u) B (fun f hf=> (mem_filter.mp hf).2) (by
    intro p hp i
    have ha:=((qa H qA D L η k b (shape u) p).mp (mem_filter.mp hp).1).1
    have hh:=WZ.qAO H.Adj qA hc (shape u i+1)
     (VB.qW (shape u) p i) (qAn H (shape u) p ha.hom i)
    rw [VB.qBL,VB.qCJ,ha.center_color] at hh
    exact hh)
  have hsmall':=hsmall (shape u) (hshape u)
  have hnorm:=VX.qEc H.Adj qA hc hd D L
   (ne_of_gt hD) (ne_of_gt hL) hs (shape u) n (hshape u) b
  calc
   _≤ coeff*(∑ p∈ B,qT H.Adj qA D L s (shape u) p):=hproj
   _≤ coeff*(ε*∑ p∈ qd s (shape u) qA b,
     qT H.Adj qA D L s (shape u) p):=xt1 hsmall' hcoeff
   _= ε*(coeff*∑ p∈ qd s (shape u) qA b,
     qT H.Adj qA D L s (shape u) p):=by ring
   _=_:=by rw [hnorm]
 have hcover:∀ f∈ F \ Lgt,∃ u:I,f∈ C u:=by
  intro f hf
  have hfF:=(mem_sdiff.mp hf).1
  have hnot:¬ qAH H qA D L η n (qE H qA D L η k b n) f:=by
   intro hh
   exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hfF,hh⟩)
  obtain ⟨m,hm,hh⟩:=qFA H qA D L η k b n f (hF f hfF) hnot
  let u:I:=fun i=> ⟨m i,by have hi:=hm i; change m i≤ N at hi; omega⟩
  refine ⟨u,mem_filter.mpr ⟨hfF,?_⟩⟩
  exact hh
 have hh:=Wn.qDk (qT H.Adj qA D L s n)
  (fun f=> Wr.qj H.Adj qA D L hD hL s n _ _)
  (F \ Lgt) C (ε*T) hC hcover
 simpa only [I,Fintype.card_fun,Fintype.card_fin,mul_assoc] using hh
end Vb
namespace Vc
open Finset W8 Ws V7 VB
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qFE (H:xz6 V) (n:Fin s→ ℕ) (f:qH s n→ V)
  (hc:∀ i,(List.ofFn (qW n f i)).IsChain H.Adj) (i:Fin s):
  H.Adj (f (center s n)) (f (Sum.inr ⟨i,0⟩)):=by
 have hh:=(List.isChain_ofFn.mp (hc i)) 0 (by omega)
 exact hh
noncomputable abbrev qKU (H:xz6 V) (n:Fin s→ ℕ) (f:qH s n→ V)
  (hc:∀ i,(List.ofFn (qW n f i)).IsChain H.Adj) (i:Fin s)
  (a:Fin (n i+1)) (ha:a.val+1< n i+1):
  H.Adj (f (Sum.inr ⟨i,a⟩)) (f (Sum.inr ⟨i,⟨a.val+1,ha⟩⟩)):=by
 have hh:=(List.isChain_ofFn.mp (hc i)) (a.val+1) (by omega)
 exact hh
noncomputable abbrev qHJ (H:xz6 V) (n:Fin s→ ℕ) (f:qH s n→ V)
  (hc:∀ i,(List.ofFn (qW n f i)).IsChain H.Adj):Hom H n f:=by
 intro u v huv
 cases u with
 | inl u=> cases v with
  | inl v=> exact False.elim huv
  | inr v=>
   obtain ⟨i,a⟩:=v
   change a.val=0 at huv
   have ha:a=0:=Fin.ext huv
   cases u
   rw [ha]
   exact qFE H n f hc i
 | inr u=>
  obtain ⟨i,a⟩:=u
  cases v with
  | inl v=>
   change a.val=0 at huv
   have ha:a=0:=Fin.ext huv
   cases v
   rw [ha]
   exact H.adj_symm (qFE H n f hc i)
  | inr v=>
   obtain ⟨j,b⟩:=v
   change i= j∧ Nat.dist a.val b.val=1 at huv
   obtain ⟨rfl,hab⟩:=huv
   by_cases hle:a.val≤ b.val
   ·
    rw [Nat.dist_eq_sub_of_le hle] at hab
    have ha:a.val+1< n i+1:=by have hb:=b.isLt; omega
    have he:b=⟨a.val+1,ha⟩:=Fin.ext (by dsimp only [Fin.val_mk] at*; omega)
    rw [he]
    exact qKU H n f hc i a ha
   ·
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega)] at hab
    have hb:b.val+1< n i+1:=by have ha:=a.isLt; omega
    have he:a=⟨b.val+1,hb⟩:=Fin.ext (by dsimp only [Fin.val_mk] at*; omega)
    rw [he]
    exact H.adj_symm (qKU H n f hc i b hb)
noncomputable abbrev qHK (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ)
  (f:qH s (fun _=> n)→ V) (hw:0< qT H.Adj qA D L s (fun _=> n) f):
  Hom H (fun _=> n) f:=
 qHJ H (fun _=> n) f
  (VO.qBw H qA hd D L hD hL s n f hw)
noncomputable def qAp (H:xz6 V) (s n:ℕ) (qA:V→ Bool) (b:Bool):
  xz5 (qH s (fun _=> n)→ V):=by
 classical
 exact (V6.qAe s n qA b).filter (Hom H (fun _=> n))
noncomputable abbrev qFM (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (b:Bool):
  (∑ f∈ qAp H s n qA b,qT H.Adj qA D L s (fun _=> n) f)=
   ∑ f∈ V6.qAe s n qA b,
    qT H.Adj qA D L s (fun _=> n) f:=by
 classical
 unfold qAp
 rw [Finset.sum_filter]
 apply xt3 rfl
 intro f hf
 by_cases hh:Hom H (fun _=> n) f
 ·
  rw [if_pos hh]
 ·
  have hzero:qT H.Adj qA D L s (fun _=> n) f=0:=by
   apply le_antisymm
   ·
    exact le_of_not_gt (fun hw=> hh (qHK H qA hd D L hD hL n f hw))
   ·
    exact Wr.qj H.Adj qA D L hD hL s (fun _=> n) _ _
  rw [if_neg hh,hzero]
end Vc
namespace Vd
open Finset W8 Ws V7 VB
 V8
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qKW (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η N:ℕ) (b:Bool) (ε:ℝ) (hε:0≤ ε)
  (F:xz5 (qH s (fun _=> N)→ V))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H (fun _=> N) f)
  (hb:∀ f∈ F,qA (f (center s (fun _=> N)))= b)
  (hsmall:∀ j:ℕ,0< j→ j≤ N+1→∀ c:Bool,
   (∑ p∈ WO.qX H.Adj qA D L η j c,
    qB H.Adj qA D L j p)≤ 
   ε*(∑ p∈ WH.qG H.Adj qA j c,
    qB H.Adj qA D L j p)) (i:Fin s):
  (∑ f∈ F.filter (fun f=> ¬ WD.qAH H.Adj qA D L η (N+1)
   (WD.qE H.Adj qA D L η (N+1)) (qW (fun _=> N) f i)),
   qT H.Adj qA D L s (fun _=> N) f)≤ 
   (((N+2:ℕ):ℝ)^2)*ε*
    ∑ f∈ qd s (fun _=> N) qA b,qT H.Adj qA D L s (fun _=> N) f:=by
 classical
 let P:=qAI H.Adj qA (N+1) b
 let Lgt:=P.filter (fun p=> p∈ WS.qs H.Adj qA D L η (N+1))
 let G:=F.filter (fun f=> ¬ WD.qAH H.Adj qA D L η (N+1)
  (WD.qE H.Adj qA D L η (N+1)) (qW (fun _=> N) f i))
 apply VY.qDy H qA hc hd D L hD hL N i G (P \ Lgt) b
  ((((N+2:ℕ):ℝ)^2)*ε)
 ·
  intro f hf
  obtain ⟨hfF,hfnot⟩:=mem_filter.mp hf
  apply mem_sdiff.mpr
  constructor
  ·
   exact mem_filter.mpr ⟨mem_univ _,hb f hfF,(hinj f hfF).comp (qAg _ i),
    qAn H (fun _=> N) f (hhom f hfF) i⟩
  ·
   intro hL
   exact hfnot (mem_filter.mp (mem_filter.mp hL).2)
 ·
  intro p hp
  exact (mem_filter.mp (mem_sdiff.mp hp).1).2.1
 ·
  exact Ww.qBc H qA hc hd D L hD hL η (N+1) (by omega) b ε hε hsmall
noncomputable abbrev qJu (N:ℕ) (hN:(N+1)%2=0) (b:Bool):
  WZ.qC N b=!b:=by
 have he:N=2*(N/2)+1:=by omega
 rw [he,WZ.qC]
 rw [WZ.qBI]
noncomputable abbrev qGy (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η N:ℕ) (hN:0< N) (heven:(N+1)%2=0) (b:Bool) (ε:ℝ) (hε:0≤ ε)
  (F:xz5 (Fin ((N+1)+(N+1)+1)→ V))
  (hbad:∀ p∈ F,WD.qM p N 2 (by omega)∈
   qAI H.Adj qA 2 (!b) \ (qAI H.Adj qA 2 (!b)).filter
    (fun q=> q∈ WS.qs H.Adj qA D L η 2))
  (hsmall:∀ j:ℕ,0< j→ j≤ N+1→∀ c:Bool,
   (∑ p∈ WO.qX H.Adj qA D L η j c,
    qB H.Adj qA D L j p)≤ 
   ε*(∑ p∈ WH.qG H.Adj qA j c,
    qB H.Adj qA D L j p)):
  (∑ p∈ F,qB H.Adj qA D L ((N+1)+(N+1)) p)≤ 
   (9*ε)*(∑ p∈ WH.qG H.Adj qA ((N+1)+(N+1)) b,
    qB H.Adj qA D L ((N+1)+(N+1)) p):=by
 classical
 let P:=qAI H.Adj qA 2 (!b)
 let B:=P \ P.filter (fun q=> q∈ WS.qs H.Adj qA D L η 2)
 have hlen:(N+1)+(N+1)= N+(1+1)+N:=by omega
 let G:=F.image (VU.qCM hlen)
 have hB:∀ p∈ G,Wh.qt N (1+1) N p∈ B:=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
  change WD.qM (VU.qCM hlen q) N 2 _∈ B
  rw [VU.qIN]
  exact hbad q hq
 have hBchain:∀ p∈ B,(List.ofFn p).IsChain H.Adj:=by
  intro p hp
  exact (mem_filter.mp (mem_sdiff.mp hp).1).2.2.2
 have hBstart:∀ p∈ B,qA (p 0)=!b:=by
  intro p hp
  exact (mem_filter.mp (mem_sdiff.mp hp).1).2.1
 have hBsmall:(∑ p∈ B,qB H.Adj qA D L 2 p)≤ 
   (9*ε)*∑ p∈ WH.qG H.Adj qA 2 (!b),
    qB H.Adj qA D L 2 p:=by
  have hh:=Ww.qBc H qA hc hd D L hD hL η 2 (by omega) (!b) ε hε
   (fun j hj hj2 c=> hsmall j hj (by omega) c)
  change (∑ p∈ B,qB H.Adj qA D L 2 p)≤ 
   ((3:ℝ)^2*ε)*(∑ p∈ WH.qG H.Adj qA 2 (!b),
    qB H.Adj qA D L 2 p) at hh
  rw [show (3:ℝ)^2=9 by norm_num] at hh
  exact hh
 have hh:=Wi.qBH H qA hc hd D L hD hL
  N 1 N b (!b) (qJu N heven b).symm G B hB hBchain hBstart (9*ε) hBsmall
 rw [VU.qJk H.Adj qA D L hlen F] at hh
 have hnorm:=congrArg (fun ℓ:ℕ=> ∑ p∈ WH.qG H.Adj qA ℓ b,
  qB H.Adj qA D L ℓ p) hlen
 rw [← hnorm] at hh
 exact hh
set_option maxHeartbeats 1800000 in
noncomputable abbrev qJw (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η N:ℕ) (hN:0< N) (heven:(N+1)%2=0) (hs:2≤ s)
  (b:Bool) (ε:ℝ) (hε:0≤ ε)
  (F:xz5 (qH s (fun _=> N)→ V))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H (fun _=> N) f)
  (hb:∀ f∈ F,qA (f (center s (fun _=> N)))= b)
  (hsmall:∀ j:ℕ,0< j→ j≤ N+1→∀ c:Bool,
   (∑ p∈ WO.qX H.Adj qA D L η j c,
    qB H.Adj qA D L j p)≤ 
   ε*(∑ p∈ WH.qG H.Adj qA j c,
    qB H.Adj qA D L j p)) (i j:Fin s) (hij:i ≠ j):
  (∑ f∈ F.filter (fun f=> ¬ WD.qAH H.Adj qA D L η 2
   (WD.qE H.Adj qA D L η 2) (qBP (fun _=> N) f i j)),
   qT H.Adj qA D L s (fun _=> N) f)≤ 
   (9*ε)*∑ f∈ qd s (fun _=> N) qA b,qT H.Adj qA D L s (fun _=> N) f:=by
 classical
 let G:=F.filter (fun f=> ¬ WD.qAH H.Adj qA D L η 2
  (WD.qE H.Adj qA D L η 2) (qBP (fun _=> N) f i j))
 let B:=G.image (VZ.qBs N i j)
 have hbad:∀ p∈ B,WD.qM p N 2 (by omega)∈
   qAI H.Adj qA 2 (!b) \ (qAI H.Adj qA 2 (!b)).filter
    (fun q=> q∈ WS.qs H.Adj qA D L η 2):=by
  intro p hp
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hp
  obtain ⟨hfF,hfnot⟩:=mem_filter.mp hf
  let q:=VZ.qBs N i j f
  have hqinj:Function.Injective q:=(hinj f hfF).comp
   (VZ.qEX N i j hij)
  have hqchain:=VZ.qKe H N i j f (hhom f hfF)
  have hpair:=VZ.qGX N i j f
  rw [hpair]
  apply mem_sdiff.mpr
  constructor
  ·
   apply mem_filter.mpr
   refine ⟨mem_univ _,?_,?_,?_⟩
   ·
    have he:=Vc.qFE H (fun _=> N) f
     (fun a=> qAn H (fun _=> N) f (hhom f hfF) a) i
    have hflip:=hc _ _ he
    rw [hb f hfF] at hflip
    exact hflip
   ·
    rw [← hpair]
    exact WD.qCR q hqinj N 2 (by omega)
   ·
    rw [← hpair]
    exact WD.qCi H.Adj q hqchain N 2 (by omega)
  ·
   intro hL
   exact hfnot (mem_filter.mp (mem_filter.mp hL).2)
 apply VZ.qEu H qA hc hd D L hD hL N heven hs i j hij G B b (9*ε)
 ·
  intro f hf
  exact mem_image.mpr ⟨f,hf,rfl⟩
 ·
  intro p hp
  obtain ⟨f,hf,rfl⟩:=mem_image.mp hp
  rw [VZ.qDu]
  exact hb f (mem_filter.mp hf).1
 ·
  exact qGy H qA hc hd D L hD hL η N hN heven b ε hε B hbad hsmall
set_option maxHeartbeats 1800000 in
noncomputable abbrev qHg (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (η k N:ℕ) (hN:0< N) (heven:(N+1)%2=0) (hs:2≤ s)
  (b:Bool) (ε:ℝ) (hε:0≤ ε)
  (F:xz5 (qH s (fun _=> N)→ V))
  (hinj:∀ f∈ F,Function.Injective f) (hhom:∀ f∈ F,Hom H (fun _=> N) f)
  (hb:∀ f∈ F,qA (f (center s (fun _=> N)))= b)
  (hsmall:∀ j:ℕ,0< j→ j≤ N+1→∀ c:Bool,
   (∑ p∈ WO.qX H.Adj qA D L η j c,
    qB H.Adj qA D L j p)≤ 
   ε*(∑ p∈ WH.qG H.Adj qA j c,
    qB H.Adj qA D L j p)):
  let A:=F.filter (qAR H qA D L η k b (fun _=> N))
  (∑ f∈ F \ A,qT H.Adj qA D L s (fun _=> N) f)≤ 
   (((s+s*s:ℕ):ℝ)*(((N+2:ℕ):ℝ)^2)*ε)*
    ∑ f∈ qd s (fun _=> N) qA b,qT H.Adj qA D L s (fun _=> N) f:=by
 classical
 let n:=fun _:Fin s=> N
 let A:=F.filter (qAR H qA D L η k b n)
 let I:=Fin s ⊕ (Fin s × Fin s)
 let Leg:=fun i:Fin s=> F.filter (fun f=> ¬ WD.qAH H.Adj qA D L η (N+1)
  (WD.qE H.Adj qA D L η (N+1)) (qW n f i))
 let Pair:=fun z:Fin s × Fin s=> if h:z.1 ≠ z.2 then
  F.filter (fun f=> ¬ WD.qAH H.Adj qA D L η 2
   (WD.qE H.Adj qA D L η 2) (qBP n f z.1 z.2)) else ∅
 let C:I→ xz5 (qH s n→ V):=Sum.elim Leg Pair
 let T:=∑ f∈ qd s n qA b,qT H.Adj qA D L s n f
 let qAY:=(((N+2:ℕ):ℝ)^2)*ε*T
 have hT:0≤ T:=xt4 (fun f hf=>
  Wr.qj H.Adj qA D L hD hL s n _ _)
 have hbudget:0≤ qAY:=xt5 (xt5 (sq_nonneg _) hε) hT
 have hC:∀ u:I,(∑ f∈ C u,qT H.Adj qA D L s n f)≤ qAY:=by
  intro u
  cases u with
  | inl i=> exact qKW H qA hc hd D L hD hL η N b ε hε F hinj hhom hb hsmall i
  | inr z=>
   change (∑ f∈ Pair z,qT H.Adj qA D L s n f)≤ qAY
   dsimp only [Pair]
   split_ifs with hij
   ·
    have hh:=qJw H qA hc hd D L hD hL η N hN heven hs b ε hε F hinj hhom hb hsmall z.1 z.2 hij
    have hN3:(3:ℝ)≤ ((N+2:ℕ):ℝ):=by exact_mod_cast (show 3≤ N+2 by omega)
    have hpow:(9:ℝ)≤ (((N+2:ℕ):ℝ)^2):=by nlinarith only [hN3]
    exact hh.trans (by
     have h:=xt2 hpow (xt5 hε hT)
     simpa only [qAY,mul_assoc] using h)
   ·
    simpa only [sum_empty] using hbudget
 have hcover:∀ f∈ F \ A,∃ u:I,f∈ C u:=by
  intro f hf
  have hfF:=(mem_sdiff.mp hf).1
  have hfnot:¬ qAR H qA D L η k b n f:=by
   intro ha
   exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hfF,ha⟩)
  by_cases hlegs:∀ i,WD.qAH H.Adj qA D L η (N+1)
    (WD.qE H.Adj qA D L η (N+1)) (qW n f i)
  ·
   by_cases hpairs:∀ i j,i ≠ j→ WD.qAH H.Adj qA D L η 2
     (WD.qE H.Adj qA D L η 2) (qBP n f i j)
   ·
    exact False.elim (hfnot (V9.qKk H qA D L η k b n f
     (hinj f hfF) (hhom f hfF) (hb f hfF) hlegs hpairs))
   ·
    push_neg at hpairs
    obtain ⟨i,j,hij,hbad⟩:=hpairs
    refine ⟨Sum.inr (i,j),?_⟩
    change f∈ Pair (i,j)
    dsimp only [Pair]
    rw [dif_pos hij]
    exact mem_filter.mpr ⟨hfF,hbad⟩
  ·
   push_neg at hlegs
   obtain ⟨i,hbad⟩:=hlegs
   exact ⟨Sum.inl i,mem_filter.mpr ⟨hfF,hbad⟩⟩
 have hh:=Wn.qDk (qT H.Adj qA D L s n)
  (fun f=> Wr.qj H.Adj qA D L hD hL s n _ _)
  (F \ A) C qAY hC hcover
 simpa only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,qAY,mul_assoc] using hh
end Vd
namespace Ve
open Finset W8 Ws V7 V8
variable {s:ℕ} {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBZ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!(qA x))
  (hd:∀ x,0< degree H.Adj x) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hdpos:0< d) (hmin:∀ x,d≤ (degree H.Adj x:ℝ))
  (η k N:ℕ) (hN:0< N) (heven:(N+1)%2=0) (hs:2≤ s)
  (hlarge:2*((s*(N+1):ℕ):ℝ)^2≤ d)
  (b:Bool) (ε:ℝ) (hε:0≤ ε)
  (herror:(((s+s*s:ℕ):ℝ)*(((N+2:ℕ):ℝ)^2)+(((N+1)^s:ℕ):ℝ))*ε≤ 1/4)
  (hpathsmall:∀ j:ℕ,0< j→ j≤ N+1→∀ c:Bool,
   (∑ p∈ WO.qX H.Adj qA D L η j c,
    qB H.Adj qA D L j p)≤ 
   ε*(∑ p∈ WH.qG H.Adj qA j c,
    qB H.Adj qA D L j p))
  (hspidersmall:∀ m:Fin s→ ℕ,(∀ i,m i≤ N)→
   (∑ p∈ qg H qA D L η k b m,qT H.Adj qA D L s m p)≤ 
    ε*(∑ p∈ qd s m qA b,qT H.Adj qA D L s m p)):
  let F:=Vc.qAp H s N qA b
  let A:=F.filter (qAR H qA D L η k b (fun _=> N))
  let Lgt:=A.filter (fun f=> qAH H qA D L η (fun _=> N)
   (qE H qA D L η k b (fun _=> N)) f)
  (∑ f∈ qd s (fun _=> N) qA b,qT H.Adj qA D L s (fun _=> N) f)/4≤ 
   ∑ f∈ Lgt,qT H.Adj qA D L s (fun _=> N) f:=by
 classical
 let n:=fun _:Fin s=> N
 let w:=qT H.Adj qA D L s n
 let T:=∑ f∈ qd s n qA b,w f
 let F:=Vc.qAp H s N qA b
 let A:=F.filter (qAR H qA D L η k b n)
 let Lgt:=A.filter (fun f=> qAH H qA D L η n (qE H qA D L η k b n) f)
 have hinj:∀ f∈ F,Function.Injective f:=fun f hf=> (mem_filter.mp (mem_filter.mp hf).1).2
 have hhom:∀ f∈ F,Hom H n f:=fun f hf=> (mem_filter.mp hf).2
 have hb:∀ f∈ F,qA (f (center s n))= b:=
  fun f hf=> (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).2
 have hT:0≤ T:=xt4 (fun f hf=>
  Wr.qj H.Adj qA D L hD hL s n _ _)
 have hbadA:=Vd.qHg H qA hc hd D L hD hL η k N hN heven hs b
  ε hε F hinj hhom hb hpathsmall
 have hbadL:=Vb.qBc H qA hc hd D L hD hL η k N (by omega) b ε hε
  A (fun f hf=> (mem_filter.mp hf).2) hspidersmall
 have hhalf:=V6.qCm H.Adj qA hc hd D L hD hL
  d hdpos hmin s N (by omega) b hlarge
 have hTformula:T=(qI D L b)^(s-1)*(qN D L (N+1) b)^s*
   ∑ x∈ univ.filter (fun x=> qA x= b),(degree H.Adj x:ℝ):=by
  change (∑ f∈ qd s n qA b,qT H.Adj qA D L s n f)=_
  rw [qAy H.Adj qA hc hd D L s (by omega) n b]
  simp only [n,prod_const,card_univ,Fintype.card_fin]
 rw [← hTformula,← Vc.qFM H qA hd D L hD hL N b] at hhalf
 have hsumF:(∑ f∈ F \ A,w f)+(∑ f∈ A,w f)=∑ f∈ F,w f:=
  sum_sdiff (filter_subset _ _)
 have hsumA:(∑ f∈ A \ Lgt,w f)+(∑ f∈ Lgt,w f)=∑ f∈ A,w f:=
  sum_sdiff (filter_subset _ _)
 have htotal:(((s+s*s:ℕ):ℝ)*(((N+2:ℕ):ℝ)^2)*ε)*T+
   ((((N+1)^s:ℕ):ℝ)*ε)*T≤ T/4:=by
  calc
   _=((((s+s*s:ℕ):ℝ)*(((N+2:ℕ):ℝ)^2)+
    (((N+1)^s:ℕ):ℝ))*ε)*T:=by ring
   _≤ (1/4:ℝ)*T:=xt2 herror hT
   _= T/4:=by ring
 change (∑ f∈ F \ A,w f)≤ (((s+s*s:ℕ):ℝ)*(((N+2:ℕ):ℝ)^2)*ε)*T at hbadA
 change (∑ f∈ A \ Lgt,w f)≤ ((((N+1)^s:ℕ):ℝ)*ε)*T at hbadL
 change T/2≤ ∑ f∈ F,w f at hhalf
 change T/4≤ ∑ f∈ Lgt,w f
 linarith only [hbadA,hbadL,hhalf,hsumF,hsumA,htotal]
end Ve
namespace Vf
open Finset W8 Ws V7 V8
noncomputable abbrev qLQ (s:ℕ) (n:Fin s→ ℕ):
  Fintype.card (qH s n)=1+qF n:=by
 simp only [qH,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma,Fintype.card_fin,qF]
noncomputable abbrev qDf (s N:ℕ) (n:Fin s→ ℕ) (hn:∀ i,n i≤ N):
  Fintype.card (qH s n)≤ 1+s*(N+1):=by
 rw [qLQ]
 apply Nat.add_le_add_left
 calc
  qF n≤ ∑ _i:Fin s,(N+1):=sum_le_sum (fun i hi=> Nat.add_le_add_right (hn i) 1)
  _=_:=by simp [Nat.mul_comm]
noncomputable abbrev qKi (s N:ℕ) (n:Fin s→ ℕ) (hn:∀ i,n i≤ N):
  Fintype.card (xz5 (qH s n) × qH s n)≤ 
   2^(1+s*(N+1))*(1+s*(N+1)):=by
 simp only [Fintype.card_prod,Fintype.card_finset]
 exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (qDf s N n hn))
  (qDf s N n hn)
set_option maxHeartbeats 1800000 in
noncomputable abbrev qp (k s t:ℕ) (hk:0< k) (hs:2≤ s) (ε:ℝ) (hε:0< ε):
  ∃ η δ:ℕ,1< η∧0< δ∧2*((s*(2*k):ℕ):ℝ)^2≤ δ∧
   ∀ (V:Type) [xz4 V] [xz1 V] (H:xz6 V) [xz2 H.Adj],
   ∀ (qA:V→ Bool),(∀ x y,H.Adj x y→ qA y=!(qA x))→
   ∀ D L:ℝ,(δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))→
   ¬ WC.qL H (@WQ.qr s t) (2*k) 1→
   (∀ j:ℕ,0< j→ j≤ 2*k→∀ b:Bool,
    (∑ p∈ WO.qX H.Adj qA D L η j b,
     qB H.Adj qA D L j p)≤ 
    ε*(∑ p∈ WH.qG H.Adj qA j b,
     qB H.Adj qA D L j p))∧
   (∀ n:Fin s→ ℕ,(∀ i,n i≤ 2*k-1)→∀ b:Bool,
    (∑ p∈ qg H qA D L η k b n,qT H.Adj qA D L s n p)≤ 
     ε*(∑ p∈ qd s n qA b,qT H.Adj qA D L s n p)):=by
 classical
 let W:=1+s*(2*k)
 let B:=Fintype.card (Fin s ⊕ Fin t)+
  Fintype.card ((Fin s × Fin t) × Fin 1)*(2*k-1)+1
 let qEL:=t*(s*(2*k+1))+W+2*s+2*(k*s)+2
 let η:=qEL+B+4*k+30+2*W+3
 let q:ℝ:=2/ε
 have hq:0< q:=div_pos (by norm_num) hε
 have hη:1< η:=by dsimp only [η]; omega
 obtain ⟨δ₀,hδ₀,hlarge₀,hwalk₀,hbase₀,hbudget₀⟩:=
  Wv.qBJ k s t η (by omega) q hq
 let M:=2^W*W
 let C:ℝ:=2*(M:ℝ)*η/ε
 let I:ℝ:=2*((s*(2*k):ℕ):ℝ)^2
 have hC:0≤ C:=div_nonneg (by positivity) hε.le
 have hI:0≤ I:=by dsimp only [I]; positivity
 obtain ⟨δ,hδR⟩:=exists_nat_gt ((δ₀:ℝ)+1+C+I)
 have hδ0R:(0:ℝ)< δ₀:=by exact_mod_cast hδ₀
 have hδRpos:(0:ℝ)< δ:=by linarith
 have hδNat:0< δ:=by exact_mod_cast hδRpos
 have hδ0:(δ₀:ℝ)≤ δ:=by linarith
 have hδC:C≤ (δ:ℝ):=by linarith
 have hδI:I≤ (δ:ℝ):=by linarith
 refine ⟨η,δ,hη,hδNat,hδI,?_⟩
 intro V _ _ H _ qA hc D L hDδ hLδ hshade hfree
 have hD:0< D:=hδRpos.trans_le hDδ
 have hL:0< L:=hδRpos.trans_le hLδ
 have hδdeg:∀ v,δ≤ degree H.Adj v:=by
  intro v
  have hscale:(δ:ℝ)≤ qI D L (qA v):=by cases qA v<;> assumption
  exact_mod_cast hscale.trans (hshade v)
 have hd:∀ v,0< degree H.Adj v:=fun v=> hδNat.trans_le (hδdeg v)
 have hbudget:∀ N:ℕ,N≤ 2*k+1→
   2*(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*((η:ℝ)/δ)≤ 1/q:=by
  intro N hN
  have hfrac:(η:ℝ)/δ≤ η/δ₀:=div_le_div_of_nonneg_left (xt0 _) hδ0R hδ0
  exact (xt1 hfrac (by positivity)).trans (hbudget₀ N hN)
 have hpath:=Wu.qBG H qA hc k s t 1 δ η hk hδNat hδdeg
  D L hD hL hshade q hq (by change B+4*k+30≤ η; dsimp only [η]; omega)
  (by
   intro v
   exact hlarge₀.trans (hδ0.trans (by exact_mod_cast hδdeg v)))
  (by
   intro u hu huk v
   exact hbase₀ u hu huk D L (hδ0.trans hDδ) (hδ0.trans hLδ) (qA v)) hbudget hfree
 constructor
 ·
  intro j hj hjk b
  have hh:=hpath j hj hjk b
  have hcoef:2*(∑ p∈ WH.qG H.Adj qA j b,
    qB H.Adj qA D L j p)/q=
    ε*(∑ p∈ WH.qG H.Adj qA j b,
     qB H.Adj qA D L j p):=by
   dsimp only [q]
   field_simp [ne_of_gt hε]
   <;> ring
  rwa [hcoef] at hh
 ·
  intro n hn b
  have hnleg:∀ i,n i+1≤ 2*k:=by intro i; have hi:=hn i; omega
  have hvertex:Fintype.card (qH s n)≤ W:=by
   have hh:=qDf s (2*k-1) n hn
   have he:(2*k-1)+1=2*k:=by omega
   simpa only [he,W] using hh
  have hfreshLarge:2*Fintype.card (qH s n)< η:=by
   have hh:=Nat.mul_le_mul_left 2 hvertex
   dsimp only [η]
   omega
  have hrouteLarge:t*(s*(2*k+1))+Fintype.card (qH s n)+2*s+2*(k*s)+2< η:=by
   dsimp only [η,qEL]
   omega
  have hmass:=VW.qHu H qA hd D L hD hL hshade
   δ η k t hδNat hδdeg (by omega) hk hs b n hnleg hfreshLarge hrouteLarge hfree
  have hmask:(Fintype.card (xz5 (qH s n) × qH s n):ℝ)≤ M:=by
   have hh:=qKi s (2*k-1) n hn
   have he:(2*k-1)+1=2*k:=by omega
   simp only [he] at hh
   exact_mod_cast hh
  have hcoeff:2*((Fintype.card (xz5 (qH s n) × qH s n):ℝ)*((η:ℝ)/δ))≤ ε:=by
   have hsmall:2*(M:ℝ)*η≤ (δ:ℝ)*ε:=(div_le_iff₀ hε).mp hδC
   have hmax:2*(M:ℝ)*((η:ℝ)/δ)≤ ε:=by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hδRpos).mpr (by simpa only [mul_comm] using hsmall)
   have hcmp:=xt2 hmask (div_nonneg (xt0 η) hδRpos.le)
   nlinarith only [hcmp,hmax]
  have hhomNonneg:0≤ W0.mass (qT H.Adj qA D L s n)
    (VD.qG H qA b n):=
   W0.qBM (fun f=>
    Wr.qj H.Adj qA D L hD hL s n _ _) _
  have hhom:=VE.qDt H qA D L hD hL n b
  calc
   _≤ (2*((Fintype.card (xz5 (qH s n) × qH s n):ℝ)*((η:ℝ)/δ)))*
     W0.mass (qT H.Adj qA D L s n)
      (VD.qG H qA b n):=by
    simpa only [W0.mass,mul_assoc] using hmass
   _≤ ε*W0.mass (qT H.Adj qA D L s n)
     (VD.qG H qA b n):=
    xt2 hcoeff hhomNonneg
   _≤ _:=xt1 hhom hε.le
end Vf
namespace Vg
open Finset W8 Ws V7 V8
set_option maxHeartbeats 1800000 in
noncomputable abbrev qp (k s t:ℕ) (hk:0< k) (hs:2≤ s):
  ∃ η δ:ℕ,1< η∧0< δ∧
   ∀ (V:Type) [xz4 V] [xz1 V] (H:xz6 V) [xz2 H.Adj],
   ∀ (qA:V→ Bool),(∀ x y,H.Adj x y→ qA y=!(qA x))→
   ∀ D L:ℝ,(δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))→
   ¬ WC.qL H (@WQ.qr s t) (2*k) 1→
   ∀ (b:Bool) (X:xz5 V),(∀ v,qA v= b→ v∈ X)→
   (∑ f∈ qd s (fun _:Fin s=> 2*k-1) qA b,
    qT H.Adj qA D L s (fun _=> 2*k-1) f)≤ 
    4*(X.card:ℝ)^s*WD.qK η (qF (fun _:Fin s=> 2*k-1)):=by
 classical
 let N:=2*k-1
 let a:ℝ:=((s+s*s:ℕ):ℝ)*(((N+2:ℕ):ℝ)^2)
 let c:ℝ:=(((N+1)^s:ℕ):ℝ)
 let ε:ℝ:=1/(8*(a+c+1))
 have ha:0≤ a:=by dsimp only [a]; positivity
 have hc:0≤ c:=by dsimp only [c]; positivity
 have hden:0< 8*(a+c+1):=by linarith
 have hε:0< ε:=one_div_pos.mpr hden
 have herror:(a+c)*ε≤ 1/4:=by
  dsimp only [ε]
  rw [mul_one_div]
  apply (div_le_iff₀ hden).mpr
  linarith
 obtain ⟨η,δ,hη,hδ,hlarge,hsmall⟩:=Vf.qp k s t hk hs ε hε
 refine ⟨η,δ,hη,hδ,?_⟩
 intro V _ _ H _ qA hcolor D L hDδ hLδ hshade hfree b X hX
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hmin:∀ v,(δ:ℝ)≤ (degree H.Adj v:ℝ):=by
  intro v
  have hh:(δ:ℝ)≤ qI D L (qA v):=by cases qA v<;> assumption
  exact hh.trans (hshade v)
 have hd:∀ v,0< degree H.Adj v:=by intro v; exact_mod_cast hδR.trans_le (hmin v)
 have hlen:N+1=2*k:=by dsimp only [N]; omega
 have hN:0< N:=by dsimp only [N]; omega
 have heven:(N+1)%2=0:=by rw [hlen]; omega
 obtain ⟨hpath,hspider⟩:=hsmall V H qA hcolor D L hDδ hLδ hshade hfree
 let n:=fun _:Fin s=> N
 let F:=Vc.qAp H s N qA b
 let A:=F.filter (qAR H qA D L η k b n)
 let Lgt:=A.filter (fun f=> qAH H qA D L η n (qE H qA D L η k b n) f)
 have hquarter:=Ve.qBZ H qA hcolor hd D L hD hL
  δ hδR hmin η k N hN heven hs (by simpa only [hlen] using hlarge) b ε hε.le herror
  (fun j hj hjN c=> hpath j hj (by omega) c) (fun m hm=> hspider m hm b)
 have hupper:=Va.qJK H qA D L hD hL η k b n Lgt
  (fun f hf=> (mem_filter.mp hf).2) X (by
   intro f hf i
   have hfA:=(mem_filter.mp hf).1
   have hfF:=(mem_filter.mp hfA).1
   have hfHom:Hom H n f:=(mem_filter.mp hfF).2
   have hfcolor:qA (f (center s n))= b:=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hfF).1).1).2
   have hh:=WZ.qAO H.Adj qA hcolor (N+1)
    (VB.qW n f i) (qAn H n f hfHom i)
   rw [VB.qBL,VB.qCJ,hfcolor,hlen,
    WZ.qBI] at hh
   exact hX _ hh)
 change _≤ ∑ f∈ Lgt,qT H.Adj qA D L s n f at hquarter
 change _≤ 4*(X.card:ℝ)^s*WD.qK η (qF n)
 linarith only [hquarter,hupper]
end Vg
namespace Vh
open Finset W8
noncomputable abbrev qp (k s t:ℕ) (hk:0< k) (hs:2≤ s):
  ∃ η δ:ℕ,1< η∧0< δ∧
   ∀ (M N:Type) [xz4 M] [xz4 N] [xz1 M] [xz1 N],
   ∀ (R:M→ N→ Prop) [xz2 R],∀ D L:ℝ,
   (δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ x,D≤ W9.qo R univ x)→
   (∀ y,L≤ W9.qo (fun y x=> R x y) univ y)→
   ¬ WC.qL (WA.qn R) (@WQ.qr s t) (2*k) 1→
   W9.qF R univ univ*D^(k*s-1)*L^(k*s)≤ 
    4*(Fintype.card M:ℝ)^s*WD.qK η (2*k*s):=by
 classical
 obtain ⟨η,δ,hη,hδ,hmain⟩:=Vg.qp k s t hk hs
 refine ⟨η,δ,hη,hδ,?_⟩
 intro M N _ _ _ _ R _ D L hDδ hLδ hrow hcol hfree
 let X:xz5 (M ⊕ N):=(univ:xz5 M).image Sum.inl
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hscale (v:M ⊕ N):qI D L (WA.qA v)≤ 
   (degree (WA.qm R) v:ℝ):=by
  cases v with
  | inl x=> simpa only [WA.qA,qI,if_true,WA.qCb] using hrow x
  | inr y=> simpa only [WA.qA,qI,Bool.false_eq_true,if_false,WA.qDV] using hcol y
 have hd:∀ v,0< degree (WA.qm R) v:=by
  intro v
  exact_mod_cast (qf D L hD hL (WA.qA v)).trans_le (hscale v)
 have hbound:=hmain (M ⊕ N) (WA.qn R) WA.qA (WA.qCH R)
  D L hDδ hLδ hscale hfree true X (fun v hv=> Wz.qEZ v hv)
 change (∑ f∈ Ws.qd s (fun _=> 2*k-1) WA.qA true,
  Ws.qT (WA.qm R) WA.qA D L s
   (fun _=> 2*k-1) f)≤ 
  4*(X.card:ℝ)^s*WD.qK η
   (V7.qF (fun _:Fin s=> 2*k-1)) at hbound
 rw [Wt.qAy (WA.qm R) WA.qA
  (WA.qCH R) hd D L (ne_of_gt hD) (ne_of_gt hL) k s hk (by omega),
  Wz.qCA] at hbound
 have hX:X.card= Fintype.card M:=by
  dsimp only [X]
  rw [card_image_of_injective _ Sum.inl_injective,card_univ]
 have hleg:(2*k-1)+1=2*k:=by omega
 have hedge:V7.qF (fun _:Fin s=> 2*k-1)=2*k*s:=by
  simp only [V7.qF,hleg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_comm s (2*k)
 rwa [hX,hedge] at hbound
end Vh
namespace V0
noncomputable abbrev qGk (E E₀ m n T:ℝ) (hE:0≤ E) (hm:0< m) (hn:0< n)
  (hT:0≤ T) (k s:ℕ) (hk:0< k) (hcore:E / 2≤ E₀)
  (hcount:E₀*(E / (4*m))^(k - 1)*(E / (4*n))^k≤ 4*m^s*T):
  E^(2*k)≤ (8*(4:ℝ)^(2*k)*T)*m^(k+s - 1)*n^k:=by
 have hD:0≤ E / (4*m):=div_nonneg hE (by positivity)
 have hL:0≤ E / (4*n):=div_nonneg hE (by positivity)
 have hlower:(E / 2)*(E / (4*m))^(k - 1)*(E / (4*n))^k≤ 4*m^s*T:=
  (xt2 (xt2 hcore (pow_nonneg hD _))
   (pow_nonneg hL _)).trans hcount
 have hP:0≤ (4*m)^(k - 1)*(4*n)^k:=by positivity
 have hmul:=xt2 hlower hP
 rw [qDb E m n (ne_of_gt hm) (ne_of_gt hn) k hk] at hmul
 have hdenom:=qDl m n hm.le hn.le k
 have hright:=xt1 hdenom (by positivity:0≤ 4*m^s*T)
 have hboth:=hmul.trans hright
 have hpow:m^s*m^(k - 1)= m^(k+s - 1):=by
  rw [← pow_add]
  congr 1
  omega
 have hh:=xt1 hboth (by norm_num:(0:ℝ)≤ 2)
 have hl:2*(E^(2*k) / 2)= E^(2*k):=by ring
 have hr:2*(4*m^s*T*((4:ℝ)^(2*k)*m^(k - 1)*n^k))=
   (8*(4:ℝ)^(2*k)*T)*m^(k+s - 1)*n^k:=by
  rw [← hpow]
  ring
 rw [hl,hr] at hh
 exact hh
end V0
namespace Vi
open Finset W8 WD
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAq (k s t:ℕ) (hk:0< k) (hs:2≤ s):
  ∃ C:ℝ,0< C∧∀ m n:ℕ,0< m→ m≤ n→
   ∀ (R:Fin m→ Fin n→ Prop) [xz2 R],
   ¬ WC.qL (WA.qn R) (@WQ.qr s t) (2*k) 1→
   W9.qF R univ univ≤ 
    C*((m:ℝ)^((1 / 2:ℝ)+1 / (2*(k:ℝ)) - 1 / (2*(k:ℝ)*(s:ℝ)))*(n:ℝ)^(1 / 2:ℝ)+n):=by
 classical
 obtain ⟨η,δ,hη,hδ,hcorecount⟩:=Vh.qp k s t hk hs
 let T:ℝ:=qK η (2*k*s)
 let K:ℝ:=8*(4:ℝ)^(2*k*s)*T
 let C:ℝ:=4*(δ:ℝ)+K+1
 have hT:0≤ T:=WN.qh η (2*k*s)
 have hK:0≤ K:=by dsimp only [K]; positivity
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hC:0< C:=by dsimp only [C]; linarith
 have hC1:1≤ C:=by dsimp only [C]; linarith
 have hCδ:4*(δ:ℝ)≤ C:=by dsimp only [C]; linarith
 have hKC:K≤ C:=by dsimp only [C]; linarith
 refine ⟨C,hC,?_⟩
 intro m n hm hmn R _ hfree
 have hnp:0< n:=hm.trans_le hmn
 have hmR:(0:ℝ)< m:=by exact_mod_cast hm
 have hnR:(0:ℝ)< n:=by exact_mod_cast hnp
 have hmnR:(m:ℝ)≤ n:=by exact_mod_cast hmn
 let E:=W9.qF R univ univ
 let base:=(m:ℝ)^((1 / 2:ℝ)+1 / (2*(k:ℝ)) - 1 / (2*(k:ℝ)*(s:ℝ)))*(n:ℝ)^(1 / 2:ℝ)
 have hE:0≤ E:=W9.qBl R univ univ
 have hbase:0≤ base:=xt5 (Real.rpow_nonneg hmR.le _) (Real.rpow_nonneg hnR.le _)
 change E≤ C*(base+n)
 by_cases hlow:E≤ 4*(δ:ℝ)*n
 ·
  calc
   E≤ 4*(δ:ℝ)*n:=hlow
   _≤ C*n:=xt2 hCδ hnR.le
   _≤ C*(base+n):=xt1 (by linarith) hC.le
 ·
  have hlarge:4*(δ:ℝ)*n< E:=lt_of_not_ge hlow
  let D:=E / (4*m)
  let L:=E / (4*n)
  have hDδ:(δ:ℝ)≤ D:=by
   dsimp only [D]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*m)).mpr
   have hh:=xt1 hmnR (by positivity:0≤ 4*(δ:ℝ))
   nlinarith only [hh,hlarge]
  have hLδ:(δ:ℝ)≤ L:=by
   dsimp only [L]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*n)).mpr
   nlinarith only [hlarge]
  obtain ⟨A,B,hcore,hrow,hcol⟩:=W9.qAs R
   (by simpa only [Fintype.card_fin] using hm) (by simpa only [Fintype.card_fin] using hnp)
  let R₀:=WA.qAN R A B
  have hrow₀:∀ x:A,D≤ W9.qo R₀ univ x:=by
   intro x
   dsimp only [R₀]
   rw [WA.qDU]
   simpa only [D,E,Fintype.card_fin] using hrow x x.property
  have hcol₀:∀ y:B,L≤ W9.qo (fun y x=> R₀ x y) univ y:=by
   intro y
   dsimp only [R₀]
   rw [WA.qGz]
   simpa only [L,E,Fintype.card_fin] using hcol y y.property
  have hfree₀:=V1.qFj R A B (@WQ.qr s t) (2*k) 1 hfree
  have hcount:=hcorecount A B R₀ D L hDδ hLδ hrow₀ hcol₀ hfree₀
  dsimp only [R₀] at hcount
  rw [WA.qEU] at hcount
  simp only [Fintype.card_coe] at hcount
  have hAN:A.card≤ m:=by simpa only [Fintype.card_fin] using card_le_univ A
  have hAR:(A.card:ℝ)≤ m:=by exact_mod_cast hAN
  have hAsq:(A.card:ℝ)^s≤ (m:ℝ)^s:=
   pow_le_pow_left₀ (xt0 _) hAR s
  have hcount':W9.qF R A B*D^(k*s - 1)*L^(k*s)≤ 4*(m:ℝ)^s*T:=
   hcount.trans (xt2
    (xt1 hAsq (by norm_num:(0:ℝ)≤ 4)) hT)
  have hpower:=V0.qGk E (W9.qF R A B) m n T
   hE hmR hnR hT (k*s) s (Nat.mul_pos hk (by omega)) hcore hcount'
  have hexp:2*(k*s)=2*k*s:=(Nat.mul_assoc 2 k s).symm
  rw [hexp] at hpower
  have hExpPos:0< 2*k*s:=Nat.mul_pos (Nat.mul_pos (by decide) hk) (by omega)
  have hCpow:C≤ C^(2*k*s):=by
   have hh:=pow_le_pow_right₀ hC1 (Nat.succ_le_iff.mpr hExpPos)
   simpa only [pow_one] using hh
  have hEbound:E≤ C*base:=by
   apply le_of_pow_le_pow_left₀ (ne_of_gt hExpPos) (xt5 hC.le hbase)
   calc
    E^(2*k*s)≤ K*(m:ℝ)^(k*s+s - 1)*(n:ℝ)^(k*s):=hpower
    _≤ C^(2*k*s)*(m:ℝ)^(k*s+s - 1)*(n:ℝ)^(k*s):=
     xt2 (xt2 (hKC.trans hCpow)
      (pow_nonneg hmR.le _)) (pow_nonneg hnR.le _)
    _=(C*base)^(2*k*s):=by
     dsimp only [base]
     rw [mul_pow,Wq.qGl m n hmR.le hnR.le k s hk (by omega)]
     ring
  exact hEbound.trans (xt1 (by linarith only [hnR]) hC.le)
noncomputable abbrev qMI (k s t:ℕ) (hk:0< k) (hs:2≤ s):
  V2.qCj (@WQ.qr s t) (2*k) 1 ((1 / 2:ℝ)+1 / (2*(k:ℝ)) - 1 / (2*(k:ℝ)*(s:ℝ))):=by
 obtain ⟨C,hC,hcount⟩:=qAq k s t hk hs
 refine ⟨C,hC,?_⟩
 intro m n hm hmn H _ hM hN hfree
 let R:=fun x:Fin m=> fun y:Fin n=> H.Adj (Sum.inl x) (Sum.inr y)
 have hgraph:WA.qn R= H:=WA.qBR H hM hN
 have hfree':¬ WC.qL (WA.qn R)
   (@WQ.qr s t) (2*k) 1:=by rw [hgraph]; exact hfree
 have hh:=hcount m n hm hmn R hfree'
 have he:=WA.qER R
 let e:WA.qn R ≃g H:=
  {toEquiv:=Equiv.refl _
   map_rel_iff':=by
    intro x y
    change H.Adj x y↔(WA.qn R).Adj x y
    rw [hgraph]}
 have hcard:=SimpleGraph.Iso.card_edgeFinset_eq e
 calc
  (H.edgeFinset.card:ℝ)=((WA.qn R).edgeFinset.card:ℝ):=by
   exact_mod_cast hcard.symm
  _= W9.qF R univ univ:=he
  _≤ _:=hh
end Vi
namespace Vj
open Finset W8
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAq (k t:ℕ) (hk:0< k) (ht:0< t):
  ∃ C:ℝ,0< C∧∀ m n:ℕ,0< m→ m≤ n→
   ∀ (R:Fin m→ Fin n→ Prop) [xz2 R],
   ¬ WC.qL (WA.qn R)
    (@WQ.qr 1 t) (2*k) 1→
   W9.qF R univ univ≤ C*n:=by
 classical
 let δ:ℕ:=1+2*(t*(2*k))^2
 let C:ℝ:=4*(δ:ℝ)
 have hδ:0< δ:=by dsimp only [δ]; omega
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hC:0< C:=by dsimp only [C]; positivity
 refine ⟨C,hC,?_⟩
 intro m n hm hmn R _ hfree
 have hnp:0< n:=hm.trans_le hmn
 have hmR:(0:ℝ)< m:=by exact_mod_cast hm
 have hnR:(0:ℝ)< n:=by exact_mod_cast hnp
 have hmnR:(m:ℝ)≤ n:=by exact_mod_cast hmn
 let E:=W9.qF R univ univ
 by_cases hlow:E≤ 4*(δ:ℝ)*n
 ·
  exact hlow
 ·
  have hlarge:4*(δ:ℝ)*n< E:=lt_of_not_ge hlow
  let D:=E / (4*m)
  let L:=E / (4*n)
  have hDδ:(δ:ℝ)≤ D:=by
   dsimp only [D]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*m)).mpr
   have hh:=xt1 hmnR (by positivity:0≤ 4*(δ:ℝ))
   nlinarith only [hh,hlarge]
  have hLδ:(δ:ℝ)≤ L:=by
   dsimp only [L]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*n)).mpr
   nlinarith only [hlarge]
  obtain ⟨A,B,hcore,hrow,hcol⟩:=W9.qAs R
   (by simpa only [Fintype.card_fin] using hm) (by simpa only [Fintype.card_fin] using hnp)
  let R₀:=WA.qAN R A B
  have hrow₀:∀ x:A,D≤ W9.qo R₀ univ x:=by
   intro x
   dsimp only [R₀]
   rw [WA.qDU]
   simpa only [D,E,Fintype.card_fin] using hrow x x.property
  have hcol₀:∀ y:B,L≤ W9.qo (fun y x=> R₀ x y) univ y:=by
   intro y
   dsimp only [R₀]
   rw [WA.qGz]
   simpa only [L,E,Fintype.card_fin] using hcol y y.property
  have hfree₀:=V1.qFj R A B (@WQ.qr 1 t) (2*k) 1 hfree
  have hD:0< D:=hδR.trans_le hDδ
  have hL:0< L:=hδR.trans_le hLδ
  have hmin (v:A ⊕ B):(δ:ℝ)≤ (degree (WA.qm R₀) v:ℝ):=by
   cases v with
   | inl x=> rw [WA.qCb]; exact hDδ.trans (hrow₀ x)
   | inr y=> rw [WA.qDV]; exact hLδ.trans (hcol₀ y)
  have hd:∀ v,0< degree (WA.qm R₀) v:=by
   intro v
   exact_mod_cast hδR.trans_le (hmin v)
  have hleg:(2*k-1)+1=2*k:=by omega
  have hsize:2*((t*((2*k-1)+1):ℕ):ℝ)^2≤ (δ:ℝ):=by
   rw [hleg]
   have hh:2*(t*(2*k))^2≤ δ:=by dsimp only [δ]; omega
   exact_mod_cast hh
  have hE:0< E:=(by positivity:(0:ℝ)< 4*(δ:ℝ)*n).trans hlarge
  have hEc:0< ∑ v∈ univ.filter (fun v:A ⊕ B=> WA.qA v= true),
    (degree (WA.qm R₀) v:ℝ):=by
   rw [Wz.qCA]
   dsimp only [R₀]
   rw [WA.qEU]
   linarith only [hcore,hE]
  have htree:=VP.qFJ (WA.qn R₀) WA.qA
   (WA.qCH R₀) hd D L hD hL δ hδR hmin t (2*k-1) ht true hsize hEc
  rw [hleg] at htree
  exact False.elim (hfree₀ htree)
noncomputable abbrev qKV (k t:ℕ) (hk:0< k) (ht:0< t) (a:ℝ):
  V2.qCj (@WQ.qr 1 t) (2*k) 1 a:=by
 obtain ⟨C,hC,hcount⟩:=qAq k t hk ht
 refine ⟨C,hC,?_⟩
 intro m n hm hmn H _ hM hN hfree
 let R:=fun x:Fin m=> fun y:Fin n=> H.Adj (Sum.inl x) (Sum.inr y)
 have hgraph:WA.qn R= H:=WA.qBR H hM hN
 have hfree':¬ WC.qL (WA.qn R)
   (@WQ.qr 1 t) (2*k) 1:=by rw [hgraph]; exact hfree
 have hh:=hcount m n hm hmn R hfree'
 have he:=WA.qER R
 let e:WA.qn R ≃g H:=
  {toEquiv:=Equiv.refl _
   map_rel_iff':=by
    intro x y
    change H.Adj x y↔(WA.qn R).Adj x y
    rw [hgraph]}
 have hcard:=SimpleGraph.Iso.card_edgeFinset_eq e
 calc
  (H.edgeFinset.card:ℝ)=((WA.qn R).edgeFinset.card:ℝ):=by
   exact_mod_cast hcard.symm
  _= W9.qF R univ univ:=he
  _≤ C*n:=hh
  _≤ _:=xt1
   (le_add_of_nonneg_left (xt5 (Real.rpow_nonneg (xt0 m) _)
    (Real.rpow_nonneg (xt0 n) _))) hC.le
end Vj
namespace Vi
noncomputable abbrev qIu (k s t:ℕ) (hk:0< k) (hs:0< s) (ht:0< t):
  V2.qCj (@WQ.qr s t) (2*k) 1
   ((1/2:ℝ)+1/(2*(k:ℝ))-1/(2*(k:ℝ)*(s:ℝ))):=by
 by_cases h1:s=1
 ·
  subst s
  exact Vj.qKV k t hk ht _
 ·
  exact qMI k s t hk (by omega)
end Vi
namespace Vk
open Finset WP
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qHL (P:List V) (hP:P.Nodup) (z:V) (hz:P.getLast?= some z):
  z ∉ P.dropLast:=by
 have hm:z∈ P.getLast?:=by simp only [hz,Option.mem_some_iff]
 have he:=List.dropLast_append_getLast? z hm
 have hh:(P.dropLast++[z]).Nodup:=by rw [he]; exact hP
 exact fun hz=> List.disjoint_left.mp (List.nodup_append'.mp hh).2.2 hz (by simp)
set_option maxHeartbeats 1800000 in
noncomputable abbrev qLG (H:xz6 V) (A:xz5 V) (B:ℕ)
  (hA:B+2< A.card)
  (hlink:∀ x∈ A,∀ y∈ A,x ≠ y→ qAS H.Adj 2 B x y):
  ∀ t:ℕ,0< t→∀ h:ℕ,h+2*t≤ B→
   ∀ x∈ A,∀ y∈ A,x ≠ y→ qAS H.Adj (2*t) h x y:=by
 classical
 intro t
 induction t with
 | zero=> intro ht; omega
 | succ t ih=>
  intro ht h hh x hx y hy hxy
  by_cases ht0:t=0
  ·
   subst t
   simpa only [Nat.zero_add,Nat.mul_one] using
    Wf.qIS H.Adj 2 h B (by omega) x y (hlink x hx y hy hxy)
  ·
   have htpos:0< t:=by omega
   refine ⟨hxy,?_⟩
   intro S hS hxS hyS
   let W:=insert x (insert y S)
   have hW:W.card≤ S.card+2:=by
    have hx:=card_insert_le x (insert y S)
    have hy:=card_insert_le y S
    dsimp only [W]
    omega
   have hWA:W.card< A.card:=by omega
   obtain ⟨z,hzA,hzW⟩:=exists_mem_notMem_of_card_lt_card hWA
   have hzS:z ∉ S:=fun hz=> hzW (mem_insert_of_mem (mem_insert_of_mem hz))
   have hzx:z ≠ x:=fun he=> hzW (he.symm ▸ mem_insert_self x (insert y S))
   have hzy:z ≠ y:=fun he=> hzW (he.symm ▸ mem_insert_of_mem (mem_insert_self y S))
   have hlong:=ih htpos (h+1) (by omega) x hx z hzA (Ne.symm hzx)
   obtain ⟨P,hPnd,hPchain,hPhead,hPlast,hPlen,hPavoid⟩:=hlong.2 (insert y S)
    (by have hc:=card_insert_le y S; omega) (by simp [hxS,hxy]) (by simp [hzS,hzy])
   let U:=S ∪ P.dropLast.toFinset
   have hU:U.card< B:=by
    have h1:=card_union_le S P.dropLast.toFinset
    have h2:=List.toFinset_card_le P.dropLast
    have h3:P.dropLast.length≤ P.length:=by simp only [List.length_dropLast]; omega
    dsimp only [U]
    omega
   have hzU:z ∉ U:=by
    intro hz
    rcases mem_union.mp hz with hz | hz
    ·
     exact hzS hz
    ·
     exact qHL P hPnd z hPlast (List.mem_toFinset.mp hz)
   have hyU:y ∉ U:=by
    intro hy
    rcases mem_union.mp hy with hy | hy
    ·
     exact hyS hy
    ·
     exact hPavoid y ((List.dropLast_sublist _).subset (List.mem_toFinset.mp hy))
      (mem_insert_self _ _)
   obtain ⟨Q,hQnd,hQchain,hQhead,hQlast,hQlen,hQavoid⟩:=
    (hlink z hzA y hy hzy).2 U hU hzU hyU
   refine ⟨P.dropLast++Q,?_,?_,?_,?_,?_,?_⟩
   ·
    apply WM.qEb P Q hPnd hQnd
    intro v hv hvQ
    exact hQavoid v hvQ (mem_union_right S (List.mem_toFinset.mpr hv))
   ·
    exact WM.qBm H.Adj P Q z hPchain hQchain hPlast hQhead
   ·
    exact WM.qFk P Q x (by omega) hPhead
   ·
    exact WM.qFl P Q y hQlast
   ·
    simp only [List.length_append,List.length_dropLast,hPlen,hQlen]
    omega
   ·
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    ·
     exact fun hs=> hPavoid v ((List.dropLast_sublist _).subset hv) (mem_insert_of_mem hs)
    ·
     exact fun hs=> hQavoid v hv (mem_union_left _ hs)
noncomputable abbrev qFS (H:xz6 V) (p k r:ℕ) (hk:0< k)
  (hfree:¬ WC.qL H (@Wf.qz p) (2*k) r)
  (B:ℕ) (hB:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*k-1)+1+2*k≤ B)
  (A:xz5 V) (hA:B+p+3≤ A.card)
  (hlink:∀ x∈ A,∀ y∈ A,x ≠ y→ qAS H.Adj 2 B x y):False:=by
 classical
 have hlarge:B+2< A.card:=by omega
 obtain ⟨qZ,hbranch⟩:=WQ.qBQ A p (by omega)
 have hlen:(2*k-1)+1=2*k:=by omega
 apply hfree
 rw [← hlen]
 apply Wf.qBa H p (2*k-1) r qZ
 intro i j hij
 have he:=qLG H A B hlarge hlink k hk
  (p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*k-1)+1) hB
  (qZ i) (hbranch i) (qZ j) (hbranch j) (fun h=> hij (qZ.injective h))
 simpa only [hlen] using he
end Vk
namespace Vl
open Finset W8 WD WH
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qHv (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η B:ℕ) (hη:6< η) (hB:B≤ η) (p:Fin 3→ V)
  (hp:p∈ qg H.Adj qA D L η 2):
  WP.qAS H.Adj 2 B (p 0) (p (Fin.last 2)):=by
 classical
 let F:=qg H.Adj qA D L η 2
 have hgood:F⊆ qE H.Adj qA D L η 2:=fun q hq=> (mem_filter.mp hq).1
 have hfresh:=WO.qBY H.Adj qA hd D L hD hL hmin
  η 0 (by omega) F F hgood (subset_refl _) (fun q hq=> qBU H.Adj qA D L η 2 q hq)
  (by
   intro q hq
   have hh:0≤ qS H.Adj qA D L 2 F q:=xt4 (fun g hg=>
    qP H.Adj qA D L hD hL 2 (g 0) (Fin.tail g))
   linarith only [hh])
 have hpinj:=((qa H.Adj qA D L η 2 p).mp (hgood hp)).1
 refine ⟨?_,?_⟩
 ·
  intro he
  have hh:=congrArg Fin.val (hpinj he)
  simp only [Fin.val_zero,Fin.val_last] at hh
  omega
 ·
  intro S hS hxS hyS
  obtain ⟨g,hg,hagree,havoid⟩:=hfresh p hp S (hS.trans_le hB)
  have hggood:=(qa H.Adj qA D L η 2 g).mp (hgood hg)
  refine ⟨List.ofFn g,List.nodup_ofFn.mpr hggood.1,hggood.2.1,?_,?_,by simp,?_⟩
  ·
   rw [List.ofFn_succ]
   simpa only [List.head?_cons,Option.some.injEq] using hagree 0 (by simp [qV])
  ·
   rw [List.ofFn_succ_last]
   simpa only [List.getLast?_concat,Option.some.injEq] using hagree (Fin.last 2) (by simp [qV])
  ·
   intro v hv
   obtain ⟨i,hiv⟩:=List.mem_ofFn.mp hv
   rw [← hiv]
   by_cases hi:i∈ qV 0
   ·
    rw [hagree i hi]
    have hcases:i=0∨ i= Fin.last 2:=by simpa only [qV,mem_insert,mem_singleton] using hi
    rcases hcases with hcases | hcases
    ·
     simpa only [hcases] using hxS
    ·
     simpa only [hcases] using hyS
   ·
    exact havoid i hi
noncomputable abbrev qFy (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ x,0< degree H.Adj x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ x,qI D L (qA x)≤ (degree H.Adj x:ℝ))
  (η B:ℕ) (hη:6< η) (hB:B≤ η) (p:Fin 3→ V)
  (hinj:Function.Injective p) (hchain:(List.ofFn p).IsChain H.Adj)
  (hnot:¬ WP.qAS H.Adj 2 B (p 0) (p (Fin.last 2))):
  qAH H.Adj qA D L η 2 (qE H.Adj qA D L η 2) p:=by
 classical
 by_contra hbad
 obtain ⟨ℓ,a,ha,hℓ,hh⟩:=qBX H.Adj qA D L η 2 p hinj hchain (by omega) hbad
 have hcase:ℓ=1∨ ℓ=2:=by omega
 rcases hcase with hcase | hcase
 ·
  subst ℓ
  rw [Wo.qCv H.Adj qA hd D L hD hL hmin η (by omega)] at hh
  exact notMem_empty _ hh
 ·
  subst ℓ
  have ha0:a=0:=by omega
  subst a
  rw [qHY] at hh
  exact hnot (qHv H qA hd D L hD hL hmin η B hη hB p hh)
end Vl
namespace Vm
open Finset
open scoped BigOperators Classical
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qq (G:xz6 V) (v:V):xz5 V:=
 univ.filter (G.Adj v)
noncomputable def qAZ (G:xz6 V):xz5 (Sym2 V):=
 univ.filter (fun e=> e∈ G.edgeSet)
noncomputable abbrev qAQ {G:xz6 V} {v x:V}:
  x∈ qq G v↔ G.Adj v x:=by simp [qq]
noncomputable abbrev qJY (G:xz6 V) (v x:V):
  s(v,x)∈ qAZ G↔ G.Adj v x:=by simp [qAZ]
noncomputable abbrev qKb (G:xz6 V) (e:Sym2 V):
  qAZ (G.deleteEdges ({e}:Set (Sym2 V)))=(qAZ G).erase e:=by
 ext f
 simp [qAZ,SimpleGraph.edgeSet_deleteEdges,and_comm]
noncomputable def qEP (L:xz6 V) (t:ℕ) (T:xz5 V):Prop:=
 ∀ S⊆ T,S.Nonempty→∃ x∈ S,(S.filter (fun y=> ¬L.Adj x y)).card≤ t
noncomputable abbrev qLO (L:xz6 V) (t:ℕ) (S T:xz5 V)
  (hST:S⊆ T) (hT:qEP L t T):qEP L t S:=by
 intro A hA hne
 exact hT A (hA.trans hST) hne
noncomputable abbrev qKp (L:xz6 V) (t:ℕ):qEP L t ∅:=by
 intro S hS hne
 have hh:S=∅:=Finset.subset_empty.mp hS
 exact False.elim (Finset.not_nonempty_empty (hh ▸ hne))
noncomputable abbrev qHj (L:xz6 V) (t:ℕ) (ht:0< t):
  ∀ q:ℕ,∀ T:xz5 V,q*t≤ T.card→ qEP L t T→
   ∃ A:xz5 V,A⊆ T∧ A.card= q∧ L.IsClique (A:Set V):=by
 intro q
 induction q with
 | zero=>
  intro T _ _
  exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
 | succ q ih=>
  intro T hcard hs
  have hpos:0< (q+1)*t:=Nat.mul_pos (Nat.succ_pos _) ht
  have hne:T.Nonempty:=Finset.card_pos.mp (hpos.trans_le hcard)
  obtain ⟨x,hx,hrow⟩:=hs T (Finset.Subset.refl _) hne
  let U:=T.filter (L.Adj x)
  have hsplit:=Finset.card_filter_add_card_filter_not (s:=T) (L.Adj x)
  have hmul:(q+1)*t= q*t+t:=by ring
  rw [hmul] at hcard
  have hUcard:q*t≤ U.card:=by dsimp only [U]; omega
  have hUs:qEP L t U:=qLO L t U T (Finset.filter_subset _ _) hs
  obtain ⟨A,hAU,hAc,hAclique⟩:=ih U hUcard hUs
  have hxA:x∉A:=by
   intro hh
   have hh':=(Finset.mem_filter.mp (hAU hh)).2
   exact L.irrefl hh'
  refine ⟨insert x A,?_,by rw [Finset.card_insert_of_notMem hxA,hAc],?_⟩
  ·
   exact Finset.insert_subset hx (hAU.trans (Finset.filter_subset _ _))
  ·
   rw [Finset.coe_insert]
   apply hAclique.insert
   intro y hy _
   exact (Finset.mem_filter.mp (hAU hy)).2
noncomputable abbrev qHZ (L:xz6 V) (q t:ℕ) (hq:0< q) (ht:0< t)
  (hfree:∀ A:xz5 V,A.card= q→¬L.IsClique (A:Set V))
  (T:xz5 V) (hs:qEP L t T):T.card< q*t:=by
 by_contra hh
 obtain ⟨A,_,hA,hcl⟩:=qHj L t ht q T (by omega) hs
 exact hfree A hA hcl
noncomputable def row (G L:xz6 V) (v x:V):ℕ:=
 ((qq G v).filter (fun y=> ¬L.Adj x y)).card
set_option maxHeartbeats 1800000 in
noncomputable abbrev qKY (L:xz6 V) (t:V→ ℕ):
  ∀ H:xz6 V,∃ (G:xz6 V) (T:V→ xz5 V),
   G≤ H∧(∀ v,T v⊆ qq H v)∧
   (∀ v,qEP L (t v) (T v))∧
   (qAZ H).card=(qAZ G).card+∑ v,(T v).card∧
   (∀ v x,G.Adj v x→ t v< row G L v x):=by
 classical
 have main:∀ n:ℕ,∀ H:xz6 V,(qAZ H).card= n→
   ∃ (G:xz6 V) (T:V→ xz5 V),
    G≤ H∧(∀ v,T v⊆ qq H v)∧
    (∀ v,qEP L (t v) (T v))∧
    (qAZ H).card=(qAZ G).card+∑ v,(T v).card∧
    (∀ v x,G.Adj v x→ t v< row G L v x):=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
   intro H hn
   by_cases hgood:∀ v x,H.Adj v x→ t v< row H L v x
   ·
    refine ⟨H,fun _=> ∅,le_rfl,fun _=> Finset.empty_subset _,fun _=> qKp L _,?_,hgood⟩
    simp
   ·
    push_neg at hgood
    obtain ⟨v,x,hvx,hbad⟩:=hgood
    let e:Sym2 V:=s(v,x)
    let H':=H.deleteEdges ({e}:Set (Sym2 V))
    have hsub:H'≤ H:=SimpleGraph.deleteEdges_le _
    have he:e∈ qAZ H:=(qJY H v x).mpr hvx
    have hcard:(qAZ H').card+1=(qAZ H).card:=by
     change (qAZ (H.deleteEdges ({e}:Set (Sym2 V)))).card+1=(qAZ H).card
     rw [qKb]
     exact Finset.card_erase_add_one he
    have hlt:(qAZ H').card< n:=by omega
    obtain ⟨G,T,hGH',hT,hSparse,hcount,hterminal⟩:=ih (qAZ H').card hlt H' rfl
    have hxH':¬H'.Adj v x:=by simp [H',e]
    have hxT:x∉T v:=by
     intro hh
     exact hxH' (qAQ.mp (hT v hh))
    let T':V→ xz5 V:=fun w=> if w= v then insert x (T w) else T w
    have hT':∀ w,T' w⊆ qq H w:=by
     intro w y hy
     by_cases hw:w= v
     ·
      subst w
      simp only [T',if_pos rfl,Finset.mem_insert] at hy
      rcases hy with rfl|hy
      ·
       exact qAQ.mpr hvx
      ·
       exact qAQ.mpr (hsub (qAQ.mp (hT v hy)))
     ·
      simp only [T',if_neg hw] at hy
      exact qAQ.mpr (hsub (qAQ.mp (hT w hy)))
    have hSparse':∀ w,qEP L (t w) (T' w):=by
     intro w
     by_cases hw:w= v
     ·
      subst w
      intro S hS hne
      by_cases hxS:x∈ S
      ·
       refine ⟨x,hxS,?_⟩
       have hrowsub:S.filter (fun y=> ¬L.Adj x y)⊆
         (qq H v).filter (fun y=> ¬L.Adj x y):=by
        intro y hy
        obtain ⟨hyS,hyL⟩:=Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hT' v (hS hyS),hyL⟩
       exact (Finset.card_le_card hrowsub).trans hbad
      ·
       have hST:S⊆ T v:=by
        intro y hy
        have hh:=hS hy
        simp only [T',if_pos rfl,Finset.mem_insert] at hh
        exact hh.resolve_left (fun heq=> hxS (heq ▸ hy))
       exact hSparse v S hST hne
     ·
      simpa only [T',if_neg hw] using hSparse w
    have hsum:(∑ w,(T' w).card)=(∑ w,(T w).card)+1:=by
     have heq:(∑ w∈(univ.erase v),(T' w).card)=(∑ w∈(univ.erase v),(T w).card):=by
      apply xt3 rfl
      intro w hw
      have hne:w≠v:=(Finset.mem_erase.mp hw).1
      simp only [T',if_neg hne]
     have hnew:=Finset.sum_erase_add (univ:xz5 V) (fun w=> (T' w).card) (Finset.mem_univ v)
     have hold:=Finset.sum_erase_add (univ:xz5 V) (fun w=> (T w).card) (Finset.mem_univ v)
     have hvnew:(T' v).card=(T v).card+1:=by
      simp only [T',if_pos rfl,Finset.card_insert_of_notMem hxT]
     rw [heq,hvnew] at hnew
     omega
    refine ⟨G,T',hGH'.trans hsub,hT',hSparse',?_,hterminal⟩
    omega
 intro H
 exact main (qAZ H).card H rfl
end Vm
namespace Vm
open Finset
open scoped BigOperators Classical
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def deg (G:xz6 V) (v:V):ℕ:=(qq G v).card
noncomputable def next (G L:xz6 V) (v x:V):xz5 V:=
 ((qq G v).filter (fun y=> ¬L.Adj x y)).erase x
noncomputable abbrev qJG (G:xz6 V):(∑ v,deg G v)=2*(qAZ G).card:=by
 classical
 have hn:∀ v,G.neighborFinset v= qq G v:=by
  intro v
  ext x
  simp [qAQ]
 have he:G.edgeFinset= qAZ G:=by
  ext e
  simp [qAZ]
 have hh:=G.sum_degrees_eq_twice_card_edges
 simp only [← SimpleGraph.card_neighborFinset_eq_degree,hn,he] at hh
 exact hh
noncomputable abbrev qME (G L:xz6 V) (v x:V) (hvx:G.Adj v x):
  (next G L v x).card+1= row G L v x:=by
 have hx:x∈(qq G v).filter (fun y=> ¬L.Adj x y):=
  mem_filter.mpr ⟨qAQ.mpr hvx,L.irrefl⟩
 exact Finset.card_erase_add_one hx
noncomputable abbrev qEM (q d:ℕ) (hq:0< q) (hd:16*q≤ d):
  0< d/(16*q)+1∧
   8*(q*(d/(16*q)+1))≤ d∧
   d≤ 16*q*(d/(16*q)+1):=by
 have hden:0< 16*q:=Nat.mul_pos (by omega) hq
 have hlo:=Nat.div_mul_le_self d (16*q)
 have heq:=Nat.div_add_mod d (16*q)
 have hrem:=Nat.mod_lt d hden
 refine ⟨Nat.succ_pos _,?_,?_⟩<;> nlinarith
noncomputable abbrev qLS (H L:xz6 V) (q:ℕ) (hq:0< q)
  (hmin:∀ v,16*q≤ deg H v)
  (hfree:∀ A:xz5 V,A.card= q→¬L.IsClique (A:Set V)):
  ∃ G:xz6 V,G≤ H∧(qAZ H).card≤ 2*(qAZ G).card∧
   ∀ v x,G.Adj v x→ deg H v≤ 16*q*(next G L v x).card:=by
 let t:V→ ℕ:=fun v=> deg H v/(16*q)+1
 obtain ⟨G,T,hGH,hT,hSparse,hcount,hrow⟩:=qKY L t H
 have hlocal:∀ v,8*(T v).card≤ deg H v:=by
  intro v
  have ht:=qEM q (deg H v) hq (hmin v)
  have hc:=qHZ L q (t v) hq ht.1 hfree (T v) (hSparse v)
  change (T v).card< q*(deg H v/(16*q)+1) at hc
  nlinarith only [hc,ht.2.1]
 have hsum:8*(∑ v,(T v).card)≤ 2*(qAZ H).card:=by
  have hh:=Finset.sum_le_sum (s:=(univ:xz5 V)) (fun v _=> hlocal v)
  rw [← Finset.mul_sum,qJG] at hh
  exact hh
 refine ⟨G,hGH,by omega,?_⟩
 intro v x hvx
 have ht:=qEM q (deg H v) hq (hmin v)
 have hcont:=hrow v x hvx
 have hnext:=qME G L v x hvx
 have hnextge:deg H v/(16*q)+1≤ (next G L v x).card:=by
  change deg H v/(16*q)+1< row G L v x at hcont
  omega
 exact ht.2.2.trans (Nat.mul_le_mul_left (16*q) hnextge)
end Vm
namespace Vn
open Finset
open scoped Classical
variable {V:Type*} [xz1 V] {n:ℕ}
def qBu (a b:ℕ) (p q:Fin (n+1)→ V):Prop:=
 ∀ i:Fin (n+1),a≤ i.val→ i.val≤ b→ q i= p i
noncomputable def qb (F:xz5 (Fin (n+1)→ V)) (a b:ℕ)
  (p:Fin (n+1)→ V):xz5 (Fin (n+1)→ V):=
 F.filter (qBu a b p)
noncomputable def Rich (η:ℕ) (F:xz5 (Fin (n+1)→ V)):Prop:=
 ∀ p∈ F,∀ a b:ℕ,a< b→ b≤ n→
  ∀ i:Fin (n+1),(i.val+1= a∨ i.val= b+1)→
   η≤ ((qb F a b p).image (fun q=> q i)).card
noncomputable abbrev qLy (η:ℕ) (F:xz5 (Fin (n+1)→ V)) (hR:Rich η F)
  (S:xz5 V) (hS:S.card< η) (p:Fin (n+1)→ V) (hp:p∈ F)
  (a b:ℕ) (hab:a< b) (hbn:b≤ n) (i:Fin (n+1))
  (hi:i.val+1= a∨ i.val= b+1):
  ∃ q∈ F,qBu a b p q∧ q i∉S:=by
 classical
 have hc:=hR p hp a b hab hbn i hi
 have hlt:S.card< ((qb F a b p).image (fun q=> q i)).card:=hS.trans_le hc
 obtain ⟨v,hv,hnot⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
 obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
 exact ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2,hnot⟩
set_option maxHeartbeats 1800000 in
noncomputable abbrev qJv (η:ℕ) (F:xz5 (Fin (n+1)→ V)) (hR:Rich η F)
  (S:xz5 V) (hS:S.card< η):
  ∀ a b:ℕ,a< b→ b≤ n→∀ p∈ F,
   ∃ q∈ F,qBu a b p q∧
    ∀ i:Fin (n+1),(i.val< a∨ b< i.val)→ q i∉S:=by
 have main:∀ m:ℕ,∀ a b:ℕ,a< b→ b≤ n→ a+(n-b)= m→
   ∀ p∈ F,∃ q∈ F,qBu a b p q∧
    ∀ i:Fin (n+1),(i.val< a∨ b< i.val)→ q i∉S:=by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih=>
   intro a b hab hbn hm p hp
   by_cases ha:0< a
   ·
    let i:Fin (n+1):=⟨a-1,by omega⟩
    have hi:i.val+1= a:=by dsimp [i]; omega
    obtain ⟨u,hu,hup,huS⟩:=qLy η F hR S hS p hp a b hab hbn i (Or.inl hi)
    have hlt:(a-1)+(n-b)< m:=by omega
    obtain ⟨q,hq,hqu,hqS⟩:=ih ((a-1)+(n-b)) hlt (a-1) b (by omega) hbn rfl u hu
    refine ⟨q,hq,?_,?_⟩
    ·
     intro j hja hjb
     exact (hqu j (by omega) hjb).trans (hup j hja hjb)
    ·
     intro j hj
     rcases hj with hj|hj
     ·
      by_cases he:j.val= a-1
      ·
       have hji:j= i:=Fin.ext he
       rw [hqu j (by omega) (by omega),hji]
       exact huS
      ·
       exact hqS j (Or.inl (by omega))
     ·
      exact hqS j (Or.inr hj)
   ·
    have ha0:a=0:=by omega
    subst a
    by_cases hb:b< n
    ·
     let i:Fin (n+1):=⟨b+1,by omega⟩
     have hi:i.val= b+1:=rfl
     obtain ⟨u,hu,hup,huS⟩:=qLy η F hR S hS p hp 0 b hab hbn i (Or.inr hi)
     have hlt:0+(n-(b+1))< m:=by omega
     obtain ⟨q,hq,hqu,hqS⟩:=ih (0+(n-(b+1))) hlt 0 (b+1) (by omega) (by omega) rfl u hu
     refine ⟨q,hq,?_,?_⟩
     ·
      intro j hja hjb
      exact (hqu j hja (by omega)).trans (hup j hja hjb)
     ·
      intro j hj
      rcases hj with hj|hj
      ·
       omega
      ·
       by_cases he:j.val= b+1
       ·
        have hji:j= i:=Fin.ext he
        rw [hqu j (by omega) (by omega),hji]
        exact huS
       ·
        exact hqS j (Or.inr (by omega))
    ·
     have hbn':b= n:=by omega
     refine ⟨p,hp,fun _ _ _=> rfl,?_⟩
     intro j hj
     have hji:=j.isLt
     omega
 intro a b hab hbn p hp
 exact main (a+(n-b)) a b hab hbn rfl p hp
end Vn
namespace We
open Finset
open scoped Classical
def qKN {V:Type*} [xz1 V] (R:xz6 V)
  (T:xz5 V) (q:ℕ):Prop:=
 ∃ A:xz5 V,A⊆ T∧ A.card= q∧ R.IsClique (A:Set V)
set_option maxHeartbeats 1800000 in
noncomputable abbrev qMK:∀ m:ℕ,∀ a b:ℕ,a+b= m→
  ∀ {V:Type*} [xz1 V] (R S:xz6 V) (T:xz5 V),
   (∀ x∈ T,∀ y∈ T,x≠y→ R.Adj x y∨ S.Adj x y)→
   2^(a+b)≤ T.card→ qKN R T a∨ qKN S T b:=by
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih=>
  intro a b hab V _ R S T hcover hcard
  cases a with
  | zero=> exact Or.inl ⟨∅,empty_subset _,rfl,by simp⟩
  | succ a=>
   cases b with
   | zero=> exact Or.inr ⟨∅,empty_subset _,rfl,by simp⟩
   | succ b=>
    have hp:0< 2^((a+1)+(b+1)):=by positivity
    obtain ⟨v,hv⟩:=Finset.card_pos.mp (hp.trans_le hcard)
    let U:=T.filter (R.Adj v)
    let W:=(T.filter (fun x=> ¬R.Adj v x)).erase v
    let B:=2^(a+b+1)
    have hvN:v∈ T.filter (fun x=> ¬R.Adj v x):=
     mem_filter.mpr ⟨hv,R.irrefl⟩
    have hsplit:U.card+W.card+1= T.card:=by
     have hs:=Finset.card_filter_add_card_filter_not (s:=T) (R.Adj v)
     have hw:=Finset.card_erase_add_one hvN
     dsimp only [U,W]
     omega
    have hpow:2^((a+1)+(b+1))=2*B:=by
     have he:(a+1)+(b+1)=(a+b+1)+1:=by omega
     rw [he,pow_succ]
     exact Nat.mul_comm _ _
    have hUsub:U⊆ T:=Finset.filter_subset _ _
    have hWsub:W⊆ T:=(Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    by_cases hUb:B≤ U.card
    ·
     have hsumlt:a+(b+1)< m:=by omega
     have hUbound:2^(a+(b+1))≤ U.card:=by
      have he:a+(b+1)= a+b+1:=by omega
      simpa only [he] using hUb
     have hcovU:∀ x∈ U,∀ y∈ U,x≠y→ R.Adj x y∨ S.Adj x y:=
      fun x hx y hy hne=> hcover x (hUsub hx) y (hUsub hy) hne
     rcases ih (a+(b+1)) hsumlt a (b+1) rfl R S U hcovU hUbound with hR|hS
     ·
      obtain ⟨A,hAU,hAc,hcl⟩:=hR
      have hvA:v∉A:=by
       intro hh
       exact R.irrefl ((mem_filter.mp (hAU hh)).2)
      refine Or.inl ⟨insert v A,insert_subset hv (hAU.trans hUsub),?_,?_⟩
      ·
       rw [card_insert_of_notMem hvA,hAc]
      ·
       rw [Finset.coe_insert]
       apply hcl.insert
       intro x hx _
       exact (mem_filter.mp (hAU hx)).2
     ·
      obtain ⟨A,hAU,hAc,hcl⟩:=hS
      exact Or.inr ⟨A,hAU.trans hUsub,hAc,hcl⟩
    ·
     have hWb:B≤ W.card:=by omega
     have hsumlt:(a+1)+b< m:=by omega
     have hWbound:2^((a+1)+b)≤ W.card:=by
      have he:(a+1)+b= a+b+1:=by omega
      simpa only [he] using hWb
     have hcovW:∀ x∈ W,∀ y∈ W,x≠y→ R.Adj x y∨ S.Adj x y:=
      fun x hx y hy hne=> hcover x (hWsub hx) y (hWsub hy) hne
     rcases ih ((a+1)+b) hsumlt (a+1) b rfl R S W hcovW hWbound with hR|hS
     ·
      obtain ⟨A,hAW,hAc,hcl⟩:=hR
      exact Or.inl ⟨A,hAW.trans hWsub,hAc,hcl⟩
     ·
      obtain ⟨A,hAW,hAc,hcl⟩:=hS
      have hvA:v∉A:=by
       intro hh
       exact (mem_erase.mp (hAW hh)).1 rfl
      refine Or.inr ⟨insert v A,insert_subset hv (hAW.trans hWsub),?_,?_⟩
      ·
       rw [card_insert_of_notMem hvA,hAc]
      ·
       rw [Finset.coe_insert]
       apply hcl.insert
       intro x hx hne
       have hxW:=hAW hx
       exact (hcover v hv x (hWsub hxW) hne).resolve_left
        (mem_filter.mp (mem_erase.mp hxW).2).2
def qFC:ℕ→ ℕ→ ℕ
 | 0,_=> 2
 | c+1,q=> 2^(q+qFC c q)
noncomputable def qGp {V:Type*} (c:ℕ) (G:Fin c→ xz6 V):
  xz6 V where
 Adj:=fun x y=> ∃ i,(G i).Adj x y
 symm:=⟨by rintro x y ⟨i,hi⟩; exact ⟨i,(G i).adj_symm hi⟩⟩
 loopless:=⟨by rintro x ⟨i,hi⟩; exact (G i).irrefl hi⟩
noncomputable abbrev qGq (c q:ℕ):
  ∀ {V:Type*} [xz1 V] (G:Fin c→ xz6 V),
   (∀ i (A:xz5 V),A.card= q→¬(G i).IsClique (A:Set V))→
   ∀ T:xz5 V,(qGp c G).IsClique (T:Set V)→ T.card< qFC c q:=by
 induction c with
 | zero=>
  intro V _ G hfree T hcl
  by_contra hh
  have htwo:2≤ T.card:=by simpa only [qFC] using le_of_not_gt hh
  obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp htwo
  obtain ⟨i,_⟩:=hcl hx hy hxy
  exact Fin.elim0 i
 | succ c ih=>
  intro V _ G hfree T hcl
  by_contra hh
  let G0:Fin c→ xz6 V:=fun i=> G i.castSucc
  let R:=G (Fin.last c)
  let S:=qGp c G0
  have hcover:∀ x∈ T,∀ y∈ T,x≠y→ R.Adj x y∨ S.Adj x y:=by
   intro x hx y hy hxy
   obtain ⟨i,hi⟩:=hcl hx hy hxy
   cases i using Fin.lastCases with
   | last=> exact Or.inl hi
   | cast j=> exact Or.inr ⟨j,hi⟩
  have hlarge:2^(q+qFC c q)≤ T.card:=by
   simpa only [qFC] using le_of_not_gt hh
  rcases qMK (q+qFC c q) q (qFC c q) rfl R S T hcover hlarge with hR|hS
  ·
   obtain ⟨A,hAT,hAc,hAcl⟩:=hR
   exact hfree (Fin.last c) A hAc hAcl
  ·
   obtain ⟨A,hAT,hAc,hAcl⟩:=hS
   have hf:∀ i (B:xz5 V),B.card= q→¬(G0 i).IsClique (B:Set V):=
    fun i B hB=> hfree i.castSucc B hB
   have hsmall:=ih G0 hf A hAcl
   omega
end We
namespace Vo
open Finset
open scoped Classical
variable {A V J B:Type*} [xz1 A] [xz4 V] [xz1 V]
 [xz4 J] [xz1 J] [xz4 B] [xz1 B]
variable (K:J→ Type*) [∀ j,xz4 (K j)] [∀ j,xz1 (K j)]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAX
  (U F:xz5 A) (hFU:F⊆ U) (w:A→ ℝ) (hw:∀ f,0≤ w f)
  (endpoint:A→ B) (key:(j:J)→ A→ K j) (qCU:J→ A→ V)
  (η δ:ℕ) (hδ:0< δ)
  (hbudget:∀ (j:J) (S:xz5 A),S⊆ U→∀ z:K j,
   ((S ∩ W0.qb (key j) U z).image (qCU j)).card< η→
   W0.mass w (S ∩ W0.qb (key j) U z)≤ 
    ((η:ℝ)/δ)*W0.mass w (W0.qb (key j) U z)):
  ∃ R⊆ F,
   W0.mass w F -
    2*((Fintype.card J:ℝ)*((η:ℝ)/δ)*W0.mass w U)≤ 
     W0.mass w R∧
   (∀ (j:J) (f:A),f∈ R→
    η≤ ((R.filter (fun g=> key j g= key j f)).image (qCU j)).card)∧
   (∀ b,(W0.qb endpoint R b).Nonempty→
    W0.mass w (W0.qb endpoint F b)≤ 
     2*W0.mass w (W0.qb endpoint R b)):=by
 classical
 let I:=Sigma K
 let Ufib:I→ xz5 A:=fun i=> W0.qb (key i.1) U i.2
 let T:I→ xz5 A:=fun i=> W0.qb (key i.1) F i.2
 let c:I→ ℝ:=fun i=> ((η:ℝ)/δ)*W0.mass w (Ufib i)
 let Bad:I→ xz5 A→ Prop:=fun i R=>
  ((R ∩ T i).image (qCU i.1)).card< η
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hc:∀ i,0≤ c i:=fun i=> xt5
  (div_nonneg (xt0 _) hδR.le) (W0.qBM hw _)
 have hBad:∀ S⊆ F,∀ i:I,Bad i S→
   W0.mass w (S ∩ T i)≤ c i:=by
  intro S hSF i hi
  have heq:S ∩ T i= S ∩ Ufib i:=by
   ext f
   simp only [T,Ufib,W0.qb,mem_inter,mem_filter]
   constructor
   ·
    rintro ⟨hfS,hfF,hkey⟩
    exact ⟨hfS,hFU hfF,hkey⟩
   ·
    rintro ⟨hfS,hfU,hkey⟩
    exact ⟨hfS,hSF hfS,hkey⟩
  change ((S ∩ T i).image (qCU i.1)).card< η at hi
  rw [heq] at hi
  rw [heq]
  exact hbudget i.1 S (hSF.trans hFU) i.2 hi
 have htotal:W0.qAY T c F≤ 
   (Fintype.card J:ℝ)*((η:ℝ)/δ)*W0.mass w U:=by
  have hmono:W0.qAY T c F≤ ∑ i:I,c i:=
   Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=> hc i)
  have hsum:(∑ i:I,c i)=
    (Fintype.card J:ℝ)*((η:ℝ)/δ)*W0.mass w U:=by
   change (∑ i:I,((η:ℝ)/δ)*
    W0.mass w (W0.qb (key i.1) U i.2))=_
   rw [Fintype.sum_sigma]
   have hfiber:∀ j:J,(∑ z:K j,((η:ℝ)/δ)*
     W0.mass w (W0.qb (key j) U z))=
     ((η:ℝ)/δ)*W0.mass w U:=by
    intro j
    rw [← Finset.mul_sum,W0.qw]
   simp_rw [hfiber]
   simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
   ring
  exact hmono.trans_eq hsum
 obtain ⟨R,hRF,hmass,hstable,hfib⟩:=W0.qAX
  endpoint w hw F T c hc Bad hBad
 refine ⟨R,hRF,by linarith,?_,hfib⟩
 intro j f hf
 let i:I:=⟨j,key j f⟩
 have hne:(R ∩ T i).Nonempty:=
  ⟨f,mem_inter.mpr ⟨hf,mem_filter.mpr ⟨hRF hf,rfl⟩⟩⟩
 have hnot:=hstable i hne
 have heq:R ∩ T i= R.filter (fun g=> key j g= key j f):=by
  ext g
  simp only [T,i,W0.qb,mem_inter,mem_filter]
  constructor
  ·
   rintro ⟨hgR,_,hgkey⟩; exact ⟨hgR,hgkey⟩
  ·
   rintro ⟨hgR,hgkey⟩; exact ⟨hgR,hRF hgR,hgkey⟩
 change ¬((R ∩ T i).image (qCU j)).card< η at hnot
 rw [heq] at hnot
 exact Nat.le_of_not_gt hnot
end Vo
namespace Vp
open Finset W8 WI
open scoped Classical
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def word (Q:V→ V→ V→ ℝ):{n:ℕ}→ V→ V→(Fin n→ V)→ ℝ
 | 0,_,_,_=> 1
 | n+1,u,v,f=> Q u v (f 0)*word Q v (f 0) (Fin.tail f)
noncomputable abbrev qJm (E:V→ V→ Prop) (qA:V→ Bool)
  (Q:V→ V→ V→ ℝ) (hQ:∀ u v w,0≤ Q u v w)
  (D L c:ℝ) (hD:0< D) (hL:0< L) (hc:0≤ c)
  (hrow:∀ u v,E u v→ c*qI D L (qA v)≤ ∑ w,Q u v w)
  (hsupport:∀ u v w,Q u v w ≠ 0→ E v w∧ qA w=!qA v)
  (n:ℕ) (u v:V) (huv:E u v):
  c^n*qJ D L n (qA v)≤ ∑ f:Fin n→ V,word Q u v f:=by
 induction n generalizing u v with
 | zero=> simp [word,qJ]
 | succ n ih=>
  rw [W1.qBV]
  simp only [word,Fin.cons_zero,Fin.tail_cons]
  simp_rw [← Finset.mul_sum]
  have hC:0≤ c^n*qJ D L n (!qA v):=
   xt5 (pow_nonneg hc _) (Wi.qAf D L hD.le hL.le _ _)
  have hpoint:∀ w,Q u v w*(c^n*qJ D L n (!qA v))≤ 
    Q u v w*(∑ f:Fin n→ V,word Q v w f):=by
   intro w
   by_cases hz:Q u v w=0
   ·
    simp only [hz,zero_mul,le_refl]
   ·
    obtain ⟨he,hcol⟩:=hsupport u v w hz
    have hh:=ih v w he
    rw [hcol] at hh
    exact xt1 hh (hQ _ _ _)
  calc
   _=(c*qI D L (qA v))*(c^n*qJ D L n (!qA v)):=by
    rw [pow_succ,qJ]
    ring
   _≤ (∑ w,Q u v w)*(c^n*qJ D L n (!qA v)):=
    xt2 (hrow u v huv) hC
   _=∑ w,Q u v w*(c^n*qJ D L n (!qA v)):=Finset.sum_mul _ _ _
   _≤ _:=Finset.sum_le_sum (fun w _=> hpoint w)
noncomputable def qCw (H G A:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (u v w:V):ℝ:=
 if G.Adj v w∧ w≠u∧¬A.Adj u w then qI D L (qA v)/(degree H.Adj v:ℝ) else 0
noncomputable abbrev qGY (H G A:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L) (u v w:V):
  0≤ qCw H G A qA D L u v w:=by
 unfold qCw
 split_ifs
 ·
  exact div_nonneg (qf D L hD hL _).le (xt0 _)
 ·
  exact le_refl 0
noncomputable abbrev qLY (H G A:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (u v:V):
  (∑ w,qCw H G A qA D L u v w)=
   ((Vm.next G A v u).card:ℝ)*
    (qI D L (qA v)/(degree H.Adj v:ℝ)):=by
 unfold qCw
 rw [← Finset.sum_filter]
 have he:univ.filter (fun w=> G.Adj v w∧ w≠u∧¬A.Adj u w)=
   Vm.next G A v u:=by
  ext w
  simp only [mem_filter,mem_univ,true_and,Vm.next,mem_erase,
   Vm.qAQ]
  tauto
 rw [he]
 simp only [sum_const,nsmul_eq_mul]
noncomputable abbrev qHn (H:xz6 V) [xz2 H.Adj] (v:V):
  degree H.Adj v= Vm.deg H v:=by
 unfold degree Vm.deg
 congr 1
 ext w
 simp only [mem_filter,mem_univ,true_and,Vm.qAQ]
noncomputable abbrev qDU (H G A:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (q:ℕ) (hq:0< q) (hd:∀ v,0< degree H.Adj v)
  (hcore:∀ v x,G.Adj v x→ Vm.deg H v≤ 
   16*q*(Vm.next G A v x).card)
  (u v:V) (huv:G.Adj u v):
  (1/(16*(q:ℝ)))*qI D L (qA v)≤ 
   ∑ w,qCw H G A qA D L u v w:=by
 rw [qLY]
 have hdd:(0:ℝ)< degree H.Adj v:=by exact_mod_cast hd v
 have hqR:(0:ℝ)< q:=by exact_mod_cast hq
 have hn:=hcore v u (G.adj_symm huv)
 rw [← qHn] at hn
 have hnR:(degree H.Adj v:ℝ)≤ 16*(q:ℝ)*
   ((Vm.next G A v u).card:ℝ):=by exact_mod_cast hn
 have hcount:(degree H.Adj v:ℝ)/(16*(q:ℝ))≤ 
   ((Vm.next G A v u).card:ℝ):=
  (div_le_iff₀ (by positivity:(0:ℝ)< 16*(q:ℝ))).mpr (by nlinarith only [hnR])
 have hh:=xt2 hcount
  (div_nonneg (qf D L hD hL (qA v)).le hdd.le)
 calc
  _=((degree H.Adj v:ℝ)/(16*(q:ℝ)))*
    (qI D L (qA v)/(degree H.Adj v:ℝ)):=by field_simp [ne_of_gt hdd,ne_of_gt hqR]<;> ring
  _≤ _:=hh
noncomputable abbrev qIe (H G A:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (hGH:G≤ H) (D L:ℝ) (hD:0< D) (hL:0< L)
  (q:ℕ) (hq:0< q) (hd:∀ v,0< degree H.Adj v)
  (hcore:∀ v x,G.Adj v x→ Vm.deg H v≤ 
   16*q*(Vm.next G A v x).card)
  (n:ℕ) (u v:V) (huv:G.Adj u v):
  (1/(16*(q:ℝ)))^n*qJ D L n (qA v)≤ 
   ∑ f:Fin n→ V,word (qCw H G A qA D L) u v f:=by
 apply qJm G.Adj qA (qCw H G A qA D L)
  (qGY H G A qA D L hD hL) D L (1/(16*(q:ℝ))) hD hL
  (by positivity) (qDU H G A qA D L hD hL q hq hd hcore) _ n u v huv
 intro x y z hne
 have hh:G.Adj y z∧ z≠x∧¬A.Adj x z:=by
  by_contra hh
  exact hne (by simp only [qCw,if_neg hh])
 exact ⟨hh.1,hcolor y z (hGH hh.1)⟩
end Vp
namespace Vq
open Finset
open scoped Classical
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qEL (n a b:ℕ) (hab:a< b) (hbn:b≤ n)
  (q p:Fin (n+1)→ V) (i:Fin (a+n+(n-b)+1)):V:=
 if hi:i.val< a then q ⟨a-i.val,by omega⟩
 else if hi':i.val< a+n then p ⟨i.val-a,by omega⟩
 else q ⟨n-(i.val-(a+n)),by omega⟩
noncomputable abbrev qLl (n:ℕ) (q p:Fin (n+1)→ V) (hq:Function.Injective q)
  (hfirst:p 0= q 0) (hlast:p (Fin.last n)= q (Fin.last n))
  (hfresh:∀ i:Fin (n+1),i≠0→ i≠Fin.last n→∀ j,p i≠q j)
  (i j:Fin (n+1)) (he:p i= q j):
  (i=0∧ j=0)∨(i= Fin.last n∧ j= Fin.last n):=by
 by_cases hi:i=0
 ·
  subst i
  exact Or.inl ⟨rfl,hq (hfirst.symm.trans he) |>.symm⟩
 ·
  by_cases hi':i= Fin.last n
  ·
   subst i
   exact Or.inr ⟨rfl,hq (hlast.symm.trans he) |>.symm⟩
  ·
   exact False.elim (hfresh i hi hi' j he)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
noncomputable abbrev qIs (n a b:ℕ) (hab:a< b) (hbn:b≤ n)
  (q p:Fin (n+1)→ V) (hq:Function.Injective q) (hp:Function.Injective p)
  (hfirst:p 0= q 0) (hlast:p (Fin.last n)= q (Fin.last n))
  (hfresh:∀ i:Fin (n+1),i≠0→ i≠Fin.last n→∀ j,p i≠q j):
  Function.Injective (qEL n a b hab hbn q p):=by
 intro u v he
 have hu:=u.isLt
 have hv:=v.isLt
 unfold qEL at he
 split_ifs at he
 all_goals first
  |
   solve
   |
    have hh:=congrArg Fin.val (hq he)
    apply Fin.ext
    dsimp only [Fin.val_mk] at hh
    omega
  |
   solve
   |
    have hh:=congrArg Fin.val (hp he)
    apply Fin.ext
    dsimp only [Fin.val_mk] at hh
    omega
  |
   solve
   |
    have hh:=qLl n q p hq hfirst hlast hfresh _ _ he
    rcases hh with ⟨h0,hj⟩|⟨hN,hj⟩
    ·
     have hi:=congrArg Fin.val hj
     have hi':=congrArg Fin.val h0
     simp only [Fin.val_mk,Fin.val_zero,Fin.val_last] at*
     omega
    ·
     have hi:=congrArg Fin.val hj
     have hi':=congrArg Fin.val hN
     simp only [Fin.val_mk,Fin.val_zero,Fin.val_last] at*
     omega
  |
   solve
   |
    have hh:=qLl n q p hq hfirst hlast hfresh _ _ he.symm
    rcases hh with ⟨h0,hj⟩|⟨hN,hj⟩
    ·
     have hi:=congrArg Fin.val hj
     have hi':=congrArg Fin.val h0
     simp only [Fin.val_mk,Fin.val_zero,Fin.val_last] at*
     omega
    ·
     have hi:=congrArg Fin.val hj
     have hi':=congrArg Fin.val hN
     simp only [Fin.val_mk,Fin.val_zero,Fin.val_last] at*
     omega
noncomputable abbrev qES (R:V→ V→ Prop) (n:ℕ) (q:Fin (n+1)→ V)
  (hc:(List.ofFn q).IsChain R) (u v:Fin (n+1)) (huv:v.val= u.val+1):
  R (q u) (q v):=by
 rw [List.isChain_ofFn] at hc
 have hu:=u.isLt
 have hv:=v.isLt
 have hh:=hc u.val (by omega)
 have h0:(⟨u.val,by omega⟩:Fin (n+1))= u:=Fin.ext rfl
 have h1:(⟨u.val+1,by omega⟩:Fin (n+1))= v:=Fin.ext huv.symm
 simpa only [h0,h1] using hh
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
noncomputable abbrev qLL (R:V→ V→ Prop) (hsym:Symmetric R)
  (n a b:ℕ) (hab:a< b) (hbn:b≤ n)
  (q p:Fin (n+1)→ V) (hq:(List.ofFn q).IsChain R) (hp:(List.ofFn p).IsChain R)
  (hfirst:p 0= q 0) (hlast:p (Fin.last n)= q (Fin.last n)):
  (List.ofFn (qEL n a b hab hbn q p)).IsChain R:=by
 rw [List.isChain_ofFn]
 intro t ht
 unfold qEL
 dsimp only [Fin.val_mk]
 split_ifs
 all_goals first
  |
   omega
  |
   solve
   |
    apply hsym
    apply qES R n q hq
    dsimp only [Fin.val_mk]
    omega
  |
   solve
   |
    apply qES R n p hp
    dsimp only [Fin.val_mk]
    omega
  |
   solve
   |
    have hz:(⟨t+1-a,by omega⟩:Fin (n+1))=0:=Fin.ext (by dsimp only [Fin.val_mk,Fin.val_zero]; omega)
    rw [hz,hfirst]
    apply hsym
    apply qES R n q hq
    dsimp only [Fin.val_mk,Fin.val_zero]
    omega
  |
   solve
   |
    have hn:(⟨n-(t+1-(a+n)),by omega⟩:Fin (n+1))= Fin.last n:=
     Fin.ext (by dsimp only [Fin.val_mk,Fin.val_last]; omega)
    rw [hn,← hlast]
    apply qES R n p hp
    dsimp only [Fin.val_mk,Fin.val_last]
    omega
noncomputable abbrev qLM (n a b:ℕ) (hab:a< b) (hbn:b≤ n)
  (q p:Fin (n+1)→ V) (hfirst:p 0= q 0):
  qEL n a b hab hbn q p 0= q ⟨a,by omega⟩:=by
 have hz:(0:Fin (a+n+(n-b)+1))=⟨0,by omega⟩:=
  Fin.ext (by simp only [Fin.val_zero,Fin.val_mk])
 rw [hz]
 unfold qEL
 dsimp only [Fin.val_mk]
 by_cases ha:0< a
 ·
  rw [dif_pos ha]
  apply congrArg q
  apply Fin.ext
  simp only [Fin.val_mk,Nat.sub_zero]
 ·
  rw [dif_neg ha,dif_pos (show 0< a+n by omega)]
  have ha0:a=0:=by omega
  subst a
  have hp0:(⟨0-0,by omega⟩:Fin (n+1))=0:=Fin.ext (by simp only [Fin.val_mk,Fin.val_zero,Nat.sub_self])
  have hq0:(⟨0,by omega⟩:Fin (n+1))=0:=Fin.ext (by simp only [Fin.val_mk,Fin.val_zero])
  exact (congrArg p hp0).trans (hfirst.trans (congrArg q hq0.symm))
noncomputable abbrev qLf (n a b:ℕ) (hab:a< b) (hbn:b≤ n)
  (q p:Fin (n+1)→ V):
  qEL n a b hab hbn q p (Fin.last (a+n+(n-b)))= q ⟨b,by omega⟩:=by
 unfold qEL
 dsimp only [Fin.val_last]
 split_ifs
 ·
  omega
 ·
  omega
 ·
  apply congrArg q
  apply Fin.ext
  dsimp only [Fin.val_mk]
  omega
set_option maxHeartbeats 1800000 in
noncomputable abbrev qMN (R:V→ V→ Prop) (hsym:Symmetric R)
  (n η B:ℕ) (F:xz5 (Fin (n+1)→ V))
  (hR:Vn.Rich η F)
  (hfresh:W4.qAh η F {0,Fin.last n})
  (hcopy:∀ f∈ F,Function.Injective f∧(List.ofFn f).IsChain R)
  (hlarge:B+n+1≤ η)
  (a b:ℕ) (hab:a< b) (hbn:b≤ n) (f:Fin (n+1)→ V) (hf:f∈ F):
  WP.qAS R (a+n+(n-b)) B (f ⟨a,by omega⟩) (f ⟨b,by omega⟩):=by
 have hne:f ⟨a,by omega⟩ ≠ f ⟨b,by omega⟩:=by
  intro he
  have hh:=congrArg Fin.val ((hcopy f hf).1 he)
  dsimp only [Fin.val_mk] at hh
  omega
 refine ⟨hne,?_⟩
 intro S hS hxS hyS
 obtain ⟨q,hq,hagree,havoid⟩:=
  Vn.qJv η F hR S (by omega) a b hab hbn f hf
 let T:=S ∪ (List.ofFn q).toFinset
 have hT:T.card< η:=by
  have h1:=card_union_le S (List.ofFn q).toFinset
  have h2:=List.toFinset_card_le (List.ofFn q)
  simp only [List.length_ofFn] at h2
  dsimp only [T]
  omega
 obtain ⟨p,hp,hends,hpavoid⟩:=hfresh q hq T hT
 have hfirst:p 0= q 0:=hends 0 (by simp)
 have hlast:p (Fin.last n)= q (Fin.last n):=hends (Fin.last n) (by simp)
 have hpa:∀ i:Fin (n+1),i≠0→ i≠Fin.last n→∀ j,p i≠q j:=by
  intro i hi0 hiN j he
  have hi:i∉({0,Fin.last n}:xz5 (Fin (n+1))):=by simp [hi0,hiN]
  exact hpavoid i hi (mem_union_right S (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,he.symm⟩)))
 have hqfringe:∀ i:Fin (n+1),(i.val≤ a∨ b≤ i.val)→ q i∉S:=by
  intro i hi
  by_cases hia:i.val= a
  ·
   rw [hagree i (by omega) (by omega)]
   have he:i=(⟨a,by omega⟩:Fin (n+1)):=Fin.ext hia
   simpa only [he] using hxS
  ·
   by_cases hib:i.val= b
   ·
    rw [hagree i (by omega) (by omega)]
    have he:i=(⟨b,by omega⟩:Fin (n+1)):=Fin.ext hib
    simpa only [he] using hyS
   ·
    exact havoid i (by rcases hi with hi|hi; exact Or.inl (by omega); exact Or.inr (by omega))
 have hpS:∀ i,p i∉S:=by
  intro i
  by_cases hi0:i=0
  ·
   rw [hi0,hfirst]
   exact hqfringe 0 (Or.inl (by simp))
  ·
   by_cases hiN:i= Fin.last n
   ·
    rw [hiN,hlast]
    exact hqfringe (Fin.last n) (Or.inr hbn)
   ·
    exact fun hmem=> hpavoid i (by simp [hi0,hiN]) (mem_union_left _ hmem)
 let P:=qEL n a b hab hbn q p
 refine ⟨List.ofFn P,List.nodup_ofFn.mpr (qIs n a b hab hbn q p
   (hcopy q hq).1 (hcopy p hp).1 hfirst hlast hpa),
  qLL R hsym n a b hab hbn q p (hcopy q hq).2 (hcopy p hp).2 hfirst hlast,?_,?_,by simp,?_⟩
 ·
  rw [List.ofFn_succ]
  simp only [List.head?_cons,Option.some.injEq]
  exact (qLM n a b hab hbn q p hfirst).trans (hagree ⟨a,by omega⟩ (by change a≤ a; exact le_rfl) (by simp only [Fin.val_mk]; omega))
 ·
  rw [List.ofFn_succ_last]
  simp only [List.getLast?_concat,Option.some.injEq]
  exact (qLf n a b hab hbn q p).trans (hagree ⟨b,by omega⟩ (by simp only [Fin.val_mk]; omega) (by change b≤ b; exact le_rfl))
 ·
  intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  dsimp only [P,qEL]
  split_ifs
  ·
   exact hqfringe _ (Or.inl (by dsimp only [Fin.val_mk]; omega))
  ·
   exact hpS _
  ·
   exact hqfringe _ (Or.inr (by have hi:=i.isLt; dsimp only [Fin.val_mk]; omega))
end Vq
namespace Vr
open Finset WC WP
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
abbrev qEy (p t n:ℕ):=
 (Fin p ⊕ Fin t) ⊕ ((Fin p × Fin t) × Fin 1 × Fin n)
def qIC (p t n:ℕ):qEy p t n→ Option (Fin t)
 | Sum.inl (Sum.inl _)=> none
 | Sum.inl (Sum.inr j)=> some j
 | Sum.inr z=> some z.1.2
noncomputable def path {p t n:ℕ} (F:qEy p t n ↪ V) (i:Fin p) (j:Fin t):List V:=
 F (Sum.inl (Sum.inl i))::
  (List.ofFn (fun a:Fin n=> F (Sum.inr ((i,j),0,a)))++
   [F (Sum.inl (Sum.inr j))])
noncomputable abbrev qKH {p t n:ℕ} (F:qEy p t n ↪ V) (i:Fin p) (j:Fin t):
  (path F i j).dropLast= F (Sum.inl (Sum.inl i))::
   List.ofFn (fun a:Fin n=> F (Sum.inr ((i,j),0,a))):=by
 unfold path
 rw [List.dropLast_cons_of_ne_nil (by simp),List.dropLast_concat]
noncomputable abbrev qJd {p t n:ℕ} (F:qEy p t n ↪ V) (i:Fin p) (j:Fin t):
  (path F i j).Nodup:=by
 have hinner:(List.ofFn (fun a:Fin n=> F (Sum.inr ((i,j),0,a)))).Nodup:=by
  apply List.nodup_ofFn.mpr
  intro a b he
  exact congrArg (fun z:(Fin p × Fin t) × Fin 1 × Fin n=> z.2.2)
   (Sum.inr.inj (F.injective he))
 unfold path
 rw [List.nodup_cons,List.nodup_append']
 refine ⟨?_,hinner,by simp,?_⟩
 ·
  intro hh
  rcases List.mem_append.mp hh with hh|hh
  ·
   obtain ⟨a,ha⟩:=List.mem_ofFn.mp hh
   cases F.injective ha
  ·
   have he:=List.mem_singleton.mp hh
   cases F.injective he
 ·
  apply List.disjoint_left.mpr
  intro v hv hvj
  obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hv
  have he:=List.mem_singleton.mp hvj
  cases F.injective he
noncomputable abbrev qJe {p t n:ℕ} (F:qEy p t n ↪ V)
  (i j:Fin p) (hij:i≠j) (z:Fin t):
  ∀ v∈(path F i z).dropLast,v∉(path F j z).reverse:=by
 intro v hv hq
 rw [qKH] at hv
 have hq':=List.mem_reverse.mp hq
 rcases List.mem_cons.mp hv with hv|hv
 ·
  subst v
  rcases List.mem_cons.mp hq' with he|he
  ·
   exact hij (Sum.inl.inj (Sum.inl.inj (F.injective he)))
  ·
   rcases List.mem_append.mp he with he|he
   ·
    obtain ⟨a,ha⟩:=List.mem_ofFn.mp he
    cases F.injective ha
   ·
    have he':=List.mem_singleton.mp he
    cases F.injective he'
 ·
  obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hv
  rcases List.mem_cons.mp hq' with he|he
  ·
   cases F.injective he
  ·
   rcases List.mem_append.mp he with he|he
   ·
    obtain ⟨b,hb⟩:=List.mem_ofFn.mp he
    have heq:=Sum.inr.inj (F.injective hb)
    exact hij (congrArg (fun w:(Fin p × Fin t) × Fin 1 × Fin n=> w.1.1) heq).symm
   ·
    have he':=List.mem_singleton.mp he
    cases F.injective he'
noncomputable abbrev qJc {p t n:ℕ} (F:qEy p t n ↪ V) (i:Fin p) (j:Fin t)
  (S:xz5 V) (hi:F (Sum.inl (Sum.inl i))∉S)
  (hj:some j ∉ (univ.filter (fun z:qEy p t n=> F z∈ S)).image (qIC p t n)):
  ∀ v∈ path F i j,v∉S:=by
 intro v hv hvS
 rcases List.mem_cons.mp hv with hv|hv
 ·
  exact hi (hv ▸ hvS)
 ·
  rcases List.mem_append.mp hv with hv|hv
  ·
   obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hv
   exact hj (mem_image.mpr ⟨Sum.inr ((i,j),0,a),mem_filter.mpr ⟨mem_univ _,hvS⟩,rfl⟩)
  ·
   have he:=List.mem_singleton.mp hv
   exact hj (mem_image.mpr ⟨Sum.inl (Sum.inr j),
    mem_filter.mpr ⟨mem_univ _,he ▸ hvS⟩,rfl⟩)
set_option maxHeartbeats 1800000 in
noncomputable abbrev qFp (H:xz6 V) (p t n r:ℕ)
  (ht:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*(n+1)-1)+1≤ t)
  (h:qL H (@WQ.qr p t) (n+1) 1):
  qL H (@Wf.qz p) (2*(n+1)) r:=by
 classical
 unfold qL at h
 simp only [Nat.add_sub_cancel] at h
 obtain ⟨F,hF⟩:=h
 let qZ:Fin p ↪ V:=⟨fun i=> F (Sum.inl (Sum.inl i)),by
  intro i j he
  exact Sum.inl.inj (Sum.inl.inj (F.injective he))⟩
 have hlen:(2*(n+1)-1)+1=2*(n+1):=by omega
 rw [← hlen]
 apply Wf.qBa H p (2*(n+1)-1) r qZ
 intro i j hij
 change qAS H.Adj (2*(n+1)-1+1) _ (F (Sum.inl (Sum.inl i))) (F (Sum.inl (Sum.inl j)))
 rw [hlen]
 refine ⟨fun he=> hij (qZ.injective he),?_⟩
 intro S hS hiS hjS
 let T:=(univ:xz5 (qEy p t n)).filter (fun z=> F z∈ S)
 have hT:T.card≤ S.card:=by
  calc
   _=(T.image F).card:=(card_image_of_injective T F.injective).symm
   _≤ S.card:=card_le_card (by
    intro v hv
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hv
    exact (mem_filter.mp hz).2)
 let K:=T.image (qIC p t n)
 let A:=(univ:xz5 (Fin t)).image (fun z=> some z)
 have hA:A.card= t:=by
  dsimp only [A]
  rw [card_image_of_injective _ (fun a b h=> Option.some.inj h)]
  simp only [card_univ,Fintype.card_fin]
 have hsmall:K.card< A.card:=by
  have hh:=card_image_le (s:=T) (f:=qIC p t n)
  rw [hA]
  dsimp only [K]
  omega
 obtain ⟨z,hzA,hzK⟩:=exists_mem_notMem_of_card_lt_card hsmall
 obtain ⟨z,_,rfl⟩:=mem_image.mp hzA
 have havoidI:=qJc F i z S hiS hzK
 have havoidJ:=qJc F j z S hjS hzK
 let P:=path F i z
 let Q:=(path F j z).reverse
 have hchainI:P.IsChain H.Adj:=hF (i,z) 0
 have hchainJ:(path F j z).IsChain H.Adj:=hF (j,z) 0
 have hrel:(fun x y=> H.Adj y x)= H.Adj:=by
  funext x y
  exact propext ⟨fun he=> H.adj_symm he,fun he=> H.adj_symm he⟩
 have hchainQ:Q.IsChain H.Adj:=by
  simpa only [Q,List.isChain_reverse,hrel] using hchainJ
 have hheadP:P.head?= some (F (Sum.inl (Sum.inl i))):=rfl
 have hlastPath:∀ i:Fin p,(path F i z).getLast?= some (F (Sum.inl (Sum.inr z))):=by
  intro i
  unfold path
  rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_append]
  simp
 have hlastP:P.getLast?= some (F (Sum.inl (Sum.inr z))):=hlastPath i
 have hheadQ:Q.head?= some (F (Sum.inl (Sum.inr z))):=by
  simpa only [Q,List.head?_reverse] using hlastPath j
 have hheadJ:(path F j z).head?= some (F (Sum.inl (Sum.inl j))):=rfl
 have hlastQ:Q.getLast?= some (F (Sum.inl (Sum.inl j))):=by
  simpa only [Q,List.getLast?_reverse] using hheadJ
 refine ⟨P.dropLast++Q,WM.qEb P Q (qJd F i z)
   (by simpa only [Q,List.nodup_reverse] using qJd F j z)
   (qJe F i j hij z),
  WM.qBm H.Adj P Q _ hchainI hchainQ hlastP hheadQ,
  WM.qFk P Q _ (by simp [P,path]) hheadP,
  WM.qFl P Q _ hlastQ,?_,?_⟩
 ·
  simp only [List.length_append,List.length_dropLast,P,Q,path,List.length_cons,
   List.length_append,List.length_ofFn,List.length_singleton,List.length_reverse,List.length_nil,Nat.add_sub_cancel,Nat.succ_eq_add_one]
  omega
 ·
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  ·
   exact havoidI v ((List.dropLast_sublist _).subset hv)
  ·
   exact havoidJ v (List.mem_reverse.mp hv)
end Vr
namespace Vs
open Finset W8 WD WH
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qBG (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (K s t copies δ η:ℕ) (hK:0< K) (hδ:0< δ) (hminδ:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (q:ℝ) (hq:0< q)
  (hη:(Fintype.card (Fin s ⊕ Fin t)+
   Fintype.card ((Fin s × Fin t) × Fin copies)*(K-1)+1)+2*K+30≤ η)
  (hlarge:∀ v,4*q*s≤ (degree H.Adj v:ℝ))
  (hbase:∀ u:ℕ,0< u→ u≤ K→∀ v,
   q*((2*q)*((t:ℝ)*qK η u)*(4*q)^s*(s.factorial:ℝ))≤ 
    qI D L (qA v)*qN D L u (qA v))
  (hbudget:∀ N:ℕ,N≤ K+1→
   2*(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*((η:ℝ)/δ)≤ 1/q)
  (hfree:¬ WC.qL H (@WQ.qr s t) K copies):
  ∀ j:ℕ,3≤ j→ j≤ K→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,
    qB H.Adj qA D L j f)≤ 
   2*(∑ f∈ qG H.Adj qA j b,qB H.Adj qA D L j f)/q:=by
 intro j hj hjK b
 let B:=Fintype.card (Fin s ⊕ Fin t)+
  Fintype.card ((Fin s × Fin t) × Fin copies)*(K-1)+1
 by_cases hpar:j%2= K%2
 ·
  let n:=j-2
  let stretch:=(K-j)/2
  have hjn:j= n+2:=by dsimp only [n]; omega
  have hlen:n+2+2*stretch= K:=by dsimp only [n,stretch]; omega
  have hidx:n+1+2*stretch= K-1:=by omega
  have hfree':¬ WC.qL H (@WQ.qr s t)
    ((n+1+2*stretch)+1) copies:=by simpa only [show (n+1+2*stretch)+1= K by omega] using hfree
  rw [hjn]
  apply WX.qBG H qA hcolor δ η hδ hminδ D L hD hL hmin
   n s t copies stretch b q hq (by omega) _ hlarge
   (hbase (n+1) (by omega) (by omega)) (hbudget (n+3) (by omega)) hfree'
  rw [hidx]
  change B+2*((n+2)+2*stretch)+10≤ η
  change B+2*K+30≤ η at hη
  omega
 ·
  let n:=j-3
  let stretch:=(K-(j+1))/2
  have hjn:j= n+3:=by dsimp only [n]; omega
  have hlen:n+4+2*stretch= K:=by dsimp only [n,stretch]; omega
  have hidx:n+3+2*stretch= K-1:=by omega
  have hfree':¬ WC.qL H (@WQ.qr s t)
    ((n+3+2*stretch)+1) copies:=by simpa only [show (n+3+2*stretch)+1= K by omega] using hfree
  rw [hjn]
  apply Wa.qBG H qA hcolor δ η hδ hminδ D L hD hL hmin
   n s t copies stretch b q hq (by omega) _ hlarge
   (hbase (n+1) (by omega) (by omega)) (hbudget (n+4) (by omega)) hfree'
  rw [hidx]
  change B+2*((n+4)+2*stretch)+20≤ η
  change B+2*K+30≤ η at hη
  omega
end Vs
namespace Vt
open Finset W8 WD Vn
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qLn {N:ℕ} (a b:ℕ) (hab:a< b) (hbN:b≤ N)
  (f g:Fin (N+1)→ V):
  qM g a (b-a) (by omega)= qM f a (b-a) (by omega)↔ qBu a b f g:=by
 constructor
 ·
  intro he i hia hib
  let j:Fin (b-a+1):=⟨i.val-a,by omega⟩
  have hh:=congrFun he j
  have hidx:(⟨a+j.val,by have hj:=j.isLt; omega⟩:Fin (N+1))= i:=Fin.ext (by dsimp [j]; omega)
  change g ⟨a+j.val,_⟩= f ⟨a+j.val,_⟩ at hh
  simpa only [hidx] using hh
 ·
  intro he
  funext i
  have hi:=i.isLt
  exact he ⟨a+i.val,by omega⟩ (by dsimp only [Fin.val_mk]; omega) (by dsimp only [Fin.val_mk]; omega)
noncomputable abbrev qFZ {N:ℕ} (a ell:ℕ) (hell:0< ell) (hN:a+ell≤ N)
  (f g:Fin (N+1)→ V):
  qM g a ell hN= qM f a ell hN↔ qBu a (a+ell) f g:=by
 constructor
 ·
  intro he i hia hib
  let j:Fin (ell+1):=⟨i.val-a,by omega⟩
  have hh:=congrFun he j
  have hidx:(⟨a+j.val,by have hj:=j.isLt; omega⟩:Fin (N+1))= i:=
   Fin.ext (by dsimp [j]; omega)
  change g ⟨a+j.val,_⟩= f ⟨a+j.val,_⟩ at hh
  simpa only [hidx] using hh
 ·
  intro he
  funext i
  have hi:=i.isLt
  exact he ⟨a+i.val,by omega⟩ (by dsimp only [Fin.val_mk]; omega)
   (by dsimp only [Fin.val_mk]; omega)
noncomputable def reverse {N:ℕ} (f:Fin (N+1)→ V):Fin (N+1)→ V:=
 fun i=> f i.rev
noncomputable abbrev qCz {N:ℕ} (f:Fin (N+1)→ V):reverse (reverse f)= f:=by
 funext i
 simp only [reverse,Fin.rev_rev]
noncomputable abbrev qHV (N:ℕ):Function.Injective (reverse (V:=V) (N:=N)):=
 Function.LeftInverse.injective qCz
noncomputable abbrev qDj (N a b:ℕ) (hab:a< b) (hbN:b≤ N)
  (f g:Fin (N+1)→ V):
  qBu (N-b) (N-a) (reverse f) (reverse g)↔ qBu a b f g:=by
 constructor
 ·
  intro h i hia hib
  have hi:=i.isLt
  have hh:=h i.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
  simpa only [reverse,Fin.rev_rev] using hh
 ·
  intro h i hia hib
  have hi:=i.isLt
  exact h i.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
noncomputable abbrev qIW (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (N:ℕ) (start:Bool) (f:Fin (N+1)→ V)
  (hf:f∈ WH.qG H.Adj qA N start):
  reverse f∈ WH.qG H.Adj qA N (WZ.qC N start):=by
 obtain ⟨_,hchain,hstart⟩:=mem_filter.mp hf
 have hrel:(fun x y=> H.Adj y x)= H.Adj:=by
  funext x y
  exact propext ⟨fun h=> H.adj_symm h,fun h=> H.adj_symm h⟩
 refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
 ·
  have hh:List.ofFn (reverse f)=(List.ofFn f).reverse:=W8.qCQ f
  rw [hh,List.isChain_reverse,hrel]
  exact hchain
 ·
  have hh:=WZ.qAO H.Adj qA hcolor N f hchain
  simpa only [reverse,Fin.rev_zero,hstart] using hh
noncomputable abbrev qHO (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ v,0< degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (N:ℕ) (hN:0< N) (F:xz5 (Fin (N+1)→ V)):
  (∑ f∈ F.image reverse,qB H.Adj qA D L N f)=
   ∑ f∈ F,qB H.Adj qA D L N f:=by
 rw [Finset.sum_image (qHV N).injOn]
 apply xt3 rfl
 intro f hf
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
 exact qDS H.Adj (by intro x y h; exact H.adj_symm h) qA hd D L hD hL n f
noncomputable abbrev qDJ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (δ η:ℕ) (hδ:0< δ) (hmin:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (N a b:ℕ) (hab:a< b) (hbN:b< N) (start:Bool)
  (p:Fin (N+1)→ V) (F:xz5 (Fin (N+1)→ V)) (hF:F.Nonempty)
  (hsub:F⊆(WH.qG H.Adj qA N start).filter (qBu a b p))
  (hsmall:(F.image (fun f=> f ⟨b+1,by omega⟩)).card≤ η):
  (∑ f∈ F,qB H.Adj qA D L N f)≤ ((η:ℝ)/δ)*
   (∑ f∈(WH.qG H.Adj qA N start).filter (qBu a b p),
    qB H.Adj qA D L N f):=by
 obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show b-a≠0 by omega)
 have hb:b= a+(n+1):=by omega
 obtain ⟨tail,ht⟩:=Nat.exists_eq_succ_of_ne_zero (show N-b≠0 by omega)
 have hN:N= a+(n+1)+(tail+1):=by omega
 subst N
 subst b
 let p':=qM p a (n+1) (by omega)
 have heq:∀ f:Fin (a+(n+1)+(tail+1)+1)→ V,
   qBu a (a+(n+1)) p f↔ Wh.qt a (n+1) (tail+1) f= p':=by
  intro f
  have hh:=qFZ a (n+1) (by omega) (by omega) p f
  simpa only [Wh.qt,p'] using hh.symm
 have hfull:(WH.qG H.Adj qA (a+(n+1)+(tail+1)) start).filter
   (qBu a (a+(n+1)) p)=
   (WH.qG H.Adj qA (a+(n+1)+(tail+1)) start).filter
    (fun f=> Wh.qt a (n+1) (tail+1) f= p'):=by
  ext f
  simp only [mem_filter,heq]
 rw [hfull] at hsub ⊢
 have hcoord:(fun f:Fin (a+(n+1)+(tail+1)+1)→ V=> f ⟨a+(n+1)+1,by omega⟩)=
   (fun f=> Wh.qAB a (n+1) (tail+1) f 0):=by
  funext f
  rfl
 rw [hcoord] at hsmall
 exact Wm.qDz H qA hcolor δ η hδ hmin
  D L hD hL a n tail start p' F hF hsub hsmall
noncomputable abbrev qGI (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (N a b:ℕ) (hab:a< b) (hbN:b≤ N) (start:Bool)
  (p:Fin (N+1)→ V):
  ((WH.qG H.Adj qA N start).filter (qBu a b p)).image reverse=
   (WH.qG H.Adj qA N (WZ.qC N start)).filter
    (qBu (N-b) (N-a) (reverse p)):=by
 ext f
 constructor
 ·
  intro hf
  obtain ⟨g,hg,rfl⟩:=mem_image.mp hf
  obtain ⟨hhom,hagree⟩:=mem_filter.mp hg
  exact mem_filter.mpr ⟨qIW H qA hcolor N start g hhom,
   (qDj N a b hab hbN p g).mpr hagree⟩
 ·
  intro hf
  obtain ⟨hhom,hagree⟩:=mem_filter.mp hf
  have hhom':=qIW H qA hcolor N (WZ.qC N start) f hhom
  rw [Wi.qAi] at hhom'
  have hagree':=(qDj N a b hab hbN p (reverse f)).mp (by
   simpa only [qCz] using hagree)
  exact mem_image.mpr ⟨reverse f,mem_filter.mpr ⟨hhom',hagree'⟩,qCz f⟩
noncomputable abbrev qGa (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (δ η:ℕ) (hδ:0< δ) (hmin:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (N a b:ℕ) (hab:a< b) (hbN:b≤ N) (ha:0< a) (start:Bool)
  (p:Fin (N+1)→ V) (F:xz5 (Fin (N+1)→ V)) (hF:F.Nonempty)
  (hsub:F⊆(WH.qG H.Adj qA N start).filter (qBu a b p))
  (hsmall:(F.image (fun f=> f ⟨a-1,by omega⟩)).card≤ η):
  (∑ f∈ F,qB H.Adj qA D L N f)≤ ((η:ℝ)/δ)*
   (∑ f∈(WH.qG H.Adj qA N start).filter (qBu a b p),
    qB H.Adj qA D L N f):=by
 let F':=F.image reverse
 have hF':F'.Nonempty:=hF.image reverse
 have hsub':F'⊆(WH.qG H.Adj qA N
   (WZ.qC N start)).filter (qBu (N-b) (N-a) (reverse p)):=by
  rw [← qGI H qA hcolor N a b hab hbN start p]
  exact Finset.image_subset_image hsub
 have hcoord:∀ f:Fin (N+1)→ V,
   reverse f ⟨N-a+1,by omega⟩= f ⟨a-1,by omega⟩:=by
  intro f
  apply congrArg f
  apply Fin.ext
  simp only [reverse,Fin.val_rev,Fin.val_mk]
  omega
 have hsmall':(F'.image (fun f=> f ⟨N-a+1,by omega⟩)).card≤ η:=by
  simpa only [F',Finset.image_image,Function.comp_def,hcoord] using hsmall
 have hh:=qDJ H qA hcolor δ η hδ hmin D L hD hL N (N-b) (N-a)
  (by omega) (by omega) (WZ.qC N start) (reverse p) F' hF' hsub' hsmall'
 have hd:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hmin v)
 rw [← qGI H qA hcolor N a b hab hbN start p,
  qHO H qA hd D L hD hL N (by omega),
  qHO H qA hd D L hD hL N (by omega)] at hh
 exact hh
end Vt
namespace Vt
open Finset W8 WD Vn
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
abbrev qAw (N:ℕ):={z:Fin (N+1) × Fin (N+1) × Bool //
 z.1.val< z.2.1.val∧ if z.2.2 then z.2.1.val< N else 0< z.1.val}
noncomputable def key {N:ℕ} (I:qAw N) (f:Fin (N+1)→ V):Fin (N+1)→ Option V:=
 fun j=> if I.val.1.val≤ j.val∧ j.val≤ I.val.2.1.val then some (f j) else none
noncomputable def qCU {N:ℕ} (I:qAw N) (f:Fin (N+1)→ V):V:=
 if h:I.val.2.2= true then f ⟨I.val.2.1.val+1,by have hh:=I.property.2; simp only [h,ite_true] at hh; omega⟩
 else f ⟨I.val.1.val-1,by have hh:=I.val.1.isLt; omega⟩
noncomputable abbrev qGZ {N:ℕ} (I:qAw N) (f g:Fin (N+1)→ V):
  key I g= key I f↔ qBu I.val.1.val I.val.2.1.val f g:=by
 constructor
 ·
  intro h j hja hjb
  have hh:=congrFun h j
  have hj:I.val.1.val≤ j.val∧ j.val≤ I.val.2.1.val:=⟨hja,hjb⟩
  simpa only [key,if_pos hj,Option.some.injEq] using hh
 ·
  intro h
  funext j
  by_cases hj:I.val.1.val≤ j.val∧ j.val≤ I.val.2.1.val
  ·
   simp only [key,if_pos hj,h j hj.1 hj.2]
  ·
   simp only [key,if_neg hj]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAX (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (δ η:ℕ) (hδ:0< δ) (hmin:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L) (N:ℕ) (start:Bool)
  (F:xz5 (Fin (N+1)→ V)) (hFU:F⊆ WH.qG H.Adj qA N start):
  ∃ P⊆ F,
   W0.mass (qB H.Adj qA D L N) F-
    2*((Fintype.card (qAw N):ℝ)*((η:ℝ)/δ)*
     W0.mass (qB H.Adj qA D L N)
      (WH.qG H.Adj qA N start))≤ 
    W0.mass (qB H.Adj qA D L N) P∧
   Rich η P∧
   ∀ f∈ P,qS H.Adj qA D L N F f≤ 
    2*qS H.Adj qA D L N P f:=by
 let U:=WH.qG H.Adj qA N start
 let w:=qB H.Adj qA D L N
 have hw:∀ f,0≤ w f:=fun f=> qP H.Adj qA D L hD hL N (f 0) (Fin.tail f)
 have hbudget:∀ (I:qAw N) (S:xz5 (Fin (N+1)→ V)),S⊆ U→
   ∀ z:Fin (N+1)→ Option V,
   ((S ∩ W0.qb (key I) U z).image (qCU I)).card< η→
   W0.mass w (S ∩ W0.qb (key I) U z)≤ 
    ((η:ℝ)/δ)*W0.mass w (W0.qb (key I) U z):=by
  intro I S hSU z hthin
  let T:=S ∩ W0.qb (key I) U z
  change W0.mass w T≤ _
  by_cases hne:T.Nonempty
  ·
   obtain ⟨p,hp⟩:=hne
   have hkey:key I p= z:=(mem_filter.mp (mem_inter.mp hp).2).2
   have hfull:W0.qb (key I) U z=
     U.filter (qBu I.val.1.val I.val.2.1.val p):=by
    ext g
    simp only [W0.qb,mem_filter]
    rw [← hkey,qGZ]
   have hTsub:T⊆ U.filter (qBu I.val.1.val I.val.2.1.val p):=by
    intro g hg
    have hh:=(mem_inter.mp hg).2
    rwa [hfull] at hh
   rw [hfull]
   change (∑ f∈ T,qB H.Adj qA D L N f)≤ 
    ((η:ℝ)/δ)*(∑ f∈ U.filter (qBu I.val.1.val I.val.2.1.val p),
     qB H.Adj qA D L N f)
   cases hdir:I.val.2.2 with
   | false=>
    have hleft:0< I.val.1.val:=by simpa [hdir] using I.property.2
    have hsmall:(T.image (fun f=> f ⟨I.val.1.val-1,by have hi:=I.val.1.isLt; omega⟩)).card≤ η:=by
     have hh:=Nat.le_of_lt hthin
     change (T.image (qCU I)).card≤ η at hh
     have he:qCU (V:=V) I=(fun f:Fin (N+1)→ V=> f ⟨I.val.1.val-1,by have hi:=I.val.1.isLt; omega⟩):=by
      funext f
      unfold qCU
      rw [dif_neg (by simp [hdir])]
     rwa [he] at hh
    exact qGa H qA hcolor δ η hδ hmin D L hD hL N I.val.1.val I.val.2.1.val
     I.property.1 (by have hi:=I.val.2.1.isLt; omega) hleft start p T ⟨p,hp⟩ hTsub hsmall
   | true=>
    have hright:I.val.2.1.val< N:=by simpa [hdir] using I.property.2
    have hsmall:(T.image (fun f=> f ⟨I.val.2.1.val+1,by omega⟩)).card≤ η:=by
     have hh:=Nat.le_of_lt hthin
     change (T.image (qCU I)).card≤ η at hh
     have he:qCU (V:=V) I=(fun f:Fin (N+1)→ V=> f ⟨I.val.2.1.val+1,by omega⟩):=by
      funext f
      unfold qCU
      rw [dif_pos (by simp [hdir])]
     rwa [he] at hh
    exact qDJ H qA hcolor δ η hδ hmin D L hD hL N I.val.1.val I.val.2.1.val
     I.property.1 hright start p T ⟨p,hp⟩ hTsub hsmall
  ·
   rw [not_nonempty_iff_eq_empty.mp hne]
   simpa only [W0.mass,sum_empty] using xt5
    (div_nonneg (xt0 _) (by exact_mod_cast hδ.le))
    (W0.qBM hw _)
 obtain ⟨P,hPF,hmass,hstable,hhalf⟩:=Vo.qAX
  (fun _:qAw N=> Fin (N+1)→ Option V) U F hFU w hw
  (fun f=> (f 0,f (Fin.last N))) key qCU η δ hδ hbudget
 refine ⟨P,hPF,hmass,?_,?_⟩
 ·
  intro f hf a b hab hbN i hi
  have haN:a< N+1:=by omega
  have hbN':b< N+1:=by omega
  rcases hi with hi|hi
  ·
   let I:qAw N:=⟨(⟨a,haN⟩,⟨b,hbN'⟩,false),hab,by simp only [Bool.false_eq_true,ite_false,Fin.val_mk]; omega⟩
   have hcoord:qCU I=(fun g:Fin (N+1)→ V=> g i):=by
    funext g
    dsimp only [qCU,I]
    rw [dif_neg (by decide)]
    apply congrArg g
    apply Fin.ext
    dsimp only [Fin.val_mk]
    omega
   have hfilter:P.filter (fun g=> key I g= key I f)= qb P a b f:=by
    ext g
    simp only [qb,mem_filter,qGZ,I]
   have hh:=hstable I f hf
   rw [hcoord,hfilter] at hh
   exact hh
  ·
   let I:qAw N:=⟨(⟨a,haN⟩,⟨b,hbN'⟩,true),hab,by have hii:=i.isLt; simp only [ite_true,Fin.val_mk]; omega⟩
   have hcoord:qCU I=(fun g:Fin (N+1)→ V=> g i):=by
    funext g
    dsimp only [qCU,I]
    rw [dif_pos rfl]
    apply congrArg g
    apply Fin.ext
    dsimp only [Fin.val_mk]
    omega
   have hfilter:P.filter (fun g=> key I g= key I f)= qb P a b f:=by
    ext g
    simp only [qb,mem_filter,qGZ,I]
   have hh:=hstable I f hf
   rw [hcoord,hfilter] at hh
   exact hh
 ·
  intro f hf
  have hh:=hhalf (f 0,f (Fin.last N)) ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩
  simpa only [W0.mass,W0.qb,Prod.mk.injEq,qS] using hh
noncomputable abbrev qHB (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (δ η:ℕ) (hδ:0< δ) (hminδ:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (n:ℕ) (start:Bool) (hη:2*(n+3)< η):
  let F:=WO.qX H.Adj qA D L η (n+2) start
  ∃ P⊆ F,
   W0.mass (qB H.Adj qA D L (n+2)) F-
    2*((Fintype.card (qAw (n+2)):ℝ)*((η:ℝ)/δ)*
     W0.mass (qB H.Adj qA D L (n+2))
      (WH.qG H.Adj qA (n+2) start))≤ 
    W0.mass (qB H.Adj qA D L (n+2)) P∧
   Rich η P∧ W4.qAh η P {0,Fin.last (n+2)}:=by
 let F:=WO.qX H.Adj qA D L η (n+2) start
 have hd:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hminδ v)
 have hgood:F⊆ qE H.Adj qA D L η (n+2):=
  fun f hf=> (mem_filter.mp (mem_filter.mp hf).1).1
 have hhom:F⊆ WH.qG H.Adj qA (n+2) start:=by
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,
   ((qa H.Adj qA D L η (n+2) f).mp (hgood hf)).2.1,(mem_filter.mp hf).2⟩
 obtain ⟨P,hPF,hmass,hrich,hhalf⟩:=qAX H qA hcolor δ η hδ hminδ D L hD hL (n+2) start F hhom
 have hheavy:∀ f∈ F,qK η (n+2)≤ qS H.Adj qA D L (n+2) F f:=by
  intro f hf
  have heq:=WO.qBp H.Adj qA D L (n+2)
   (qg H.Adj qA D L η (n+2)) f start (mem_filter.mp hf).2
  change qS H.Adj qA D L (n+2) F f=_ at heq
  rw [heq]
  exact qBU H.Adj qA D L η (n+2) f (mem_filter.mp hf).1
 have hFresh:=WO.qBY H.Adj qA hd D L hD hL hmin
  η n hη F P hgood hPF hheavy hhalf
 exact ⟨P,hPF,hmass,hrich,by simpa only [WH.qV] using hFresh⟩
end Vt
namespace Vu
open Finset
open scoped Classical
variable {V A:Type*} [xz4 V] [xz1 V] [xz4 A] [xz1 A]
noncomputable def qx (endpoint:A→ V) (w:A→ ℝ) (v:V) (a:A):ℝ:=
 if endpoint a= v then w a else 0
noncomputable abbrev qLg (endpoint:A→ V) (w:A→ ℝ) (S:xz5 V)
  (hsupport:∀ a,w a≠0→ endpoint a∈ S):
  (∑ v∈ S,∑ a,qx endpoint w v a)=∑ a,w a:=by
 rw [Finset.sum_comm]
 apply xt3 rfl
 intro a ha
 by_cases hw:w a=0
 ·
  simp only [qx,hw,ite_self,sum_const_zero]
 ·
  have hm:=hsupport a hw
  simp [qx,hm]
noncomputable abbrev qLp (q a:V→ ℝ) (S:xz5 V) (hq:∀ v∈ S,0< q v):
  (∑ v∈ S,a v)^2≤ (∑ v∈ S,q v*(a v)^2)*(∑ v∈ S,1/q v):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
  (fun v hv=> xt5 (hq v hv).le (sq_nonneg _))
  (fun v hv=> (one_div_pos.mpr (hq v hv)).le)
 intro v hv
 have he:(q v*(a v)^2)*(1/q v)=(a v)^2:=by
  field_simp [ne_of_gt (hq v hv)]<;> ring
 exact he.ge
noncomputable abbrev qGf (endpoint:A→ V) (w:A→ ℝ) (hw:∀ a,0≤ w a)
  (S:xz5 V) (hsupport:∀ a,w a≠0→ endpoint a∈ S)
  (q:V→ ℝ) (hq:∀ v∈ S,0< q v)
  (G:V→ xz6 A) (N:ℕ)
  (hclique:∀ v∈ S,∀ T:xz5 A,(G v).IsClique (T:Set A)→ T.card≤ N):
  (∑ a,w a)^2≤ 
   ((N:ℝ)*(∑ v∈ S,q v*W6.qy (G v).Adj (qx endpoint w v)))*
    (∑ v∈ S,1/q v):=by
 have hf:∀ v a,0≤ qx endpoint w v a:=by
  intro v a
  unfold qx
  split_ifs
  ·
   exact hw a
  ·
   exact le_refl 0
 have hT:∀ v∈ S,(∑ a,qx endpoint w v a)^2≤ 
   (N:ℝ)*W6.qy (G v).Adj (qx endpoint w v):=by
  intro v hv
  apply W6.qJt (G v).Adj (by intro x y h; exact (G v).adj_symm h)
   (fun x=> (G v).irrefl) N _ (qx endpoint w v) (hf v)
  intro T hT
  apply hclique v hv T
  intro x hx y hy hxy
  exact hT x hx y hy hxy
 have hsum:(∑ v∈ S,q v*(∑ a,qx endpoint w v a)^2)≤ 
   (N:ℝ)*(∑ v∈ S,q v*W6.qy (G v).Adj (qx endpoint w v)):=by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro v hv
  have hh:=xt1 (hT v hv) (hq v hv).le
  nlinarith only [hh]
 rw [← qLg endpoint w S hsupport]
 exact (qLp q (fun v=> ∑ a,qx endpoint w v a) S hq).trans
  (xt2 hsum (xt4 (fun v hv=> (one_div_pos.mpr (hq v hv)).le)))
end Vu
namespace Vv
open Finset W8 WI Vp
open scoped Classical
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def qBC (G A:xz6 V):{n:ℕ}→ V→ V→(Fin n→ V)→ Prop
 | 0,_,_,_=> True
 | n+1,u,v,f=> (G.Adj v (f 0)∧ f 0≠u∧¬A.Adj u (f 0))∧
   qBC G A v (f 0) (Fin.tail f)
noncomputable abbrev qKv (H G A:xz6 V) [xz2 H.Adj]
  (hGH:G≤ H) (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hd:∀ v,0< degree H.Adj v) (n:ℕ) (u v:V) (huv:G.Adj u v) (f:Fin n→ V):
  word (qCw H G A qA D L) u v f=
   if qBC G A u v f then
    qB H.Adj qA D L (n+1) (Fin.cons u (Fin.cons v f)) else 0:=by
 induction n generalizing u v with
 | zero=>
  simp only [word,qBC,ite_true,qB,Fin.cons_zero,Fin.tail_cons,
   qR,if_pos (hGH huv)]
  have hd':(degree H.Adj v:ℝ)≠0:=by exact_mod_cast ne_of_gt (hd v)
  have hs:qI D L (qA v)≠0:=ne_of_gt (qf D L hD hL _)
  field_simp [hd',hs]
 | succ n ih=>
  have hH:=hGH huv
  by_cases hstep:G.Adj v (f 0)∧ f 0≠u∧¬A.Adj u (f 0)
  ·
   rw [word,qCw,if_pos hstep,ih v (f 0) hstep.1]
   by_cases ht:qBC G A v (f 0) (Fin.tail f)
   ·
    have hfull:qBC G A u v f:=⟨hstep,ht⟩
    rw [if_pos ht,if_pos hfull]
    simp only [qB,Fin.cons_zero,Fin.tail_cons,qR,if_pos hH]
   ·
    have hn:¬ qBC G A u v f:=fun h=> ht h.2
    simp only [if_neg ht,if_neg hn,mul_zero]
  ·
   have hn:¬ qBC G A u v f:=fun h=> hstep h.1
   simp only [word,qCw,if_neg hstep,zero_mul,if_neg hn]
noncomputable abbrev qHf (G A:xz6 V) (n:ℕ) (u v:V) (huv:G.Adj u v)
  (f:Fin n→ V) (hf:qBC G A u v f):
  (List.ofFn (Fin.cons u (Fin.cons v f))).IsChain G.Adj:=by
 induction n generalizing u v with
 | zero=> simp only [List.ofFn_succ,List.ofFn_zero,List.isChain_cons_cons,List.isChain_singleton,and_true]; exact huv
 | succ n ih=>
  rw [List.ofFn_cons,List.ofFn_cons,List.isChain_cons_cons]
  refine ⟨huv,?_⟩
  have hh:=ih v (f 0) hf.1.1 (Fin.tail f) hf.2
  simpa only [Fin.cons_self_tail,List.ofFn_cons] using hh
noncomputable abbrev qHq (D L:ℝ) (hD:D≠0) (hL:L≠0) (n:ℕ) (b:Bool):
  qJ D L n (!b)= qN D L (n+1) b:=by
 induction n generalizing b with
 | zero=> simpa only [qJ] using (qDX D L hD hL b).symm
 | succ n ih=>
  have hh:=ih (!b)
  simp only [Bool.not_not] at hh
  simpa only [qJ,qN,Bool.not_not] using
   congrArg (fun z=> qI D L (!b)*z) hh
noncomputable def qAR (G A:xz6 V) (n:ℕ) (f:Fin (n+2)→ V):Prop:=
 G.Adj (f 0) (Fin.tail f 0)∧
  qBC G A (f 0) (Fin.tail f 0) (Fin.tail (Fin.tail f))
noncomputable def qDY (G A:xz6 V) (qA:V→ Bool) (n:ℕ) (b:Bool):
  xz5 (Fin (n+2)→ V):=univ.filter (fun f=> qA (f 0)= b∧ qAR G A n f)
noncomputable abbrev qLB (H G A:xz6 V) [xz2 H.Adj]
  (hGH:G≤ H) (qA:V→ Bool) (D L:ℝ) (hD:0< D) (hL:0< L)
  (hd:∀ v,0< degree H.Adj v) (n:ℕ) (b:Bool):
  (∑ f∈ qDY G A qA n b,qB H.Adj qA D L (n+1) f)=
   ∑ u∈ univ.filter (fun u=> qA u= b),∑ v,
    if G.Adj u v then ∑ f:Fin n→ V,word (qCw H G A qA D L) u v f else 0:=by
 unfold qDY
 rw [Finset.sum_filter,W1.qBV,Finset.sum_filter]
 apply xt3 rfl
 intro u hu
 simp only [Fin.cons_zero]
 by_cases hcol:qA u= b
 ·
  simp only [if_pos hcol,true_and]
  rw [W1.qBV]
  apply xt3 rfl
  intro v hv
  simp only [qAR,Fin.cons_zero,Fin.tail_cons,hcol,true_and]
  by_cases huv:G.Adj u v
  ·
   simp only [huv,true_and,if_pos huv]
   apply xt3 rfl
   intro f hf
   exact (qKv H G A hGH qA D L hD hL hd n u v huv f).symm
  ·
   simp only [huv,false_and,ite_false,sum_const_zero]
 ·
  simp only [hcol,false_and,ite_false,sum_const_zero]
noncomputable abbrev qBd (G:xz6 V) [xz2 G.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,G.Adj x y→ qA y=!qA x) (b:Bool):
  (∑ u∈ univ.filter (fun u=> qA u= b),(degree G.Adj u:ℝ))=
   ((Vm.qAZ G).card:ℝ):=by
 have hbal:=WV.qAj G qA hcolor b
 have hsplit:(∑ u∈ univ.filter (fun u=> qA u= b),(degree G.Adj u:ℝ))+
   (∑ u∈ univ.filter (fun u=> qA u=!b),(degree G.Adj u:ℝ))=
   ∑ u,(degree G.Adj u:ℝ):=by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply xt3 rfl
  intro u hu
  cases hcu:qA u<;> cases b<;> simp only [hcu,Bool.not_true,Bool.not_false,
   Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,ite_true,ite_false,zero_add,add_zero]
 have hNat:(∑ u,degree G.Adj u)=2*(Vm.qAZ G).card:=by
  simpa only [Vp.qHn] using Vm.qJG G
 have hreal:(∑ u,(degree G.Adj u:ℝ))=2*((Vm.qAZ G).card:ℝ):=by
  exact_mod_cast hNat
 linarith only [hbal,hsplit,hreal]
noncomputable abbrev qHD (H G A:xz6 V) [xz2 H.Adj]
  (hGH:G≤ H) (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hd:∀ v,0< degree H.Adj v) (q:ℕ) (hq:0< q)
  (hcore:∀ v x,G.Adj v x→ Vm.deg H v≤ 
   16*q*(Vm.next G A v x).card) (n:ℕ) (b:Bool):
  (1/(16*(q:ℝ)))^n*qN D L (n+1) b*((Vm.qAZ G).card:ℝ)≤ 
   ∑ f∈ qDY G A qA n b,qB H.Adj qA D L (n+1) f:=by
 rw [qLB H G A hGH qA D L hD hL hd]
 have hc:0≤ (1/(16*(q:ℝ)))^n*qN D L (n+1) b:=
  xt5 (pow_nonneg (by positivity) _) (qBE D L hD hL _ _).le
 calc
  _=∑ u∈ univ.filter (fun u=> qA u= b),∑ v,
    if G.Adj u v then (1/(16*(q:ℝ)))^n*qN D L (n+1) b else 0:=by
   rw [← qBd G qA (fun x y h=> hcolor x y (hGH h)) b,Finset.mul_sum]
   apply xt3 rfl
   intro u hu
   rw [← Finset.sum_filter]
   simp only [sum_const,nsmul_eq_mul,degree]
   ring
  _≤ _:=by
   apply sum_le_sum
   intro u hu
   apply sum_le_sum
   intro v hv
   by_cases huv:G.Adj u v
   ·
    simp only [if_pos huv]
    have hh:=qIe H G A qA hcolor hGH D L hD hL q hq hd hcore n u v huv
    have hcv:qA v=!b:=by rw [hcolor u v (hGH huv),(mem_filter.mp hu).2]
    simpa only [hcv,qHq D L (ne_of_gt hD) (ne_of_gt hL)] using hh
   ·
    simp only [if_neg huv,le_refl]
end Vv
namespace Vw
open Finset WP
open scoped Classical
variable {V X:Type} [xz4 V] [xz1 V] [xz1 X]
noncomputable def qn (H:xz6 V) (n B:ℕ):xz6 V where
 Adj:=qAS H.Adj n B
 symm:=⟨by
  intro x y h
  exact Wf.qIA H.Adj
   (by intro x y h; exact H.adj_symm h) n B x y h⟩
 loopless:=⟨by intro x h; exact h.1 rfl⟩
noncomputable abbrev qLA (H:xz6 V) (p n r B:ℕ)
  (hB:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*n+1≤ B)
  (hfree:¬ WC.qL H (@Wf.qz p) (n+1) r):
  ∀ T:xz5 V,T.card= p→¬(qn H (n+1) B).IsClique (T:Set V):=by
 intro T hT hcl
 obtain ⟨qZ,hbranch⟩:=WQ.qBQ T p (by omega)
 apply hfree
 apply Wf.qBa H p n r qZ
 intro i j hij
 apply Wf.qIS H.Adj (n+1) _ B hB
 exact hcl (hbranch i) (hbranch j) (fun he=> hij (qZ.injective he))
noncomputable abbrev qEj (H:xz6 V) (p k r B Q:ℕ) (hk:0< k)
  (hB:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*k-1)+1+2*k≤ B)
  (hQ:B+p+3≤ Q)
  (hfree:¬ WC.qL H (@Wf.qz p) (2*k) r):
  ∀ T:xz5 V,T.card= Q→¬(qn H 2 B).IsClique (T:Set V):=by
 intro T hT hcl
 apply Vk.qFS H p k r hk hfree B hB T
  (by omega)
 intro x hx y hy hxy
 exact hcl hx hy hxy
noncomputable abbrev qKG (G:xz6 X) (p q:ℕ) (hpq:p≤ q)
  (hfree:∀ T:xz5 X,T.card= p→¬G.IsClique (T:Set X)):
  ∀ T:xz5 X,T.card= q→¬G.IsClique (T:Set X):=by
 intro T hT hcl
 obtain ⟨S,hST,hS⟩:=Finset.exists_subset_card_eq (show p≤ T.card by omega)
 apply hfree S hS
 intro x hx y hy hxy
 exact hcl (hST hx) (hST hy) hxy
noncomputable abbrev qJE (G:xz6 V) (f:X→ V) (q:ℕ)
  (hfree:∀ T:xz5 V,T.card= q→¬G.IsClique (T:Set V)):
  ∀ T:xz5 X,T.card= q→¬(G.comap f).IsClique (T:Set X):=by
 intro T hT hcl
 have hinj:Set.InjOn f (T:Set X):=by
  intro x hx y hy he
  by_contra hxy
  have hh:G.Adj (f x) (f y):=hcl hx hy hxy
  rw [he] at hh
  exact G.irrefl hh
 have hcard:(T.image f).card= q:=(Finset.card_image_of_injOn hinj).trans hT
 apply hfree (T.image f) hcard
 intro x hx y hy hxy
 obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
 obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
 exact hcl hu hv (fun he=> hxy (congrArg f he))
end Vw
namespace Vx
open Finset W8 WD
open scoped Classical
variable {V:Type*} [xz4 V] [xz1 V]
noncomputable def join (k:ℕ) (f g:Fin (k+1)→ V) (i:Fin (2*k+1)):V:=
 if hi:i.val≤ k then f ⟨i.val,by omega⟩
 else g ⟨2*k-i.val,by have hidx:=i.isLt; omega⟩
noncomputable abbrev qGT (k:ℕ) (f g:Fin (k+1)→ V):
  qM (join k f g) 0 k (by omega)= f:=by
 funext i
 have hi:=i.isLt
 unfold qM join
 dsimp only [Fin.val_mk]
 rw [dif_pos (by omega)]
 apply congrArg f
 apply Fin.ext
 simp only [Fin.val_mk,Nat.zero_add]
noncomputable abbrev qFY (k:ℕ) (f g:Fin (k+1)→ V) (hend:f (Fin.last k)= g (Fin.last k)):
  qM (join k f g) k k (by omega)=(fun i=> g i.rev):=by
 funext i
 have hi:=i.isLt
 unfold qM join
 dsimp only [Fin.val_mk]
 split_ifs with h
 ·
  have he:(⟨k+i.val,by omega⟩:Fin (k+1))= Fin.last k:=Fin.ext (by dsimp only [Fin.val_mk,Fin.val_last]; omega)
  rw [he,hend]
  apply congrArg g
  apply Fin.ext
  simp only [Fin.val_last,Fin.val_rev]
  omega
 ·
  apply congrArg g
  apply Fin.ext
  simp only [Fin.val_mk,Fin.val_rev]
  omega
noncomputable abbrev qHt (k:ℕ) (f g f' g':Fin (k+1)→ V)
  (hend:f (Fin.last k)= g (Fin.last k)) (hend':f' (Fin.last k)= g' (Fin.last k))
  (he:join k f g= join k f' g'):f= f'∧ g= g':=by
 have hf:=congrArg (fun p:Fin (2*k+1)→ V=> qM p 0 k (by omega)) he
 rw [qGT,qGT] at hf
 have hg:=congrArg (fun p:Fin (2*k+1)→ V=> qM p k k (by omega)) he
 rw [qFY k f g hend,qFY k f' g' hend'] at hg
 refine ⟨hf,?_⟩
 funext i
 have hh:=congrFun hg i.rev
 simpa only [Fin.rev_rev] using hh
noncomputable abbrev qLI (k:ℕ) (p:Fin (2*k+1)→ V):
  List.ofFn p=(List.ofFn (qM p 0 k (by omega))).dropLast++
   List.ofFn (qM p k k (by omega)):=by
 apply List.ext_getElem
 ·
  simp only [List.length_append,List.length_dropLast,List.length_ofFn]
  omega
 ·
  intro i hi hj
  simp only [List.getElem_ofFn,List.getElem_append,List.length_dropLast,List.length_ofFn]
  by_cases hik:i< k
  ·
   simp only [show i< (k+1)-1 by omega,ite_true,List.getElem_dropLast,List.getElem_ofFn,qM]
   apply congrArg p
   apply Fin.ext
   simp only [Fin.val_mk,Nat.zero_add]
  ·
   simp only [show ¬i< (k+1)-1 by omega,ite_false,List.getElem_ofFn,qM]
   apply congrArg p
   apply Fin.ext
   simp only [Fin.val_mk]
   omega
noncomputable abbrev qKS (k:ℕ) (f g:Fin (k+1)→ V) (hend:f (Fin.last k)= g (Fin.last k)):
  List.ofFn (join k f g)=(List.ofFn f).dropLast++(List.ofFn g).reverse:=by
 rw [qLI,qGT,qFY k f g hend,qCQ]
noncomputable abbrev qJS (k:ℕ) (f g:Fin (k+1)→ V):join k f g 0= f 0:=by
 unfold join
 rw [dif_pos (by simp)]
 apply congrArg f
 apply Fin.ext
 simp only [Fin.val_mk,Fin.val_zero]
noncomputable abbrev qMA (k:ℕ) (hk:0< k) (f g:Fin (k+1)→ V):
  join k f g (Fin.last (2*k))= g 0:=by
 unfold join
 rw [dif_neg (by dsimp only [Fin.val_last]; omega)]
 apply congrArg g
 apply Fin.ext
 simp only [Fin.val_mk,Fin.val_last,Fin.val_zero,Nat.sub_self]
noncomputable abbrev qLD (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ v,0< degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L) (k:ℕ) (hk:0< k)
  (f g:Fin (k+1)→ V) (hend:f (Fin.last k)= g (Fin.last k)):
  qB H.Adj qA D L (2*k) (join k f g)=
   (qI D L (qA (f (Fin.last k)))/(degree H.Adj (f (Fin.last k)):ℝ))*
    qB H.Adj qA D L k f*qB H.Adj qA D L k g:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
 let q:=fun v:V=> qI D L (qA v)/(degree H.Adj v:ℝ)
 let revg:Fin (n+1+1)→ V:=fun i=> g i.rev
 have hr:List.ofFn revg=(List.ofFn g).reverse:=qCQ g
 have hnat:qD H.Adj q (List.ofFn revg)= qD H.Adj q (List.ofFn g):=by
  rw [hr]
  exact qAW H.Adj (by intro x y h; exact H.adj_symm h) q _
 have hmid:revg 0= f (Fin.last (n+1)):=by
  simpa only [revg,Fin.rev_zero] using hend.symm
 rw [WN.qAM H.Adj qA hd D L hD hL (2*(n+1)) (by omega),
  WN.qAM H.Adj qA hd D L hD hL (n+1) (by omega),
  WN.qAM H.Adj qA hd D L hD hL (n+1) (by omega),
  qKS (n+1) f g hend,← hr]
 change qD H.Adj q ((List.ofFn f).dropLast++List.ofFn revg)=
  q (f (Fin.last (n+1)))*qD H.Adj q (List.ofFn f)*qD H.Adj q (List.ofFn g)
 rw [← hnat,WC.qAa n f,WC.qAa n revg,hmid]
 have htail:(List.ofFn (fun j:Fin n=> f ⟨j.val+1,by omega⟩)++[f (Fin.last (n+1))])≠[]:=by simp
 rw [List.dropLast_cons_of_ne_nil htail,List.dropLast_concat]
 simp only [List.cons_append]
 simpa only [List.append_assoc,List.cons_append] using WE.qDx H.Adj q
  (f 0) (f (Fin.last (n+1))) (revg (Fin.last (n+1)))
  (List.ofFn (fun j:Fin n=> f ⟨j.val+1,by omega⟩))
  (List.ofFn (fun j:Fin n=> revg ⟨j.val+1,by omega⟩))
noncomputable abbrev qLH (k j a:ℕ) (hkj:k< j) (hj:j≤ 2*k) (ha:a+j≤ 2*k)
  (f g:Fin (k+1)→ V):
  let p:=qM (join k f g) a j ha
  p ⟨2*k-j-a,by omega⟩= f ⟨2*k-j,by omega⟩∧
   p ⟨j-a,by omega⟩= g ⟨2*k-j,by omega⟩:=by
 dsimp only [qM,join]
 constructor
 ·
  rw [dif_pos (by (try dsimp only [Fin.val_mk]); omega)]
  apply congrArg f
  apply Fin.ext
  dsimp only [Fin.val_mk]
  omega
 ·
  rw [dif_neg (by (try dsimp only [Fin.val_mk]); omega)]
  apply congrArg g
  apply Fin.ext
  dsimp only [Fin.val_mk]
  omega
noncomputable abbrev qGi (H:xz6 V) (k j a η B:ℕ)
  (hkj:k< j) (hj:j≤ 2*k) (ha:a+j≤ 2*k)
  (F:xz5 (Fin (j+1)→ V)) (hR:Vn.Rich η F)
  (hfresh:W4.qAh η F {0,Fin.last j})
  (hcopy:∀ p∈ F,Function.Injective p∧(List.ofFn p).IsChain H.Adj)
  (hlarge:B+j+1≤ η) (f g:Fin (k+1)→ V)
  (hp:qM (join k f g) a j ha∈ F):
  WP.qAS H.Adj (2*k) B
   (f ⟨2*k-j,by omega⟩) (g ⟨2*k-j,by omega⟩):=by
 let p:=qM (join k f g) a j ha
 have hh:=Vq.qMN H.Adj (by intro x y h; exact H.adj_symm h)
  j η B F hR hfresh hcopy hlarge (2*k-j-a) (j-a) (by omega) (by omega) p hp
 have hlen:(2*k-j-a)+j+(j-(j-a))=2*k:=by omega
 rw [hlen] at hh
 have hpoints:=qLH k j a hkj hj ha f g
 change p ⟨2*k-j-a,_⟩=_∧ p ⟨j-a,_⟩=_ at hpoints
 simpa only [hpoints.1,hpoints.2] using hh
end Vx
namespace Vy
open Finset W8 WD WZ
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qJJ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (hd:∀ v,0< degree H.Adj v) (D L:ℝ) (hD:0< D) (hL:0< L)
  (d:ℝ) (hdp:0< d) (hmin:∀ v,d≤ (degree H.Adj v:ℝ))
  (η n:ℕ) (hn:0< n) (start:Bool)
  (F:xz5 (Fin (n+1)→ V)) (hF:F⊆ WH.qG H.Adj qA n start)
  (B:(j:ℕ)→ Bool→ xz5 (Fin (j+1)→ V))
  (ε γ:ℝ) (hε:0≤ ε) (hγ:0< γ)
  (hBsub:∀ j,0< j→ j≤ n→∀ b,B j b⊆ WO.qX H.Adj qA D L η j b)
  (hBsmall:∀ j,0< j→ j≤ n→∀ b,
   (∑ p∈ B j b,qB H.Adj qA D L j p)≤ 
    ε*(∑ p∈ WH.qG H.Adj qA j b,qB H.Adj qA D L j p))
  (hcoverB:∀ f∈ F,Function.Injective f→∀ j a (hj:0< j) (haj:a+j≤ n),
   qM f a j haj∈ WO.qX H.Adj qA D L η j (qC a start)→
    qM f a j haj∈ B j (qC a start))
  (hlower:γ*(∑ f∈ WH.qG H.Adj qA n start,
   qB H.Adj qA D L n f)≤ ∑ f∈ F,qB H.Adj qA D L n f)
  (herror:((n:ℝ)*n/d)+(((n+1:ℕ):ℝ)^2)*ε≤ γ/2)
  (X:xz5 V) (hX:∀ f∈ F,f 0∈ X∧ f (Fin.last n)∈ X):
  (∑ f∈ WH.qG H.Adj qA n start,qB H.Adj qA D L n f)≤ 
   (2/γ)*(X.card:ℝ)^2*qK η n:=by
 let w:=qB H.Adj qA D L n
 let T:=∑ f∈ WH.qG H.Adj qA n start,w f
 let P:=F.filter (fun f=> Function.Injective f∧
  ¬qAH H.Adj qA D L η n (qE H.Adj qA D L η n) f)
 let C:=F.filter (fun f=> ¬Function.Injective f)
 let Lgt:=F.filter (fun f=> f∈ WS.qs H.Adj qA D L η n)
 let I:=Fin (n+1) × Fin (n+1)
 let E:I→ xz5 (Fin (n+1)→ V):=fun i=>
  if h:0< i.1.val∧ i.2.val+i.1.val≤ n then
   F.filter (fun f=> qM f i.2.val i.1.val h.2∈ B i.1.val (qC i.2.val start))
  else ∅
 have hw:∀ f,0≤ w f:=fun f=> qP H.Adj qA D L hD hL n (f 0) (Fin.tail f)
 have hT:0≤ T:=xt4 (fun f hf=> hw f)
 have hE:∀ i:I,(∑ f∈ E i,w f)≤ ε*T:=by
  intro i
  dsimp only [E]
  split_ifs with hi
  ·
   rcases i with ⟨⟨j,hjN⟩,⟨a,haN⟩⟩
   change 0< j∧ a+j≤ n at hi
   cases j with
   | zero=> omega
   | succ j=>
    obtain ⟨tail,hfull⟩:∃ tail,n= a+(j+1)+tail:=⟨n-(a+(j+1)),by omega⟩
    subst n
    apply Wi.qBH H qA hcolor hd D L hD hL
     a j tail start (qC a start) rfl
     (F.filter (fun f=> qM f a (j+1) hi.2∈ B (j+1) (qC a start)))
     (B (j+1) (qC a start))
    ·
     intro f hf
     exact (mem_filter.mp hf).2
    ·
     intro p hp
     have hh:=hBsub (j+1) (by omega) (by omega) (qC a start) hp
     have hgood:=(mem_filter.mp (mem_filter.mp hh).1).1
     exact ((qa H.Adj qA D L η (j+1) p).mp hgood).2.1
    ·
     intro p hp
     exact (mem_filter.mp (hBsub (j+1) (by omega) (by omega) (qC a start) hp)).2
    ·
     exact hBsmall (j+1) (by omega) (by omega) (qC a start)
  ·
   simpa only [sum_empty] using xt5 hε hT
 have hcover:∀ f∈ P,∃ i:I,f∈ E i:=by
  intro f hf
  obtain ⟨hfF,hfinj,hnot⟩:=mem_filter.mp hf
  obtain ⟨_,hchain,hstart⟩:=mem_filter.mp (hF hfF)
  obtain ⟨j,a,haj,hj,hheavy⟩:=qBX H.Adj qA D L η n f hfinj hchain hn hnot
  have hc:qA (qM f a j haj 0)= qC a start:=by
   have hh:=qDP H.Adj qA hcolor n f hchain ⟨a,by omega⟩
   rw [hstart] at hh
   have hidx:qM f a j haj 0= f ⟨a,by omega⟩:=congrArg f (Fin.ext (by simp [qM]))
   rwa [hidx]
  have hB:=hcoverB f hfF hfinj j a hj haj (mem_filter.mpr ⟨hheavy,hc⟩)
  let i:I:=(⟨j,by omega⟩,⟨a,by omega⟩)
  refine ⟨i,?_⟩
  dsimp only [E]
  rw [dif_pos (show 0< i.1.val∧ i.2.val+i.1.val≤ n from ⟨hj,haj⟩)]
  exact mem_filter.mpr ⟨hfF,hB⟩
 have hP:(∑ f∈ P,w f)≤ (((n+1:ℕ):ℝ)^2)*ε*T:=by
  have hh:=Wn.qDk w hw P E (ε*T) hE hcover
  simpa only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two,mul_assoc] using hh
 have hCsub:C⊆ VG.qFg qA n start:=by
  intro f hf
  obtain ⟨hfF,hnot⟩:=mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hF hfF)).2.2,hnot⟩
 have hC:(∑ f∈ C,w f)≤ T*((n:ℝ)*n/d):=by
  have hh:=VG.qHk H.Adj qA hcolor hd D L hD hL d hdp hmin n start
  rw [← WV.qu H.Adj qA hcolor hd D L hD hL] at hh
  exact (sum_le_sum_of_subset_of_nonneg hCsub (fun f hf hn=> hw f)).trans hh
 have hsum:(∑ f∈ F,w f)≤ (∑ f∈ Lgt,w f)+(∑ f∈ C,w f)+(∑ f∈ P,w f):=by
  simp only [Lgt,C,P,Finset.sum_filter,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro f hf
  have hLight:f∈ WS.qs H.Adj qA D L η n↔
    qAH H.Adj qA D L η n (qE H.Adj qA D L η n) f:=by
   unfold WS.qs
   exact Finset.mem_filter
  by_cases hl:f∈ WS.qs H.Adj qA D L η n
  ·
   have hl':=hLight.mp hl
   have hi:=((qa H.Adj qA D L η n f).mp hl'.1).1
   simp only [if_pos hl,hi,hl',true_and,not_true_eq_false,and_false,ite_false,add_zero,le_refl]
  ·
   have hl':¬qAH H.Adj qA D L η n (qE H.Adj qA D L η n) f:=
    fun h=> hl (hLight.mpr h)
   by_cases hi:Function.Injective f
   ·
    simp only [if_neg hl,hi,hl',not_true_eq_false,not_false_eq_true,true_and,
     ite_true,ite_false,zero_add,le_refl]
   ·
    simp only [if_neg hl,hi,not_false_eq_true,false_and,ite_true,ite_false,
     zero_add,add_zero,le_refl]
 have hlight:(∑ f∈ Lgt,w f)≤ (X.card:ℝ)^2*qK η n:=
  Wo.qCl H.Adj qA D L hD hL η n Lgt
   (fun f hf=> (mem_filter.mp hf).2) X (fun f hf=> hX f (mem_filter.mp hf).1)
 have herrorT:=xt2 herror hT
 change γ*T≤ ∑ f∈ F,w f at hlower
 have hh:(γ/2)*T≤ (X.card:ℝ)^2*qK η n:=by
  nlinarith only [hlower,hsum,hC,hP,hlight,herrorT]
 have hfinal:=xt1 hh (show 0≤ 2/γ by positivity)
 have he:(2/γ)*(γ/2)=1:=by field_simp [ne_of_gt hγ]
 rw [← mul_assoc,he,one_mul] at hfinal
 simpa only [mul_assoc] using hfinal
end Vy
namespace Vz
open Finset
open scoped Classical
variable {A V:Type} [xz4 A] [xz1 A] [xz4 V] [xz1 V]
noncomputable def mask (F:xz5 A) (w:A→ ℝ) (a:A):ℝ:=
 if a∈ F then w a else 0
noncomputable def qIT (F:xz5 A) (endpoint:A→ V) (G:xz6 A):xz5 (A × A):=
 (F ×ˢ F).filter (fun z=> endpoint z.1= endpoint z.2∧¬G.Adj z.1 z.2)
noncomputable abbrev qKR (F:xz5 A) (w:A→ ℝ):(∑ a,mask F w a)=∑ a∈ F,w a:=by
 simp only [mask]
 rw [← Finset.sum_filter]
 congr 1
 ext a
 simp
noncomputable abbrev qKB (F:xz5 A) (endpoint:A→ V) (w:A→ ℝ) (v:V) (a b:A):
  Vu.qx endpoint (mask F w) v a*
    Vu.qx endpoint (mask F w) v b=
   if a∈ F∧ b∈ F∧ endpoint a= v∧ endpoint b= v then w a*w b else 0:=by
 by_cases ha:a∈ F<;> by_cases hb:b∈ F<;>
  by_cases hav:endpoint a= v<;> by_cases hbv:endpoint b= v<;>
  simp only [Vu.qx,mask,ha,hb,hav,hbv,
   true_and,false_and,and_true,and_false,ite_true,ite_false,mul_zero,zero_mul]
noncomputable abbrev qKA (F:xz5 A) (endpoint:A→ V) (G:xz6 A) (w:A→ ℝ) (v:V):
  W6.qy G.Adj (Vu.qx endpoint (mask F w) v)=
   ∑ z∈(qIT F endpoint G).filter (fun z=> endpoint z.1= v),w z.1*w z.2:=by
 unfold W6.qy
 simp_rw [qKB]
 simp only [qIT,Finset.filter_filter,Finset.sum_filter,Finset.sum_product]
 simp_rw [← qKR F]
 simp only [mask]
 apply xt3 rfl
 intro a ha
 by_cases haF:a∈ F
 ·
  simp only [haF,true_and,ite_true]
  apply xt3 rfl
  intro b hb
  by_cases hbF:b∈ F
  ·
   by_cases haV:endpoint a= v
   ·
    by_cases hbV:endpoint b= v
    ·
     have heq:endpoint a= endpoint b:=haV.trans hbV.symm
     by_cases hG:G.Adj a b<;>
      simp only [hbF,haV,hbV,heq,hG,true_and,false_and,and_true,and_false,
       not_true_eq_false,not_false_eq_true,ite_true,ite_false,ite_self]
    ·
     have heq:endpoint a≠endpoint b:=fun h=> hbV (h.symm.trans haV)
     have hvNe:v≠endpoint b:=Ne.symm hbV
     by_cases hG:G.Adj a b<;>
      simp only [hbF,haV,hbV,hvNe,heq,hG,true_and,false_and,and_true,and_false,
       not_true_eq_false,not_false_eq_true,ite_true,ite_false,ite_self]
   ·
    simp only [hbF,haV,true_and,false_and,and_true,and_false,
     not_true_eq_false,not_false_eq_true,ite_true,ite_false,ite_self]
  ·
   simp only [hbF,false_and,ite_true,ite_false,ite_self]
 ·
  simp only [haF,false_and,ite_false,ite_self,sum_const_zero]
noncomputable abbrev qJH (F:xz5 A) (endpoint:A→ V) (G:xz6 A) (w:A→ ℝ)
  (q:V→ ℝ) (S:xz5 V) (hS:∀ a∈ F,endpoint a∈ S):
  (∑ v∈ S,q v*W6.qy G.Adj
   (Vu.qx endpoint (mask F w) v))=
   ∑ z∈ qIT F endpoint G,q (endpoint z.1)*w z.1*w z.2:=by
 have hlocal:∀ v,q v*W6.qy G.Adj
   (Vu.qx endpoint (mask F w) v)=
   ∑ z∈ qIT F endpoint G,if endpoint z.1= v then q v*w z.1*w z.2 else 0:=by
  intro v
  rw [qKA,Finset.mul_sum,Finset.sum_filter]
  apply xt3 rfl
  intro z hz
  by_cases he:endpoint z.1= v
  ·
   simp only [if_pos he]
   ring
  ·
   simp only [if_neg he,mul_zero]
 simp_rw [hlocal]
 rw [Finset.sum_comm]
 apply xt3 rfl
 intro z hz
 have hmem:endpoint z.1∈ S:=hS z.1 (mem_product.mp (mem_filter.mp hz).1).1
 rw [Finset.sum_eq_single (endpoint z.1)]
 ·
  simp only [ite_true]
 ·
  intro v hv hne
  simp only [if_neg (Ne.symm hne)]
 ·
  intro hnot
  exact False.elim (hnot hmem)
noncomputable abbrev qGf (F:xz5 A) (endpoint:A→ V) (G:xz6 A) (w:A→ ℝ)
  (hw:∀ a,0≤ w a) (q:V→ ℝ) (S:xz5 V)
  (hq:∀ v∈ S,0< q v) (hS:∀ a∈ F,endpoint a∈ S)
  (N:ℕ) (hclique:∀ T:xz5 A,G.IsClique (T:Set A)→ T.card≤ N):
  (∑ a∈ F,w a)^2≤ 
   ((N:ℝ)*(∑ z∈ qIT F endpoint G,q (endpoint z.1)*w z.1*w z.2))*(∑ v∈ S,1/q v):=by
 have hm:∀ a,0≤ mask F w a:=by
  intro a
  unfold mask
  split_ifs
  ·
   exact hw a
  ·
   exact le_refl 0
 have hs:∀ a,mask F w a≠0→ endpoint a∈ S:=by
  intro a hne
  by_cases ha:a∈ F
  ·
   exact hS a ha
  ·
   exact False.elim (hne (by simp only [mask,if_neg ha]))
 have hh:=Vu.qGf endpoint (mask F w) hm S hs q hq (fun _=> G) N
  (fun v hv T hT=> hclique T hT)
 rw [qKR,qJH F endpoint G w q S hS] at hh
 exact hh
end Vz
namespace Vz
open Finset W8
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable def qAl (k:ℕ) (F:xz5 (Fin (k+1)→ V))
  (G:xz6 (Fin (k+1)→ V)):xz5 (Fin (2*k+1)→ V):=
 (qIT F (fun f=> f (Fin.last k)) G).image (fun z=> Vx.join k z.1 z.2)
noncomputable abbrev qLF (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hd:∀ v,0< degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L) (k:ℕ) (hk:0< k)
  (F:xz5 (Fin (k+1)→ V)) (G:xz6 (Fin (k+1)→ V)):
  (∑ p∈ qAl k F G,qB H.Adj qA D L (2*k) p)=
   ∑ z∈ qIT F (fun f=> f (Fin.last k)) G,
    (qI D L (qA (z.1 (Fin.last k)))/(degree H.Adj (z.1 (Fin.last k)):ℝ))*
     qB H.Adj qA D L k z.1*qB H.Adj qA D L k z.2:=by
 have hinj:Set.InjOn (fun z:(Fin (k+1)→ V) × (Fin (k+1)→ V)=>
   Vx.join k z.1 z.2) (qIT F (fun f=> f (Fin.last k)) G):=by
  intro z hz z' hz' he
  have hh:=Vx.qHt k z.1 z.2 z'.1 z'.2
   (mem_filter.mp hz).2.1 (mem_filter.mp hz').2.1 he
  exact Prod.ext hh.1 hh.2
 unfold qAl
 rw [Finset.sum_image hinj]
 apply xt3 rfl
 intro z hz
 exact Vx.qLD H qA hd D L hD hL k hk z.1 z.2 (mem_filter.mp hz).2.1
end Vz
namespace U0
open W8 WZ WI Wi
noncomputable abbrev qJy (D L:ℝ) (hD:D≠0) (hL:L≠0) (k:ℕ) (hk:0< k) (b:Bool):
  qI D L (qC k b)*(qN D L k b)^2= qN D L (2*k) b:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
 have hf:=qEF D L (n+1) 0 (qC (n+1) b)
 rw [qDX D L hD hL,mul_one,qAi] at hf
 have hend:=qDs D L hD hL (n+1) b
 have hfringe:qJ D L (n+1) (qC (n+1) b)=
   qI D L (qC (n+1) b)*qN D L (n+1) b:=hf.trans hend
 have hr:=qBb D L hD hL n (n+1) b
 rw [hfringe] at hr
 have he:(n+1)+(n+1)=2*(n+1):=by omega
 rw [he] at hr
 calc
  _=(qI D L (qC (n+1) b)*qN D L (n+1) b)*qN D L (n+1) b:=by ring
  _=_:=hr.symm
noncomputable abbrev qLc (D L:ℝ) (hD:0< D) (hL:0< L)
  (k:ℕ) (hk:0< k) (b:Bool) (E M P γ N:ℝ)
  (hE:0< E) (hγ:0< γ) (hN:0< N)
  (hlower:γ*qN D L k b*E≤ M)
  (hcauchy:M^2≤ (N*P)*(E/qI D L (qC k b))):
  (γ^2/N)*(qN D L (2*k) b*E)≤ P:=by
 have hs:0< qI D L (qC k b):=qf D L hD hL _
 have hlow:0< γ*qN D L k b*E:=mul_pos (mul_pos hγ (qBE D L hD hL _ _)) hE
 have hM:0< M:=hlow.trans_le hlower
 have hsq:(γ*qN D L k b*E)^2≤ M^2:=by
  nlinarith only [hlower,hlow,hM]
 have hclean:γ^2*(qN D L (2*k) b*E)≤ N*P:=by
  calc
   _=(γ*qN D L k b*E)^2*(qI D L (qC k b)/E):=by
    rw [← qJy D L (ne_of_gt hD) (ne_of_gt hL) k hk b]
    field_simp [ne_of_gt hE]<;> ring
   _≤ M^2*(qI D L (qC k b)/E):=
    xt2 hsq (div_pos hs hE).le
   _≤ ((N*P)*(E/qI D L (qC k b)))*(qI D L (qC k b)/E):=
    xt2 hcauchy (div_pos hs hE).le
   _= N*P:=by field_simp [ne_of_gt hE,ne_of_gt hs]
 calc
  _=(γ^2*(qN D L (2*k) b*E))/N:=by ring
  _≤ P:=(div_le_iff₀ hN).mpr (by nlinarith only [hclean])
end U0
namespace Vv
open Finset W8 WI Vp
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable def qFf (n:ℕ) (u v:V) (f:Fin n→ V):Fin (n+2)→ V:=
 Fin.cons u (Fin.cons v f)
noncomputable abbrev qLb (G A:xz6 V) (n:ℕ) (u v:V) (f:Fin n→ V)
  (hf:qBC G A u v f):
  ∀ a:ℕ,(ha:a< n)→
   ¬A.Adj (qFf n u v f ⟨a,by omega⟩)
    (qFf n u v f ⟨a+2,by omega⟩):=by
 induction n generalizing u v with
 | zero=> intro a ha; omega
 | succ n ih=>
  intro a ha
  cases a with
  | zero=>
   change ¬A.Adj u (f 0)
   exact hf.1.2.2
  | succ a=>
   change ¬A.Adj ((Fin.cons v f:Fin (n+2)→ V) ⟨a,by omega⟩) ((Fin.cons v f:Fin (n+2)→ V) ⟨a+2,by omega⟩)
   have hh:=ih v (f 0) (Fin.tail f) hf.2 a (by omega)
   simpa only [qFf,Fin.cons_self_tail] using hh
noncomputable abbrev qEg (G A:xz6 V) (n:ℕ) (f:Fin (n+2)→ V)
  (hf:qAR G A n f) (a:ℕ) (ha:a< n):
  ¬A.Adj (f ⟨a,by omega⟩) (f ⟨a+2,by omega⟩):=by
 have hh:=qLb G A n (f 0) (Fin.tail f 0) (Fin.tail (Fin.tail f)) hf.2 a ha
 simpa only [qFf,Fin.cons_self_tail] using hh
noncomputable abbrev qCF (H G A:xz6 V) [xz2 H.Adj] (hGH:G≤ H)
  (qA:V→ Bool) (n:ℕ) (b:Bool) (f:Fin (n+2)→ V)
  (hf:f∈ qDY G A qA n b):(List.ofFn f).IsChain H.Adj∧ qA (f 0)= b:=by
 obtain ⟨_,hcol,hallowed⟩:=mem_filter.mp hf
 have hh:=qHf G A n (f 0) (Fin.tail f 0) hallowed.1 (Fin.tail (Fin.tail f)) hallowed.2
 have hchainG:(List.ofFn f).IsChain G.Adj:=by simpa only [qFf,Fin.cons_self_tail] using hh
 exact ⟨hchainG.imp (fun x y h=> hGH h),hcol⟩
noncomputable abbrev qHo (H G A:xz6 V) [xz2 H.Adj] (hGH:G≤ H)
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (n:ℕ) (b:Bool) (f:Fin (n+2)→ V) (hf:f∈ qDY G A qA n b):
  qA (f (Fin.last (n+1)))= WZ.qC (n+1) b:=by
 obtain ⟨hc,hb⟩:=qCF H G A hGH qA n b f hf
 simpa only [hb] using WZ.qAO H.Adj qA hcolor (n+1) f hc
end Vv
namespace Vx
open Finset W8 WD Vv
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qGb (k:ℕ) (f g:Fin (k+1)→ V) (i:Fin (2*k+1)) (hi:i.val≤ k):
  join k f g i= f ⟨i.val,by omega⟩:=by
 unfold join
 rw [dif_pos hi]
noncomputable abbrev qFX (k:ℕ) (f g:Fin (k+1)→ V) (hend:f (Fin.last k)= g (Fin.last k))
  (i:Fin (2*k+1)) (hi:k≤ i.val):
  join k f g i= g ⟨2*k-i.val,by have hidx:=i.isLt; omega⟩:=by
 unfold join
 split_ifs with hle
 ·
  have hik:i.val= k:=by omega
  have hf:(⟨i.val,by omega⟩:Fin (k+1))= Fin.last k:=Fin.ext hik
  have hg:(⟨2*k-i.val,by have hidx:=i.isLt; omega⟩:Fin (k+1))= Fin.last k:=
   Fin.ext (by simp only [Fin.val_mk,Fin.val_last]; omega)
  rw [hf,hend,hg]
 ·
  rfl
noncomputable abbrev qLP (G A:xz6 V) (n:ℕ) (f g:Fin (n+2)→ V)
  (hf:qAR G A n f) (hg:qAR G A n g)
  (hend:f (Fin.last (n+1))= g (Fin.last (n+1)))
  (hcentral:¬A.Adj (f ⟨n,by omega⟩) (g ⟨n,by omega⟩))
  (a:ℕ) (ha:a+2≤ 2*(n+1)):
  ¬A.Adj (join (n+1) f g ⟨a,by omega⟩)
   (join (n+1) f g ⟨a+2,by omega⟩):=by
 by_cases hleft:a+2≤ n+1
 ·
  rw [qGb (n+1) f g _ (by simp only [Fin.val_mk]; omega),
   qGb (n+1) f g _ (by simp only [Fin.val_mk]; omega)]
  exact qEg G A n f hf a (by omega)
 ·
  by_cases hright:n+1≤ a
  ·
   rw [qFX (n+1) f g hend _ (by simp only [Fin.val_mk]; omega),
    qFX (n+1) f g hend _ (by simp only [Fin.val_mk]; omega)]
   have hh:=qEg G A n g hg (2*(n+1)-(a+2)) (by omega)
   intro hAdj
   apply hh
   have he:(⟨2*(n+1)-(a+2)+2,by omega⟩:Fin (n+2))=
     ⟨2*(n+1)-a,by omega⟩:=Fin.ext (by simp only [Fin.val_mk]; omega)
   rw [he]
   exact A.adj_symm hAdj
  ·
   have han:a= n:=by omega
   subst a
   rw [qGb (n+1) f g _ (by simp only [Fin.val_mk]; omega),
    qFX (n+1) f g hend _ (by simp only [Fin.val_mk]; omega)]
   have he:(⟨2*(n+1)-(n+2),by omega⟩:Fin (n+2))=⟨n,by omega⟩:=
    Fin.ext (by simp only [Fin.val_mk]; omega)
   simpa only [he] using hcentral
end Vx
namespace U1
open Finset WP
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable def qLV (H:xz6 V) (k B C:ℕ):
  Fin (k+1)→ xz6 (Fin (k+1)→ V):=
 Fin.cases ((Vw.qn H 2 B).comap (fun f=> f ⟨k-1,by omega⟩))
  (fun i:Fin k=> (Vw.qn H (2*k) C).comap
   (fun f=> f ⟨k-1-i.val,by omega⟩))
noncomputable def qAT (H:xz6 V) (k B C:ℕ):
  xz6 (Fin (k+1)→ V):=We.qGp (k+1) (qLV H k B C)
noncomputable abbrev qJD (c q:ℕ):0< We.qFC c q:=by
 cases c<;> simp only [We.qFC]<;> positivity
noncomputable abbrev qKZ (H:xz6 V) (k p r B C Q:ℕ) (hk:0< k)
  (hC:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*k-1)+1≤ C)
  (hB:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*k-1)+1+2*k≤ B)
  (hQ:B+p+3≤ Q)
  (hfree:¬ WC.qL H (@Wf.qz p) (2*k) r):
  ∀ T:xz5 (Fin (k+1)→ V),(qAT H k B C).IsClique (T:Set _)→
   T.card≤ We.qFC (k+1) Q:=by
 have htwo:=Vw.qEj H p k r B Q hk hB hQ hfree
 have he:(2*k-1)+1=2*k:=by omega
 have hlong:∀ T:xz5 V,T.card= p→¬(Vw.qn H (2*k) C).IsClique (T:Set V):=by
  have hh:=Vw.qLA H p (2*k-1) r C hC
  rw [he] at hh
  exact hh hfree
 have hlongQ:=Vw.qKG (Vw.qn H (2*k) C) p Q (by omega) hlong
 have hgraphs:∀ i (T:xz5 (Fin (k+1)→ V)),T.card= Q→¬(qLV H k B C i).IsClique (T:Set _):=by
  intro i
  cases i using Fin.cases with
  | zero=> exact Vw.qJE (Vw.qn H 2 B) _ Q htwo
  | succ i=> exact Vw.qJE (Vw.qn H (2*k) C) _ Q hlongQ
 intro T hT
 exact (We.qGq (k+1) Q (qLV H k B C) hgraphs T hT).le
noncomputable abbrev qIc (H:xz6 V) (k B C:ℕ) (f g:Fin (k+1)→ V)
  (h:¬(qAT H k B C).Adj f g):
  ¬qAS H.Adj 2 B (f ⟨k-1,by omega⟩) (g ⟨k-1,by omega⟩):=by
 intro hlink
 apply h
 exact ⟨0,hlink⟩
noncomputable abbrev qKh (H:xz6 V) (k j B C:ℕ) (hkj:k< j) (hj:j≤ 2*k)
  (f g:Fin (k+1)→ V) (h:¬(qAT H k B C).Adj f g):
  ¬qAS H.Adj (2*k) C (f ⟨2*k-j,by omega⟩) (g ⟨2*k-j,by omega⟩):=by
 intro hlink
 let i:Fin k:=⟨j-k-1,by omega⟩
 have he:(⟨k-1-i.val,by omega⟩:Fin (k+1))=⟨2*k-j,by omega⟩:=
  Fin.ext (by dsimp only [i,Fin.val_mk]; omega)
 apply h
 refine ⟨i.succ,?_⟩
 change qAS H.Adj (2*k) C (f ⟨k-1-i.val,by omega⟩) (g ⟨k-1-i.val,by omega⟩)
 rwa [he]
end U1
namespace U2
open Finset W8 WD
open scoped Classical
def qEz (k s t η δ:ℕ) (ε:ℝ):Prop:=
 let q:ℝ:=2/ε
 (4*q*s≤ (δ:ℝ))∧
 (∀ u:ℕ,0< u→ u≤ k→∀ D L:ℝ,(δ:ℝ)≤ D→(δ:ℝ)≤ L→∀ c:Bool,
  q*((2*q)*((t:ℝ)*qK η u)*(4*q)^s*(s.factorial:ℝ))≤ 
   qI D L c*qN D L u c)∧
 (∀ N:ℕ,N≤ k+1→2*(Fintype.card (xz5 (Fin N) × Fin N):ℝ)*((η:ℝ)/δ)≤ 1/q)
noncomputable abbrev qFw (j N:ℕ) (hj:j≤ N):
  Fintype.card (Vt.qAw j)≤ 2*(N+1)^2:=by
 have hh:=Fintype.card_subtype_le
  (p:=fun z:Fin (j+1) × Fin (j+1) × Bool=>
   z.1.val< z.2.1.val∧ if z.2.2 then z.2.1.val< j else 0< z.1.val)
 simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hh
 change Fintype.card (Vt.qAw j)≤ (j+1)*((j+1)*2) at hh
 have hm:=Nat.mul_self_le_mul_self (Nat.succ_le_succ hj)
 nlinarith only [hh,hm]
noncomputable abbrev qBJ (k s t Q η:ℕ) (hη:1≤ η) (ε rho:ℝ)
  (hε:0< ε) (hrho:0< rho) (hsmall:(((2*k+1:ℕ):ℝ)^2)*ε≤ rho/4):
  ∃ δ:ℕ,0< δ∧16*Q≤ δ∧
   (((2*k:ℕ):ℝ)*((2*k:ℕ):ℝ)/δ)+(((2*k+1:ℕ):ℝ)^2)*ε≤ rho/2∧
   (∀ j:ℕ,j≤ 2*k→2*(Fintype.card (Vt.qAw j):ℝ)*((η:ℝ)/δ)≤ ε)∧
   qEz k s t η δ ε:=by
 let q:ℝ:=2/ε
 have hq:0< q:=by dsimp only [q]; positivity
 obtain ⟨δ₀,hδ₀,hlarge₀,hwalk₀,hbase₀,hbudget₀⟩:=
  Wv.qBJ k s t η hη q hq
 let M:ℕ:=2*(2*k+1)^2
 let C:ℝ:=2*(M:ℝ)*η/ε
 let I:ℝ:=4*(((2*k:ℕ):ℝ)^2)/rho
 have hC:0≤ C:=by dsimp only [C]; positivity
 have hI:0≤ I:=by dsimp only [I]; positivity
 obtain ⟨δ,hδ⟩:=exists_nat_gt ((δ₀:ℝ)+(16*(Q:ℝ))+1+C+I)
 have hδ₀R:(0:ℝ)< δ₀:=by exact_mod_cast hδ₀
 have hQn:(0:ℝ)≤ 16*(Q:ℝ):=by positivity
 have hδR:(0:ℝ)< δ:=by linarith
 have hδN:0< δ:=by exact_mod_cast hδR
 have hδ0:(δ₀:ℝ)≤ δ:=by linarith
 have hδQ:16*Q≤ δ:=by
  have hh:16*(Q:ℝ)≤ δ:=by linarith
  exact_mod_cast hh
 have hδC:C≤ (δ:ℝ):=by linarith
 have hδI:I≤ (δ:ℝ):=by linarith
 refine ⟨δ,hδN,hδQ,?_,?_,?_⟩
 ·
  have hh:4*(((2*k:ℕ):ℝ)^2)≤ (δ:ℝ)*rho:=(div_le_iff₀ hrho).mp hδI
  have hfrac:(((2*k:ℕ):ℝ)*((2*k:ℕ):ℝ))/δ≤ rho/4:=by
   apply (div_le_iff₀ hδR).mpr
   nlinarith only [hh]
  linarith only [hfrac,hsmall]
 ·
  intro j hj
  have hcard:(Fintype.card (Vt.qAw j):ℝ)≤ M:=by
   exact_mod_cast qFw j (2*k) hj
  have hcoef:2*(M:ℝ)*((η:ℝ)/δ)≤ ε:=by
   have hh:2*(M:ℝ)*η≤ (δ:ℝ)*ε:=(div_le_iff₀ hε).mp hδC
   rw [← mul_div_assoc]
   apply (div_le_iff₀ hδR).mpr
   nlinarith only [hh]
  exact (xt2 (xt1 hcard (by norm_num:(0:ℝ)≤ 2))
   (div_nonneg (xt0 _) hδR.le)).trans hcoef
 ·
  dsimp only [qEz]
  refine ⟨hlarge₀.trans hδ0,?_,?_⟩
  ·
   intro u hu huk D L hD hL c
   exact hbase₀ u hu (by omega) D L (hδ0.trans hD) (hδ0.trans hL) c
  ·
   intro N hN
   have hfrac:(η:ℝ)/δ≤ η/δ₀:=div_le_div_of_nonneg_left (xt0 _) hδ₀R hδ0
   exact (xt1 hfrac (by positivity)).trans (hbudget₀ N (by omega))
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qKo (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (k p r C η δ:ℕ) (hk:0< k) (hδ:0< δ) (hη:1≤ η)
  (hC:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*k-1)+1≤ C)
  (hpad:(Fintype.card (Fin p ⊕ Fin C)+
   Fintype.card ((Fin p × Fin C) × Fin 1)*(k-1)+1)+2*k+30≤ η)
  (ε:ℝ) (hε:0< ε) (hscale:qEz k p C η δ ε)
  (D L:ℝ) (hDδ:(δ:ℝ)≤ D) (hLδ:(δ:ℝ)≤ L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (hfree:¬ WC.qL H (@Wf.qz p) (2*k) r):
  ∀ j:ℕ,3≤ j→ j≤ k→∀ b:Bool,
   (∑ f∈ WO.qX H.Adj qA D L η j b,qB H.Adj qA D L j f)≤ 
    ε*(∑ f∈ WH.qG H.Adj qA j b,qB H.Adj qA D L j f):=by
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hδdeg:∀ v,δ≤ degree H.Adj v:=by
  intro v
  have hs:(δ:ℝ)≤ qI D L (qA v):=by cases qA v<;> assumption
  exact_mod_cast hs.trans (hmin v)
 have he:(k-1)+1= k:=by omega
 have hfreeBip:¬ WC.qL H (@WQ.qr p C) k 1:=by
  intro hb
  have hh:=Vr.qFp H p C (k-1) r
   (by simpa only [he] using hC)
  rw [he] at hh
  exact hfree (hh hb)
 have hq:0< 2/ε:=by positivity
 have hbound:=Vs.qBG H qA hcolor k p C 1 δ η hk hδ hδdeg
  D L hD hL hmin (2/ε) hq hpad
  (by intro v; exact hscale.1.trans (by exact_mod_cast hδdeg v))
  (by intro u hu huk v; exact hscale.2.1 u hu huk D L hDδ hLδ (qA v)) hscale.2.2 hfreeBip
 intro j hj hjk b
 have hh:=hbound j hj hjk b
 have hcoeff:2*(∑ f∈ WH.qG H.Adj qA j b,qB H.Adj qA D L j f)/(2/ε)=
   ε*(∑ f∈ WH.qG H.Adj qA j b,qB H.Adj qA D L j f):=by
  field_simp [ne_of_gt hε]<;> ring
 rwa [hcoeff] at hh
noncomputable abbrev qLZ (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hcolor:∀ x y,H.Adj x y→ qA y=!qA x)
  (δ η j:ℕ) (hδ:0< δ) (hj:2≤ j) (hη:2*(j+1)< η)
  (hδdeg:∀ v,δ≤ degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (ε:ℝ) (hclean:2*(Fintype.card (Vt.qAw j):ℝ)*((η:ℝ)/δ)≤ ε)
  (b:Bool):
  let F:=WO.qX H.Adj qA D L η j b
  ∃ P⊆ F,
   (∑ f∈ F\P,qB H.Adj qA D L j f)≤ 
    ε*(∑ f∈ WH.qG H.Adj qA j b,qB H.Adj qA D L j f)∧
   Vn.Rich η P∧ W4.qAh η P {0,Fin.last j}:=by
 obtain ⟨n,rfl⟩:∃ n,j= n+2:=⟨j-2,by omega⟩
 let F:=WO.qX H.Adj qA D L η (n+2) b
 obtain ⟨P,hPF,hmass,hrich,hfresh⟩:=Vt.qHB H qA hcolor
  δ η hδ hδdeg D L hD hL hmin n b hη
 have hsum:(∑ f∈ F\P,qB H.Adj qA D L (n+2) f)+
   (∑ f∈ P,qB H.Adj qA D L (n+2) f)=
   ∑ f∈ F,qB H.Adj qA D L (n+2) f:=Finset.sum_sdiff hPF
 have hT:0≤ ∑ f∈ WH.qG H.Adj qA (n+2) b,
   qB H.Adj qA D L (n+2) f:=
  xt4 (fun f hf=> qP H.Adj qA D L hD hL _ _ _)
 have hc:=xt2 hclean hT
 refine ⟨P,hPF,?_,hrich,hfresh⟩
 dsimp only [W0.mass] at hmass
 nlinarith only [hmass,hsum,hc]
end U2
namespace Vx
open Finset W8 WD
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qJR (H:xz6 V) (k:ℕ) (f g:Fin (k+1)→ V)
  (hf:(List.ofFn f).IsChain H.Adj) (hg:(List.ofFn g).IsChain H.Adj)
  (hend:f (Fin.last k)= g (Fin.last k)):
  (List.ofFn (join k f g)).IsChain H.Adj:=by
 rw [qKS k f g hend]
 have hrel:(fun x y=> H.Adj y x)= H.Adj:=by
  funext x y
  exact propext ⟨fun h=> H.adj_symm h,fun h=> H.adj_symm h⟩
 have hgRev:(List.ofFn g).reverse.IsChain H.Adj:=by
  simpa only [List.isChain_reverse,hrel] using hg
 have hlast:(List.ofFn f).getLast?= some (g (Fin.last k)):=by
  rw [List.ofFn_succ_last]
  simpa only [List.getLast?_concat,Option.some.injEq] using hend
 have hhead:(List.ofFn g).reverse.head?= some (g (Fin.last k)):=by
  rw [List.head?_reverse,List.ofFn_succ_last,List.getLast?_concat]
 exact WM.qBm H.Adj (List.ofFn f) (List.ofFn g).reverse _ hf hgRev hlast hhead
end Vx
namespace U3
open Finset W8 WD Vv Vx Vz
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
noncomputable abbrev qLs (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!qA x)
  (hd:∀ v,0< degree H.Adj v) (D L:ℝ) (hD:0< D) (hL:0< L) (n:ℕ) (b:Bool):
  (∑ f∈ WH.qG H.Adj qA n b,qB H.Adj qA D L n f)=
   qN D L n b*((Vm.qAZ H).card:ℝ):=by
 rw [WV.qu H.Adj qA hc hd D L hD hL,
  qBd H qA hc b]
noncomputable abbrev qGh (H:xz6 V) [xz2 H.Adj]
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!qA x)
  (hd:∀ v,0< degree H.Adj v) (D L:ℝ) (hD:0< D) (hL:0< L) (b:Bool):
  (∑ v∈ univ.filter (fun v=> qA v= b),1/(qI D L (qA v)/(degree H.Adj v:ℝ)))=
   ((Vm.qAZ H).card:ℝ)/qI D L b:=by
 have hpoint:∀ v∈ univ.filter (fun v=> qA v= b),
   1/(qI D L (qA v)/(degree H.Adj v:ℝ))=(degree H.Adj v:ℝ)/qI D L b:=by
  intro v hv
  rw [(mem_filter.mp hv).2]
  field_simp [ne_of_gt (qf D L hD hL b),show (degree H.Adj v:ℝ)≠0 by exact_mod_cast ne_of_gt (hd v)]
 rw [xt3 rfl hpoint]
 simp only [div_eq_mul_inv,← Finset.sum_mul]
 rw [qBd H qA hc b]
noncomputable abbrev qLX (H G A:xz6 V) [xz2 H.Adj] (hGH:G≤ H)
  (qA:V→ Bool) (n B C:ℕ) (b:Bool):
  qAl (n+1) (qDY G A qA n b) (U1.qAT H (n+1) B C)⊆
   WH.qG H.Adj qA (2*(n+1)) b:=by
 intro p hp
 obtain ⟨⟨f,g⟩,hpair,rfl⟩:=mem_image.mp hp
 obtain ⟨hfg,hend,hnot⟩:=mem_filter.mp hpair
 obtain ⟨hf,hg⟩:=mem_product.mp hfg
 have hfh:=qCF H G A hGH qA n b f hf
 have hgh:=qCF H G A hGH qA n b g hg
 refine mem_filter.mpr ⟨mem_univ _,qJR H (n+1) f g hfh.1 hgh.1 hend,?_⟩
 rw [qJS]
 exact hfh.2
noncomputable abbrev qHz (H G A:xz6 V) [xz2 H.Adj] (hGH:G≤ H)
  (qA:V→ Bool) (n B C:ℕ) (b:Bool):
  ∀ p∈ qAl (n+1) (qDY G A qA n b) (U1.qAT H (n+1) B C),
   p 0∈ univ.filter (fun v=> qA v= b)∧ p (Fin.last (2*(n+1)))∈ univ.filter (fun v=> qA v= b):=by
 intro p hp
 obtain ⟨⟨f,g⟩,hpair,rfl⟩:=mem_image.mp hp
 obtain ⟨hfg,hend,hnot⟩:=mem_filter.mp hpair
 obtain ⟨hf,hg⟩:=mem_product.mp hfg
 rw [qJS,qMA (n+1) (by omega)]
 exact ⟨mem_filter.mpr ⟨mem_univ _,(qCF H G A hGH qA n b f hf).2⟩,
  mem_filter.mpr ⟨mem_univ _,(qCF H G A hGH qA n b g hg).2⟩⟩
noncomputable abbrev qHc (H G:xz6 V) [xz2 H.Adj] (hGH:G≤ H)
  (qA:V→ Bool) (hd:∀ v,0< degree H.Adj v)
  (D L:ℝ) (hD:0< D) (hL:0< L)
  (hmin:∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))
  (n B C η:ℕ) (b:Bool) (hη:6< η) (hB:B≤ η):
  let A:=Vw.qn H 2 B
  ∀ p∈ qAl (n+1) (qDY G A qA n b) (U1.qAT H (n+1) B C),
   Function.Injective p→∀ a (ha:a+2≤ 2*(n+1)),
   qAH H.Adj qA D L η 2 (qE H.Adj qA D L η 2) (qM p a 2 ha):=by
 let A:=Vw.qn H 2 B
 dsimp only
 intro p hp hinj a ha
 obtain ⟨⟨f,g⟩,hpair,rfl⟩:=mem_image.mp hp
 obtain ⟨hfg,hend,hnot⟩:=mem_filter.mp hpair
 obtain ⟨hf,hg⟩:=mem_product.mp hfg
 have hcentral:¬A.Adj (f ⟨n,by omega⟩) (g ⟨n,by omega⟩):=by
  simpa only [A,Vw.qn,Nat.add_sub_cancel] using U1.qIc H (n+1) B C f g hnot
 have hn:=qLP G A n f g (mem_filter.mp hf).2.2 (mem_filter.mp hg).2.2 hend hcentral a ha
 have hc:=qJR H (n+1) f g (qCF H G A hGH qA n b f hf).1
  (qCF H G A hGH qA n b g hg).1 hend
 let p:=join (n+1) f g
 have h0:qM p a 2 ha 0= p ⟨a,by omega⟩:=by
  apply congrArg p
  apply Fin.ext
  simp only [qM,Fin.val_mk,Fin.val_zero,Nat.add_zero]
 have hlast:qM p a 2 ha (Fin.last 2)= p ⟨a+2,by omega⟩:=by
  apply congrArg p
  apply Fin.ext
  simp only [qM,Fin.val_mk,Fin.val_last]
 apply Vl.qFy H qA hd D L hD hL hmin η B hη hB
  (qM p a 2 ha) (qCR p hinj a 2 ha) (qCi H.Adj p hc a 2 ha)
 rw [h0,hlast]
 exact hn
noncomputable abbrev qKw (H:xz6 V) (k j a B C η:ℕ) (hkj:k< j) (hj:j≤ 2*k)
  (ha:a+j≤ 2*k) (F:xz5 (Fin (k+1)→ V))
  (P:xz5 (Fin (j+1)→ V)) (hrich:Vn.Rich η P)
  (hfresh:W4.qAh η P {0,Fin.last j})
  (hcopy:∀ f∈ P,Function.Injective f∧(List.ofFn f).IsChain H.Adj)
  (hlarge:C+j+1≤ η):
  ∀ p∈ qAl k F (U1.qAT H k B C),
   qM p a j ha∉P:=by
 intro p hp hretained
 obtain ⟨⟨f,g⟩,hpair,rfl⟩:=mem_image.mp hp
 have hnot:=(mem_filter.mp hpair).2.2
 apply U1.qKh H k j B C hkj hj f g hnot
 exact qGi H k j a η C hkj hj ha P hrich hfresh hcopy hlarge f g hretained
end U3
namespace U3
open Finset W8 WD Vv Vx Vz
open scoped Classical
variable {V:Type} [xz4 V] [xz1 V]
set_option maxHeartbeats 1800000 in
noncomputable abbrev qGA (H G:xz6 V) [xz2 H.Adj] (hGH:G≤ H)
  (qA:V→ Bool) (hc:∀ x y,H.Adj x y→ qA y=!qA x)
  (hd:∀ v,0< degree H.Adj v) (D L:ℝ) (hD:0< D) (hL:0< L)
  (n B C Q N:ℕ) (hQ:0< Q) (hN:0< N) (b:Bool)
  (hhalf:(Vm.qAZ H).card≤ 2*(Vm.qAZ G).card)
  (hcore:∀ v x,G.Adj v x→ Vm.deg H v≤ 
   16*Q*(Vm.next G (Vw.qn H 2 B) v x).card)
  (hclique:∀ T:xz5 (Fin (n+2)→ V),
   (U1.qAT H (n+1) B C).IsClique (T:Set _)→ T.card≤ N):
  let A:=Vw.qn H 2 B
  let F:=qDY G A qA n b
  ((((1/(16*(Q:ℝ)))^n/2)^2)/(N:ℝ))*
   (∑ p∈ WH.qG H.Adj qA (2*(n+1)) b,
    qB H.Adj qA D L (2*(n+1)) p)≤ 
   ∑ p∈ qAl (n+1) F (U1.qAT H (n+1) B C),
    qB H.Adj qA D L (2*(n+1)) p:=by
 let A:=Vw.qn H 2 B
 let F:=qDY G A qA n b
 let R:=U1.qAT H (n+1) B C
 let P:=qAl (n+1) F R
 let E:ℝ:=(Vm.qAZ H).card
 let EG:ℝ:=(Vm.qAZ G).card
 let M:=∑ f∈ F,qB H.Adj qA D L (n+1) f
 let MassP:=∑ p∈ P,qB H.Adj qA D L (2*(n+1)) p
 let γ:ℝ:=(1/(16*(Q:ℝ)))^n/2
 have hHom:=qLs H qA hc hd D L hD hL (2*(n+1)) b
 by_cases hE0:(Vm.qAZ H).card=0
 ·
  rw [hHom,hE0,Nat.cast_zero,mul_zero,mul_zero]
  exact xt4 (fun p hp=> qP H.Adj qA D L hD hL _ _ _)
 ·
  have hE:0< E:=by
   dsimp only [E]
   exact_mod_cast Nat.pos_of_ne_zero hE0
  have hQR:(0:ℝ)< Q:=by exact_mod_cast hQ
  have hNR:(0:ℝ)< N:=by exact_mod_cast hN
  have hγ:0< γ:=by dsimp only [γ]; positivity
  have hraw:=qHD H G A hGH qA hc D L hD hL hd Q hQ hcore n b
  change (1/(16*(Q:ℝ)))^n*qN D L (n+1) b*EG≤ M at hraw
  have hhalfR:E≤ 2*EG:=by
   dsimp only [E,EG]
   exact_mod_cast hhalf
  have hlower:γ*qN D L (n+1) b*E≤ M:=by
   calc
    _≤ (γ*qN D L (n+1) b)*(2*EG):=xt1 hhalfR
     (xt5 hγ.le (qBE D L hD hL _ _).le)
    _=(1/(16*(Q:ℝ)))^n*qN D L (n+1) b*EG:=by dsimp only [γ]; ring
    _≤ _:=hraw
  let S:=univ.filter (fun v=> qA v= WZ.qC (n+1) b)
  let qv:=fun v:V=> qI D L (qA v)/(degree H.Adj v:ℝ)
  have hqv:∀ v∈ S,0< qv v:=by
   intro v hv
   exact div_pos (qf D L hD hL _) (by exact_mod_cast hd v)
  have hS:∀ f∈ F,f (Fin.last (n+1))∈ S:=by
   intro f hf
   exact mem_filter.mpr ⟨mem_univ _,qHo H G A hGH qA hc n b f hf⟩
  have hpairs:=Vz.qGf F (fun f=> f (Fin.last (n+1))) R
   (qB H.Adj qA D L (n+1))
   (fun f=> qP H.Adj qA D L hD hL _ _ _) qv S hqv hS N hclique
  dsimp only [qv,S] at hpairs
  rw [← qLF H qA hd D L hD hL (n+1) (by omega) F R,
   qGh H qA hc hd D L hD hL (WZ.qC (n+1) b)] at hpairs
  change M^2≤ ((N:ℝ)*MassP)*(E/qI D L (WZ.qC (n+1) b)) at hpairs
  have hh:=U0.qLc D L hD hL (n+1) (by omega) b E M MassP γ N hE hγ hNR hlower hpairs
  rw [hHom]
  exact hh
end U3
namespace U4
open Finset W8 WD Vv Vx Vz
open scoped Classical
set_option maxHeartbeats 1800000 in
noncomputable abbrev qp (k p r:ℕ) (hk:0< k):
  ∃ η δ:ℕ,∃ K:ℝ,1< η∧0< δ∧0< K∧
   ∀ (V:Type) [xz4 V] [xz1 V] (H:xz6 V) [xz2 H.Adj],
   ∀ qA:V→ Bool,(∀ x y,H.Adj x y→ qA y=!qA x)→
   ∀ D L:ℝ,(δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ v,qI D L (qA v)≤ (degree H.Adj v:ℝ))→
   ¬WC.qL H (@Wf.qz p) (2*k) r→
   ∀ b:Bool,
   (∑ f∈ WH.qG H.Adj qA (2*k) b,qB H.Adj qA D L (2*k) f)≤ 
    K*((univ.filter (fun v=> qA v= b)).card:ℝ)^2*qK η (2*k):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
 let C:=p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*(n+1)-1)+1
 let B:=C+2*(n+1)
 let Q:=B+p+3
 let N:=We.qFC ((n+1)+1) Q
 let γ:ℝ:=(1/(16*(Q:ℝ)))^n/2
 let rho:ℝ:=γ^2/(N:ℝ)
 let W:ℝ:=((2*(n+1)+1:ℕ):ℝ)
 let ε:ℝ:=rho/(8*W^2)
 let Pad:=(Fintype.card (Fin p ⊕ Fin C)+
  Fintype.card ((Fin p × Fin C) × Fin 1)*((n+1)-1)+1)+2*(n+1)+30
 let η:=Pad+B+C+4*(n+1)+20
 have hQ:0< Q:=by dsimp only [Q]; omega
 have hQR:(0:ℝ)< Q:=by exact_mod_cast hQ
 have hN:0< N:=U1.qJD _ _
 have hNR:(0:ℝ)< N:=by exact_mod_cast hN
 have hγ:0< γ:=by dsimp only [γ]; positivity
 have hrho:0< rho:=by dsimp only [rho]; positivity
 have hW:0< W:=by dsimp only [W]; positivity
 have hε:0< ε:=by dsimp only [ε]; positivity
 have hη:1< η:=by dsimp only [η]; omega
 have hsmall:(((2*(n+1)+1:ℕ):ℝ)^2)*ε≤ rho/4:=by
  have he:W^2*ε= rho/8:=by dsimp only [ε]; field_simp [ne_of_gt hW]<;> ring
  change W^2*ε≤ rho/4
  rw [he]
  linarith only [hrho]
 obtain ⟨δ,hδ,hδQ,herror,hclean,hscale⟩:=U2.qBJ
  (n+1) p C Q η (by omega) ε rho hε hrho hsmall
 refine ⟨η,δ,2/rho,hη,hδ,by positivity,?_⟩
 intro V _ _ H _ qA hc D L hDδ hLδ hmin hfree b
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hδdeg:∀ v,δ≤ degree H.Adj v:=by
  intro v
  have hs:(δ:ℝ)≤ qI D L (qA v):=by cases qA v<;> assumption
  exact_mod_cast hs.trans (hmin v)
 have hd:∀ v,0< degree H.Adj v:=fun v=> hδ.trans_le (hδdeg v)
 have hC:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*(n+1)-1)+1≤ C:=le_rfl
 have hB:p+Fintype.card ({x:Fin p × Fin p // x.1< x.2} × Fin r)*(2*(n+1)-1)+1+2*(n+1)≤ B:=le_rfl
 have hQlarge:B+p+3≤ Q:=le_rfl
 let A:=Vw.qn H 2 B
 have hfreeA:=Vw.qEj H p (n+1) r B Q (by omega) hB hQlarge hfree
 have hminH:∀ v,16*Q≤ Vm.deg H v:=by
  intro v
  rw [← Vp.qHn]
  exact hδQ.trans (hδdeg v)
 obtain ⟨G,hGH,hhalf,hrow⟩:=Vm.qLS H A Q hQ hminH hfreeA
 let F:=qDY G A qA n b
 let R:=U1.qAT H (n+1) B C
 let Full:=qAl (n+1) F R
 have hclique:∀ T:xz5 (Fin (n+2)→ V),R.IsClique (T:Set _)→ T.card≤ N:=
  U1.qKZ H (n+1) p r B C Q (by omega) hC hB hQlarge hfree
 have hlower:=U3.qGA H G hGH qA hc hd D L hD hL
  n B C Q N hQ hN b hhalf hrow hclique
 change rho*(∑ f∈ WH.qG H.Adj qA (2*(n+1)) b,
   qB H.Adj qA D L (2*(n+1)) f)≤ 
  ∑ f∈ Full,qB H.Adj qA D L (2*(n+1)) f at hlower
 have hFull:Full⊆ WH.qG H.Adj qA (2*(n+1)) b:=
  U3.qLX H G A hGH qA n B C b
 have hends:=U3.qHz H G A hGH qA n B C b
 have htwo:=U3.qHc H G hGH qA hd D L hD hL hmin
  n B C η b (by dsimp only [η]; omega) (by dsimp only [η]; omega)
 have hpad:(Fintype.card (Fin p ⊕ Fin C)+
   Fintype.card ((Fin p × Fin C) × Fin 1)*((n+1)-1)+1)+2*(n+1)+30≤ η:=by
  change Pad≤ η
  dsimp only [η]
  omega
 have hshort:=U2.qKo H qA hc (n+1) p r C η δ (by omega) hδ
  (by omega) hC hpad ε hε hscale D L hDδ hLδ hmin hfree
 have hLong:∀ j:ℕ,∀ c:Bool,∃ P:xz5 (Fin (j+1)→ V),
   (n+1)< j→ j≤ 2*(n+1)→
   P⊆ WO.qX H.Adj qA D L η j c∧
   (∑ f∈ WO.qX H.Adj qA D L η j c\P,qB H.Adj qA D L j f)≤ 
    ε*(∑ f∈ WH.qG H.Adj qA j c,qB H.Adj qA D L j f)∧
   Vn.Rich η P∧ W4.qAh η P {0,Fin.last j}:=by
  intro j c
  by_cases hj:(n+1)< j∧ j≤ 2*(n+1)
  ·
   obtain ⟨P,hPF,hm,hr,hf⟩:=U2.qLZ H qA hc δ η j hδ (by omega)
    (by dsimp only [η]; omega) hδdeg D L hD hL hmin ε (hclean j hj.2) c
   exact ⟨P,fun hlow hhigh=> ⟨hPF,hm,hr,hf⟩⟩
  ·
   exact ⟨∅,fun hlow hhigh=> False.elim (hj ⟨hlow,hhigh⟩)⟩
 let Retain:=fun (j:ℕ) (c:Bool)=> Classical.choose (hLong j c)
 have hRetain:=fun j c hlow hhigh=> Classical.choose_spec (hLong j c) hlow hhigh
 let Bad:=fun (j:ℕ) (c:Bool)=>
  if j≤ n+1 then
   if 3≤ j then WO.qX H.Adj qA D L η j c else ∅
  else WO.qX H.Adj qA D L η j c\Retain j c
 have hBadSub:∀ j,0< j→ j≤ 2*(n+1)→∀ c,
   Bad j c⊆ WO.qX H.Adj qA D L η j c:=by
  intro j hj hjMax c
  dsimp only [Bad]
  split_ifs
  ·
   exact subset_refl _
  ·
   exact empty_subset _
  ·
   exact sdiff_subset
 have hBadSmall:∀ j,0< j→ j≤ 2*(n+1)→∀ c,
   (∑ f∈ Bad j c,qB H.Adj qA D L j f)≤ 
    ε*(∑ f∈ WH.qG H.Adj qA j c,qB H.Adj qA D L j f):=by
  intro j hj hjMax c
  by_cases hjk:j≤ n+1
  ·
   by_cases hj3:3≤ j
   ·
    simpa only [Bad,if_pos hjk,if_pos hj3] using hshort j hj3 hjk c
   ·
    simp only [Bad,if_pos hjk,if_neg hj3,sum_empty]
    exact xt5 hε.le (xt4 (fun f hf=> qP H.Adj qA D L hD hL _ _ _))
  ·
   simpa only [Bad,if_neg hjk] using (hRetain j c (by omega) hjMax).2.1
 have hcoverBad:∀ f∈ Full,Function.Injective f→∀ j a (hj:0< j) (haj:a+j≤ 2*(n+1)),
   qM f a j haj∈ WO.qX H.Adj qA D L η j
    (WZ.qC a b)→
   qM f a j haj∈ Bad j (WZ.qC a b):=by
  intro f hf hinj j a hj haj hheavy
  by_cases hjk:j≤ n+1
  ·
   by_cases hj3:3≤ j
   ·
    simpa only [Bad,if_pos hjk,if_pos hj3] using hheavy
   ·
    have hcases:j=1∨ j=2:=by omega
    rcases hcases with rfl|rfl
    ·
     have hh:=(mem_filter.mp hheavy).1
     rw [Wo.qCv H.Adj qA hd D L hD hL hmin η hη] at hh
     exact False.elim (notMem_empty _ hh)
    ·
     have hlight:=htwo f hf hinj a haj
     have hh:=(mem_filter.mp (mem_filter.mp hheavy).1).2
     exact False.elim (not_lt_of_ge hh hlight.2)
  ·
   rw [show Bad j (WZ.qC a b)=
    WO.qX H.Adj qA D L η j (WZ.qC a b)\
     Retain j (WZ.qC a b) by simp only [Bad,if_neg hjk]]
   refine mem_sdiff.mpr ⟨hheavy,?_⟩
   have hprops:=hRetain j (WZ.qC a b) (by omega) (by omega)
   apply U3.qKw H (n+1) j a B C η (by omega) (by omega) haj F
    (Retain j (WZ.qC a b)) hprops.2.2.1 hprops.2.2.2 _
    (by dsimp only [η]; omega) f hf
   intro q hq
   have hgood:=(mem_filter.mp (mem_filter.mp (hprops.1 hq)).1).1
   have hh:=(qa H.Adj qA D L η j q).mp hgood
   exact ⟨hh.1,hh.2.1⟩
 exact Vy.qJJ H qA hc hd D L hD hL δ hδR
  (fun v=> by exact_mod_cast hδdeg v) η (2*(n+1)) (by omega) b Full hFull Bad ε rho hε.le hrho
  hBadSub hBadSmall hcoverBad hlower herror (univ.filter (fun v=> qA v= b)) hends
end U4
namespace U5
open Finset W8 WD
set_option maxHeartbeats 1800000 in
noncomputable abbrev qp (k p copies:ℕ) (hk:0< k):
  ∃ η δ:ℕ,∃ K:ℝ,1< η∧0< δ∧0< K∧
   ∀ (M N:Type) [xz4 M] [xz4 N] [xz1 M] [xz1 N],
   ∀ (R:M→ N→ Prop) [xz2 R],∀ D L:ℝ,
   (δ:ℝ)≤ D→(δ:ℝ)≤ L→
   (∀ x,D≤ W9.qo R univ x)→
   (∀ y,L≤ W9.qo (fun y x=> R x y) univ y)→
   ¬ WC.qL (WA.qn R) (@Wf.qz p) (2*k) copies→
   W9.qF R univ univ*D^(k - 1)*L^k≤ 
    K*(Fintype.card M:ℝ)^2*qK η (2*k):=by
 classical
 obtain ⟨η,δ,K,hη,hδ,hK,hmain⟩:=U4.qp k p copies hk
 refine ⟨η,δ,K,hη,hδ,hK,?_⟩
 intro M N _ _ _ _ R _ D L hDδ hLδ hrow hcol hfree
 let X:xz5 (M ⊕ N):=univ.filter (fun v=> WA.qA v= true)
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hD:0< D:=hδR.trans_le hDδ
 have hL:0< L:=hδR.trans_le hLδ
 have hscale (v:M ⊕ N):qI D L (WA.qA v)≤ 
   (degree (WA.qm R) v:ℝ):=by
  cases v with
  | inl x=> simpa only [WA.qA,qI,if_true,WA.qCb] using hrow x
  | inr y=> simpa only [WA.qA,qI,Bool.false_eq_true,if_false,WA.qDV] using hcol y
 have hdeg:∀ v,0< degree (WA.qm R) v:=by
  intro v
  have hs:=qf D L hD hL (WA.qA v)
  have hd:=hs.trans_le (hscale v)
  exact_mod_cast hd
 have hbound:=hmain (M ⊕ N) (WA.qn R) WA.qA
  (WA.qCH R) D L hDδ hLδ hscale hfree true
 change (∑ f∈ WH.qG (WA.qm R) WA.qA (2*k) true,
  qB (WA.qm R) WA.qA D L (2*k) f)≤ 
  K*(X.card:ℝ)^2*qK η (2*k) at hbound
 rw [WV.qu (WA.qm R) WA.qA
  (WA.qCH R) hdeg D L hD hL,Wz.qCA] at hbound
 have hX:X.card= Fintype.card M:=by
  have heq:X=(univ:xz5 M).image (Sum.inl:M→ M ⊕ N):=by
   apply Finset.ext
   intro v
   constructor
   ·
    intro hv
    cases v with
    | inl x=> exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
    | inr y=>
     have hh:false= true:=(mem_filter.mp hv).2
     cases hh
   ·
    intro hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [heq,Finset.card_image_of_injective _ Sum.inl_injective,card_univ]
 rw [hX] at hbound
 have hpred:(k - 1)+1= k:=Nat.sub_add_cancel (Nat.succ_le_iff.mpr hk)
 have hf:qN D L (2*k) true= L*(D*L)^(k - 1):=by
  have hh:=qFK D L (ne_of_gt hD) (ne_of_gt hL) (k - 1) true
  rw [hpred] at hh
  simpa only [qI,Bool.not_true,Bool.false_eq_true,if_false] using hh
 have heq:qN D L (2*k) true*W9.qF R univ univ=
   W9.qF R univ univ*D^(k - 1)*L^k:=by
  rw [hf,mul_pow]
  calc
   _= W9.qF R univ univ*D^(k - 1)*(L^(k - 1)*L):=by ring
   _=_:=by rw [← pow_succ,hpred]
 rw [heq] at hbound
 exact hbound
end U5
namespace U6
open Finset W8 WD
set_option maxHeartbeats 1800000 in
noncomputable abbrev qAq (k p copies:ℕ) (hk:0< k):
  ∃ C:ℝ,0< C∧∀ m n:ℕ,0< m→ m≤ n→
   ∀ (R:Fin m→ Fin n→ Prop) [xz2 R],
   ¬ WC.qL (WA.qn R) (@Wf.qz p) (2*k) copies→
   W9.qF R univ univ≤ 
    C*((m:ℝ)^((1 / 2:ℝ)+1 / (2*(k:ℝ)))*(n:ℝ)^(1 / 2:ℝ)+n):=by
 classical
 obtain ⟨η,δ,Aconst,hη,hδ,hAconst,hcorecount⟩:=U5.qp k p copies hk
 let T:ℝ:=(Aconst+1)*qK η (2*k)
 let K:ℝ:=8*(4:ℝ)^(2*k)*T
 let C:ℝ:=4*(δ:ℝ)+K+1
 have hθ:0≤ qK η (2*k):=WN.qh η (2*k)
 have hT:0≤ T:=xt5 (by linarith) hθ
 have hK:0≤ K:=by dsimp only [K]; positivity
 have hδR:(0:ℝ)< δ:=by exact_mod_cast hδ
 have hC:0< C:=by dsimp only [C]; linarith
 have hC1:1≤ C:=by dsimp only [C]; linarith
 have hCδ:4*(δ:ℝ)≤ C:=by dsimp only [C]; linarith
 have hKC:K≤ C:=by dsimp only [C]; linarith
 refine ⟨C,hC,?_⟩
 intro m n hm hmn R _ hfree
 have hnp:0< n:=hm.trans_le hmn
 have hmR:(0:ℝ)< m:=by exact_mod_cast hm
 have hnR:(0:ℝ)< n:=by exact_mod_cast hnp
 have hmnR:(m:ℝ)≤ n:=by exact_mod_cast hmn
 let E:=W9.qF R univ univ
 let base:=(m:ℝ)^((1 / 2:ℝ)+1 / (2*(k:ℝ)))*(n:ℝ)^(1 / 2:ℝ)
 have hE:0≤ E:=W9.qBl R univ univ
 have hbase:0≤ base:=xt5 (Real.rpow_nonneg hmR.le _) (Real.rpow_nonneg hnR.le _)
 change E≤ C*(base+n)
 by_cases hlow:E≤ 4*(δ:ℝ)*n
 ·
  calc
   E≤ 4*(δ:ℝ)*n:=hlow
   _≤ C*n:=xt2 hCδ hnR.le
   _≤ C*(base+n):=xt1 (by linarith) hC.le
 ·
  have hlarge:4*(δ:ℝ)*n< E:=lt_of_not_ge hlow
  let D:=E / (4*m)
  let L:=E / (4*n)
  have hDδ:(δ:ℝ)≤ D:=by
   dsimp only [D]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*m)).mpr
   have hh:=xt1 hmnR (by positivity:0≤ 4*(δ:ℝ))
   nlinarith only [hh,hlarge]
  have hLδ:(δ:ℝ)≤ L:=by
   dsimp only [L]
   apply (le_div_iff₀ (by positivity:(0:ℝ)< 4*n)).mpr
   nlinarith only [hlarge]
  obtain ⟨A,B,hcore,hrow,hcol⟩:=W9.qAs R
   (by simpa only [Fintype.card_fin] using hm) (by simpa only [Fintype.card_fin] using hnp)
  let R₀:=WA.qAN R A B
  have hrow₀:∀ x:A,D≤ W9.qo R₀ univ x:=by
   intro x
   dsimp only [R₀]
   rw [WA.qDU]
   simpa only [D,E,Fintype.card_fin] using hrow x x.property
  have hcol₀:∀ y:B,L≤ W9.qo (fun y x=> R₀ x y) univ y:=by
   intro y
   dsimp only [R₀]
   rw [WA.qGz]
   simpa only [L,E,Fintype.card_fin] using hcol y y.property
  have hfree₀:=V1.qFj R A B (@Wf.qz p) (2*k) copies hfree
  have hcount:=hcorecount A B R₀ D L hDδ hLδ hrow₀ hcol₀ hfree₀
  dsimp only [R₀] at hcount
  rw [WA.qEU] at hcount
  simp only [Fintype.card_coe] at hcount
  have hAN:A.card≤ m:=by simpa only [Fintype.card_fin] using card_le_univ A
  have hAR:(A.card:ℝ)≤ m:=by exact_mod_cast hAN
  have hAsq:(A.card:ℝ)^2≤ (m:ℝ)^2:=by
   have hh:=xt5 (sub_nonneg.mpr hAR) (add_nonneg hmR.le (xt0 A.card))
   nlinarith only [hh]
  have hcount₀:W9.qF R A B*D^(k - 1)*L^k≤ 
    Aconst*(m:ℝ)^2*qK η (2*k):=
   hcount.trans (xt2
    (xt1 hAsq hAconst.le) hθ)
  have hcount':W9.qF R A B*D^(k - 1)*L^k≤ 4*(m:ℝ)^2*T:=by
   apply hcount₀.trans
   dsimp only [T]
   have hh:Aconst≤ 4*(Aconst+1):=by linarith
   have hprod:=xt2
    (xt2 hh (sq_nonneg (m:ℝ))) hθ
   nlinarith only [hprod]
  have hpower:=V0.qIV E (W9.qF R A B) m n T
   hE hmR hnR hT k hk hcore hcount'
  have hCpow:C≤ C^(2*k):=by
   have hh:=pow_le_pow_right₀ hC1 (show 1≤ 2*k by omega)
   simpa only [pow_one] using hh
  have hEbound:E≤ C*base:=by
   apply le_of_pow_le_pow_left₀ (by omega:2*k ≠ 0) (xt5 hC.le hbase)
   calc
    E^(2*k)≤ K*(m:ℝ)^(k+1)*(n:ℝ)^k:=hpower
    _≤ C^(2*k)*(m:ℝ)^(k+1)*(n:ℝ)^k:=
     xt2 (xt2 (hKC.trans hCpow)
      (pow_nonneg hmR.le _)) (pow_nonneg hnR.le _)
    _=(C*base)^(2*k):=by
     dsimp only [base]
     rw [mul_pow,Wq.qEJ m n hmR.le hnR.le k hk]
     ring
  exact hEbound.trans (xt1 (by linarith only [hnR]) hC.le)
noncomputable abbrev qJp (k p r:ℕ) (hk:0< k):
  V2.qCj (@Wf.qz p) (2*k) r ((1 / 2:ℝ)+1 / (2*(k:ℝ))):=by
 obtain ⟨C,hC,hcount⟩:=qAq k p r hk
 refine ⟨C,hC,?_⟩
 intro m n hm hmn H _ hM hN hfree
 let R:=fun x:Fin m=> fun y:Fin n=> H.Adj (Sum.inl x) (Sum.inr y)
 have hgraph:WA.qn R= H:=WA.qBR H hM hN
 have hfree':¬ WC.qL (WA.qn R)
   (@Wf.qz p) (2*k) r:=by rw [hgraph]; exact hfree
 have hh:=hcount m n hm hmn R hfree'
 have he:=WA.qER R
 let e:WA.qn R ≃g H:=
  {toEquiv:=Equiv.refl _
   map_rel_iff':=by
    intro x y
    change H.Adj x y↔(WA.qn R).Adj x y
    rw [hgraph]}
 have hcard:=SimpleGraph.Iso.card_edgeFinset_eq e
 calc
  (H.edgeFinset.card:ℝ)=((WA.qn R).edgeFinset.card:ℝ):=by
   exact_mod_cast hcard.symm
  _= W9.qF R univ univ:=he
  _≤ _:=hh
end U6
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_03261.main :=by
 refine ⟨?_,?_,?_⟩
 ·
  intro k r s t hk hr hs ht
  exact V2.qJP k r s t hk
 ·
  intro k s t hk hs ht
  exact Vi.qIu k s t hk hs ht
 ·
  intro k p r hk hp hr
  exact U6.qJp k p r hk
