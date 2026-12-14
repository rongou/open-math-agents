import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1
import Mathlib
/-!
# Random partial embedding for the bare path case

This proves H1 of PR #145179. The proof reserves the fourth indexed pool for
the small vertex and colour samples. This pool is disjoint from the three
layers used to complete the core. The product measure on the initial labels
gives the mixed inclusion identities for the unused coordinates and this pool.
At each extension the remaining coordinates are thinned conditionally. Tracking
the mixed probabilities through this operation preserves both identities.
The small pools themselves are projections of one product field.

The earlier small-tree argument uses its own reservoir to obtain repletion.
It is kept separate from the field exported here. The final construction
reindexes the finite probability space and maps colour indices to 1 through n.
-/
-- Based on the Kotzig research by @nickLayman and collaborators.
-- Adapted for Case B by @XxNekroZxX. Source: Montgomery, Pokrovskiy and Sudakov, arXiv 2001.02665.
open SimpleGraph in
private lemma kotzigComponentDegree {V:Type*} [Fintype V] (G:SimpleGraph V)
   [DecidableRel G.Adj] (c:G.ConnectedComponent) [Fintype ↥c]
   [DecidableRel c.toSimpleGraph.Adj] (x:↥c) :
   c.toSimpleGraph.degree x=G.degree x.val:=by
 let e:c.toSimpleGraph.neighborSet x ≃ G.neighborSet x.val:={
   toFun:=fun y => ⟨y.val.val,y.property⟩
   invFun:=fun y => ⟨⟨y.val,c.mem_supp_of_adj_mem_supp x.property y.property⟩,y.property⟩
   left_inv:=fun _ => rfl
   right_inv:=fun _ => rfl }
 rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
 exact Fintype.card_congr e
private lemma kotzigBoundary {U:Type*} {G:SimpleGraph U} {s:Set U}
   {x y:U} (q:G.Walk x y) (hx:x∉s) (hy:y∈s) :
   ∃ a b:U,G.Adj a b∧a∉s∧b∈s:=by
 induction q with
 | nil => exact absurd hy hx
 | @cons u v w hadj tail ih =>
   by_cases hv:v∈s
   · exact ⟨u,v,hadj,hx,hv⟩
   · exact ih hv hy
open SimpleGraph in
open Classical in
private lemma kotzigSpanningPath {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (hconn:G.Connected)
   (hdeg:∀ v,G.degree v≤ 2) :
   ∃ (a b:V) (p:G.Walk a b),p.IsPath∧∀ w,w∈p.support:=by
 have:Nonempty V:=hconn.nonempty
 obtain ⟨a,b,p,hp,hmax⟩:=Walk.exists_isPath_forall_isPath_length_le_length G
 refine ⟨a,b,p,hp,fun w => ?_⟩
 by_contra hw
 obtain ⟨q⟩:=hconn.preconnected w a
 obtain ⟨x,y,hxy,hxns,hyns⟩ :=
   kotzigBoundary (s:={v | v∈p.support}) q hw p.start_mem_support
 simp only [Set.mem_ofPred_eq] at hxns hyns
 rw [Walk.mem_support_iff_exists_getVert] at hyns
 obtain ⟨i,hyi,hil⟩:=hyns
 rcases Nat.eq_zero_or_pos i with hi0 | hipos
 ·
   subst hi0
   rw [p.getVert_zero] at hyi
   subst hyi
   have hlong:(Walk.cons hxy p).IsPath:=(Walk.cons_isPath_iff hxy p).2 ⟨hp,hxns⟩
   have:=hmax x b (Walk.cons hxy p) hlong
   simp only [Walk.length_cons] at this
   omega
 · rcases Nat.lt_or_ge i p.length with hilt | hige
   ·
     have h2:(p.toSubgraph.neighborSet y).ncard=2:=by
       have h:=hp.ncard_neighborSet_toSubgraph_internal_eq_two (by omega:i≠0) hilt
       rwa [hyi] at h
     have hsub:p.toSubgraph.neighborSet y⊆G.neighborSet y:=fun z hz =>
       p.toSubgraph.adj_sub hz
     have hxN:x∈G.neighborSet y:=hxy.symm
     have hxnS:x∉p.toSubgraph.neighborSet y:=fun hxS =>
       hxns (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert (p.toSubgraph.symm.symm _ _ hxS)))
     have h3:(insert x (p.toSubgraph.neighborSet y)).ncard=3:=by
       rw [Set.ncard_insert_of_notMem hxnS (Set.toFinite _),h2]
     have hge:3≤ (G.neighborSet y).ncard:=by
       rw [← h3]
       exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hxN,hsub⟩) (Set.toFinite _)
     have hd:(G.neighborSet y).ncard=G.degree y:=by
       rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,card_neighborSet_eq_degree]
     have:=hdeg y
     omega
   ·
     have hlen:i=p.length:=le_antisymm hil hige
     subst hlen
     rw [p.getVert_length] at hyi
     subst hyi
     have hxr:x∉p.reverse.support:=by rw [Walk.support_reverse,List.mem_reverse]; exact hxns
     have hlong:(Walk.cons hxy p.reverse).IsPath :=
       (Walk.cons_isPath_iff hxy p.reverse).2 ⟨hp.reverse,hxr⟩
     have:=hmax x a (Walk.cons hxy p.reverse) hlong
     simp only [Walk.length_cons,Walk.length_reverse] at this
     omega
private lemma kotzigMidpointInjective {n:ℕ} {a b:Fin (2*n+1)} (h:a+a=b+b):a=b:=by
 have hh:=congrArg Fin.val h
 simp only [Fin.val_add] at hh
 have mod:2*a.val ≡ 2*b.val [MOD 2*n+1]:=by simpa [Nat.ModEq,two_mul] using hh
 have cop:(2*n+1).Coprime 2:=Nat.coprime_two_right.mpr ⟨n,rfl⟩
 exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop mod).eq_of_lt_of_lt a.isLt b.isLt)

namespace KThre
open Filter Topology
def root (n:ℕ):ℕ:=Nat.sqrt (Nat.log 2 n)
def scale (n:ℕ):ℕ:=2^root n
theorem window (n:ℕ) (hn:0 < n) :
   2^(root n)^2≤ n∧n < 2^(root n+1)^2:=by
 have low:(root n)^2≤ Nat.log 2 n:=Nat.sqrt_le' _
 have high:Nat.log 2 n < (root n+1)^2:=Nat.lt_succ_sqrt' _
 exact ⟨(Nat.pow_le_pow_right (by decide) low).trans (Nat.pow_log_le_self 2 hn.ne'),
   (Nat.lt_pow_succ_log_self (by decide:1 < 2) n).trans_le
     (Nat.pow_le_pow_right (by decide) (by omega))⟩
theorem root_tendsto:Tendsto root atTop atTop:=by
 apply tendsto_atTop.2
 intro M
 filter_upwards [eventually_ge_atTop (2^(M^2))] with n h
 exact Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide:1 < 2) h)
theorem scale_pos (n:ℕ):0 < scale n:=by unfold scale; positivity
theorem scale_tendsto:Tendsto scale atTop atTop:=by
 apply tendsto_atTop.2
 intro M
 filter_upwards [root_tendsto.eventually_ge_atTop M] with n h
 apply h.trans
 exact (Nat.lt_pow_self (by decide:1 < 2)).le
theorem scale_real_tendsto:Tendsto (fun n => (scale n:ℝ)) atTop atTop :=
 tendsto_natCast_atTop_atTop.comp scale_tendsto
theorem power_le (C:ℕ):∀ᶠ n in atTop,(scale n)^C≤ n:=by
 filter_upwards [root_tendsto.eventually_ge_atTop C,eventually_ge_atTop 1] with n h hn
 change (2^root n)^C≤ n
 rw [← pow_mul]
 apply le_trans _ (window n (by omega)).1
 apply Nat.pow_le_pow_right (by decide)
 simpa [pow_two] using Nat.mul_le_mul_left (root n) h
theorem n_div_power (C:ℕ) :
   Tendsto (fun n:ℕ => (n:ℝ)/(scale n:ℝ)^C) atTop atTop:=by
 apply tendsto_atTop.2
 intro M
 filter_upwards [scale_real_tendsto.eventually_ge_atTop M,power_le (C+1)] with n hm h
 apply hm.trans
 apply (le_div_iff₀ (by exact pow_pos (by exact_mod_cast scale_pos n) C)).mpr
 have h':(scale n:ℝ)^(C+1)≤ n:=by exact_mod_cast h
 simpa only [pow_succ,mul_comm] using h'
end KThre

namespace KThreF
open Filter Topology KThre
theorem inverse_power (C:ℕ) (hC:0 < C) (c:ℝ) :
   Tendsto (fun n => c/(scale n:ℝ)^C) atTop (𝓝 0) :=
 tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hC.ne').comp scale_real_tendsto)
theorem separated (a b:ℕ) (gap:a < b) (c d:ℝ) (d0:0 < d) :
   ∀ᶠ n in atTop,c/(scale n:ℝ)^b < d/(scale n:ℝ)^a:=by
 filter_upwards [(inverse_power (b-a) (by omega) c).eventually_lt_const d0] with n h
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have h':=(div_lt_iff₀ (pow_pos D0 (b-a))).mp h
 apply (div_lt_div_iff₀ (pow_pos D0 b) (pow_pos D0 a)).mpr
 rw [show b=a+(b-a) by omega,pow_add]
 have prod:=mul_lt_mul_of_pos_left h' (pow_pos D0 a)
 nlinarith only [prod]
end KThreF

namespace KNibbT
theorem controlled (ε:ℝ) (ε0:0 < ε) (ε1:ε≤ 1) :
   ∃ (m:ℕ) (δ:ℝ),0 < δ ∧
     (m:ℝ)*δ≤ Real.log (4/ε)+1 ∧
     (Real.exp (-δ))^m+32*m*δ^2≤ ε/2 ∧
     Real.exp (-2)*ε^2/16≤ (Real.exp (-2*δ))^m ∧
     (m:ℝ)≤ (Real.log (4/ε)+1)*(128*(Real.log (4/ε)+2)/ε+1) ∧
     ε/(128*(Real.log (4/ε)+2)+ε)≤ δ:=by
 let t:=Real.log (4/ε)
 have ratio:1 < 4/ε:=(one_lt_div ε0).mpr (by linarith)
 have t0:0 < t:=Real.log_pos ratio
 let K:=⌈t⌉₊
 have kl:t≤ (K:ℝ):=Nat.le_ceil _
 have ku:(K:ℝ)≤ t+1:=(Nat.ceil_lt_add_one t0.le).le
 have kp:(0:ℝ) < K:=t0.trans_le kl
 let L:=⌈128*((K:ℝ)+1)/ε⌉₊
 have lp:(0:ℝ) < L:=lt_of_lt_of_le (by positivity) (Nat.le_ceil (128*((K:ℝ)+1)/ε))
 have ll:128*((K:ℝ)+1)/ε≤ L:=Nat.le_ceil _
 have lu:(L:ℝ)≤ 128*((K:ℝ)+1)/ε+1 :=
   (Nat.ceil_lt_add_one (by positivity:0≤ 128*((K:ℝ)+1)/ε)).le
 let m:=K*L
 let δ:=1/(L:ℝ)
 have elapsed:(m:ℝ)*δ=K:=by dsimp [m,δ]; push_cast; field_simp
 have decay:(Real.exp (-δ))^m=Real.exp (-(K:ℝ)):=by
   rw [← Real.exp_nat_mul]
   congr 1
   nlinarith [elapsed]
 have drift:(Real.exp (-2*δ))^m=Real.exp (-2*(K:ℝ)):=by
   rw [← Real.exp_nat_mul]
   congr 1
   nlinarith [elapsed]
 have exp_t:Real.exp (-t)=ε/4:=by
   rw [Real.exp_neg]
   dsimp [t]
   rw [Real.exp_log (by positivity)]
   field_simp
 have loss:32*(m:ℝ)*δ^2≤ ε/4:=by
   have product:=(div_le_iff₀ ε0).mp ll
   have same:32*(m:ℝ)*δ^2=32*K/L:=by dsimp [m,δ]; push_cast; field_simp
   rw [same]
   apply (div_le_iff₀ lp).mpr
   linarith
 have Lbound:(L:ℝ)≤ 128*(t+2)/ε+1:=by
   have inner:(K:ℝ)+1≤ t+2:=by linarith
   have scaled:=div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left inner (by norm_num:(0:ℝ)≤ 128)) ε0.le
   linarith
 refine ⟨m,δ,by dsimp [δ]; positivity,by rw [elapsed]; exact ku,?_,?_,?_,?_⟩
 · rw [decay]
   have bound:Real.exp (-(K:ℝ))≤ ε/4:=by rw [← exp_t]; exact Real.exp_le_exp.mpr (by linarith)
   linarith
 · rw [drift]
   have bound:Real.exp (-2*(t+1))≤ Real.exp (-2*(K:ℝ)):=Real.exp_le_exp.mpr (by linarith)
   have same:Real.exp (-2*(t+1))=Real.exp (-2)*ε^2/16:=by
     rw [show -2*(t+1)=(-2)+2*(-t) by ring,Real.exp_add]
     rw [show Real.exp (2*(-t))=(Real.exp (-t))^2 from by simpa using Real.exp_nat_mul (-t) 2]
     rw [exp_t]
     ring
   rwa [same] at bound
 · dsimp only [m]
   rw [Nat.cast_mul]
   exact mul_le_mul ku Lbound (Nat.cast_nonneg _) (by linarith)
 · change ε/(128*(t+2)+ε)≤ 1/(L:ℝ)
   apply (div_le_div_iff₀ (by positivity:0 < 128*(t+2)+ε) lp).mpr
   have product:=mul_le_mul_of_nonneg_right Lbound ε0.le
   rw [add_mul,div_mul_cancel₀ _ ε0.ne'] at product
   nlinarith
end KNibbT

namespace KNibbPT
theorem controlled (ε:ℝ) (ε0:0 < ε) (ε1:ε≤ 1) :
   ∃ (m:ℕ) (δ:ℝ),0 < δ∧δ≤ 1 ∧
     (Real.exp (-δ))^m+32*m*δ^2≤ ε/2 ∧
     Real.exp (-2)*ε^2/16≤ (Real.exp (-2*δ))^m ∧
     (m:ℝ)*ε^3≤ 4096∧ε^2/1024≤ δ:=by
 obtain ⟨m,δ,δ0,_elapsed,loss,decay,rounds,step⟩:=KNibbT.controlled ε ε0 ε1
 let t:=Real.log (4/ε)
 have t0:0 < t:=Real.log_pos ((one_lt_div ε0).mpr (by linarith))
 have logBound:t+1≤ 4/ε:=by
   have h:=Real.log_le_sub_one_of_pos (show 0 < 4/ε by positivity)
   dsimp [t]
   linarith
 have tBound:(t+1)*ε≤ 4:=(le_div_iff₀ ε0).mp logBound
 have tBound':(t+2)*ε≤ 5:=by nlinarith only [tBound,ε1]
 have square:ε^2≤ 1:=by nlinarith
 have factor:(128*(t+2)/ε+1)*ε^2≤ 641:=by
   have same:(128*(t+2)/ε+1)*ε^2=128*((t+2)*ε)+ε^2:=by field_simp
   rw [same]
   linarith
 have count:(m:ℝ)*ε^3≤ 4096:=calc
   _≤ ((t+1)*ε)*((128*(t+2)/ε+1)*ε^2):=by
     have h:=mul_le_mul_of_nonneg_right rounds (show 0≤ ε^3 by positivity)
     change (m:ℝ)*ε^3≤ ((t+1)*(128*(t+2)/ε+1))*ε^3 at h
     nlinarith only [h]
   _≤ 4*641:=mul_le_mul tBound factor (by positivity) (by norm_num)
   _≤ 4096:=by norm_num
 have step':ε^2/1024≤ ε/(128*(t+2)+ε):=by
   apply (le_div_iff₀ (show 0 < 128*(t+2)+ε by positivity)).mpr
   nlinarith
 have mpos:0 < m:=by
   by_contra h
   have mz:m=0:=by omega
   simp only [mz,pow_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero] at loss
   linarith
 have mone:(1:ℝ)≤ m:=by exact_mod_cast mpos
 have δ1:δ≤ 1:=by
   have h:=mul_le_mul_of_nonneg_right mone (sq_nonneg δ)
   have h':0≤ (Real.exp (-δ))^m:=by positivity
   nlinarith only [h,h',loss,ε1,δ0,sq_nonneg (δ-1)]
 exact ⟨m,δ,δ0,δ1,loss,decay,count,step'.trans step⟩
end KNibbPT

namespace KNibbPM
noncomputable def tolerance (c ε:ℝ):ℝ:=Real.exp (-2)*c*ε^7/1073741824
theorem parameters (k:ℕ) (c ε:ℝ) (c0:0 < c) (c1:c≤ 1)
   (ε0:0 < ε) (ε1:ε≤ 1) :
   ∃ (m:ℕ) (δ ζ:ℝ),0 < δ∧δ≤ 1∧0 < ζ∧ζ≤ 1 ∧
     ((k:ℝ)+4)*ζ=tolerance c ε ∧
     (Real.exp (-δ))^m+32*m*δ^2 < ε ∧
     4*((m:ℝ)+1)*((k:ℝ)+4)*ζ ≤
       min 1 (min (c*(Real.exp (-2*δ))^m)
         (min (δ*(c*(Real.exp (-2*δ))^m))
           (ε-((Real.exp (-δ))^m+32*m*δ^2)))):=by
 obtain ⟨m,δ,δ0,δ1,loss,decay,rounds,step⟩:=KNibbPT.controlled ε ε0 ε1
 let a:ℝ:=Real.exp (-2)/16
 let B:ℝ:=67108864
 let K:ℝ:=k+4
 let ζ:ℝ:=a*c*ε^7/(B*K)
 have a0:0 < a:=by dsimp [a]; positivity
 have a1:a≤ 1:=by
   have h:Real.exp (-2)≤ 1:=Real.exp_le_one_iff.mpr (by norm_num)
   dsimp [a]; linarith
 have K4:4≤ K:=by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) k]
 have ζ0:0 < ζ:=by dsimp [ζ,B]; positivity
 have epow (i:ℕ):ε^i≤ 1:=pow_le_one₀ ε0.le ε1
 have epow42:ε^4≤ ε^2:=pow_le_pow_of_le_one ε0.le ε1 (by norm_num)
 have epow41:ε^4≤ ε:=by simpa using pow_le_pow_of_le_one ε0.le ε1 (show 1≤ 4 by norm_num)
 have ac:a*c≤ 1:=(mul_le_mul a1 c1 c0.le (by norm_num)).trans (by norm_num)
 have ae:a*c*ε^4≤ ε:=(mul_le_mul_of_nonneg_right ac (by positivity)).trans (by simpa using epow41)
 have zeq:K*ζ=a*c*ε^7/B:=by dsimp [ζ]; field_simp
 have ζ1:ζ≤ 1:=by
   have h:a*c*ε^7≤ 1:=(mul_le_mul_of_nonneg_right ac (by positivity)).trans (by simpa using epow 7)
   have h':K*ζ≤ 1:=by rw [zeq]; dsimp [B]; linarith
   nlinarith only [h',K4,ζ0]
 let bound:ℝ:=a*c*ε^4/1024
 have budget:4*((m:ℝ)+1)*K*ζ≤ bound:=by
   have total:(m:ℝ)*ε^3+ε^3≤ 4097:=by linarith [epow 3]
   have h:=mul_le_mul_of_nonneg_right total (show 0≤ 4*a*c*ε^4/B by dsimp [B]; positivity)
   have eq:4*((m:ℝ)+1)*K*ζ=((m:ℝ)*ε^3+ε^3)*(4*a*c*ε^4/B):=by
     rw [show 4*((m:ℝ)+1)*K*ζ=4*((m:ℝ)+1)*(K*ζ) by ring,zeq]
     ring
   rw [eq]
   apply h.trans
   dsimp [bound,B]
   nlinarith only [show 0≤ a*c*ε^4 by positivity]
 let C:=c*(Real.exp (-2*δ))^m
 have core:a*c*ε^2≤ C:=by
   have h:=mul_le_mul_of_nonneg_left decay c0.le
   dsimp [a,C]
   nlinarith only [h]
 have core':bound≤ C:=calc
   _≤ a*c*ε^4:=by dsimp [bound]; nlinarith only [show 0≤ a*c*ε^4 by positivity]
   _≤ a*c*ε^2:=mul_le_mul_of_nonneg_left epow42 (by positivity)
   _≤ C:=core
 have drift:bound≤ δ*C:=by
   have h:=mul_le_mul step core (by positivity) δ0.le
   dsimp [bound]
   nlinarith only [h]
 have small:bound≤ ε/2:=by dsimp [bound]; linarith
 refine ⟨m,δ,ζ,δ0,δ1,ζ0,ζ1,?_,by linarith,?_⟩
 · change K*ζ=tolerance c ε
   rw [zeq]
   dsimp [a,B,tolerance]
   ring
 · apply le_min (budget.trans (small.trans (by linarith)))
   apply le_min (budget.trans core')
   exact le_min (budget.trans drift) (by linarith)
end KNibbPM

namespace KMatcS
open KNibbPM
noncomputable def scale (γ:ℝ):ℝ:=tolerance ((γ^2/16)^2/5) ((γ^2/16)/20)/20
theorem formula (γ:ℝ) :
   scale γ=Real.exp (-2)*γ^18/(5*20^8*1073741824*16^9):=by
 dsimp [scale,tolerance]
 ring
theorem bounds (γ:ℝ) (γ0:0 < γ) (γ1:γ≤ 1) :
   0 < scale γ∧scale γ≤ 1/8∧scale γ≤ (γ^2/16)/10:=by
 let δ:=γ^2/16
 have δ0:0 < δ:=by dsimp [δ]; positivity
 have δ1:δ≤ 1:=by dsimp [δ]; linarith [pow_le_one₀ γ0.le γ1 (n:=2)]
 have eps0:0≤ δ/20:=by positivity
 have eps1:δ/20≤ 1:=by linarith
 have expBound:Real.exp (-2)≤ 1:=Real.exp_le_one_iff.mpr (by norm_num)
 have product:Real.exp (-2)*(δ^2/5)*(δ/20)^7≤ δ^2/5:=calc
   _≤ 1*(δ^2/5)*1:=mul_le_mul
     (mul_le_mul_of_nonneg_right expBound (by positivity)) (pow_le_one₀ eps0 eps1)
     (by positivity) (by positivity)
   _=_:=by ring
 have sq:δ^2≤ δ:=by simpa using pow_le_pow_of_le_one δ0.le δ1 (show 1≤ 2 by norm_num)
 have small:scale γ≤ δ/10:=by
   change tolerance (δ^2/5) (δ/20)/20≤ δ/10
   dsimp [tolerance]
   linarith
 refine ⟨by dsimp [scale,tolerance]; positivity,?_,small⟩
 linarith
theorem gates (γ:ℝ) (γ0:0 < γ) (γ1:γ≤ 1) (n:ℕ)
   (cubic:18≤ (scale γ)^3*n) :
   10≤ scale γ*n ∧
     72*(6:ℝ)^4≤ (tolerance ((γ^2/16)^2/5) ((γ^2/16)/20))^3*(5*n+2):=by
 obtain ⟨pos,small,_⟩:=bounds γ γ0 γ1
 have η1:scale γ≤ 1:=by linarith
 have powers:(scale γ)^3≤ scale γ:=by
   simpa using pow_le_pow_of_le_one pos.le η1 (show 1≤ 3 by norm_num)
 constructor
 · have h:=mul_le_mul_of_nonneg_right powers (Nat.cast_nonneg n)
   linarith
 · have same:tolerance ((γ^2/16)^2/5) ((γ^2/16)/20)=20*scale γ:=by
     dsimp [scale]; ring
   rw [same]
   nlinarith only [cubic,pow_nonneg pos.le 3]
end KMatcS

namespace KCaseANS
open Filter Topology KThre KThreF
def d (n:ℕ):ℕ:=(scale n)^128
noncomputable def q (n:ℕ):ℝ:=1/(scale n:ℝ)^20
noncomputable def beta (n:ℕ):ℝ:=1/(scale n:ℝ)^8
noncomputable def coefficient:ℝ:=Real.exp (-2)/(5*20^8*1073741824*16^9)
theorem identities (n:ℕ) :
   (d n:ℝ)*(q n)^2=(scale n:ℝ)^88 ∧
   (beta n)^2*n=(n:ℝ)/(scale n:ℝ)^16 ∧
   q n/((d n)^8:ℕ)=1/(scale n:ℝ)^1044 ∧
   (d n:ℝ)*(q n)^5=(scale n:ℝ)^28:=by
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 dsimp [d,q,beta]
 push_cast
 simp only [div_pow,one_pow,← pow_mul]
 refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
theorem matching_scale (n:ℕ) :
   KMatcS.scale (q n/((d n)^8:ℕ))=coefficient/(scale n:ℝ)^18792:=by
 rw [(identities n).2.2.1,KMatcS.formula]
 dsimp [coefficient]
 simp only [div_pow,one_pow,← pow_mul]
 ring
theorem gates:∀ᶠ n in atTop,
   16≤ n∧16≤ d n∧0 < q n∧6*q n≤ 1∧0 < beta n∧beta n < 1/800 ∧
   65536≤ (d n:ℝ)*(q n)^2∧65536≤ (beta n)^2*n ∧
   6*q n≤ (beta n)^2/1048576 ∧
   18≤ (KMatcS.scale (q n/((d n)^8:ℕ)))^3*n ∧
   896≤ (d n:ℝ)*(q n)^5:=by
 have c0:0 < coefficient:=by dsimp [coefficient]; positivity
 have grow88:Tendsto (fun n => (scale n:ℝ)^88) atTop atTop :=
   (tendsto_pow_atTop (by decide)).comp scale_real_tendsto
 have grow28:Tendsto (fun n => (scale n:ℝ)^28) atTop atTop :=
   (tendsto_pow_atTop (by decide)).comp scale_real_tendsto
 have growMatching:Tendsto (fun n:ℕ => coefficient^3*((n:ℝ)/(scale n:ℝ)^56376)) atTop atTop :=
   (n_div_power 56376).const_mul_atTop (pow_pos c0 3)
 filter_upwards [eventually_ge_atTop 16,scale_tendsto.eventually_ge_atTop 16,
   (inverse_power 20 (by decide) 1).eventually_le_const (by norm_num:(0:ℝ) < 1/6),
   (inverse_power 8 (by decide) 1).eventually_lt_const (by norm_num:(0:ℝ) < 1/800),
   grow88.eventually_ge_atTop 65536,(n_div_power 16).eventually_ge_atTop 65536,
   separated 16 20 (by decide) 6 (1/1048576) (by norm_num),
   growMatching.eventually_ge_atTop 18,grow28.eventually_ge_atTop 896] with n hn hd hq hb small star initial matching path
 have dlarge:16≤ d n:=hd.trans (by
   change scale n≤ (scale n)^128
   simpa only [pow_one] using Nat.pow_le_pow_right (by omega:0 < scale n) (by decide:1≤ 128))
 refine ⟨hn,dlarge,by dsimp [q]; positivity,?_,by dsimp [beta]; positivity,hb,?_,?_,?_,?_,?_⟩
 · change 6*(1/(scale n:ℝ)^20)≤ 1
   linarith only [hq]
 · rwa [(identities n).1]
 · rwa [(identities n).2.1]
 · dsimp [q,beta]
   calc
     6*(1/(scale n:ℝ)^20)=6/(scale n:ℝ)^20:=by ring
     _≤ (1/1048576)/(scale n:ℝ)^16:=initial.le
     _=(1/(scale n:ℝ)^8)^2/1048576:=by
       simp only [div_pow,one_pow,← pow_mul]
       ring
 · rw [matching_scale]
   have eq:(coefficient/(scale n:ℝ)^18792)^3*n=coefficient^3*((n:ℝ)/(scale n:ℝ)^56376):=by
     simp only [div_pow,← pow_mul]
     ring
   rwa [eq]
 · rwa [(identities n).2.2.2]
end KCaseANS

namespace KLeaf
open Finset
def step {n:ℕ} (c:Fin n):Fin (2*n+1):=⟨c.val+1,by omega⟩
theorem step_ne_neg {n:ℕ} (c d:Fin n):step c≠-step d:=by
 have hn:step d≠0:=by
   intro h
   have:=congrArg Fin.val h
   simp [step] at this
 intro h
 have val:=congrArg Fin.val h
 rw [Fin.val_neg,if_neg hn] at val
 change c.val+1=2*n+1-(d.val+1) at val
 omega
private theorem step_inj {n:ℕ} {c d:Fin n} (h:step c=step d):c=d :=
 Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
def endpoints {n:ℕ} (a:Fin (2*n+1)) (c:Fin n):Finset (Fin (2*n+1)) :=
 {a+step c,a - step c}
theorem endpoints_card {n:ℕ} (a:Fin (2*n+1)) (c:Fin n):(endpoints a c).card=2:=by
 apply card_pair
 rw [sub_eq_add_neg]
 exact fun h => step_ne_neg c c (add_left_cancel h)
private theorem signed_difference {n:ℕ} {z a:Fin (2*n+1)} {c:Fin n} (h:z∈endpoints a c) :
   z-a=step c ∨ z-a=-step c:=by
 simp only [endpoints,mem_insert,mem_singleton] at h
 rcases h with rfl|rfl <;> simp
private theorem signs_unique {n:ℕ} {x y:Fin (2*n+1)} {c d:Fin n}
   (hx:x=step c ∨ x=-step c) (hy:y=step d ∨ y=-step d)
   (same:x=y ∨ x=-y):c=d:=by
 rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases same with h|h
 all_goals try simp only [neg_neg,neg_inj] at h
 all_goals first | exact step_inj h | exact (step_ne_neg c d h).elim | exact (step_ne_neg d c h.symm).elim
theorem disjoint_endpoints {n:ℕ} (a:Fin (2*n+1)) {c d:Fin n} (h:c≠d) :
   Disjoint (endpoints a c) (endpoints a d):=by
 apply Finset.disjoint_left.mpr
 intro z hc hd
 exact h (signs_unique (signed_difference hc) (signed_difference hd) (Or.inl rfl))
end KLeaf

namespace KSwit
open Finset
private theorem footprint_bound {V A:Type*} [DecidableEq V] {t b:ℕ}
   (f:Fin t→A) (foot:A→Finset V) (small:∀ i,(foot (f i)).card≤ b) :
   (univ.biUnion (fun i => foot (f i))).card≤ t*b:=by
 apply Finset.card_biUnion_le.trans
 simpa using (Finset.sum_le_sum (s:=univ) (g:=fun _:Fin t => b) (fun i _ => small i))
theorem pack {V K A:Type*} [DecidableEq V] [DecidableEq K]
   (vf:A→Finset V) (cf:A→Finset K) (v c t:ℕ) (good:Fin t→A→Prop)
   (next:∀ i:Fin t,∀ X:Finset V,∀ D:Finset K,X.card≤ i.val*v→D.card≤ i.val*c →
     ∃ a,good i a∧(vf a).card≤ v∧(cf a).card≤ c∧Disjoint (vf a) X∧Disjoint (cf a) D) :
   ∃ f:Fin t→A,(∀ i,good i (f i)∧(vf (f i)).card≤ v∧(cf (f i)).card≤ c) ∧
     Pairwise (fun i j => Disjoint (vf (f i)) (vf (f j))∧Disjoint (cf (f i)) (cf (f j))):=by
 classical
 induction t with
 | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
 | succ t ih =>
   obtain ⟨f,ok,sep⟩:=ih (fun i => good i.castSucc) (fun i => next i.castSucc)
   let X:=univ.biUnion (fun i => vf (f i))
   let D:=univ.biUnion (fun i => cf (f i))
   obtain ⟨a,ha,hv,hc,fv,fc⟩:=next (Fin.last t) X D
     (footprint_bound f vf (fun i => (ok i).2.1))
     (footprint_bound f cf (fun i => (ok i).2.2))
   have fresh (i:Fin t) :
       Disjoint (vf a) (vf (f i))∧Disjoint (cf a) (cf (f i)) :=
     ⟨fv.mono_right (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩),
      fc.mono_right (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
   refine ⟨Fin.snoc f a,?_,?_⟩
   · intro i
     induction i using Fin.lastCases with
     | last => simpa using And.intro ha (And.intro hv hc)
     | cast i => simpa using ok i
   · intro i j h
     induction i using Fin.lastCases with
     | last =>
       induction j using Fin.lastCases with
       | last => exact (h rfl).elim
       | cast j => simpa using fresh j
     | cast i =>
       induction j using Fin.lastCases with
       | last => simpa using And.intro (fresh i).1.symm (fresh i).2.symm
       | cast j => simpa using sep (fun e => h (congrArg Fin.castSucc e))
end KSwit

namespace KRese
open Finset
def Cylinders {Ω A:Type*} [DecidableEq A] (space:Finset Ω) (mass:Ω→ℝ)
   (coins:Ω→Finset A) (p:ℝ):Prop :=
 ∀ s:Finset A,(∑ w∈space,if s⊆coins w then mass w else 0)=p^s.card
theorem block_transform {Ω A I:Type*} [DecidableEq A] [DecidableEq I]
   (space:Finset Ω) (mass:Ω→ℝ) (coins:Ω→Finset A) (p z:ℝ)
   (iid:Cylinders space mass coins p) (s:Finset I) (block:I→Finset A)
   (sep:(s:Set I).PairwiseDisjoint block) :
   (∑ w∈space,mass w*z^((s.filter (fun i => block i⊆coins w)).card)) =
     ∏ i∈s,(1+(z-1)*p^(block i).card):=by
 classical
 let h (w:Ω) (i:I):ℝ:=if block i⊆coins w then z-1 else 0
 have expand (w):z^((s.filter (fun i => block i⊆coins w)).card) =
     ∑ t∈s.powerset,∏ i∈t,h w i:=by
   rw [← prod_one_add]
   calc
     _=∏ i∈s,(if block i⊆coins w then z else 1):=by rw [prod_ite]; simp
     _=_:=by
       apply prod_congr rfl
       intro i _
       by_cases e:block i⊆coins w <;> simp [h,e]
 have term (t:Finset I) (w):(∏ i∈t,h w i) =
     if t.biUnion block⊆coins w then (z-1)^t.card else 0:=by
   by_cases he:t.biUnion block⊆coins w
   · rw [if_pos he,← prod_const]
     apply prod_congr rfl
     intro i hi
     exact if_pos (fun _ hm => he (mem_biUnion.mpr ⟨i,hi,hm⟩))
   · rw [if_neg he]
     obtain ⟨a,ha,hn⟩:=Finset.not_subset.mp he
     obtain ⟨i,hi,ha⟩:=mem_biUnion.mp ha
     exact prod_eq_zero hi (if_neg (fun hb => hn (hb ha)))
 simp_rw [expand,mul_sum]
 rw [sum_comm,prod_one_add]
 apply sum_congr rfl
 intro t ht
 have ht':=mem_powerset.mp ht
 have dis:(t:Set I).PairwiseDisjoint block:=fun _ hi _ hj ne => sep (ht' hi) (ht' hj) ne
 have card:=card_biUnion dis
 calc
   _=∑ w∈space,(if t.biUnion block⊆coins w then mass w else 0)*(z-1)^t.card:=by
     apply sum_congr rfl
     intro w _
     rw [term]
     split <;> simp
   _=(z-1)^t.card*p^(t.biUnion block).card:=by rw [← sum_mul,iid,mul_comm]
   _=_:=by rw [card,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]
theorem block_tail {Ω A I:Type*} [DecidableEq A] [DecidableEq I]
   (space:Finset Ω) (mass:Ω→ℝ) (coins:Ω→Finset A) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (s:Finset I) (block:I→Finset A)
   (sep:(s:Set I).PairwiseDisjoint block) {b:ℕ} (size:∀ i∈s,(block i).card≤ b)
   (k:ℕ) :
   (∑ w∈space,if (s.filter (fun i => block i⊆coins w)).card≤ k then mass w else 0) ≤
     2^k*(1-p^b/2)^s.card:=by
 classical
 let count w:=(s.filter (fun i => block i⊆coins w)).card
 have gen:=block_transform space mass coins p (1/2) iid s block sep
 have h:(∑ w∈space,(if count w≤ k then mass w else 0))*(1/2:ℝ)^k ≤
     ∑ w∈space,mass w*(1/2:ℝ)^(count w):=by
   rw [sum_mul]
   apply sum_le_sum
   intro w hw
   by_cases h:count w≤ k
   · rw [if_pos h]
     exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (hm _ hw)
   · rw [if_neg h,zero_mul]
     exact mul_nonneg (hm _ hw) (by positivity)
 have prodBound:(∏ i∈s,(1+((1:ℝ)/2-1)*p^(block i).card))≤ (1-p^b/2)^s.card:=by
   rw [← prod_const]
   apply prod_le_prod
   · intro i _
     have hx:=pow_le_one₀ hp hp' (n:=(block i).card)
     linarith
   · intro i hi
     have hx:=pow_le_pow_of_le_one hp hp' (size i hi)
     linarith
 change _≤ _ at h
 rw [show (∑ w∈space,mass w*(1/2:ℝ)^(count w))=_ from gen] at h
 have result:=mul_le_mul_of_nonneg_left (h.trans prodBound) (show 0≤ (2:ℝ)^k by positivity)
 rw [mul_left_comm] at result
 simpa [count,one_div] using result
theorem union_bound {Ω J:Type*} (space:Finset Ω) (mass:Ω→ℝ)
   (hm:∀ w∈space,0≤ mass w) (js:Finset J) (bad:J→Ω→Prop) [∀ j,DecidablePred (bad j)]
   [∀ w,Decidable (∃ j∈js,bad j w)] (B:ℝ)
   (hb:∀ j∈js,(∑ w∈space,if bad j w then mass w else 0)≤ B) :
   (∑ w∈space,if ∃ j∈js,bad j w then mass w else 0)≤ js.card*B:=by
 calc
   _≤ ∑ w∈space,∑ j∈js,if bad j w then mass w else 0:=by
     apply sum_le_sum
     intro w hw
     have pos j (_:j∈js):0≤ (if bad j w then mass w else 0):=by split <;> simp [hm _ hw]
     split
     · rename_i h
       obtain ⟨j,hj,e⟩:=h
       simpa [e] using single_le_sum pos hj
     · exact sum_nonneg pos
   _≤ _:=by
     rw [sum_comm]
     simpa using sum_le_sum (s:=js) (g:=fun _ => B) hb
def bitMass {A:Type*} [Fintype A] (p:ℝ) (w:A→Bool):ℝ :=
 ∏ i,if w i then p else (1-p)
def bitSet {A:Type*} [Fintype A] (w:A→Bool):Finset A:=univ.filter (fun i => w i)
theorem bitMass_nonneg {A:Type*} [Fintype A] {p:ℝ} (hp:0≤ p) (hp':p≤ 1)
   (w:A→Bool):0≤ bitMass p w:=by
 apply prod_nonneg
 intro i _
 split <;> linarith
theorem bit_cylinders {A:Type*} [Fintype A] [DecidableEq A] (p:ℝ) :
   Cylinders (univ:Finset (A→Bool)) (bitMass p) bitSet p:=by
 classical
 intro s
 let fac (i:A) (b:Bool):ℝ:=if b then p else if i∈s then 0 else 1-p
 have fact (w:A→Bool) :
     (if s⊆bitSet w then bitMass p w else 0)=∏ i,fac i (w i):=by
   by_cases h:s⊆bitSet w
   · rw [if_pos h]
     unfold bitMass
     apply prod_congr rfl
     intro i _
     by_cases hi:i∈s
     · have hw:=(mem_filter.mp (h hi)).2
       simp [fac,hw]
     · simp [fac,hi]
   · rw [if_neg h]
     obtain ⟨i,hi,hw⟩:=Finset.not_subset.mp h
     have hf:w i=false:=by simpa [bitSet] using hw
     exact (prod_eq_zero (mem_univ i) (by simp [fac,hf,hi])).symm
 have onebit (i:A):(∑ b:Bool,fac i b)=if i∈s then p else 1:=by
   by_cases hi:i∈s <;> simp [fac,hi]
 simp_rw [fact]
 rw [← Fintype.prod_sum]
 simp_rw [onebit]
 rw [prod_ite]
 simp
end KRese

namespace KRandS
open Finset KRese
variable {V K:Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
def neighbours (colour:V→V→K) (v:V) (d:K):Finset V :=
 univ.filter (fun z => z≠v∧colour v z=d)
def edges (colour:V→V→K) (X Z:Finset V) (d:K):Finset (V × V) :=
 (X ×ˢ Z).filter (fun e => e.1≠e.2∧colour e.1 e.2=d)
omit [Fintype K] in
theorem edge_load (colour:V→V→K) (sym:∀ u v,colour u v=colour v u)
   (two:∀ u d,(neighbours colour u d).card=2) (X Z:Finset V) (d:K) (w:V) :
   ((edges colour X Z d).filter (fun e => e.1=w ∨ e.2=w)).card≤ 4:=by
 let N:=neighbours colour w d
 let L:=N.image (fun v => (w,v))
 let R:=N.image (fun v => (v,w))
 have sub:(edges colour X Z d).filter (fun e => e.1=w ∨ e.2=w)⊆L∪R:=by
   rintro ⟨u,v⟩ he
   obtain ⟨hed,side⟩:=mem_filter.mp he
   obtain ⟨_,ne,co⟩:=mem_filter.mp hed
   rcases side with rfl|rfl
   · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne.symm,co⟩))
   · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne,(sym _ _).trans co⟩))
 have hL:L.card≤ N.card:=card_image_le
 have hR:R.card≤ N.card:=card_image_le
 have hN:N.card=2:=two _ _
 exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
open KLeaf
private theorem no_loop {n:ℕ} (u:Fin (2*n+1)) (d:Fin n):u∉endpoints u d:=by
 have hn:step d≠0:=by intro h; have:=congrArg Fin.val h; simp [step] at this
 simp [endpoints,sub_eq_add_neg,hn]
private theorem palette_covers {n:ℕ} (u:Fin (2*n+1)) :
   univ.biUnion (endpoints u)=univ.erase u:=by
 apply eq_of_subset_of_card_le
 · intro v hv
   obtain ⟨i,_,hi⟩:=mem_biUnion.mp hv
   exact mem_erase.mpr ⟨fun e => no_loop u i (e ▸ hi),mem_univ _⟩
 · have dis:((univ:Finset (Fin n)):Set (Fin n)).PairwiseDisjoint (endpoints u):=fun _ _ _ _ ne => disjoint_endpoints u ne
   rw [card_biUnion dis]
   simp [endpoints_card,card_erase_of_mem,Nat.mul_comm]
private theorem label_exists {n:ℕ} {u v:Fin (2*n+1)} (h:u≠v) :
   ∃ d:Fin n,v∈endpoints u d:=by
 obtain ⟨d,_,hd⟩:=mem_biUnion.mp ((palette_covers u).symm ▸ mem_erase.mpr ⟨h.symm,mem_univ _⟩)
 exact ⟨d,hd⟩
noncomputable def nd (n:ℕ) (hn:0 < n) (u v:Fin (2*n+1)):Fin n :=
 if h:u≠v then (label_exists h).choose else ⟨0,hn⟩
theorem nd_eq_iff {n:ℕ} (hn:0 < n) {u v:Fin (2*n+1)} (huv:u≠v) (d:Fin n) :
   nd n hn u v=d ↔ v∈endpoints u d:=by
 have hw:v∈endpoints u (nd n hn u v):=by
   simpa [nd,huv] using (label_exists huv).choose_spec
 exact ⟨fun h => h ▸ hw,fun hd => by
   by_contra h
   exact disjoint_left.mp (disjoint_endpoints u h) hw hd⟩
theorem nd_symm {n:ℕ} (hn:0 < n) (u v:Fin (2*n+1)):nd n hn u v=nd n hn v u:=by
 by_cases e:u=v
 · rw [e]
 · let d:=nd n hn v u
   have hu:u∈endpoints v d:=(nd_eq_iff hn (Ne.symm e) d).mp rfl
   apply (nd_eq_iff hn e d).mpr
   simp only [endpoints,mem_insert,mem_singleton] at hu ⊢
   rcases hu with add|sub
   · right; rw [add]; abel
   · left; rw [sub]; abel
theorem nd_two {n:ℕ} (hn:0 < n) (u:Fin (2*n+1)) (d:Fin n) :
   (neighbours (nd n hn) u d).card=2:=by
 apply Eq.trans _ (endpoints_card u d)
 apply congrArg Finset.card
 ext v
 rw [neighbours,mem_filter]
 constructor
 · rintro ⟨_,ne,hd⟩; exact (nd_eq_iff hn ne.symm d).mp hd
 · intro h
   have ne:v≠u:=fun e => no_loop u d (e ▸ h)
   exact ⟨mem_univ _,ne,(nd_eq_iff hn ne.symm d).mpr h⟩
end KRandS

namespace KDist
open Finset KRandS
variable {V K:Type*} [DecidableEq V] [DecidableEq K]
structure Covers (colour:V→V→K) (M:Finset (V × V)) (S T:Finset V) (C:Finset K):Prop where
 sources:M.image Prod.fst=S
 targets:M.image Prod.snd⊆T
 colours:M.image (fun e => colour e.1 e.2)=C
 source_inj:Set.InjOn Prod.fst (M:Set (V × V))
 target_inj:Set.InjOn Prod.snd (M:Set (V × V))
 colour_inj:Set.InjOn (fun e:V × V => colour e.1 e.2) (M:Set (V × V))
theorem Covers.card_source {c:V→V→K} {M:Finset (V × V)} {S T:Finset V} {C:Finset K}
   (h:Covers c M S T C):M.card=S.card:=by
 rw [← h.sources,card_image_of_injOn h.source_inj]
theorem Covers.card_colour {c:V→V→K} {M:Finset (V × V)} {S T:Finset V} {C:Finset K}
   (h:Covers c M S T C):M.card=C.card:=by
 rw [← h.colours,card_image_of_injOn h.colour_inj]
theorem Covers.card_balance {c:V→V→K} {M:Finset (V × V)} {S T:Finset V} {C:Finset K}
   (h:Covers c M S T C):S.card=C.card:=h.card_source.symm.trans h.card_colour
private theorem family_inj {I A B:Type*} [Fintype I] [DecidableEq A] [DecidableEq B]
   (M:I→Finset A) (D:I→Finset B) (f:A→B)
   (ok:∀ i,Set.InjOn f (M i)∧(M i).image f⊆D i)
   (dis:Pairwise (fun i j => Disjoint (D i) (D j))) :
   Set.InjOn f (univ.biUnion M:Finset A):=by
 intro x hx y hy eq
 obtain ⟨i,_,xi⟩:=mem_biUnion.mp hx
 obtain ⟨j,_,yj⟩:=mem_biUnion.mp hy
 by_cases e:i=j
 · subst j; exact (ok i).1 xi yj eq
 · exact (disjoint_left.mp (dis e) ((ok i).2 (mem_image_of_mem _ xi))
     (eq ▸ (ok j).2 (mem_image_of_mem _ yj))).elim
theorem glue {I:Type*} [Fintype I] (colour:V→V→K) (M:I→Finset (V × V))
   (S T:I→Finset V) (C:I→Finset K) (ok:∀ i,Covers colour (M i) (S i) (T i) (C i))
   (ss:Pairwise (fun i j => Disjoint (S i) (S j)))
   (tt:Pairwise (fun i j => Disjoint (T i) (T j)))
   (cc:Pairwise (fun i j => Disjoint (C i) (C j))) :
   Covers colour (univ.biUnion M) (univ.biUnion S) (univ.biUnion T) (univ.biUnion C):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · simp only [biUnion_image,(ok _).sources]
 · rw [biUnion_image]
   intro y hy
   obtain ⟨i,_,h⟩:=mem_biUnion.mp hy
   exact mem_biUnion.mpr ⟨i,mem_univ _,(ok i).targets h⟩
 · simp only [biUnion_image,(ok _).colours]
 · exact family_inj M S _ (fun i => ⟨(ok i).source_inj,(ok i).sources.le⟩) ss
 · exact family_inj M T _ (fun i => ⟨(ok i).target_inj,(ok i).targets⟩) tt
 · exact family_inj M C _ (fun i => ⟨(ok i).colour_inj,(ok i).colours.le⟩) cc
private theorem bool_disjoint {A:Type*} [DecidableEq A] (P Q:Finset A) (d:Disjoint P Q) :
     Pairwise (fun i j:Bool => Disjoint (if i then P else Q) (if j then P else Q)):=by
   intro i j ne; cases i <;> cases j <;> simp_all [disjoint_comm]
theorem glue_two (colour:V→V→K) {M₁ M₂:Finset (V × V)} {S₁ S₂ T₁ T₂:Finset V}
   {C₁ C₂:Finset K} (a:Covers colour M₁ S₁ T₁ C₁) (b:Covers colour M₂ S₂ T₂ C₂)
   (ds:Disjoint S₁ S₂) (dt:Disjoint T₁ T₂) (dc:Disjoint C₁ C₂) :
   Covers colour (M₁∪M₂) (S₁∪S₂) (T₁∪T₂) (C₁∪C₂):=by
 have all:=glue colour (fun i:Bool => if i then M₁ else M₂)
   (fun i:Bool => if i then S₁ else S₂) (fun i:Bool => if i then T₁ else T₂)
   (fun i:Bool => if i then C₁ else C₂) (by intro i; cases i <;> assumption)
   (bool_disjoint _ _ ds) (bool_disjoint _ _ dt) (bool_disjoint _ _ dc)
 simpa [Fintype.univ_bool] using all
end KDist

namespace KAlmoC
open Finset KRandS KDist
variable {V K:Type*} [DecidableEq V] [DecidableEq K]
theorem finish_small [Fintype V] (c:V→V→K)
   (two:∀ u d,(neighbours c u d).card≤ 2) (S T:Finset V) (D:Finset K)
   (degree:∀ u∈S,3*S.card≤ (T.filter (fun v => v≠u∧c u v∈D)).card) :
   ∃ (M:Finset (V × V)) (G:Finset K),G⊆D∧Covers c M S T G:=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨∅,∅,empty_subset _,by constructor <;> simp⟩
 | @insert u S hu ih =>
   have su:=card_insert_of_notMem hu
   obtain ⟨M,G,gd,h⟩:=ih (by
     intro v hv
     exact le_trans (by omega) (degree v (mem_insert_of_mem hv)))
   let used:=M.image Prod.snd
   let bad:=used∪G.biUnion (neighbours c u)
   have mc:M.card=S.card:=h.card_source
   have gc:=h.card_balance
   have bound:bad.card≤ 3*S.card:=by
     have h1:=card_union_le used (G.biUnion (neighbours c u))
     have h2:=card_biUnion_le_card_mul G (neighbours c u) 2 (fun d _ => two u d)
     have h3:used.card≤ M.card:=card_image_le
     dsimp [bad]
     omega
   let A:=T.filter (fun v => v≠u∧c u v∈D)
   have lt:bad.card < A.card:=by
     have h1:=degree u (mem_insert_self u S)
     change 3*(insert u S).card≤ A.card at h1
     omega
   obtain ⟨v,va,fresh⟩:=exists_mem_notMem_of_card_lt_card lt
   obtain ⟨vt,vu,cd⟩:=mem_filter.mp va
   have fv:v∉used:=fun hv => fresh (mem_union_left _ hv)
   have fc:c u v∉G:=fun hc => fresh (mem_union_right _ (mem_biUnion.mpr
     ⟨_,hc,mem_filter.mpr ⟨mem_univ _,vu,rfl⟩⟩))
   have old:Covers c M S used G:={ h with targets:=Subset.rfl }
   have one:Covers c {(u,v)} {u} {v} {c u v}:=by constructor <;> simp
   have both:=glue_two c one old (by simpa) (by simpa) (by simpa)
   refine ⟨{(u,v)}∪M,{c u v}∪G,union_subset (singleton_subset_iff.mpr cd) gd,?_⟩
   exact { both with sources:=by simpa using both.sources
                     targets:=both.targets.trans (union_subset (singleton_subset_iff.mpr vt) h.targets) }
end KAlmoC

namespace KCoup
open Finset KRese KRandS
variable {A:Type*} [Fintype A]
noncomputable def weight (p:A→ℝ) (w:A→Bool):ℝ :=
 ∏ i,if w i then p i else 1-p i
noncomputable def mass [DecidableEq A] (p:A→ℝ) (bad:(A→Bool)→Prop):ℝ:=by
 classical exact ∑ w,if bad w then weight p w else 0
theorem weight_nonneg (p:A→ℝ) (hp:∀ i,0≤ p i) (hp':∀ i,p i≤ 1) (w) :
   0≤ weight p w:=by
 apply prod_nonneg
 intro i _; split <;> linarith [hp i,hp' i]
variable {K V:Type*} [Fintype K] [Fintype V]
def rates (η μ:ℝ):K ⊕ V→ℝ:=Sum.elim (fun _ => η) (fun _ => μ)
def rainbowPool (w:K ⊕ V→Bool):Finset K:=univ.filter (fun d => w (Sum.inl d))
end KCoup

namespace KDegr
open Finset KRese KCoup KRandS
variable {A K V:Type*} [Fintype A] [Fintype K] [Fintype V] [DecidableEq A] [DecidableEq K] [DecidableEq V]
theorem cylinder (p:A→ℝ) (s:Finset A) :
   (∑ w:A→Bool,if s⊆bitSet w then weight p w else 0)=∏ i∈s,p i:=by
 classical
 let fac (i:A) (b:Bool):ℝ:=if b then p i else if i∈s then 0 else 1-p i
 have term (w):(if s⊆bitSet w then weight p w else 0)=∏ i,fac i (w i):=by
   by_cases h:s⊆bitSet w
   · rw [if_pos h]
     apply prod_congr rfl
     intro i _
     by_cases hi:i∈s
     · have e:=(mem_filter.mp (h hi)).2
       simp [fac,e]
     · simp [fac,hi]
   · rw [if_neg h]
     obtain ⟨i,hi,hn⟩:=not_subset.mp h
     have e:w i=false:=by simpa [bitSet] using hn
     exact (prod_eq_zero (mem_univ i) (by simp [fac,hi,e])).symm
 simp_rw [term]
 rw [← Fintype.prod_sum]
 have local' (i):(∑ b:Bool,fac i b)=if i∈s then p i else 1:=by
   by_cases hi:i∈s <;> simp [fac,hi]
 simp_rw [local']
 rw [prod_ite]
 simp
def arm (f:K ↪ V) (w:K ⊕ V→Bool):Finset K :=
 univ.filter (fun d => w (Sum.inl d)=true∧w (Sum.inr (f d))=true)
theorem arm_cylinders (f:K ↪ V) (η μ:ℝ) :
   Cylinders univ (weight (rates η μ)) (arm f) (η*μ):=by
 classical
 intro s
 let L:K ↪ K ⊕ V:=Function.Embedding.inl
 let R:K ↪ K ⊕ V:=f.trans Function.Embedding.inr
 let U:=s.map L∪s.map R
 have equivalent (w):s⊆arm f w ↔ U⊆bitSet w:=by
   constructor
   · intro h z hz
     rcases mem_union.mp hz with l|r
     · obtain ⟨i,hi,rfl⟩:=mem_map.mp l
       exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h hi)).2.1⟩
     · obtain ⟨i,hi,rfl⟩:=mem_map.mp r
       exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h hi)).2.2⟩
   · intro h d hd
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (mem_union_left _ (mem_map.mpr ⟨d,hd,rfl⟩)))).2,
       (mem_filter.mp (h (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩)))).2⟩
 simp_rw [equivalent]
 rw [cylinder]
 have dis:Disjoint (s.map L) (s.map R):=by
   apply disjoint_left.mpr
   intro z hl hr
   obtain ⟨i,_,rfl⟩:=mem_map.mp hl
   obtain ⟨j,_,eq⟩:=mem_map.mp hr
   cases eq
 change (∏ i∈s.map L∪s.map R,rates η μ i)=_
 rw [prod_union dis,prod_map,prod_map,mul_pow]
 simp [L,R,rates]
private theorem arm_tail (f:K ↪ V) (η μ:ℝ) (η0:0≤ η) (μ0:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1) :
   mass (rates η μ) (fun w => ((arm f w).card:ℝ) < η*μ*Fintype.card K/2) ≤
     Real.exp (-(η*μ*(Fintype.card K))/8):=by
 classical
 let p:=η*μ
 let n:ℝ:=Fintype.card K
 have p0:0≤ p:=mul_nonneg η0 μ0
 have p1:p≤ 1:=(mul_le_mul η1 μ1 μ0 zero_le_one).trans_eq (by ring)
 have mg:=block_transform univ (weight (rates η μ)) (arm f) p (Real.exp (-1)) (arm_cylinders f η μ)
   univ (fun i => {i}) (by intro i _ j _ ne; simpa using ne)
 have mg':(∑ w,weight (rates η μ) w*Real.exp (-(↑(arm f w).card))) =
     (1+(Real.exp (-1)-1)*p)^(Fintype.card K):=by
   simpa [← Real.exp_nat_mul] using mg
 have ep:Real.exp (-1)≤ 3/8:=by
   rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
   linarith [Real.exp_one_gt_d9]
 have bb:0≤ 1+(Real.exp (-1)-1)*p:=by nlinarith [mul_nonneg (Real.exp_pos (-1)).le p0]
 have bound:(1+(Real.exp (-1)-1)*p)^(Fintype.card K)≤ Real.exp (n*((Real.exp (-1)-1)*p)):=by
   rw [show Real.exp (n*((Real.exp (-1)-1)*p))=(Real.exp ((Real.exp (-1)-1)*p))^(Fintype.card K) from Real.exp_nat_mul ..]
   exact pow_le_pow_left₀ bb (by linarith [Real.add_one_le_exp ((Real.exp (-1)-1)*p)]) _
 let bad (w:K ⊕ V→Bool):=((arm f w).card:ℝ) < p*n/2
 have h:mass (rates η μ) bad*Real.exp (-(p*n/2))≤ ∑ w,weight (rates η μ) w*Real.exp (-(↑(arm f w).card)):=by
   unfold mass
   rw [sum_mul]
   apply sum_le_sum
   intro w _
   have nn:=weight_nonneg (rates (V:=V) (K:=K) η μ) (fun j => by cases j <;> assumption)
     (fun j => by cases j <;> assumption) w
   by_cases e:bad w
   · rw [if_pos e]
     exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [bad] at e; linarith)) nn
   · rw [if_neg e,zero_mul]
     exact mul_nonneg nn (Real.exp_pos _).le
 rw [mg'] at h
 apply le_trans ((le_div_iff₀ (Real.exp_pos _)).mpr (h.trans bound))
 rw [← Real.exp_sub]
 apply Real.exp_le_exp.mpr
 change _≤ -(p*n)/8
 have n0:0≤ n:=Nat.cast_nonneg _
 nlinarith [mul_le_mul_of_nonneg_right ep (mul_nonneg p0 n0)]
def available (colour:V→V→K) (w:K ⊕ V→Bool) (x:V):Finset V :=
 univ.filter (fun v => v≠x∧w (Sum.inr v)=true∧w (Sum.inl (colour x v))=true)
private theorem witnesses (colour:V→V→K) (x:V) (two:∀ d,(neighbours colour x d).card=2) :
   ∃ l r:K ↪ V,∀ w,(arm l w).card+(arm r w).card≤ (available colour w x).card:=by
 classical
 choose l r ne eq using fun d => card_eq_two.mp (two d)
 have lm d:l d∈neighbours colour x d:=(eq d) ▸ mem_insert_self _ _
 have rm d:r d∈neighbours colour x d:=(eq d) ▸ mem_insert_of_mem (mem_singleton_self _)
 have inj (f:K→V) (ok:∀ d,f d∈neighbours colour x d):Function.Injective f:=by
   intro i j e
   exact (mem_filter.mp (ok i)).2.2.symm.trans ((congrArg (colour x) e).trans (mem_filter.mp (ok j)).2.2)
 let L:K ↪ V:=⟨l,inj _ lm⟩
 let R:K ↪ V:=⟨r,inj _ rm⟩
 refine ⟨L,R,?_⟩
 intro w
 have sub (f:K ↪ V) (ok:∀ d,f d∈neighbours colour x d):(arm f w).map f⊆available colour w x:=by
   intro v hv
   obtain ⟨d,hd,rfl⟩:=mem_map.mp hv
   obtain ⟨different,c⟩:=(mem_filter.mp (ok d)).2
   obtain ⟨cw,vw⟩:=(mem_filter.mp hd).2
   exact mem_filter.mpr ⟨mem_univ _,different,vw,by rw [c]; exact cw⟩
 have dis:Disjoint ((arm L w).map L) ((arm R w).map R):=by
   apply disjoint_left.mpr
   intro v hv hw
   obtain ⟨i,_,rfl⟩:=mem_map.mp hv
   obtain ⟨j,_,e⟩:=mem_map.mp hw
   have same:j=i:=(mem_filter.mp (rm j)).2.2.symm.trans ((congrArg (colour x) e).trans (mem_filter.mp (lm i)).2.2)
   subst j
   exact ne i e.symm
 simpa [card_union_of_disjoint dis] using card_le_card (union_subset (sub L lm) (sub R rm))
theorem degrees_failure (colour:V→V→K) (two:∀ x d,(neighbours colour x d).card=2)
   (η μ:ℝ) (η0:0≤ η) (μ0:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1) :
   mass (rates η μ) (fun w => ∃ x,((available colour w x).card:ℝ) < η*μ*Fintype.card K) ≤
     Fintype.card V*(2*Real.exp (-(η*μ*(Fintype.card K))/8)):=by
 classical
 let n:ℝ:=Fintype.card K
 let bad (x:V) (w:K ⊕ V→Bool):=((available colour w x).card:ℝ) < η*μ*n
 let E:=Real.exp (-(η*μ*n)/8)
 have single (x:V):mass (rates η μ) (bad x)≤ 2*E:=by
   obtain ⟨l,r,sz⟩:=witnesses colour x (two x)
   let low (f:K ↪ V) (w:K ⊕ V→Bool):=((arm f w).card:ℝ) < η*μ*n/2
   have cover (w) (h:bad x w):low l w ∨ low r w:=by
     have sum:((arm l w).card:ℝ)+(arm r w).card≤ (available colour w x).card:=by exact_mod_cast sz w
     by_contra! h'
     dsimp only [bad] at h
     dsimp only [low] at h'
     linarith [h'.1,h'.2]
   have h:mass (rates η μ) (bad x)≤ mass (rates η μ) (low l)+mass (rates η μ) (low r):=by
     unfold mass
     rw [← sum_add_distrib]
     apply sum_le_sum
     intro w _
     have nn:=weight_nonneg (rates (K:=K) (V:=V) η μ) (fun j => by cases j <;> assumption)
       (fun j => by cases j <;> assumption) w
     by_cases hx:bad x w
     · rcases cover _ hx with hl|hr <;> split_ifs <;> first | contradiction | linarith
     · rw [if_neg hx]; split_ifs <;> linarith
   have hl:mass (rates η μ) (low l)≤ E:=arm_tail l η μ η0 μ0 η1 μ1
   have hr:mass (rates η μ) (low r)≤ E:=arm_tail r η μ η0 μ0 η1 μ1
   linarith
 have uni:=union_bound univ (weight (rates (K:=K) (V:=V) η μ)) (fun w _ =>
   weight_nonneg _ (fun j => by cases j <;> assumption) (fun j => by cases j <;> assumption) w)
   univ bad (2*E) (fun x _ => single x)
 calc
   _=∑ w:K ⊕ V→Bool,if ∃ x∈(univ:Finset V),bad x w then weight (rates η μ) w else 0:=by
     unfold mass
     apply sum_congr rfl
     intro w _
     by_cases e:∃ x,bad x w
     · have a:∃ x∈(univ:Finset V),bad x w:=by simpa using e
       rw [if_pos a,if_pos e]
     · have a:¬∃ x∈(univ:Finset V),bad x w:=by simpa using e
       rw [if_neg a,if_neg e]
   _≤ _:=by simpa only [card_univ] using uni
end KDegr

namespace KShifE
open Finset KCoup KRese
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
def corr (f:G→ℝ) (d:G):ℝ:=∑ x,f x*f (x+d)
omit [DecidableEq G] in
private theorem translate (g:G→ℝ) (a:G):(∑ c,g (a+c))=∑ c,g c :=
 Equiv.sum_comp (Equiv.addLeft a) g
omit [DecidableEq G] in
theorem rows (f:G→ℝ) (A:Finset G) :
   ∑ c,(∑ a∈A,f (a+c))^2=∑ a∈A,∑ b∈A,corr f (b-a):=by
 have one (a b:G):(∑ c,f (a+c)*f (b+c))=corr f (b-a):=by
   have eq (c:G):b+c=(a+c)+(b-a):=by abel
   simpa only [corr,← eq] using translate (fun x => f x*f (x+(b-a))) a
 calc
   _=∑ c,∑ a∈A,∑ b∈A,f (a+c)*f (b+c):=by simp [pow_two,mul_sum,mul_comm]
   _=_:=by rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]; simp_rw [one]
omit [DecidableEq G] in
theorem row_bound (f:G→ℝ) (A:Finset G) :
   (∑ c,(∑ a∈A,f (a+c))^2)≤ A.card*∑ d,|corr f d|:=by
 rw [rows]
 calc
   _≤ ∑ _a∈A,∑ d,|corr f d|:=by
     apply sum_le_sum
     intro a _
     calc
       _≤ ∑ b∈A,|corr f (b-a)|:=sum_le_sum fun b _ => le_abs_self _
       _≤ ∑ b,|corr f (b-a)|:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
       _=_:=(Equiv.subRight a).sum_comp (fun d => |corr f d|)
   _=_:=by simp
def centred (p:ℝ) (b:Bool):ℝ:=if b then 1-p else -p
theorem centred_prod {G:Type*} [Fintype G] [DecidableEq G] (p:ℝ) (S:Finset G) (ne:S.Nonempty) :
   (∑ w:G→Bool,weight (fun _ => p) w*∏ i∈S,centred p (w i))=0:=by
 classical
 let factor (i:G) (b:Bool):=(if b then p else 1-p) *
   (if i∈S then centred p b else 1)
 have term (w:G→Bool):weight (fun _ => p) w*∏ i∈S,centred p (w i)=∏ i,factor i (w i):=by
   rw [show (∏ i,factor i (w i))=_ from prod_mul_distrib]
   rw [prod_ite (s:=univ) (p:=fun i => i∈S) (fun i => centred p (w i)) (fun _ => (1:ℝ))]
   simp [weight]
 simp_rw [term]
 rw [← Fintype.prod_sum]
 obtain ⟨i,hi⟩:=ne
 exact prod_eq_zero (mem_univ i) (by simp [factor,hi,centred]; ring)
theorem centre_abs (p:ℝ) (p0:0≤ p) (p1:p≤ 1) (b:Bool):|centred p b|≤ 1:=by
 cases b <;> simp [centred,abs_le] <;> constructor <;> linarith
end KShifE

namespace KCyclP
open Finset KLeaf KRese KRandS KCoup KDist KShifE
abbrev Host (n:ℕ):=Fin (2*n+1)
end KCyclP

namespace KFiniL
open Finset KRese KCoup KDist KRandS
open KAlmoC KCyclP KDegr
variable {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
noncomputable def prob (ρ:Ω→ℝ) (E:Ω→Prop):ℝ:=by
 classical exact ∑ ω,if E ω then ρ ω else 0
def HasLaw (ρ:Ω→ℝ) (sample:Ω→A→Bool) (p:A→ℝ):Prop :=
 ∀ E:(A→Bool)→Prop,prob ρ (fun ω => E (sample ω))=mass p E
theorem palette_tail (ρ:Ω→ℝ) (pos:∀ ω,0≤ ρ ω) (D:Ω→Finset A)
   (p t:ℝ) (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (t1:t≤ 1)
   (law:Cylinders univ ρ D p) :
   prob ρ (fun ω => (p+2*t)*Fintype.card A < ((D ω).card:ℝ)) ≤
     Real.exp (-t^2*Fintype.card A):=by
 classical
 let N:ℝ:=Fintype.card A
 let E (ω:Ω):=(p+2*t)*N < (D ω).card
 have pgf:=block_transform univ ρ D p (Real.exp t) law univ (fun i => {i})
   (by intro i _ j _ ne; simpa using ne)
 have mg:(∑ ω,ρ ω*Real.exp ((D ω).card*t))=(1+(Real.exp t-1)*p)^(Fintype.card A):=by
   simpa [Real.exp_nat_mul] using pgf
 have markov:prob ρ E*Real.exp ((p+2*t)*N*t)≤ ∑ ω,ρ ω*Real.exp ((D ω).card*t):=by
   unfold prob
   rw [sum_mul]
   apply sum_le_sum
   intro ω _
   by_cases h:E ω
   · rw [if_pos h]
     exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le t0)) (pos ω)
   · rw [if_neg h,zero_mul]; positivity [pos ω]
 have upper:(1+(Real.exp t-1)*p)^(Fintype.card A)≤ Real.exp (N*((Real.exp t-1)*p)):=by
   rw [show Real.exp (N*((Real.exp t-1)*p))=_ from Real.exp_nat_mul ..]
   apply pow_le_pow_left₀
   · nlinarith [mul_nonneg (Real.exp_pos t).le p0]
   · linarith [Real.add_one_le_exp ((Real.exp t-1)*p)]
 have rem:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=t) (by simpa [abs_of_nonneg t0] using t1))).2
 have est:(Real.exp t-1)*p - (p+2*t)*t≤ -t^2:=by
   nlinarith [mul_le_mul_of_nonneg_right rem p0,mul_nonneg (sub_nonneg.mpr p1) (sq_nonneg t)]
 have h:=(le_div_iff₀ (Real.exp_pos _)).mpr ((markov.trans_eq mg).trans upper)
 rw [← Real.exp_sub] at h
 apply le_trans h (Real.exp_le_exp.mpr _)
 have:=mul_le_mul_of_nonneg_left est (show 0≤ N by dsimp [N]; positivity)
 dsimp [N] at *
 linarith
theorem prob_union (ρ:Ω→ℝ) (pos:∀ ω,0≤ ρ ω) (E F:Ω→Prop) :
   prob ρ (fun ω => E ω ∨ F ω)≤ prob ρ E+prob ρ F:=by
 classical
 unfold prob
 rw [← sum_add_distrib]
 apply sum_le_sum
 intro ω _
 by_cases a:E ω <;> by_cases b:F ω <;> simp [a,b,pos]
theorem prob_mono (ρ:Ω→ℝ) (pos:∀ ω,0≤ ρ ω) {E F:Ω→Prop}
   (sub:∀ ω,E ω→F ω):prob ρ E≤ prob ρ F:=by
 classical
 unfold prob
 apply sum_le_sum
 intro ω _
 by_cases e:E ω
 · simp [e,sub ω e]
 · by_cases f:F ω <;> simp [e,f,pos]
theorem prob_le_union (ρ:Ω→ℝ) (pos:∀ w,0≤ ρ w) {E A B:Ω→Prop}
   (cover:∀ w,E w→A w ∨ B w):prob ρ E≤ prob ρ A+prob ρ B :=
 (prob_mono ρ pos cover).trans (prob_union ρ pos A B)
def middle {n:ℕ} (hn:0 < n) (V₂:Finset (Host n)) (D:Finset (Fin n)) (q b:ℕ):Prop :=
 ∀ X:Finset (Host n),Disjoint X V₂→X.card≤ q →
   ∃ (S:Finset (Host n)) (G:Finset (Fin n)) (M:Finset (Host n × Host n)),
     S⊆X∧G⊆D∧X.card≤ S.card+b∧Covers (nd n hn) M S V₂ G
end KFiniL

namespace KBounD
open Finset KRese KFiniL
noncomputable def mean {m:ℕ} (p:ℝ) (f:(Fin m→Bool)→ℝ) :=
 ∑ w,bitMass p w*f w
def Bounded {m:ℕ} (f:(Fin m→Bool)→ℝ) (L:ℝ):Prop :=
 ∀ (i:Fin m) (w v:Fin m→Bool),(∀ j,j≠i→w j=v j)→|f w-f v|≤ L
private theorem split {m:ℕ} (p:ℝ) (f:(Fin (m+1)→Bool)→ℝ) :
   mean p f=mean p (fun w => (1-p)*f (Fin.cons false w)+p*f (Fin.cons true w)):=by
 classical
 unfold mean
 rw [← (Fin.consEquiv (fun _:Fin (m+1) => Bool)).sum_comp (fun w => bitMass p w*f w)]
 rw [Fintype.sum_prod_type,Fintype.sum_bool]
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro w _
 have wt (b:Bool):bitMass p (Fin.cons b w)=(if b then p else 1-p)*bitMass p w:=by
   unfold bitMass
   rw [Fin.prod_univ_succ]
   simp
 change bitMass p (Fin.cons true w)*f (Fin.cons true w)+bitMass p (Fin.cons false w)*f (Fin.cons false w)=_
 rw [wt,wt]; simp; ring
private theorem shrink {m:ℕ} (p L:ℝ) (p0:0≤ p) (p1:p≤ 1)
   (f:(Fin (m+1)→Bool)→ℝ) (lip:Bounded f L) :
   Bounded (fun w => (1-p)*f (Fin.cons false w)+p*f (Fin.cons true w)) L:=by
 intro i w v agree
 have h (b:Bool):=lip i.succ (Fin.cons b w) (Fin.cons b v) (by
   intro j ne
   induction j using Fin.cases with
   | zero => simp
   | succ j => simpa using agree j (fun eq => ne (congrArg Fin.succ eq)))
 rcases abs_le.mp (h false) with ⟨lo₀,hi₀⟩
 rcases abs_le.mp (h true) with ⟨lo₁,hi₁⟩
 apply abs_le.mpr
 constructor
 · linarith [mul_le_mul_of_nonneg_left lo₀ (sub_nonneg.mpr p1),mul_le_mul_of_nonneg_left lo₁ p0]
 · linarith [mul_le_mul_of_nonneg_left hi₀ (sub_nonneg.mpr p1),mul_le_mul_of_nonneg_left hi₁ p0]
private theorem two_point (p L t x y:ℝ) (p0:0≤ p) (p1:p≤ 1) (L0:0≤ L)
   (tt:|t| *L≤ 1) (gap:|x-y|≤ L) :
   let g:=(1-p)*x+p*y
   (1-p)*Real.exp (t*(x-g))+p*Real.exp (t*(y-g))≤ Real.exp ((t*L)^2):=by
 intro g
 have dx:|x-g|≤ L:=by
   rw [show x-g=p*(x-y) by dsimp [g]; ring,abs_mul,abs_of_nonneg p0]
   exact (mul_le_mul_of_nonneg_left gap p0).trans ((mul_le_mul_of_nonneg_right p1 L0).trans_eq (one_mul _))
 have dy:|y-g|≤ L:=by
   rw [show y-g=(1-p)*(y-x) by dsimp [g]; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr p1),abs_sub_comm y x]
   exact (mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr p1)).trans
     ((mul_le_mul_of_nonneg_right (show 1-p≤ 1 by linarith) L0).trans_eq (one_mul _))
 have bound (a:ℝ) (ha:|a|≤ L):Real.exp (t*a)≤ 1+t*a+(t*L)^2:=by
   have ab:|t*a|≤ |t| *L:=by rw [abs_mul]; gcongr
   have h:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ab.trans tt))).2
   have sq:=pow_le_pow_left₀ (abs_nonneg _) ab 2
   simp only [sq_abs,mul_pow] at sq
   nlinarith
 have l:=mul_le_mul_of_nonneg_left (bound _ dx) (sub_nonneg.mpr p1)
 have r:=mul_le_mul_of_nonneg_left (bound _ dy) p0
 have ez:=Real.add_one_le_exp ((t*L)^2)
 dsimp only [g] at *
 linarith
theorem mgf {m:ℕ} (p L t:ℝ) (p0:0≤ p) (p1:p≤ 1) (L0:0≤ L)
   (tt:|t| *L≤ 1) (f:(Fin m→Bool)→ℝ) (lip:Bounded f L) :
   mean p (fun w => Real.exp (t*(f w-mean p f)))≤ Real.exp (m*(t*L)^2):=by
 induction m with
 | zero => simp [mean,bitMass]
 | succ m ih =>
   let g (w:Fin m→Bool):=(1-p)*f (Fin.cons false w)+p*f (Fin.cons true w)
   have avg:mean p f=mean p g:=split p f
   have sub:=ih g (shrink p L p0 p1 f lip)
   have factor (w:Fin m→Bool) (b:Bool) :
       Real.exp (t*(f (Fin.cons b w)-mean p g)) =
       Real.exp (t*(g w-mean p g))*Real.exp (t*(f (Fin.cons b w)-g w)):=by
     rw [← Real.exp_add]; congr 1; ring
   have one (w:Fin m→Bool):=two_point p L t (f (Fin.cons false w)) (f (Fin.cons true w))
     p0 p1 L0 tt (lip 0 _ _ (by intro j ne; induction j using Fin.cases <;> simp_all))
   rw [avg,split]
   calc
     _≤ mean p (fun w => Real.exp (t*(g w-mean p g))*Real.exp ((t*L)^2)):=by
       apply sum_le_sum
       intro w _
       apply mul_le_mul_of_nonneg_left _ (bitMass_nonneg p0 p1 w)
       dsimp only
       rw [factor,factor]
       have:=mul_le_mul_of_nonneg_left (one w) (Real.exp_pos (t*(g w-mean p g))).le
       dsimp only [g] at *; linarith
     _=mean p (fun w => Real.exp (t*(g w-mean p g)))*Real.exp ((t*L)^2):=by
       simp only [mean,sum_mul,mul_assoc]
     _≤ _:=(mul_le_mul_of_nonneg_right sub (Real.exp_pos _).le).trans_eq (by
       rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring)
theorem tail {m:ℕ} (p L t x:ℝ) (p0:0≤ p) (p1:p≤ 1) (L0:0≤ L)
   (t0:0≤ t) (tt:t*L≤ 1) (f:(Fin m→Bool)→ℝ) (lip:Bounded f L) :
   prob (bitMass p) (fun w => x≤ |f w-mean p f|)≤ 2*Real.exp (m*(t*L)^2-t*x):=by
 classical
 let F (w:Fin m→Bool):=f w-mean p f
 have side (u:ℝ) (h:|u| *L≤ 1) (E:(Fin m→Bool)→Prop)
     (win:∀ w,E w→t*x≤ u*F w) :
     prob (bitMass p) E≤ Real.exp (m*(u*L)^2-t*x):=by
   rw [Real.exp_sub]
   apply (le_div_iff₀ (Real.exp_pos _)).mpr
   apply le_trans _ (mgf p L u p0 p1 L0 h f lip)
   unfold prob mean
   rw [sum_mul]
   apply sum_le_sum
   intro w _
   split
   · rename_i e
     exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (win w e)) (bitMass_nonneg p0 p1 w)
   · rw [zero_mul]; exact mul_nonneg (bitMass_nonneg p0 p1 w) (Real.exp_pos _).le
 have up:=side t (by simpa [abs_of_nonneg t0] using tt) (fun w => x≤ F w)
   (fun _ gt => mul_le_mul_of_nonneg_left gt t0)
 have low:=side (-t) (by simpa [abs_of_nonneg t0] using tt) (fun w => x≤ -F w)
   (fun _ gt => by linarith [mul_le_mul_of_nonneg_left gt t0])
 have add:prob (bitMass p) (fun w => x≤ |F w|)≤ prob (bitMass p) (fun w => x≤ F w)+
     prob (bitMass p) (fun w => x≤ -F w):=by
   unfold prob
   rw [← sum_add_distrib]
   apply sum_le_sum
   intro w _
   by_cases l:x≤ F w <;> by_cases r:x≤ -F w <;> simp [le_abs,l,r,bitMass_nonneg p0 p1]
 simp only [neg_mul,even_two.neg_pow] at low
 linarith
end KBounD

namespace KReplS
open Finset Filter KRese KBounD KFiniL KCyclP
private noncomputable def score {m:ℕ} (a:Fin m→ℕ) (w:Fin m→Bool):ℝ :=
 ∑ i,if w i then (a i:ℝ) else 0
private theorem expectation {m:ℕ} (a:Fin m→ℕ) (p:ℝ) :
   mean p (score a)=p*∑ i,(a i:ℝ):=by
 classical
 unfold mean score
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro i _
 have law:=bit_cylinders (A:=Fin m) p {i}
 simp [bitSet] at law
 calc
   _=(∑ w:Fin m→Bool,if w i then bitMass p w else 0)*a i:=by
     rw [sum_mul]
     apply sum_congr rfl
     intro w _
     cases w i <;> simp
   _=_:=by rw [law]
private theorem bounded {m:ℕ} (a:Fin m→ℕ) (cap:∀ i,a i≤ 4):Bounded (score a) 4:=by
 intro i u v agree
 unfold score
 rw [← sum_sub_distrib,sum_eq_single i]
 · cases u i <;> cases v i <;> simp [abs_of_nonneg,cap]
 · intro j _ ne
   rw [agree j ne,sub_self]
 · simp
theorem weighted_tail {m:ℕ} (a:Fin m→ℕ) (cap:∀ i,a i≤ 4)
   (p t x:ℝ) (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (t4:t*4≤ 1) :
   prob (bitMass p) (fun w => x≤ |((∑ i∈bitSet w,a i:ℕ):ℝ)-p*(∑ i,a i:ℕ)|)
    ≤ 2*Real.exp (m*(t*4)^2-t*x):=by
 simpa [expectation,score,bitSet,sum_filter] using
   (tail p 4 t x p0 p1 (by norm_num) t0 t4 _ (bounded a cap))
end KReplS

namespace KCorrT
open Finset KShifE KBounD KRese KCoup KFiniL
variable {J:Type*} [Fintype J] [DecidableEq J] {m:ℕ}
noncomputable def score (l r:J→Fin m) (p:ℝ) (w:Fin m→Bool) :=
 ∑ j,centred p (w (l j))*centred p (w (r j))
omit [Fintype J] [DecidableEq J] in
private theorem bounded_term (l r:J→Fin m) (p:ℝ) (p0:0≤ p) (p1:p≤ 1)
   (w:Fin m→Bool) (j:J):|centred p (w (l j))*centred p (w (r j))|≤ 1:=by
 rw [abs_mul]
 simpa using mul_le_mul (centre_abs p p0 p1 _) (centre_abs p p0 p1 _) (abs_nonneg _) zero_le_one
theorem lipschitz (l r:J→Fin m) (M:ℕ)
   (load:∀ i,(univ.filter (fun j => l j=i ∨ r j=i)).card≤ M)
   (p:ℝ) (p0:0≤ p) (p1:p≤ 1):Bounded (score l r p) (2*M):=by
 classical
 intro i w v same
 unfold score
 rw [← sum_sub_distrib]
 let E:=univ.filter (fun j => l j=i ∨ r j=i)
 apply (abs_sum_le_sum_abs ..).trans
 calc
   _≤ ∑ j:J,if j∈E then (2:ℝ) else 0:=by
     apply sum_le_sum
     intro j _
     by_cases h:j∈E
     · rw [if_pos h]
       exact (abs_sub _ _).trans (by linarith [bounded_term l r p p0 p1 w j,bounded_term l r p p0 p1 v j])
     · have out:¬(l j=i ∨ r j=i):=fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
       rw [same _ (fun e => out (.inl e)),same _ (fun e => out (.inr e)),sub_self,abs_zero,if_neg h]
   _≤ _:=by simp [sum_ite,E]; linarith [show ((univ.filter (fun j => l j=i ∨ r j=i)).card:ℝ)≤ M by exact_mod_cast load i]
omit [DecidableEq J] in
theorem bias (l r:J→Fin m) (p:ℝ) (p0:0≤ p) (p1:p≤ 1) :
   |mean p (score l r p)|≤ ((univ.filter (fun j => l j=r j)).card:ℝ):=by
 classical
 let θ (j:J):=mean p (fun w => centred p (w (l j))*centred p (w (r j)))
 have eq:mean p (score l r p)=∑ j,θ j:=by
   dsimp only [θ,mean,score]
   simp_rw [mul_sum]; rw [sum_comm]
 have zero (j) (ne:l j≠r j):θ j=0:=by
   have h:=centred_prod p ({l j,r j}:Finset (Fin m)) (insert_nonempty ..)
   simpa [θ,mean,weight,bitMass,prod_insert,ne] using h
 have norm:(∑ w:Fin m→Bool,bitMass p w)=1:=by simpa using bit_cylinders (A:=Fin m) p ∅
 have one (j):|θ j|≤ 1:=by
   rw [← norm]
   apply (abs_sum_le_sum_abs ..).trans
   apply sum_le_sum
   intro w _
   rw [abs_mul,abs_of_nonneg (bitMass_nonneg p0 p1 w)]
   simpa using mul_le_mul_of_nonneg_left (bounded_term l r p p0 p1 w j) (bitMass_nonneg p0 p1 w)
 rw [eq]
 apply (abs_sum_le_sum_abs ..).trans
 calc
   _≤ ∑ j:J,if l j=r j then (1:ℝ) else 0:=by
     apply sum_le_sum
     intro j _
     by_cases e:l j=r j
     · simpa [e] using one j
     · simp [e,zero j e]
   _=_:=by simp
theorem tail (l r:J→Fin m) (M:ℕ)
   (load:∀ i,(univ.filter (fun j => l j=i ∨ r j=i)).card≤ M)
   (p t x:ℝ) (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (tt:t*(2*M)≤ 1) :
   prob (bitMass p) (fun w => x+((univ.filter (fun j => l j=r j)).card:ℝ)≤ |score l r p w|) ≤
     2*Real.exp (m*(t*(2*M))^2-t*x):=by
 apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_)
   (KBounD.tail p (2*M) t x p0 p1 (by positivity) t0 tt _ (lipschitz l r M load p p0 p1))
 intro w far
 have a:=abs_sub_le (score l r p w) (mean p (score l r p)) 0
 simp only [sub_zero] at a
 linarith [bias l r p p0 p1]
end KCorrT

namespace KCyclR
open Finset KLeaf KRese KCyclP KRandS KShifE
open KCorrT KFiniL
noncomputable def offset {n:ℕ} (hn:0 < n) (x:Host n):=nd n hn 0 x
theorem colour_fibre {n:ℕ} (hn:0 < n) (i:Fin n) :
   (univ.filter (fun x => offset hn x=i)).card≤ 3:=by
 have sub:univ.filter (fun x => offset hn x=i)⊆insert 0 (endpoints 0 i):=by
   intro x hx
   by_cases e:x=0
   · simp [e]
   · exact mem_insert_of_mem ((nd_eq_iff hn (fun h => e h.symm) i).mp (mem_filter.mp hx).2)
 exact (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [endpoints_card]))
private theorem opposite {n:ℕ} (hn:0 < n) {x y:Host n} (hx:x≠0) (hy:y≠0)
   (eq:offset hn x=offset hn y):x=y ∨ x=-y:=by
 let i:=offset hn y
 have a:x∈endpoints 0 i:=(nd_eq_iff hn hx.symm i).mp eq
 have b:y∈endpoints 0 i:=(nd_eq_iff hn hy.symm i).mp rfl
 simp only [endpoints,zero_add,zero_sub,mem_insert,mem_singleton] at a b
 rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
theorem colour_collision {n:ℕ} (hn:0 < n) (d:Host n) (ne:d≠0) :
   (univ.filter (fun x => offset hn x=offset hn (x+d))).card≤ 3:=by
 let F:=univ.filter (fun x:Host n => x+x=-d)
 have one:F.card≤ 1:=by
   apply card_le_one.mpr
   intro x hx y hy
   exact kotzigMidpointInjective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
 have sub:univ.filter (fun x => offset hn x=offset hn (x+d))⊆insert 0 (insert (-d) F):=by
   intro x hx
   by_cases h:x=0
   · simp [h]
   by_cases h':x+d=0
   · have eq:x=-d:=eq_neg_of_add_eq_zero_left h'
     simp [eq]
   obtain e|e:=opposite hn h h' (mem_filter.mp hx).2
   · exact (ne (by simpa using e.symm)).elim
   · apply mem_insert_of_mem; apply mem_insert_of_mem
     apply mem_filter.mpr ⟨mem_univ _,?_⟩
     calc x+x=-(x+d)+x:=congrArg (fun y => y+x) e
          _=-d:=by abel
 have a:=card_insert_le (0:Host n) (insert (-d) F)
 have b:=card_insert_le (-d) F
 exact (card_le_card sub).trans (by omega)
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m:ℕ}
omit [DecidableEq G] in
private theorem translated (label:G→Fin m) (d:G) (i:Fin m) :
   (univ.filter (fun x => label (x+d)=i)).card=(univ.filter (fun x => label x=i)).card:=by
 let T:=univ.filter (fun x => label (x+d)=i)
 let f:=Equiv.addRight d
 have eq:T.map f.toEmbedding=univ.filter (fun x => label x=i):=by
   ext y
   constructor
   · intro h
     obtain ⟨x,hx,rfl⟩:=mem_map.mp h
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
   · intro h
     refine mem_map.mpr ⟨y-d,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
     · simpa using (mem_filter.mp h).2
     · simp [f]
 simpa [T] using congrArg Finset.card eq
private theorem load (label:G→Fin m) (fibre:∀ i,(univ.filter (fun x => label x=i)).card≤ 3)
   (d:G) (i:Fin m):(univ.filter (fun x => label x=i ∨ label (x+d)=i)).card≤ 6:=by
 rw [filter_or]
 have h:=card_union_le (univ.filter (fun x => label x=i)) (univ.filter (fun x => label (x+d)=i))
 rw [translated] at h
 exact h.trans (by have:=fibre i; omega)
def Regular (label:G→Fin m) (p κ:ℝ) (w:Fin m→Bool):Prop :=
 ∀ d:G,d≠0→|corr (fun x => centred p (w (label x))) d| < κ*Fintype.card G
theorem failure (label:G→Fin m) (size:m≤ Fintype.card G)
   (fibre:∀ i,(univ.filter (fun x => label x=i)).card≤ 3)
   (collide:∀ d:G,d≠0→(univ.filter (fun x => label x=label (x+d))).card≤ 3)
   (p κ:ℝ) (p0:0≤ p) (p1:p≤ 1) (κ0:0 < κ) (κ1:κ≤ 1) :
   prob (bitMass p) (fun w => ¬Regular label p κ w) ≤
     Fintype.card G*(2*Real.exp (κ/96-κ^2*Fintype.card G/576)):=by
 classical
 let N:ℝ:=Fintype.card G
 let t:=κ/288
 let B (d:G) (w:Fin m→Bool):=d≠0∧κ*N≤ |corr (fun x => centred p (w (label x))) d|
 have each (d:G):prob (bitMass p) (B d)≤ 2*Real.exp (κ/96-κ^2*N/576):=by
   by_cases ne:d=0
   · simp [ne,B,prob]; positivity
   have h:=KCorrT.tail label (fun x => label (x+d)) 6 (load label fibre d)
     p t (κ*N-3) p0 p1 (by dsimp [t]; positivity) (by dsimp [t]; norm_num; linarith)
   apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_) (le_trans h ?_)
   · intro w hw
     change κ*N-3+_≤ |corr (fun x => centred p (w (label x))) d|
     have b:((univ.filter (fun x => label x=label (x+d))).card:ℝ)≤ 3:=by exact_mod_cast collide d ne
     linarith [hw.2]
   · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
     have h:=mul_le_mul_of_nonneg_right (show (m:ℝ)≤ N by dsimp [N]; exact_mod_cast size) (sq_nonneg (t*12))
     dsimp [t] at *
     linarith
 have union:prob (bitMass p) (fun w => ¬Regular label p κ w)≤ ∑ d,prob (bitMass p) (B d):=by
   unfold prob
   rw [sum_comm]
   apply sum_le_sum
   intro w _
   by_cases bad:¬Regular label p κ w
   · rw [if_pos bad]
     unfold Regular at bad
     push Not at bad
     obtain ⟨d,ne,high⟩:=bad
     have ok:B d w:=⟨ne,high⟩
     have z:=single_le_sum (s:=univ) (f:=fun d => if B d w then bitMass p w else 0)
       (fun i _ => by split <;> first | exact bitMass_nonneg p0 p1 w | exact le_rfl) (mem_univ d)
     rw [if_pos ok] at z
     apply z.trans
     apply sum_le_sum
     intro j _
     by_cases b:B j w <;> simp [b]
   · rw [if_neg bad]
     apply sum_nonneg; intro d _; split <;> first | exact bitMass_nonneg p0 p1 w | exact le_rfl
 exact union.trans (by simpa [N] using sum_le_sum (s:=univ) (fun d _ => each d))
theorem vertex_failure {n:ℕ} (p κ:ℝ) (p0:0≤ p) (p1:p≤ 1) (κ0:0 < κ) (κ1:κ≤ 1) :
   prob (bitMass p) (fun w => ¬Regular (id:Host n→Host n) p κ w) ≤
     (2*n+1:ℕ)*(2*Real.exp (κ/96-κ^2*(2*n+1:ℕ)/576)):=by
 apply (failure (id:Host n→Host n) (by simp [Host]) (by
   intro i
   have eq:univ.filter (fun x:Host n => id x=i)={i}:=by ext x; simp
   rw [eq,card_singleton]; decide)
   (by intro d ne; simp [ne]) p κ p0 p1 κ0 κ1).trans_eq
 simp [Host]
theorem colour_failure {n:ℕ} (hn:0 < n) (p κ:ℝ) (p0:0≤ p) (p1:p≤ 1) (κ0:0 < κ) (κ1:κ≤ 1) :
   prob (bitMass p) (fun w => ¬Regular (offset hn) p κ w) ≤
     (2*n+1:ℕ)*(2*Real.exp (κ/96-κ^2*(2*n+1:ℕ)/576)):=by
 apply (failure (offset hn) (by simp [Host]; omega) (colour_fibre hn) (colour_collision hn)
   p κ p0 p1 κ0 κ1).trans_eq
 simp [Host]
theorem exceptional (label:G→Fin m) (p κ τ:ℝ) (p0:0≤ p) (p1:p≤ 1)
   (κ0:0≤ κ) (τ0:0≤ τ) (w:Fin m→Bool) (good:Regular label p κ w) (A:Finset G) :
   let f:=fun x => centred p (w (label x))
   let B:=univ.filter (fun d => τ≤ |∑ a∈A,f (a+d)|)
   (B.card:ℝ)*τ^2≤ A.card*(Fintype.card G+κ*(Fintype.card G:ℝ)^2):=by
 classical
 intro f B
 let N:ℝ:=Fintype.card G
 have diag:|corr f 0|≤ N:=by
   apply (abs_sum_le_sum_abs ..).trans
   have each (x:G):|f x*f (x+0)|≤ 1:=by
     rw [add_zero,abs_mul]
     exact (mul_le_mul (centre_abs p p0 p1 _) (centre_abs p p0 p1 _) (abs_nonneg _) zero_le_one).trans_eq (by ring)
   simpa [N] using sum_le_sum (s:=univ) (fun x _ => each x)
 have corrSum:(∑ d,|corr f d|)≤ N+κ*N^2:=by
   calc
     _≤ ∑ d:G,((if d=0 then N else 0)+κ*N):=by
       apply sum_le_sum
       intro d _
       by_cases eq:d=0
       · subst d; simp; linarith [mul_nonneg κ0 (show 0≤ N by dsimp [N]; positivity)]
       · simpa [eq] using (good d eq).le
     _=_:=by simp [sum_add_distrib,N]; ring
 have out:(B.card:ℝ)*τ^2≤ ∑ d,(∑ a∈A,f (a+d))^2:=by
   calc
     _=∑ _d∈B,τ^2:=by simp
     _≤ ∑ d∈B,(∑ a∈A,f (a+d))^2:=by
       apply sum_le_sum; intro d hd
       simpa only [sq_abs] using pow_le_pow_left₀ τ0 (mem_filter.mp hd).2 2
     _≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
 exact out.trans ((row_bound f A).trans (mul_le_mul_of_nonneg_left corrSum (Nat.cast_nonneg _)))
end KCyclR

namespace KNibbV
open Finset KRese KFiniL
variable {Ω I A:Type*} [Fintype Ω] [DecidableEq A]
theorem loss_pow (s:ℝ) (s0:0≤ s) (s1:s≤ 1) (m:ℕ) :
   1-s^m≤ (1-s)*m:=by
 induction m with
 | zero => simp
 | succ m ih =>
   rw [pow_succ,Nat.cast_succ]
   have h:=pow_le_one₀ s0 s1 (n:=m)
   nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s1)]
private theorem covariance_bound (s:ℝ) (s0:0≤ s) (s1:s≤ 1) (X Y:Finset A) :
   s^(X∪Y).card - s^X.card*s^Y.card≤ (1-s)*(X∩Y).card:=by
 rw [← pow_add,← card_union_add_card_inter X Y,pow_add]
 have un:=pow_le_one₀ s0 s1 (n:=(X∪Y).card)
 have inter:=pow_le_one₀ s0 s1 (n:=(X∩Y).card)
 nlinarith [loss_pow s s0 s1 (X∩Y).card,
   mul_nonneg (sub_nonneg.mpr un) (sub_nonneg.mpr inter)]
private theorem overlap_sum (T:Finset I) (row:I→Finset A) (X:Finset A) (L:ℕ)
   (load:∀ a∈X,(T.filter (fun i => a∈row i)).card≤ L) :
   (∑ j∈T,(X∩row j).card)≤ X.card*L:=by
 classical
 have eq (j):(X∩row j).card=∑ a∈X,if a∈row j then 1 else 0:=by
   simp only [sum_boole]
   congr 1
 simp_rw [eq]
 rw [sum_comm]
 calc
   _≤ ∑ _a∈X,L:=by
     apply sum_le_sum
     intro a ha
     simpa using load a ha
   _=_:=by simp
def survivors (T:Finset I) (row:I→Finset A) (coins:Ω→Finset A) (ω:Ω):ℕ :=
 (T.filter (fun i => row i⊆coins ω)).card
theorem moments (ρ:Ω→ℝ) (coins:Ω→Finset A) (s:ℝ) (s0:0≤ s) (s1:s≤ 1)
   (law:Cylinders univ ρ coins s) (T:Finset I) (row:I→Finset A) (L:ℕ)
   (load:∀ a,(T.filter (fun i => a∈row i)).card≤ L) :
   let μ:=∑ i∈T,s^(row i).card
   (∑ ω,ρ ω*survivors T row coins ω)=μ ∧
   (∑ ω,ρ ω*((survivors T row coins ω:ℝ)-μ)^2) ≤
     (1-s)*L*(∑ i∈T,((row i).card:ℝ)):=by
 classical
 intro μ
 let Z (i:I) (ω:Ω):ℝ:=if row i⊆coins ω then 1 else 0
 have count (ω:Ω):(survivors T row coins ω:ℝ)=∑ i∈T,Z i ω:=by
   simp [survivors,Z]
 have norm:(∑ ω,ρ ω)=1:=by simpa using law ∅
 have mean (i:I):(∑ ω,ρ ω*Z i ω)=s^(row i).card:=by
   simpa [Z,mul_ite] using law (row i)
 have both (i j:I):(∑ ω,ρ ω*(Z i ω*Z j ω))=s^(row i∪row j).card:=by
   rw [← law (row i∪row j)]
   apply sum_congr rfl
   intro ω _
   by_cases a:row i⊆coins ω <;> by_cases b:row j⊆coins ω <;> simp [Z,Finset.union_subset_iff,a,b]
 have avg:(∑ ω,ρ ω*survivors T row coins ω)=μ:=by
   simp_rw [count,mul_sum]
   rw [sum_comm]
   simp only [mean,μ]
 refine ⟨avg,?_⟩
 have second:(∑ ω,ρ ω*(survivors T row coins ω:ℝ)^2) =
     ∑ i∈T,∑ j∈T,s^(row i∪row j).card:=by
   simp_rw [count,pow_two,sum_mul,mul_sum]
   rw [sum_comm]
   apply sum_congr rfl
   intro i _
   rw [sum_comm]
   exact sum_congr rfl (fun j _ => both i j)
 have variance:(∑ ω,ρ ω*((survivors T row coins ω:ℝ)-μ)^2) =
     (∑ ω,ρ ω*(survivors T row coins ω:ℝ)^2) - μ^2:=by
   have expand (ω:Ω):ρ ω*((survivors T row coins ω:ℝ)-μ)^2 =
       ρ ω*(survivors T row coins ω:ℝ)^2 - (ρ ω*survivors T row coins ω)*(2*μ)+ρ ω*μ^2:=by ring
   simp_rw [expand]
   rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,norm,avg]
   ring
 rw [variance,second]
 have sq:μ^2=∑ i∈T,∑ j∈T,s^(row i).card*s^(row j).card:=by
   simp only [μ,pow_two,sum_mul,mul_sum]
   rw [sum_comm]
 rw [sq,← sum_sub_distrib]
 simp_rw [← sum_sub_distrib]
 calc
   _≤ ∑ i∈T,∑ j∈T,(1-s)*((row i∩row j).card:ℝ) :=
     sum_le_sum (fun i _ => sum_le_sum (fun j _ => covariance_bound s s0 s1 _ _))
   _≤ ∑ i∈T,(1-s)*(L*(row i).card):=by
     apply sum_le_sum
     intro i _
     rw [← mul_sum]
     apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr s1)
     rw [mul_comm]
     exact_mod_cast overlap_sum T row (row i) L (fun a _ => load a)
   _=_:=by simp [mul_sum,mul_assoc]
theorem deviation (ρ:Ω→ℝ) (nn:∀ ω,0≤ ρ ω) (coins:Ω→Finset A)
   (s:ℝ) (s0:0≤ s) (s1:s≤ 1) (law:Cylinders univ ρ coins s)
   (T:Finset I) (row:I→Finset A) (L:ℕ)
   (load:∀ a,(T.filter (fun i => a∈row i)).card≤ L) (z:ℝ) (z0:0≤ z) :
   prob ρ (fun ω => z≤ |(survivors T row coins ω:ℝ) - ∑ i∈T,s^(row i).card|)*z^2 ≤
     (1-s)*L*(∑ i∈T,((row i).card:ℝ)):=by
 classical
 apply le_trans _ (moments ρ coins s s0 s1 law T row L load).2
 unfold prob
 rw [sum_mul]
 apply sum_le_sum
 intro ω _
 split
 · rename_i h
   simpa only [sq_abs] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 h 2) (nn ω)
 · rw [zero_mul]; exact mul_nonneg (nn ω) (sq_nonneg _)
private theorem power_gap (s:ℝ) (s0:0≤ s) (s1:s≤ 1) {m n b:ℕ}
   (mn:m≤ n) (gap:n≤ m+b) :
   s^n≤ s^m∧s^m≤ s^n+(1-s)*b:=by
 refine ⟨pow_le_pow_of_le_one s0 s1 mn,?_⟩
 have eq:s^n=s^m*s^(n-m):=by rw [← pow_add]; congr 1; omega
 have h:=(loss_pow s s0 s1 (n-m)).trans (mul_le_mul_of_nonneg_left
   (Nat.cast_le.mpr (show n-m≤ b by omega)) (sub_nonneg.mpr s1))
 rw [eq]
 nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ s0 s1 (n:=m)))
     (sub_nonneg.mpr (pow_le_one₀ s0 s1 (n:=n-m)))]
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem residual_degree (ρ:Ω→ℝ) (nn:∀ ω,0≤ ρ ω) (coins:Ω→Finset A)
   (s:ℝ) (s0:0≤ s) (s1:s≤ 1) (law:Cylinders univ ρ coins s)
   (star:V→Finset A) (D k:ℕ) (regular:∀ v,(star v).card=D)
   (codeg:∀ u v,u≠v→(star u∩star v).card≤ k)
   (arity:∀ a,(univ.filter (fun v => a∈star v)).card≤ 3)
   (x:V) (T:Finset I) (coin:I ↪ A) (l r:I→V)
   (incident:∀ i∈T,coin i∈star x∧coin i∈star (l i)∧coin i∈star (r i))
   (distinct:∀ i∈T,l i≠r i∧l i≠x∧r i≠x)
   (z:ℝ) (z0:0≤ z) :
   let degree (ω:Ω):=(T.filter (fun i => star (l i)∪star (r i)⊆coins ω)).card
   prob ρ (fun ω => star x⊆coins ω ∧
       z+(1-s)*(3*k)*T.card≤ |(degree ω:ℝ)-T.card*s^(2*D)|)*z^2 ≤
     (1-s)*(3*k)*(T.card*(2*D)):=by
 classical
 intro degree
 let row (i:I):=(star (l i)∪star (r i)) \ star x
 have sizes (i:I) (hi:i∈T):(row i).card≤ 2*D∧2*D≤ (row i).card+3*k:=by
   have lr:=card_union_add_card_inter (star (l i)) (star (r i))
   have rem:=card_sdiff_add_card_inter (star (l i)∪star (r i)) (star x)
   have overlapBound:=card_union_le (star (l i)∩star x) (star (r i)∩star x)
   rw [← union_inter_distrib_right] at overlapBound
   have h:=distinct i hi
   have c₁:=codeg _ _ h.1
   have c₂:=codeg _ _ h.2.1
   have c₃:=codeg _ _ h.2.2
   simp only [regular] at lr
   dsimp [row]; omega
 let touch (v:V):=T.filter (fun i => v=l i ∨ v=r i)
 have few (v:V) (ne:v≠x):(touch v).card≤ k:=by
   have incl:(touch v).map coin⊆star x∩star v:=by
     intro a ha
     obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
     obtain ⟨ti,e⟩:=mem_filter.mp hi
     have inc:=incident i ti
     exact mem_inter.mpr ⟨inc.1,e.elim (fun eq => eq ▸ inc.2.1) (fun eq => eq ▸ inc.2.2)⟩
   simpa using (card_le_card incl).trans (codeg x v ne.symm)
 have load (a:A):(T.filter (fun i => a∈row i)).card≤ 3*k:=by
   let W:=univ.filter (fun v => a∈star v∧v≠x)
   have sw:W.card≤ 3:=(card_le_card (show W⊆univ.filter (fun v => a∈star v) from
     fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)).trans (arity a)
   have incl:T.filter (fun i => a∈row i)⊆W.biUnion touch:=by
     intro i hi
     obtain ⟨ti,h⟩:=mem_filter.mp hi
     obtain ⟨v,_⟩:=mem_sdiff.mp h
     rcases mem_union.mp v with hl|hr
     · exact mem_biUnion.mpr ⟨l i,mem_filter.mpr ⟨mem_univ _,hl,(distinct i ti).2.1⟩,
         mem_filter.mpr ⟨ti,Or.inl rfl⟩⟩
     · exact mem_biUnion.mpr ⟨r i,mem_filter.mpr ⟨mem_univ _,hr,(distinct i ti).2.2⟩,
         mem_filter.mpr ⟨ti,Or.inr rfl⟩⟩
   exact (card_le_card incl).trans ((card_biUnion_le_card_mul W touch k
     (fun v hv => few v (mem_filter.mp hv).2.2)).trans (Nat.mul_le_mul_right k sw))
 let μ:=∑ i∈T,s^(row i).card
 have bias:|μ - T.card*s^(2*D)|≤ (1-s)*(3*k)*T.card:=by
   have low:(∑ _i∈T,s^(2*D))≤ μ:=sum_le_sum (fun i hi =>
     (power_gap s s0 s1 (sizes i hi).1 (sizes i hi).2).1)
   have high:μ≤ ∑ _i∈T,(s^(2*D)+(1-s)*(3*k:ℕ)):=sum_le_sum (fun i hi =>
     (power_gap s s0 s1 (sizes i hi).1 (sizes i hi).2).2)
   simp only [sum_const,nsmul_eq_mul] at low high
   rw [abs_of_nonneg (sub_nonneg.mpr low)]
   push_cast at high
   linarith
 have sub (ω:Ω) (hx:star x⊆coins ω):degree ω=survivors T row coins ω:=by
   apply congrArg Finset.card
   apply filter_congr
   intro i _
   exact ⟨fun h => sdiff_subset.trans h,fun h a ha => by
     by_cases ax:a∈star x
     · exact hx ax
     · exact h (mem_sdiff.mpr ⟨ha,ax⟩)⟩
 have fine:=deviation ρ nn coins s s0 s1 law T row (3*k) load z z0
 refine le_trans (mul_le_mul_of_nonneg_right (prob_mono ρ nn ?_) (sq_nonneg z)) (le_trans fine ?_)
 · intro ω h
   obtain ⟨hx,far⟩:=h
   rw [sub ω hx] at far
   have triangle:=abs_sub_le (survivors T row coins ω:ℝ) μ (T.card*s^(2*D))
   change z≤ |(survivors T row coins ω:ℝ)-μ|
   linarith
 · push_cast
   apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr s1) (by positivity))
   simpa using sum_le_sum (s:=T) (fun i hi => (show ((row i).card:ℝ)≤ 2*D by exact_mod_cast (sizes i hi).1))
end KNibbV

namespace KNibbR
open Finset KRese KFiniL
variable {Ω I A V:Type*} [Fintype Ω] [DecidableEq A] [DecidableEq V]
def selected (coins:Ω→Finset A) (coin:I ↪ A) (support:I→Finset A) (i:I) (ω:Ω):Prop :=
 coin i∉coins ω∧(support i).erase (coin i)⊆coins ω
theorem edge_probability (ρ:Ω→ℝ) (coins:Ω→Finset A) (s:ℝ)
   (law:Cylinders univ ρ coins s) (coin:I ↪ A) (support:I→Finset A) (i:I)
   (inc:coin i∈support i) :
   prob ρ (selected coins coin support i)=(1-s)*s^((support i).card-1):=by
 classical
 have partition (ω:Ω) :
     (if (support i).erase (coin i)⊆coins ω then ρ ω else 0) =
     (if selected coins coin support i ω then ρ ω else 0) +
     (if support i⊆coins ω then ρ ω else 0):=by
   have eq:support i⊆coins ω ↔ coin i∈coins ω∧(support i).erase (coin i)⊆coins ω:=by
     rw [← insert_subset_iff,insert_erase inc]
   by_cases a:coin i∈coins ω <;> by_cases b:(support i).erase (coin i)⊆coins ω <;>
     simp [selected,eq,a,b]
 have sum:=sum_congr (s₁:=univ) rfl (fun ω _ => partition ω)
 rw [sum_add_distrib,law,law,card_erase_of_mem inc] at sum
 have eq:s^(support i).card=s^((support i).card-1)*s:=by
   rw [← pow_succ]
   congr 1
   have:=card_pos.mpr (show (support i).Nonempty from ⟨_,inc⟩)
   omega
 unfold prob; rw [eq] at sum; linarith
omit [Fintype Ω] [DecidableEq V] in
theorem matching (T:Finset I) (ends:I→Finset V) (star:V→Finset A)
   (coin:I ↪ A) (inc:∀ i∈T,∀ v∈ends i,coin i∈star v)
   (coins:Ω→Finset A) (ω:Ω) :
   {i | i∈T∧selected coins coin (fun j => (ends j).biUnion star) i ω}.PairwiseDisjoint ends:=by
 classical
 intro i hi j hj ne
 obtain ⟨_,a⟩:=hi
 obtain ⟨tj,b⟩:=hj
 apply disjoint_left.mpr
 intro v vi vj
 exact b.1 (a.2 (mem_erase.mpr ⟨fun eq => ne (coin.injective eq.symm),
   mem_biUnion.mpr ⟨v,vi,inc j tj v vj⟩⟩))
private theorem either_none_or_one [DecidableEq I] (S:Finset I) (h:S.card≤ 1) (r:ℝ) :
   (if S.Nonempty then r else 0)=S.card*r:=by
 by_cases e:S.Nonempty
 · rw [if_pos e,show S.card=1 by have:=card_pos.mpr e; omega]; simp
 · simp [not_nonempty_iff_eq_empty.mp e]
theorem wasted_vertex [DecidableEq I] (ρ:Ω→ℝ) (coins:Ω→Finset A)
   (s:ℝ) (s0:0≤ s) (s1:s≤ 1) (law:Cylinders univ ρ coins s)
   (xstar:Finset A) (D:ℕ) (size:xstar.card=D) (T:Finset I)
   (coin:I ↪ A) (support:I→Finset A)
   (inc:∀ i∈T,coin i∈xstar∧xstar⊆support i∧(support i).card≤ 3*D) :
   prob ρ (fun ω => ¬xstar⊆coins ω∧∀ i∈T,¬selected coins coin support i ω) ≤
     (D-T.card:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2:=by
 classical
 let hit (ω:Ω):=T.filter (fun i => selected coins coin support i ω)
 have one (ω):(hit ω).card≤ 1:=by
   apply card_le_one.mpr
   intro i hi j hj
   obtain ⟨ti,si⟩:=mem_filter.mp hi
   obtain ⟨tj,sj⟩:=mem_filter.mp hj
   by_contra ne
   exact sj.1 (si.2 (mem_erase.mpr ⟨fun eq => ne (coin.injective eq.symm),(inc i ti).2.1 (inc j tj).1⟩))
 have events (ω) :
     (if ¬xstar⊆coins ω∧∀ i∈T,¬selected coins coin support i ω then ρ ω else 0) +
     (if xstar⊆coins ω then ρ ω else 0) +
     (∑ i∈T,if selected coins coin support i ω then ρ ω else 0)=ρ ω:=by
   have sum:(∑ i∈T,if selected coins coin support i ω then ρ ω else 0) =
       (if (hit ω).Nonempty then ρ ω else 0):=by
     rw [sum_ite,either_none_or_one _ (one ω)]
     simp [hit]
   rw [sum]
   by_cases surv:xstar⊆coins ω
   · have none:∀ i∈T,¬selected coins coin support i ω:=fun i ti m => m.1 (surv (inc i ti).1)
     have empty:¬(hit ω).Nonempty:=fun ⟨i,hi⟩ => none i (mem_filter.mp hi).1 (mem_filter.mp hi).2
     simp [surv,empty]
   · by_cases e:(hit ω).Nonempty
     · obtain ⟨i,hi⟩:=e
       have no:¬∀ i∈T,¬selected coins coin support i ω:=fun h => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
       simp [surv,no,show (hit ω).Nonempty from ⟨i,hi⟩]
     · have none:∀ i∈T,¬selected coins coin support i ω:=fun i ti si => e ⟨i,mem_filter.mpr ⟨ti,si⟩⟩
       rw [if_pos ⟨surv,none⟩,if_neg surv,if_neg e]; ring
 have total:=sum_congr (s₁:=univ) rfl (fun ω _ => events ω)
 have norm:∑ ω,ρ ω=1:=by simpa using law ∅
 rw [sum_add_distrib,sum_add_distrib,law,size,sum_comm (s:=univ) (t:=T),norm] at total
 have item (i) (ti:i∈T) :
     (1-s)*(1-(1-s)*(3*D))≤ prob ρ (selected coins coin support i):=by
   rw [edge_probability ρ coins s law coin support i ((inc i ti).2.1 (inc i ti).1)]
   apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr s1)
   have power:=KNibbV.loss_pow s s0 s1 ((support i).card-1)
   have degree:(((support i).card-1:ℕ):ℝ)≤ 3*D:=by exact_mod_cast (show (support i).card-1≤ 3*D by have:=(inc i ti).2.2; omega)
   linarith [mul_le_mul_of_nonneg_left degree (sub_nonneg.mpr s1)]
 have lower:=sum_le_sum (s:=T) (fun i hi => item i hi)
 simp only [sum_const,nsmul_eq_mul] at lower
 have cap:T.card≤ D:=by
   have:T.map coin⊆xstar:=fun a ha => by
     obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
     exact (inc i hi).1
   simpa [size] using card_le_card this
 have cmp:=mul_le_mul_of_nonneg_right (show (T.card:ℝ)≤ D by exact_mod_cast cap) (show 0≤ 3*D*(1-s)^2 by positivity)
 have missing:=KNibbV.loss_pow s s0 s1 D
 let W (ω:Ω):=¬xstar⊆coins ω∧∀ i∈T,¬selected coins coin support i ω
 have wsum:prob ρ W=∑ ω,if ¬xstar⊆coins ω∧∀ i∈T,¬selected coins coin support i ω then ρ ω else 0:=by
   unfold prob
   apply sum_congr rfl
   intro ω _
   by_cases hw:W ω <;> dsimp only [W] at hw ⊢ <;> simp only [hw,if_false]
 have esum (i:I):prob ρ (selected coins coin support i)=∑ ω,if selected coins coin support i ω then ρ ω else 0:=by
   unfold prob
   apply sum_congr rfl
   intro ω _
   by_cases h:selected coins coin support i ω <;> simp [h]
 change prob ρ W≤ _
 rw [wsum]
 simp_rw [esum] at lower
 linarith only [total,lower,cmp,missing]
end KNibbR

namespace KNibbP
open Finset
variable {V I:Type*}
abbrev Coin (star:V→Finset I) (D:ℕ):=I ⊕ (Σ v:V,Fin (D-(star v).card))
def pad (star:V→Finset I) (D:ℕ) (v:V):Finset (Coin star D) :=
 (star v).disjSum (univ.map (Function.Embedding.sigmaMk v))
@[simp] theorem real_mem (star:V→Finset I) (D:ℕ) (v:V) (i:I) :
   Sum.inl i∈pad star D v ↔ i∈star v:=inl_mem_disjSum
@[simp] theorem private_mem (star:V→Finset I) (D:ℕ) (u v:V) (j:Fin (D-(star u).card)) :
   Sum.inr ⟨u,j⟩∈pad star D v ↔ u=v:=by
 simp only [pad,inr_mem_disjSum,mem_map,mem_univ,true_and]
 constructor
 · rintro ⟨i,eq⟩
   exact (congrArg Sigma.fst eq).symm
 · rintro rfl
   exact ⟨j,rfl⟩
theorem regular (star:V→Finset I) (D:ℕ) (v:V) (cap:(star v).card≤ D) :
   (pad star D v).card=D:=by simp [pad,Nat.add_sub_of_le cap]
theorem codegree [DecidableEq V] [DecidableEq I] (star:V→Finset I) (D:ℕ) (u v:V) (ne:u≠v) :
   (pad star D u∩pad star D v).card=(star u∩star v).card:=by
 have eq:pad star D u∩pad star D v=(star u∩star v).map Function.Embedding.inl:=by
   ext a
   rcases a with i|⟨w,j⟩
   · simp
   · simp [mem_map]; exact fun eq e => ne (eq.symm.trans e)
 simp [eq]
theorem arity [Fintype V] [DecidableEq V] [DecidableEq I] (star:V→Finset I) (D:ℕ)
   (three:∀ i,(univ.filter (fun v => i∈star v)).card≤ 3) (a:Coin star D) :
   (univ.filter (fun v => a∈pad star D v)).card≤ 3:=by
 rcases a with i|⟨v,j⟩
 · simpa using three i
 · have eq:univ.filter (fun w => (Sum.inr ⟨v,j⟩:Coin star D)∈pad star D w)={v}:=by
     ext w; simp [@eq_comm _ v w]
   rw [eq,card_singleton]; decide
end KNibbP

namespace KHypeR
open Finset KRese KFiniL KNibbP KNibbR
variable {V I:Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
def incident (E:Finset I) (ends:I→Finset V) (v:V):=E.filter (fun i => v∈ends i)
abbrev Coins (E:Finset I) (ends:I→Finset V) (D:ℕ):=Coin (incident E ends) D
def live (E:Finset I) (ends:I→Finset V) (D:ℕ) (w:Coins E ends D→Bool):Finset V :=
 univ.filter (fun v => pad (incident E ends) D v⊆bitSet w)
noncomputable def matchingEdges (E:Finset I) (ends:I→Finset V) (D:ℕ)
   (w:Coins E ends D→Bool):Finset I:=by
 classical exact E.filter (fun i => selected bitSet Function.Embedding.inl
   (fun j => (ends j).biUnion (pad (incident E ends) D)) i w)
def residual (E:Finset I) (ends:I→Finset V) (D:ℕ) (w:Coins E ends D→Bool):Finset I :=
 E.filter (fun i => ends i⊆live E ends D w)
theorem one_round (E:Finset I) (ends:I→Finset V) (D k:ℕ)
   (three:∀ i∈E,(ends i).card=3) (cap:∀ v,(incident E ends v).card≤ D)
   (thin:∀ x v,x≠v→(incident E ends x∩incident E ends v).card≤ k)
   (s z:ℝ) (s0:0≤ s) (s1:s≤ 1) (z0:0≤ z) :
   (∀ w,(matchingEdges E ends D w:Set I).PairwiseDisjoint ends ∧
     Disjoint ((matchingEdges E ends D w).biUnion ends) (live E ends D w)) ∧
   ∀ x,let d:ℝ:=(incident E ends x).card
     prob (bitMass s) (fun w => x∉live E ends D w∧x∉(matchingEdges E ends D w).biUnion ends)
      ≤ (D-d)*(1-s)+3*(D:ℝ)^2*(1-s)^2 ∧
     prob (bitMass s) (fun w => x∈live E ends D w ∧
       z+(1-s)*(3*k)*d≤ |((incident (residual E ends D w) ends x).card:ℝ)-d*s^(2*D)|)*z^2
      ≤ (1-s)*(3*k)*(d*(2*D)):=by
 classical
 let st:=pad (incident E ends) D
 let sup (i:I):=(ends i).biUnion st
 let c:I ↪ Coins E ends D:=Function.Embedding.inl
 have inc (i:I) (hi:i∈E) (v:V) (hv:v∈ends i):c i∈st v :=
   (real_mem ..).mpr (mem_filter.mpr ⟨hi,hv⟩)
 have reg (v:V):=regular (incident E ends) D v (cap v)
 have arit (a:Coins E ends D):(univ.filter (fun v => a∈st v)).card≤ 3:=by
   apply arity
   intro i
   by_cases hi:i∈E
   · simpa [incident,hi] using (three i hi).le
   · simp [incident,hi]
 have cod (u v:V) (ne:u≠v):(st u∩st v).card≤ k :=
   (codegree (incident E ends) D u v ne).trans_le (thin u v ne)
 have match_iff (i:I) (w:Coins E ends D→Bool) :
     i∈matchingEdges E ends D w ↔ i∈E∧selected bitSet c sup i w:=by
   simp [matchingEdges,c,sup,st]
 have alive_iff (v:V) (w:Coins E ends D→Bool):v∈live E ends D w ↔ st v⊆bitSet w:=by
   simp [live,st]
 constructor
 · intro w
   constructor
   · intro i hi j hj ne
     exact matching E ends st c inc bitSet w ((match_iff i w).mp hi) ((match_iff j w).mp hj) ne
   · apply disjoint_left.mpr
     intro v hv vl
     obtain ⟨i,hi,vi⟩:=mem_biUnion.mp hv
     obtain ⟨ei,m⟩:=(match_iff i w).mp hi
     exact m.1 ((alive_iff v w).mp vl (inc i ei v vi))
 intro x
 let T:=incident E ends x
 have ti (i) (h:i∈T):i∈E∧x∈ends i:=mem_filter.mp h
 constructor
 · have waste:=wasted_vertex (bitMass s) bitSet s s0 s1 (bit_cylinders s) (st x) D (reg x) T c sup (by
     intro i hi
     have h:=ti i hi
     refine ⟨inc i h.1 x h.2,fun a ha => mem_biUnion.mpr ⟨x,h.2,ha⟩,?_⟩
     have bound:=card_biUnion_le_card_mul (ends i) st D (fun v _ => (reg v).le)
     simpa [sup,three i h.1] using bound)
   apply le_trans (prob_mono _ (fun _ => bitMass_nonneg s0 s1 _) ?_) waste
   intro w h
   obtain ⟨dead,miss⟩:=h
   refine ⟨fun a => dead ((alive_iff x w).mpr a),?_⟩
   intro i hi m
   exact miss (mem_biUnion.mpr ⟨i,(match_iff i w).mpr ⟨(ti i hi).1,m⟩,(ti i hi).2⟩)
 · have pair (i:I):∃ l r:V,i∈T →
       l≠r∧l≠x∧r≠x∧(ends i).erase x={l,r}:=by
     by_cases hi:i∈T
     · have h:=ti i hi
       have size:((ends i).erase x).card=2:=by rw [card_erase_of_mem h.2,three i h.1]
       obtain ⟨l,r,ne,eq⟩:=card_eq_two.mp size
       have out:x∉({l,r}:Finset V):=eq ▸ notMem_erase x (ends i)
       exact ⟨l,r,fun _ => ⟨ne,fun e => out (e ▸ mem_insert_self _ _),
         fun e => out (e ▸ mem_insert_of_mem (mem_singleton_self _)),eq⟩⟩
     · exact ⟨x,x,fun h => (hi h).elim⟩
   choose l r split using pair
   have ends_eq (i:I) (hi:i∈T):ends i=insert x {l i,r i}:=by
     rw [← (split i hi).2.2.2,insert_erase (ti i hi).2]
   have bound:=KNibbV.residual_degree (bitMass s) (fun _ => bitMass_nonneg s0 s1 _)
     bitSet s s0 s1 (bit_cylinders s) st D k reg cod arit x T c l r (by
       intro i hi
       have h:=ti i hi
       exact ⟨inc i h.1 x h.2,inc i h.1 _ (by simp [ends_eq i hi]),
         inc i h.1 _ (by simp [ends_eq i hi])⟩)
     (fun i hi => ⟨(split i hi).1,(split i hi).2.1,(split i hi).2.2.1⟩) z z0
   apply le_trans (mul_le_mul_of_nonneg_right (prob_mono _ (fun _ => bitMass_nonneg s0 s1 _) ?_) (sq_nonneg z)) bound
   intro w h
   obtain ⟨alive,far⟩:=h
   refine ⟨(alive_iff x w).mp alive,?_⟩
   have eq:incident (residual E ends D w) ends x =
       T.filter (fun i => st (l i)∪st (r i)⊆bitSet w):=by
     ext i
     by_cases hi:i∈T
     · have h:=ti i hi
       simp [incident,residual,hi,h.1,ends_eq i hi,insert_subset_iff,singleton_subset_iff,alive,alive_iff,union_subset_iff]
     · have ex:¬(i∈E∧x∈ends i):=fun h => hi (mem_filter.mpr h)
       simp [hi,incident,residual]; tauto
   simpa only [eq] using far
end KHypeR

namespace KNibbC
open Finset KRese KFiniL KNibbP KHypeR
variable {Ω V I:Type*} [Fintype Ω] [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
noncomputable def count (X:Finset V) (P:V→Ω→Prop) (ω:Ω):ℕ:=by
 classical exact (X.filter (fun v => P v ω)).card
omit [Fintype V] [DecidableEq V] in
private theorem count_tail (ρ:Ω→ℝ) (nn:∀ ω,0≤ ρ ω) (X:Finset V) (P:V→Ω→Prop)
   (m:ℝ) (m0:0 < m) (error:ℝ) (bound:∀ v∈X,prob ρ (P v)≤ error) :
   prob ρ (fun ω => m≤ (count X P ω:ℝ))≤ X.card*error/m:=by
 classical
 apply (le_div_iff₀ m0).mpr
 have first:prob ρ (fun ω => m≤ (count X P ω:ℝ))*m≤ ∑ ω,ρ ω*(count X P ω:ℝ):=by
   unfold prob
   rw [sum_mul]
   apply sum_le_sum
   intro ω _
   split
   · rename_i h
     exact mul_le_mul_of_nonneg_left h (nn ω)
   · rw [zero_mul]; exact mul_nonneg (nn ω) (Nat.cast_nonneg _)
 apply first.trans
 have split (ω):ρ ω*(count X P ω:ℝ)=∑ v∈X,if P v ω then ρ ω else 0:=by
   rw [sum_ite]
   simp [count,mul_comm]
 simp_rw [split]
 rw [sum_comm]
 simpa [prob] using sum_le_sum (s:=X) bound
private theorem pick (ρ:Ω→ℝ) (nn:∀ ω,0≤ ρ ω) (norm:∑ ω,ρ ω=1)
   (F G H:Ω→Prop) (small:prob ρ F+prob ρ G+prob ρ H < 1) :
   ∃ ω,¬F ω∧¬G ω∧¬H ω:=by
 classical
 by_contra! bad
 have term (ω):ρ ω≤ (if F ω then ρ ω else 0)+(if G ω then ρ ω else 0)+(if H ω then ρ ω else 0):=by
   by_cases f:F ω <;> by_cases g:G ω <;> by_cases h:H ω <;> simp_all
 have sum:=sum_le_sum (s:=univ) (fun ω _ => term ω)
 rw [sum_add_distrib,sum_add_distrib,norm] at sum
 exact (not_lt_of_ge sum) small
theorem choose_round (E:Finset I) (ends:I→Finset V) (X:Finset V)
   (D k lo:ℕ) (three:∀ i∈E,(ends i).card=3) (cap:∀ v,(incident E ends v).card≤ D)
   (thin:∀ x v,x≠v→(incident E ends x∩incident E ends v).card≤ k)
   (minDegree:∀ x∈X,lo≤ (incident E ends x).card)
   (s z a b t:ℝ) (s0:0≤ s) (s1:s≤ 1) (z0:0 < z) (a0:0 < a) (b0:0 < b) (t0:0 < t)
   (budget:X.card*((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2)/a +
     Fintype.card V*((1-s)*(3*k)*(D*(2*D))/z^2)/b+(1-s)*3*(X.card*D)/t^2 < 1) :
   ∃ w:Coins E ends D→Bool,
     ((X \ (live E ends D w∪(matchingEdges E ends D w).biUnion ends)).card:ℝ) < a ∧
     ((univ.filter (fun x => x∈live E ends D w ∧
       z+(1-s)*(3*k)*D≤ |((incident (residual E ends D w) ends x).card:ℝ) -
         (incident E ends x).card*s^(2*D)|)).card:ℝ) < b ∧
     |((X∩live E ends D w).card:ℝ) - X.card*s^D| < t:=by
 classical
 let ρ:=@bitMass (Coins E ends D) _ s
 have nn (w):0≤ ρ w:=bitMass_nonneg s0 s1 w
 have law:=bit_cylinders (A:=Coins E ends D) s
 have norm:∑ ω,ρ ω=1:=by simpa [ρ] using law ∅
 let W x w:=x∉live E ends D w∧x∉(matchingEdges E ends D w).biUnion ends
 let B x w:=x∈live E ends D w∧z+(1-s)*(3*k)*D ≤
   |((incident (residual E ends D w) ends x).card:ℝ) - (incident E ends x).card*s^(2*D)|
 let st:=pad (incident E ends) D
 let R w:=|((X∩live E ends D w).card:ℝ) - X.card*s^D|
 have step:=one_round E ends D k three cap thin s z s0 s1 z0.le
 have ws:=count_tail ρ nn X W a a0 ((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2) (by
   intro x hx
   apply (step.2 x).1.trans
   have dd:(lo:ℝ)≤ (incident E ends x).card:=by exact_mod_cast minDegree x hx
   linarith [mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr s1)])
 have bs:=count_tail ρ nn univ B b b0 ((1-s)*(3*k)*(D*(2*D))/z^2) (by
   intro x _
   have d:((incident E ends x).card:ℝ)≤ D:=by exact_mod_cast cap x
   apply (le_div_iff₀ (sq_pos_of_pos z0)).mpr
   apply le_trans (mul_le_mul_of_nonneg_right (prob_mono ρ nn ?_) (sq_nonneg z))
     (le_trans (step.2 x).2 ?_)
   · intro w h
     exact ⟨h.1,le_trans (add_le_add_right (mul_le_mul_of_nonneg_left d
       (mul_nonneg (sub_nonneg.mpr s1) (by positivity))) _) h.2⟩
   · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d (by positivity))
       (mul_nonneg (sub_nonneg.mpr s1) (by positivity)))
 have arit (c:Coins E ends D):(X.filter (fun v => c∈st v)).card≤ 3:=by
   apply le_trans (card_le_card (filter_subset_filter _ (subset_univ X)))
   apply arity
   intro i
   by_cases hi:i∈E
   · simpa [incident,hi] using (three i hi).le
   · simp [incident,hi]
 have surv (w):KNibbV.survivors X st bitSet w=(X∩live E ends D w).card:=by
   apply congrArg Finset.card
   ext v
   simp [live,st]
 have rs:prob ρ (fun w => t≤ R w)≤ (1-s)*3*(X.card*D)/t^2:=by
   apply (le_div_iff₀ (sq_pos_of_pos t0)).mpr
   have h:=KNibbV.deviation ρ nn bitSet s s0 s1 law X st 3 arit t t0.le
   simp_rw [surv,show ∀ v,(st v).card=D from fun v => regular _ _ _ (cap v)] at h
   simpa [R] using h
 obtain ⟨w,hw,hb,hr⟩:=pick ρ nn norm (fun w => a≤ (count X W w:ℝ))
   (fun w => b≤ (count univ B w:ℝ)) (fun w => t≤ R w) (by
     simp only [card_univ] at bs
     linarith)
 have eq:X \ (live E ends D w∪(matchingEdges E ends D w).biUnion ends) =
     X.filter (fun v => W v w):=by ext v; simp [W,not_or]
 refine ⟨w,?_,?_,lt_of_not_ge hr⟩
 · have cEq:(X.filter (fun v => W v w)).card=count X W w:=by
     apply congrArg Finset.card; ext v; simp
   rw [eq,cEq]; exact lt_of_not_ge hw
 · simpa [count,B] using lt_of_not_ge hb
end KNibbC

namespace KNibbS
open Finset KHypeR KNibbC
variable {V I:Type*} [DecidableEq V] [DecidableEq I]
def prune (E:Finset I) (ends:I→Finset V) (B:Finset V):Finset I :=
 E.filter (fun i => Disjoint (ends i) B)
theorem prune_loss (E:Finset I) (ends:I→Finset V) (B:Finset V)
   (x:V) (k:ℕ)
   (thin:∀ v∈B,(incident E ends x∩incident E ends v).card≤ k) :
   (incident E ends x).card≤ (incident (prune E ends B) ends x).card+B.card*k:=by
 classical
 let T:=incident E ends x
 let T':=incident (prune E ends B) ends x
 have sub:T'⊆T:=by
   intro i hi
   obtain ⟨h,xm⟩:=mem_filter.mp hi
   exact mem_filter.mpr ⟨(mem_filter.mp h).1,xm⟩
 have diff:T \ T'⊆B.biUnion (fun v => T∩incident E ends v):=by
   intro i hi
   obtain ⟨h,nh⟩:=mem_sdiff.mp hi
   obtain ⟨ei,xi⟩:=mem_filter.mp h
   have touch:¬Disjoint (ends i) B:=fun di => nh (mem_filter.mpr ⟨mem_filter.mpr ⟨ei,di⟩,xi⟩)
   obtain ⟨v,vi,vb⟩:=not_disjoint_iff.mp touch
   exact mem_biUnion.mpr ⟨v,vb,mem_inter.mpr ⟨h,mem_filter.mpr ⟨ei,vi⟩⟩⟩
 have bound:=(card_le_card diff).trans (card_biUnion_le_card_mul B _ k thin)
 have eq:=card_sdiff_add_card_eq_card sub
 change T.card≤ T'.card+_
 omega
structure Step (E:Finset I) (ends:I→Finset V) (X:Finset V) (s:ℝ)
   (D:ℕ) (t waste:ℝ) (D' lo':ℕ) where
 matching:Finset I
 nextEdges:Finset I
 nextSources:Finset V
 fromEdges:matching⊆E
 nextSub:nextEdges⊆E
 sourceSub:nextSources⊆X
 pairwise:(matching:Set I).PairwiseDisjoint ends
 separate:Disjoint (matching.biUnion ends) (nextEdges.biUnion ends)
 uncovered:((X \ (matching.biUnion ends∪nextSources)).card:ℝ)≤ waste
 size:(nextSources.card:ℝ)≤ X.card*s^D+t
 upper:∀ v,(incident nextEdges ends v).card≤ D'
 lower:∀ v∈nextSources,lo'≤ (incident nextEdges ends v).card
theorem step [Fintype V] [Fintype I] (E:Finset I) (ends:I→Finset V) (X:Finset V)
   (D k lo D' lo':ℕ) (three:∀ i∈E,(ends i).card=3) (cap:∀ v,(incident E ends v).card≤ D)
   (thin:∀ x v,x≠v→(incident E ends x∩incident E ends v).card≤ k)
   (minDegree:∀ x∈X,lo≤ (incident E ends x).card)
   (s z a b t:ℝ) (s0:0≤ s) (s1:s≤ 1) (z0:0 < z) (a0:0 < a) (b0:0 < b) (t0:0 < t)
   (budget:X.card*((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2)/a +
     Fintype.card V*((1-s)*(3*k)*(D*(2*D))/z^2)/b+(1-s)*3*(X.card*D)/t^2 < 1)
   (ceiling:(D:ℝ)*s^(2*D)+(z+(1-s)*(3*k)*D)≤ D')
   (floor:(lo':ℝ)+(z+(1-s)*(3*k)*D)+b*k≤ lo*s^(2*D)) :
   Nonempty (Step E ends X s D t (a+b) D' lo'):=by
 classical
 obtain ⟨w,waste,bad,sz⟩:=choose_round E ends X D k lo three cap thin minDegree s z a b t s0 s1 z0 a0 b0 t0 budget
 let A:=live E ends D w
 let F:=residual E ends D w
 let M:=matchingEdges E ends D w
 let err:=z+(1-s)*(3*k)*D
 let B:=univ.filter (fun x => x∈A∧err≤ |((incident F ends x).card:ℝ) - (incident E ends x).card*s^(2*D)|)
 let Y:=(X∩A) \ B
 let F':=prune F ends B
 have bs:(B.card:ℝ) < b:=bad
 have xm:M⊆E:=filter_subset _ _
 have fx:F⊆E:=filter_subset _ _
 have f'f:F'⊆F:=filter_subset _ _
 have yX:Y⊆X:=sdiff_subset.trans inter_subset_left
 have sat:F.biUnion ends⊆A:=by
   intro x hx
   obtain ⟨i,hi,xi⟩:=mem_biUnion.mp hx
   exact (mem_filter.mp hi).2 xi
 have chosen:=(one_round E ends D k three cap thin s z s0 s1 z0.le).1 w
 have regular (v:V) (hv:v∈A) (out:v∉B) :
     |((incident F ends v).card:ℝ)-(incident E ends v).card*s^(2*D)| < err:=by
   exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,hv,far⟩))
 have subset (v):incident F' ends v⊆incident F ends v:=filter_subset_filter _ f'f
 have coveredSub:F'.biUnion ends⊆F.biUnion ends:=by
   intro v hv
   obtain ⟨i,hi,vi⟩:=mem_biUnion.mp hv
   exact mem_biUnion.mpr ⟨i,f'f hi,vi⟩
 refine ⟨⟨M,F',Y,xm,f'f.trans fx,yX,chosen.1,chosen.2.mono_right (coveredSub.trans sat),?_,?_,?_,?_⟩⟩
 · have lost:X \ (M.biUnion ends∪Y)⊆(X \ (A∪M.biUnion ends))∪B:=by
     intro x hx
     simp only [Y,mem_sdiff,mem_union,mem_inter] at hx ⊢
     tauto
   have cnt:=(card_le_card lost).trans (card_union_le _ _)
   have num:((X \ (M.biUnion ends∪Y)).card:ℝ)≤ (X \ (A∪M.biUnion ends)).card+B.card:=by exact_mod_cast cnt
   change ((X \ (A∪M.biUnion ends)).card:ℝ) < a at waste
   linarith
 · have h:=(abs_lt.mp sz).2
   have sub:Y⊆X∩A:=sdiff_subset
   have c:(Y.card:ℝ)≤ (X∩A).card:=by exact_mod_cast card_le_card sub
   change _ - _ < _ at h
   dsimp only [A] at c
   linarith
 · intro v
   by_cases mem:v∈A∧v∉B
   · have h:=(abs_lt.mp (regular v mem.1 mem.2)).2
     have c:((incident F' ends v).card:ℝ)≤ (incident F ends v).card:=by exact_mod_cast card_le_card (subset v)
     have d:((incident E ends v).card:ℝ)*s^(2*D)≤ D*s^(2*D) :=
       mul_le_mul_of_nonneg_right (by exact_mod_cast cap v) (pow_nonneg s0 _)
     exact_mod_cast (show ((incident F' ends v).card:ℝ)≤ D' by dsimp [err] at h; linarith)
   · have empty:incident F' ends v=∅:=by
       apply eq_empty_iff_forall_notMem.mpr
       intro i hi
       obtain ⟨ei,vi⟩:=mem_filter.mp hi
       obtain ⟨fi,dis⟩:=mem_filter.mp ei
       exact mem ⟨(mem_filter.mp fi).2 vi,fun vb => disjoint_left.mp dis vi vb⟩
     simp [empty]
 · intro v hv
   obtain ⟨inXA,notB⟩:=mem_sdiff.mp hv
   obtain ⟨vx,va⟩:=mem_inter.mp inXA
   have h:=(abs_lt.mp (regular v va notB)).1
   have cnt:=prune_loss F ends B v k (fun u ub =>
     (card_le_card (inter_subset_inter (filter_subset_filter _ fx) (filter_subset_filter _ fx))).trans
       (thin v u (fun eq => notB (eq ▸ ub))))
   have loss:((incident F ends v).card:ℝ)≤ (incident F' ends v).card+B.card*k:=by exact_mod_cast cnt
   have min:=mul_le_mul_of_nonneg_right (show (lo:ℝ)≤ (incident E ends v).card by exact_mod_cast minDegree v vx) (pow_nonneg s0 (2*D))
   have bc:=mul_le_mul_of_nonneg_right bs.le (show 0≤ (k:ℝ) by positivity)
   exact_mod_cast (show (lo':ℝ)≤ (incident F' ends v).card by dsimp [err] at h; linarith)
end KNibbS

namespace KNibbI
open Finset KHypeR KNibbS
variable {V I:Type*} [DecidableEq V] [DecidableEq I]
structure State where
 cap:ℕ
 low:ℕ
 sources:ℝ
structure Rates where
 s:ℝ
 z:ℝ
 a:ℝ
 b:ℝ
 t:ℝ
structure Admissible (vertices k:ℕ) (old new:State) (r:Rates):Prop where
 s0:0≤ r.s
 s1:r.s≤ 1
 z0:0 < r.z
 a0:0 < r.a
 b0:0 < r.b
 t0:0 < r.t
 ordered:old.low≤ old.cap
 budget:old.sources*(((old.cap:ℝ)-old.low)*(1-r.s)+3*(old.cap:ℝ)^2*(1-r.s)^2)/r.a +
   vertices*((1-r.s)*(3*k)*(old.cap*(2*old.cap:ℝ))/r.z^2)/r.b +
   (1-r.s)*3*(old.sources*old.cap)/r.t^2 < 1
 upper:(old.cap:ℝ)*r.s^(2*old.cap)+(r.z+(1-r.s)*(3*k)*old.cap)≤ new.cap
 lower:(new.low:ℝ)+(r.z+(1-r.s)*(3*k)*old.cap)+r.b*k≤ old.low*r.s^(2*old.cap)
 size:old.sources*r.s^old.cap+r.t≤ new.sources
omit [DecidableEq I] in
private theorem vertices_mono {P Q:Finset I} (ends:I→Finset V) (pq:P⊆Q) :
   P.biUnion ends⊆Q.biUnion ends:=by
 intro v hv
 obtain ⟨i,hi,vi⟩:=mem_biUnion.mp hv
 exact mem_biUnion.mpr ⟨i,pq hi,vi⟩
theorem iterate [Fintype V] [Fintype I] (ends:I→Finset V) (k:ℕ)
   (st:ℕ→State) (rate:ℕ→Rates) (m:ℕ)
   (valid:∀ j < m,Admissible (Fintype.card V) k (st (j+1)) (st j) (rate j))
   (E:Finset I) (X:Finset V) (three:∀ i∈E,(ends i).card=3)
   (cap:∀ v,(incident E ends v).card≤ (st m).cap)
   (thin:∀ x v,x≠v→(incident E ends x∩incident E ends v).card≤ k)
   (minDeg:∀ x∈X,(st m).low≤ (incident E ends x).card)
   (size:(X.card:ℝ)≤ (st m).sources) :
   ∃ M⊆E,(M:Set I).PairwiseDisjoint ends ∧
     ((X \ M.biUnion ends).card:ℝ)≤ (st 0).sources+∑ j∈range m,((rate j).a+(rate j).b):=by
 classical
 induction m generalizing E X with
 | zero =>
   exact ⟨∅,empty_subset _,by simp,by simpa using size⟩
 | succ m ih =>
   let r:=rate m
   let old:=st (m+1)
   let new:=st m
   have h:Admissible (Fintype.card V) k old new r:=valid m (by omega)
   have fit:X.card*(((old.cap:ℝ)-old.low)*(1-r.s)+3*(old.cap:ℝ)^2*(1-r.s)^2)/r.a +
       Fintype.card V*((1-r.s)*(3*k)*(old.cap*(2*old.cap:ℝ))/r.z^2)/r.b +
       (1-r.s)*3*(X.card*old.cap)/r.t^2 < 1:=by
     apply lt_of_le_of_lt _ h.budget
     have sign:0≤ (old.cap:ℝ)-old.low:=sub_nonneg.mpr (Nat.cast_le.mpr h.ordered)
     have sp:=sub_nonneg.mpr h.s1
     change (X.card:ℝ)≤ old.sources at size
     gcongr
     exact h.a0.le
   obtain ⟨z⟩:=step E ends X old.cap k old.low new.cap new.low three cap thin minDeg
     r.s r.z r.a r.b r.t h.s0 h.s1 h.z0 h.a0 h.b0 h.t0 fit h.upper h.lower
   have small:(z.nextSources.card:ℝ)≤ new.sources:=z.size.trans ((add_le_add_left
     (mul_le_mul_of_nonneg_right size (pow_nonneg h.s0 _)) _).trans h.size)
   obtain ⟨N,nSub,nMatch,nLoss⟩:=ih (fun j hj => valid j (by omega)) z.nextEdges z.nextSources
     (fun i hi => three i (z.nextSub hi)) z.upper (fun u v ne =>
       (card_le_card (inter_subset_inter (filter_subset_filter _ z.nextSub) (filter_subset_filter _ z.nextSub))).trans (thin u v ne))
     z.lower small
   have cross:=z.separate.mono_right (vertices_mono ends nSub)
   have sep {i j} (a:i∈z.matching) (b:j∈N):Disjoint (ends i) (ends j) :=
     cross.mono (fun _ h => mem_biUnion.mpr ⟨i,a,h⟩) (fun _ h => mem_biUnion.mpr ⟨j,b,h⟩)
   refine ⟨z.matching∪N,union_subset z.fromEdges (nSub.trans z.nextSub),?_,?_⟩
   · intro i hi j hj ne
     rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
     · exact z.pairwise a b ne
     · exact sep a b
     · exact (sep b a).symm
     · exact nMatch a b ne
   · have incl:X \ (z.matching∪N).biUnion ends ⊆
         (X \ (z.matching.biUnion ends∪z.nextSources))∪(z.nextSources \ N.biUnion ends):=by
       intro x hx
       simp only [union_biUnion,mem_sdiff,mem_union] at hx ⊢
       tauto
     have add:=(card_le_card incl).trans (card_union_le _ _)
     have total:((X \ (z.matching∪N).biUnion ends).card:ℝ) ≤
         (X \ (z.matching.biUnion ends∪z.nextSources)).card+(z.nextSources \ N.biUnion ends).card:=by exact_mod_cast add
     rw [sum_range_succ]
     have w:=z.uncovered
     dsimp [r] at w
     linarith
end KNibbI

namespace KNibbSc
open KNibbI
noncomputable def rates (D:ℕ) (δ z a b t:ℝ):Rates :=
 ⟨Real.exp (-δ/D),z,a,b,t⟩
theorem admissible (v k:ℕ) (old new:State) (Dpos:0 < old.cap)
   (δ z a b t:ℝ) (δ0:0≤ δ) (z0:0 < z) (a0:0 < a) (b0:0 < b) (t0:0 < t)
   (ord:old.low≤ old.cap) (H:0≤ old.sources)
   (budget:old.sources*(((old.cap:ℝ)-old.low)*(δ/old.cap)+3*δ^2)/a +
     v*(6*k*δ*old.cap/z^2)/b+3*δ*old.sources/t^2 < 1)
   (upper:(old.cap:ℝ)*Real.exp (-2*δ)+(z+3*k*δ)≤ new.cap)
   (lower:(new.low:ℝ)+(z+3*k*δ)+b*k≤ old.low*Real.exp (-2*δ))
   (size:old.sources*Real.exp (-δ)+t≤ new.sources) :
   Admissible v k old new (rates old.cap δ z a b t):=by
 let D:ℝ:=old.cap
 let s:=Real.exp (-δ/D)
 have d0:0 < D:=by dsimp [D]; exact_mod_cast Dpos
 have s0:0≤ s:=(Real.exp_pos _).le
 have s1:s≤ 1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) d0.le)
 have gap:1-s≤ δ/D:=by dsimp [s]; rw [neg_div]; linarith [Real.add_one_le_exp (-(δ/D))]
 have prod:(1-s)*D≤ δ:=(le_div_iff₀ d0).mp gap
 have sp:0≤ 1-s:=sub_nonneg.mpr s1
 have survival:s^old.cap=Real.exp (-δ):=by
   dsimp [s]
   rw [← Real.exp_nat_mul]
   congr 1
   change D*(-δ/D)=-δ
   field_simp
 have drift:s^(2*old.cap)=Real.exp (-2*δ):=by
   rw [Nat.mul_comm,pow_mul,survival,← Real.exp_nat_mul]
   congr 1; push_cast; ring
 have err:(1-s)*(3*k)*D≤ 3*k*δ:=by
   linarith [mul_le_mul_of_nonneg_left prod (show 0≤ (3:ℝ)*k by positivity)]
 refine ⟨s0,s1,z0,a0,b0,t0,ord,?_,?_,?_,?_⟩
 · change old.sources*((D-old.low)*(1-s)+3*D^2*(1-s)^2)/a +
     v*((1-s)*(3*k)*(D*(2*D))/z^2)/b+(1-s)*3*(old.sources*D)/t^2 < 1
   apply lt_of_le_of_lt _ budget
   have dlow:0≤ D-old.low:=sub_nonneg.mpr (Nat.cast_le.mpr ord)
   have x₁:=mul_le_mul_of_nonneg_left gap dlow
   have x₂:=pow_le_pow_left₀ (mul_nonneg sp d0.le) prod 2
   have aa:(D-old.low)*(1-s)+3*D^2*(1-s)^2≤ (D-old.low)*(δ/D)+3*δ^2:=by
     linarith
   have bb:(1-s)*(3*k)*(D*(2*D))≤ 6*k*δ*D:=by
     linarith [mul_le_mul_of_nonneg_left prod (show 0≤ (6:ℝ)*k*D by positivity)]
   have cc:(1-s)*3*(old.sources*D)≤ 3*δ*old.sources:=by
     linarith [mul_le_mul_of_nonneg_left prod (show 0≤ 3*old.sources by positivity)]
   exact add_le_add (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left aa H) a0.le)
     (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bb (sq_nonneg z))
       (Nat.cast_nonneg _)) b0.le)) (div_le_div_of_nonneg_right cc (sq_nonneg t))
 · change D*s^(2*old.cap)+(z+(1-s)*(3*k)*D)≤ _
   rw [drift]; dsimp only [D] at *; linarith
 · change (new.low:ℝ)+(z+(1-s)*(3*k)*D)+b*k≤ old.low*s^(2*old.cap)
   rw [drift]; dsimp only [D] at *; linarith
 · change old.sources*s^old.cap+t≤ _
   rwa [survival]
end KNibbSc

namespace KNibbS4
open KNibbI KNibbSc
noncomputable def scaled (N:ℕ) (d l H:ℝ):State :=
 ⟨⌈d*N⌉₊,⌊l*N⌋₊,H*N⟩
theorem transition (N k:ℕ) (d l H d' l' H' δ z a b t:ℝ)
   (d0:0 < d) (l0:0≤ l) (l'0:0≤ l') (ld:l≤ d) (H0:0≤ H)
   (δ0:0 < δ) (z0:0 < z) (a0:0 < a) (b0:0 < b) (t0:0 < t)
   (gap:d-l≤ δ*d/2) (waste:16*H*δ^2≤ a)
   (upper:d*Real.exp (-2*δ)+2*z≤ d')
   (lower:l'+2*z+b*k≤ l*Real.exp (-2*δ))
   (size:H*Real.exp (-δ)+t≤ H')
   (N0:0 < N) (rounding:4≤ δ*d*N)
   (room:1+3*k*δ≤ z*N)
   (var₁:24*k*δ*(d+1)≤ z^2*b*N)
   (var₂:12*δ*H≤ t^2*N) :
   Admissible N k (scaled N d l H) (scaled N d' l' H')
     (rates (scaled N d l H).cap δ (z*N) (a*N) (b*N) (t*N)):=by
 let D:ℝ:=⌈d*N⌉₊
 let L:ℝ:=⌊l*N⌋₊
 have n0:0 < (N:ℝ):=by exact_mod_cast N0
 have n1:(1:ℝ)≤ N:=by exact_mod_cast N0
 have dL:d*N≤ D:=Nat.le_ceil _
 have dU:D≤ d*N+1:=(Nat.ceil_lt_add_one (mul_nonneg d0.le n0.le)).le
 have lL:l*N≤ L+1:=(Nat.lt_floor_add_one _).le
 have lU:L≤ l*N:=Nat.floor_le (mul_nonneg l0 n0.le)
 have D0:0 < D:=lt_of_lt_of_le (mul_pos d0 n0) dL
 have nD:0 < (scaled N d l H).cap:=by
   dsimp [D] at D0; dsimp [scaled]; exact_mod_cast D0
 have ordered:(scaled N d l H).low≤ (scaled N d l H).cap:=by
   have cmp:=lU.trans ((mul_le_mul_of_nonneg_right ld n0.le).trans dL)
   dsimp [D,L] at cmp; dsimp [scaled]; exact_mod_cast cmp
 have frac:(D-L)*(δ/D)≤ δ^2:=by
   rw [← mul_div_assoc,div_le_iff₀ D0]
   have e:D-L≤ δ*D:=by
     linarith [mul_le_mul_of_nonneg_right gap n0.le,mul_le_mul_of_nonneg_left dL δ0.le]
   nlinarith only [mul_le_mul_of_nonneg_right e δ0.le]
 have ev:Real.exp (-2*δ)≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 have ev0:=(Real.exp_pos (-2*δ)).le
 apply admissible N k _ _ nD δ _ _ _ _ δ0.le (mul_pos z0 n0) (mul_pos a0 n0) (mul_pos b0 n0)
   (mul_pos t0 n0) ordered (mul_nonneg H0 n0.le)
 · change H*N*((D-L)*(δ/D)+3*δ^2)/(a*N) +
     N*(6*k*δ*D/(z*N)^2)/(b*N)+3*δ*(H*N)/(t*N)^2 < 1
   have first:H*N*((D-L)*(δ/D)+3*δ^2)/(a*N)≤ 1/4:=by
     apply (div_le_iff₀ (mul_pos a0 n0)).mpr
     nlinarith only [mul_le_mul_of_nonneg_left frac (mul_nonneg H0 n0.le),mul_le_mul_of_nonneg_right waste n0.le]
   have second:N*(6*k*δ*D/(z*N)^2)/(b*N)≤ 1/4:=by
     have dB:D≤ (d+1)*N:=by linarith
     have bb:=mul_le_mul_of_nonneg_left dB (show 0≤ 24*(k:ℝ)*δ by positivity)
     apply (div_le_iff₀ (mul_pos b0 n0)).mpr
     rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (mul_pos z0 n0))]
     nlinarith only [mul_le_mul_of_nonneg_right bb n0.le,
       mul_le_mul_of_nonneg_right var₁ (sq_nonneg (N:ℝ))]
   have third:3*δ*(H*N)/(t*N)^2≤ 1/4:=by
     apply (div_le_iff₀ (sq_pos_of_pos (mul_pos t0 n0))).mpr
     nlinarith only [mul_le_mul_of_nonneg_right var₂ n0.le]
   linarith
 · change D*Real.exp (-2*δ)+(z*N+3*k*δ)≤ (⌈d'*N⌉₊:ℝ)
   apply le_trans _ (Nat.le_ceil _)
   linarith [mul_le_mul_of_nonneg_right dU ev0,mul_le_mul_of_nonneg_right upper n0.le]
 · change (⌊l'*N⌋₊:ℝ)+(z*N+3*k*δ)+b*N*k≤ L*Real.exp (-2*δ)
   have fl:=Nat.floor_le (mul_nonneg l'0 n0.le)
   linarith [mul_le_mul_of_nonneg_right lL ev0,mul_le_mul_of_nonneg_right lower n0.le]
 · change H*N*Real.exp (-δ)+t*N≤ H'*N
   linarith [mul_le_mul_of_nonneg_right size n0.le]
open Filter
end KNibbS4

namespace KRainN
open Finset KDist KHypeR
universe u v
variable {V:Type u} {K:Type v} [DecidableEq V] [DecidableEq K]
abbrev Node (V K:Type*):=V ⊕ (V ⊕ K)
def ends (c:V→V→K) (e:V × V):Finset (Node V K) :=
 {.inl e.1,.inr (.inl e.2),.inr (.inr (c e.1 e.2))}
@[simp] private theorem left_mem (c:V→V→K) (e:V × V) (x:V) :
   Sum.inl x∈ends c e ↔ x=e.1:=by simp [ends]
@[simp] private theorem right_mem (c:V→V→K) (e:V × V) (x:V) :
   Sum.inr (Sum.inl x)∈ends c e ↔ x=e.2:=by simp [ends]
@[simp] private theorem colour_mem (c:V→V→K) (e:V × V) (d:K) :
   Sum.inr (Sum.inr d)∈ends c e ↔ d=c e.1 e.2:=by simp [ends]
theorem thin (E:Finset (V × V)) (c:V→V→K) (k:ℕ) (k1:1≤ k)
   (left:∀ x d,(E.filter (fun e => x=e.1∧d=c e.1 e.2)).card≤ k)
   (right:∀ y d,(E.filter (fun e => y=e.2∧d=c e.1 e.2)).card≤ k)
   (a b:Node V K) (ne:a≠b) :
   (incident E (ends c) a∩incident E (ends c) b).card≤ k:=by
 classical
 have split (u v:Node V K):incident E (ends c) u∩incident E (ends c) v =
     E.filter (fun e => u∈ends c e∧v∈ends c e):=by
   ext; simp [incident]; tauto
 rw [split]
 have xy (x y:V):(E.filter (fun e => x=e.1∧y=e.2)).card≤ k:=by
   apply le_trans _ k1
   apply card_le_one.mpr
   intro e he f hf
   have a:=(mem_filter.mp he).2
   have b:=(mem_filter.mp hf).2
   exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)
 rcases a with x|y|d <;> rcases b with x'|y'|d'
 · have n:x≠x':=fun eq => ne (congrArg Sum.inl eq)
   simp [fun e:V × V => show ¬(x=e.1∧x'=e.1) from fun h => n (h.1.trans h.2.symm)]
 · simpa using xy x y'
 · simpa using left x d'
 · simpa [and_comm] using xy x' y
 · have n:y≠y':=fun eq => ne (eq ▸ rfl)
   simp [fun e:V × V => show ¬(y=e.2∧y'=e.2) from fun h => n (h.1.trans h.2.symm)]
 · simpa using right y d'
 · simpa [and_comm] using left x' d
 · simpa [and_comm] using right y' d
 · have n:d≠d':=fun eq => ne (eq ▸ rfl)
   simp [fun e:V × V => show ¬(d=c e.1 e.2∧d'=c e.1 e.2) from fun h => n (h.1.trans h.2.symm)]
end KRainN

namespace KReguM
open Finset KRandS KCyclP KDist KFiniL
def Regularized {n:ℕ} (hn:0 < n) (Z:Finset (Host n)) (D:Finset (Fin n))
   (p γ:ℝ) (q a:ℕ):Prop :=
 let N:=2*Fintype.card (Host n)+Fintype.card (Fin n)
 ∀ U:Finset (Host n),U.card=q→Disjoint U Z →
   ∃ (S:Finset (Host n)) (E:Finset (Host n × Host n)),
     S⊆U∧U.card≤ S.card+a∧E⊆U ×ˢ Z∧(∀ e∈E,nd n hn e.1 e.2∈D) ∧
     (∀ x,(E.filter (fun e => x=e.1)).card≤ ⌈(p+γ)*N⌉₊) ∧
     (∀ y,(E.filter (fun e => y=e.2)).card≤ ⌈(p+γ)*N⌉₊) ∧
     (∀ d,(E.filter (fun e => d=nd n hn e.1 e.2)).card≤ ⌈(p+γ)*N⌉₊) ∧
     (∀ x∈S,⌊(p-γ)*N⌋₊≤ (E.filter (fun e => x=e.1)).card)
theorem local_bounds {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (dis:Disjoint U Z)
   (E:Finset (Host n × Host n)) (sub:E⊆U ×ˢ Z) :
   (∀ x d,(E.filter (fun e => x=e.1∧d=nd n hn e.1 e.2)).card≤ 2) ∧
   (∀ y d,(E.filter (fun e => y=e.2∧d=nd n hn e.1 e.2)).card≤ 2):=by
 have diff {x y} (e:(x,y)∈E):x≠y:=by
   have h:=mem_product.mp (sub e)
   exact fun eq => disjoint_left.mp dis h.1 (eq ▸ h.2)
 constructor
 · intro x d
   let N:=neighbours (nd n hn) x d
   have incl:E.filter (fun e => x=e.1∧d=nd n hn e.1 e.2)⊆N.image (fun y => (x,y)):=by
     rintro ⟨u,v⟩ e
     obtain ⟨he,rfl,rfl⟩:=mem_filter.mp e
     exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(diff he).symm,rfl⟩,rfl⟩
   exact (card_le_card incl).trans (card_image_le.trans (nd_two hn x d).le)
 · intro y d
   let N:=neighbours (nd n hn) y d
   have incl:E.filter (fun e => y=e.2∧d=nd n hn e.1 e.2)⊆N.image (fun x => (x,y)):=by
     rintro ⟨u,v⟩ e
     obtain ⟨he,rfl,rfl⟩:=mem_filter.mp e
     exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,diff he,nd_symm hn _ _⟩,rfl⟩
   exact (card_le_card incl).trans (card_image_le.trans (nd_two hn y d).le)
end KReguM

namespace KReseC
open Finset KLeaf KRandS KCyclP KRese KShifE KCyclR
noncomputable def raw {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (D:Finset (Fin n)) :=
 (U ×ˢ Z).filter (fun e => nd n hn e.1 e.2∈D)
private theorem translation {n:ℕ} (hn:0 < n) (u v:Host n) (ne:u≠v) :
   nd n hn u v=offset hn (v-u):=by
 let i:=nd n hn u v
 have pos:(0:Host n)≠v-u:=(sub_ne_zero.mpr ne.symm).symm
 apply Eq.symm
 apply (nd_eq_iff hn pos i).mpr
 have h:=(nd_eq_iff hn ne i).mp rfl
 simp only [endpoints,mem_insert,mem_singleton] at h ⊢
 rcases h with h|h
 · exact Or.inl (by rw [h]; abel)
 · exact Or.inr (by rw [h]; abel)
theorem centred_sum {m:ℕ} {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (A:Finset G) (l:G→Fin m) (w:Fin m→Bool) (p:ℝ) (j:G) :
   (∑ a∈A,centred p (w (l (a+j))))=((A.filter (fun a => w (l (a+j)))).card:ℝ)-p*A.card:=by
 have term (a:G):centred p (w (l (a+j)))=(if w (l (a+j)) then 1 else 0)-p:=by
   cases w (l (a+j)) <;> simp [centred]
 simp_rw [term,sum_sub_distrib]
 simp [mul_comm]
theorem left_count {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (w:Fin n→Bool)
   (sep:Disjoint U Z) (p:ℝ) (x:Host n) (hx:x∈U) :
   (((raw hn U Z (bitSet w)).filter (fun e => x=e.1)).card:ℝ)-p*Z.card =
     ∑ y∈Z,centred p (w (offset hn (y+-x))):=by
 rw [centred_sum]
 let Y:=Z.filter (fun y => w (offset hn (y+-x)))
 have eq:(raw hn U Z (bitSet w)).filter (fun e => x=e.1)=Y.image (fun y => (x,y)):=by
   ext ⟨u,y⟩
   by_cases ex:x=u
   · subst u
     by_cases yz:y∈Z
     · have ne:x≠y:=fun eq => disjoint_left.mp sep hx (eq ▸ yz)
       simp [raw,Y,bitSet,translation hn x y ne,sub_eq_add_neg,yz,hx]
     · simp [raw,Y,yz]
   · simp [raw,Y,ex]
 rw [eq,card_image_of_injective _ (fun a b e => congrArg Prod.snd e)]
theorem right_count {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (w:Fin n→Bool)
   (sep:Disjoint U Z) (p:ℝ) (y:Host n) (hy:y∈Z) :
   (((raw hn U Z (bitSet w)).filter (fun e => y=e.2)).card:ℝ)-p*U.card =
     ∑ x∈U,centred p (w (offset hn (x+-y))):=by
 rw [centred_sum]
 let X:=U.filter (fun x => w (offset hn (x+-y)))
 have eq:(raw hn U Z (bitSet w)).filter (fun e => y=e.2)=X.image (fun x => (x,y)):=by
   ext ⟨x,v⟩
   by_cases ey:y=v
   · subst v
     by_cases xu:x∈U
     · have ne:y≠x:=fun eq => disjoint_left.mp sep xu (eq ▸ hy)
       simp only [raw,X,bitSet,mem_filter,mem_product,mem_univ,true_and,mem_image,Prod.mk.injEq]
       rw [nd_symm hn x y,translation hn y x ne]
       simp [xu,hy,sub_eq_add_neg]
     · simp [raw,X,xu]
   · simp [raw,X,ey]
 rw [eq,card_image_of_injective _ (fun a b e => congrArg Prod.fst e)]
theorem colour_upper {n:ℕ} (hn:0 < n) (U:Finset (Host n)) (w:Host n→Bool)
   (D:Finset (Fin n)) (sep:Disjoint U (bitSet w)) (p:ℝ) (d:Fin n) :
   (((raw hn U (bitSet w) D).filter (fun e => d=nd n hn e.1 e.2)).card:ℝ) ≤
     2*p*U.card+(∑ u∈U,centred p (w (u+step d)))+∑ u∈U,centred p (w (u+-step d)):=by
 let A:=U.filter (fun u => w (u+step d))
 let B:=U.filter (fun u => w (u+-step d))
 let plus:=A.image (fun u => (u,u+step d))
 let minus:=B.image (fun u => (u,u+-step d))
 have sub:(raw hn U (bitSet w) D).filter (fun e => d=nd n hn e.1 e.2)⊆plus∪minus:=by
   rintro ⟨u,v⟩ he
   obtain ⟨raw',eq⟩:=mem_filter.mp he
   obtain ⟨uv,_⟩:=mem_filter.mp raw'
   obtain ⟨hu,hv⟩:=mem_product.mp uv
   have ne:u≠v:=fun e => disjoint_left.mp sep hu (e ▸ hv)
   have h:=(nd_eq_iff hn ne d).mp eq.symm
   rcases mem_insert.mp h with hp|hm
   · obtain rfl:=hp
     exact mem_union_left _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_filter.mp hv).2⟩,rfl⟩)
   · have hv':v=u+-step d:=by simpa [sub_eq_add_neg] using mem_singleton.mp hm
     subst v
     exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_filter.mp hv).2⟩,rfl⟩)
 have bound:=(card_le_card sub).trans ((card_union_le plus minus).trans (Nat.add_le_add card_image_le card_image_le))
 have num:(((raw hn U (bitSet w) D).filter (fun e => d=nd n hn e.1 e.2)).card:ℝ)≤ A.card+B.card:=by exact_mod_cast bound
 have a:=centred_sum U id w p (step d)
 have b:=centred_sum U id w p (-step d)
 simp only [id_eq] at a b
 dsimp [A,B] at num; linarith
end KReseC

namespace KRegu
open Finset KHypeR KNibbS KCyclP KDist
open KReguM KRainN KRandS
theorem trim {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (D:Finset (Fin n))
   (E:Finset (Host n × Host n)) (rect:E⊆U ×ˢ Z) (sep:Disjoint U Z)
   (pal:∀ e∈E,nd n hn e.1 e.2∈D)
   (A B:Finset (Host n)) (C:Finset (Fin n)) (lo hi:ℕ)
   (left:∀ x∉A,(E.filter (fun e => x=e.1)).card≤ hi)
   (right:∀ y∉B,(E.filter (fun e => y=e.2)).card≤ hi)
   (col:∀ d∉C,(E.filter (fun e => d=nd n hn e.1 e.2)).card≤ hi)
   (low:∀ x∈U \ A,lo+2*(A.card+B.card+C.card)≤ (E.filter (fun e => x=e.1)).card) :
   ∃ (F:Finset (Host n × Host n)),F⊆U ×ˢ Z∧(∀ e∈F,nd n hn e.1 e.2∈D) ∧
     (∀ x,(F.filter (fun e => x=e.1)).card≤ hi) ∧
     (∀ y,(F.filter (fun e => y=e.2)).card≤ hi) ∧
     (∀ d,(F.filter (fun e => d=nd n hn e.1 e.2)).card≤ hi) ∧
     (∀ x∈U \ A,lo≤ (F.filter (fun e => x=e.1)).card):=by
 classical
 let c:=nd n hn
 let en:=ends c
 let L:Host n ↪ Node (Host n) (Fin n):=Function.Embedding.inl
 let R:Host n ↪ Node (Host n) (Fin n):=Function.Embedding.inl.trans Function.Embedding.inr
 let P:Fin n ↪ Node (Host n) (Fin n):=Function.Embedding.inr.trans Function.Embedding.inr
 let bad:=A.map L∪B.map R∪C.map P
 let F:=prune E en bad
 have bs:bad.card≤ A.card+B.card+C.card:=by
   have a:=card_union_le (A.map L) (B.map R)
   have b:=card_union_le (A.map L∪B.map R) (C.map P)
   simp only [card_map] at a b; dsimp only [bad]; omega
 have fs:F⊆E:=filter_subset _ _
 have rawCap (v:Node (Host n) (Fin n)) (good:v∉bad):(incident E en v).card≤ hi:=by
   rcases v with x|y|d
   · have h:x∉A:=fun hx => good (mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)))
     simpa [incident,en,ends] using left x h
   · have h:y∉B:=fun hy => good (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨y,hy,rfl⟩)))
     simpa [incident,en,ends] using right y h
   · have h:d∉C:=fun hd => good (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩))
     simpa [incident,en,ends,c] using col d h
 have cap (v:Node (Host n) (Fin n)):(incident F en v).card≤ hi:=by
   by_cases hv:v∉bad
   · exact (card_le_card (filter_subset_filter _ fs)).trans (rawCap v hv)
   · have eq:incident F en v=∅:=by
       apply eq_empty_iff_forall_notMem.mpr
       intro e he
       obtain ⟨ef,vi⟩:=mem_filter.mp he
       exact (disjoint_left.mp (mem_filter.mp ef).2 vi) (not_not.mp hv)
     simp [eq]
 refine ⟨F,fs.trans rect,fun e he => pal e (fs he),
   fun x => by simpa [incident,en,ends] using cap (.inl x),
   fun y => by simpa [incident,en,ends] using cap (.inr (.inl y)),
   fun d => by simpa [incident,en,ends,c] using cap (.inr (.inr d)),?_⟩
 intro x hx
 have good:L x∉bad:=by
   simpa [bad,L,R,P,mem_map] using (mem_sdiff.mp hx).2
 have loc:=KReguM.local_bounds hn U Z sep E rect
 have lower:=prune_loss E en bad (L x) 2 (fun v vb =>
   thin E c 2 (by decide) loc.1 loc.2 _ _ (fun eq => good (eq ▸ vb)))
 have src:=low x hx
 simp only [incident,en,ends,L,Function.Embedding.inl_apply,mem_insert,Sum.inl.injEq,Sum.inl_ne_inr,
   mem_singleton,or_false] at lower
 change _≤ (#(F.filter (fun e => x=e.1)))+bad.card*2 at lower
 omega
end KRegu

namespace KReguP
open Finset KLeaf KCyclP KDist KRandS KRese
open KReseC KShifE KCyclR KReguM
noncomputable def exceptions {n m:ℕ} (A:Finset (Host n)) (lab:Host n→Fin m) (w:Fin m→Bool) (p τ:ℝ) :
   Finset (Host n):=univ.filter (fun d => τ≤ |∑ a∈A,centred p (w (lab (a+d)))|)
theorem exc_small {n m:ℕ} (A:Finset (Host n)) (lab:Host n→Fin m) (w:Fin m→Bool)
   (p κ τ:ℝ) (p0:0≤ p) (p1:p≤ 1) (κ0:0≤ κ) (τ0:0 < τ)
   (good:Regular lab p κ w) (h:ℕ)
   (bound:((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2)≤ h*τ^2) :
   (exceptions A lab w p τ).card≤ h:=by
 have e:=exceptional lab p κ τ p0 p1 κ0 τ0.le w good A
 have a:(A.card:ℝ)≤ (2*n+1:ℕ):=by exact_mod_cast (by simpa [Host] using A.card_le_univ:A.card≤ 2*n+1)
 have ee:((exceptions A lab w p τ).card:ℝ)*τ^2≤ A.card*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2):=by
   simpa only [exceptions,Host,Fintype.card_fin] using e
 have end':=ee.trans ((mul_le_mul_of_nonneg_right a (by positivity)).trans bound)
 exact_mod_cast le_of_mul_le_mul_right end' (sq_pos_of_pos τ0)
private theorem preimage_small {A B:Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
   (S:Finset B) (f:A→B) (inj:Function.Injective f) :
   (univ.filter (fun x => f x∈S)).card≤ S.card :=
 card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ _ eq => inj eq)
theorem of_regular {n:ℕ} (hn:0 < n) (w:Host n→Bool) (v:Fin n→Bool)
   (r μ κ τ p γ:ℝ) (r0:0≤ r) (r1:r≤ 1) (μ0:0≤ μ) (μ1:μ≤ 1)
   (κ0:0≤ κ) (τ0:0 < τ) (q h:ℕ)
   (colour:Regular (offset hn) r κ v) (vertices:Regular id μ κ w)
   (bound:((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2)≤ h*τ^2)
   (upper₁:r*(bitSet w).card+τ≤ ⌈(p+γ)*(5*n+2)⌉₊)
   (upper₂:r*q+τ≤ ⌈(p+γ)*(5*n+2)⌉₊)
   (upper₃:2*μ*q+2*τ≤ ⌈(p+γ)*(5*n+2)⌉₊)
   (lower:(⌊(p-γ)*(5*n+2)⌋₊:ℝ)+8*h+τ≤ r*(bitSet w).card) :
   Regularized hn (bitSet w) (bitSet v) p γ q h:=by
 classical
 let Z:=bitSet w
 let T:=bitSet v
 let c:=nd n hn
 let cap:=⌈(p+γ)*(5*n+2)⌉₊
 let lo:=⌊(p-γ)*(5*n+2)⌋₊
 intro U qs sep
 let E:=raw hn U Z T
 let A₀:=exceptions Z (offset hn) v r τ
 let B₀:=exceptions U (offset hn) v r τ
 let C₀:=exceptions U id w μ τ
 let A:=univ.filter (fun x => -x∈A₀)
 let B:=univ.filter (fun x => -x∈B₀)
 let C:=univ.filter (fun d:Fin n => step d∈C₀ ∨ -step d∈C₀)
 have aS:A.card≤ h:=(preimage_small A₀ Neg.neg neg_injective).trans (exc_small Z _ v r κ τ r0 r1 κ0 τ0 colour h bound)
 have bS:B.card≤ h:=(preimage_small B₀ Neg.neg neg_injective).trans (exc_small U _ v r κ τ r0 r1 κ0 τ0 colour h bound)
 have cS:C.card≤ 2*h:=by
   have inj:Function.Injective (step (n:=n)):=fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
   have count:=exc_small U id w μ κ τ μ0 μ1 κ0 τ0 vertices h bound
   have plus:=(preimage_small C₀ step inj).trans count
   have minus:=(preimage_small C₀ (fun d => -step d) (neg_injective.comp inj)).trans count
   dsimp only [C]; rw [filter_or]
   exact (card_union_le _ _).trans (by omega)
 have ls (x:Host n) (hx:x∈U) (out:x∉A) :
     |(((E.filter (fun e => x=e.1)).card:ℝ)-r*Z.card)| < τ:=by
   rw [show (((E.filter (fun e => x=e.1)).card:ℝ)-r*Z.card)=_ from left_count hn U Z v sep r x hx]
   exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,far⟩⟩))
 have rs (y:Host n) (hy:y∈Z) (out:y∉B) :
     |(((E.filter (fun e => y=e.2)).card:ℝ)-r*q)| < τ:=by
   rw [← qs,show (((E.filter (fun e => y=e.2)).card:ℝ)-r*U.card)=_ from right_count hn U Z v sep r y hy]
   exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,far⟩⟩))
 have cu (d:Fin n) (out:d∉C):(E.filter (fun e => d=c e.1 e.2)).card≤ cap:=by
   have clean:step d∉C₀∧-step d∉C₀:=by simpa [C,not_or] using out
   have high (j) (ok:j∉C₀):(∑ a∈U,centred μ (w (a+j))) < τ :=
     (le_abs_self _).trans_lt (lt_of_not_ge (fun big => ok (mem_filter.mpr ⟨mem_univ _,big⟩)))
   have edge:=colour_upper hn U w T sep μ d
   rw [qs] at edge
   change ((E.filter (fun e => d=c e.1 e.2)).card:ℝ)≤ _ at edge
   apply (Nat.cast_le (α:=ℝ)).mp
   change _≤ (⌈(p+γ)*(5*n+2)⌉₊:ℝ)
   linarith [high _ clean.1,high _ clean.2]
 have rect:E⊆U ×ˢ Z:=filter_subset _ _
 have upperL (x:Host n) (out:x∉A):(E.filter (fun e => x=e.1)).card≤ cap:=by
   by_cases hx:x∈U
   · have up:=(abs_lt.mp (ls x hx out)).2
     change r*Z.card+τ≤ (cap:ℝ) at upper₁
     exact_mod_cast (show ((E.filter (fun e => x=e.1)).card:ℝ)≤ cap by linarith)
   · have empty:E.filter (fun e => x=e.1)=∅:=by
       apply eq_empty_iff_forall_notMem.mpr
       intro e he
       obtain ⟨ei,eq⟩:=mem_filter.mp he
       exact hx (eq ▸ (mem_product.mp (rect ei)).1)
     simp [empty]
 have upperR (y:Host n) (out:y∉B):(E.filter (fun e => y=e.2)).card≤ cap:=by
   by_cases hy:y∈Z
   · have up:=(abs_lt.mp (rs y hy out)).2
     change r*q+τ≤ (cap:ℝ) at upper₂
     exact_mod_cast (show ((E.filter (fun e => y=e.2)).card:ℝ)≤ cap by linarith)
   · have empty:E.filter (fun e => y=e.2)=∅:=by
       apply eq_empty_iff_forall_notMem.mpr
       intro e he
       obtain ⟨ei,eq⟩:=mem_filter.mp he
       exact hy (eq ▸ (mem_product.mp (rect ei)).2)
     simp [empty]
 obtain ⟨F,sub,pal,src,tgt,clr,low⟩:=KRegu.trim hn U Z T E rect sep (fun _ he => (mem_filter.mp he).2)
   A B C lo cap upperL upperR cu (by
     intro x hx
     obtain ⟨xu,xa⟩:=mem_sdiff.mp hx
     have low:=(abs_lt.mp (ls x xu xa)).1
     change (lo:ℝ)+8*h+τ≤ r*Z.card at lower
     have deg:(lo:ℝ)+8*h≤ (E.filter (fun e => x=e.1)).card:=by linarith
     have degN:lo+8*h≤ (E.filter (fun e => x=e.1)).card:=by exact_mod_cast deg
     omega)
 have miss:=card_le_card_sdiff_add_card (s:=U) (t:=A)
 have N:2*Fintype.card (Host n)+Fintype.card (Fin n)=5*n+2:=by simp [Host]; omega
 simpa only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,lo,cap] using
   (show ∃ (S:Finset (Host n)) (F:Finset (Host n × Host n)),S⊆U∧U.card≤ S.card+h∧F⊆U ×ˢ Z ∧
     (∀ e∈F,c e.1 e.2∈T)∧(∀ x,(F.filter (fun e => x=e.1)).card≤ cap) ∧
     (∀ y,(F.filter (fun e => y=e.2)).card≤ cap)∧(∀ d,(F.filter (fun e => d=c e.1 e.2)).card≤ cap) ∧
     (∀ x∈S,lo≤ (F.filter (fun e => x=e.1)).card) from ⟨U \ A,F,sdiff_subset,by omega,sub,pal,src,tgt,clr,low⟩)
end KReguP

namespace KMiddR
open Finset Filter KRese KCyclP KShifE KReseC
open KCyclR KReguP KReguM KFiniL
theorem size_of_regular {n:ℕ} (w:Host n→Bool) (p κ τ:ℝ)
   (p0:0≤ p) (p1:p≤ 1) (κ0:0≤ κ) (τ0:0 < τ) (good:Regular id p κ w) (h:ℕ)
   (bound:((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2)≤ h*τ^2) (small:h < 2*n+1) :
   |((bitSet w).card:ℝ)-p*(2*n+1)| < τ:=by
 classical
 let B:=exceptions univ id w p τ
 have bs:=exc_small univ id w p κ τ p0 p1 κ0 τ0 good h bound
 obtain ⟨j,_,out⟩:=exists_mem_notMem_of_card_lt_card (s:=B) (t:=univ) (by simpa only [card_univ,Host,Fintype.card_fin,B] using bs.trans_lt small)
 have val':|∑ x:Host n,centred p (w (x+j))| < τ :=
   lt_of_not_ge (fun e => out (mem_filter.mpr ⟨mem_univ _,e⟩))
 have shift:(∑ x:Host n,centred p (w (x+j)))=∑ x,centred p (w x) :=
   Equiv.sum_comp (Equiv.addRight j) (fun x => centred p (w x))
 have sum:=centred_sum (univ:Finset (Host n)) id w p 0
 simp [Host] at sum
 rw [shift] at val'
 simpa [bitSet,sum,Host] using val'
open KCoup
end KMiddR

namespace KThin
open Finset KCoup KFiniL
variable {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
noncomputable def extend (ρ:Ω→ℝ) (p:A→ℝ) (w:Ω × (A→Bool)):=ρ w.1*weight p w.2
private theorem norm (p:A→ℝ):(∑ w,weight p w)=1:=by
 simpa using KDegr.cylinder p ∅
theorem marginal (ρ:Ω→ℝ) (p:A→ℝ) (E:Ω→Prop) :
   prob (extend ρ p) (fun w => E w.1)=prob ρ E:=by
 classical
 unfold prob
 rw [Fintype.sum_prod_type]
 apply sum_congr rfl
 intro ω _
 by_cases e:E ω <;> simp [e,extend,← mul_sum,norm]
theorem lift_law {B:Type*} [Fintype B] [DecidableEq B] (ρ:Ω→ℝ) (p:A→ℝ)
   (X:Ω→B→Bool) (q:B→ℝ) (h:HasLaw ρ X q) :
   HasLaw (extend ρ p) (fun w => X w.1) q:=fun E => (marginal ρ p (fun ω => E (X ω))).trans (h E)
private theorem law_sum {B:Type*} [Fintype B] [DecidableEq B] (ρ:Ω→ℝ)
   (X:Ω→B→Bool) (q:B→ℝ) (h:HasLaw ρ X q) (f:(B→Bool)→ℝ) :
   ∑ ω,ρ ω*f (X ω)=∑ x,weight q x*f x:=by
 classical
 have one (x:B→Bool):(∑ ω,if X ω=x then ρ ω else 0)=weight q x:=by
   have ht:=h (fun y => y=x)
   calc
     _=prob ρ (fun ω => X ω=x):=by
       unfold prob; apply sum_congr rfl; intro ω _; by_cases e:X ω=x <;> simp [e]
     _=_:=ht.trans (by
       unfold mass
       rw [sum_eq_single x]
       · simp
       · intro b _ ne; simp [ne]
       · simp)
 calc
   _=∑ ω,∑ x,(if X ω=x then ρ ω else 0)*f x:=by
     apply sum_congr rfl; intro ω _; simp [ite_mul]
   _=_:=by rw [sum_comm]; simp_rw [← sum_mul,one]
def masked (keep:Bool) (x m:A→Bool) (i:A):=x i && (m i == keep)
private theorem law_fibre (q p:A→ℝ) (keep:Bool) (w:A→Bool) :
   (∑ u:A→Bool,∑ v:A→Bool,if masked keep u v=w then weight q u*weight p v else 0) =
     weight (fun i => q i*(if keep then p i else 1-p i)) w:=by
 classical
 let side (r:ℝ) (b:Bool):ℝ:=if b then r else 1-r
 let F i (a b:Bool):=if (a && (b == keep))=w i then side (q i) a*side (p i) b else 0
 have term (u v:A→Bool):(if masked keep u v=w then weight q u*weight p v else 0) =
     ∏ i,F i (u i) (v i):=by
   by_cases e:masked keep u v=w
   · rw [if_pos e,weight,weight,← prod_mul_distrib]
     apply prod_congr rfl; intro i _; exact (if_pos (congrFun e i)).symm
   · rw [if_neg e]; obtain ⟨i,hi⟩:=Function.ne_iff.mp e
     exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
 simp_rw [term,← Fintype.prod_sum]
 rw [← Fintype.prod_sum (fun i a => ∑ b,F i a b)]
 apply prod_congr rfl
 intro i _
 cases keep <;> cases e:w i <;> simp [F,side,e] <;> ring
theorem thin_law (ρ:Ω→ℝ) (X:Ω→A→Bool) (q p:A→ℝ) (h:HasLaw ρ X q) (keep:Bool) :
   HasLaw (extend ρ p) (fun w => masked keep (X w.1) w.2) (fun i => q i*(if keep then p i else 1-p i)):=by
 classical
 intro E
 let f (u:A→Bool):=∑ v:A→Bool,if E (masked keep u v) then weight p v else 0
 have left:prob (extend ρ p) (fun w => E (masked keep (X w.1) w.2))=∑ ω,ρ ω*f (X ω):=by
   unfold prob
   rw [Fintype.sum_prod_type]
   apply sum_congr rfl; intro ω _
   dsimp only [f]
   rw [mul_sum]
   apply sum_congr rfl; intro v _
   by_cases e:E (masked keep (X ω) v) <;> simp [e,extend]
 rw [left,law_sum ρ X q h]
 unfold mass
 symm
 calc
   _=∑ z:A→Bool,∑ u:A→Bool,∑ v:A→Bool,
         if masked keep u v=z then (if E z then weight q u*weight p v else 0) else 0:=by
     apply sum_congr rfl; intro z _
     by_cases e:E z
     · simpa [e] using (law_fibre q p keep z).symm
     · simp [e]
   _=_:=by
     rw [sum_comm]
     apply sum_congr rfl; intro u _
     rw [sum_comm]
     dsimp only [f]; rw [mul_sum]
     apply sum_congr rfl; intro v _
     rw [sum_eq_single (masked keep u v)]
     · by_cases e:E (masked keep u v) <;> simp [e]
     · intro x _ ne; simp [Ne.symm ne]
     · simp
end KThin

namespace KExacR
open Finset Filter KCyclP KCoup KRese KFiniL
 KDist KRandS
abbrev Field (n:ℕ):=Fin n ⊕ Host n→Bool
def verts {n:ℕ} (w:Field n):=bitSet (fun u => w (.inr u))
end KExacR

namespace KNibbF
open KNibbI KNibbSc KNibbS4 Finset
theorem profile (N k m:ℕ) (c ε δ ζ:ℝ)
   (c0:0 < c) (ep:0 < ε) (δ0:0 < δ) (ζ0:0 < ζ)
   (stop:(Real.exp (-δ))^m+32*m*δ^2 < ε)
   (marginBudget:4*((m:ℝ)+1)*((k:ℝ)+4)*ζ ≤
     min 1 (min (c*(Real.exp (-2*δ))^m)
       (min (δ*(c*(Real.exp (-2*δ))^m)) (ε-((Real.exp (-δ))^m+32*m*δ^2)))))
   (N0:0 < N) (rounding:4≤ δ*(c*(Real.exp (-2*δ))^m)*N)
   (roomN:1+3*k*δ≤ ζ*N)
   (varianceDegree:24*k*δ*(c+2)≤ ζ^3*N)
   (varianceSources:24*δ≤ ζ^2*N) :
   0 < ((k:ℝ)+4)*ζ∧((k:ℝ)+4)*ζ < c ∧
   ∃ (st:ℕ→State) (r:ℕ→Rates),
     (∀ j < m,Admissible N k (st (j+1)) (st j) (r j)) ∧
     (st m).cap=⌈(c+((k:ℝ)+4)*ζ)*N⌉₊ ∧
     (st m).low=⌊(c-((k:ℝ)+4)*ζ)*N⌋₊ ∧
     (st m).sources=N∧(st 0).sources+∑ j∈range m,((r j).a+(r j).b)≤ ε*N:=by
 let u:=Real.exp (-2*δ)
 let q:=Real.exp (-δ)
 have u0:0 < u:=Real.exp_pos _
 have q0:0 < q:=Real.exp_pos _
 have u1:u≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 have q1:q≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
 let K:ℝ:=k+4
 have K4:4≤ K:=by dsimp [K]; linarith [(show (0:ℝ)≤ k by positivity)]
 let C:=c*u^m
 have C0:0 < C:=by dsimp [C]; positivity
 let slack:=ε-(q^m+32*m*δ^2)
 have slack0:0 < slack:=sub_pos.mpr stop
 let room:=min 1 (min C (min (δ*C) slack))
 have eq:4*((m:ℝ)+1)*K*ζ≤ room:=marginBudget
 have R1:room≤ 1:=min_le_left ..
 have RC:room≤ C:=(min_le_right ..).trans (min_le_left ..)
 have Rδ:room≤ δ*C:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
 have Rs:room≤ slack:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
 let margin (i:ℕ):=((i:ℝ)+1)*K*ζ
 let d (i:ℕ):=c*u^i+margin i
 let l (i:ℕ):=c*u^i-margin i
 let H (i:ℕ):=q^i+i*ζ
 have mu0 (i:ℕ):0 < margin i:=by dsimp [margin]; positivity
 have ke:ζ≤ K*ζ:=by nlinarith [mul_nonneg (show 0≤ K-1 by linarith) ζ0.le]
 have part (i:ℕ) (hi:i≤ m):4*margin i≤ room:=by
   have bound:4*margin i≤ 4*((m:ℝ)+1)*K*ζ:=by
     have h:=mul_le_mul_of_nonneg_right (show (i:ℝ)+1≤ (m:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hi 1)
       (show 0≤ 4*K*ζ by positivity)
     dsimp [margin]
     nlinarith only [h]
   exact bound.trans eq
 have small (i:ℕ) (hi:i≤ m):(i:ℝ)*ζ≤ margin i:=by
   dsimp [margin]
   nlinarith [mul_le_mul_of_nonneg_left ke (Nat.cast_nonneg i)]
 have minc (i) (hi:i≤ m):C≤ c*u^i:=mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0.le u1 hi) c0.le
 have low (i) (hi:i≤ m):0≤ l i:=by
   dsimp [l]; linarith [part i hi,minc i hi,mu0 i]
 have oldpos (i):0 < d i:=add_pos (mul_pos c0 (pow_pos u0 _)) (mu0 i)
 have H0 (i):0≤ H i:=by dsimp [H]; positivity
 have H2 (i) (hi:i≤ m):H i≤ 2:=by
   dsimp [H]; linarith [small i hi,part i hi,pow_le_one₀ q0.le q1 (n:=i),mu0 i]
 have step (i) (hi:i < m):=transition N k (d i) (l i) (H i) (d (i+1)) (l (i+1)) (H (i+1))
   δ ζ (32*δ^2) ζ ζ (oldpos i) (low i hi.le) (low _ hi) (by dsimp [l,d]; linarith [mu0 i])
   (H0 i) δ0 ζ0 (by positivity) ζ0 ζ0 (by
     have h:=part i hi.le
     have cmp:=mul_le_mul_of_nonneg_left (minc i hi.le) δ0.le
     dsimp [d,l]; nlinarith [mul_nonneg δ0.le (mu0 i).le]) (by
     nlinarith [mul_le_mul_of_nonneg_right (H2 i hi.le) (sq_nonneg δ)]) (by
     change d i*u+2*ζ≤ d (i+1)
     have prod:=mul_le_mul_of_nonneg_left u1 (mu0 i).le
     have kζ:=mul_le_mul_of_nonneg_right K4 ζ0.le
     dsimp only [d,margin] at prod ⊢
     push_cast; rw [pow_succ]; linarith) (by
     change l (i+1)+2*ζ+ζ*k≤ l i*u
     have prod:=mul_le_mul_of_nonneg_left u1 (mu0 i).le
     dsimp only [l,margin] at prod ⊢
     rw [pow_succ,Nat.cast_succ]; dsimp [K] at *; linarith) (by
     change H i*q+ζ≤ H (i+1)
     have p:=mul_le_mul_of_nonneg_left q1 (show 0≤ (i:ℝ)*ζ by positivity)
     dsimp [H]; rw [pow_succ,Nat.cast_succ]; linarith) N0 (by
     have bound:C≤ d i:=(minc i hi.le).trans (le_add_of_nonneg_right (mu0 i).le)
     apply rounding.trans
     gcongr) roomN (by
     have density:d i+1≤ c+2:=by
       have shrink:=mul_le_mul_of_nonneg_left (pow_le_one₀ u0.le u1 (n:=i)) c0.le
       dsimp [d]
       linarith [part i hi.le]
     have bound:=mul_le_mul_of_nonneg_left density (show 0≤ 24*(k:ℝ)*δ by positivity)
     exact bound.trans (by nlinarith [varianceDegree])) (by
     have bound:=mul_le_mul_of_nonneg_left (H2 i hi.le) (show 0≤ 12*δ by positivity)
     nlinarith [varianceSources])
 have margin_zero:margin 0=((k:ℝ)+4)*ζ:=by simp [margin,K]
 refine ⟨by simpa only [margin_zero] using mu0 0,?_,?_⟩
 · have cmp:=minc 0 (Nat.zero_le _)
   simp only [pow_zero,mul_one] at cmp
   rw [← margin_zero]
   linarith [part 0 (Nat.zero_le _),mu0 0]
 let st (j:ℕ):=scaled N (d (m-j)) (l (m-j)) (H (m-j))
 let r (j:ℕ):=rates (st (j+1)).cap δ (ζ*N) ((32*δ^2)*N) (ζ*N) (ζ*N)
 refine ⟨st,r,?_,by simp [st,scaled,d,margin_zero],by simp [st,scaled,l,margin_zero],by simp [st,scaled,H],?_⟩
 · intro j hj
   have index:m-(j+1)+1=m-j:=by omega
   have h:=step (m-(j+1)) (by omega)
   simpa only [st,r,index] using h
 · change H (m-0)*N+(∑ _j∈range m,((32*δ^2)*N+ζ*N))≤ ε*N
   simp only [Nat.sub_zero,sum_const,card_range,nsmul_eq_mul]
   have loss:H m+(m:ℝ)*(32*δ^2+ζ)≤ ε:=by
     dsimp only [H]
     dsimp only [slack] at Rs
     linarith [small m le_rfl,part m le_rfl,mu0 m]
   linarith [mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg N)]
end KNibbF

namespace KNibbPP
open KNibbPM KNibbI Finset
theorem profile (N k:ℕ) (c ε:ℝ) (c0:0 < c) (c1:c≤ 1)
   (ε0:0 < ε) (ε1:ε≤ 1)
   (large:72*((k:ℝ)+4)^4≤ (tolerance c ε)^3*N) :
   0 < tolerance c ε∧tolerance c ε < c ∧
   ∃ (m:ℕ) (st:ℕ→State) (r:ℕ→Rates),
     (∀ j < m,Admissible N k (st (j+1)) (st j) (r j)) ∧
     (st m).cap=⌈(c+tolerance c ε)*N⌉₊ ∧
     (st m).low=⌊(c-tolerance c ε)*N⌋₊ ∧
     (st m).sources=N ∧
     (st 0).sources+∑ j∈range m,((r j).a+(r j).b)≤ ε*N:=by
 obtain ⟨m,δ,ζ,δ0,δ1,ζ0,ζ1,zeq,loss,budget⟩:=parameters k c ε c0 c1 ε0 ε1
 let K:ℝ:=k+4
 have K4:4≤ K:=by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) k]
 have K0:0 < K:=by linarith
 have gate:72*K≤ ζ^3*N:=by
   apply (mul_le_mul_iff_right₀ (pow_pos K0 3)).mp
   rw [← zeq] at large
   change 72*K^4≤ (K*ζ)^3*N at large
   nlinarith only [large]
 have N0:0 < N:=by
   by_contra h
   have nz:N=0:=by omega
   simp only [nz,Nat.cast_zero,mul_zero] at gate
   linarith
 have higher:ζ^3≤ ζ^2:=pow_le_pow_of_le_one ζ0.le ζ1 (by norm_num)
 have lower:ζ^2≤ ζ:=by simpa using pow_le_pow_of_le_one ζ0.le ζ1 (show 1≤ 2 by norm_num)
 have gate2:72*K≤ ζ^2*N:=gate.trans (mul_le_mul_of_nonneg_right higher (Nat.cast_nonneg N))
 have gate1:72*K≤ ζ*N:=gate2.trans (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg N))
 have rounding:4≤ δ*(c*(Real.exp (-2*δ))^m)*N:=by
   have drift:=(le_min_iff.mp (le_min_iff.mp (le_min_iff.mp budget).2).2).1
   have factor:1≤ 4*((m:ℝ)+1)*K:=by
     nlinarith
   have h:=mul_le_mul_of_nonneg_right factor ζ0.le
   have h':=mul_le_mul_of_nonneg_right (le_trans (by simpa using h) drift) (Nat.cast_nonneg N)
   nlinarith only [h',gate1,K4]
 have room:1+3*k*δ≤ ζ*N:=by
   nlinarith
 have variance:24*k*δ*(c+2)≤ ζ^3*N:=by
   have h:24*k*δ*(c+2)≤ 24*(k:ℝ)*3:=by
     have hδ:24*(k:ℝ)*δ≤ 24*k:=by
       simpa using mul_le_mul_of_nonneg_left δ1 (show (0:ℝ)≤ 24*k by positivity)
     exact mul_le_mul hδ (show c+2≤ 3 by linarith) (by linarith) (by positivity)
   dsimp [K] at gate
   linarith
 have sources:24*δ≤ ζ^2*N:=by linarith
 obtain ⟨pos,lt,st,r,valid,cap,low,start,finish⟩:=KNibbF.profile N k m c ε δ ζ
   c0 ε0 δ0 ζ0 loss budget N0 rounding room variance sources
 rw [zeq] at pos lt cap low
 exact ⟨pos,lt,m,st,r,valid,cap,low,start,finish⟩
end KNibbPP

namespace KDensMF
open Finset KHypeR KNibbI KNibbPM
universe u v
theorem near_perfect (k:ℕ) (c ε:ℝ) (c0:0 < c) (c1:c≤ 1)
   (ε0:0 < ε) (ε1:ε≤ 1)
   {V:Type u} {I:Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
   (large:72*((k:ℝ)+4)^4≤ (tolerance c ε)^3*Fintype.card V)
   (E:Finset I) (ends:I→Finset V) (X:Finset V)
   (three:∀ i∈E,(ends i).card=3)
   (cap:∀ v,(incident E ends v).card≤ ⌈(c+tolerance c ε)*Fintype.card V⌉₊)
   (codeg:∀ x v,x≠v→(incident E ends x∩incident E ends v).card≤ k)
   (minD:∀ x∈X,⌊(c-tolerance c ε)*Fintype.card V⌋₊≤ (incident E ends x).card) :
   ∃ M⊆E,(M:Set I).PairwiseDisjoint ends ∧
     ((X \ M.biUnion ends).card:ℝ)≤ ε*Fintype.card V:=by
 obtain ⟨_,_,m,st,r,valid,upper,lower,start,finish⟩ :=
   KNibbPP.profile (Fintype.card V) k c ε c0 c1 ε0 ε1 large
 obtain ⟨M,sub,match',loss⟩:=iterate ends k st r m valid E X three
   (fun v => upper ▸ cap v) codeg (fun x hx => lower ▸ minD x hx)
   (by rw [start]; exact_mod_cast X.card_le_univ)
 exact ⟨M,sub,match',loss.trans finish⟩
end KDensMF

namespace KRainNF
open Finset KDist KHypeR KRainN KNibbPM
universe u v
theorem near_perfect (k:ℕ) (k1:1≤ k) (p ε:ℝ)
   (p0:0 < p) (p1:p≤ 1) (ep:0 < ε) (e1:ε≤ 1)
   {V:Type u} {K:Type v} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
   (large:72*((k:ℝ)+4)^4≤ (tolerance p ε)^3*(2*Fintype.card V+Fintype.card K))
   (c:V→V→K) (E:Finset (V × V)) (X:Finset V)
   (left:∀ x d,(E.filter (fun e => x=e.1∧d=c e.1 e.2)).card≤ k)
   (right:∀ y d,(E.filter (fun e => y=e.2∧d=c e.1 e.2)).card≤ k)
   (src:∀ x,(E.filter (fun e => x=e.1)).card≤ ⌈(p+tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌉₊)
   (tgt:∀ y,(E.filter (fun e => y=e.2)).card≤ ⌈(p+tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌉₊)
   (clr:∀ d,(E.filter (fun e => d=c e.1 e.2)).card≤ ⌈(p+tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌉₊)
   (low:∀ x∈X,⌊(p-tolerance p ε)*(2*Fintype.card V+Fintype.card K)⌋₊≤ (E.filter (fun e => x=e.1)).card) :
   ∃ M⊆E,Covers c M (M.image Prod.fst) (M.image Prod.snd) (M.image (fun e => c e.1 e.2)) ∧
     ((X \ M.image Prod.fst).card:ℝ)≤ ε*(2*Fintype.card V+Fintype.card K):=by
 classical
 let N:=2*Fintype.card V+Fintype.card K
 let L:V ↪ Node V K:=Function.Embedding.inl
 have size:Fintype.card (Node V K)=N:=by simp [Node,N]; omega
 obtain ⟨M,sub,match',loss⟩:=KDensMF.near_perfect k p ε p0 p1 ep e1 (V:=Node V K) (I:=V × V) (by simpa [size,N] using large) E (ends c) (X.map L)
   (fun i _ => by simp [ends]) (by
     rintro (x|y|d)
     · simpa [incident,size,N] using src x
     · simpa [incident,size,N] using tgt y
     · simpa [incident,size,N] using clr d) (thin E c k k1 left right) (by
     intro v hv; obtain ⟨x,hx,rfl⟩:=mem_map.mp hv
     simpa [L,incident,size,N] using low x hx)
 have unique {e f:V × V} (he:e∈M) (hf:f∈M) {a:Node V K}
     (ee:a∈ends c e) (ff:a∈ends c f):e=f:=by
   by_contra ne
   exact disjoint_left.mp (match' he hf ne) ee ff
 have cov:Covers c M (M.image Prod.fst) (M.image Prod.snd) (M.image (fun e => c e.1 e.2)):=by
   refine ⟨rfl,Subset.rfl,rfl,?_,?_,?_⟩
   · intro e he f hf eq
     exact unique he hf (a:=.inl e.1) (by simp) (by simpa using eq)
   · intro e he f hf eq
     exact unique he hf (a:=.inr (.inl e.2)) (by simp) (by simpa using eq)
   · intro e he f hf eq
     exact unique he hf (a:=.inr (.inr (c e.1 e.2))) (by simp) (by simpa using eq)
 have eq:(X \ M.image Prod.fst).map L=X.map L \ M.biUnion (ends c):=by
   ext v
   rcases v with x|y|d
   · simp [L,mem_map,mem_image,eq_comm]
   · simp [L,mem_map]
   · simp [L,mem_map]
 rw [← eq,card_map,size] at loss
 exact ⟨M,sub,cov,by simpa [N] using loss⟩
end KRainNF

namespace KReguMF
open Finset KRandS KCyclP KDist KFiniL
 KReguM KNibbPM
theorem cyclic_middle (p ε:ℝ) (p0:0 < p) (p1:p≤ 1) (ep:0 < ε) (e1:ε≤ 1)
   {n:ℕ} (hn:0 < n) (Z:Finset (Host n)) (D:Finset (Fin n)) (q a b:ℕ)
   (large:72*(6:ℝ)^4≤ (tolerance p ε)^3*(5*n+2))
   (room:q≤ Zᶜ.card) (loss:a+ε*(5*n+2)≤ (b:ℝ))
   (good:Regularized hn Z D p (tolerance p ε) q a):middle hn Z D q b:=by
 classical
 intro X dis small
 have sub:X⊆Zᶜ:=fun x hx => mem_compl.mpr (disjoint_left.mp dis hx)
 obtain ⟨U,xU,clean,size⟩:=exists_subsuperset_card_eq sub small room
 have sep:Disjoint U Z:=disjoint_left.mpr (fun v uv => mem_compl.mp (clean uv))
 obtain ⟨S,E,sU,near,rect,pal,src,tgt,clr,low⟩:=good U size sep
 have loc:=local_bounds hn U Z sep E rect
 have N:2*Fintype.card (Host n)+Fintype.card (Fin n)=5*n+2:=by simp [Host]; omega
 have NR:2*(Fintype.card (Host n):ℝ)+Fintype.card (Fin n)=5*n+2:=by exact_mod_cast N
 push_cast at src tgt clr low
 obtain ⟨M,mE,cov,short⟩:=KRainNF.near_perfect 2 (by decide) p ε p0 p1 ep e1 (V:=Host n) (K:=Fin n) (by rw [NR]; norm_num at large ⊢; exact large) (nd n hn) E S
   loc.1 loc.2 src tgt clr low
 let M':=M.filter (fun e => e.1∈X)
 let S':=M'.image Prod.fst
 let G:=M'.image (fun e => nd n hn e.1 e.2)
 have mM:M'⊆M:=filter_subset _ _
 have sx:S'⊆X:=by
   intro x hx
   obtain ⟨e,he,rfl⟩:=mem_image.mp hx
   exact (mem_filter.mp he).2
 have unused:X \ S'⊆(U \ S)∪(S \ M.image Prod.fst):=by
   intro x hx
   obtain ⟨xin,miss⟩:=mem_sdiff.mp hx
   by_cases xs:x∈S
   · apply mem_union_right _ (mem_sdiff.mpr ⟨xs,?_⟩)
     intro found
     obtain ⟨e,he,eq⟩:=mem_image.mp found
     exact miss (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,eq ▸ xin⟩,eq⟩)
   · exact mem_union_left _ (mem_sdiff.mpr ⟨xU xin,xs⟩)
 have rest:=(card_le_card unused).trans (card_union_le _ _)
 have sc:=card_sdiff_add_card_eq_card sU
 have xc:=card_sdiff_add_card_eq_card sx
 have aL:((U \ S).card:ℝ)≤ a:=by exact_mod_cast (show (U \ S).card≤ a by omega)
 have rr:((X \ S').card:ℝ)≤ (U \ S).card+(S \ M.image Prod.fst).card:=by exact_mod_cast rest
 rw [NR] at short
 have missing:(X \ S').card≤ b:=by exact_mod_cast (show ((X \ S').card:ℝ)≤ b by linarith)
 refine ⟨S',G,M',sx,?_,by omega,?_⟩
 · intro d hd
   obtain ⟨e,he,rfl⟩:=mem_image.mp hd
   exact pal e (mE (mM he))
 · refine ⟨rfl,?_,rfl,cov.source_inj.mono mM,cov.target_inj.mono mM,cov.colour_inj.mono mM⟩
   intro v hv
   obtain ⟨e,he,rfl⟩:=mem_image.mp hv
   exact (mem_product.mp (rect (mE (mM he)))).2
end KReguMF

namespace KMiddRF
open Finset KRese KCyclP KShifE KReseC
open KCyclR KReguP KReguM KFiniL
open KMiddR KNibbPM
theorem from_regular (r β η:ℝ) (r0:0 < r) (r1:r < 1)
   (β0:0 < β) (β1:β≤ 1) (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance (r^2/5) (β/20)/20)
   (ηβ:η≤ β/10) (ηr:η≤ (1-r)/2)
   {n:ℕ} (hn:0 < n) (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
   (w:Host n→Bool) (v:Fin n→Bool)
   (vr:Regular id (r/2) (η^3/54) w)
   (cr:Regular (offset hn) r (η^3/54) v) :
   middle hn (bitSet w) (bitSet v) ⌊r*n⌋₊ ⌊β*n⌋₊:=by
 let p:=r^2/5
 let ε:=β/20
 let γ:=tolerance p ε
 let κ:=η^3/54
 have p0:0 < p:=by dsimp [p]; positivity
 have p1:p≤ 1:=by dsimp [p]; linarith [pow_le_one₀ r0.le r1.le (n:=2)]
 have ε0:0 < ε:=by dsimp [ε]; positivity
 have ε1:ε≤ 1:=by dsimp [ε]; linarith
 have γ0:0 < γ:=by dsimp [γ,tolerance]; positivity
 have γp:γ < p:=by
   have expBound:Real.exp (-2)≤ 1:=Real.exp_le_one_iff.mpr (by norm_num)
   have prod:Real.exp (-2)*p*ε^7≤ p:=calc
     _≤ 1*p*1:=mul_le_mul
       (mul_le_mul_of_nonneg_right expBound p0.le) (pow_le_one₀ ε0.le ε1) (by positivity) (by positivity)
     _=p:=by ring
   dsimp [γ,tolerance]
   linarith
 have κ0:0 < κ:=by dsimp [κ]; positivity
 let q:=⌊r*n⌋₊
 let h:=⌈η*n⌉₊
 let τ:=η*n
 have nr:(1:ℝ)≤ n:=by exact_mod_cast hn
 have τ0:0 < τ:=by dsimp [τ]; positivity
 have qU:(q:ℝ)≤ r*n:=Nat.floor_le (by positivity)
 have hL:τ≤ h:=Nat.le_ceil _
 have hU:(h:ℝ)≤ τ+1:=(Nat.ceil_lt_add_one τ0.le).le
 have T:τ≤ (n:ℝ)/8:=by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right η1 (Nat.cast_nonneg n)]
 have hsmall:h < 2*n+1:=by exact_mod_cast (show (h:ℝ) < 2*(n:ℝ)+1 by linarith)
 have bound:((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2)≤ h*τ^2:=by
   push_cast
   have host:2*(n:ℝ)+1≤ 3*n:=by linarith
   have lhs:(2*(n:ℝ)+1)*((2*n+1)+κ*(2*n+1)^2)≤ (3*n)*((3*n)+κ*(3*n)^2):=by gcongr
   have c:=mul_le_mul_of_nonneg_right cubic (sq_nonneg (n:ℝ))
   have rh:=mul_le_mul_of_nonneg_right hL (sq_nonneg τ)
   dsimp [κ,τ] at *
   nlinarith only [lhs,c,rh]
 have wsize:=size_of_regular w (r/2) κ τ (by positivity) (by linarith) κ0.le τ0 vr h bound hsmall
 have zlo:=(abs_lt.mp wsize).1
 have zhi:=(abs_lt.mp wsize).2
 have τγ:20*τ≤ γ*n:=by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right ηγ (Nat.cast_nonneg n)]
 have τβ:10*τ≤ β*n:=by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right ηβ (Nat.cast_nonneg n)]
 have τr:2*τ≤ (1-r)*n:=by dsimp [τ]; linarith [mul_le_mul_of_nonneg_right ηr (Nat.cast_nonneg n)]
 have R:r^2≤ 1:=pow_le_one₀ r0.le r1.le
 have extra:=mul_le_mul_of_nonneg_right r1.le τ0.le
 have lower':=mul_le_mul_of_nonneg_left zlo.le r0.le
 have upper':=mul_le_mul_of_nonneg_left zhi.le r0.le
 have q':=mul_le_mul_of_nonneg_left qU r0.le
 change 10≤ τ at room
 have up:=Nat.le_ceil ((p+γ)*(5*n+2))
 have down:=Nat.floor_le (show 0≤ (p-γ)*(5*(n:ℝ)+2) by have:=sub_nonneg.mpr γp.le; positivity)
 have pair:=of_regular hn w v r (r/2) κ τ p γ r0.le r1.le (by positivity) (by linarith) κ0.le τ0 q h cr vr bound (by
   apply le_trans _ up; dsimp [p]; nlinarith only [upper',extra,τγ,R,room,γ0.le]) (by
   apply le_trans _ up; dsimp [p]; nlinarith only [q',τγ,room,γ0.le,sq_nonneg r]) (by
   apply le_trans _ up; dsimp [p]; nlinarith only [q',τγ,room,γ0.le,sq_nonneg r]) (by
   dsimp [p] at down
   dsimp [p]
   nlinarith only [down,lower',extra,τγ,R,hU,room,γ0.le,sq_nonneg r])
 apply KReguMF.cyclic_middle p ε p0 p1 ε0 ε1 hn (bitSet w) (bitSet v) q h _ large _ _ pair
 · have total:=card_compl (bitSet w)
   simp [Host] at total
   have can:(q:ℝ)+(bitSet w).card≤ 2*n+1:=by linarith [qU,zhi,τr,r1.le,room]
   have nat:q+(bitSet w).card≤ 2*n+1:=by exact_mod_cast can
   omega
 · have f:=Nat.lt_floor_add_one (β*n)
   dsimp [ε]
   nlinarith only [f,hU,τβ,nr,room,mul_le_mul_of_nonneg_left nr β0.le]
open KCoup
theorem failure (r β η:ℝ) (r0:0 < r) (r1:r < 1)
   (β0:0 < β) (β1:β≤ 1) (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance (r^2/5) (β/20)/20)
   (ηβ:η≤ β/10) (ηr:η≤ (1-r)/2)
   {n:ℕ} (hn:0 < n) (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ ω,0≤ ρ ω)
   (Z:Ω→Host n→Bool) (D:Ω→Fin n→Bool)
   (zlaw:HasLaw ρ Z (fun _ => r/2)) (dlaw:HasLaw ρ D (fun _ => r)) :
   prob ρ (fun ω => ¬middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊) ≤
     (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576)):=by
 let κ:=η^3/54
 have k0:0 < κ:=by dsimp [κ]; positivity
 have k1:κ≤ 1:=by
   have h:=pow_le_one₀ η0.le (show η≤ 1 by linarith) (n:=3)
   dsimp [κ]; linarith
 have good:=from_regular r β η r0 r1 β0 β1 η0 η1 ηγ ηβ ηr hn room cubic large
 classical
 let E (w:Host n→Bool):=¬Regular id (r/2) κ w
 let F (v:Fin n→Bool):=¬Regular (offset hn) r κ v
 have vz:=vertex_failure (n:=n) (r/2) κ (by positivity) (by linarith) k0 k1
 have vd:=colour_failure hn r κ r0.le r1.le k0 k1
 have ez:prob ρ (fun ω => E (Z ω))≤ _:=(zlaw E).trans_le vz
 have ed:prob ρ (fun ω => F (D ω))≤ _:=(dlaw F).trans_le vd
 have add:prob ρ (fun ω => ¬middle hn (bitSet (Z ω)) (bitSet (D ω)) ⌊r*n⌋₊ ⌊β*n⌋₊) ≤
     prob ρ (fun ω => E (Z ω))+prob ρ (fun ω => F (D ω)):=by
   unfold prob
   rw [← sum_add_distrib]
   apply sum_le_sum
   intro ω _
   by_cases e:E (Z ω) <;> by_cases f:F (D ω)
   all_goals try (split_ifs <;> linarith [nn ω])
   have ok:=good (Z ω) (D ω) (not_not.mp e) (not_not.mp f)
   simp [e,f,ok]
 linarith
end KMiddRF

namespace KThreD
open Filter Topology KThre
theorem exp_inverse (x:ℝ) (x0:0 < x) (L:ℕ) :
   Real.exp (-x)≤ (L.factorial:ℝ)/x^L:=by
 have fact:(0:ℝ) < L.factorial:=by exact_mod_cast Nat.factorial_pos L
 have h:=(div_le_iff₀ fact).mp (Real.pow_div_factorial_le_exp x x0.le L)
 apply (le_div_iff₀ (pow_pos x0 L)).mpr
 calc
   _≤ Real.exp (-x)*(Real.exp x*(L.factorial:ℝ)) :=
     mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
   _=L.factorial:=by rw [Real.exp_neg]; field_simp
theorem concentration (C k:ℕ) (c:ℝ) (c0:0 < c) :
   Tendsto (fun n:ℕ => (n:ℝ)^k*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0):=by
 let L:=k+2
 let K:ℝ:=(L.factorial:ℝ)/c^L
 have lim:Tendsto (fun n:ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ lim
 filter_upwards [power_le (C*L),eventually_ge_atTop 1] with n bound hn
 have n0:(0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have h:=exp_inverse (c*n/(scale n:ℝ)^C) (by positivity) L
 have h':Real.exp (-c*n/(scale n:ℝ)^C)≤ (L.factorial:ℝ)/(c*n/(scale n:ℝ)^C)^L:=by
   simpa only [neg_div,neg_mul] using h
 have bound':(scale n:ℝ)^(C*L)≤ n:=by exact_mod_cast bound
 calc
   _≤ (n:ℝ)^k*((L.factorial:ℝ)/(c*n/(scale n:ℝ)^C)^L) :=
     mul_le_mul_of_nonneg_left h' (pow_nonneg n0.le k)
   _=K*(scale n:ℝ)^(C*L)/(n:ℝ)^2:=by
     dsimp [K,L]
     rw [pow_mul]
     simp only [div_pow,mul_pow,pow_add]
     field_simp
     <;> ring
   _≤ K*n/(n:ℝ)^2:=by gcongr
   _=K/(n:ℝ):=by field_simp
theorem quadratic_div_scale :
   Tendsto (fun n => ((root n:ℝ)+1)^2/(scale n:ℝ)) atTop (𝓝 0):=by
 have h2:=tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num:(0:ℝ)≤ 1/2) (by norm_num:(1/2:ℝ) < 1)
 have h1:=tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num:(0:ℝ)≤ 1/2) (by norm_num:(1/2:ℝ) < 1)
 have h0:=tendsto_pow_const_mul_const_pow_of_lt_one 0 (by norm_num:(0:ℝ)≤ 1/2) (by norm_num:(1/2:ℝ) < 1)
 have base:Tendsto (fun j:ℕ => ((j:ℝ)+1)^2/(2:ℝ)^j) atTop (𝓝 0):=by
   have h:=(h2.add (h1.const_mul 2)).add h0
   simp only [mul_zero,add_zero] at h
   apply h.congr
   intro j
   simp only [pow_zero,pow_one,one_mul,div_pow,one_pow]
   ring
 simpa [scale,Function.comp_def] using base.comp root_tendsto
theorem stars (k:ℕ) (c:ℝ) (c0:0 < c) :
   Tendsto (fun n:ℕ => (n:ℝ)^k*Real.exp (-c*(scale n:ℝ))) atTop (𝓝 0):=by
 let B:ℝ:=((k:ℝ)+1)*Real.log 2
 have log0:0 < Real.log 2:=Real.log_pos (by norm_num)
 have B0:0 < B:=by dsimp [B]; positivity
 have lim:Tendsto (fun n => (1:ℝ)/(scale n:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop scale_real_tendsto
 have poweq (j:ℕ):(2:ℝ)^j=Real.exp ((j:ℝ)*Real.log 2):=by
   rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ lim
 filter_upwards [quadratic_div_scale.eventually_lt_const (show 0 < c/B by positivity),
   eventually_ge_atTop 1] with n small hn
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have h:=(div_lt_iff₀ D0).mp small
 have hb:B*((root n:ℝ)+1)^2 < c*(scale n:ℝ):=by
   have hh:=mul_lt_mul_of_pos_left h B0
   have eq:B*(c/B*(scale n:ℝ))=c*(scale n:ℝ):=by field_simp
   rwa [eq] at hh
 have nu:(n:ℝ)≤ (2:ℝ)^((root n+1)^2):=by
   exact_mod_cast (window n (by omega)).2.le
 have nq:(root n:ℝ)≤ ((root n:ℝ)+1)^2:=by
   nlinarith only [Nat.cast_nonneg (α:=ℝ) (root n),sq_nonneg (root n:ℝ)]
 have quad:=mul_le_mul_of_nonneg_left nq log0.le
 calc
   _≤ ((2:ℝ)^((root n+1)^2))^k*Real.exp (-c*(scale n:ℝ)) :=
     mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) nu k) (Real.exp_pos _).le
   _=Real.exp ((((root n+1)^2*k:ℕ):ℝ)*Real.log 2-c*(scale n:ℝ)):=by
     rw [← pow_mul,poweq,← Real.exp_add]
     congr 1
     ring
   _≤ Real.exp (-(root n:ℝ)*Real.log 2):=by
     apply Real.exp_le_exp.mpr
     push_cast
     dsimp [B] at hb
     nlinarith only [hb,quad]
   _=1/(scale n:ℝ):=by
     rw [neg_mul,Real.exp_neg,← poweq]
     simp [scale,one_div]
end KThreD

namespace KThreT
open Filter Topology KThre KThreD
theorem concentration (C k L:ℕ) (c:ℝ) (c0:0 < c) :
   Tendsto (fun n:ℕ => (scale n:ℝ)^L*(n:ℝ)^k*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0):=by
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
   (KThreD.concentration C (k+1) c c0)
 filter_upwards [power_le L] with n h
 have h':(scale n:ℝ)^L≤ n:=by exact_mod_cast h
 have bound:=mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right h' (pow_nonneg (Nat.cast_nonneg n) k))
   (Real.exp_pos (-c*n/(scale n:ℝ)^C)).le
 simpa only [pow_succ,mul_comm (n:ℝ) ((n:ℝ)^k)] using bound
theorem linear_concentration (C L:ℕ) (c:ℝ) (c0:0 < c) :
   Tendsto (fun n:ℕ => (scale n:ℝ)^L*(2*(n:ℝ)+1)*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0):=by
 have h:=((concentration C 1 L c c0).const_mul 2).add (concentration C 0 L c c0)
 simp only [mul_zero,add_zero] at h
 apply h.congr
 intro n
 simp only [pow_one,pow_zero]
 ring
theorem stars (C k:ℕ) (hC:0 < C) (c:ℝ) (c0:0 < c) :
   Tendsto (fun n:ℕ => (n:ℝ)^k*Real.exp (-c*(scale n:ℝ)^C)) atTop (𝓝 0):=by
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
   (KThreD.stars k c c0)
 apply Eventually.of_forall
 intro n
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg n) k)
 apply Real.exp_le_exp.mpr
 have D1:(1:ℝ)≤ scale n:=by exact_mod_cast scale_pos n
 have h:(scale n:ℝ)≤ (scale n:ℝ)^C:=by
   simpa only [pow_one] using pow_le_pow_right₀ D1 (show 1≤ C by omega)
 have hc:=mul_le_mul_of_nonneg_left h c0.le
 linarith only [hc]
theorem regularity (C L:ℕ) (a:ℝ) (a0:0 < a) :
   Tendsto (fun n:ℕ => (scale n:ℝ)^L*(2*(n:ℝ)+1)*
     Real.exp ((a/(scale n:ℝ)^C)/96-(a/(scale n:ℝ)^C)^2*(2*n+1)/576)) atTop (𝓝 0):=by
 have limit:=(linear_concentration (C*2) L (a^2/576) (by positivity)).const_mul (Real.exp (a/96))
 simp only [mul_zero] at limit
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ limit
 apply Eventually.of_forall
 intro n
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have D1:(1:ℝ)≤ scale n:=by exact_mod_cast scale_pos n
 let κ:=a/(scale n:ℝ)^C
 have small:κ≤ a:=by
   apply (div_le_iff₀ (pow_pos D0 C)).mpr
   have h:=mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=C) D1) a0.le
   simpa only [mul_one] using h
 have eq:κ^2*n/576=(a^2/576)*n/(scale n:ℝ)^(C*2):=by
   dsimp [κ]
   simp only [div_pow,← pow_mul]
   ring
 have host:=mul_le_mul_of_nonneg_left (show (n:ℝ)≤ 2*n+1 by linarith [Nat.cast_nonneg (α:=ℝ) n]) (sq_nonneg κ)
 have tail:Real.exp (κ/96-κ^2*(2*n+1)/576)≤ Real.exp (a/96)*Real.exp (-(a^2/576)*n/(scale n:ℝ)^(C*2)):=by
   rw [← Real.exp_add]
   apply Real.exp_le_exp.mpr
   have neg:-(a^2/576)*n/(scale n:ℝ)^(C*2)=-κ^2*n/576:=by
     calc
       _=-((a^2/576)*n/(scale n:ℝ)^(C*2)):=by ring
       _=-(κ^2*n/576):=congrArg Neg.neg eq.symm
       _=_:=by ring
   rw [neg]
   linarith only [small,host]
 have bound:=mul_le_mul_of_nonneg_left tail (show 0≤ (scale n:ℝ)^L*(2*n+1) by positivity)
 exact bound.trans_eq (by ring)
end KThreT

namespace KCoveW
open Finset SimpleGraph
variable {A:Type*} [Fintype A] [DecidableEq A] {G:SimpleGraph A}
omit [Fintype A] in
private theorem cross {S:Finset A} {u v:A} (p:G.Walk u v) (hu:u∈S) (hv:v∉S) :
   ∃ x∈S,∃ y∉S,G.Adj x y:=by
 induction p with
 | nil => exact (hv hu).elim
 | @cons u a v edge rest ih =>
   by_cases h:a∈S
   · exact ih h hv
   · exact ⟨u,hu,a,h,edge⟩
omit [Fintype A] in
private theorem insert_edge {r x y} (p:G.Walk r r) (hx:x∈p.support) (adj:G.Adj x y) :
   ∃ q:G.Walk r r,q.length=p.length+2∧q.support.toFinset=insert y p.support.toFinset:=by
 let left:=p.takeUntil x hx
 let right:=p.dropUntil x hx
 let turn:G.Walk x x:=.cons adj (.cons adj.symm .nil)
 let q:=left.append (turn.append right)
 have orig:left.append right=p:=p.take_spec hx
 refine ⟨q,?_,?_⟩
 · have len:=congrArg Walk.length orig
   simp only [Walk.length_append] at len
   simp [q,turn,Walk.length_append]; omega
 · ext a
   have prior:a∈p.support ↔ a∈left.support ∨ a∈right.support:=by
     rw [← orig]; exact Walk.mem_support_append_iff ..
   simp only [q,List.mem_toFinset,Walk.mem_support_append_iff,turn,Walk.support_cons,Walk.support_nil,
     List.mem_cons,mem_insert,prior]
   grind
theorem spanning (connected:G.Connected) (r:A) :
   ∃ p:G.Walk r r,p.support.toFinset=univ∧p.length=2*(Fintype.card A-1):=by
 classical
 have build (k:ℕ) (small:k < Fintype.card A):∃ p:G.Walk r r,p.support.toFinset.card=k+1∧p.length=2*k:=by
   induction k with
   | zero => exact ⟨.nil,by simp,by simp⟩
   | succ k ih =>
     obtain ⟨p,card,len⟩:=ih (by omega)
     have miss:p.support.toFinset≠univ:=by
       intro eq; rw [eq,card_univ] at card; omega
     obtain ⟨v,_,out⟩:=Finset.not_subset.mp (show ¬univ⊆p.support.toFinset from fun h => miss (Subset.antisymm (subset_univ _) h))
     obtain ⟨walk⟩:=connected.preconnected r v
     obtain ⟨x,hx,y,hy,edge⟩:=cross walk (List.mem_toFinset.mpr p.start_mem_support) out
     obtain ⟨q,eq,points⟩:=insert_edge p (List.mem_toFinset.mp hx) edge
     exact ⟨q,by rw [points,card_insert_of_notMem hy,card],by omega⟩
 have pos:0 < Fintype.card A:=Fintype.card_pos_iff.mpr ⟨r⟩
 obtain ⟨p,card,len⟩:=build (Fintype.card A-1) (by omega)
 exact ⟨p,eq_univ_of_card _ (by omega),len⟩
end KCoveW

namespace KCondR
open Finset Filter KRese KRandS KCyclP KCoup
 KFiniL KThin
def Replete {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (s:ℝ):Prop :=
 ∀ d,s≤ ((edges (nd n hn) X Z d).card:ℝ)
theorem loss {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (s p t x:ℝ)
   (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (t4:t*4≤ 1) (rich:Replete hn X Z s) :
   prob (bitMass p) (fun w => ¬Replete hn X (Z∩bitSet w) (p*s-x)) ≤
     n*(2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x)):=by
 classical
 let E:=edges (nd n hn) X Z
 let a (d:Fin n) (i:Host n):=((E d).filter (fun e => e.2=i)).card
 have cap d i:a d i≤ 4:=by
   apply le_trans (card_le_card ?_) (edge_load _ (nd_symm hn) (nd_two hn) X Z d i)
   exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,.inr (mem_filter.mp he).2⟩
 have sum (d) (U:Finset (Host n)):∑ i∈U,a d i=(edges (nd n hn) X (Z∩U) d).card:=by
   dsimp only [a]; rw [sum_card_fiberwise_eq_card_filter]
   congr 1
   ext e; simp only [E,edges,mem_filter,mem_product,mem_inter]; tauto
 let bad (d:Fin n) (w:Host n→Bool):=((edges (nd n hn) X (Z∩bitSet w) d).card:ℝ) < p*s-x
 have one (d):prob (bitMass p) (bad d)≤ 2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x):=by
   have h:=KReplS.weighted_tail (a d) (cap d) p t x p0 p1 t0 t4
   push_cast at h
   apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_) h
   intro w small
   rw [← Nat.cast_sum,← Nat.cast_sum,sum,sum,inter_univ]
   change ((edges (nd n hn) X (Z∩bitSet w) d).card:ℝ) < p*s-x at small
   have:=mul_le_mul_of_nonneg_left (rich d) p0
   exact le_abs.mpr (.inr (by linarith))
 have uni:=union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w) univ bad _
   (fun d _ => one d)
 simpa [prob,Replete,bad,lt_sub_iff_add_lt] using uni
end KCondR

namespace KCoreL
open Finset KCyclP KRandS KDist
variable {I L V K:Type*} [Fintype I] [Fintype L] [DecidableEq V] [DecidableEq K]
inductive Attached (R:I→I→Prop) (parent:L→I):I ⊕ L→I ⊕ L→Prop
 | core {i j} (h:R i j):Attached R parent (.inl i) (.inl j)
 | leaf (l):Attached R parent (.inl (parent l)) (.inr l)
 | reverse (l):Attached R parent (.inr l) (.inl (parent l))
def Rainbow {A:Type*} (c:V→V→K) (f:A→V) (R:A→A→Prop):Prop :=
 ∀ {u v x y},R u v→R x y→c (f u) (f v)=c (f x) (f y) →
   (u=x∧v=y) ∨ (u=y∧v=x)
private theorem assign (c:V→V→K) (anchor:L ↪ V) (T:Finset V) (G:Finset K)
   {M:Finset (V × V)} (h:Covers c M (univ.image anchor) T G) :
   ∃ f:L ↪ V,(∀ l,f l∈T)∧(∀ l,c (anchor l) (f l)∈G) ∧
     Function.Injective (fun l => c (anchor l) (f l)):=by
 classical
 have ex (l:L):∃ y,(anchor l,y)∈M:=by
   have mem:anchor l∈M.image Prod.fst:=h.sources ▸ mem_image_of_mem _ (mem_univ l)
   obtain ⟨⟨u,v⟩,uv,eq⟩:=mem_image.mp mem
   exact ⟨v,eq ▸ uv⟩
 choose f hf using ex
 have inj:Function.Injective f:=by
   intro k l eq
   exact anchor.injective (congrArg Prod.fst (h.target_inj (hf k) (hf l) eq))
 refine ⟨⟨f,inj⟩,fun l => h.targets (mem_image_of_mem Prod.snd (hf l)),?_,?_⟩
 · intro l
   rw [← h.colours]
   exact mem_image_of_mem _ (hf l)
 · intro k l eq
   exact anchor.injective (congrArg Prod.fst (h.colour_inj (hf k) (hf l) eq))
omit [Fintype L] [DecidableEq K] in
theorem from_leaves (c:V→V→K) (sym:∀ u v,c u v=c v u) (f:I ↪ V) (parent:L→I)
   (R:I→I→Prop) (old:Rainbow c f R) (T:Finset V) (G:Finset K)
   (freshV:Disjoint (univ.image f) T) (freshC:∀ i j,R i j→c (f i) (f j)∉G)
   (l:L ↪ V) (position:∀ j,l j∈T) (col:∀ j,c (f (parent j)) (l j)∈G)
   (inj:Function.Injective (fun j => c (f (parent j)) (l j))) :
   ∃ g:I ⊕ L ↪ V,(∀ i,g (.inl i)=f i)∧Rainbow c g (Attached R parent) ∧
     (∀ j,g (.inr j)∈T)∧(∀ j,c (g (.inl (parent j))) (g (.inr j))∈G):=by
 have sep (i:I) (j:L):f i≠l j:=fun e =>
   disjoint_left.mp freshV (mem_image_of_mem _ (mem_univ i)) (e ▸ position j)
 let g:I ⊕ L ↪ V:=⟨Sum.elim f l,by
   intro i j eq
   cases i with
   | inl i =>
     cases j with
     | inl j => exact congrArg Sum.inl (f.injective eq)
     | inr j => exact (sep i j eq).elim
   | inr i =>
     cases j with
     | inl j => exact (sep j i eq.symm).elim
     | inr j => exact congrArg Sum.inr (l.injective eq)⟩
 have mixed {i j:I} (r:R i j) (k:L):c (f i) (f j)≠c (f (parent k)) (l k) :=
   fun eq => freshC i j r (eq ▸ col k)
 refine ⟨g,fun _ => rfl,?_,position,col⟩
 intro u v x y uv xy eq
 cases uv with
 | core r =>
   cases xy with
   | core s =>
     rcases old r s eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
   | leaf k => exact (mixed r k eq).elim
   | reverse k => exact (mixed r k (eq.trans (sym (l k) _))).elim
 | leaf i =>
   cases xy with
   | core s => exact (mixed s i eq.symm).elim
   | leaf j => have same:=inj eq; subst j; simp
   | reverse j => have same:=inj (eq.trans (sym (l j) _)); subst j; simp
 | reverse i =>
   cases xy with
   | core s => exact (mixed s i (eq.symm.trans (sym (l i) _))).elim
   | leaf j => have same:=inj ((sym _ (l i)).trans eq); subst j; simp
   | reverse j => have same:=inj (((sym _ (l i)).trans eq).trans (sym (l j) _)); subst j; simp
theorem extend_with_resources (c:V→V→K) (sym:∀ u v,c u v=c v u) (f:I ↪ V) (parent:L ↪ I)
   (R:I→I→Prop) (old:Rainbow c f R) (T:Finset V) (G:Finset K)
   (freshV:Disjoint (univ.image f) T) (freshC:∀ i j,R i j→c (f i) (f j)∉G)
   {M:Finset (V × V)} (h:Covers c M (univ.image (parent.trans f)) T G) :
   ∃ g:I ⊕ L ↪ V,(∀ i,g (.inl i)=f i)∧Rainbow c g (Attached R parent) ∧
     (∀ l,g (.inr l)∈T)∧(∀ l,c (g (.inl (parent l))) (g (.inr l))∈G):=by
 obtain ⟨l,position,col,inj⟩:=assign c (parent.trans f) T G h
 exact from_leaves c sym f parent R old T G freshV freshC l position col inj
end KCoreL

namespace KLeafP
open Finset SimpleGraph KCoreL
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
def At (S:Finset A) (x y:A):=x∈S∧y∈S∧G.Adj x y∧∀ z∈S,G.Adj x z→z=y
noncomputable def centers (S keep:Finset A):=by
 classical exact S.filter (fun y => (¬∃ z,At G S y z)∧∃ x∉keep,At G S x y)
def Batch (S Q:Finset A):Prop:=Q⊆S∧∃ parent:Q ↪ A,
 (∀ x,parent x∈S \ Q)∧∀ x:Q,At G S x.val (parent x)
theorem select (S keep:Finset A) :
   ∃ Q,Batch G S Q∧Disjoint keep Q∧Q.card=(centers G S keep).card:=by
 classical
 let J:=centers G S keep
 have chooseLeaf (j:J):∃ x∉keep,At G S x j.val:=(mem_filter.mp j.property).2.2
 choose leaf fresh adj using chooseLeaf
 have inj:Function.Injective leaf:=by
   intro a b eq
   exact Subtype.ext ((adj a).2.2.2 _ (adj b).2.1 (eq ▸ (adj b).2.2.1)).symm
 let Q:=univ.image leaf
 have qs:Q⊆S:=by intro x h; obtain ⟨j,_,rfl⟩:=mem_image.mp h; exact (adj j).1
 have pre (x:Q):∃ j,leaf j=x.val:=by simpa [Q] using x.property
 choose j eq using pre
 let parent:Q ↪ A:=⟨fun x => (j x).val,fun x y e => Subtype.ext ((eq x).symm.trans ((congrArg leaf (Subtype.ext e)).trans (eq y)))⟩
 refine ⟨Q,⟨qs,parent,?_,?_⟩,?_,by simp [Q,J,card_image_of_injective _ inj]⟩
 · intro x; refine mem_sdiff.mpr ⟨(adj (j x)).2.1,?_⟩
   intro h; obtain ⟨k,_,same⟩:=mem_image.mp h
   change leaf k=(j x).val at same
   exact (mem_filter.mp (j x).property).2.1 ⟨k.val,same ▸ adj k⟩
 · intro x; exact eq x ▸ adj (j x)
 · apply Finset.disjoint_left.mpr; rintro x old h; obtain ⟨k,_,rfl⟩:=mem_image.mp h; exact fresh k old
inductive Restores (keep:Finset A):ℕ→Finset A→Finset A→Prop
 | nil (S):Restores keep 0 S S
 | step {k R S Q} (previous:Restores keep k R (S \ Q))
     (batch:Batch G S Q) (clean:Disjoint keep Q):Restores keep (k+1) R S
theorem peel (S keep:Finset A) (h:ℕ) (h0:0 < h) :
   ∃ R k,R⊆S∧keep∩S⊆R∧Restores G keep k R S ∧
     (centers G R keep).card < h∧R.card+k*h≤ S.card:=by
 classical
 induction S using Finset.strongInduction with
 | H S ih =>
   by_cases low:(centers G S keep).card < h
   · exact ⟨S,0,Subset.rfl,inter_subset_right,.nil S,low,by simp⟩
   obtain ⟨Q,batch,clean,size⟩:=select G S keep
   have qpos:0 < Q.card:=by omega
   have sub:S \ Q ⊂ S:=sdiff_ssubset batch.1 (card_pos.mp qpos)
   obtain ⟨R,k,rs,selected,chain,stop,budget⟩:=ih _ sub
   have sum:=card_sdiff_add_card_eq_card batch.1
   refine ⟨R,k+1,rs.trans sdiff_subset,?_,.step chain batch clean,stop,?_⟩
   · intro x hx; obtain ⟨a,b⟩:=mem_inter.mp hx
     exact selected (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,Finset.disjoint_left.mp clean a⟩⟩)
   · rw [Nat.succ_mul]; omega
end KLeafP

namespace KPeelG
open Finset SimpleGraph KLeafP KCoreL
variable {A:Type*} [DecidableEq A] {G:SimpleGraph A} {S Q:Finset A}
theorem attach_any (sub:Q⊆S) (parent:Q→(S \ Q:Finset A)) (leaf:∀ x:Q,At G S x.val (parent x).val) :
   ∃ e:((S \ Q:Finset A) ⊕ Q) ≃ S,
     (∀ x,(e (.inl x)).val=x.val)∧(∀ x,(e (.inr x)).val=x.val) ∧
     ∀ a b,G.Adj (e a).val (e b).val ↔ Attached (fun x y:(S \ Q:Finset A) => G.Adj x.val y.val) parent a b:=by
 classical
 let join:(S \ Q:Finset A) ⊕ Q→S:=Sum.elim (fun x => ⟨x.val,(mem_sdiff.mp x.property).1⟩)
   (fun x => ⟨x.val,sub x.property⟩)
 let split (x:S):(S \ Q:Finset A) ⊕ Q:=if found:x.val∈Q then .inr ⟨x.val,found⟩
   else .inl ⟨x.val,mem_sdiff.mpr ⟨x.property,found⟩⟩
 let e:((S \ Q:Finset A) ⊕ Q) ≃ S:=⟨join,split,by
   intro z; cases z with
   | inl a => simp [split,join,(mem_sdiff.mp a.property).2]
   | inr a => simp [split,join,a.property],by
   intro z; dsimp [split]; split <;> rfl⟩
 refine ⟨e,fun _ => rfl,fun _ => rfl,fun a b => ⟨?_,?_⟩⟩
 · cases a with
   | inl a =>
     cases b with
     | inl b => exact fun h => Attached.core h
     | inr b =>
       intro edge
       have eq:a=parent b:=Subtype.ext ((leaf b).2.2.2 _ (mem_sdiff.mp a.property).1 edge.symm)
       exact eq ▸ Attached.leaf b
   | inr a =>
     cases b with
     | inl b =>
       intro edge
       have eq:b=parent a:=Subtype.ext ((leaf a).2.2.2 _ (mem_sdiff.mp b.property).1 edge)
       exact eq ▸ Attached.reverse a
     | inr b =>
       intro edge
       have eq:=(leaf a).2.2.2 _ (sub b.property) edge
       exact ((mem_sdiff.mp (parent a).property).2 (eq ▸ b.property)).elim
 · intro edge
   cases edge with
   | core r => exact r
   | leaf j => exact (leaf j).2.2.1.symm
   | reverse j => exact (leaf j).2.2.1
theorem attached (h:Batch G S Q) :
   ∃ (parent:Q ↪ (S \ Q:Finset A)) (e:((S \ Q:Finset A) ⊕ Q) ≃ S),
     (∀ x,(e (.inl x)).val=x.val)∧(∀ x,(e (.inr x)).val=x.val) ∧
     ∀ a b,G.Adj (e a).val (e b).val ↔ Attached (fun x y:(S \ Q:Finset A) => G.Adj x.val y.val) parent a b:=by
 obtain ⟨sub,f,inside,leaf⟩:=h
 let parent:Q ↪ (S \ Q:Finset A):=⟨fun x => ⟨f x,inside x⟩,fun _ _ eq => f.injective (congrArg Subtype.val eq)⟩
 exact ⟨parent,attach_any sub parent leaf⟩
theorem connected_any (sub:Q⊆S) (parent:Q→(S \ Q:Finset A)) (leaf:∀ x:Q,At G S x.val (parent x).val) (original:(G.induce (S:Set A)).Connected) :
   (G.induce ((S \ Q:Finset A):Set A)).Connected:=by
 classical
 let kept:Set S:={x | x.val∉Q}
 let e:(↑(S \ Q:Finset A):Set A) ≃ kept :=
   ⟨fun x => ⟨⟨x.val,(mem_sdiff.mp x.2).1⟩,(mem_sdiff.mp x.2).2⟩,
     fun x => ⟨x.val.val,mem_sdiff.mpr ⟨x.val.2,x.2⟩⟩,fun _ => rfl,fun _ => rfl⟩
 let iso:(G.induce ((S \ Q:Finset A):Set A)) ≃g (G.induce (S:Set A)).induce kept :=
   ⟨e,Iff.rfl⟩
 rw [SimpleGraph.connected_iff]
 constructor
 · apply iso.preconnected_iff.mpr
   apply original.preconnected.induce_of_degree_eq_one
   intro x hx y hy z hz
   have inQ:x.val∈Q:=by simpa [kept] using hx
   have unique:=(leaf ⟨x.val,inQ⟩).2.2.2
   exact Subtype.ext ((unique y.val y.2 hy).trans (unique z.val z.2 hz).symm)
 · obtain ⟨x⟩:=original.nonempty
   by_cases inside:x.val∈Q
   · exact ⟨parent ⟨x.val,inside⟩⟩
   · exact ⟨⟨x.val,mem_sdiff.mpr ⟨x.2,inside⟩⟩⟩
theorem connected (h:Batch G S Q) (old:(G.induce (S:Set A)).Connected) :
   (G.induce ((S \ Q:Finset A):Set A)).Connected:=by
 obtain ⟨sub,f,inside,leaf⟩:=h
 exact connected_any sub (fun x => ⟨f x,inside x⟩) leaf old
theorem residual_connected {keep R:Finset A} {k:ℕ} (chain:Restores G keep k R S)
   (old:(G.induce (S:Set A)).Connected):(G.induce (R:Set A)).Connected:=by
 induction chain with
 | nil => exact old
 | step _ batch _ ih => exact ih (connected batch old)
end KPeelG

namespace KStarP
open Finset SimpleGraph KLeafP KPeelG
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
noncomputable def arms (S keep:Finset A) (v:A):=by
 classical exact S.filter (fun x => x∉keep∧At G S x v)
noncomputable def hubs (S keep:Finset A) (d:ℕ):=by
 classical exact (centers G S keep).filter (fun v => d≤ (arms G S keep v).card)
noncomputable def cut (S keep:Finset A) (d:ℕ) :=
 (hubs G S keep d).biUnion (arms G S keep)
noncomputable def leaves (S:Finset A):=by
 classical exact S.filter (fun x => ∃ v,At G S x v)
private theorem stay {B:Type*} {H:SimpleGraph B} (P:B→Prop) (closed:∀ a b,P a→H.Adj a b→P b)
   {a b} (w:H.Walk a b) (first:P a):P b:=by
 induction w with
 | nil => exact first
 | cons e _ ih => exact ih (closed _ _ first e)
omit [Fintype A] in
private theorem parent_not_leaf {S:Finset A} (con:(G.induce (S:Set A)).Connected) (size:2 < S.card)
   {x y} (h:At G S x y):¬∃ z,At G S y z:=by
 rintro ⟨z,hz⟩
 have ez:=hz.2.2.2 x h.1 h.2.2.1.symm
 subst z
 have close (a b:S) (ha:a.val=x ∨ a.val=y) (e:(G.induce (S:Set A)).Adj a b):b.val=x ∨ b.val=y:=by
   change G.Adj a.val b.val at e
   rcases ha with eq|eq <;> rw [eq] at e
   · exact .inr (h.2.2.2 _ b.property e)
   · exact .inl (hz.2.2.2 _ b.property e)
 have sub:S⊆{x,y}:=by
   intro a ha
   obtain ⟨w⟩:=con.preconnected ⟨x,h.1⟩ ⟨a,ha⟩
   have endpt:=stay (fun b:S => b.val=x ∨ b.val=y) close w (.inl rfl)
   simpa using endpt
 have small:=(card_le_card sub).trans (card_le_two ..)
 omega
omit [Fintype A] in
private theorem arm {S keep:Finset A} {x v:A} (h:x∈arms G S keep v):x∉keep∧At G S x v:=by classical exact (mem_filter.mp h).2
private theorem hub {S keep:Finset A} {d:ℕ} {v} (h:v∈hubs G S keep d) :
   v∈centers G S keep∧d≤ (arms G S keep v).card:=by classical exact mem_filter.mp h
theorem remove (S keep:Finset A) (d:ℕ) :
   let B:=hubs G S keep d
   let Q:=cut G S keep d
   Q⊆S∧Disjoint keep Q∧B⊆S \ Q ∧
   (∀ v∈B,d≤ (arms G S keep v).card) ∧
   (B:Set A).PairwiseDisjoint (arms G S keep) ∧
   ∃ parent:Q→(S \ Q:Finset A),(∀ x,(parent x).val∈B)∧∀ x,At G S x.val (parent x).val:=by
 classical
 let B:=hubs G S keep d
 let Q:=cut G S keep d
 have witness (x:Q):∃ v∈B,x.val∈arms G S keep v:=mem_biUnion.mp x.property
 have keepH (v) (hv:v∈B):v∈S \ Q:=by
   obtain ⟨sv,no,_⟩:=mem_filter.mp (hub G hv).1
   refine mem_sdiff.mpr ⟨sv,?_⟩
   intro out; obtain ⟨w,_,hw⟩:=mem_biUnion.mp out
   exact no ⟨w,(arm G hw).2⟩
 choose parent hv hw using witness
 refine ⟨?_,?_,fun _ h => keepH _ h,fun _ h => (hub G h).2,?_,fun x => ⟨parent x,keepH _ (hv x)⟩,
   hv,fun x => (arm G (hw x)).2⟩
 · intro x h; obtain ⟨_,_,mem⟩:=mem_biUnion.mp h; exact (arm G mem).2.1
 · apply Finset.disjoint_left.mpr; rintro x keepX h; obtain ⟨_,_,mem⟩:=mem_biUnion.mp h; exact (arm G mem).1 keepX
 · intro u _ v _ ne; apply Finset.disjoint_left.mpr; intro x xu xv
   exact ne ((arm G xv).2.2.2.2 _ (arm G xu).2.2.1 (arm G xu).2.2.2.1)
theorem few_outside (S keep:Finset A) (d:ℕ) (con:(G.induce (S:Set A)).Connected) (size:2 < S.card) :
   let H:=S \ cut G S keep d
   (G.induce (H:Set A)).Connected∧(leaves G H \ keep).card≤ (d+1)*(centers G S keep).card:=by
 classical
 let Q:=cut G S keep d
 let H:=S \ Q
 let B:=hubs G S keep d
 let T:=centers G S keep
 obtain ⟨qs,_,bv,_,_,parent,pb,pa⟩:=remove G S keep d
 have conH:=connected_any qs parent pa con
 let small:=T \ B
 have sub:leaves G H \ keep⊆B∪small.biUnion (arms G S keep):=by
   intro x hx
   obtain ⟨leaf,exempt⟩:=mem_sdiff.mp hx
   obtain ⟨_,y,h⟩:=by classical exact mem_filter.mp leaf
   by_cases center:x∈B
   · exact mem_union_left _ center
   have xs:=(mem_sdiff.mp h.1).1
   have ys:=(mem_sdiff.mp h.2.1).1
   have original:At G S x y:=by
     refine ⟨xs,ys,h.2.2.1,?_⟩
     intro z zs edge
     by_cases zq:z∈Q
     · let a:Q:=⟨z,zq⟩
       have eq:x=(parent a).val:=(pa a).2.2.2 _ xs edge.symm
       exact (center (eq ▸ pb a)).elim
     · exact h.2.2.2 _ (mem_sdiff.mpr ⟨zs,zq⟩) edge
   have valid:x∈arms G S keep y:=mem_filter.mpr ⟨xs,exempt,original⟩
   have par:y∈T:=mem_filter.mpr ⟨ys,parent_not_leaf G con size original,x,exempt,original⟩
   have yfree:y∉B:=fun high => (mem_sdiff.mp h.1).2 (mem_biUnion.mpr ⟨y,high,valid⟩)
   exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨par,yfree⟩,valid⟩)
 have tiny (v) (vs:v∈small):(arms G S keep v).card≤ d:=by
   obtain ⟨vt,no⟩:=mem_sdiff.mp vs
   by_contra! big; exact no (mem_filter.mpr ⟨vt,big.le⟩)
 have sum:(small.biUnion (arms G S keep)).card≤ T.card*d:=by
   apply (card_biUnion_le ..).trans
   apply (sum_le_sum (fun v h => tiny v h)).trans
   simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right d (card_le_card sdiff_subset)
 have bh:B.card≤ T.card:=card_le_card (filter_subset ..)
 have est:=(card_le_card sub).trans (card_union_le ..)
 refine ⟨conH,?_⟩
 change (leaves G H \ keep).card≤ (d+1)*T.card
 rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d]; omega
end KStarP

namespace KPathC
open SimpleGraph Finset
open Classical in
theorem card_component_eq_card_fiber {V:Type*} [Fintype V] (G:SimpleGraph V)
   (C:G.ConnectedComponent) :
   Fintype.card C=(univ.filter (fun v => G.connectedComponentMk v=C)).card:=by
 rw [← Fintype.card_subtype]
 exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => ⟨id,id⟩))
open Classical in
theorem exists_component_path {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   [DecidableRel G.Adj] (hacyc:G.IsAcyclic) (hdeg:∀ v,G.degree v≤ 2)
   (C:G.ConnectedComponent) :
   ∃ L:List V,L.Nodup∧L.IsChain G.Adj∧(∀ v∈L,G.connectedComponentMk v=C) ∧
     L.length=(Finset.univ.filter (fun v => G.connectedComponentMk v=C)).card:=by
 classical
 have hCconn:C.toSimpleGraph.Connected:=(hacyc.isTree_connectedComponent C).connected
 have hCdeg (w:C):C.toSimpleGraph.degree w≤ 2:=by
   rw [kotzigComponentDegree G C w]
   exact hdeg w.val
 obtain ⟨a,b,p,hp,hcov⟩ :=
   kotzigSpanningPath C.toSimpleGraph hCconn hCdeg
 refine ⟨p.support.map Subtype.val,
   (List.nodup_map_iff Subtype.val_injective).mpr hp.support_nodup,?_,?_,?_⟩
 · refine List.isChain_map_of_isChain Subtype.val ?_ p.isChain_adj_support
   intro u v huv
   exact (C.toSimpleGraph_adj u.2 v.2).mp huv
 · intro v hv
   rw [List.mem_map] at hv
   obtain ⟨w,_,rfl⟩:=hv
   exact (ConnectedComponent.mem_supp_iff C ↑w).mp w.2
 · rw [List.length_map]
   have htf:p.support.toFinset=Finset.univ:=by ext w; simp [hcov w]
   rw [← List.toFinset_card_of_nodup hp.support_nodup,htf,Finset.card_univ,
     card_component_eq_card_fiber G C]
end KPathC

namespace KWalkB
open Finset SimpleGraph
variable {A J:Type*} [Fintype J] {G:SimpleGraph A}
structure Blocks (G:SimpleGraph A) (m b:ℕ) where
 v:(Fin b × Fin m) ↪ A
 chain:∀ i (s t:Fin m),s.val+1=t.val→G.Adj (v (i,s)) (v (i,t))
theorem blocks (L:J→List A) (nd:∀ j,(L j).Nodup) (chain:∀ j,(L j).IsChain G.Adj)
   (separate:∀ i j a,a∈L i→a∈L j→i=j) (m:ℕ) (m0:0 < m) :
   ∃ b,∃ F:Blocks G m b,(∀ k,∃ j,F.v k∈L j) ∧
     (∑ j,(L j).length)≤ b*m+Fintype.card J*m:=by
 classical
 let q j:=(L j).length/m
 let Idx:=Σ j,Fin (q j)
 let atPos (a:Idx) (t:Fin m):=a.2.val*m+t.val
 have cap (a:Idx) (t:Fin m):atPos a t < (L a.1).length:=calc
   _ < (a.2.val+1)*m:=by dsimp [atPos]; rw [Nat.succ_mul]; omega
   _≤ q a.1*m:=Nat.mul_le_mul_right _ a.2.isLt
   _≤ _:=Nat.div_mul_le_self ..
 let get (z:Idx × Fin m):=(L z.1.1)[atPos z.1 z.2]'(cap ..)
 have here (a:Idx) (t:Fin m):get (a,t)∈L a.1:=List.getElem_mem ..
 have inj:Function.Injective get:=by
   rintro ⟨⟨j,i⟩,t⟩ ⟨⟨j',i'⟩,t'⟩ eq
   obtain rfl:j=j':=separate _ _ _ (here ⟨j,i⟩ t) (eq ▸ here ⟨j',i'⟩ t')
   have same:atPos ⟨j,i⟩ t=atPos ⟨j,i'⟩ t':=by
     exact congrArg Fin.val ((nd j).get_inj_iff.mp (show (L j).get ⟨_,cap ⟨j,i⟩ t⟩=(L j).get ⟨_,cap ⟨j,i'⟩ t'⟩ from eq))
   change i.val*m+t.val=i'.val*m+t'.val at same
   have idx:i=i':=by
     apply Fin.ext
     rcases Nat.lt_trichotomy i.val i'.val with h|h|h
     · have a:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at a; omega
     · exact h
     · have a:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at a; omega
   subst i'; obtain rfl:t=t':=Fin.ext (Nat.add_left_cancel same)
   rfl
 let toIdx:=(Fintype.equivFin Idx).symm
 let embed:Fin (Fintype.card Idx) × Fin m ↪ A:=⟨fun z => get (toIdx z.1,z.2),by
   rintro ⟨i,t⟩ ⟨j,s⟩ e
   have same:=inj e
   exact Prod.ext (toIdx.injective (congrArg Prod.fst same)) (congrArg (fun x:Idx × Fin m => x.2) same)⟩
 refine ⟨Fintype.card Idx,⟨embed,?_⟩,fun ⟨i,t⟩ => ⟨_,here (toIdx i) t⟩,?_⟩
 · intro i s t eq
   let a:=toIdx i
   have step:atPos a s+1=atPos a t:=by dsimp [atPos]; omega
   have good:atPos a s+1 < (L a.1).length:=step ▸ cap a t
   have adj:=(List.isChain_iff_getElem.mp (chain a.1)) (atPos a s) good
   change G.Adj (L a.1)[atPos a s] (L a.1)[atPos a t]
   simpa only [step] using adj
 · have one (j):(L j).length≤ q j*m+m:=by
     have upper:=Nat.lt_mul_div_succ (L j).length m0
     dsimp [q]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m] at upper; omega
   have total:=sum_le_sum (s:=univ) (fun j _ => one j)
   simpa [Idx,Fintype.card_sigma,sum_add_distrib,sum_mul] using total
end KWalkB

namespace KBareP
open SimpleGraph Finset KWalkB KLeafP
variable {A:Type*} [DecidableEq A] {m b:ℕ} {G:SimpleGraph A}
structure Bare (G:SimpleGraph A) (S:Finset A) (m b:ℕ) extends Blocks G m b where
 mem:∀ z,v z∈S
 only:∀ i (a j c:Fin m),a.val+1=j.val→j.val+1=c.val →
   ∀ x∈S,G.Adj (v (i,j)) x→x=v (i,a) ∨ x=v (i,c)
open Classical in
def active {S:Finset A} (F:Bare G S m b) (k:ℕ):Finset A :=
 S.filter (fun x => ∀ i j,F.v (i,j)=x→j.val=0 ∨ k≤ j.val)
def column {S:Finset A} (F:Bare G S m b) (j:Fin m):=univ.image (fun i => F.v (i,j))
theorem at_vertex {S:Finset A} (F:Bare G S m b) (k:ℕ) (i:Fin b) (j:Fin m) :
   F.v (i,j)∈active F k ↔ j.val=0 ∨ k≤ j.val:=by
 classical
 constructor
 · intro h; exact (mem_filter.mp h).2 i j rfl
 · intro h; refine mem_filter.mpr ⟨F.mem _,?_⟩
   intro r t e; obtain rfl:t=j:=congrArg Prod.snd (F.v.injective e); exact h
private theorem at_column {S:Finset A} (F:Bare G S m b) (i:Fin b) (j k:Fin m) :
   F.v (i,j)∈column F k ↔ j=k:=by
 constructor
 · intro h; obtain ⟨_,_,e⟩:=mem_image.mp h; exact (congrArg Prod.snd (F.v.injective e)).symm
 · rintro rfl; exact mem_image_of_mem _ (mem_univ i)
private theorem transition {S:Finset A} (F:Bare G S m b) (j:Fin m) (nonzero:j.val≠0) :
   active F j.val \ column F j=active F (j.val+1):=by
 classical
 ext x
 by_cases old:∃ z,F.v z=x
 · obtain ⟨⟨i,t⟩,rfl⟩:=old
   rw [mem_sdiff,at_vertex,at_column,at_vertex]
   have eq:t=j ↔ t.val=j.val:=Fin.ext_iff
   omega
 · have no (i) (t):F.v (i,t)≠x:=fun e => old ⟨_,e⟩
   simp [active,column,no]
private theorem one {S keep:Finset A} (F:Bare G S m b) (avoid:∀ z,F.v z∉keep) (j:ℕ)
   (lo:2≤ j) (hi:j+1 < m) :
   Restores G keep 1 (active F (j+1)) (active F j):=by
 classical
 let a:Fin m:=⟨j-1,by omega⟩
 let t:Fin m:=⟨j,by omega⟩
 let c:Fin m:=⟨j+1,hi⟩
 let Q:=column F t
 have sub:Q⊆active F j:=by
   intro x h; obtain ⟨i,_,rfl⟩:=mem_image.mp h; exact (at_vertex F j _ t).mpr (.inr le_rfl)
 have ex (x:Q):∃ i,F.v (i,t)=x.val:=by simpa [Q,column] using x.property
 choose i pos using ex
 let parent:Q ↪ A:=⟨fun x => F.v (i x,c),fun x y eq => Subtype.ext ((pos x).symm.trans
   ((congrArg (fun z => F.v (z,t)) (congrArg Prod.fst (F.v.injective eq))).trans (pos y)))⟩
 have rest:=transition F t (by dsimp [t]; omega)
 have stay (x:Q):parent x∈active F j \ Q:=by
   rw [show active F j \ Q=active F (j+1) from rest]
   exact (at_vertex F _ _ c).mpr (.inr le_rfl)
 have batch:Batch G (active F j) Q:=by
   refine ⟨sub,parent,stay,fun x => ⟨sub x.property,(mem_sdiff.mp (stay x)).1,?_,?_⟩⟩
   · rw [← pos x]; exact F.chain _ t c rfl
   · intro z hz e; rw [← pos x] at e
     obtain eq|eq:=F.only (i x) a t c (by dsimp [a,t]; omega) rfl _ (mem_filter.mp hz).1 e
     · rw [eq] at hz
       have low:=(at_vertex F j _ a).mp hz
       dsimp [a] at low; omega
     · exact eq
 refine Restores.step (Q:=Q) (rest ▸ Restores.nil _) batch ?_
 apply Finset.disjoint_left.mpr; intro x mem h; obtain ⟨i,_,rfl⟩:=mem_image.mp h; exact avoid _ mem
private theorem compose {Q R S keep:Finset A} {k l:ℕ} (a:Restores G keep k Q R) (b:Restores G keep l R S) :
   Restores G keep (k+l) Q S:=by
 induction b with
 | nil => exact a
 | step _ batch clean ih => exact .step (ih a) batch clean
theorem layers {S keep:Finset A} (F:Bare G S m b) (m4:4≤ m) (avoid:∀ z,F.v z∉keep) :
   Restores G keep (m-4) (active F (m-1)) (active F 3):=by
 have build (k) (bound:3+k < m):Restores G keep k (active F (3+k)) (active F 3):=by
   induction k with
   | zero => exact .nil _
   | succ k ih =>
     have first:=one F avoid (3+k) (by omega) (by omega)
     have tail:=ih (by omega)
     simpa [Nat.add_comm 1 k,Nat.add_assoc] using compose first tail
 simpa only [show 3+(m-4)=m-1 by omega] using build (m-4) (by omega)
end KBareP

namespace KBareB
open Finset SimpleGraph KBareP KWalkB
variable {A:Type*} [DecidableEq A] {m b:ℕ} {G:SimpleGraph A} {S H:Finset A}
def lift (hs:H⊆S) (F:Blocks (G.induce (H:Set A)) m b)
   [DecidableRel (G.induce (H:Set A)).Adj]
   (two:∀ z,(G.induce (H:Set A)).degree (F.v z)=2)
   (clean:∀ z x,x∈S→G.Adj (F.v z).val x→x∈H):Bare G S m b:=by
 classical
 let K:=G.induce (H:Set A)
 refine ⟨⟨F.v.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i a c e => F.chain i a c e⟩,
   fun z => hs (F.v z).property,?_⟩
 intro i a j c aj jc x xs edge
 have ca:a≠c:=by intro eq; have:=congrArg Fin.val eq; omega
 have ne:F.v (i,a)≠F.v (i,c):=fun e => ca (congrArg Prod.snd (F.v.injective e))
 have seteq:{F.v (i,a),F.v (i,c)}=K.neighborFinset (F.v (i,j)):=by
   apply eq_of_subset_of_card_le
   · apply insert_subset_iff.mpr
     exact ⟨(K.mem_neighborFinset _ _).mpr (F.chain i a j aj).symm,singleton_subset_iff.mpr ((K.mem_neighborFinset _ _).mpr (F.chain i j c jc))⟩
   · rw [card_neighborFinset_eq_degree,two,card_insert_of_notMem (by simpa using ne),card_singleton]
 let y:H:=⟨x,clean (i,j) x xs edge⟩
 have mem:y∈K.neighborFinset (F.v (i,j)):=(K.mem_neighborFinset _ _).mpr edge
 rw [← seteq,mem_insert,mem_singleton] at mem
 exact mem.imp (congrArg Subtype.val) (congrArg Subtype.val)
theorem protected_mem (F:Bare G S m b) {x:A} (xs:x∈S) (off:∀ z,F.v z≠x) (k:ℕ) :
   x∈active F k:=by classical exact mem_filter.mpr ⟨xs,fun _ _ e => (off _ e).elim⟩
theorem small_core (F:Bare G S m b) (hm:2≤ m) (inside:∀ z,F.v z∈H) :
   (H∩active F (m-1)).card≤ H.card-b*m+2*b:=by
 classical
 let all:=univ.image F.v
 let first:Fin m:=⟨0,by omega⟩
 let last:Fin m:=⟨m-1,by omega⟩
 have contained:all⊆H:=by intro x mem; obtain ⟨z,_,rfl⟩:=mem_image.mp mem; exact inside z
 have allsize:all.card=b*m:=by simp [all,card_image_of_injective _ F.v.injective]
 let C j:=column F j
 have count j:(C j).card≤ b:=by simpa [C,column] using (card_image_le (s:=(univ:Finset (Fin b))) (f:=fun i => F.v (i,j)))
 have sub:H∩active F (m-1)⊆(H \ all)∪(C first∪C last):=by
   intro x mem; obtain ⟨xh,xs⟩:=mem_inter.mp mem
   by_cases h:x∈all
   · obtain ⟨⟨i,t⟩,_,rfl⟩:=mem_image.mp h
     rcases (at_vertex F _ _ _).mp xs with eq|le
     · obtain rfl:t=first:=Fin.ext eq
       exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
     · obtain rfl:t=last:=Fin.ext (by dsimp [last]; omega)
       exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
   · exact mem_union_left _ (mem_sdiff.mpr ⟨xh,h⟩)
 have left:=(card_le_card sub).trans (card_union_le ..)
 have right:=card_union_le (C first) (C last)
 rw [card_sdiff_of_subset contained,allsize] at left
 have lo:=count first
 have hi:=count last
 omega
end KBareB

namespace KPrunB
open Finset SimpleGraph KStarP KBareP KLeafP
open KWalkB
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
theorem neighbor_stays (S keep:Finset A) (d:ℕ) {x y:A}
   (off:x∉hubs G S keep d) (ys:y∈S) (edge:G.Adj x y)
   (xs:x∈S):y∈S \ cut G S keep d:=by
 classical
 refine mem_sdiff.mpr ⟨ys,?_⟩
 intro out
 obtain ⟨v,hv,arm⟩:=mem_biUnion.mp out
 have leaf:At G S y v:=(mem_filter.mp arm).2.2
 have same:x=v:=leaf.2.2.2 x xs edge.symm
 exact off (same ▸ hv)
noncomputable def restore (S keep:Finset A) (d m b:ℕ)
   (F:Blocks (G.induce (↑(S \ cut G S keep d):Set A)) m b)
   [DecidableRel (G.induce (↑(S \ cut G S keep d):Set A)).Adj]
   (two:∀ z,(G.induce (↑(S \ cut G S keep d):Set A)).degree (F.v z)=2)
   (off:∀ z,(F.v z).val∉hubs G S keep d):Bare G S m b :=
 KBareB.lift sdiff_subset F two (fun z y ys edge =>
   neighbor_stays G S keep d (off z) ys edge (mem_sdiff.mp (F.v z).property).1)
theorem stars_survive (S keep:Finset A) (d m b k:ℕ) (F:Bare G S m b)
   (inside:∀ z,F.v z∈S \ cut G S keep d)
   (off:∀ z,F.v z∉hubs G S keep d) :
   let Q:=cut G S keep d
   let B:=hubs G S keep d
   let R:=active F k
   Q⊆R∧B⊆R \ Q ∧
     (∀ v∈B,d≤ (arms G S keep v).card) ∧
     ∃ parent:Q→(R \ Q:Finset A),
       (∀ x,(parent x).val∈B)∧∀ x,At G R x.val (parent x).val:=by
 classical
 let Q:=cut G S keep d
 let B:=hubs G S keep d
 let R:=active F k
 obtain ⟨qs,_,bs,large,_,parent,pb,pa⟩:=remove G S keep d
 have qstay:Q⊆R:=by
   intro x hx
   exact KBareB.protected_mem F (qs hx)
     (fun z eq => (mem_sdiff.mp (inside z)).2 (eq ▸ hx)) k
 have bstay:B⊆R \ Q:=by
   intro x hx
   refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp (bs hx)).2⟩
   exact KBareB.protected_mem F (mem_sdiff.mp (bs hx)).1
     (fun z eq => off z (eq ▸ hx)) k
 refine ⟨qstay,bstay,large,fun x => ⟨(parent x).val,bstay (pb x)⟩,pb,?_⟩
 intro x
 refine ⟨qstay x.property,(mem_sdiff.mp (bstay (pb x))).1,(pa x).2.2.1,?_⟩
 intro y hy edge
 exact (pa x).2.2.2 y (mem_filter.mp hy).1 edge
theorem small_core (S keep:Finset A) (d m b:ℕ) (F:Bare G S m b)
   (hm:2≤ m) (inside:∀ z,F.v z∈S \ cut G S keep d) :
   (active F (m-1) \ cut G S keep d).card ≤
     (S \ cut G S keep d).card-b*m+2*b:=by
 classical
 have same:active F (m-1) \ cut G S keep d =
     (S \ cut G S keep d)∩active F (m-1):=by
   ext x
   constructor
   · intro h
     exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,
       (mem_sdiff.mp h).2⟩,(mem_sdiff.mp h).1⟩
   · intro h
     exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).2⟩
 rw [same]
 exact KBareB.small_core F hm inside
end KPrunB

namespace KStarS
open Finset SimpleGraph KLeafP KStarP KBareP
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
open Classical in
def AddsStars (d:ℕ) (R S:Finset A):Prop :=
 ∃ Q:Finset A,Q⊆S∧R=S \ Q ∧
   ∃ parent:Q→R,
     (∀ x,At G S x.val (parent x).val) ∧
     ∀ y:R,(∃ x,parent x=y)→d≤ (univ.filter (fun x:Q => parent x=y)).card
theorem pruned (S K:Finset A) (d m b k:ℕ) (F:Bare G S m b)
   (inside:∀ z,F.v z∈S \ cut G S K d)
   (off:∀ z,F.v z∉hubs G S K d) :
   AddsStars G d (active F k \ cut G S K d) (active F k):=by
 classical
 let Q:=cut G S K d
 let T:=active F k
 let R:=T \ Q
 obtain ⟨qs,bs,large,parent,pb,pa⟩:=KPrunB.stars_survive G S K d m b k F inside off
 refine ⟨Q,qs,rfl,parent,pa,?_⟩
 intro y used
 obtain ⟨x,hx⟩:=used
 have hub:y.val∈hubs G S K d:=hx ▸ pb x
 let arms:=KStarP.arms G S K y.val
 have aq (z:arms):z.val∈Q:=mem_biUnion.mpr ⟨y.val,hub,z.property⟩
 have leaf (z:arms):At G S z.val y.val:=(mem_filter.mp z.property).2.2
 have eq (z:arms):parent ⟨z.val,aq z⟩=y:=by
   apply Subtype.ext
   have edge:=(pa ⟨z.val,aq z⟩).2.2.1
   have ys:(parent ⟨z.val,aq z⟩).val∈S :=
     (mem_filter.mp (mem_sdiff.mp (parent ⟨z.val,aq z⟩).property).1).1
   exact (leaf z).2.2.2 _ ys edge
 let f:arms→{x:Q // parent x=y}:=fun z => ⟨⟨z.val,aq z⟩,eq z⟩
 have injective:Function.Injective f:=by
   intro a b eq
   exact Subtype.ext (congrArg (fun z:{x:Q // parent x=y} => z.val.val) eq)
 have count:=Fintype.card_le_of_injective f injective
 have estimate:arms.card≤ (univ.filter (fun x:Q => parent x=y)).card:=by
   simpa [Fintype.card_subtype] using count
 exact (large y.val hub).trans estimate
end KStarS

namespace KStarC
open Finset SimpleGraph KStarS KLeafP KCoreL
theorem grouped {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (d:ℕ) (R S:Finset A) (step:AddsStars G d R S) :
   ∃ J:Finset R,∃ deg:J→ℕ,∃ e:(R ⊕ (Σ j:J,Fin (deg j))) ≃ S,
     (∀ j,d≤ deg j)∧(∑ j,deg j)=S.card-R.card ∧
     (∀ a,(e (.inl a)).val=a.val) ∧
     ∀ a b,G.Adj (e a).val (e b).val ↔
       Attached (fun x y:R => G.Adj x.val y.val) (fun z:Σ j:J,Fin (deg j) => z.1.val) a b:=by
 classical
 obtain ⟨Q,qs,rfl,parent,leaf,large⟩:=step
 let R:=S \ Q
 let J:=univ.image parent
 let p (x:Q):J:=⟨parent x,mem_image_of_mem parent (mem_univ x)⟩
 let fibre (j:J):={x:Q // p x=j}
 let deg (j:J):=Fintype.card (fibre j)
 let q:(Σ j:J,Fin (deg j)) ≃ Q :=
   (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin (fibre j)).symm)).trans (Equiv.sigmaFiberEquiv p)
 have par (z:Σ j:J,Fin (deg j)):parent (q z)=z.1.val:=by
   exact congrArg Subtype.val ((Fintype.equivFin (fibre z.1)).symm z.2).property
 obtain ⟨e₀,left,_,adj⟩:=KPeelG.attach_any qs parent leaf
 let s:=Equiv.sumCongr (Equiv.refl R) q
 let e:=s.trans e₀
 have related (a b:R ⊕ (Σ j:J,Fin (deg j))) :
     Attached (fun x y:R => G.Adj x.val y.val) parent (s a) (s b) ↔
       Attached (fun x y:R => G.Adj x.val y.val) (fun z:Σ j:J,Fin (deg j) => z.1.val) a b:=by
   cases a with
   | inl a =>
     cases b with
     | inl b => constructor <;> intro h <;> cases h with | core edge => exact .core edge
     | inr b =>
       change Attached _ parent (.inl a) (.inr (q b)) ↔ _
       constructor
       · intro h; cases h; rw [par]; exact .leaf b
       · intro h; cases h; rw [← par b]; exact .leaf (q b)
   | inr a =>
     cases b with
     | inl b =>
       change Attached _ parent (.inr (q a)) (.inl b) ↔ _
       constructor
       · intro h; cases h; rw [par]; exact .reverse a
       · intro h; cases h; rw [← par a]; exact .reverse (q a)
     | inr b => constructor <;> intro h <;> cases h
 refine ⟨J,deg,e,?_,?_,fun a => left a,fun a b => (adj (s a) (s b)).trans (related a b)⟩
 · intro j
   obtain ⟨x,_,eq⟩:=mem_image.mp j.property
   have lower:=large j.val ⟨x,eq⟩
   change d≤ Fintype.card {x:Q // p x=j}
   rw [Fintype.card_subtype]
   have same:(univ.filter (fun x:Q => p x=j)) =
       (univ.filter (fun x:Q => parent x=j.val)):=by
     ext x
     simp only [mem_filter,mem_univ,true_and]
     exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩
   rw [same]
   exact lower
 · have count:=Fintype.card_congr q
   simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] at count
   have partition:=card_sdiff_add_card_eq_card qs
   omega
end KStarC

namespace KPerfM
open Finset Filter KRese KCoup KFiniL KCyclP
 KThin KDist KExacR KRandS
def Perfect {n:ℕ} (hn:0 < n) (V:Finset (Host n)) (D:Finset (Fin n)) (cap:ℕ):Prop :=
 ∀ U:Finset (Host n),Disjoint U V→U.card≤ cap →
   ∃ M G,G⊆D∧Covers (nd n hn) M U V G
theorem finish {n:ℕ} (hn:0 < n) (V W:Finset (Host n)) (D B:Finset (Fin n)) (q a b:ℕ)
   (vd:Disjoint V W) (cd:Disjoint D B) (near:middle hn V D q b)
   (degree:∀ u,3*(a+b)≤ (W.filter (fun v => v≠u∧nd n hn u v∈B)).card) :
   Perfect hn (V∪W) (D∪B) (q+a):=by
 intro U dis size
 obtain ⟨A,au,asize⟩:=exists_subset_card_eq (min_le_right q U.card)
 obtain ⟨S,G,M,sa,gd,miss,one⟩:=near A (dis.mono au subset_union_left) (asize.trans_le (min_le_left ..))
 have su:=sa.trans au
 have bound:(U \ S).card≤ a+b:=by rw [card_sdiff_of_subset su]; omega
 obtain ⟨N,F,fb,two⟩:=KAlmoC.finish_small (nd n hn) (fun u d => (nd_two hn u d).le)
   (U \ S) W B (fun u _ => (Nat.mul_le_mul_left 3 bound).trans (degree u))
 have joint:=glue_two _ one two disjoint_sdiff_self_right vd (cd.mono gd fb)
 have eq:S∪(U \ S)=U:=by ext; simp; grind
 exact ⟨_,_,union_subset_union gd fb,{joint with sources:=joint.sources.trans eq}⟩
theorem zero_middle {n:ℕ} (hn:0 < n) (V:Finset (Host n)) (D:Finset (Fin n)) (b:ℕ) :
   middle hn V D 0 b:=by
 intro X _ h
 have x:X=∅:=card_eq_zero.mp (by omega)
 subst X
 exact ⟨∅,∅,∅,by simp,by simp,by simp,by constructor <;> simp⟩
theorem enlarge {n:ℕ} (hn:0 < n) {V W:Finset (Host n)} {D B:Finset (Fin n)} {q b:ℕ}
   (v:V⊆W) (c:D⊆B) (near:middle hn V D q b):middle hn W B q b:=by
 intro X clean size
 obtain ⟨S,G,M,sub,pal,miss,h⟩:=near X (clean.mono_right v) size
 exact ⟨S,G,M,sub,pal.trans c,miss,{h with targets:=h.targets.trans v}⟩
end KPerfM

namespace KProtB
open SimpleGraph Finset
open Classical in
theorem card_eq_sum_component_edgeFinset_add {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (hG:G.IsAcyclic) :
   Fintype.card V
    =(∑ C:G.ConnectedComponent,(C.toSimpleGraph).edgeFinset.card)
      +Fintype.card G.ConnectedComponent:=by
 classical
 rw [← Finset.card_univ (α:=V),
     Finset.card_eq_sum_card_fiberwise
       (fun (v:V) _ => Finset.mem_univ (G.connectedComponentMk v)),
     show (Fintype.card G.ConnectedComponent)=∑ _C:G.ConnectedComponent,1 by
       simp [Finset.card_univ],
     ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun C _ => ?_)
 have h1:(univ.filter (fun v => G.connectedComponentMk v=C)).card=Fintype.card C:=by
   rw [← Fintype.card_subtype]
   exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => ⟨id,id⟩))
 rw [h1,← (hG.isTree_connectedComponent C).card_edgeFinset]
open Classical in
theorem card_edgeFinset_eq_sum_component {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] :
   G.edgeFinset.card=∑ C:G.ConnectedComponent,(C.toSimpleGraph).edgeFinset.card:=by
 classical
 let emb:∀ C:G.ConnectedComponent,Sym2 (C:Type _) ↪ Sym2 V :=
   fun _ => ⟨Sym2.map Subtype.val,Sym2.map.injective Subtype.val_injective⟩
 have key:G.edgeFinset
    =Finset.univ.biUnion (fun C:G.ConnectedComponent =>
         (C.toSimpleGraph.edgeFinset).map (emb C)):=by
   ext e
   simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_map,
     SimpleGraph.mem_edgeFinset]
   constructor
   · induction e using Sym2.ind with
     | _ a b =>
       intro hab
       rw [SimpleGraph.mem_edgeSet] at hab
       have ha:a∈G.connectedComponentMk a:=rfl
       have hb:b∈G.connectedComponentMk a :=
         (G.connectedComponentMk a).mem_supp_of_adj_mem_supp ha hab
       refine ⟨G.connectedComponentMk a,s(⟨a,ha⟩,⟨b,hb⟩),?_,?_⟩
       · rw [SimpleGraph.mem_edgeSet,SimpleGraph.ConnectedComponent.toSimpleGraph_adj]; exact hab
       · simp [emb]
   · rintro ⟨C,e',he',heq⟩
     rw [← heq]
     induction e' using Sym2.ind with
     | _ x y =>
       rw [SimpleGraph.mem_edgeSet,SimpleGraph.ConnectedComponent.toSimpleGraph_adj] at he'
       simp only [emb,Function.Embedding.coeFn_mk,Sym2.map_mk]
       rw [SimpleGraph.mem_edgeSet]; exact he'
 rw [key,Finset.card_biUnion]
 · refine Finset.sum_congr rfl (fun C _ => ?_)
   rw [Finset.card_map]
 · intro C _ C' _ hCC'
   simp only [Function.onFun]
   rw [Finset.disjoint_left]
   rintro e he he'
   rw [Finset.mem_map] at he he'
   obtain ⟨e1,_,rfl⟩:=he
   obtain ⟨e2,_,he2⟩:=he'
   apply hCC'
   induction e1 using Sym2.ind with
   | _ a b =>
     induction e2 using Sym2.ind with
     | _ x y =>
       simp only [emb,Function.Embedding.coeFn_mk,Sym2.map_mk,Sym2.eq_iff] at he2
       have hCa:G.connectedComponentMk (a:V)=C:=a.2
       have hCb:G.connectedComponentMk (b:V)=C:=b.2
       have hCx:G.connectedComponentMk (x:V)=C':=x.2
       rcases he2 with ⟨h1,_⟩ | ⟨h1,_⟩
       · rw [← hCa,← hCx,h1]
       · rw [← hCb,← hCx,h1]
open Classical in
theorem card_connectedComponent_add_card_edgeFinset {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (hG:G.IsAcyclic) :
   Fintype.card G.ConnectedComponent+G.edgeFinset.card=Fintype.card V:=by
 rw [card_eq_sum_component_edgeFinset_add G hG,card_edgeFinset_eq_sum_component G,
   Nat.add_comm]
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A) [DecidableRel G.Adj]
open Classical in
theorem induced_edge_partition (B:Finset A) :
   (∑ v∈B,G.degree v)+(G.induce (↑(univ \ B):Set A)).edgeFinset.card =
     G.edgeFinset.card+(G.induce (B:Set A)).edgeFinset.card:=by
 classical
 have incidences:(∑ v∈B,G.degree v) =
     ∑ e∈G.edgeFinset,(e.toFinset∩B).card:=by
   simp_rw [← G.card_incidenceFinset_eq_degree,G.incidenceFinset_eq_filter,card_filter]
   rw [sum_comm]
   apply sum_congr rfl
   intro e _
   rw [← card_filter]
   congr 1
   ext v
   simp [and_comm]
 rw [incidences,← G.card_filter_edgeFinset_toFinset_subset,
   ← G.card_filter_edgeFinset_toFinset_subset]
 rw [card_filter,card_filter,← sum_add_distrib]
 have total:G.edgeFinset.card=∑ _∈G.edgeFinset,1:=by simp
 rw [total,← sum_add_distrib]
 apply sum_congr rfl
 intro e he
 induction e using Sym2.ind with
 | _ a b =>
   have edge:G.Adj a b:=by simpa using he
   have ne:a≠b:=edge.ne
   by_cases aB:a∈B <;> by_cases bB:b∈B <;>
     simp [Sym2.toFinset_mk_eq,insert_subset_iff,aB,bB,ne]
open Classical in
theorem components_outside (tree:G.IsTree) (B:Finset A) :
   Fintype.card (G.induce (↑(univ \ B):Set A)).ConnectedComponent +
     B.card+(G.induce (B:Set A)).edgeFinset.card =
       1+∑ v∈B,G.degree v:=by
 have forest:=card_connectedComponent_add_card_edgeFinset
   (G.induce (↑(univ \ B):Set A)) (tree.isAcyclic.induce _)
 have partition:=induced_edge_partition G B
 have total:=card_sdiff_add_card_eq_card (subset_univ B)
 have edges:=tree.card_edgeFinset
 have count:Fintype.card (↑(univ \ B):Set A)=(univ \ B).card :=
   Fintype.card_of_subtype _ (fun _ => Iff.rfl)
 rw [count] at forest
 rw [card_univ] at total
 omega
open Classical in
theorem components_outside_degree_two (tree:G.IsTree) (B:Finset A)
   (two:∀ v∉B,G.degree v=2) :
   Fintype.card (G.induce (↑(univ \ B):Set A)).ConnectedComponent +
     (G.induce (B:Set A)).edgeFinset.card+1=B.card:=by
 have count:=components_outside G tree B
 have total:=card_sdiff_add_card_eq_card (subset_univ B)
 have sum:=sum_sdiff (f:=fun v => G.degree v) (subset_univ B)
 have complement:∑ v∈univ \ B,G.degree v=2*(univ \ B).card:=by
   calc
     _=∑ _v∈univ \ B,2:=sum_congr rfl (fun v hv => two v (mem_sdiff.mp hv).2)
     _=_:=by simp [Nat.mul_comm]
 rw [complement,G.sum_degrees_eq_twice_card_edges] at sum
 have edges:=tree.card_edgeFinset
 rw [card_univ] at total
 omega
open Classical in
theorem protected_component_bound (tree:G.IsTree) (K B:Finset A)
   (kb:K⊆B) (connected:(G.induce (K:Set A)).Connected)
   (two:∀ v∉B,G.degree v=2) :
   Fintype.card (G.induce (↑(univ \ B):Set A)).ConnectedComponent≤ (B \ K).card:=by
 have count:=components_outside_degree_two G tree B two
 have ktree:(G.induce (K:Set A)).IsTree:=⟨connected,tree.isAcyclic.induce _⟩
 have kedges:=ktree.card_edgeFinset
 have kcard:Fintype.card (K:Set A)=K.card :=
   Fintype.card_of_subtype _ (fun _ => Iff.rfl)
 rw [kcard] at kedges
 have monotone:(G.induce (K:Set A)).edgeFinset.card ≤
     (G.induce (B:Set A)).edgeFinset.card:=by
   rw [← G.card_filter_edgeFinset_toFinset_subset,
     ← G.card_filter_edgeFinset_toFinset_subset]
   apply card_le_card
   intro e he
   exact mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans kb⟩
 have total:=card_sdiff_add_card_eq_card kb
 omega
open Classical in
theorem degrees_outside_protected (tree:G.IsTree) (K:Finset A)
   (connected:(G.induce (K:Set A)).Connected) :
   ∑ v∈univ \ K,G.degree v≤ 2*(univ \ K).card:=by
 have count:=components_outside G tree K
 have ktree:(G.induce (K:Set A)).IsTree:=⟨connected,tree.isAcyclic.induce _⟩
 have kedges:=ktree.card_edgeFinset
 have kcard:Fintype.card (K:Set A)=K.card :=
   Fintype.card_of_subtype _ (fun _ => Iff.rfl)
 rw [kcard] at kedges
 have total:=card_sdiff_add_card_eq_card (subset_univ K)
 have sum:=sum_sdiff (f:=fun v => G.degree v) (subset_univ K)
 rw [G.sum_degrees_eq_twice_card_edges] at sum
 have edges:=tree.card_edgeFinset
 rw [card_univ] at total
 omega
open Classical in
theorem non_two_outside_protected [Nontrivial A] (tree:G.IsTree) (K:Finset A)
   (connected:(G.induce (K:Set A)).Connected) :
   ((univ \ K).filter (fun v => G.degree v≠2)).card ≤
     2*((univ \ K).filter (fun v => G.degree v=1)).card:=by
 have point (v:A) :
     (if G.degree v≠2 then 1 else 0)+2 ≤
       G.degree v+2*(if G.degree v=1 then 1 else 0):=by
   have positive:=tree.connected.preconnected.degree_pos_of_nontrivial v
   split_ifs <;> omega
 have total:=sum_le_sum (s:=univ \ K) (fun v _ => point v)
 simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at total
 have bound:=degrees_outside_protected G tree K connected
 rw [card_filter,card_filter]
 omega
end KProtB

namespace KProtBB
open SimpleGraph Finset KWalkB  KPathC
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A) [DecidableRel G.Adj]
theorem cover (tree:G.IsTree) (K B:Finset A) (kb:K⊆B)
   (connected:(G.induce (K:Set A)).Connected)
   (two:∀ v∉B,G.degree v=2) (m:ℕ) (m0:0 < m) :
   ∃ b,∃ F:Blocks G m b,(∀ z,F.v z∉B∧G.degree (F.v z)=2) ∧
     Fintype.card A≤ b*m+B.card+m*(B \ K).card:=by
 classical
 let V:=univ \ B
 let H:=G.induce (V:Set A)
 have deg (v:V):H.degree v≤ 2:=by
   rw [← two v (mem_sdiff.mp v.property).2,← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
   apply Finset.card_le_card_of_injOn Subtype.val
   · intro x hx; exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hx)
   · intro a _ b _ e; exact Subtype.ext e
 choose L nd chain within length using (fun c => exists_component_path H (tree.isAcyclic.induce _) deg c)
 obtain ⟨b,F,_,bound⟩:=blocks L nd chain (fun i j a hi hj => (within i a hi).symm.trans (within j a hj)) m m0
 let output:Blocks G m b:=⟨F.v.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i s t e => F.chain i s t e⟩
 refine ⟨b,output,fun z => ⟨(mem_sdiff.mp (F.v z).property).2,two _ (mem_sdiff.mp (F.v z).property).2⟩,?_⟩
 have sum:(∑ c,(L c).length)=V.card:=by
   simp_rw [length]
   have eq:=card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=H.connectedComponentMk) (fun _ _ => mem_univ _)
   simpa using eq.symm
 rw [sum] at bound
 have count:Fintype.card H.ConnectedComponent≤ (B \ K).card :=
   KProtB.protected_component_bound G tree K B kb connected two
 have total:V.card+B.card=Fintype.card A:=by
   simpa [V] using card_sdiff_add_card_eq_card (subset_univ B)
 have cost:=Nat.mul_le_mul_right m count
 nlinarith
theorem cover_away [Nontrivial A] (tree:G.IsTree) (K Z:Finset A)
   (connected:(G.induce (K:Set A)).Connected) (m:ℕ) (m0:0 < m) :
   ∃ b,∃ F:Blocks G m b,
     (∀ z,F.v z∉K∪Z∧G.degree (F.v z)=2) ∧
     Fintype.card A≤ b*m+K.card+(m+1)*
       (Z.card+2*((univ \ K).filter (fun v => G.degree v=1)).card):=by
 classical
 let D:=(univ \ K).filter (fun v => G.degree v≠2)
 let E:=Z∪D
 let B:=K∪E
 have two (v:A) (off:v∉B):G.degree v=2:=by
   by_contra no
   exact off (mem_union_right K (mem_union_right Z
     (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
       fun h => off (mem_union_left E h)⟩,no⟩)))
 obtain ⟨b,F,valid,bound⟩:=cover G tree K B subset_union_left connected two m m0
 refine ⟨b,F,fun z => ⟨?_,(valid z).2⟩,?_⟩
 · intro h
   rcases mem_union.mp h with h|h
   · exact (valid z).1 (mem_union_left E h)
   · exact (valid z).1 (mem_union_right K (mem_union_left D h))
 · have dcount:=KProtB.non_two_outside_protected G tree K connected
   have ecount:=card_union_le Z D
   have bcount:=card_union_le K E
   have remainder:(B \ K).card≤ E.card:=by
     apply card_le_card
     intro v hv
     exact (mem_union.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2
   have cost:=Nat.mul_le_mul_left m remainder
   have ecost:=Nat.mul_le_mul_left (m+1) ecount
   have dcost:=Nat.mul_le_mul_left (m+1) dcount
   change Fintype.card A≤ b*m+K.card+(m+1)*
     (Z.card+2*((univ \ K).filter (fun v => G.degree v=1)).card)
   change D.card≤ _ at dcount
   change (m+1)*D.card≤ _ at dcost
   change E.card≤ Z.card+D.card at ecount
   change B.card≤ K.card+E.card at bcount
   nlinarith
end KProtBB

namespace KInduC
open Finset SimpleGraph KWalkB KStarP KLeafP
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
open Classical in
theorem cover (S K Z:Finset A) (tree:(G.induce (S:Set A)).IsTree)
   (size:1 < S.card) (ks:K⊆S) (connected:(G.induce (K:Set A)).Connected)
   (m:ℕ) (m0:0 < m) :
   ∃ b,∃ F:Blocks (G.induce (S:Set A)) m b,
     (∀ z,(F.v z).val∉K∪Z∧(G.induce (S:Set A)).degree (F.v z)=2) ∧
     S.card≤ b*m+K.card+(m+1)*(Z.card+2*(leaves G S \ K).card):=by
 classical
 let H:=G.induce (S:Set A)
 let K':Finset S:=univ.filter (fun x => x.val∈K)
 let Z':Finset S:=univ.filter (fun x => x.val∈Z)
 have scard:Fintype.card (S:Set A)=S.card :=
   Fintype.card_of_subtype _ (fun _ => Iff.rfl)
 letI:Nontrivial (S:Set A):=⟨Fintype.one_lt_card_iff.mp (scard.symm ▸ size)⟩
 let f:G.induce (K:Set A) →g H.induce (K':Set S) :=
   ⟨fun x => ⟨⟨x.val,ks x.property⟩,by simp [K',x.property]⟩,fun h => h⟩
 have onto:Function.Surjective f:=by
   intro x
   refine ⟨⟨x.val.val,(mem_filter.mp x.property).2⟩,?_⟩
   rfl
 have con:=connected.map f onto
 obtain ⟨b,F,valid,bound⟩:=KProtBB.cover_away H tree K' Z' con m m0
 have kcount:K'.card≤ K.card:=by
   apply card_le_card_of_injOn Subtype.val
   · intro x hx; exact (mem_filter.mp hx).2
   · intro x _ y _ eq; exact Subtype.ext eq
 have zcount:Z'.card≤ Z.card:=by
   apply card_le_card_of_injOn Subtype.val
   · intro x hx; exact (mem_filter.mp hx).2
   · intro x _ y _ eq; exact Subtype.ext eq
 have lcount:((univ \ K').filter (fun v => H.degree v=1)).card≤ (leaves G S \ K).card:=by
   apply card_le_card_of_injOn Subtype.val
   · intro x hx
     obtain ⟨out,one⟩:=mem_filter.mp hx
     obtain ⟨y,edge,unique⟩:=degree_eq_one_iff_existsUnique_adj.mp one
     refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨x.property,y.val,x.property,y.property,edge,?_⟩,?_⟩
     · intro z zs xz
       exact congrArg Subtype.val (unique ⟨z,zs⟩ xz)
     · intro xk
       exact (mem_sdiff.mp out).2 (mem_filter.mpr ⟨mem_univ _,xk⟩)
   · intro x _ y _ eq; exact Subtype.ext eq
 refine ⟨b,F,fun z => ⟨?_,(valid z).2⟩,?_⟩
 · intro h
   apply (valid z).1
   rcases mem_union.mp h with h|h
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 · nlinarith
end KInduC

namespace KPrunC
open Finset SimpleGraph KLeafP KStarP KBareP
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
theorem cover (tree:G.IsTree) (S K:Finset A) (d m:ℕ)
   (conS:(G.induce (S:Set A)).Connected) (sizeS:2 < S.card)
   (ks:K⊆S) (conK:(G.induce (K:Set A)).Connected)
   (sizeH:1 < (S \ cut G S K d).card) (m0:0 < m) :
   ∃ b,∃ F:Bare G S m b,
     (∀ z,F.v z∈S \ cut G S K d∧F.v z∉K∪hubs G S K d) ∧
     b*m≤ (S \ cut G S K d).card ∧
     (S \ cut G S K d).card≤ b*m+K.card+
       (m+1)*(2*d+3)*(centers G S K).card:=by
 classical
 let H:=S \ cut G S K d
 obtain ⟨_,disjoint,_,_,_,_⟩:=remove G S K d
 have kh:K⊆H:=fun x hx => mem_sdiff.mpr ⟨ks hx,Finset.disjoint_left.mp disjoint hx⟩
 obtain ⟨conH,leaves⟩:=few_outside G S K d conS sizeS
 have treeH:(G.induce (H:Set A)).IsTree:=⟨conH,tree.isAcyclic.induce _⟩
 obtain ⟨b,F,valid,bound⟩:=KInduC.cover G H K (hubs G S K d)
   treeH sizeH kh conK m m0
 have off (z):(F.v z).val∉hubs G S K d :=
   fun h => (valid z).1 (mem_union_right K h)
 let R:=KPrunB.restore G S K d m b F (fun z => (valid z).2) off
 refine ⟨b,R,fun z => ⟨(F.v z).property,(valid z).1⟩,?_,?_⟩
 · have count:=Fintype.card_le_of_injective F.v F.v.injective
   simpa using count
 · have hubs:(hubs G S K d).card≤ (centers G S K).card :=
     card_le_card (filter_subset ..)
   nlinarith
theorem core (tree:G.IsTree) (S K:Finset A) (d m:ℕ)
   (conS:(G.induce (S:Set A)).Connected) (sizeS:2 < S.card)
   (ks:K⊆S) (conK:(G.induce (K:Set A)).Connected)
   (sizeH:1 < (S \ cut G S K d).card) (m2:2≤ m) :
   ∃ b,∃ F:Bare G S m b,
     (∀ z,F.v z∈S \ cut G S K d∧F.v z∉K∪hubs G S K d) ∧
     b*m≤ (S \ cut G S K d).card ∧
     K⊆active F (m-1) \ cut G S K d ∧
     (active F (m-1) \ cut G S K d).card ≤
       K.card+(m+1)*(2*d+3)*(centers G S K).card+2*b:=by
 classical
 obtain ⟨b,F,valid,fit,bound⟩:=cover G tree S K d m conS sizeS ks conK sizeH (by omega)
 obtain ⟨_,disjoint,_,_,_,_⟩:=remove G S K d
 refine ⟨b,F,valid,fit,?_,?_⟩
 · intro x hx
   refine mem_sdiff.mpr ⟨?_,Finset.disjoint_left.mp disjoint hx⟩
   exact KBareB.protected_mem F (ks hx)
     (fun z eq => (valid z).2 (eq ▸ mem_union_left _ hx)) (m-1)
 · have small:=KPrunB.small_core G S K d m b F m2 (fun z => (valid z).1)
   omega
end KPrunC

namespace KSpliB
theorem parameters (d:ℕ) (large:16≤ d) :
   4≤ d^3∧d^3-4≤ d^8∧8*d≤ d^3 ∧
     4*d*(d^3+1)*(2*d+3)≤ d^8:=by
 have cube:24≤ d^3:=by
   calc
     24≤ 16^3:=by norm_num
     _≤ d^3:=Nat.pow_le_pow_left large _
 have square:8≤ d^2:=by
   calc
     8≤ 16^2:=by norm_num
     _≤ d^2:=Nat.pow_le_pow_left large _
 have power:d^3≤ d^8:=Nat.pow_le_pow_right (by omega) (by omega)
 have eight:8*d≤ d^3:=by
   calc
     8*d≤ d^2*d:=Nat.mul_le_mul_right d square
     _=d^3:=by ring
 refine ⟨by omega,by omega,eight,?_⟩
 calc
   4*d*(d^3+1)*(2*d+3)≤ 4*d*(2*d^3)*(3*d):=by gcongr <;> omega
   _=24*d^5:=by ring
   _≤ d^3*d^5:=Nat.mul_le_mul_right _ cube
   _=d^8:=by ring
theorem core_budget (N d k c b r:ℕ) (large:16≤ d)
   (keep:2*d^2*k≤ N) (parents:d^8*c≤ N) (paths:b*d^3≤ N)
   (core:r≤ k+(d^3+1)*(2*d+3)*c+2*b):d*r≤ N:=by
 have bounds:=parameters d large
 have kterm:2*d*k≤ N:=by
   apply le_trans (Nat.mul_le_mul_right k ?_) keep
   nlinarith
 have cterm:=(Nat.mul_le_mul_right c bounds.2.2.2).trans parents
 have bterm:8*d*b≤ N:=by
   exact (Nat.mul_le_mul_right b bounds.2.2.1).trans (by simpa [Nat.mul_comm] using paths)
 have total:=Nat.mul_le_mul_left (4*d) core
 nlinarith
theorem threshold (N d:ℕ) (N0:0 < N) (d0:0 < d) :
   let h:=(N-1)/d^8+1
   0 < h∧N≤ h*d^8 ∧
     (∀ c < h,d^8*c≤ N)∧(∀ k,k*h≤ N→k≤ d^8):=by
 let h:=(N-1)/d^8+1
 change 0 < h∧N≤ h*d^8∧(∀ c < h,d^8*c≤ N)∧(∀ k,k*h≤ N→k≤ d^8)
 have power:0 < d^8:=pow_pos d0 _
 have upper:=Nat.lt_mul_div_succ (N-1) power
 rw [Nat.mul_comm] at upper
 have lower:=Nat.div_mul_le_self (N-1) (d^8)
 have covers:N≤ h*d^8:=by dsimp [h]; omega
 have positive:0 < h:=Nat.zero_lt_succ _
 refine ⟨positive,covers,?_,?_⟩
 · intro c ch
   have le:c≤ (N-1)/d^8:=by dsimp [h] at ch; omega
   have count:=(Nat.mul_le_mul_right (d^8) le).trans lower
   simpa [Nat.mul_comm] using count.trans (Nat.sub_le N 1)
 · intro k budget
   by_contra! high
   have strict:=Nat.mul_lt_mul_of_pos_right high positive
   nlinarith
end KSpliB

namespace KSpliC
open Finset SimpleGraph KLeafP KStarP KBareP
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
def empty (S:Finset A) (m:ℕ):Bare G S m 0 where
 v:=⟨fun z => Fin.elim0 z.1,fun z => Fin.elim0 z.1⟩
 chain:=fun i => Fin.elim0 i
 mem:=fun z => Fin.elim0 z.1
 only:=fun i => Fin.elim0 i
theorem active_empty (S:Finset A) (m k:ℕ):active (empty G S m) k=S:=by
 classical
 ext x
 simp [active]
theorem core (tree:G.IsTree) (N d:ℕ) (large:16≤ d) (order:2*d≤ N)
   (S K:Finset A) (conS:(G.induce (S:Set A)).Connected) (size:S.card≤ N)
   (ks:K⊆S) (conK:(G.induce (K:Set A)).Connected)
   (keep:2*d^2*K.card≤ N) (parents:d^8*(centers G S K).card≤ N) :
   ∃ b,∃ F:Bare G S (d^3) b,
     (∀ z,F.v z∈S \ cut G S K d∧F.v z∉K∪hubs G S K d) ∧
     b*d^3≤ (S \ cut G S K d).card ∧
     K⊆active F (d^3-1) \ cut G S K d ∧
     d*(active F (d^3-1) \ cut G S K d).card≤ N∧d*b≤ N:=by
 classical
 let H:=S \ cut G S K d
 have hs:H.card≤ S.card:=card_le_card sdiff_subset
 obtain ⟨_,disjoint,_,_,_,_⟩:=remove G S K d
 have kh:K⊆H:=fun x hx => mem_sdiff.mpr ⟨ks hx,Finset.disjoint_left.mp disjoint hx⟩
 by_cases small:H.card≤ 2
 · refine ⟨0,empty G S (d^3),fun z => Fin.elim0 z.1,by simp,?_,?_,by simp⟩
   · simpa only [active_empty] using kh
   · rw [active_empty]
     exact (Nat.mul_le_mul_left d small).trans (by simpa [Nat.mul_comm] using order)
 · have sizes:2 < S.card∧1 < H.card:=by omega
   have parameters:=KSpliB.parameters d large
   obtain ⟨b,F,valid,fit,retain,bound⟩:=KPrunC.core G tree S K d (d^3)
     conS sizes.1 ks conK sizes.2 (by omega)
   have paths:b*d^3≤ N:=fit.trans (hs.trans size)
   have corebound:=KSpliB.core_budget N d K.card (centers G S K).card b
     (active F (d^3-1) \ cut G S K d).card large keep parents paths bound
   refine ⟨b,F,valid,fit,retain,corebound,?_⟩
   have dpow:d≤ d^3:=by nlinarith [parameters.2.2.1]
   exact (Nat.mul_le_mul_right b dpow).trans (by simpa [Nat.mul_comm] using paths)
end KSpliC

namespace KMarkS
open Finset SimpleGraph
variable {A:Type*} [Fintype A] [DecidableEq A] {G:SimpleGraph A}
omit [Fintype A] in
private theorem piece {a b:A} (p:G.Walk a b) :
   (G.induce (p.support.toFinset:Set A)).Connected∧p.support.toFinset.card≤ p.length+1:=by
 have eq:(p.support.toFinset:Set A)={x | x∈p.support}:=by ext; simp
 exact ⟨eq ▸ p.connected_induce_support,by simpa [Walk.length_support] using p.support.toFinset_card_le⟩
omit [Fintype A] in
private theorem windows (m k:ℕ) {a b:A} (p:G.Walk a b) (short:p.length≤ (k+1)*m) :
   ∃ S:Fin (k+1)→Finset A,(∀ i,(G.induce (S i:Set A)).Connected∧(S i).card≤ m+1) ∧
     ∀ x∈p.support,∃ i,x∈S i:=by
 induction k generalizing a b with
 | zero =>
   exact ⟨fun _ => p.support.toFinset,fun _ => ⟨(piece p).1,(piece p).2.trans (by simpa using short)⟩,
     fun x hx => ⟨0,List.mem_toFinset.mpr hx⟩⟩
 | succ k ih =>
   let l:=p.take m
   let r:=p.drop m
   have rem:r.length≤ (k+1)*m:=by
     dsimp [r]; rw [Walk.drop_length]; rw [Nat.succ_mul] at short; omega
   obtain ⟨S,small,cover⟩:=ih r rem
   let T:Fin (k+1+1)→Finset A:=Fin.cases l.support.toFinset S
   refine ⟨T,?_,?_⟩
   · intro i; refine Fin.cases ?_ (fun j => small j) i
     exact ⟨(piece l).1,(piece l).2.trans (Nat.add_le_add_right (by simp [l,Walk.take_length]) _)⟩
   · intro x hx
     have split:x∈l.support ∨ x∈r.support :=
       (Walk.mem_support_append_iff ..).mp (show x∈(l.append r).support by rw [show l.append r=p from p.append_take_drop_eq m]; exact hx)
     rcases split with before|after
     · exact ⟨0,List.mem_toFinset.mpr before⟩
     · obtain ⟨j,mem⟩:=cover _ after; exact ⟨j.succ,mem⟩
theorem marked (connected:G.Connected) (r:A) (U:Finset A) (m b:ℕ) (b0:0 < b)
   (budget:2*(Fintype.card A-1)≤ b*m) :
   ∃ S:Finset A,(G.induce (S:Set A)).Connected∧S.card≤ m+1∧U.card≤ b*(U∩S).card:=by
 classical
 obtain ⟨p,full,len⟩:=KCoveW.spanning connected r
 cases b with
 | zero => omega
 | succ b =>
   obtain ⟨S,small,cover⟩:=windows m b p (len ▸ budget)
   let points i:=U∩S i
   obtain ⟨j,_,best⟩:=exists_max_image (univ:Finset (Fin (b+1))) (fun i => (points i).card) ⟨0,mem_univ _⟩
   have sub:U⊆univ.biUnion points:=by
     intro x hx
     have h:x∈p.support:=List.mem_toFinset.mp (full ▸ mem_univ x)
     obtain ⟨i,hi⟩:=cover x h; exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩
   refine ⟨S j,(small j).1,(small j).2,?_⟩
   apply ((card_le_card sub).trans (card_biUnion_le ..)).trans
   simpa using sum_le_sum (s:=univ) (fun i h => best i h)
theorem protected_subtree (connected:G.Connected) (r:A) (U:Finset A) (d:ℕ) (large:16≤ d)
   (order:4*d^2≤ Fintype.card A) (markedCount:Fintype.card A≤ d^3*U.card) :
   ∃ S:Finset A,(G.induce (S:Set A)).Connected∧2*d^2*S.card≤ Fintype.card A ∧
     Fintype.card A≤ d^6*(U∩S).card:=by
 let N:=Fintype.card A
 let q:=4*d^2
 let m:=N/q
 have q0:0 < q:=by dsimp [q]; positivity
 have m0:1≤ m:=(Nat.le_div_iff_mul_le q0).mpr (by simpa [q,N] using order)
 have lower:m*q≤ N:=Nat.div_mul_le_self ..
 have upper:N < (m+1)*q:=by simpa only [m,Nat.mul_comm q] using Nat.lt_mul_div_succ N q0
 have twice:m+1≤ 2*m:=by omega
 have le:N≤ 2*m*q:=upper.le.trans (Nat.mul_le_mul_right q twice)
 have budget:2*(N-1)≤ (16*d^2)*m:=calc
   2*(N-1)≤ 2*N:=Nat.mul_le_mul_left _ (Nat.sub_le ..)
   _≤ 2*(2*m*q):=Nat.mul_le_mul_left _ le
   _=_:=by dsimp [q]; ring
 obtain ⟨S,con,size,covered⟩:=marked connected r U m (16*d^2) (by positivity) budget
 refine ⟨S,con,?_,?_⟩
 · calc
     2*d^2*S.card≤ 2*d^2*(2*m):=Nat.mul_le_mul_left _ (size.trans twice)
     _=m*q:=by dsimp [q]; ring
     _≤ _:=lower
 · calc
     Fintype.card A≤ d^3*U.card:=markedCount
     _≤ d^3*((16*d^2)*(U∩S).card):=Nat.mul_le_mul_left _ covered
     _=16*(d^5*(U∩S).card):=by ring
     _≤ d*(d^5*(U∩S).card):=Nat.mul_le_mul_right _ large
     _=_:=by ring
end KMarkS

namespace KShorPP
open Finset KCyclP KRandS KLeaf KRese
structure Path₃ (n:ℕ) where
 u:Host n
 x:Host n
 y:Host n
 v:Host n
def inner {n} (P:Path₃ n):Finset (Host n):={P.x,P.y}
noncomputable def palette {n} (hn:0 < n) (P:Path₃ n):Finset (Fin n) :=
 {nd n hn P.u P.x,nd n hn P.x P.y,nd n hn P.y P.v}
noncomputable def block {n} (hn:0 < n) (P:Path₃ n):Finset (Fin n ⊕ Host n):=(palette hn P).disjSum (inner P)
structure Valid {n} (hn:0 < n) (P:Path₃ n):Prop where
 distinct:[P.u,P.x,P.y,P.v].Nodup
 rainbow:[nd n hn P.u P.x,nd n hn P.x P.y,nd n hn P.y P.v].Nodup
theorem block_size {n} (hn:0 < n) (P:Path₃ n):(block hn P).card≤ 5:=by
 unfold block inner palette
 rw [card_disjSum]
 have h₁:=card_insert_le (nd n hn P.u P.x) {nd n hn P.x P.y,nd n hn P.y P.v}
 have h₂:=card_insert_le (nd n hn P.x P.y) {nd n hn P.y P.v}
 have h₃:=card_insert_le P.x {P.y}
 simp only [card_singleton] at *
 omega
private theorem mid {n:ℕ} (hn:0 < n) {x y v:Host n} (xy:x≠y) (yv:y≠v) (xv:x≠v)
   (co:nd n hn x y=nd n hn y v):y+y=x+v:=by
 let d:=nd n hn y v
 have a:=(nd_eq_iff hn xy.symm d).mp ((nd_symm hn y x).trans co)
 have b:=(nd_eq_iff hn yv d).mp rfl
 simp only [endpoints,mem_insert,mem_singleton] at a b
 rcases a with e|e <;> rcases b with h|h
 · exact (xv (e.trans h.symm)).elim
 · rw [e,h]; abel
 · rw [e,h]; abel
 · exact (xv (e.trans h.symm)).elim
private theorem unused {A:Type*} [Fintype A] [DecidableEq A] (S:Finset A) (room:S.card < Fintype.card A) :
   ∃ x,x∉S:=by
 obtain ⟨x,_,h⟩:=exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ) (by simpa using room)
 exact ⟨x,h⟩
theorem path_avoiding {n:ℕ} (hn:0 < n) (u v:Host n) (uv:u≠v) (X:Finset (Host n)) (D:Finset (Fin n))
   (room:X.card+4*D.card+8 < 2*n+1) :
   ∃ P:Path₃ n,P.u=u∧P.v=v∧Valid hn P∧Disjoint (inner P) X∧Disjoint (palette hn P) D:=by
 classical
 let c:=nd n hn
 let N (s:Finset (Fin n)) (w:Host n):=s.biUnion (neighbours c w)
 have bound s w:(N s w).card≤ 2*s.card:=by
   simpa [N,Nat.mul_comm] using card_biUnion_le_card_mul s (neighbours c w) 2 (fun d _ => (nd_two hn w d).le)
 have good {s:Finset (Fin n)} {w z:Host n} (ne:z≠w) (free:z∉N s w):c w z∉s :=
   fun hd => free (mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨mem_univ _,ne,rfl⟩⟩)
 let B:=insert u (insert v (X∪N D u))
 have bcard:B.card≤ X.card+2*D.card+2:=by
   have h:=card_insert_le u (insert v (X∪N D u))
   have h':=card_insert_le v (X∪N D u)
   have h'':=card_union_le X (N D u)
   dsimp only [B]; have:=bound D u; omega
 obtain ⟨x,xo⟩:=unused B (by simp [Host]; omega)
 have xout:x≠u∧x≠v∧x∉X∧x∉N D u:=by simpa [B] using xo
 let a:=c u x
 have af:a∉D:=good xout.1 xout.2.2.2
 let D':=insert a D
 let midpoints:=univ.filter (fun z:Host n => z+z=x+v)
 have midcap:midpoints.card≤ 1:=card_le_one.mpr (fun _ hi _ hj =>
   kotzigMidpointInjective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
 let C:=insert u (insert v (insert x (X∪midpoints∪N D' x∪N D' v)))
 have ccard:C.card≤ X.card+4*D.card+8:=by
   have h:=card_insert_le u (insert v (insert x (X∪midpoints∪N D' x∪N D' v)))
   have h':=card_insert_le v (insert x (X∪midpoints∪N D' x∪N D' v))
   have h'':=card_insert_le x (X∪midpoints∪N D' x∪N D' v)
   have z:=card_union_le (X∪midpoints∪N D' x) (N D' v)
   have z':=card_union_le (X∪midpoints) (N D' x)
   have z'':=card_union_le X midpoints
   have dx:=bound D' x
   have dv:=bound D' v
   have sc:D'.card≤ D.card+1:=card_insert_le ..
   dsimp only [C]; omega
 obtain ⟨y,yo⟩:=unused C (by simp [Host]; omega)
 have yout:y≠u∧y≠v∧y≠x∧y∉X∧y+y≠x+v∧y∉N D' x∧y∉N D' v:=by
   simpa [C,midpoints,and_assoc] using yo
 obtain ⟨yu,yv,yx,yX,no,yNx,yNv⟩:=yout
 have middle:=good yx yNx
 have last:c y v∉D':=by change nd n hn y v∉D'; rw [nd_symm hn y v]; exact good yv yNv
 have mc:c x y≠c y v:=fun eq => no (mid hn yx.symm yv xout.2.1 eq)
 refine ⟨⟨u,x,y,v⟩,rfl,rfl,⟨?_,?_⟩,?_,?_⟩
 · simpa [List.nodup_cons,and_assoc] using (show u≠x∧u≠y∧u≠v∧x≠y∧x≠v∧y≠v by grind)
 · change [a,c x y,c y v].Nodup
   simp [D'] at middle last
   simp [List.nodup_cons]; grind
 · simp [inner,Finset.disjoint_left]; grind
 · change Disjoint {a,c x y,c y v} D
   simp [D'] at middle last
   simp [Finset.disjoint_left]; grind
theorem pack {n:ℕ} (hn:0 < n) (u v:Host n) (uv:u≠v) (m:ℕ) (room:14*m+8 < 2*n+1) :
   ∃ f:Fin m→Path₃ n,(∀ i,(f i).u=u∧(f i).v=v∧Valid hn (f i)) ∧
     Pairwise (fun i j => Disjoint (block hn (f i)) (block hn (f j))):=by
 obtain ⟨f,all,sep⟩:=KSwit.pack inner (palette hn) 2 3 m
   (fun _ P => P.u=u∧P.v=v∧Valid hn P) (by
     intro i X D xs ds
     obtain ⟨P,a,b,h,dv,dc⟩:=path_avoiding hn u v uv X D (by have:=i.isLt; omega)
     refine ⟨P,⟨a,b,h⟩,?_,?_,dv,dc⟩
     · simpa [inner] using (card_insert_le P.x {P.y})
     · have a:=card_insert_le (nd n hn P.u P.x) {nd n hn P.x P.y,nd n hn P.y P.v}
       have b:=card_insert_le (nd n hn P.x P.y) {nd n hn P.y P.v}
       simp only [card_singleton] at b
       dsimp [palette]; omega)
 refine ⟨f,fun i => (all i).1,fun i j ne => ?_⟩
 apply disjoint_left.mpr
 intro a hi hj
 cases a with
 | inl k => exact disjoint_left.mp (sep ne).2 (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
 | inr w => exact disjoint_left.mp (sep ne).1 (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj)
end KShorPP

namespace KShorC
open Finset Filter KRese KCyclP KShorPP KFiniL
def Robust {n:ℕ} (hn:0 < n) (s:Finset (Fin n ⊕ Host n)) (k:ℕ):=∀ u v:Host n,u≠v →
 ∀ B:Finset (Fin n ⊕ Host n),B.card≤ k →
   ∃ P:Path₃ n,P.u=u∧P.v=v∧Valid hn P∧block hn P⊆s∧Disjoint (block hn P) B
private theorem miss {I A:Type*} [DecidableEq A] (S:Finset I) (C:I→Finset A)
   (dis:Pairwise (fun i j => Disjoint (C i) (C j))) (B:Finset A) (more:B.card < S.card) :
   ∃ i∈S,Disjoint (C i) B:=by
 classical
 by_contra! no
 have hit (i:S):∃ a:B,(a:A)∈C i:=by
   obtain ⟨a,ha,hb⟩:=not_disjoint_iff.mp (no i i.property)
   exact ⟨⟨a,hb⟩,ha⟩
 choose f hf using hit
 have inj:Function.Injective f:=by
   intro i j same
   by_contra ne
   exact disjoint_left.mp (dis (fun e => ne (Subtype.ext e))) (hf i) (same ▸ hf j)
 have bound:=Fintype.card_le_of_injective f inj
 simp at bound
 omega
theorem robust_tail {n:ℕ} (hn:0 < n) (p:ℝ) (p0:0≤ p) (p1:p≤ 1) (m k:ℕ)
   (room:14*m+8 < 2*n+1) :
   prob (bitMass p) (fun w => ¬Robust hn (bitSet w) k) ≤
     (2*(n:ℝ)+1)^2*((2:ℝ)^k*(1-p^5/2)^m):=by
 classical
 let bad (z:Host n × Host n) (w:Fin n ⊕ Host n→Bool) :=
   z.1≠z.2∧∃ B:Finset (Fin n ⊕ Host n),B.card≤ k ∧
     ¬∃ P:Path₃ n,P.u=z.1∧P.v=z.2∧Valid hn P∧block hn P⊆bitSet w∧Disjoint (block hn P) B
 let lim:=(2:ℝ)^k*(1-p^5/2)^m
 have nn:0≤ lim:=by
   have:=pow_le_one₀ p0 p1 (n:=5)
   dsimp [lim]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
 have one (z:Host n × Host n):prob (bitMass p) (bad z)≤ lim:=by
   by_cases ne:z.1=z.2
   · simpa [prob,bad,ne] using nn
   obtain ⟨f,ok,apart⟩:=pack hn z.1 z.2 ne m room
   let C (i:Fin m):=block hn (f i)
   let low (w:Fin n ⊕ Host n→Bool):=(univ.filter (fun i => C i⊆bitSet w)).card≤ k
   have h:=block_tail univ (bitMass p) bitSet p (fun w _ => bitMass_nonneg p0 p1 w) p0 p1
     (bit_cylinders p) univ C (fun _ _ _ _ ne => apart ne) (fun i _ => block_size hn (f i)) k
   apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) (F:=low) ?_) (by
     simpa only [prob,low,lim,card_univ,Fintype.card_fin] using h)
   intro w failure
   by_contra high
   obtain ⟨_,B,bk,none⟩:=failure
   obtain ⟨i,hi,sep⟩:=miss _ C apart B (bk.trans_lt (lt_of_not_ge high))
   exact none ⟨f i,(ok i).1,(ok i).2.1,(ok i).2.2,(mem_filter.mp hi).2,sep⟩
 have uni:=union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w) univ bad lim (fun z _ => by
   apply le_trans _ (one z)
   unfold prob; apply sum_le_sum
   intro w _; by_cases e:bad z w <;> simp [e])
 simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at uni
 rw [pow_two]
 apply le_trans _ uni
 unfold prob
 apply sum_le_sum
 intro w _
 by_cases h:Robust hn (bitSet w) k
 · simp [h]; split <;> simp [bitMass_nonneg p0 p1]
 · have any:∃ z∈(univ:Finset (Host n × Host n)),bad z w:=by
     unfold Robust at h
     push Not at h
     obtain ⟨u,v,ne,B,sz,fail⟩:=h
     exact ⟨(u,v),mem_univ _,ne,B,sz,by simpa using fail⟩
   rw [if_pos h,if_pos any]
theorem connect {n:ℕ} (hn:0 < n) (s:Finset (Fin n ⊕ Host n)) (k m:ℕ) (ok:Robust hn s k)
   (size:7*m≤ k) (u v:Fin m→Host n) (ne:∀ i,u i≠v i) :
   ∃ f:Fin m→Path₃ n,(∀ i,(f i).u=u i∧(f i).v=v i∧Valid hn (f i)∧block hn (f i)⊆s ∧
     Disjoint (inner (f i)) (univ.image u∪univ.image v)) ∧
     Pairwise (fun i j => Disjoint (block hn (f i)) (block hn (f j))):=by
 classical
 let T:=univ.image u∪univ.image v
 let F:Finset (Fin n ⊕ Host n):=T.image Sum.inr
 have bound:F.card≤ 2*m:=by
   have hu:(univ.image u).card≤ m:=(card_image_le).trans_eq (by simp)
   have hv:(univ.image v).card≤ m:=(card_image_le).trans_eq (by simp)
   have t:=card_union_le (univ.image u) (univ.image v)
   have f:F.card≤ T.card:=card_image_le
   dsimp [T] at f; omega
 obtain ⟨f,works,apart⟩:=KSwit.pack (block hn) (fun _ => (∅:Finset Unit)) 5 0 m
   (fun i P => P.u=u i∧P.v=v i∧Valid hn P∧block hn P⊆s∧Disjoint (inner P) T)
   (fun i X _ xs _ => by
     obtain ⟨P,pu,pv,valid,sub,fresh⟩:=ok (u i) (v i) (ne i) (F∪X)
       (by have:=card_union_le F X; have:=i.isLt; omega)
     have sep:Disjoint (inner P) T:=by
       apply disjoint_left.mpr
       intro z hz ht
       exact disjoint_left.mp fresh (inr_mem_disjSum.mpr hz) (mem_union_left _ (mem_image_of_mem _ ht))
     exact ⟨P,⟨pu,pv,valid,sub,sep⟩,block_size hn _,by simp,fresh.mono_right subset_union_right,by simp⟩)
 exact ⟨f,fun i => (works i).1,fun _ _ h => (apart h).1⟩
end KShorC

namespace KShorPR
open Finset Filter KRese KCoup KFiniL KCyclP KShorC
theorem rate {n:ℕ} (hn:0 < n) (large:16≤ n) (p:ℝ) (p0:0≤ p) (p1:p≤ 1) (k:ℕ)
   (budget:(k:ℝ)≤ p^5*n/128) :
   prob (bitMass p) (fun w => ¬Robust hn (bitSet w) k) ≤
     (2*(n:ℝ)+1)^2*Real.exp (1-p^5*n/64):=by
 have h:=robust_tail hn p p0 p1 (n/16) k (by omega)
 apply h.trans (mul_le_mul_of_nonneg_left _ (sq_nonneg _))
 have ppos:=pow_nonneg p0 5
 have pup:=pow_le_one₀ p0 p1 (n:=5)
 have z:0≤ 1-p^5/2:=by linarith
 have zz:1-p^5/2≤ Real.exp (-(p^5/2)):=by linarith [Real.add_one_le_exp (-(p^5/2))]
 have m:(n:ℝ)≤ 16*(↑(n/16):ℝ)+15:=by exact_mod_cast (show n≤ 16*(n/16)+15 by omega)
 calc
   (2:ℝ)^k*(1-p^5/2)^(n/16)≤ (Real.exp 1)^k*(Real.exp (-(p^5/2)))^(n/16) :=
     mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _)
       (pow_le_pow_left₀ z zz _) (pow_nonneg z _) (by positivity)
   _=Real.exp ((k:ℝ)+(↑(n/16):ℝ)*(-(p^5/2))):=by
     rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
   _≤ _:=by apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left m ppos,mul_nonneg ppos (Nat.cast_nonneg (α:=ℝ) n)]
end KShorPR

namespace KPathE
open Finset KRese KCoup KFiniL KCyclP KExacR
 KShorC KShorPP KRandS KCoreL
inductive Segment | first | middle | last
def endpoints {I:Type*} {m:ℕ} (u v:Fin m→I) (i:Fin m) :
   Segment→(I ⊕ (Fin m × Bool)) × (I ⊕ (Fin m × Bool))
 | .first => (.inl (u i),.inr (i,false))
 | .middle => (.inr (i,false),.inr (i,true))
 | .last => (.inr (i,true),.inl (v i))
def Joined {I:Type*} {m:ℕ} (R:I→I→Prop) (u v:Fin m→I)
   (a b:I ⊕ (Fin m × Bool)):Prop :=
 (∃ i j,R i j∧a=.inl i∧b=.inl j) ∨
   ∃ i s,(a,b)=endpoints u v i s ∨ (b,a)=endpoints u v i s
private def internal {n} (P:Path₃ n) (b:Bool):=if b then P.y else P.x
private noncomputable def code {n} (hn:0 < n) (P:Path₃ n):Segment→Fin n
 | .first => nd n hn P.u P.x
 | .middle => nd n hn P.x P.y
 | .last => nd n hn P.y P.v
private theorem code_mem {n} (hn:0 < n) (P:Path₃ n) (s:Segment):code hn P s∈palette hn P:=by
 cases s <;> simp [code,palette]
private theorem code_inj {n} (hn:0 < n) (P:Path₃ n) (ok:Valid hn P):Function.Injective (code hn P):=by
 have h:=ok.rainbow
 simp [List.nodup_cons] at h
 intro s t eq
 cases s <;> cases t <;> simp_all [code]
theorem extend {n m:ℕ} (hn:0 < n) {I:Type*} (f:I ↪ Host n) (R:I→I→Prop)
   (old:Rainbow (nd n hn) f R) (u v:Fin m→I) (ne:∀ i,u i≠v i)
   (w:Field n) (k:ℕ) (ready:Robust hn (bitSet w) k) (budget:7*m≤ k)
   (freeV:∀ i,f i∉verts w) (freeC:∀ i j,R i j→nd n hn (f i) (f j)∉rainbowPool w) :
   ∃ g:I ⊕ (Fin m × Bool) ↪ Host n,(∀ i,g (.inl i)=f i) ∧
     (∀ z,g (.inr z)∈verts w)∧Rainbow (nd n hn) g (Joined R u v) ∧
     ∀ i s,let e:=endpoints u v i s; nd n hn (g e.1) (g e.2)∈rainbowPool w:=by
 classical
 obtain ⟨P,ok,sep⟩:=connect hn (bitSet w) k m ready budget (fun i => f (u i)) (fun i => f (v i))
   (fun i => f.injective.ne (ne i))
 let inn (z:Fin m × Bool):=internal (P z.1) z.2
 have imem (z):inn z∈KShorPP.inner (P z.1):=by
   cases z with | mk i b => cases b <;> simp [inn,KShorPP.inner,internal]
 have istay z:inn z∈verts w:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((ok z.1).2.2.2.1 (inr_mem_disjSum.mpr (imem z)))).2⟩
 have iinj:Function.Injective inn:=by
   rintro ⟨i,b⟩ ⟨j,t⟩ eq
   have same:i=j:=by
     by_contra h
     exact disjoint_left.mp (sep h) (inr_mem_disjSum.mpr (imem (i,b)))
       (inr_mem_disjSum.mpr (eq ▸ imem (j,t)))
   subst j
   have h:=(ok i).2.2.1.distinct
   simp [List.nodup_cons] at h
   cases b <;> cases t <;> simp_all [inn,internal]
 let g:I ⊕ (Fin m × Bool) ↪ Host n:=⟨Sum.elim f inn,by
   intro x y eq
   cases x with
   | inl i =>
     cases y with
     | inl j => exact congrArg Sum.inl (f.injective eq)
     | inr j => change f i=inn j at eq; exact (freeV i (eq ▸ istay j)).elim
   | inr i =>
     cases y with
     | inl j => change inn i=f j at eq; exact (freeV j (eq.symm ▸ istay i)).elim
     | inr j => exact congrArg Sum.inr (iinj eq)⟩
 let col (i:Fin m):=code hn (P i)
 have stay i s:col i s∈rainbowPool w:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((ok i).2.2.2.1 (inl_mem_disjSum.mpr (code_mem hn (P i) s)))).2⟩
 have unique {i j:Fin m} {s t:Segment} (eq:col i s=col j t):i=j∧s=t:=by
   have ij:i=j:=by
     by_contra h
     change code hn (P i) s=code hn (P j) t at eq
     exact disjoint_left.mp (sep h) (inl_mem_disjSum.mpr (code_mem hn _ s))
       (inl_mem_disjSum.mpr (eq ▸ code_mem hn (P j) t))
   subst j
   exact ⟨rfl,code_inj hn _ (ok i).2.2.1 eq⟩
 have canonical i s:let e:=endpoints u v i s; nd n hn (g e.1) (g e.2)=col i s:=by
   cases s <;> simp [g,inn,internal,endpoints,col,code,(ok i).1,(ok i).2.1]
 have colour {a b} {i s} (e:(a,b)=endpoints u v i s ∨ (b,a)=endpoints u v i s) :
     nd n hn (g a) (g b)=col i s:=by
   have h:=canonical i s
   rcases e with eq|eq <;> rw [← eq] at h
   · exact h
   · exact (nd_symm hn _ _).trans h
 refine ⟨g,fun _ => rfl,istay,?_,fun i s => by dsimp only; rw [canonical]; exact stay i s⟩
 intro a b x y ab xy eq
 rcases ab with ⟨i,i₂,old₁,rfl,rfl⟩|⟨i,s,ab⟩ <;> rcases xy with ⟨k,l,old₂,rfl,rfl⟩|⟨j,t,xy⟩
 · rcases old old₁ old₂ eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
 · exact (freeC i i₂ old₁ (by change nd n hn (g (.inl i)) (g (.inl i₂))∈_; rw [eq,colour xy]; exact stay _ _)).elim
 · exact (freeC k l old₂ (by change nd n hn (g (.inl k)) (g (.inl l))∈_; rw [← eq,colour ab]; exact stay _ _)).elim
 · obtain ⟨rfl,rfl⟩:=unique ((colour ab).symm.trans (eq.trans (colour xy)))
   rcases ab with e|e <;> rcases xy with h|h <;> obtain ⟨h₁,h₂⟩:=Prod.mk.inj (e.trans h.symm)
   exacts [.inl ⟨h₁,h₂⟩,.inr ⟨h₁,h₂⟩,.inr ⟨h₂,h₁⟩,.inl ⟨h₂,h₁⟩]
end KPathE

namespace KBareC
open Finset SimpleGraph KBareP KPathE
variable {A:Type*} [DecidableEq A] {G:SimpleGraph A} {S:Finset A} {m b:ℕ}
theorem reconnect (F:Bare G S m b) (m4:4≤ m) :
   ∃ (u v:Fin b→active F 3) (e:(↥(active F 3) ⊕ (Fin b × Bool)) ≃ S),
     (∀ i,u i≠v i)∧(∀ a,(e (.inl a)).val=a.val) ∧
     Function.Injective (fun z:Fin b × Bool => if z.2 then v z.1 else u z.1) ∧
     ∀ a b,G.Adj (e a).val (e b).val ↔ Joined (fun x y:active F 3 => G.Adj x.val y.val) u v a b:=by
 classical
 let k₀:Fin m:=⟨0,by omega⟩
 let k₁:Fin m:=⟨1,by omega⟩
 let k₂:Fin m:=⟨2,by omega⟩
 let k₃:Fin m:=⟨3,by omega⟩
 let u (i:Fin b):active F 3:=⟨F.v (i,k₀),(at_vertex ..).mpr (.inl rfl)⟩
 let v (i:Fin b):active F 3:=⟨F.v (i,k₃),(at_vertex ..).mpr (.inr le_rfl)⟩
 let pos (z:Bool):=if z then k₂ else k₁
 have pint:Function.Injective pos:=by
   intro x y eq; cases x <;> cases y <;> simp_all [pos,k₁,k₂]
 let old (x:active F 3):S:=⟨x.val,(mem_filter.mp x.property).1⟩
 let new (z:Fin b × Bool):S:=⟨F.v (z.1,pos z.2),F.mem _⟩
 let g:=Sum.elim old new
 have sep (a:active F 3) (z:Fin b × Bool):old a≠new z:=by
   intro e
   have eq:a.val=F.v (z.1,pos z.2):=congrArg Subtype.val e
   have no:=(at_vertex F 3 z.1 (pos z.2)).mp (eq ▸ a.property)
   cases k:z.2 <;> simp [pos,k₂,k₁,k] at no
 have inj:Function.Injective g:=by
   intro a b eq
   cases a with
   | inl a =>
     cases b with
     | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun x:S => x.val) eq))
     | inr b => exact (sep a b eq).elim
   | inr a =>
     cases b with
     | inl b => exact (sep b a eq.symm).elim
     | inr z =>
       have same:=F.v.injective (show F.v (a.1,pos a.2)=F.v (z.1,pos z.2) from congrArg Subtype.val eq)
       exact congrArg Sum.inr (Prod.ext (congrArg (fun z:Fin b × Fin m => z.1) same) (pint (congrArg (fun z:Fin b × Fin m => z.2) same)))
 have onto:Function.Surjective g:=by
   intro a; by_cases inside:a.val∈active F 3
   · exact ⟨.inl ⟨a.val,inside⟩,Subtype.ext rfl⟩
   · have failure:¬∀ i j,F.v (i,j)=a.val→j.val=0 ∨ 3≤ j.val :=
       fun h => inside (mem_filter.mpr ⟨a.property,h⟩)
     push Not at failure
     obtain ⟨i,j,eq,ne,lt⟩:=failure
     by_cases first:j.val=1
     · obtain rfl:j=k₁:=Fin.ext first
       exact ⟨.inr (i,false),Subtype.ext eq⟩
     · obtain rfl:j=k₂:=Fin.ext (by dsimp [k₂]; omega)
       exact ⟨.inr (i,true),Subtype.ext eq⟩
 let e:=Equiv.ofBijective g ⟨inj,onto⟩
 let R (a b:active F 3):=G.Adj a.val b.val
 have sym {a b}:Joined R u v a b→Joined R u v b a:=by
   rintro (⟨x,y,h,rfl,rfl⟩|⟨i,s,h⟩)
   · exact .inl ⟨y,x,h.symm,rfl,rfl⟩
   · exact .inr ⟨i,s,h.symm⟩
 have touch (i z a) (edge:G.Adj (e (.inr (i,z))).val (e a).val):Joined R u v (.inr (i,z)) a:=by
   cases z with
   | false =>
     obtain eq|eq:=F.only i k₀ k₁ k₂ rfl rfl _ (e a).property edge
     · obtain rfl:a=.inl (u i):=e.injective (Subtype.ext eq)
       exact .inr ⟨i,.first,.inr rfl⟩
     · obtain rfl:a=.inr (i,true):=e.injective (Subtype.ext eq)
       exact .inr ⟨i,.middle,.inl rfl⟩
   | true =>
     obtain eq|eq:=F.only i k₁ k₂ k₃ rfl rfl _ (e a).property edge
     · obtain rfl:a=.inr (i,false):=e.injective (Subtype.ext eq)
       exact .inr ⟨i,.middle,.inr rfl⟩
     · obtain rfl:a=.inl (v i):=e.injective (Subtype.ext eq)
       exact .inr ⟨i,.last,.inl rfl⟩
 have link (i s):G.Adj (e (endpoints u v i s).1).val (e (endpoints u v i s).2).val:=by
   cases s with
   | first => exact F.chain _ k₀ k₁ rfl
   | middle => exact F.chain _ k₁ k₂ rfl
   | last => exact F.chain _ k₂ k₃ rfl
 refine ⟨u,v,e,?_,fun _ => rfl,?_,fun a b => ⟨?_,?_⟩⟩
 · intro i eq
   have same:=F.v.injective (show F.v (i,k₀)=F.v (i,k₃) from congrArg Subtype.val eq)
   have impossible:=congrArg (fun x:Fin b × Fin m => x.2.val) same
   contradiction
 · rintro ⟨i,s⟩ ⟨j,t⟩ same
   have equal:=congrArg Subtype.val same
   cases s <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at equal
   all_goals
     have indices:=F.v.injective equal
     have first:=congrArg Prod.fst indices
     change i=j at first
     have second:=congrArg (fun z:Fin b × Fin m => z.2.val) indices
     dsimp [k₀,k₃] at second
     subst j
     first | rfl | omega
 · intro edge
   cases a with
   | inr a => exact touch a.1 a.2 _ edge
   | inl a =>
     cases b with
     | inl b => exact .inl ⟨a,b,edge,rfl,rfl⟩
     | inr b => exact sym (touch b.1 b.2 _ edge.symm)
 · rintro (⟨x,y,edge,rfl,rfl⟩|⟨i,s,h|h⟩)
   · exact edge
   · have h₁:=congrArg Prod.fst h; have h₂:=congrArg Prod.snd h
     change a=_ at h₁; change b=_ at h₂; rw [h₁,h₂]; exact link i s
   · have h₁:=congrArg Prod.fst h; have h₂:=congrArg Prod.snd h
     change b=_ at h₁; change a=_ at h₂; rw [h₁,h₂]; exact (link i s).symm
end KBareC

namespace KTreeS
open Finset SimpleGraph KLeafP KStarP KBareP
open KStarS KPathE
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
def AddsPaths (b:ℕ) (R S:Finset A):Prop :=
 ∃ (u v:Fin b→R) (e:(R ⊕ (Fin b × Bool)) ≃ S),
   (∀ a,(e (.inl a)).val=a.val) ∧
   Function.Injective (fun z:Fin b × Bool => if z.2 then v z.1 else u z.1) ∧
   ∀ a b,G.Adj (e a).val (e b).val ↔ Joined (fun x y:R => G.Adj x.val y.val) u v a b
private theorem pad {K R S:Finset A} {k l:ℕ}
   (chain:Restores G K k R S) (kl:k≤ l):Restores G K l R S:=by
 classical
 obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le kl
 induction t with
 | zero => simpa using chain
 | succ t ih =>
   have batch:Batch G S ∅:=by
     refine ⟨empty_subset _,⟨fun x => False.elim (Finset.notMem_empty _ x.property),?_⟩,?_,?_⟩
     · intro x; exact False.elim (Finset.notMem_empty _ x.property)
     · intro x; exact False.elim (Finset.notMem_empty _ x.property)
     · intro x; exact False.elim (Finset.notMem_empty _ x.property)
   have previous:Restores G K (k+t) R (S \ ∅):=by simpa using ih
   simpa [Nat.add_assoc] using Restores.step previous batch (disjoint_empty_right K)
private theorem forget {K R S:Finset A} {k:ℕ}
   (chain:Restores G K k R S):Restores G ∅ k R S:=by
 induction chain with
 | nil S => exact .nil S
 | step _ batch _ ih => exact .step ih batch (disjoint_empty_left _)
theorem split (tree:G.IsTree) (U:Finset A) (d:ℕ) (large:16≤ d)
   (order:4*d^2≤ Fintype.card A) (marked:Fintype.card A≤ d^3*U.card) :
   ∃ T₁ T₂ T₃ T₄:Finset A,∃ b:ℕ,
     T₁⊆T₂∧T₂⊆T₃∧T₃⊆T₄ ∧
     d*T₁.card≤ Fintype.card A∧Fintype.card A≤ d^6*(U∩T₁).card ∧
     AddsStars G d T₁ T₂∧Restores G ∅ (d^8) T₂ T₃ ∧
     d*b≤ Fintype.card A∧AddsPaths G b T₃ T₄ ∧
     Restores G ∅ (d^8) T₄ univ:=by
 classical
 let N:=Fintype.card A
 let r:A:=tree.connected.nonempty.some
 obtain ⟨K,conK,keep,covered⟩:=KMarkS.protected_subtree tree.connected r U d large order marked
 have d0:0 < d:=by omega
 have N0:0 < N:=by dsimp [N]; nlinarith
 let h:=(N-1)/d^8+1
 obtain ⟨h0,_,stop,layers⟩:=KSpliB.threshold N d N0 d0
 obtain ⟨S,k,_,retain,chain,low,budget⟩:=peel G univ K h h0
 have ks:K⊆S:=by simpa using retain
 have conU:(G.induce (↑(univ:Finset A):Set A)).Connected:=by
   rw [coe_univ]
   exact tree.connected.map (induceUnivIso G).symm.toHom (induceUnivIso G).symm.toEquiv.surjective
 have conS:=KPeelG.residual_connected chain conU
 have size:S.card≤ N:=by simpa [N] using card_le_univ S
 have parents:d^8*(centers G S K).card≤ N:=stop _ low
 have kl:k≤ d^8:=layers k (by simpa [N] using (show k*h≤ (univ:Finset A).card by omega))
 have order':2*d≤ N:=by dsimp [N]; nlinarith
 obtain ⟨b,F,valid,_,inside,small,pathCount⟩:=KSpliC.core G tree N d large order'
   S K conS size ks conK keep parents
 let T₁:=active F (d^3-1) \ cut G S K d
 let T₂:=active F (d^3-1)
 let T₃:=active F 3
 have params:=KSpliB.parameters d large
 have avoid (z):F.v z∉(∅:Finset A):=by simp
 have middle:=KBareP.layers F params.1 avoid
 have final:=forget G chain
 obtain ⟨u,v,e,_,fixed,disjoint,edges⟩:=KBareC.reconnect F params.1
 refine ⟨T₁,T₂,T₃,S,b,sdiff_subset,?_,?_,small,?_,?_,pad G middle params.2.1,
   pathCount,⟨u,v,e,fixed,disjoint,edges⟩,pad G final kl⟩
 · intro x hx
   refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
   intro i j eq
   rcases (mem_filter.mp hx).2 i j eq with zero|high
   · exact .inl zero
   · exact .inr (by omega)
 · exact filter_subset ..
 · exact covered.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left inside)))
 · exact KStarS.pruned G S K d (d^3) b (d^3-1) F
     (fun z => (valid z).1) (fun z hv => (valid z).2 (mem_union_right K hv))
end KTreeS

namespace KInduE
open Finset SimpleGraph KLeafP KCoreL KPerfM
open KCyclP KExacR KFiniL KRandS
theorem transport {I J V C:Type*} (e:I ≃ J) (f:I ↪ V)
   (colour:V→V→C) (R:I→I→Prop) (S:J→J→Prop)
   (adj:∀ a b,S (e a) (e b) ↔ R a b) (old:Rainbow colour f R) :
   Rainbow colour (e.symm.toEmbedding.trans f) S:=by
 intro u v x y uv xy same
 have first:R (e.symm u) (e.symm v):=(adj _ _).mp (by simpa using uv)
 have second:R (e.symm x) (e.symm y):=(adj _ _).mp (by simpa using xy)
 rcases old first second same with ⟨a,b⟩|⟨a,b⟩
 · exact .inl ⟨e.symm.injective a,e.symm.injective b⟩
 · exact .inr ⟨e.symm.injective a,e.symm.injective b⟩
theorem matching {A:Type*} [DecidableEq A] (G:SimpleGraph A) (S Q:Finset A)
   (batch:Batch G S Q) {n:ℕ} (hn:0 < n)
   (f:(S \ Q:Finset A) ↪ Host n)
   (V₀ V:Finset (Host n)) (C₀ D:Finset (Fin n))
   (old:Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
   (pos:∀ a,f a∈V₀) (palette:∀ a b,G.Adj a.val b.val→nd n hn (f a) (f b)∈C₀)
   (freshV:Disjoint V₀ V) (freshC:Disjoint C₀ D) (ready:Perfect hn V D Q.card) :
   ∃ g:S ↪ Host n,
     (∀ a:(S \ Q:Finset A),∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a) ∧
     Rainbow (nd n hn) g (fun a b => G.Adj a.val b.val) ∧
     (∀ a,g a∈V₀∪V) ∧
     ∀ a b,G.Adj a.val b.val→nd n hn (g a) (g b)∈C₀∪D:=by
 classical
 obtain ⟨parent,e,left,right,adj⟩:=KPeelG.attached batch
 let anchor:=parent.trans f
 have clean:Disjoint (univ.image f) V:=by
   apply Finset.disjoint_left.mpr
   intro x hx xv
   obtain ⟨a,_,rfl⟩:=mem_image.mp hx
   exact Finset.disjoint_left.mp freshV (pos a) xv
 have anchor_clean:Disjoint (univ.image anchor) V:=by
   apply clean.mono_left
   intro x hx
   obtain ⟨a,_,rfl⟩:=mem_image.mp hx
   exact mem_image_of_mem _ (mem_univ (parent a))
 obtain ⟨M,C,cd,covers⟩:=ready (univ.image anchor) anchor_clean
   (by simp [anchor,card_image_of_injective _ anchor.injective])
 obtain ⟨h,base,rain,loc,col⟩:=extend_with_resources (nd n hn) (nd_symm hn) f parent
   (fun a b => G.Adj a.val b.val) old V C clean
   (fun a b edge hc => Finset.disjoint_left.mp freshC (palette a b edge) (cd hc)) covers
 let g:=e.symm.toEmbedding.trans h
 have mapped (z):g (e z)=h z:=by simp [g]
 have transferred:Rainbow (nd n hn) g (fun a b:S => G.Adj a.val b.val) :=
   transport e h (nd n hn) (Attached (fun a b => G.Adj a.val b.val) parent)
     (fun a b:S => G.Adj a.val b.val) adj rain
 refine ⟨g,?_,transferred,?_,?_⟩
 · intro a ha
   have same:e (.inl a)=⟨a.val,ha⟩:=Subtype.ext (left a)
   rw [← same,mapped,base]
 · intro a
   obtain ⟨z,rfl⟩:=e.surjective a
   rw [mapped]
   cases z with
   | inl a => rw [base]; exact mem_union_left _ (pos a)
   | inr x => exact mem_union_right _ (loc x)
 · intro a b edge
   obtain ⟨x,rfl⟩:=e.surjective a
   obtain ⟨y,rfl⟩:=e.surjective b
   rw [mapped,mapped]
   cases (adj x y).mp edge with
   | core link => rw [base,base]; exact mem_union_left _ (palette _ _ link)
   | leaf z => exact mem_union_right _ (cd (col z))
   | reverse z => rw [nd_symm hn]; exact mem_union_right _ (cd (col z))
theorem paths {A:Type*} [DecidableEq A] (G:SimpleGraph A) (R S:Finset A)
   {b n:ℕ} (step:KTreeS.AddsPaths G b R S) (hn:0 < n)
   (f:R ↪ Host n) (V₀:Finset (Host n)) (C₀:Finset (Fin n))
   (old:Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
   (pos:∀ a,f a∈V₀) (palette:∀ a b,G.Adj a.val b.val→nd n hn (f a) (f b)∈C₀)
   (w:KExacR.Field n) (k:ℕ)
   (ready:KShorC.Robust hn (KRese.bitSet w) k) (budget:7*b≤ k)
   (freshV:Disjoint V₀ (KExacR.verts w))
   (freshC:Disjoint C₀ (KCoup.rainbowPool w)) :
   ∃ g:S ↪ Host n,
     (∀ a:R,∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a) ∧
     Rainbow (nd n hn) g (fun a b => G.Adj a.val b.val) ∧
     (∀ a,g a∈V₀∪KExacR.verts w) ∧
     ∀ a b,G.Adj a.val b.val→nd n hn (g a) (g b)∈C₀∪KCoup.rainbowPool w:=by
 classical
 obtain ⟨u,v,e,fixed,disjoint,adj⟩:=step
 have ne (i):u i≠v i:=by
   intro same
   have eq:=@disjoint (i,false) (i,true) (by simpa using same)
   have impossible:=congrArg Prod.snd eq
   contradiction
 obtain ⟨h,base,loc,rain,col⟩:=KPathE.extend hn f _ old u v ne w k ready budget
   (fun a => Finset.disjoint_left.mp freshV (pos a))
   (fun a b edge => Finset.disjoint_left.mp freshC (palette a b edge))
 let g:=e.symm.toEmbedding.trans h
 have mapped (z):g (e z)=h z:=by simp [g]
 have transferred:Rainbow (nd n hn) g (fun a b:S => G.Adj a.val b.val) :=
   transport e h (nd n hn) (KPathE.Joined (fun a b => G.Adj a.val b.val) u v)
     (fun a b:S => G.Adj a.val b.val) adj rain
 refine ⟨g,?_,transferred,?_,?_⟩
 · intro a ha
   have same:e (.inl a)=⟨a.val,ha⟩:=Subtype.ext (fixed a)
   rw [← same,mapped,base]
 · intro a
   obtain ⟨z,rfl⟩:=e.surjective a
   rw [mapped]
   cases z with
   | inl a => rw [base]; exact mem_union_left _ (pos a)
   | inr x => exact mem_union_right _ (loc x)
 · intro a b edge
   obtain ⟨x,rfl⟩:=e.surjective a
   obtain ⟨y,rfl⟩:=e.surjective b
   rw [mapped,mapped]
   rcases (adj x y).mp edge with ⟨a,b,link,rfl,rfl⟩|⟨i,s,eq|eq⟩
   · rw [base,base]; exact mem_union_left _ (palette _ _ link)
   · have first:=congrArg Prod.fst eq
     have second:=congrArg Prod.snd eq
     change x=_ at first; change y=_ at second
     rw [first,second]
     exact mem_union_right _ (col i s)
   · have first:=congrArg Prod.fst eq
     have second:=congrArg Prod.snd eq
     change y=_ at first; change x=_ at second
     rw [first,second,nd_symm hn]
     exact mem_union_right _ (col i s)
end KInduE

namespace KProdC
open Finset KCoup KFiniL KRese
variable {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem pull (p:ℝ) (f:A ↪ B) (keep:Bool) :
   HasLaw (bitMass p) (fun (w:B→Bool) a => w (f a) == keep) (fun _ => if keep then p else 1-p):=by
 classical
 let val (b:Bool):=if b then p else 1-p
 let Y (w:B→Bool) (a:A):=w (f a) == keep
 have atom (y:A→Bool):(∑ w:B→Bool,if Y w=y then bitMass p w else 0) =
     weight (fun _ => if keep then p else 1-p) y:=by
   let fac (i:B) (b:Bool):=if ∀ a,f a=i→(b == keep)=y a then val b else 0
   have atBit (a:A) (b:Bool):fac (f a) b=if (b == keep)=y a then val b else 0:=by
     simp [fac,f.injective.eq_iff]
   have atIndex (a:A):(∑ b:Bool,fac (f a) b)=if y a then (if keep then p else 1-p) else 1-(if keep then p else 1-p):=by
     simp_rw [atBit]; cases keep <;> cases eq:y a <;> simp [val]
   have off (i:B) (out:i∉univ.map f):(∑ b:Bool,fac i b)=1:=by
     have miss (a:A):f a≠i:=fun eq => out (mem_map.mpr ⟨a,mem_univ _,eq⟩)
     simp [fac,miss,val]
   have fact (w:B→Bool):(if Y w=y then bitMass p w else 0)=∏ i,fac i (w i):=by
     by_cases e:Y w=y
     · rw [if_pos e]
       apply prod_congr rfl; intro i _
       have yes:∀ a,f a=i→(w i == keep)=y a:=by rintro a rfl; exact congrFun e a
       change val (w i)=(if _ then val (w i) else 0)
       rw [if_pos yes]
     · obtain ⟨a,ne⟩:=Function.ne_iff.mp e
       rw [if_neg e]; apply Eq.symm; apply prod_eq_zero (mem_univ (f a))
       rw [atBit,if_neg ne]
   simp_rw [fact]
   rw [← Fintype.prod_sum,← prod_subset (subset_univ (univ.map f)) (fun i _ hi => off i hi),prod_map]
   unfold weight
   apply prod_congr rfl; intro a _; exact atIndex a
 intro E
 unfold prob mass
 simp_rw [← atom]
 rw [show (∑ y:A→Bool,if E y then ∑ w:B→Bool,if Y w=y then bitMass p w else 0 else 0) =
     ∑ y:A→Bool,∑ w:B→Bool,if E y∧Y w=y then bitMass p w else 0 by
   apply sum_congr rfl; intro y _; by_cases h:E y <;> simp [h],sum_comm]
 apply sum_congr rfl; intro w _
 rw [sum_eq_single (Y w)]
 · simp [Y]
 · intro y _ ne; simp [Ne.symm ne]
 · simp
end KProdC

namespace KAlteT
open Finset
variable {A E V K:Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
 [DecidableEq V] [DecidableEq K]
structure System (A E V K:Type*) where
 target:A ↪ V
 colour:A ↪ K
 oldTarget:E ↪ V
 oldColour:E ↪ K
variable (S:System A E V K)
structure Trail (a:A) (U:Finset A) (D:Finset E):Prop where
 fresh:a∉U
 equal:U.card=D.card
 paired:U.image S.target=D.image S.oldTarget
 freed:∀ b∈insert a U,∀ e,S.colour b=S.oldColour e→e∈D
noncomputable def Reach (k:ℕ):Finset A:=by
 classical exact univ.filter (fun a => ∃ U D,Trail S a U D∧U.card < k)
structure Augment (U:Finset A) (D:Finset E) (k:ℕ):Prop where
 gain:U.card=D.card+1
 short:U.card≤ k
 targets:∀ a∈U,∀ e,S.target a=S.oldTarget e→e∈D
 colours:∀ a∈U,∀ e,S.colour a=S.oldColour e→e∈D
omit [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq K] in
private theorem removed {a U D} (t:Trail S a U D) {e} (same:S.target a=S.oldTarget e):e∉D:=by
 intro h
 obtain ⟨b,bu,eq⟩:=mem_image.mp (t.paired.symm ▸ mem_image_of_mem S.oldTarget h:S.oldTarget e∈U.image S.target)
 exact t.fresh (S.target.injective (eq.trans same.symm) ▸ bu)
omit [Fintype A] [Fintype E] [DecidableEq K] in
private theorem move {a U D} (t:Trail S a U D) {e b} (same:S.target a=S.oldTarget e)
   (next:S.colour b=S.oldColour e):Trail S b (insert a U) (insert e D):=by
 have fresh:=removed S t same
 refine ⟨fun h => fresh (t.freed b h e next),?_,?_,?_⟩
 · rw [card_insert_of_notMem t.fresh,card_insert_of_notMem fresh,t.equal]
 · simp [image_insert,t.paired,same]
 · intro x hx y eq
   rcases mem_insert.mp hx with rfl|mem
   · exact S.oldColour.injective (next.symm.trans eq) ▸ mem_insert_self e D
   · exact mem_insert_of_mem (t.freed _ mem _ eq)
omit [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq K] in
private theorem finish {a U D k} (t:Trail S a U D) (len:U.card < k)
   (free:∀ e,S.target a≠S.oldTarget e):Augment S (insert a U) D k:=by
 refine ⟨by rw [card_insert_of_notMem t.fresh,t.equal],by rw [card_insert_of_notMem t.fresh]; omega,?_,t.freed⟩
 intro b h e eq
 rcases mem_insert.mp h with rfl|mem
 · exact (free e eq).elim
 · obtain ⟨z,zd,same⟩:=mem_image.mp (t.paired ▸ mem_image_of_mem S.target mem:S.target b∈D.image S.oldTarget)
   exact S.oldTarget.injective (same.trans eq) ▸ zd
theorem expand (k:ℕ) (no:¬∃ U D,Augment S U D k) :
   Fintype.card A+(Reach S k).card≤ Fintype.card E+(Reach S (k+1)).card:=by
 classical
 let R:=Reach S k
 let B:=univ.filter (fun e => S.oldTarget e∈R.image S.target)
 have reach (a) (h:a∈R):∃ U D,Trail S a U D∧U.card < k:=(mem_filter.mp h).2
 have blocker (a) (h:a∈R):∃ e,S.target a=S.oldTarget e:=by
   by_contra! bad
   obtain ⟨U,D,t,len⟩:=reach a h
   exact no ⟨_,_,finish S t len bad⟩
 have paired:B.image S.oldTarget=R.image S.target:=by
   apply Subset.antisymm
   · intro v h; obtain ⟨e,eb,rfl⟩:=mem_image.mp h; exact (mem_filter.mp eb).2
   · intro v h; obtain ⟨a,ar,rfl⟩:=mem_image.mp h; obtain ⟨e,eq⟩:=blocker a ar
     exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq ▸ mem_image_of_mem S.target ar⟩,eq.symm⟩
 have count:B.card=R.card:=by simpa [card_image_of_injective _ S.oldTarget.injective,card_image_of_injective _ S.target.injective] using congrArg card paired
 let O:=(univ:Finset E) \ B
 have blocked:(univ \ Reach S (k+1)).image S.colour⊆O.image S.oldColour:=by
   intro x hx
   obtain ⟨b,hb,rfl⟩:=mem_image.mp hx
   have nr:=(mem_sdiff.mp hb).2
   by_cases h:∃ e,S.colour b=S.oldColour e
   · obtain ⟨e,eq⟩:=h
     have eb:e∉B:=by
       intro inside
       obtain ⟨a,ar,same⟩:=mem_image.mp (mem_filter.mp inside).2
       obtain ⟨U,D,t,len⟩:=reach a ar
       apply nr
       exact mem_filter.mpr ⟨mem_univ _,_,_,move S t same eq,by rw [card_insert_of_notMem t.fresh]; omega⟩
     exact mem_image.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,eb⟩,eq.symm⟩
   · apply (nr _).elim
     refine mem_filter.mpr ⟨mem_univ _,∅,∅,⟨by simp,by simp,by simp,?_⟩,by simp⟩
     intro a ha e eq; simp only [insert_empty_eq,mem_singleton] at ha; subst a; exact (h ⟨e,eq⟩).elim
 have left:=card_le_card blocked
 simp only [card_image_of_injective _ S.colour.injective,card_image_of_injective _ S.oldColour.injective,
   O,card_sdiff_of_subset (subset_univ _),card_univ] at left
 have r1:=card_le_univ (Reach S (k+1))
 have r2:=card_le_univ B
 change Fintype.card A+R.card≤ _
 omega
theorem short_augmentation (d m:ℕ) (gap:Fintype.card E+d≤ Fintype.card A)
   (length:Fintype.card A < m*d):∃ U D,Augment S U D m:=by
 by_contra no
 have sizes (j) (jm:j≤ m):j*d≤ (Reach S j).card:=by
   induction j with
   | zero => simp
   | succ j ih =>
     have up:=expand S j (fun ⟨U,D,h⟩ => no ⟨U,D,{h with short:=h.short.trans (by omega)}⟩)
     have earlier:=ih (by omega)
     rw [Nat.succ_mul]
     omega
 exact (Nat.not_lt_of_ge ((sizes m le_rfl).trans (card_le_univ _))) length
end KAlteT

namespace KStarPa
open Finset KAlteT
variable {J K V:Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] [DecidableEq V]
def Packed (row:J→K ↪ V) (avail:J→Finset K) (M:Finset (J × K)):Prop :=
 (∀ x∈M,x.2∈avail x.1)∧Set.InjOn (fun x:J × K => row x.1 x.2) M∧Set.InjOn (fun x:J × K => x.2) M
def count (M:Finset (J × K)) (j:J):=(M.filter (fun x => x.1=j)).card
omit [Fintype J] [Fintype K] in
private theorem join_inj {B:Type*} (f:J × K→B) (M N:Finset (J × K))
   (h:Set.InjOn f M) (k:Set.InjOn f N) (apart:∀ x∈M,∀ y∈N,f x≠f y) :
   Set.InjOn f (M∪N:Finset _):=by
 intro a ha b hb eq
 rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
 · exact h ha hb eq
 · exact (apart _ ha _ hb eq).elim
 · exact (apart _ hb _ ha eq.symm).elim
 · exact k ha hb eq
omit [Fintype J] [Fintype K] in
private theorem improve (row:J→K ↪ V) (avail:J→Finset K) (M:Finset (J × K))
   (ok:Packed row avail M) (j:J) (d m:ℕ) (gap:M.card+d≤ (avail j).card)
   (length:(avail j).card < m*d) :
   ∃ N,Packed row avail N∧M.card < N.card∧count N j≤ count M j+m∧∀ i≠j,count N i≤ count M i:=by
 classical
 let S:System (avail j) M V K :=
   ⟨⟨fun a => row j a.val,fun _ _ e => Subtype.ext ((row j).injective e)⟩,⟨Subtype.val,Subtype.val_injective⟩,
     ⟨fun e => row e.val.1 e.val.2,fun a b h => Subtype.ext (ok.2.1 a.property b.property h)⟩,
     ⟨fun e => e.val.2,fun a b h => Subtype.ext (ok.2.2 a.property b.property h)⟩⟩
 obtain ⟨U,D,h⟩:=short_augmentation S d m (by simpa using gap) (by simpa using length)
 let keep:=((univ:Finset M) \ D).image Subtype.val
 let add (a:avail j):J × K:=(j,a.val)
 let extra:=U.image add
 have subset:keep⊆M:=by intro x hx; obtain ⟨e,_,rfl⟩:=mem_image.mp hx; exact e.property
 have inj:Function.Injective add:=fun a b e => Subtype.ext (congrArg Prod.snd e)
 have eq (x) (hx:x∈extra):x.1=j:=by obtain ⟨a,_,rfl⟩:=mem_image.mp hx; rfl
 have diffV (x) (hx:x∈keep) (y) (hy:y∈extra):row x.1 x.2≠row y.1 y.2:=by
   obtain ⟨e,he,rfl⟩:=mem_image.mp hx; obtain ⟨a,ha,rfl⟩:=mem_image.mp hy
   exact fun b => (mem_sdiff.mp he).2 (h.targets a ha e b.symm)
 have diffC (x) (hx:x∈keep) (y) (hy:y∈extra):x.2≠y.2:=by
   obtain ⟨e,he,rfl⟩:=mem_image.mp hx; obtain ⟨a,ha,rfl⟩:=mem_image.mp hy
   exact fun b => (mem_sdiff.mp he).2 (h.colours a ha e b.symm)
 have separated:Disjoint keep extra:=disjoint_left.mpr (fun _ hx hy => diffC _ hx _ hy rfl)
 have countNew:extra.card=U.card:=card_image_of_injective _ inj
 have countOld:keep.card=M.card-D.card:=by
   rw [show keep.card=(univ \ D).card from card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ D)]
   simp
 refine ⟨keep∪extra,⟨?_,join_inj _ _ _ (ok.2.1.mono subset) ?_ diffV,
   join_inj _ _ _ (ok.2.2.mono subset) ?_ diffC⟩,?_,?_,?_⟩
 · intro x hx; rcases mem_union.mp hx with old|new
   · exact ok.1 _ (subset old)
   · obtain ⟨a,_,rfl⟩:=mem_image.mp new; exact a.property
 · intro x hx y hy same; obtain ⟨a,_,rfl⟩:=mem_image.mp hx; obtain ⟨b,_,rfl⟩:=mem_image.mp hy
   exact congrArg add (Subtype.ext ((row j).injective same))
 · intro x hx y hy same; obtain ⟨a,_,rfl⟩:=mem_image.mp hx; obtain ⟨b,_,rfl⟩:=mem_image.mp hy
   exact congrArg add (Subtype.ext same)
 · rw [card_union_of_disjoint separated,countNew,countOld]
   have upper:D.card≤ M.card:=by simpa using card_le_univ D
   have gain:=h.gain
   omega
 · unfold count
   rw [filter_union]
   apply (card_union_le ..).trans (Nat.add_le_add (card_le_card (filter_subset_filter _ subset)) _)
   exact (card_le_card (filter_subset _ _)).trans (countNew ▸ h.short)
 · intro i ne; apply card_le_card
   intro x hx; obtain ⟨mem,roweq⟩:=mem_filter.mp hx
   rcases mem_union.mp mem with old|new
   · exact mem_filter.mpr ⟨subset old,roweq⟩
   · exact (ne (roweq.symm.trans (eq x new))).elim
theorem pack (row:J→K ↪ V) (avail:J→Finset K) (demand:J→ℕ) (d m:ℕ)
   (gap:∀ j,(∑ i,(demand i+m))+d≤ (avail j).card)
   (length:∀ j,(avail j).card < m*d) :
   ∃ M,Packed row avail M∧∀ j,demand j≤ count M j:=by
 classical
 let ok (M:Finset (J × K)):=Packed row avail M∧∀ i,count M i≤ demand i+m
 let candidates:=univ.filter ok
 have empty:∅∈candidates:=by apply mem_filter.mpr; exact ⟨mem_univ _,by simp [ok,Packed,count]⟩
 obtain ⟨M,hm,maximal⟩:=exists_max_image candidates card ⟨_,empty⟩
 obtain ⟨proper,cap⟩:=(mem_filter.mp hm).2
 have size:M.card≤ ∑ i,(demand i+m) :=
   (card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (s:=M) (fun _ _ => mem_univ _)).le.trans
     (sum_le_sum (fun i _ => cap i))
 refine ⟨M,proper,fun j => ?_⟩
 by_contra! low
 obtain ⟨N,good,bigger,gain,rest⟩:=improve row avail M proper j d m ((Nat.add_le_add_right size d).trans (gap j)) (length j)
 apply (Nat.not_lt_of_ge (maximal N (mem_filter.mpr ⟨mem_univ _,good,?_⟩))) bigger
 intro i; by_cases eq:i=j
 · subst i; omega
 · exact (rest i eq).trans (cap i)
end KStarPa

namespace KCyclSF
open Finset KStarPa KLeaf KRandS KCyclP
variable {n:ℕ} {J:Type*} [Fintype J]
def row (v:Host n):Fin n ↪ Host n:=⟨fun c => v+step c,fun a b eq =>
 Fin.ext (Nat.add_right_cancel (congrArg Fin.val (add_left_cancel eq:step a=step b)))⟩
theorem actual (hn:0 < n) (v:Host n) (c:Fin n):nd n hn v (row v c)=c:=by
 have nz:step c≠0:=by intro h; have:=congrArg Fin.val h; simp [step] at this
 exact (nd_eq_iff hn (show v≠v+step c by simpa using nz) c).mpr (mem_insert_self _ _)
private theorem row_size (v:Host n) (V:Finset (Host n)) (C:Finset (Fin n)) :
   n≤ (C.filter (fun d => row v d∈V)).card+((univ:Finset (Host n)) \ V).card+((univ:Finset (Fin n)) \ C).card:=by
 classical
 let miss:=C.filter (fun d => row v d∉V)
 have low:miss.image (row v)⊆univ \ V:=by
   intro x h; obtain ⟨d,hd,rfl⟩:=mem_image.mp h; exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩
 have bound:=card_le_card low
 rw [card_image_of_injective _ (row v).injective] at bound
 have part:=card_filter_add_card_filter_not (s:=C) (fun d => row v d∈V)
 have full:=card_sdiff_of_subset (show C⊆univ from subset_univ C)
 simp only [card_univ,Fintype.card_fin] at full
 dsimp [miss] at bound
 have cn:C.card≤ n:=by simpa using card_le_univ C
 omega
theorem finite (hn:0 < n) (center:J→Host n) (V:Finset (Host n)) (C:Finset (Fin n))
   (deg:J→ℕ) (d m:ℕ)
   (budget:(∑ j,(deg j+m))+d+((univ:Finset (Host n)) \ V).card+((univ:Finset (Fin n)) \ C).card≤ n)
   (len:n < m*d) :
   ∃ leaf:(Σ j,Fin (deg j)) ↪ Host n,(∀ a,leaf a∈V) ∧
     (∀ a,nd n hn (center a.1) (leaf a)∈C)∧Function.Injective (fun a => nd n hn (center a.1) (leaf a)):=by
 classical
 let avail j:=C.filter (fun c => row (center j) c∈V)
 obtain ⟨M,good,enough⟩:=pack (fun j => row (center j)) avail deg d m (fun j => by
   have:=row_size (center j) V C; dsimp [avail]; omega) (fun j => by
   exact lt_of_le_of_lt (by simpa using card_le_univ (avail j)) len)
 let fiber j:=M.filter (fun e => e.1=j)
 have ex (j):Nonempty (Fin (deg j) ↪ fiber j):=Function.Embedding.nonempty_of_card_le
   (by rw [Fintype.card_fin,Fintype.card_coe]; exact enough j)
 let f (j):=Classical.choice (ex j)
 let tag (a:Σ j,Fin (deg j)):J × Fin n:=(f a.1 a.2).val
 have mem (a):tag a∈M:=(mem_filter.mp (f a.1 a.2).property).1
 have fst (a):(tag a).1=a.1:=(mem_filter.mp (f a.1 a.2).property).2
 have inj:Function.Injective tag:=by
   rintro ⟨j,a⟩ ⟨k,b⟩ eq
   have same:j=k:=((fst ⟨j,a⟩).symm.trans (congrArg Prod.fst eq)).trans (fst ⟨k,b⟩)
   subst k
   exact congrArg (Sigma.mk j) ((f j).injective (Subtype.ext eq))
 let loc (a:Σ j,Fin (deg j)):=row (center (tag a).1) (tag a).2
 have co (a):nd n hn (center a.1) (loc a)=(tag a).2:=by
   dsimp [loc]; rw [fst]; exact actual hn _ _
 refine ⟨⟨loc,fun a b eq => inj (good.2.1 (mem a) (mem b) eq)⟩,
   fun a => (mem_filter.mp (good.1 _ (mem a))).2,?_,?_⟩
 · intro a; change nd n hn (center a.1) (loc a)∈C; rw [co]; exact (mem_filter.mp (good.1 _ (mem a))).1
 · intro a b eq; change nd n hn (center a.1) (loc a)=nd n hn (center b.1) (loc b) at eq
   rw [co,co] at eq; exact inj (good.2.2 (mem a) (mem b) eq)
end KCyclSF

namespace KStarT
open Finset KFiniL KCoup KRese KCyclP KRandS
variable {A K V:Type*}
private noncomputable def coord (col:A ↪ K) (leaf:A ↪ V) (k:K):K ⊕ V:=by
 classical exact if h:∃ a,col a=k then .inr (leaf h.choose) else .inl k
private theorem at_col (col:A ↪ K) (leaf:A ↪ V) (a:A):coord col leaf (col a)=.inr (leaf a):=by
 classical
 have h:∃ b,col b=col a:=⟨a,rfl⟩
 simp only [coord,dif_pos h,col.injective h.choose_spec]
private noncomputable def coordinates (col:A ↪ K) (leaf:A ↪ V):K ↪ K ⊕ V:=by
 classical
 refine ⟨coord col leaf,fun i j eq => ?_⟩
 by_cases a:∃ x,col x=i <;> by_cases b:∃ x,col x=j
 · rw [← a.choose_spec,← b.choose_spec,at_col,at_col] at eq
   exact (a.choose_spec.symm.trans (congrArg col (leaf.injective (Sum.inr.inj eq)))).trans b.choose_spec
 · simp [coord,a,b] at eq
 · simp [coord,a,b] at eq
 · simpa [coord,a,b] using eq
variable {n:ℕ} {J:Type*} [Fintype J]
def Fits (hn:0 < n) (center:J→Host n) (deg:J→ℕ) (V:Finset (Host n)) (C:Finset (Fin n)):Prop :=
 ∃ leaf:(Σ j,Fin (deg j)) ↪ Host n,(∀ a,leaf a∈V) ∧
   (∀ a,nd n hn (center a.1) (leaf a)∈C)∧Function.Injective (fun a => nd n hn (center a.1) (leaf a))
set_option maxHeartbeats 700000 in
theorem thin (hn:0 < n) (center:J→Host n) (k deg:J→ℕ) (V:Finset (Host n)) (C:Finset (Fin n))
   (big:Fits hn center k V C) (r t:ℝ) (r0:0≤ r) (r1:r≤ 1) (t0:0≤ t) (t1:t≤ 1)
   (D:ℕ) (low:∀ j,D≤ k j) (room:∀ j,(deg j:ℝ)≤ (1-r-2*t)*k j) :
   ∃ (U:(Fin n ⊕ Host n→Bool)→Host n→Bool) (B:(Fin n ⊕ Host n→Bool)→Fin n→Bool),
     HasLaw (bitMass r) U (fun _ => r)∧HasLaw (bitMass r) B (fun _ => r) ∧
     prob (bitMass r) (fun w => ¬Fits hn center deg (V \ bitSet (U w)) (C \ bitSet (B w))) ≤
       Fintype.card J*Real.exp (-t^2*D):=by
 classical
 obtain ⟨leaf,place,pal,inj⟩:=big
 let col:(Σ j,Fin (k j)) ↪ Fin n:=⟨_,inj⟩
 let z:=coordinates col leaf
 let U (w:Fin n ⊕ Host n→Bool) (v:Host n):=w (.inr v)
 let B (w:Fin n ⊕ Host n→Bool) (c:Fin n):=w (z c)
 have same (w a):B w (col a)=U w (leaf a):=congrArg w (at_col col leaf a)
 let h (j:J):Fin (k j) ↪ Fin n ⊕ Host n :=
   ⟨fun i => .inr (leaf ⟨j,i⟩),fun _ _ eq => by simpa using leaf.injective (Sum.inr.inj eq)⟩
 let drop (j:J) (w:Fin n ⊕ Host n→Bool):=bitSet (fun i => w (h j i))
 let bad j w:=(r+2*t)*k j < ((drop j w).card:ℝ)
 have one (j:J):prob (bitMass r) (bad j)≤ Real.exp (-t^2*D):=by
   have yl:=KProdC.pull r (h j) true
   have transfer:=yl (fun w => (r+2*t)*k j < ((bitSet w).card:ℝ))
   change prob (bitMass r) (bad j)≤ _
   have eq:prob (bitMass r) (bad j)=prob (bitMass r) (fun w:Fin (k j)→Bool => (r+2*t)*k j < ((bitSet w).card:ℝ)):=by
     simpa [bad,drop,mass,prob,weight,bitMass] using transfer
   rw [eq]
   apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (low j)) (neg_nonpos.mpr (sq_nonneg t))))
   simpa using palette_tail (A:=Fin (k j)) (bitMass r) (bitMass_nonneg r0 r1) bitSet r t r0 r1 t0 t1 (bit_cylinders r)
 have union:=union_bound univ (bitMass r) (fun w _ => bitMass_nonneg r0 r1 w) univ bad _
   (fun j _ => one j)
 refine ⟨U,B,by simpa [U] using KProdC.pull r (Function.Embedding.inr:Host n ↪ Fin n ⊕ Host n) true,
   by simpa [B] using KProdC.pull r z true,?_⟩
 apply le_trans _ (show prob (bitMass r) (fun w => ∃ j,bad j w)≤ _ by
   apply le_trans _ (by simpa only [card_univ] using union)
   unfold prob; apply sum_le_sum; intro w _; by_cases yes:∃ j,bad j w <;> simp [yes])
 apply prob_mono _ (bitMass_nonneg r0 r1)
 intro w fail
 by_contra! all
 apply fail
 let live j:=(univ:Finset (Fin (k j))) \ drop j w
 have size (j):deg j≤ (live j).card:=by
   have cap:=not_lt.mp (all j)
   have total:(live j).card+(drop j w).card=k j:=by
     simpa [live] using card_sdiff_add_card_eq_card (subset_univ (drop j w))
   have realTotal:((live j).card:ℝ)+(drop j w).card=k j:=by exact_mod_cast total
   exact_mod_cast (show (deg j:ℝ)≤ (live j).card by linarith [room j])
 let f (j):Fin (deg j) ↪ live j:=Classical.choice (Function.Embedding.nonempty_of_card_le (by
   rw [Fintype.card_fin,Fintype.card_coe]; exact size j))
 let sel:(Σ j,Fin (deg j)) ↪ (Σ j,Fin (k j)) :=
   ⟨fun a => ⟨a.1,(f a.1 a.2).val⟩,by
     rintro ⟨i,a⟩ ⟨j,b⟩ eq; obtain rfl:i=j:=congrArg Sigma.fst eq
     exact congrArg (Sigma.mk i) ((f i).injective (Subtype.ext (by simpa using eq)))⟩
 have free (a):U w (leaf (sel a))=false:=by
   have no:=(mem_sdiff.mp (f a.1 a.2).property).2
   change w (.inr (leaf ⟨a.1,(f a.1 a.2).val⟩))=false
   have eq (j) (i:Fin (k j)):h j i=.inr (leaf ⟨j,i⟩):=rfl
   simpa only [drop,bitSet,mem_filter,mem_univ,true_and,Bool.not_eq_true,eq] using no
 refine ⟨sel.trans leaf,fun a => mem_sdiff.mpr ⟨place _,by simpa [bitSet] using free a⟩,?_,fun _ _ e => sel.injective (inj e)⟩
 intro a
 change col (sel a)∈C \ bitSet (B w)
 exact mem_sdiff.mpr ⟨pal _,by simp [bitSet,same,free]⟩
end KStarT

namespace KInduET
open Finset Filter KRese KBounD KFiniL KRandS KCyclP
private noncomputable def tally {m:ℕ} (E:Finset (Fin m × Fin m)) (w:Fin m→Bool):ℝ :=
 ∑ e∈E,if w e.1=true∧w e.2=true then 1 else 0
private theorem mean_tally {m:ℕ} (p:ℝ) (E:Finset (Fin m × Fin m)) (loop:∀ e∈E,e.1≠e.2) :
   mean p (tally E)=p^2*E.card:=by
 classical
 unfold mean tally
 simp_rw [mul_sum]
 rw [sum_comm]
 calc
   _=∑ _∈E,p^2:=by
     apply sum_congr rfl
     intro e he
     have eq:=bit_cylinders (A:=Fin m) p {e.1,e.2}
     simp only [insert_subset_iff,singleton_subset_iff,bitSet,mem_filter,mem_univ,true_and,
       card_insert_of_notMem (by simpa using loop e he:e.1∉({e.2}:Finset _)),card_singleton] at eq
     simpa [mul_ite] using eq
   _=_:=by simp [mul_comm]
private theorem bounded_tally {m:ℕ} (E:Finset (Fin m × Fin m))
   (load:∀ i,(E.filter (fun e => e.1=i ∨ e.2=i)).card≤ 4):Bounded (tally E) 4:=by
 classical
 intro i w v agree
 unfold tally
 rw [← sum_sub_distrib]
 apply (abs_sum_le_sum_abs ..).trans
 calc
   _≤ ∑ e∈E,if e.1=i ∨ e.2=i then (1:ℝ) else 0:=by
     apply sum_le_sum
     intro e _
     by_cases touches:e.1=i ∨ e.2=i
     · rw [if_pos touches]
       split <;> split <;> norm_num
     · push Not at touches
       simp [touches,agree _ touches.1,agree _ touches.2]
   _≤ _:=by simpa using (show ((E.filter (fun e => e.1=i ∨ e.2=i)).card:ℝ)≤ 4 by exact_mod_cast load i)
theorem internal_tail {n:ℕ} (hn:0 < n) (d:Fin n) (p t x:ℝ)
   (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (t4:t*4≤ 1) :
   prob (bitMass p) (fun w => x≤ |((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) -
     p^2*(edges (nd n hn) univ univ d).card|) ≤
     2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x):=by
 let E:=edges (nd n hn) univ univ d
 have mean':=mean_tally p E (fun e he => (mem_filter.mp he).2.1)
 have tally' (w:Host n→Bool):tally E w=((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ):=by
   unfold tally
   simp only [sum_boole]
   congr 2
   ext e
   simp only [E,edges,bitSet,mem_filter,mem_univ,mem_product,true_and,and_true]
   tauto
 have h:=tail p 4 t x p0 p1 (by norm_num) t0 t4 _ (bounded_tally E (edge_load _ (nd_symm hn) (nd_two hn) univ univ d))
 simpa only [mean',tally',Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
theorem from_count {n:ℕ} (hn:0 < n) (X:Finset (Host n)) (d:Fin n) :
   (edges (nd n hn) X univ d).card=2*X.card:=by
 let E:=edges (nd n hn) X univ d
 have h (u:Host n) (hu:u∈X):E.filter (fun e => e.1=u)=(neighbours (nd n hn) u d).image (fun y => (u,y)):=by
   ext e
   obtain ⟨v,y⟩:=e
   simp [E,edges,neighbours,eq_comm]
   grind
 have fibre (u:Host n) (hu:u∈X):(E.filter (fun e => e.1=u)).card=2:=by
   rw [h u hu,card_image_of_injective _ (show Function.Injective (fun y:Host n => (u,y)) from fun _ _ h => congrArg Prod.snd h),nd_two]
 have count:=card_eq_sum_card_fiberwise (s:=E) (t:=X) (f:=Prod.fst)
   (fun _ he => (mem_product.mp (mem_filter.mp he).1).1)
 exact count.trans (by rw [sum_congr rfl fibre]; simp [Nat.mul_comm])
theorem edges_count {n:ℕ} (hn:0 < n) (d:Fin n):(edges (nd n hn) univ univ d).card=2*(2*n+1):=by
 simpa using from_count hn univ d
theorem left_tail {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (d:Fin n) (p t x:ℝ)
   (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (t4:t*4≤ 1) :
   prob (bitMass p) (fun w => x≤ |((edges (nd n hn) (X∩bitSet w) Z d).card:ℝ) -
     p*(edges (nd n hn) X Z d).card|)≤ 2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x):=by
 let E:=edges (nd n hn) X Z d
 let a (u:Host n):=(E.filter (fun e => e.1=u)).card
 have cap (i):a i≤ 4:=by
   apply le_trans (card_le_card ?_) (edge_load _ (nd_symm hn) (nd_two hn) X Z d i)
   exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,.inl (mem_filter.mp he).2⟩
 have sum (U:Finset (Host n)):∑ i∈U,a i=(edges (nd n hn) (X∩U) Z d).card:=by
   dsimp only [a]; rw [sum_card_fiberwise_eq_card_filter]
   congr 1; ext e; simp only [E,edges,mem_filter,mem_product,mem_inter]; tauto
 simpa only [sum,inter_univ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
   KReplS.weighted_tail a cap p t x p0 p1 t0 t4
end KInduET

namespace KSmalTO
open Finset Filter KRese KCoup KFiniL KThin
 KCyclP KRandS KInduET KExacR
theorem vertex_law {K V:Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
   (c p:ℝ) (E:(V→Bool)→Prop) :
   mass (rates (K:=K) c p) (fun w => E (fun v => w (.inr v)))=prob (bitMass p) E:=by
 classical
 let e:=(Equiv.sumArrowEquivProdArrow K V Bool).symm
 unfold mass prob
 rw [← e.sum_comp,Fintype.sum_prod_type]
 have fac (k:K→Bool) (v:V→Bool) :
     weight (rates c p) (e (k,v))=bitMass c k*bitMass p v:=by
   unfold weight bitMass
   rw [Fintype.prod_sum_type]
   rfl
 have atV (k:K→Bool) (v:V→Bool):(fun i => e (k,v) (.inr i))=v:=rfl
 simp_rw [atV,fac,← mul_ite_zero,← mul_sum]
 rw [← sum_mul]
 have norm:=bit_cylinders (A:=K) c ∅
 simp at norm
 rw [norm,one_mul]
theorem average {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (norm:∑ w,ρ w=1) (p:A→ℝ) (E:Ω→(A→Bool)→Prop) (b:ℝ)
   (cond:∀ w,mass p (E w)≤ b) :
   prob (extend ρ p) (fun w => E w.1 w.2)≤ b:=by
 classical
 unfold prob
 rw [Fintype.sum_prod_type]
 calc
   _=∑ w,ρ w*mass p (E w):=by
     apply sum_congr rfl
     intro w _
     unfold mass extend
     rw [mul_sum]
     apply sum_congr rfl
     intro z _
     by_cases h:E w z <;> simp [h]
   _≤ ∑ w,ρ w*b:=sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (cond w) (nn w))
   _=b:=by rw [← sum_mul,norm,one_mul]
private theorem union {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (E A B:Ω→Prop) (sub:∀ w,E w→A w ∨ B w):prob ρ E≤ prob ρ A+prob ρ B:=KFiniL.prob_le_union ρ nn sub
theorem single {n:ℕ} (hn:0 < n) {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (norm:∑ w,ρ w=1) (A:Ω→Field n) (c p k b t x:ℝ)
   (p0:0≤ p) (p1:p≤ 1) (k0:0≤ k) (k1:k≤ 1) (b0:0≤ b) (b1:b≤ 1)
   (t0:0≤ t) (t4:t*4≤ 1) (law:HasLaw ρ A (rates c p)) (d:Fin n) :
   let s (w:Ω × Field n):=masked true (A w.1) w.2
   prob (extend ρ (rates k b)) (fun w => b*p^2*(2*(2*(n:ℝ)+1))+(1+b)*x <
     ((edges (nd n hn) (verts (s w)) (verts (A w.1)) d).card:ℝ)) ≤
     4*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x):=by
 classical
 intro s
 let F (Y Z:Finset (Host n)):ℝ:=(edges (nd n hn) Y Z d).card
 let T:=Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x)
 let L (w:Ω):=x≤ |F (verts (A w)) (verts (A w))-p^2*(2*(2*n+1))|
 let H (w:Ω × Field n):=x≤ |F (verts (s w)) (verts (A w.1))-b*F (verts (A w.1)) (verts (A w.1))|
 have l:prob ρ L≤ 2*T:=by
   have h:=internal_tail hn d p t x p0 p1 t0 t4
   rw [edges_count] at h
   push_cast at h
   exact (law (fun z => x≤ |F (verts z) (verts z)-p^2*(2*(2*n+1))|)).le.trans
     ((vertex_law (K:=Fin n) c p (fun z => x≤ |F (bitSet z) (bitSet z)-p^2*(2*(2*n+1))|)).le.trans h)
 have mask_eq (w:Ω × Field n):verts (s w)=verts (A w.1)∩bitSet (fun v => w.2 (.inr v)):=by
   ext i; simp [s,verts,bitSet,masked]
 have h:prob (extend ρ (rates k b)) H≤ 2*T:=by
   apply average ρ nn norm (rates k b) (fun w m => H (w,m)) (2*T)
   intro w
   let Y:=verts (A w)
   let E (m:Host n→Bool):=x≤ |F (Y∩bitSet m) Y-b*F Y Y|
   have eq (m:Field n):H (w,m) ↔ E (fun v => m (.inr v)):=by dsimp [H,E,Y]; rw [mask_eq]
   simp_rw [eq]
   exact (vertex_law (K:=Fin n) k b E).le.trans (left_tail hn Y Y d b t x b0 b1 t0 t4)
 have nn' (w:Ω × Field n):0≤ extend ρ (rates k b) w :=
   mul_nonneg (nn _) (weight_nonneg (rates k b) (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption) _)
 have split:=union (extend ρ (rates k b)) nn' _ (fun w => L w.1) H (fun w (big :
     b*p^2*(2*(2*(n:ℝ)+1))+(1+b)*x < F (verts (s w)) (verts (A w.1))) => by
   by_contra! no
   have lo:=(abs_lt.mp (lt_of_not_ge no.1)).2
   have hi:=(abs_lt.mp (lt_of_not_ge no.2)).2
   change F (verts (A w.1)) (verts (A w.1))-p^2*(2*(2*n+1)) < x at lo
   change F (verts (s w)) (verts (A w.1))-b*F (verts (A w.1)) (verts (A w.1)) < x at hi
   nlinarith [mul_le_mul_of_nonneg_left lo.le b0])
 rw [marginal] at split
 change _≤ 4*T
 linarith
end KSmalTO

namespace KReseE
open Finset KRese KCoup KFiniL KThin
variable {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
def flip (w:A→Bool) (i:A):=!(w i)
def addField (w m:A→Bool) (i:A):=w i || m i
theorem flip_law (ρ:Ω→ℝ) (W:Ω→A→Bool) (q:A→ℝ) (law:HasLaw ρ W q) :
   HasLaw ρ (fun w => flip (W w)) (fun i => 1-q i):=by
 classical
 let e:(A→Bool) ≃ (A→Bool):=⟨flip,flip,fun w => by ext; simp [flip],fun w => by ext; simp [flip]⟩
 intro E
 rw [law (fun z => E (flip z))]
 unfold mass
 rw [← e.sum_comp (fun w => if E (flip w) then weight q w else 0)]
 apply sum_congr rfl
 intro w _
 have inv:flip (e w)=w:=by ext; simp [e,flip]
 rw [inv]
 by_cases good:E w
 · simp only [good,if_true,weight]
   apply prod_congr rfl; intro i _
   cases b:w i <;> simp [e,flip,b]
 · simp [good]
theorem supplement (ρ:Ω→ℝ) (W:Ω→A→Bool) (q p:A→ℝ) (law:HasLaw ρ W q) :
   HasLaw (extend ρ p) (fun w => masked true (flip (W w.1)) w.2) (fun i => (1-q i)*p i) ∧
   HasLaw (extend ρ p) (fun w => addField (W w.1) w.2) (fun i => q i+(1-q i)*p i):=by
 let neg (w:Ω):=flip (W w)
 have l:=flip_law ρ W q law
 refine ⟨by simpa using thin_law ρ neg (fun i => 1-q i) p l true,?_⟩
 have rest:=thin_law ρ neg (fun i => 1-q i) p l false
 have up:=flip_law (extend ρ p) _ _ rest
 have sets (w:Ω × (A→Bool)):flip (masked false (neg w.1) w.2)=addField (W w.1) w.2:=by
   ext i; cases b:W w.1 i <;> cases m:w.2 i <;> simp [flip,masked,neg,addField,b,m]
 have rates':(fun i => 1-(1-q i)*(if false=true then p i else 1-p i)) =
     (fun i => q i+(1-q i)*p i):=by funext i; simp; ring
 simpa only [sets,rates'] using up
theorem norm (ρ:Ω→ℝ) (W:Ω→A→Bool) (q:A→ℝ) (law:HasLaw ρ W q) :
   ∑ w,ρ w=1:=by
 classical
 have sum:=KDegr.cylinder q ∅
 have eq:=law (fun _ => True)
 simpa [prob,mass,show (∑ w,weight q w)=1 by simpa using sum] using eq
end KReseE

namespace KAdapS
open Finset KCoup KFiniL KThin
variable {Ω Z A:Type*} [Fintype Ω] [Fintype Z] [Fintype A] [DecidableEq A]
noncomputable def joint (ρ:Ω→ℝ) (σ:Z→ℝ) (w:Ω × Z):=ρ w.1*σ w.2
theorem integrate (ρ:Ω→ℝ) (σ:Z→ℝ) (E:Ω × Z→Prop) :
   prob (joint ρ σ) E=∑ w,ρ w*prob σ (fun z => E (w,z)):=by
 classical
 unfold prob
 rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro w _
 rw [mul_sum]; apply sum_congr rfl; intro z _
 by_cases yes:E (w,z) <;> simp [yes,joint]
theorem mask_law (ρ:Ω→ℝ) (σ:Z→ℝ) (X:Ω→A→Bool) (Y:Ω→Z→A→Bool) (q r:A→ℝ)
   (xlaw:HasLaw ρ X q) (ylaw:∀ w,HasLaw σ (Y w) r) :
   HasLaw (joint ρ σ) (fun w => masked true (X w.1) (Y w.1 w.2)) (fun i => q i*r i):=by
 intro E
 have ref:=thin_law ρ X q r xlaw true E
 apply Eq.trans _ (by simpa using ref)
 change prob (joint ρ σ) _=prob (joint ρ (weight r)) _
 rw [integrate,integrate]; apply sum_congr rfl; intro w _
 exact congrArg (ρ w*·) (ylaw w (fun z => E (masked true (X w) z)))
theorem conditional_bound (ρ:Ω→ℝ) (σ:Z→ℝ) (nn:∀ w,0≤ ρ w)
   (norm:∑ w,ρ w=1) (good:Ω→Prop) (E:Ω × Z→Prop) (b:ℝ) (b0:0≤ b)
   (bound:∀ w,good w→prob σ (fun z => E (w,z))≤ b) :
   prob (joint ρ σ) (fun w => good w.1∧E w)≤ b:=by
 classical
 rw [integrate]
 calc
   _≤ ∑ w,ρ w*b:=by
     apply sum_le_sum; intro w _
     apply mul_le_mul_of_nonneg_left _ (nn w)
     by_cases ok:good w
     · simpa [ok] using bound w ok
     · simpa [ok,prob] using b0
   _=b:=by rw [← sum_mul,norm,one_mul]
end KAdapS

namespace KStarCo
open Finset KRese KCoup KCyclP KRandS KCoreL
 KStarT KReseE KThin KFiniL
variable {n:ℕ} {I J:Type*} [Fintype I]
def Core (hn:0 < n) (f:I ↪ Host n) (R:I→I→Prop) (V:Finset (Host n)) (C:Finset (Fin n)):Prop :=
 Rainbow (nd n hn) f R∧(∀ a,f a∈V)∧∀ a b,R a b→nd n hn (f a) (f b)∈C
def Extended (hn:0 < n) (f:I ↪ Host n) (R:I→I→Prop) (P:J→I) (d:J→ℕ)
   (V:Finset (Host n)) (C:Finset (Fin n)) (oldV:Finset (Host n)) (oldC:Finset (Fin n)):Prop :=
 ∃ g:I ⊕ (Σ j,Fin (d j)) ↪ Host n,(∀ a,g (.inl a)=f a) ∧
   Core hn g (Attached R (fun a:Σ j,Fin (d j) => P a.1)) V C∧(∀ a,g (.inr a)∉oldV) ∧
   ∀ a:Σ j,Fin (d j),nd n hn (g (.inl (P a.1))) (g (.inr a))∉oldC
omit [Fintype I] in
theorem enlarge {hn:0 < n} {f:I ↪ Host n} {R:I→I→Prop} {P:J→I} {d:J→ℕ}
   {V V' oldV:Finset (Host n)} {C C' oldC:Finset (Fin n)} (ok:Extended hn f R P d V C oldV oldC) (v:V⊆V') (c:C⊆C') :
   Extended hn f R P d V' C' oldV oldC:=by
 obtain ⟨g,base,⟨rb,place,pal⟩,fv,fc⟩:=ok
 exact ⟨g,base,⟨rb,fun a => v (place a),fun a b e => c (pal a b e)⟩,fv,fc⟩
def used {A:Type*} (x z:A→Bool):=KReseE.flip (masked true (KReseE.flip x) z)
private theorem rule {A:Type*} [Fintype A] [DecidableEq A] (x z:A→Bool) (a:A) :
     a∈bitSet (used x z) ↔ a∈bitSet x ∨ a∈(univ \ bitSet x) \ bitSet z:=by
 cases hx:x a <;> cases hz:z a <;> simp [used,KReseE.flip,masked,bitSet,hx,hz]
theorem attach (hn:0 < n) (f:I ↪ Host n) (R:I→I→Prop) (P:J→I) (d:J→ℕ)
   (X U:Host n→Bool) (Y B:Fin n→Bool) (old:Core hn f R (bitSet X) (bitSet Y))
   (star:Fits hn (fun j => f (P j)) d ((univ \ bitSet X) \ bitSet U) ((univ \ bitSet Y) \ bitSet B)) :
   Extended hn f R P d (bitSet (used X U)) (bitSet (used Y B)) (bitSet X) (bitSet Y):=by
 classical
 obtain ⟨l,loc,col,inj⟩:=star
 obtain ⟨rb,place,pal⟩:=old
 have vd:Disjoint (univ.image f) ((univ \ bitSet X) \ bitSet U):=by
   apply disjoint_left.mpr
   rintro x h mem; obtain ⟨a,_,rfl⟩:=mem_image.mp h; exact (mem_sdiff.mp (mem_sdiff.mp mem).1).2 (place a)
 obtain ⟨g,base,rain,leaf,palette⟩:=from_leaves (nd n hn) (nd_symm hn) f (fun a:Σ j,Fin (d j) => P a.1)
   R rb _ _ vd (fun a b e h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (pal a b e)) l loc col inj
 refine ⟨g,base,⟨rain,?_,?_⟩,fun a => (mem_sdiff.mp (mem_sdiff.mp (leaf a)).1).2,
   fun a => (mem_sdiff.mp (mem_sdiff.mp (palette a)).1).2⟩
 · intro a; cases a with
   | inl a => rw [base]; exact (rule _ _ _).mpr (.inl (place a))
   | inr a => exact (rule _ _ _).mpr (.inr (leaf a))
 · intro a b edge; cases edge with
   | core e => rw [base,base]; exact (rule _ _ _).mpr (.inl (pal _ _ e))
   | leaf a => exact (rule _ _ _).mpr (.inr (palette a))
   | reverse a => rw [nd_symm hn]; exact (rule _ _ _).mpr (.inr (palette a))
end KStarCo

namespace KCondS
open Filter Finset KCyclP KRese KCoup KFiniL
 KStarT KAdapS KStarCo KThin KReseE
def Dense {n:ℕ} (γ:ℝ) (x:Host n→Bool) (y:Fin n→Bool):Prop :=
 (1-γ)*(2*n)≤ (((univ \ bitSet x).card):ℝ)∧(1-γ)*n≤ (((univ \ bitSet y).card):ℝ)
theorem used_law {Ω Z A:Type*} [Fintype Ω] [Fintype Z] [Fintype A] [DecidableEq A]
   (ρ:Ω→ℝ) (σ:Z→ℝ) (X:Ω→A→Bool) (U:Ω→Z→A→Bool) (γ r:ℝ)
   (xl:HasLaw ρ X (fun _ => γ)) (ul:∀ w,HasLaw σ (U w) (fun _ => r)) :
   HasLaw (joint ρ σ) (fun w => used (X w.1) (U w.1 w.2)) (fun _ => 1-(1-γ)*r):=by
 have rest:=mask_law ρ σ (fun w => KReseE.flip (X w)) U (fun _ => 1-γ) (fun _ => r)
   (flip_law ρ X _ xl) ul
 exact flip_law _ _ _ rest
end KCondS

namespace KDensSF
open Finset KCyclP KRandS
theorem embed (η:ℝ) (η0:0 < η) (η1:η≤ 1) {n:ℕ} (hn:0 < n)
   (large:256≤ η^2*n) {J:Type*} [Fintype J] (center:J ↪ Host n)
   (V:Finset (Host n)) (C:Finset (Fin n)) (deg:J→ℕ)
   (outside:∀ j,center j∉V)
   (size:(1-η^2/512)*(2*n)≤ (V.card:ℝ))
   (palette:(1-η^2/512)*n≤ (C.card:ℝ))
   (demand:(∑ j,(deg j:ℝ))≤ (1-η)*n) :
   ∃ leaf:(Σ j,Fin (deg j)) ↪ Host n,(∀ a,leaf a∈V) ∧
     (∀ a,nd n hn (center a.1) (leaf a)∈C) ∧
     Function.Injective (fun a => nd n hn (center a.1) (leaf a)):=by
 classical
 let m:=⌈16/η⌉₊
 have mL:16/η≤ (m:ℝ):=Nat.le_ceil _
 have mU:(m:ℝ)≤ 16/η+1:=(Nat.ceil_lt_add_one (by positivity)).le
 have ml:8 < (m:ℝ)*η:=by have h:=(div_le_iff₀ η0).mp mL; linarith
 have mp:(0:ℝ) < m:=(by positivity:(0:ℝ) < 16/η).trans_le mL
 have mu:(m:ℝ)*η≤ 16+η:=by
   have h:=mul_le_mul_of_nonneg_right mU η0.le
   rw [add_mul,div_mul_cancel₀ _ η0.ne'] at h
   simpa using h
 let γ:=η^2/512
 change (1-γ)*(2*n)≤ (V.card:ℝ) at size
 change (1-γ)*n≤ (C.card:ℝ) at palette
 have γ0:0 < γ:=by dsimp [γ]; positivity
 have γeq:γ*(16*((m:ℝ)+2))≤ η:=by
   have h:=mul_le_mul_of_nonneg_right mu η0.le
   dsimp [γ]
   nlinarith only [h,η0,η1,mul_le_mul_of_nonneg_right η1 η0.le]
 have base:8*((m:ℝ)+2) < η*n:=by
   apply (mul_lt_mul_iff_right₀ η0).mp
   nlinarith only [mu,η1,large]
 let B:=(univ:Finset (Host n)) \ V
 let E:=(univ:Finset (Fin n)) \ C
 have bj:Fintype.card J≤ B.card:=by
   have sub:univ.image center⊆B:=by
     intro v hv; obtain ⟨j,_,rfl⟩:=mem_image.mp hv; exact mem_sdiff.mpr ⟨mem_univ _,outside j⟩
   simpa [card_image_of_injective _ center.injective] using card_le_card sub
 have bv:B.card+V.card=2*n+1:=by
   have z:=card_sdiff_add_card_eq_card (subset_univ V)
   simpa [B,Host] using z
 have ec:E.card+C.card=n:=by
   have z:=card_sdiff_add_card_eq_card (subset_univ C)
   simpa [E] using z
 have Vcount:(B.card:ℝ)+V.card=2*n+1:=by exact_mod_cast bv
 have Ccount:(E.card:ℝ)+C.card=n:=by exact_mod_cast ec
 have berr:(B.card:ℝ)≤ 2*γ*n+1:=by linarith
 have jerr:(Fintype.card J:ℝ)≤ 2*γ*n+1:=(Nat.cast_le.mpr bj).trans berr
 have prod:=mul_le_mul_of_nonneg_right γeq (Nat.cast_nonneg n)
 let d:=⌊η*n/4⌋₊
 have dU:(d:ℝ)≤ η*n/4:=Nat.floor_le (by positivity)
 have dL:η*n/4 < (d:ℝ)+1:=Nat.lt_floor_add_one _
 apply KCyclSF.finite hn center V C deg d m
 · change (∑ j,(deg j+m))+d+B.card+E.card≤ n
   rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
   have term:=mul_le_mul_of_nonneg_right jerr mp.le
   exact_mod_cast (show (∑ j,(deg j:ℝ))+(Fintype.card J:ℝ)*m+d+B.card+E.card≤ n by nlinarith)
 · have high:η*n/8 < d:=by linarith
   have step:=mul_lt_mul_of_pos_left high mp
   have a:=mul_lt_mul_of_pos_right ml (Nat.cast_pos.mpr hn:(0:ℝ) < n)
   exact_mod_cast (show (n:ℝ) < m*d by nlinarith)
end KDensSF

namespace KRandSF
open Finset KCyclP KRese KFiniL KStarT
theorem build (p α:ℝ) (p0:0 < p) (p1:p < 1) (α0:0 < α) (α1:α≤ 1)
   {n:ℕ} (hn:0 < n) (large:256≤ (α*p/8)^2*n)
   {J:Type*} [Fintype J] (center:J ↪ Host n)
   (V:Finset (Host n)) (C:Finset (Fin n)) (deg:J→ℕ) (D:ℕ)
   (outside:∀ j,center j∉V)
   (size:(1-(α*p/8)^2/512)*(2*n)≤ (V.card:ℝ))
   (pal:(1-(α*p/8)^2/512)*n≤ (C.card:ℝ))
   (total:(∑ j,(deg j:ℝ))≤ (1-p)*n) (minDeg:∀ j,D≤ deg j) :
   ∃ (U:(Fin n ⊕ Host n→Bool)→Host n→Bool)
     (B:(Fin n ⊕ Host n→Bool)→Fin n→Bool),
     HasLaw (bitMass ((1-α)*p)) U (fun _ => (1-α)*p) ∧
     HasLaw (bitMass ((1-α)*p)) B (fun _ => (1-α)*p) ∧
     prob (bitMass ((1-α)*p)) (fun w => ¬Fits hn center deg (V \ bitSet (U w)) (C \ bitSet (B w))) ≤
       Fintype.card J*Real.exp (-(α*p/8)^2*D):=by
 classical
 let b:=α*p
 let s:=1-p+b/2
 let η:=b/8
 change 256≤ η^2*n at large
 have b0:0 < b:=mul_pos α0 p0
 have bp:b≤ p:=by simpa [b] using mul_le_mul_of_nonneg_right α1 p0.le
 have s0:0 < s:=by dsimp [s]; linarith
 have s1:s≤ 1:=by dsimp [s]; linarith
 have η0:0 < η:=by dsimp [η]; positivity
 have η1:η≤ 1:=by dsimp [η]; linarith
 let γ:=η^2/512
 have γsmall:γ≤ η/4:=by
   have h:η^2≤ η:=by simpa using pow_le_pow_of_le_one η0.le η1 (show 1≤ 2 by norm_num)
   dsimp [γ]; linarith
 have host:2 < η*n:=by
   have h:=mul_le_mul_of_nonneg_right
     (show η^2≤ η by simpa using pow_le_pow_of_le_one η0.le η1 (show 1≤ 2 by norm_num))
     (Nat.cast_nonneg n)
   linarith
 change (1-γ)*(2*n)≤ (V.card:ℝ) at size
 change (1-γ)*n≤ (C.card:ℝ) at pal
 have nn:(0:ℝ)≤ n:=Nat.cast_nonneg _
 have jr:Fintype.card J+V.card≤ 2*n+1:=by
   have sub:univ.image center⊆univ \ V:=by
     intro v h; obtain ⟨j,_,rfl⟩:=mem_image.mp h; exact mem_sdiff.mpr ⟨mem_univ _,outside j⟩
   have le:=card_le_card sub
   rw [card_image_of_injective _ center.injective,card_univ] at le
   have sum:=card_sdiff_add_card_eq_card (subset_univ V)
   simpa [Host] using (Nat.add_le_add_right le V.card).trans_eq sum
 have js:(Fintype.card J:ℝ)≤ η*n:=by
   have eq:(Fintype.card J:ℝ)+V.card≤ 2*n+1:=by exact_mod_cast jr
   have left:=mul_le_mul_of_nonneg_right γsmall nn
   nlinarith
 let k (j:J):=⌈(deg j:ℝ)/s⌉₊
 have ceilL (j):(deg j:ℝ)/s≤ k j:=Nat.le_ceil _
 have ceilU (j):(k j:ℝ)≤ (deg j:ℝ)/s+1:=(Nat.ceil_lt_add_one (by positivity)).le
 have alloc:(∑ j,(k j:ℝ))≤ (1-η)*n:=by
   have bound:=sum_le_sum (s:=univ) (fun j _ => ceilU j)
   rw [sum_add_distrib] at bound
   simp only [div_eq_mul_inv,← sum_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at bound
   have step:=mul_le_mul_of_nonneg_right total (inv_nonneg.mpr s0.le)
   have spare:(1-p)/s≤ 1-2*η:=by
     apply (div_le_iff₀ s0).mpr
     have cost:=mul_le_mul_of_nonneg_left s1 η0.le
     dsimp [s,η] at *; nlinarith
   have ratio:=mul_le_mul_of_nonneg_right spare nn
   rw [div_eq_mul_inv] at ratio
   linarith only [bound,step,js,ratio]
 have big:Fits hn center k V C:=KDensSF.embed η η0 η1 hn large center V C k outside size pal alloc
 have r0:0≤ (1-α)*p:=mul_nonneg (by linarith) p0.le
 have r1:(1-α)*p≤ 1:=by nlinarith
 apply thin hn center k deg V C big ((1-α)*p) (α*p/8) r0 r1 η0.le (by change η≤ 1; dsimp [η]; linarith) D
 · intro j
   have c:=(div_le_iff₀ s0).mp (ceilL j)
   have mul:=mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg (k j):(0:ℝ)≤ k j)
   exact (minDeg j).trans (by exact_mod_cast (show (deg j:ℝ)≤ k j by linarith))
 · intro j
   have c:=(div_le_iff₀ s0).mp (ceilL j)
   have extra:=mul_nonneg b0.le (Nat.cast_nonneg (k j):(0:ℝ)≤ k j)
   dsimp [s,b] at *; nlinarith
end KRandSF

namespace KPair
open Finset KRese KCoup KFiniL KAdapS KThin KReseE
variable {Ω A Z:Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype Z]
def Mix (ρ:Ω→ℝ) (X W:Ω→A→Bool) (p q:ℝ):Prop :=
 ∀ S T:Finset A, Disjoint S T →
 prob ρ (fun w=>S⊆bitSet (X w) ∧ T⊆bitSet (W w))=p^S.card*q^T.card
def Track (ρ:Ω→ℝ) (X:Ω→A→Bool) (p:ℝ) (θ:Z→ℝ) (Y:Z→A→Bool) (r:ℝ) (f:Z→Ω):Prop :=
 ∀ W q,Mix ρ X W p q→Mix θ Y (fun z=>W (f z)) r q
theorem lift {ρ:Ω→ℝ} {X W:Ω→A→Bool} {p q:ℝ} {θ:Z→ℝ} (f:Z→Ω)
 (keep:∀ E,prob θ (fun z=>E (f z))=prob ρ E) (h:Mix ρ X W p q):
 Mix θ (fun z=>X (f z)) (fun z=>W (f z)) p q :=
 fun S T d=>(keep (fun w=>S⊆bitSet (X w) ∧ T⊆bitSet (W w))).trans (h S T d)
theorem thin (ρ:Ω→ℝ) (σ:Z→ℝ) (X:Ω→A→Bool) (Y:Ω→Z→A→Bool) (p r s:ℝ)
 (law:∀ w,HasLaw σ (Y w) (fun _=>r)) (eq:p*r=s):
 Track ρ X p (joint ρ σ) (fun w=>masked true (X w.1) (Y w.1 w.2)) s Prod.fst:=by
 classical
 intro W q h S T d
 rw [integrate,← eq,mul_pow,mul_right_comm,← h S T d]
 unfold prob
 rw [sum_mul]
 apply sum_congr rfl
 intro w _
 have same (z:Z):bitSet (masked true (X w) (Y w z))=bitSet (X w)∩bitSet (Y w z):=by
   ext a; simp [bitSet,masked]
 have cyl:prob σ (fun z=>S⊆bitSet (Y w z))=r^S.card:=by
   refine (law w (fun t=>S⊆bitSet t)).trans ?_
   have eq' := KDegr.cylinder (fun _:A=>r) S
   rw [prod_const] at eq'
   refine Eq.trans ?_ eq'
   unfold mass
   apply sum_congr rfl
   intro t _
   by_cases u:S⊆bitSet t <;> simp [u]
 by_cases hx:S⊆bitSet (X w)
 · by_cases hw:T⊆bitSet (W w)
   · simp [same,subset_inter_iff,hx,hw,prob] at cyl ⊢
     left
     refine Eq.trans ?_ cyl
     apply sum_congr rfl
     intro z _
     by_cases u:S⊆bitSet (Y w z) <;> simp [u]
   · simp [hw]
 · simp [same,subset_inter_iff,hx]
end KPair

namespace KPair
open Finset KRese KCoup KFiniL KAdapS KThin KReseE KStarCo
variable {Ω A Z:Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype Z]
def Raise (ρ:Ω→ℝ) (X:Ω→A→Bool) (p:ℝ) (θ:Z→ℝ) (Y:Z→A→Bool) (r:ℝ) (f:Z→Ω):Prop :=
 Track ρ (fun w=>KReseE.flip (X w)) (1-p) θ (fun w=>KReseE.flip (Y w)) (1-r) f
theorem adapt (ρ:Ω→ℝ) (σ:Z→ℝ) (X:Ω→A→Bool) (Y:Ω→Z→A→Bool) (p r:ℝ)
 (law:∀ w,HasLaw σ (Y w) (fun _=>r)):
 Raise ρ X p (joint ρ σ) (fun w=>used (X w.1) (Y w.1 w.2)) (1-(1-p)*r) Prod.fst:=by
 unfold Raise
 have e (w:Ω × Z):KReseE.flip (used (X w.1) (Y w.1 w.2))=masked true (KReseE.flip (X w.1)) (Y w.1 w.2):=by
   funext a; simp [used,KReseE.flip]
 simp_rw [e]
 exact thin _ _ _ _ _ r _ law (by ring)
theorem raise (ρ:Ω→ℝ) (V:Ω→A→Bool) (s t h:ℝ) (eq:s+(1-s)*t=h):
 Raise ρ V s (extend ρ (fun _=>t)) (fun z=>addField (V z.1) z.2) h Prod.fst:=by
 have law:HasLaw (weight (fun _:A=>t)) id (fun _=>t):=fun _=>rfl
 have fl:=flip_law _ _ _ law
 unfold Raise
 have e (w:Ω × (A→Bool)):KReseE.flip (addField (V w.1) w.2)=masked true (KReseE.flip (V w.1)) (KReseE.flip w.2):=by
   funext a; cases x:V w.1 a <;> cases z:w.2 a <;> simp [addField,KReseE.flip,masked,x,z]
 simp_rw [e]
 exact thin ρ (weight (fun _:A=>t)) _ (fun _ z=>KReseE.flip z) _ (1-t) _ (fun _=>fl) (by linarith)
end KPair

namespace KCondSF
open Finset KCyclP KRese KCoup KFiniL
 KStarT KAdapS KStarCo KThin KReseE
 KCondS
theorem extension (p α:ℝ) (p0:0 < p) (p1:p < 1) (α0:0 < α) (α1:α≤ 1)
   {n:ℕ} (hn:0 < n) (large:256≤ (α*p/8)^2*n):∀ {I J:Type*} [Fintype I] [Fintype J]
     (R:I→I→Prop) (P:J ↪ I) (deg:J→ℕ) (D:ℕ),(∑ j,(deg j:ℝ))≤ (1-p)*n→(∀ j,D≤ deg j) →
     ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w)→∀ (f:Ω→I ↪ Host n)
     (X:Ω→Host n→Bool) (Y:Ω→Fin n→Bool) (γ:ℝ),HasLaw ρ X (fun _ => γ)→HasLaw ρ Y (fun _ => γ) →
     ∃ (θ:Ω × (Fin n ⊕ Host n→Bool)→ℝ) (V:Ω × (Fin n ⊕ Host n→Bool)→Host n→Bool)
       (C:Ω × (Fin n ⊕ Host n→Bool)→Fin n→Bool),
       (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E w.1)=prob ρ E) ∧
       HasLaw θ V (fun _ => 1-(1-γ)*((1-α)*p))∧HasLaw θ C (fun _ => 1-(1-γ)*((1-α)*p)) ∧
     KPair.Raise ρ X γ θ V (1-(1-γ)*((1-α)*p)) Prod.fst ∧ KPair.Raise ρ Y γ θ C (1-(1-γ)*((1-α)*p)) Prod.fst ∧
       (∀ w,bitSet (X w.1)⊆bitSet (V w))∧(∀ w,bitSet (Y w.1)⊆bitSet (C w)) ∧
       prob θ (fun w => (Core hn (f w.1) R (bitSet (X w.1)) (bitSet (Y w.1))∧Dense ((α*p/8)^2/512) (X w.1) (Y w.1)) ∧
         ¬Extended hn (f w.1) R P deg (bitSet (V w)) (bitSet (C w)) (bitSet (X w.1)) (bitSet (Y w.1))) ≤
         Fintype.card J*Real.exp (-(α*p/8)^2*D):=by
 classical
 intro I J _ _ R P deg D size minDeg Ω _ ρ nn f X Y γ xl yl
 let δ:=(α*p/8)^2/512
 let r:=(1-α)*p
 have r0:0≤ r:=mul_nonneg (by linarith) p0.le
 have r1:r≤ 1:=by dsimp [r]; nlinarith
 let eligible w:=Core hn (f w) R (bitSet (X w)) (bitSet (Y w))∧Dense δ (X w) (Y w)
 let localFail w (u:(Fin n ⊕ Host n→Bool)→Host n→Bool) (b:(Fin n ⊕ Host n→Bool)→Fin n→Bool) (z) :=
   ¬Fits hn (P.trans (f w)) deg ((univ \ bitSet (X w)) \ bitSet (u z)) ((univ \ bitSet (Y w)) \ bitSet (b z))
 let limit:=(Fintype.card J:ℝ)*Real.exp (-(α*p/8)^2*D)
 have choice (w):∃ u b,HasLaw (bitMass r) u (fun _ => r)∧HasLaw (bitMass r) b (fun _ => r) ∧
     (eligible w→prob (bitMass r) (localFail w u b)≤ limit):=by
   by_cases e:eligible w
   · have out (j):(P.trans (f w)) j∉univ \ bitSet (X w) :=
       fun h => (mem_sdiff.mp h).2 (e.1.2.1 (P j))
     obtain ⟨u,b,ul,bl,bound⟩:=KRandSF.build p α p0 p1 α0 α1 hn large (P.trans (f w)) _ _ deg D out e.2.1 e.2.2 size minDeg
     exact ⟨u,b,ul,bl,fun _ => bound⟩
   · exact ⟨fun w v => w (.inr v),fun w c => w (.inl c),by simpa using KProdC.pull r Function.Embedding.inr true,
       by simpa using KProdC.pull r Function.Embedding.inl true,fun h => (e h).elim⟩
 choose u b ul bl bound using choice
 let V (w:Ω × (Fin n ⊕ Host n→Bool)):=used (X w.1) (u w.1 w.2)
 let C (w:Ω × (Fin n ⊕ Host n→Bool)):=used (Y w.1) (b w.1 w.2)
 let θ:=joint ρ (bitMass r (A:=Fin n ⊕ Host n))
 have sub {A:Type} [Fintype A] (x z:A→Bool):bitSet x⊆bitSet (used x z):=by
   intro a ha; have yes:x a=true:=(mem_filter.mp ha).2
   simp [used,KReseE.flip,masked,bitSet,yes]
 refine ⟨θ,V,C,fun w => mul_nonneg (nn _) (bitMass_nonneg r0 r1 _),fun E => marginal ρ (fun _ => r) E,
   used_law ρ _ X u γ r xl ul,used_law ρ _ Y b γ r yl bl,KPair.adapt ρ _ X u γ r ul,KPair.adapt ρ _ Y b γ r bl,fun _ => sub _ _,fun _ => sub _ _,?_⟩
 apply conditional_bound ρ _ nn (norm ρ X _ xl) eligible _ limit (by dsimp [limit]; positivity)
 intro w yes
 apply (prob_mono _ (bitMass_nonneg r0 r1) _).trans (bound w yes)
 intro z fail star
 exact fail (KStarCo.attach hn (f w) R P deg (X w) (u w z) (Y w) (b w z) yes.1 star)
end KCondSF

namespace KCoreD
open Finset Filter KRese KFiniL KCyclP KCondS
variable {n:ℕ} {Ω:Type*} [Fintype Ω]
private theorem either_bound (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (E A B:Ω→Prop)
   (imp:∀ w,E w→A w ∨ B w):prob ρ E≤ prob ρ A+prob ρ B:=KFiniL.prob_le_union ρ nn imp
theorem dense_failure (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (X:Ω→Host n→Bool) (Y:Ω→Fin n→Bool)
   (γ t δ:ℝ) (γ0:0≤ γ) (γ1:γ≤ 1) (t0:0≤ t) (t1:t≤ 1) (small:γ+2*t≤ δ)
   (xl:HasLaw ρ X (fun _ => γ)) (yl:HasLaw ρ Y (fun _ => γ)) :
   prob ρ (fun w => ¬Dense δ (X w) (Y w))≤ 2*Real.exp (-t^2*n):=by
 classical
 let bad {A:Type} [Fintype A] (w:A→Bool):=(γ+2*t)*Fintype.card A < ((bitSet w).card:ℝ)
 have v:=palette_tail (A:=Host n) (bitMass γ) (bitMass_nonneg γ0 γ1) bitSet γ t γ0 γ1 t0 t1 (bit_cylinders γ)
 have c:=palette_tail (A:=Fin n) (bitMass γ) (bitMass_nonneg γ0 γ1) bitSet γ t γ0 γ1 t0 t1 (bit_cylinders γ)
 have vc:prob ρ (fun w => bad (X w))≤ Real.exp (-t^2*(2*n+1)):=by
   rw [xl bad]; simpa [bad,KCoup.mass,prob,bitMass,KCoup.weight,Host] using v
 have cc:prob ρ (fun w => bad (Y w))≤ Real.exp (-t^2*n):=by
   rw [yl bad]; simpa [bad,KCoup.mass,prob,bitMass,KCoup.weight] using c
 have uni:=either_bound ρ nn (fun w => ¬Dense δ (X w) (Y w)) (fun w => bad (X w)) (fun w => bad (Y w)) (by
   intro w fail; by_contra! h; apply fail
   have vcount:((univ \ bitSet (X w)).card:ℝ)+(bitSet (X w)).card=2*n+1:=by
     exact_mod_cast (by simpa [Host] using card_sdiff_add_card_eq_card (subset_univ (bitSet (X w))) :
       (univ \ bitSet (X w)).card+(bitSet (X w)).card=2*n+1)
   have ccount:((univ \ bitSet (Y w)).card:ℝ)+(bitSet (Y w)).card=n:=by
     exact_mod_cast (by simpa using card_sdiff_add_card_eq_card (subset_univ (bitSet (Y w))) :
       (univ \ bitSet (Y w)).card+(bitSet (Y w)).card=n)
   have hv:=h.1; have hc:=h.2
   simp [bad,Host] at hv hc
   have extra:=mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n:(0:ℝ)≤ n)
   constructor
   · by_cases p:γ+2*t≤ 1
     · linarith
     · have dn:1≤ δ:=(le_of_not_ge p).trans small
       exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (Nat.cast_nonneg _)
   · linarith)
 have monot:-t^2*(2*n+1)≤ -t^2*n:=mul_le_mul_of_nonpos_left (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (neg_nonpos.mpr (sq_nonneg t))
 linarith [vc.trans (Real.exp_le_exp.mpr monot)]
theorem remove_dense {Z:Type*} [Fintype Z] (θ:Z→ℝ) (nn:∀ z,0≤ θ z)
   (old rich fail:Z→Prop) :
   prob θ (fun w => old w∧fail w)≤ prob θ (fun w => (old w∧rich w)∧fail w)+prob θ (fun w => ¬rich w) :=
 either_bound θ nn _ _ _ (by rintro w ⟨o,f⟩; by_cases e:rich w
                             · exact .inl ⟨⟨o,e⟩,f⟩
                             · exact .inr e)
end KCoreD

namespace KRaisBP
open Finset KCoup KRese KThin KFiniL KReseE
variable {Ω A B:Type*} [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
set_option maxHeartbeats 500000 in
theorem raise (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (V:Ω→A→Bool) (C:Ω→B→Bool) (s h:ℝ)
   (sh:s≤ h) (h1:h < 1) (vl:HasLaw ρ V (fun _ => s)) (cl:HasLaw ρ C (fun _ => s)) :
   ∃ (θ:(Ω × (A→Bool)) × (B→Bool)→ℝ) (V':(Ω × (A→Bool)) × (B→Bool)→A→Bool)
     (C':(Ω × (A→Bool)) × (B→Bool)→B→Bool),
     (∀ z,0≤ θ z)∧(∀ E,prob θ (fun z => E z.1.1)=prob ρ E) ∧
     HasLaw θ V' (fun _ => h)∧HasLaw θ C' (fun _ => h) ∧
     KPair.Raise ρ V s θ V' h (fun z=>z.1.1) ∧ KPair.Raise ρ C s θ C' h (fun z=>z.1.1) ∧
     (∀ z,bitSet (V z.1.1)⊆bitSet (V' z))∧∀ z,bitSet (C z.1.1)⊆bitSet (C' z):=by
 let t:=(h-s)/(1-s)
 have den:0 < 1-s:=by linarith
 have t0:0≤ t:=div_nonneg (by linarith) den.le
 have t1:t≤ 1:=(div_le_one den).mpr (by linarith)
 have eq:s+(1-s)*t=h:=by dsimp [t]; field_simp; ring
 let ρ₁:=extend ρ (fun _:A => t)
 let θ:=extend ρ₁ (fun _:B => t)
 let VF (w:Ω × (A→Bool)):=addField (V w.1) w.2
 let CF (w:(Ω × (A→Bool)) × (B→Bool)):=addField (C w.1.1) w.2
 have Vl:HasLaw ρ₁ VF (fun _ => h):=by simpa [eq] using (supplement ρ V (fun _ => s) (fun _ => t) vl).2
 have Cl:=lift_law ρ (fun _:A => t) C _ cl
 have nn₁ w:0≤ ρ₁ w:=mul_nonneg (nn _) (weight_nonneg _ (fun _ => t0) (fun _ => t1) _)
 refine ⟨θ,fun z => VF z.1,CF,fun w => mul_nonneg (nn₁ _) (weight_nonneg _ (fun _ => t0) (fun _ => t1) _),
   fun E => (marginal ρ₁ (fun _:B => t) _).trans (marginal ρ (fun _:A => t) E),
   lift_law ρ₁ _ VF _ Vl,by simpa [eq] using (supplement ρ₁ _ _ (fun _:B => t) Cl).2,?_,?_,?_,?_⟩
 · intro W q hw
   exact KPair.lift (X:=fun z=>KReseE.flip (VF z)) (W:=fun z=>W z.1) (p:=1-h) (q:=q) (θ:=θ) (ρ:=ρ₁) Prod.fst (marginal ρ₁ (fun _:B=>t)) (KPair.raise ρ V s t h eq W q hw)
 · intro W q hw
   exact KPair.raise ρ₁ (fun w=>C w.1) s t h eq (fun w=>W w.1) q
     (KPair.lift (X:=fun z=>KReseE.flip (C z)) (W:=W) (p:=1-s) (q:=q) (θ:=ρ₁) (ρ:=ρ) Prod.fst (marginal ρ (fun _:A=>t)) hw)
 · intro w a ha; exact mem_filter.mpr ⟨mem_univ _,by simp [VF,addField,(mem_filter.mp ha).2]⟩
 · intro w a ha; exact mem_filter.mpr ⟨mem_univ _,by simp [CF,addField,(mem_filter.mp ha).2]⟩
end KRaisBP

namespace KLargSE
open Filter Finset KCyclP KFiniL KRese KStarCo
 KCondS KCoreD
abbrev Space (Ω:Type*) (n:ℕ):=((Ω × (Fin n ⊕ Host n→Bool)) × (Host n→Bool)) × (Fin n→Bool)
def original {Ω:Type*} {n:ℕ} (w:Space Ω n):=w.1.1.1
end KLargSE

namespace KLargSEF
open Finset KCyclP KFiniL KRese KStarCo
 KCondS KCoreD KLargSE
set_option maxHeartbeats 500000 in
theorem extension (p β:ℝ) (p1:p < 1) (β0:0 < β) (βp:β < p)
   {n:ℕ} (hn:0 < n) (large:65536≤ β^2*n) :
     ∀ {I J:Type*} [Fintype I] [Fintype J] (R:I→I→Prop) (P:J ↪ I) (deg:J→ℕ) (D:ℕ),
     (∑ j,(deg j:ℝ))≤ (1-p)*n→(∀ j,D≤ deg j) →
     ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w)→∀ (f:Ω→I ↪ Host n)
     (X:Ω→Host n→Bool) (Y:Ω→Fin n→Bool) (γ:ℝ),0≤ γ→γ≤ β^2/1048576 →
     HasLaw ρ X (fun _ => γ)→HasLaw ρ Y (fun _ => γ) →
     ∃ (θ:Space Ω n→ℝ) (V:Space Ω n→Host n→Bool) (C:Space Ω n→Fin n→Bool),
       (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E (original w))=prob ρ E) ∧
       HasLaw θ V (fun _ => 1-p+β)∧HasLaw θ C (fun _ => 1-p+β) ∧
     KPair.Raise ρ X γ θ V (1-p+β) original ∧ KPair.Raise ρ Y γ θ C (1-p+β) original ∧
       (∀ w,bitSet (X (original w))⊆bitSet (V w))∧(∀ w,bitSet (Y (original w))⊆bitSet (C w)) ∧
       prob θ (fun w => Core hn (f (original w)) R (bitSet (X (original w))) (bitSet (Y (original w))) ∧
         ¬Extended hn (f (original w)) R P deg (bitSet (V w)) (bitSet (C w)) (bitSet (X (original w))) (bitSet (Y (original w)))) ≤
         2*Real.exp (-(β^2/1048576)^2*n)+Fintype.card J*Real.exp (-(β/16)^2*D):=by
 let α:=β/(2*p)
 have p0:=β0.trans βp
 have β1:β≤ 1:=(βp.trans p1).le
 have α0:0 < α:=by dsimp [α]; positivity
 have α1:α≤ 1:=(div_le_one (by positivity)).mpr (by linarith)
 have rate:α*p=β/2:=by dsimp [α]; field_simp
 let δ:=(α*p/8)^2/512
 have δeq:δ=β^2/131072:=by dsimp [δ]; rw [rate]; ring
 let t:=β^2/1048576
 have t0:0 < t:=by dsimp [t]; positivity
 have t8:t≤ 1/8:=by dsimp [t]; linarith [pow_le_one₀ β0.le β1 (n:=2)]
 have td:t≤ δ/8:=by rw [δeq]; dsimp [t]; norm_num [div_div]
 have gate:256≤ (α*p/8)^2*n:=by rw [rate]; nlinarith only [large]
 intro I J _ _ R P deg D size minDeg Ω _ ρ nn f X Y γ γ0 γsmall xl yl
 have γt:γ≤ t:=γsmall
 have γα:γ≤ α:=by
   nlinarith
 obtain ⟨τ,V,C,τ0,left,vl,cl,rv,rc,subV,subC,bound⟩ :=
   KCondSF.extension p α p0 p1 α0 α1 hn gate R P deg D size minDeg ρ nn f X Y γ xl yl
 let s:=1-(1-γ)*((1-α)*p)
 have sh:s≤ 1-p+β:=by
   nlinarith
 obtain ⟨θ,V',C',θ0,keep,vl',cl',rv',rc',vv,cc⟩:=KRaisBP.raise τ τ0 V C s (1-p+β) sh (by linarith) vl cl
 refine ⟨θ,V',C',θ0,fun E => (keep _).trans (left E),vl',cl',fun W q h=>rv' (fun z=>W z.1) q (rv W q h),fun W q h=>rc' (fun z=>W z.1) q (rc W q h),fun w => (subV w.1.1).trans (vv w),
   fun w => (subC w.1.1).trans (cc w),?_⟩
 let old w:=Core hn (f w) R (bitSet (X w)) (bitSet (Y w))
 let fail (w:Ω × (Fin n ⊕ Host n→Bool)):=¬Extended hn (f w.1) R P deg (bitSet (V w)) (bitSet (C w)) (bitSet (X w.1)) (bitSet (Y w.1))
 have rich:=dense_failure ρ nn X Y γ t δ γ0 (by linarith) t0.le (by linarith) (by linarith) xl yl
 have both:=remove_dense τ τ0 (fun w => old w.1) (fun w => Dense δ (X w.1) (Y w.1)) fail
 rw [left (fun w => ¬Dense δ (X w) (Y w))] at both
 have first:=prob_mono θ θ0 (E:=fun w => old (original w) ∧
   ¬Extended hn (f (original w)) R P deg (bitSet (V' w)) (bitSet (C' w)) (bitSet (X (original w))) (bitSet (Y (original w))))
   (F:=fun w => old w.1.1.1∧fail w.1.1) (by
     rintro w ⟨o,no⟩; exact ⟨o,fun h => no (enlarge h (vv w) (cc w))⟩)
 rw [keep (fun w => old w.1∧fail w)] at first
 have coeff:α*p/8=β/16:=by rw [rate]; ring
 change prob τ (fun w => (old w.1∧Dense δ (X w.1) (Y w.1))∧fail w) ≤
   Fintype.card J*Real.exp (-(α*p/8)^2*D) at bound
 rw [coeff] at bound
 exact first.trans (both.trans ((add_le_add bound rich).trans_eq (add_comm ..)))
end KLargSEF

namespace KInduS
open Finset SimpleGraph KStarS KCoreL KStarCo
open KRese KCoup KCyclP KFiniL KLargSE
open KRandS
def Extension {A:Type*} [DecidableEq A] (G:SimpleGraph A) (R S:Finset A)
   {n:ℕ} (hn:0 < n) (f:R ↪ Host n)
   (V:Finset (Host n)) (C:Finset (Fin n)) (oldV:Finset (Host n)) (oldC:Finset (Fin n)):Prop :=
 ∃ g:S ↪ Host n,
   (∀ a:R,∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a) ∧
   Core hn g (fun a b => G.Adj a.val b.val) V C ∧
   (∀ a:S,a.val∉R→ g a∉oldV) ∧
   ∀ a b:S,G.Adj a.val b.val→(a.val∉R ∨ b.val∉R)→nd n hn (g a) (g b)∉oldC
theorem transport {A:Type*} [DecidableEq A] (G:SimpleGraph A) (R S:Finset A)
   (J:Finset R) (deg:J→ℕ) (e:(R ⊕ (Σ j:J,Fin (deg j))) ≃ S)
   (left:∀ a,(e (.inl a)).val=a.val)
   (adj:∀ a b,G.Adj (e a).val (e b).val ↔
     Attached (fun x y:R => G.Adj x.val y.val) (fun z:Σ j:J,Fin (deg j) => z.1.val) a b)
   {n:ℕ} (hn:0 < n) (f:R ↪ Host n)
   (V:Finset (Host n)) (C:Finset (Fin n)) (oldV:Finset (Host n)) (oldC:Finset (Fin n))
   (ok:Extended hn f (fun a b => G.Adj a.val b.val) (fun j:J => j.val) deg V C oldV oldC) :
   Extension G R S hn f V C oldV oldC:=by
 obtain ⟨h,base,⟨rain,place,pal⟩,freshV,freshC⟩:=ok
 let g:=e.symm.toEmbedding.trans h
 have mapped (z):g (e z)=h z:=by simp [g]
 refine ⟨g,?_,⟨?_,?_,?_⟩,?_,?_⟩
 · intro a ha
   have same:e (.inl a)=⟨a.val,ha⟩:=Subtype.ext (left a)
   rw [← same,mapped,base]
 · exact KInduE.transport e h (nd n hn)
     (Attached (fun x y:R => G.Adj x.val y.val) (fun z:Σ j:J,Fin (deg j) => z.1.val))
     (fun a b:S => G.Adj a.val b.val) adj rain
 · intro a
   obtain ⟨z,rfl⟩:=e.surjective a
   rw [mapped]
   exact place z
 · intro a b edge
   obtain ⟨x,rfl⟩:=e.surjective a
   obtain ⟨y,rfl⟩:=e.surjective b
   rw [mapped,mapped]
   exact pal x y ((adj x y).mp edge)
 · intro a outside
   obtain ⟨z,rfl⟩:=e.surjective a
   rw [mapped]
   cases z with
   | inl a => rw [left] at outside; exact (outside a.property).elim
   | inr a => exact freshV a
 · intro a b edge outside
   obtain ⟨x,rfl⟩:=e.surjective a
   obtain ⟨y,rfl⟩:=e.surjective b
   rw [mapped,mapped]
   cases (adj x y).mp edge with
   | core link =>
     rcases outside with no|no <;> rw [left] at no
     · exact (no (Subtype.property _)).elim
     · exact (no (Subtype.property _)).elim
   | leaf z => exact freshC z
   | reverse z => rw [nd_symm hn]; exact freshC z
theorem extension {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (R S:Finset A) (d:ℕ) (step:AddsStars G d R S)
   (p β:ℝ) (p1:p < 1) (β0:0 < β) (βp:β < p)
   {n:ℕ} (hn:0 < n) (large:65536≤ β^2*n)
   (budget:(S.card:ℝ)-R.card≤ (1-p)*n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (f:Ω→R ↪ Host n)
   (X:Ω→Host n→Bool) (Y:Ω→Fin n→Bool) (γ:ℝ)
   (γ0:0≤ γ) (γsmall:γ≤ β^2/1048576)
   (xl:HasLaw ρ X (fun _ => γ)) (yl:HasLaw ρ Y (fun _ => γ)) :
   ∃ (θ:Space Ω n→ℝ) (V:Space Ω n→Host n→Bool) (C:Space Ω n→Fin n→Bool),
     (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E (original w))=prob ρ E) ∧
     HasLaw θ V (fun _ => 1-p+β)∧HasLaw θ C (fun _ => 1-p+β) ∧
     KPair.Raise ρ X γ θ V (1-p+β) original ∧ KPair.Raise ρ Y γ θ C (1-p+β) original ∧
     (∀ w,bitSet (X (original w))⊆bitSet (V w)) ∧
     (∀ w,bitSet (Y (original w))⊆bitSet (C w)) ∧
     prob θ (fun w => Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
         (bitSet (X (original w))) (bitSet (Y (original w))) ∧
       ¬Extension G R S hn (f (original w)) (bitSet (V w)) (bitSet (C w))
         (bitSet (X (original w))) (bitSet (Y (original w)))) ≤
       2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d):=by
 classical
 obtain ⟨J,deg,e,minDeg,count,left,adj⟩:=KStarC.grouped G d R S step
 have rs:R⊆S:=by
   obtain ⟨Q,_,rfl,_⟩:=step
   exact sdiff_subset
 have countNat:(∑ j,deg j)+R.card=S.card:=by have:=card_le_card rs; omega
 have countReal:(∑ j,(deg j:ℝ))+R.card=S.card:=by exact_mod_cast countNat
 let P:J ↪ R:=⟨Subtype.val,Subtype.val_injective⟩
 obtain ⟨θ,V,C,nn',keep,vl,cl,trV,trC,vsub,csub,bound⟩:=KLargSEF.extension
   p β p1 β0 βp hn large (fun a b:R => G.Adj a.val b.val) P deg d
   (by linarith) minDeg ρ nn f X Y γ γ0 γsmall xl yl
 refine ⟨θ,V,C,nn',keep,vl,cl,trV,trC,vsub,csub,?_⟩
 have transfer:=prob_mono θ nn' (E:=fun w =>
     Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
       (bitSet (X (original w))) (bitSet (Y (original w))) ∧
     ¬Extension G R S hn (f (original w)) (bitSet (V w)) (bitSet (C w))
       (bitSet (X (original w))) (bitSet (Y (original w))))
   (F:=fun w => Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
       (bitSet (X (original w))) (bitSet (Y (original w))) ∧
     ¬Extended hn (f (original w)) (fun a b => G.Adj a.val b.val) P deg
       (bitSet (V w)) (bitSet (C w)) (bitSet (X (original w))) (bitSet (Y (original w)))) (by
     rintro w ⟨old,no⟩
     exact ⟨old,fun h => no (transport G R S J deg e left adj hn (f (original w)) _ _ _ _ h)⟩)
 apply (transfer.trans bound).trans
 have cardinal:(Fintype.card J:ℝ)≤ R.card:=by exact_mod_cast (by simpa using J.card_le_univ:Fintype.card J≤ R.card)
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cardinal (Real.exp_pos _).le)
theorem preserve_pools {A:Type*} [DecidableEq A] (G:SimpleGraph A) (R S:Finset A)
   {n:ℕ} (hn:0 < n) (f:R ↪ Host n)
   (V oldV ZV:Finset (Host n)) (C oldC ZC:Finset (Fin n))
   (zv:ZV⊆oldV) (zc:ZC⊆oldC)
   (old:Core hn f (fun a b => G.Adj a.val b.val) (oldV \ ZV) (oldC \ ZC))
   (ok:Extension G R S hn f V C oldV oldC) :
   ∃ g:S ↪ Host n,
     (∀ a:R,∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a) ∧
     Core hn g (fun a b => G.Adj a.val b.val) (V \ ZV) (C \ ZC):=by
 classical
 obtain ⟨g,fix,⟨rain,place,pal⟩,freshV,freshC⟩:=ok
 refine ⟨g,fix,rain,?_,?_⟩
 · intro a
   refine mem_sdiff.mpr ⟨place a,?_⟩
   by_cases ha:a.val∈R
   · have eq:g a=f ⟨a.val,ha⟩:=fix ⟨a.val,ha⟩ a.property
     rw [eq]
     exact (mem_sdiff.mp (old.2.1 ⟨a.val,ha⟩)).2
   · exact fun h => freshV a ha (zv h)
 · intro a b edge
   refine mem_sdiff.mpr ⟨pal a b edge,?_⟩
   by_cases ha:a.val∈R
   · by_cases hb:b.val∈R
     · have ea:g a=f ⟨a.val,ha⟩:=fix ⟨a.val,ha⟩ a.property
       have eb:g b=f ⟨b.val,hb⟩:=fix ⟨b.val,hb⟩ b.property
       rw [ea,eb]
       exact (mem_sdiff.mp (old.2.2 ⟨a.val,ha⟩ ⟨b.val,hb⟩ edge)).2
     · exact fun h => freshC a b edge (Or.inr hb) (zc h)
   · exact fun h => freshC a b edge (Or.inl ha) (zc h)
end KInduS

namespace KSmalF
open Finset SimpleGraph KRandS KCyclP KCoreL
variable {I:Type*} [Fintype I] [DecidableEq I]
theorem peel (T:SimpleGraph I) (forest:T.IsAcyclic) (S:Finset I) (ne:S.Nonempty) :
   ∃ u∈S,∃ p:I,∀ j∈S,T.Adj u j→j=p:=by
 classical
 let T':=T.induce (S:Set I)
 let _:Nonempty (↥(S:Set I)):=⟨⟨ne.choose,ne.choose_spec⟩⟩
 obtain ⟨a,b,P,path,maximal⟩:=Walk.exists_isPath_forall_isPath_length_le_length T'
 refine ⟨b,b.property,P.penultimate,fun j hj adj => ?_⟩
 let j':↥(S:Set I):=⟨j,hj⟩
 have e:T'.Adj b j':=adj
 have outside:¬(P.concat e).IsPath:=by
   intro ok
   have h:=maximal _ _ _ ok
   simp at h
 have inside:j'∈P.support:=by
   by_contra no
   exact outside (path.concat no e)
 exact congrArg Subtype.val ((forest.induce (S:Set I)).eq_penultimate_of_adj_end path e inside)
structure Partial {n:ℕ} (hn:0 < n) (T:SimpleGraph I) (S:Finset I) (label:I→Bool)
   (Y:Bool→Finset (Host n)) (D:Bool→Finset (Fin n)) where
 f:I→Host n
 shade:I→Fin n
 parent:I→I
 inj:Set.InjOn f (S:Set I)
 cinj:Set.InjOn shade (S:Set I)
 target:∀ i∈S,f i∈Y (label i)
 palette:∀ i∈S,shade i∈D (label i)
 edge:∀ i∈S,∀ j∈S,T.Adj i j →
   (parent i=j∧nd n hn (f i) (f j)=shade i) ∨ (parent j=i∧nd n hn (f j) (f i)=shade j)
omit [DecidableEq I] in
private theorem fresh {n:ℕ} (hn:0 < n) (T:SimpleGraph I) (S:Finset I) (label:I→Bool)
   (Y:Bool→Finset (Host n)) (D:Bool→Finset (Fin n))
   (yd:Disjoint (Y false) (Y true)) (dd:Disjoint (D false) (D true))
   (h:Partial hn T S label Y D) (u p:I) (us:u∉S)
   (deg:3*(univ.filter (fun i => label i=label u)).card ≤
     ((Y (label u)).filter (fun y => y≠h.f p∧nd n hn (h.f p) y∈D (label u))).card) :
   ∃ y∈Y (label u),y∉S.image h.f∧nd n hn (h.f p) y∈D (label u) ∧
     nd n hn (h.f p) y∉S.image h.shade:=by
 classical
 let C:=S.filter (fun i => label i=label u)
 let F:=univ.filter (fun i => label i=label u)
 have sub:C⊆F:=fun _ i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2⟩
 have lt:C.card < F.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
   intro eq
   have a:u∈C:=eq ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩
   exact us (mem_filter.mp a).1⟩)
 let N:=neighbours (nd n hn) (h.f p)
 let bad:=C.image h.f∪(C.image h.shade).biUnion N
 have bound:bad.card≤ 3*C.card:=by
   have x:=card_union_le (C.image h.f) ((C.image h.shade).biUnion N)
   have y:=card_biUnion_le_card_mul (C.image h.shade) N 2 (fun k _ => (nd_two hn _ k).le)
   have x':(C.image h.f).card≤ C.card:=card_image_le
   have y':(C.image h.shade).card≤ C.card:=card_image_le
   dsimp [bad]; omega
 obtain ⟨y,hy,safe⟩:=exists_mem_notMem_of_card_lt_card (bound.trans_lt ((Nat.mul_lt_mul_of_pos_left lt (by decide:0 < 3)).trans_le deg))
 obtain ⟨yt,yp,yc⟩:=mem_filter.mp hy
 have same {A:Type} [DecidableEq A] (P:Bool→Finset A) (apart:Disjoint (P false) (P true))
     {i j:I} {a:A} (x:a∈P (label i)) (y:a∈P (label j)):label i=label j:=by
   cases ei:label i <;> cases ej:label j <;> simp_all [Finset.disjoint_left]
 refine ⟨y,yt,?_,yc,?_⟩
 · intro used
   obtain ⟨i,hi,eq⟩:=mem_image.mp used
   have eq':=same Y yd (i:=i) (j:=u) (eq ▸ h.target i hi) yt
   exact safe (mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,eq'⟩,eq⟩))
 · intro used
   obtain ⟨i,hi,eq⟩:=mem_image.mp used
   have eq':=same D dd (i:=i) (j:=u) (eq ▸ h.palette i hi) yc
   exact safe (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,eq'⟩,eq⟩,
     mem_filter.mpr ⟨mem_univ _,yp,rfl⟩⟩))
omit [Fintype I] in
private theorem grow {n:ℕ} (hn:0 < n) (T:SimpleGraph I) (S:Finset I) (label:I→Bool)
   (Y:Bool→Finset (Host n)) (D:Bool→Finset (Fin n)) (h:Partial hn T S label Y D)
   (u p:I) (us:u∉S) (only:∀ j∈S,T.Adj u j→j=p)
   (y:Host n) (yt:y∈Y (label u)) (yu:y∉S.image h.f)
   (yc:nd n hn (h.f p) y∈D (label u)) (cu:nd n hn (h.f p) y∉S.image h.shade) :
   Nonempty (Partial hn T (insert u S) label Y D):=by
 classical
 let k:=nd n hn (h.f p) y
 have inject {A:Type} [DecidableEq A] (f:I→A) (a:A) (inj:Set.InjOn f (S:Set I)) (abs:a∉S.image f) :
     Set.InjOn (Function.update f u a) (insert u S:Finset I):=by
   intro i hi j hj eq
   have outside (z) (hz:z∈S):f z≠a:=fun e => abs (mem_image.mpr ⟨z,hz,e⟩)
   rcases mem_insert.mp hi with rfl|hsi <;> rcases mem_insert.mp hj with rfl|hsj
   · rfl
   · have ne:j≠i:=by grind
     exact (outside j hsj (by simpa [Function.update_of_ne ne] using eq.symm)).elim
   · have ne:i≠j:=by grind
     exact (outside i hsi (by simpa [Function.update_of_ne ne] using eq)).elim
   · exact inj hsi hsj (by simpa [Function.update_of_ne (show i≠u by grind) ,
       Function.update_of_ne (show j≠u by grind)] using eq)
 refine ⟨⟨Function.update h.f u y,Function.update h.shade u k,Function.update h.parent u p,
   inject _ _ h.inj yu,inject _ _ h.cinj cu,?_,?_,?_⟩⟩
 · intro i hi
   rcases mem_insert.mp hi with rfl|hi
   · simpa using yt
   · simpa [Function.update_of_ne (show i≠u by grind)] using h.target i hi
 · intro i hi
   rcases mem_insert.mp hi with rfl|hi
   · simpa using yc
   · simpa [Function.update_of_ne (show i≠u by grind)] using h.palette i hi
 · intro i hi j hj adj
   rcases mem_insert.mp hi with rfl|hsi <;> rcases mem_insert.mp hj with rfl|hsj
   · exact (T.loopless.irrefl _ adj).elim
   · left
     have jp:=only j hsj adj
     simp [Function.update_of_ne (show j≠i by grind),← jp,k,nd_symm hn y]
   · right
     have ip:=only i hsi adj.symm
     simp [Function.update_of_ne (show i≠j by grind),← ip,k,nd_symm hn y]
   · simpa [Function.update_of_ne (show i≠u by grind),Function.update_of_ne (show j≠u by grind)]
       using h.edge i hsi j hsj adj
theorem embed {n:ℕ} (hn:0 < n) (T:SimpleGraph I) (forest:T.IsAcyclic) (label:I→Bool)
   (Y:Bool→Finset (Host n)) (D:Bool→Finset (Fin n))
   (yd:Disjoint (Y false) (Y true)) (dd:Disjoint (D false) (D true))
   (deg:∀ b x,3*(univ.filter (fun i => label i=b)).card ≤
     ((Y b).filter (fun y => y≠x∧nd n hn x y∈D b)).card) :
   ∃ f:I ↪ Host n,(∀ i,f i∈Y (label i))∧Rainbow (nd n hn) f T.Adj ∧
     ∀ i j,T.Adj i j→nd n hn (f i) (f j)∈D false∪D true:=by
 classical
 have make (S:Finset I):Nonempty (Partial hn T S label Y D):=by
   induction S using Finset.strongInductionOn with
   | _ S ih =>
     rcases S.eq_empty_or_nonempty with rfl|ne
     · exact ⟨⟨fun _ => 0,fun _ => ⟨0,hn⟩,id,by simp,by simp,by simp,by simp,by simp⟩⟩
     obtain ⟨u,hu,p,only⟩:=peel T forest S ne
     let S':=S.erase u
     have us:u∉S':=Finset.notMem_erase u S
     let h:=(ih S' (erase_ssubset hu)).some
     obtain ⟨y,yt,yu,yc,cu⟩:=fresh hn T S' label Y D yd dd h u p us (deg _ _)
     simpa [S',hu] using grow hn T S' label Y D h u p us (fun j hj => only j (mem_of_mem_erase hj)) y yt yu yc cu
 let h:=(make univ).some
 let f:I ↪ Host n:=⟨h.f,fun _ _ eq => h.inj (mem_univ _) (mem_univ _) eq⟩
 have one (i j:I) (edge:T.Adj i j) :
     (h.parent i=j∧nd n hn (f i) (f j)=h.shade i) ∨ (h.parent j=i∧nd n hn (f i) (f j)=h.shade j):=by
   rcases h.edge i (mem_univ _) j (mem_univ _) edge with a|⟨a,b⟩
   · exact .inl a
   · exact .inr ⟨a,(nd_symm hn _ _).trans b⟩
 have inj:Function.Injective h.shade:=fun _ _ eq => h.cinj (mem_univ _) (mem_univ _) eq
 refine ⟨f,fun i => h.target i (mem_univ _),?_,?_⟩
 · intro i j k l ij kl eq
   rcases one i j ij with ⟨p,c⟩|⟨p,c⟩ <;> rcases one k l kl with ⟨q,d⟩|⟨q,d⟩ <;>
     have id:=inj (c.symm.trans (eq.trans d)) <;> grind
 · intro i j e
   have sub (k):h.shade k∈D false∪D true:=by
     have m:=h.palette k (mem_univ _)
     cases hb:label k <;> simp [hb] at m <;> simp [m]
   rcases one i j e with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] <;> exact sub _
end KSmalF

namespace KSmalTR
open Finset Filter KRese KCoup KFiniL KThin KCyclP
 KRandS KExacR KSmalTO
structure Prepared {n:ℕ} (hn:0 < n) (A B D:Field n) (q p b ν:ℝ):Prop where
 ordinary:∀ v,(q/4)*(p*(1-b))*n≤ ((KDegr.available (nd n hn) B v).card:ℝ)
 special:∀ v,(q/4)*(p*b)*n≤ ((KDegr.available (nd n hn) D v).card:ℝ)
 sparse:∀ d,((edges (nd n hn) (verts D) (verts A) d).card:ℝ)≤ ν*n/2
theorem degree {n:ℕ} (hn:0 < n) {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ)
   (Y:Ω→Field n) (c a:ℝ) (c0:0≤ c) (c1:c≤ 1) (a0:0≤ a) (a1:a≤ 1)
   (h:HasLaw ρ Y (rates c a)) :
   prob ρ (fun w => ∃ v,((KDegr.available (nd n hn) (Y w) v).card:ℝ) < c*a*n) ≤
     (2*(n:ℝ)+1)*(2*Real.exp (-(c*a*n)/8)):=by
 rw [h (fun z => ∃ v,((KDegr.available (nd n hn) z v).card:ℝ) < c*a*n)]
 simpa using KDegr.degrees_failure (nd n hn) (nd_two hn) c a c0 a0 c1 a1
theorem three {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (A B C E:Ω→Prop) (sub:∀ w,E w→A w ∨ B w ∨ C w) :
   prob ρ E≤ prob ρ A+prob ρ B+prob ρ C:=by
 calc
   _≤ prob ρ A+prob ρ (fun w => B w ∨ C w):=KFiniL.prob_le_union ρ nn sub
   _≤ _:=by
     rw [add_assoc]
     exact add_le_add (le_refl _) (KFiniL.prob_union ρ nn B C)
end KSmalTR

namespace KSmalC
open Finset KRese KCoup KCyclP KRandS KCoreL
 KExacR KCondR KThin KSmalTR
variable {I:Type*} [Fintype I] [DecidableEq I]
def designated (label:I→Bool):=univ.filter (fun i => label i=true)
def Copy {n:ℕ} (hn:0 < n) (T:SimpleGraph I) (label:I→Bool) (A:Field n) (X:Finset (Host n)):Prop :=
 ∃ f:I ↪ Host n,(designated label).image f=X∧(∀ i,f i∈verts A) ∧
   Rainbow (nd n hn) f T.Adj∧∀ i j,T.Adj i j→nd n hn (f i) (f j)∈rainbowPool A
private theorem exterior {n:ℕ} (hn:0 < n) (X Y A:Finset (Host n)) (sub:X⊆Y) (s:ℝ)
   (sz:s≤ (X.card:ℝ)) (sparse:∀ d,((edges (nd n hn) Y A d).card:ℝ)≤ s) :
   Replete hn X (univ \ A) s:=by
 intro d
 let c:=nd n hn
 let E:=edges c X univ d
 have inside:E.filter (fun e => e.2∈A)⊆edges c Y A d:=by
   intro e he
   obtain ⟨base,a⟩:=mem_filter.mp he
   obtain ⟨hp,k⟩:=mem_filter.mp base
   exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp hp).1,a⟩,k⟩
 have outside:E.filter (fun e => e.2∉A)=edges c X (univ \ A) d:=by
   ext e; simp only [E,edges,mem_filter,mem_product,mem_sdiff,mem_univ,true_and,and_true]; tauto
 have eq:=card_filter_add_card_filter_not (s:=E) (fun e => e.2∈A)
 rw [outside] at eq
 have full:E.card=2*X.card:=KInduET.from_count hn X d
 have cr:((E.filter (fun e => e.2∈A)).card:ℝ)+(edges c X (univ \ A) d).card=2*X.card:=by exact_mod_cast eq.trans full
 linarith [show ((E.filter (fun e => e.2∈A)).card:ℝ)≤ (edges c Y A d).card by exact_mod_cast card_le_card inside,sparse d]
theorem embed {n:ℕ} (hn:0 < n) (T:SimpleGraph I) (forest:T.IsAcyclic) (label:I→Bool)
   (A m:Field n) (q p b ν:ℝ) (prep:Prepared hn A (masked false A m) (masked true A m) q p b ν)
   (small:3*((univ.filter (fun i => label i=false)).card:ℝ)≤ (q/4)*(p*(1-b))*n)
   (design:3*((designated label).card:ℝ)≤ (q/4)*(p*b)*n) (enough:ν*n/2≤ ((designated label).card:ℝ)) :
   ∃ X,Copy hn T label A X∧Replete hn X (univ \ verts A) (ν*n/2):=by
 classical
 let Y (flag:Bool):=verts (masked flag A m)
 let D (flag:Bool):=rainbowPool (masked flag A m)
 have apart {J:Type} [Fintype J] [DecidableEq J] (j:J→Fin n ⊕ Host n) :
     Disjoint (bitSet (fun u => masked false A m (j u))) (bitSet (fun u => masked true A m (j u))):=by
   apply disjoint_left.mpr
   intro i hi hj
   have f:=(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).2
   have t:=(Bool.and_eq_true_iff.mp (mem_filter.mp hj).2).2
   cases eq:m (j i) <;> simp [eq] at f t
 have avail (flag x):(Y flag).filter (fun y => y≠x∧nd n hn x y∈D flag) =
     KDegr.available (nd n hn) (masked flag A m) x:=by
   ext y; simp [Y,D,verts,bitSet,rainbowPool,KDegr.available]; tauto
 obtain ⟨f,position,rainbow,col⟩:=KSmalF.embed hn T forest label Y D (apart Sum.inr) (apart Sum.inl)
   (fun flag x => by
     rw [avail]
     cases flag
     · exact_mod_cast small.trans (prep.ordinary x)
     · exact_mod_cast design.trans (prep.special x))
 let X:=(designated label).image f
 have sub:X⊆Y true:=by
   intro y hy
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
   simpa [(mem_filter.mp hi).2] using position i
 have size:X.card=(designated label).card:=card_image_of_injective _ f.injective
 have under {J:Type} [Fintype J] [DecidableEq J] (j:J→Fin n ⊕ Host n) (flag) :
     bitSet (fun k => masked flag A m (j k))⊆bitSet (fun k => A (j k)):=fun i hi =>
   mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
 refine ⟨X,⟨f,rfl,fun i => under Sum.inr _ (position i),rainbow,fun i j h => ?_⟩,
   exterior hn X (Y true) (verts A) sub (ν*n/2) (by simpa only [size] using enough) prep.sparse⟩
 exact (union_subset (under Sum.inl false) (under Sum.inl true)) (col i j h)
end KSmalC

namespace KSmalTS
open Finset Filter KRese KCoup KFiniL KThin KCyclP
 KExacR KCondR KSmalTR KSmalC KReseE
theorem union {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (E A B:Ω→Prop) (sub:∀ w,E w→A w ∨ B w):prob ρ E≤ prob ρ A+prob ρ B:=KFiniL.prob_le_union ρ nn sub
end KSmalTS

namespace KSmalTL
open Finset Filter KRese KCoup KFiniL KThin KCyclP
 KExacR KSmalC KCondR KReseE
abbrev Space (n:ℕ):=((Field n × Field n) × Field n) × Field n
def minus {n:ℕ} (w z:Field n) (i):=w i && !(z i)
structure Success {n:ℕ} (hn:0 < n) {I:Type*} [Fintype I] [DecidableEq I]
   (T:SimpleGraph I) (label:I→Bool) (U W:Field n) (s:ℝ):Prop where
 exists_copy:∃ X,Copy hn T label (minus U W) X∧Replete hn X (verts W) s
end KSmalTL

namespace KFiniC
open Finset KFiniL
variable {Ω Λ A:Type*} [Fintype Ω] [Fintype Λ] [DecidableEq A]
omit [DecidableEq A] in
private theorem point (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (X:Ω→A) (w:Ω) :
   ρ w≤ prob ρ (fun v => X v=X w):=by
 classical
 unfold prob
 apply le_trans _ (single_le_sum (fun v _ => ?_) (mem_univ w))
 · simp
 · split <;> simp [nn]
theorem glue (ρ:Ω→ℝ) (σ:Λ→ℝ) (nn:∀ w,0≤ ρ w) (pos:∀ z,0≤ σ z)
   (X:Ω→A) (Y:Λ→A)
   (identical:∀ a,prob ρ (fun w => X w=a)=prob σ (fun z => Y z=a)) :
   ∃ θ:Ω × Λ→ℝ,(∀ w,0≤ θ w) ∧
     (∀ E,prob θ (fun w => E w.1)=prob ρ E)∧(∀ E,prob θ (fun w => E w.2)=prob σ E) ∧
     ∀ w,X w.1≠Y w.2→θ w=0:=by
 classical
 let m a:=prob ρ (fun w => X w=a)
 let θ (w:Ω × Λ):=if X w.1=Y w.2 then ρ w.1*σ w.2/m (X w.1) else 0
 have row (w):(∑ z,θ (w,z))=ρ w:=by
   have eq:(∑ z,θ (w,z))=(ρ w/m (X w))*m (X w):=by
     apply Eq.trans _ (congrArg (fun a => (ρ w/m (X w))*a) (identical (X w)).symm)
     unfold prob; rw [mul_sum]
     apply sum_congr rfl
     intro z _
     by_cases e:X w=Y z
     · simp only [θ,e,if_true]; ring
     · simp [θ,e,Ne.symm e]
   rw [eq]
   by_cases zero:m (X w)=0
   · have h:=point ρ nn X w
     change ρ w≤ m (X w) at h
     simp [zero,le_antisymm (h.trans_eq zero) (nn w)]
   · exact div_mul_cancel₀ _ zero
 have col (z):(∑ w,θ (w,z))=σ z:=by
   have eq:(∑ w,θ (w,z))=(σ z/m (Y z))*m (Y z):=by
     unfold m prob; rw [mul_sum]
     apply sum_congr rfl
     intro w _
     by_cases e:X w=Y z
     · dsimp only [θ,m,prob]; rw [if_pos e,if_pos e,e]; ring
     · simp [θ,e]
   rw [eq]
   by_cases zero:m (Y z)=0
   · have h:=(point σ pos Y z).trans_eq (identical _).symm
     change σ z≤ m (Y z) at h
     simp [zero,le_antisymm (h.trans_eq zero) (pos z)]
   · exact div_mul_cancel₀ _ zero
 refine ⟨θ,fun w => ?_,fun E => ?_,fun E => ?_,fun w ne => if_neg ne⟩
 · dsimp only [θ]; split
   · exact div_nonneg (mul_nonneg (nn _) (pos _)) ((nn _).trans (point ρ nn X _))
   · rfl
 · unfold prob; rw [Fintype.sum_prod_type]
   apply sum_congr rfl
   intro w _
   by_cases e:E w <;> simp [e,row]
 · unfold prob; rw [Fintype.sum_prod_type,sum_comm]
   apply sum_congr rfl
   intro z _
   by_cases e:E z <;> simp [e,col]
end KFiniC

namespace KPresST
open Finset Filter KRese KCoup KFiniL KCyclP
 KExacR KSmalC KSmalTL
theorem support_congr {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (E F:Ω→Prop)
   (eq:∀ w,ρ w≠0→(E w ↔ F w)):prob ρ E=prob ρ F:=by
 classical
 unfold prob; apply sum_congr rfl
 intro w _
 by_cases z:ρ w=0
 · simp [z]
 · simp_rw [eq w z]
end KPresST

namespace KSmalTRF
open Finset KRese KCoup KFiniL KThin KCyclP
 KRandS KExacR KSmalTO KSmalTR
theorem prepared (q p b ν:ℝ) (q0:0 < q) (q1:q≤ 1) (p0:0 < p) (p1:p≤ 1)
   (b0:0 < b) (b1:b < 1) (ν0:0 < ν) (ν1:ν≤ 1) (room:6*b*p^2≤ ν/4)
   {n:ℕ} (hn:0 < n) {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (norm:(∑ w,ρ w)=1) (A:Ω→Field n) (law:HasLaw ρ A (rates (q/2) p)) :
   prob (extend ρ (rates (1/2) b)) (fun w => ¬Prepared hn (A w.1) (masked false (A w.1) w.2)
     (masked true (A w.1) w.2) q p b ν) ≤
     (2*(n:ℝ)+1)*(2*Real.exp (-((q/4)*(p*(1-b))*n)/8))+
     (2*(n:ℝ)+1)*(2*Real.exp (-((q/4)*(p*b)*n)/8))+4*n*Real.exp (-ν^2*n/12288):=by
 let δ:=ν/8
 let t:=ν/768
 have t0:0 < t:=by dsimp [t]; positivity
 have t4:t*4≤ 1:=by dsimp [t]; linarith
 have ts:96*t≤ δ:=by dsimp [t,δ]; linarith
 let z:=Real.exp (-t*δ/2)
 classical
 let mask:Fin n ⊕ Host n→ℝ:=rates (1/2) b
 let ρ':=extend ρ mask
 let B (w:Ω × Field n):=masked false (A w.1) w.2
 let D (w:Ω × Field n):=masked true (A w.1) w.2
 have bl:HasLaw ρ' B (rates (q/4) (p*(1-b))):=by
   have eq:(fun i => rates (K:=Fin n) (V:=Host n) (q/2) p i*(1-mask i))=rates (q/4) (p*(1-b)):=by
     funext i; cases i
     · dsimp [rates,mask]; ring
     · rfl
   simpa only [Bool.false_eq_true,↓reduceIte,eq] using thin_law ρ A (rates (q/2) p) mask law false
 have dl:HasLaw ρ' D (rates (q/4) (p*b)):=by
   have eq:(fun i => rates (K:=Fin n) (V:=Host n) (q/2) p i*mask i)=rates (q/4) (p*b):=by
     funext i; cases i
     · dsimp [rates,mask]; ring
     · rfl
   simpa only [↓reduceIte,eq] using thin_law ρ A (rates (q/2) p) mask law true
 let Low (Y:Ω × Field n→Field n) (s:ℝ) (w:Ω × Field n) :=
   ∃ v,((KDegr.available (nd n hn) (Y w) v).card:ℝ) < (q/4)*s*n
 have lb:=degree hn ρ' B _ _ (by positivity) (by linarith)
   (by positivity) ((mul_le_mul_of_nonneg_left (show 1-b≤ 1 by linarith) p0.le).trans (by simpa using p1)) bl
 have ld:=degree hn ρ' D _ _ (by positivity) (by linarith)
   (by positivity) ((mul_le_mul_of_nonneg_left b1.le p0.le).trans (by simpa using p1)) dl
 let heavy (d:Fin n) (w:Ω × Field n):=ν*n/2 < ((edges (nd n hn) (verts (D w)) (verts (A w.1)) d).card:ℝ)
 have nn' (w:Ω × Field n):0≤ ρ' w:=mul_nonneg (nn _) (weight_nonneg mask
   (fun i => by cases i <;> first | exact b0.le | norm_num [mask,rates])
   (fun i => by cases i <;> first | exact b1.le | norm_num [mask,rates]) _)
 have nr:1≤ (n:ℝ):=by exact_mod_cast hn
 have limit (d):prob ρ' (heavy d)≤ 4*z^n:=by
   apply le_trans (prob_mono ρ' nn' ?_) ((single hn ρ nn norm A (q/2) p (1/2) b t (δ*n) p0.le p1
     (by norm_num) (by norm_num) b0.le b1.le t0.le t4 law d).trans ?_)
   · intro w large
     apply lt_of_le_of_lt _ large
     change b*p^2*(2*(2*(n:ℝ)+1))+(1+b)*(δ*n)≤ ν*n/2
     dsimp [δ]
     nlinarith [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) n),
       mul_nonneg (mul_nonneg b0.le (sq_nonneg p)) (sub_nonneg.mpr nr),
       mul_nonneg (sub_nonneg.mpr b1.le) (mul_nonneg ν0.le (Nat.cast_nonneg (α:=ℝ) n))]
   · rw [show z^n=Real.exp (n*(-t*δ/2)) by rw [Real.exp_nat_mul]]
     apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
     nlinarith [mul_nonneg (sub_nonneg.mpr nr) (sq_nonneg t),
       mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ts)) (Nat.cast_nonneg (α:=ℝ) n)]
 have uni:=union_bound univ ρ' (fun w _ => nn' w) univ heavy _ (fun d _ => limit d)
 have hv:prob ρ' (fun w => ∃ d,heavy d w)≤ (n:ℝ)*(4*z^n):=by
   simp only [card_univ,Fintype.card_fin] at uni
   apply le_trans _ uni
   unfold prob
   apply sum_le_sum
   intro w _
   by_cases h:∃ d,heavy d w <;> simp [h]
 apply le_trans (three ρ' nn' (Low B (p*(1-b))) (Low D (p*b)) (fun w => ∃ d,heavy d w) _ ?_) _
 · intro w fail
   by_contra! no
   exact fail ⟨fun v => le_of_not_gt (fun h => no.1 ⟨v,h⟩),
     fun v => le_of_not_gt (fun h => no.2.1 ⟨v,h⟩),fun d => le_of_not_gt (fun h => no.2.2 d h)⟩
 · have zpow:z^n=Real.exp (-ν^2*n/12288):=by
     rw [show z^n=Real.exp (n*(-t*δ/2)) by rw [Real.exp_nat_mul]]
     congr 1
     dsimp [t,δ]
     ring
   rw [zpow] at hv
   linarith
end KSmalTRF

namespace KReplF
open Finset KRese KCyclP KFiniL KCondR
theorem fraction (p ξ:ℝ) (p0:0 < p) (p1:p≤ 1) (ξ0:0 < ξ) (ξ1:ξ≤ 1)
   {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (rich:Replete hn X Z (ξ*n)) :
   prob (bitMass p) (fun w => ¬Replete hn X (Z∩bitSet w) ((p*ξ/2)*n)) ≤
     2*n*Real.exp (-(p*ξ)^2*n/768):=by
 let t:=p*ξ/192
 have t0:0≤ t:=by dsimp [t]; positivity
 have product:p*ξ≤ 1:=(mul_le_mul p1 ξ1 ξ0.le (by norm_num)).trans (by norm_num)
 have t4:t*4≤ 1:=by dsimp [t]; linarith
 have h:=loss hn X Z (ξ*n) p t ((p*ξ)*n/2) p0.le p1 t0 t4 rich
 rw [show p*(ξ*n)-(p*ξ)*n/2=(p*ξ/2)*n by ring] at h
 apply h.trans
 have nr:1≤ (n:ℝ):=by exact_mod_cast hn
 have bound:Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*((p*ξ)*n/2)) ≤
     Real.exp (-(p*ξ)^2*n/768):=by
   apply Real.exp_le_exp.mpr
   have h:=mul_nonneg (show 0≤ (n:ℝ)-1 by linarith) (sq_nonneg (p*ξ))
   dsimp [t]
   nlinarith only [h]
 nlinarith only [mul_le_mul_of_nonneg_left bound (show (0:ℝ)≤ 2*n by positivity)]
end KReplF

namespace KSmalTSF
open Finset KRese KCoup KFiniL KThin KCyclP
 KExacR KCondR KSmalTR KSmalC KReseE
theorem start (q p b ν k l:ℝ) (q0:0 < q) (q1:q≤ 1) (p0:0 < p) (p1:p≤ 1)
   (b0:0 < b) (b1:b < 1) (ν0:0 < ν) (k0:0≤ k) (k1:k≤ 1) (l0:0 < l) (l1:l≤ 1)
   (ν1:ν≤ 1) (room:6*b*p^2≤ ν/4)
   {n:ℕ} (hn:0 < n):∀ {I:Type*} [Fintype I] [DecidableEq I]
     (T:SimpleGraph I),T.IsAcyclic→∀ label:I→Bool,
     3*((univ.filter (fun i => label i=false)).card:ℝ)≤ (q/4)*(p*(1-b))*n →
     3*((designated label).card:ℝ)≤ (q/4)*(p*b)*n→ν*n/2≤ ((designated label).card:ℝ) →
     ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w) →
     ∀ A:Ω→Field n,HasLaw ρ A (rates (q/2) p) →
     let ρ₁:=extend ρ (rates (K:=Fin n) (V:=Host n) (1/2) b)
     let ρ₂:=extend ρ₁ (rates (K:=Fin n) (V:=Host n) k l)
     let W (w:(Ω × Field n) × Field n):=masked true (flip (A w.1.1)) w.2
     prob ρ₂ (fun w => ¬∃ X,Copy hn T label (A w.1.1) X∧Replete hn X (verts (W w)) ((l*ν/4)*n)) ≤
       (2*(n:ℝ)+1)*(2*Real.exp (-((q/4)*(p*(1-b))*n)/8))+
       (2*(n:ℝ)+1)*(2*Real.exp (-((q/4)*(p*b)*n)/8))+4*n*Real.exp (-ν^2*n/12288)+
         2*n*Real.exp (-(l*(ν/2))^2*n/768):=by
 intro I _ _ T forest label small design enough Ω _ ρ nn A law ρ₁ ρ₂ W
 classical
 let Prep (w:Ω × Field n):=Prepared hn (A w.1) (masked false (A w.1) w.2) (masked true (A w.1) w.2) q p b ν
 have fail:=KSmalTRF.prepared q p b ν q0 q1 p0 p1 b0 b1 ν0 ν1 room hn ρ nn (norm ρ A _ law) A law
 have select (w:Ω × Field n):∃ X,Prep w→ Copy hn T label (A w.1) X ∧
     Replete hn X (univ \ verts (A w.1)) (ν*n/2):=by
   by_cases h:Prep w
   · obtain ⟨X,x⟩:=KSmalC.embed hn T forest label _ _ q p b ν h small design enough
     exact ⟨X,fun _ => x⟩
   · exact ⟨∅,by simp [h]⟩
 choose X ok using select
 let Lost (w:(Ω × Field n) × Field n):=Prep w.1∧¬Replete hn (X w.1) (verts (W w)) ((l*ν/4)*n)
 have nn₁ (w:Ω × Field n):0≤ ρ₁ w:=mul_nonneg (nn _) (weight_nonneg _
   (fun i => by cases i <;> first | exact b0.le | norm_num [rates])
   (fun i => by cases i <;> first | exact b1.le | norm_num [rates]) _)
 have nn₂ (w:(Ω × Field n) × Field n):0≤ ρ₂ w:=mul_nonneg (nn₁ _) (weight_nonneg _
   (fun i => by cases i <;> first | exact k0 | exact l0.le) (fun i => by cases i <;> first | exact k1 | exact l1) _)
 have remain (w:Ω × Field n) (m:Field n):verts (W (w,m)) =
     (univ \ verts (A w.1))∩bitSet (fun i => m (.inr i)):=by
   ext i; simp [W,verts,bitSet,KReseE.flip,masked]
 have cost:prob ρ₂ Lost≤ 2*n*Real.exp (-(l*(ν/2))^2*n/768):=by
   apply KSmalTO.average ρ₁ nn₁ (norm ρ₁ _ _ (lift_law ρ (rates (K:=Fin n) (V:=Host n) (1/2) b) A _ law))
     (rates k l) (fun w m => Lost (w,m)) (2*n*Real.exp (-(l*(ν/2))^2*n/768))
   intro w
   by_cases h:Prep w
   · let Z:=univ \ verts (A w.1)
     let E (m:Host n→Bool):=¬Replete hn (X w) (Z∩bitSet m) ((l*ν/4)*n)
     have eq (m:Field n):Lost (w,m) ↔ E (fun i => m (.inr i)):=by
       dsimp only [Lost,E,Z]; rw [remain]; simp only [h,true_and]
     simp_rw [eq]
     apply (KSmalTO.vertex_law (K:=Fin n) k l E).le.trans
     have rich:=(ok w h).2
     have r:=KReplF.fraction l (ν/2) l0 l1 (by positivity) (by linarith) hn (X w) Z (by simpa only [show ν/2*(n:ℝ)=ν*n/2 by ring] using rich)
     simpa only [show l*(ν/2)/2=l*ν/4 by ring] using r
   · simp only [Lost,h,false_and,not_false_eq_true,mass,if_false,sum_const_zero]; positivity
 apply le_trans (KSmalTS.union ρ₂ nn₂ _ (fun w => ¬Prep w.1) Lost ?_) _
 · intro w bad
   by_cases h:Prep w.1
   · right; refine ⟨h,fun keep => bad ⟨X w.1,(ok _ h).1,keep⟩⟩
   · exact .inl h
 · have m:=marginal ρ₁ (rates (K:=Fin n) (V:=Host n) k l) (fun w => ¬Prep w)
   change prob ρ₂ (fun w => ¬Prep w.1)=_ at m
   linarith
end KSmalTSF

namespace KSmalTLF
open Finset KRese KCoup KFiniL KThin KCyclP
 KExacR KSmalC KCondR KReseE KSmalTL
theorem start (q ν:ℝ) (q0:0 < q) (q1:q≤ 1) (ν0:0 < ν) (νq:ν≤ q^2/65536)
   {n:ℕ} (hn:0 < n):∀ {I:Type*} [Fintype I] [DecidableEq I]
     (T:SimpleGraph I),T.IsAcyclic→∀ label:I→Bool,
     (Fintype.card I:ℝ)≤ (q^2/65536)*n →
     ν*n/2≤ ((designated label).card:ℝ)→((designated label).card:ℝ)≤ ν*n →
     ∃ (ρ:Space n→ℝ) (U W:Space n→Field n),(∀ w,0≤ ρ w)∧(∑ w,ρ w)=1 ∧
       HasLaw ρ U (rates q q)∧HasLaw ρ W (rates (q/2) (q/2)) ∧
       (∀ w,bitSet (W w)⊆bitSet (U w)) ∧
       prob ρ (fun w => ¬Success hn T label (U w) (W w) ((q*ν/8)*n))≤ (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768):=by
 let p:=q/512
 let b:=16*ν/(p*q)
 let k:=(q/2)/(1-q/2)
 let l:=(q/2)/(1-p)
 let h:=(q/2-p)/(1-(p+q/2))
 have p0:0 < p:=by dsimp [p]; positivity
 have p1:p < 1:=by dsimp [p]; linarith
 have b0:0 < b:=by dsimp [b]; positivity
 have b8:b≤ 1/8:=by apply (div_le_iff₀ (mul_pos p0 q0)).mpr; dsimp [p]; nlinarith
 have b1:b < 1:=by linarith
 have bp:b*(p*q)=16*ν:=by dsimp [b]; field_simp
 have kden:0 < 1-q/2:=by linarith
 have lden:0 < 1-p:=by linarith
 have hden:0 < 1-(p+q/2):=by dsimp [p]; linarith
 have k0:0≤ k:=div_nonneg (by positivity) kden.le
 have k1:k≤ 1:=(div_le_one kden).mpr (by linarith)
 have l0:0 < l:=div_pos (by positivity) lden
 have l1:l≤ 1:=(div_le_one lden).mpr (by dsimp [p]; linarith)
 have h0:0≤ h:=div_nonneg (by dsimp [p]; linarith) hden.le
 have h1:h≤ 1:=(div_le_one hden).mpr (by linarith)
 have kk:(1-q/2)*k=q/2:=by rw [mul_comm]; exact (eq_div_iff kden.ne').mp rfl
 have ll:(1-p)*l=q/2:=by dsimp [l]; field_simp [lden.ne']
 have hh:(1-(p+q/2))*h=q/2-p:=by rw [mul_comm]; exact (eq_div_iff hden.ne').mp rfl
 have lq:q/2≤ l:=by nlinarith [mul_nonneg p0.le l0.le]
 have room:6*b*p^2≤ ν/4:=by
   have eq:512*(b*p^2)=16*ν:=by rw [← bp]; dsimp [p]; ring
   linarith
 have ν1:ν≤ 1:=by linarith [pow_le_one₀ q0.le q1 (n:=2)]
 intro I _ _ T forest label small lo hi
 classical
 let A:=Field n
 let r₀:Fin n ⊕ Host n→ℝ:=rates (q/2) p
 let r₁:Fin n ⊕ Host n→ℝ:=rates (1/2) b
 let r₂:Fin n ⊕ Host n→ℝ:=rates k l
 let r₃:Fin n ⊕ Host n→ℝ:=rates 0 h
 let ρ₀:=weight r₀
 let ρ₁:=extend ρ₀ r₁
 let ρ₂:=extend ρ₁ r₂
 let ρ₃:=extend ρ₂ r₃
 let W (w:(A × A) × A):=masked true (KReseE.flip w.1.1) w.2
 let U₂ (w:(A × A) × A):=addField w.1.1 w.2
 let U (w:Space n):=addField (U₂ w.1) w.2
 have nn₀ (w):0≤ ρ₀ w:=weight_nonneg r₀ (fun i => by cases i <;> first | exact p0.le | dsimp [r₀,rates]; positivity)
   (fun i => by cases i <;> first | exact p1.le | dsimp [r₀,rates]; linarith) w
 have nn₁ (w:A × A):0≤ ρ₁ w:=mul_nonneg (nn₀ _) (weight_nonneg r₁
   (fun i => by cases i <;> first | exact b0.le | norm_num [r₁,rates])
   (fun i => by cases i <;> first | exact b1.le | norm_num [r₁,rates]) _)
 have nn₂ (w:(A × A) × A):0≤ ρ₂ w:=mul_nonneg (nn₁ _) (weight_nonneg r₂
   (fun i => by cases i <;> first | exact k0 | exact l0.le) (fun i => by cases i <;> first | exact k1 | exact l1) _)
 have nn₃ (w:Space n):0≤ ρ₃ w:=mul_nonneg (nn₂ _) (weight_nonneg r₃
   (fun i => by cases i <;> first | exact h0 | exact le_rfl) (fun i => by cases i <;> first | exact h1 | exact zero_le_one) _)
 have law₀:HasLaw ρ₀ id r₀:=fun _ => rfl
 have law₁:=lift_law ρ₀ r₁ id r₀ law₀
 have eqW:(fun i => (1-r₀ i)*r₂ i)=rates (q/2) (q/2):=by
   funext i; cases i <;> first | exact kk | exact ll
 have eqU:(fun i => r₀ i+(1-r₀ i)*r₂ i)=rates q (p+q/2):=by
   funext i; cases i <;> dsimp [rates,r₀,r₂] <;> first | linarith only [kk] | rw [ll]
 obtain ⟨wl,ul⟩:=supplement ρ₁ _ r₀ r₂ law₁
 rw [eqW] at wl
 rw [eqU] at ul
 change HasLaw ρ₂ W _ at wl
 change HasLaw ρ₂ U₂ _ at ul
 have lawU:=(supplement ρ₂ U₂ (rates q (p+q/2)) r₃ ul).2
 have eqU':(fun i => rates q (p+q/2) i+(1-rates q (p+q/2) i)*r₃ i)=rates q q:=by
   funext i; cases i with
   | inl _ => simp [rates,r₃]
   | inr _ => change (p+q/2)+(1-(p+q/2))*h=q; linarith
 rw [eqU'] at lawU
 change HasLaw ρ₃ U _ at lawU
 refine ⟨ρ₃,U,fun w => W w.1,nn₃,norm _ _ _ lawU,lawU,lift_law ρ₂ r₃ W _ wl,?_,?_⟩
 · intro w i wi
   have hm:=(Bool.and_eq_true_iff.mp (mem_filter.mp wi).2).2
   apply mem_filter.mpr
   simp [U,U₂,addField,show w.1.2 i=true by simpa using hm]
 · have ordinary:3*((univ.filter (fun i => label i=false)).card:ℝ)≤ (q/4)*(p*(1-b))*n:=by
     have cnt:((univ.filter (fun i => label i=false)).card:ℝ)≤ Fintype.card I:=by
       exact_mod_cast (card_le_univ _)
     have rate:3*(q^2/65536)≤ (q/4)*(p*(1-b)):=by
       dsimp [p]; nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr b8)]
     linarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) n)]
   have special:3*((designated label).card:ℝ)≤ (q/4)*(p*b)*n:=by
     have rr:(q/4)*(p*b)=4*ν:=by linarith only [show (q/4)*(p*b)=(b*(p*q))/4 by ring,bp]
     rw [rr]; linarith [mul_nonneg ν0.le (Nat.cast_nonneg (α:=ℝ) n)]
   let Fail (w:(A × A) × A):=¬∃ X,Copy hn T label w.1.1 X∧Replete hn X (verts (W w)) ((l*ν/4)*n)
   have bound:=KSmalTSF.start q p b ν k l q0 q1 p0 p1.le b0 b1 ν0 k0 k1 l0 l1 ν1 room
     hn T forest label ordinary special lo ρ₀ nn₀ id law₀
   change prob ρ₂ Fail≤ _ at bound
   have qsq:q^2≤ 1:=pow_le_one₀ q0.le q1
   have νsq:ν^2≤ 1:=pow_le_one₀ ν0.le ν1
   have νsq':ν^2≤ ν:=by simpa using pow_le_pow_of_le_one ν0.le ν1 (show 1≤ 2 by norm_num)
   have scaled:q^2*ν^2≤ ν :=
     (mul_le_mul_of_nonneg_right qsq (sq_nonneg ν)).trans (by simpa using νsq')
   have common:q^2*ν^2/32768≤ q^2/32768:=by
     have z:=mul_le_mul_of_nonneg_left νsq (sq_nonneg q)
     linarith
   have ordinaryRate:q^2/32768≤ ((q/4)*(p*(1-b)))/8:=by
     dsimp [p]
     nlinarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr b8)]
   have specialRate:((q/4)*(p*b))/8=ν/2:=by
     nlinarith only [bp]
   have retainedRate:q^2*ν^2/32768≤ (l*(ν/2))^2/768:=by
     have sqL:=pow_le_pow_left₀ (show 0≤ q/2 by positivity) lq 2
     have z:=mul_le_mul_of_nonneg_right sqL (sq_nonneg ν)
     nlinarith only [z,mul_nonneg (sq_nonneg q) (sq_nonneg ν)]
   let E:=Real.exp (-q^2*ν^2*n/32768)
   have eB:Real.exp (-((q/4)*(p*(1-b))*n)/8)≤ E:=by
     apply Real.exp_le_exp.mpr
     nlinarith only [mul_le_mul_of_nonneg_right (common.trans ordinaryRate) (Nat.cast_nonneg n)]
   have eD:Real.exp (-((q/4)*(p*b)*n)/8)≤ E:=by
     apply Real.exp_le_exp.mpr
     have rate:q^2*ν^2/32768≤ ((q/4)*(p*b))/8:=by rw [specialRate]; linarith
     nlinarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n)]
   have eO:Real.exp (-ν^2*n/12288)≤ E:=by
     apply Real.exp_le_exp.mpr
     have rate:q^2*ν^2/32768≤ ν^2/12288:=by
       nlinarith only [mul_le_mul_of_nonneg_right qsq (sq_nonneg ν),sq_nonneg ν]
     nlinarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n)]
   have eR:Real.exp (-(l*(ν/2))^2*n/768)≤ E:=by
     apply Real.exp_le_exp.mpr
     nlinarith only [mul_le_mul_of_nonneg_right retainedRate (Nat.cast_nonneg n)]
   have errorBound:prob ρ₂ Fail≤ (14*(n:ℝ)+4)*E:=by
     have a:=mul_le_mul_of_nonneg_left eB (show (0:ℝ)≤ 2*(2*n+1) by positivity)
     have b:=mul_le_mul_of_nonneg_left eD (show (0:ℝ)≤ 2*(2*n+1) by positivity)
     have c:=mul_le_mul_of_nonneg_left eO (show (0:ℝ)≤ 4*n by positivity)
     have d:=mul_le_mul_of_nonneg_left eR (show (0:ℝ)≤ 2*n by positivity)
     nlinarith only [bound,a,b,c,d]
   have top:prob ρ₃ (fun w => Fail w.1)≤ (14*(n:ℝ)+4)*E:=(marginal ρ₂ r₃ Fail).trans_le errorBound
   apply le_trans (prob_mono ρ₃ nn₃ ?_) top
   intro w failure yes
   apply failure
   obtain ⟨X,⟨f,im,ys,rainbow,cs⟩,rep⟩:=yes
   have sub (i:Fin n ⊕ Host n) (active:w.1.1.1 i=true):minus (U w) (W w.1) i=true:=by
     simp [minus,U,U₂,W,addField,masked,KReseE.flip,active]
   refine ⟨X,⟨f,im,fun i => mem_filter.mpr ⟨mem_univ _,sub _ (mem_filter.mp (ys i)).2⟩,rainbow,
     fun i j e => mem_filter.mpr ⟨mem_univ _,sub _ (mem_filter.mp (cs i j e)).2⟩⟩,?_⟩
   intro d
   apply le_trans _ (rep d)
   nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr lq) ν0.le) (Nat.cast_nonneg (α:=ℝ) n)]
end KSmalTLF

namespace KPresSTF
open Finset KRese KCoup KFiniL KCyclP
 KExacR KSmalC KSmalTL KPresST KStarCo
theorem prescribed (q ν:ℝ) (q0:0 < q) (q1:q≤ 1) (ν0:0 < ν) (νq:ν≤ q^2/65536)
   {n:ℕ} (hn:0 < n):∀ {I:Type*} [Fintype I] [DecidableEq I]
     (T:SimpleGraph I),T.IsAcyclic→∀ label:I→Bool,
     (Fintype.card I:ℝ)≤ (q^2/65536)*n →
     ν*n/2≤ ((designated label).card:ℝ)→((designated label).card:ℝ)≤ ν*n →
     ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w)→∀ U:Ω→Field n,
     HasLaw ρ U (rates q q) →
     ∃ (θ:Ω × Space n→ℝ) (Z:Ω × Space n→Field n),
       (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E w.1)=prob ρ E) ∧
       HasLaw θ Z (rates (q/2) (q/2))∧(∀ w,bitSet (Z w)⊆bitSet (U w.1)) ∧
       prob θ (fun w => ¬Success hn T label (U w.1) (Z w) ((q*ν/8)*n))≤ (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768):=by
 intro I _ _ T forest label small lo hi Ω _ ρ nn U law
 obtain ⟨σ,P,W,pos,_,pl,wl,sub,ok⟩:=KSmalTLF.start q ν q0 q1 ν0 νq hn T forest label small lo hi
 classical
 obtain ⟨θ,θ0,left,right,off⟩:=KFiniC.glue ρ σ nn pos U P
   (fun a => (law (fun z => z=a)).trans (pl (fun z => z=a)).symm)
 let Z (w:Ω × Space n):Field n:=if U w.1=P w.2 then W w.2 else fun _ => false
 have agree (w:Ω × Space n) (live:θ w≠0):U w.1=P w.2:=by
   by_contra ne; exact live (off w ne)
 refine ⟨θ,Z,θ0,left,?_,?_,?_⟩
 · intro E
   exact (support_congr θ _ (fun w => E (W w.2)) (fun w live => by simp [Z,agree w live])).trans
     ((right _).trans (wl E))
 · intro w
   by_cases e:U w.1=P w.2
   · simpa [Z,e] using sub w.2
   · simp [Z,e,bitSet]
 · apply le_of_eq_of_le _ ok
   apply Eq.trans _ (right (fun z => ¬Success hn T label (P z) (W z) ((q*ν/8)*n)))
   apply support_congr
   intro w live
   simp only [Z,agree w live,if_true]
def Good {n:ℕ} (hn:0 < n) {I:Type*} [Fintype I] [DecidableEq I]
   (T:SimpleGraph I) (label:I→Bool) (U W:Field n) (f:I ↪ Host n) (s:ℝ):Prop :=
 Core hn f T.Adj (verts (minus U W)) (rainbowPool (minus U W)) ∧
   KCondR.Replete hn ((designated label).image f) (verts W) s
theorem select {n:ℕ} (hn:0 < n) {I:Type*} [Fintype I] [DecidableEq I]
   (T:SimpleGraph I) (label:I→Bool) (fallback:I ↪ Host n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (U W:Ω→Field n) (s B:ℝ)
   (bound:prob ρ (fun w => ¬Success hn T label (U w) (W w) s)≤ B) :
   ∃ f:Ω→I ↪ Host n,prob ρ (fun w => ¬Good hn T label (U w) (W w) (f w) s)≤ B:=by
 classical
 have choice (w:Ω):∃ f:I ↪ Host n,Success hn T label (U w) (W w) s →
     Good hn T label (U w) (W w) f s:=by
   by_cases h:Success hn T label (U w) (W w) s
   · obtain ⟨X,⟨f,image,place,rain,pal⟩,rich⟩:=h.exists_copy
     refine ⟨f,fun _ => ⟨⟨rain,place,pal⟩,?_⟩⟩
     rwa [image]
   · exact ⟨fallback,fun yes => (h yes).elim⟩
 choose f valid using choice
 refine ⟨f,(prob_mono ρ nn ?_).trans bound⟩
 intro w no yes
 exact no (valid w yes)
theorem selected (q ν:ℝ) (q0:0 < q) (q1:q≤ 1) (ν0:0 < ν) (νq:ν≤ q^2/65536)
   {n:ℕ} (hn:0 < n) {I:Type*} [Fintype I] [DecidableEq I]
   (T:SimpleGraph I) (forest:T.IsAcyclic) (label:I→Bool)
   (small:(Fintype.card I:ℝ)≤ (q^2/65536)*n)
   (lo:ν*n/2≤ ((designated label).card:ℝ)) (hi:((designated label).card:ℝ)≤ ν*n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (U:Ω→Field n)
   (law:HasLaw ρ U (rates q q)) :
   ∃ (θ:Ω × Space n→ℝ) (Z:Ω × Space n→Field n) (f:Ω × Space n→I ↪ Host n),
     (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E w.1)=prob ρ E) ∧
     HasLaw θ Z (rates (q/2) (q/2))∧(∀ w,bitSet (Z w)⊆bitSet (U w.1)) ∧
     prob θ (fun w => ¬Good hn T label (U w.1) (Z w) (f w) ((q*ν/8)*n)) ≤
       (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768):=by
 classical
 obtain ⟨θ,Z,pos,left,zlaw,sub,bound⟩:=prescribed q ν q0 q1 ν0 νq hn T forest label small lo hi ρ nn U law
 have factor:q^2/65536≤ 1:=by linarith [pow_le_one₀ q0.le q1 (n:=2)]
 have h:=mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg n)
 have card:Fintype.card I≤ Fintype.card (Host n):=by
   simp only [Host,Fintype.card_fin]
   exact_mod_cast (show (Fintype.card I:ℝ)≤ 2*n+1 by linarith)
 obtain ⟨fallback⟩:=Function.Embedding.nonempty_of_card_le card
 obtain ⟨f,good⟩:=select hn T label fallback θ pos (fun w => U w.1) Z ((q*ν/8)*n) _ bound
 exact ⟨θ,Z,f,pos,left,zlaw,sub,good⟩
end KPresSTF

namespace KAnchSF
open Finset SimpleGraph KRese KCoup KFiniL
open KCyclP KStarCo KCondR KRandS
open KInduS KLargSE
noncomputable def anchors {A:Type*} [DecidableEq A] {n:ℕ} (U R:Finset A)
   (f:R ↪ Host n):=(univ.filter (fun a:R => a.val∈U)).image f
def Anchored {A:Type*} [DecidableEq A] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph A) (R U:Finset A) (f:R ↪ Host n)
   (V:Finset (Host n)) (C:Finset (Fin n)) (W:Finset (Host n)) (s:ℝ):Prop :=
 Core hn f (fun a b => G.Adj a.val b.val) V C∧Replete hn (anchors U R f) W s
theorem replete_fixed {A:Type*} [DecidableEq A] {n:ℕ} (hn:0 < n)
   (U R S:Finset A) (rs:R⊆S) (f:R ↪ Host n) (g:S ↪ Host n)
   (fix:∀ a:R,∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a)
   (W:Finset (Host n)) (s:ℝ) (rich:Replete hn (anchors U R f) W s) :
   Replete hn (anchors U S g) W s:=by
 classical
 have sub:anchors U R f⊆anchors U S g:=by
   intro x hx
   obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
   exact mem_image.mpr ⟨⟨a.val,rs a.property⟩,by simpa using ha,fix a _⟩
 intro c
 apply (rich c).trans
 exact_mod_cast card_le_card (show edges (nd n hn) (anchors U R f) W c ⊆
     edges (nd n hn) (anchors U S g) W c from by
   intro e he
   obtain ⟨pair,col⟩:=mem_filter.mp he
   exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp pair).1,(mem_product.mp pair).2⟩,col⟩)
theorem extension {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (R S U:Finset A) (d:ℕ) (step:KStarS.AddsStars G d R S)
   (p β:ℝ) (p1:p < 1) (β0:0 < β) (βp:β < p)
   {n:ℕ} (hn:0 < n) (large:65536≤ β^2*n)
   (budget:(S.card:ℝ)-R.card≤ (1-p)*n) (card:S.card≤ 2*n+1)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (f:Ω→R ↪ Host n)
   (X:Ω→Host n→Bool) (Y:Ω→Fin n→Bool) (γ:ℝ)
   (γ0:0≤ γ) (γsmall:γ≤ β^2/1048576)
   (xl:HasLaw ρ X (fun _ => γ)) (yl:HasLaw ρ Y (fun _ => γ))
   (ZV W:Ω→Finset (Host n)) (ZC:Ω→Finset (Fin n))
   (zv:∀ w,ZV w⊆bitSet (X w)) (zc:∀ w,ZC w⊆bitSet (Y w))
   (s B:ℝ) (oldFail:prob ρ (fun w => ¬Anchored hn G R U (f w)
     (bitSet (X w) \ ZV w) (bitSet (Y w) \ ZC w) (W w) s)≤ B) :
   ∃ (θ:Space Ω n→ℝ) (V:Space Ω n→Host n→Bool)
     (C:Space Ω n→Fin n→Bool) (g:Space Ω n→S ↪ Host n),
     (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E (original w))=prob ρ E) ∧
     HasLaw θ V (fun _ => 1-p+β)∧HasLaw θ C (fun _ => 1-p+β) ∧
     KPair.Raise ρ X γ θ V (1-p+β) original ∧ KPair.Raise ρ Y γ θ C (1-p+β) original ∧
     (∀ w,bitSet (X (original w))⊆bitSet (V w)) ∧
     (∀ w,bitSet (Y (original w))⊆bitSet (C w)) ∧
     prob θ (fun w => ¬((∀ a:R,∀ ha:a.val∈S,g w ⟨a.val,ha⟩=f (original w) a) ∧
       Anchored hn G S U (g w) (bitSet (V w) \ ZV (original w))
         (bitSet (C w) \ ZC (original w)) (W (original w)) s)) ≤
       B+(2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d)):=by
 classical
 have rs:R⊆S:=by obtain ⟨Q,_,rfl,_⟩:=step; exact sdiff_subset
 obtain ⟨fallback⟩:=Function.Embedding.nonempty_of_card_le
   (show Fintype.card S≤ Fintype.card (Host n) by simpa [Host] using card)
 obtain ⟨θ,V,C,pos,keep,vl,cl,trV,trC,vsub,csub,bound⟩:=KInduS.extension
   G R S d step p β p1 β0 βp hn large budget ρ nn f X Y γ γ0 γsmall xl yl
 let Old (w:Ω):=Anchored hn G R U (f w) (bitSet (X w) \ ZV w)
   (bitSet (Y w) \ ZC w) (W w) s
 let Ext (w:Space Ω n):=Extension G R S hn (f (original w))
   (bitSet (V w)) (bitSet (C w)) (bitSet (X (original w))) (bitSet (Y (original w)))
 have choice (w:Space Ω n):∃ h:S ↪ Host n,Old (original w)∧Ext w →
     (∀ a:R,∀ ha:a.val∈S,h ⟨a.val,ha⟩=f (original w) a) ∧
     Anchored hn G S U h (bitSet (V w) \ ZV (original w))
       (bitSet (C w) \ ZC (original w)) (W (original w)) s:=by
   by_cases good:Old (original w)∧Ext w
   · obtain ⟨h,fix,core⟩:=preserve_pools G R S hn (f (original w))
       (bitSet (V w)) (bitSet (X (original w))) (ZV (original w))
       (bitSet (C w)) (bitSet (Y (original w))) (ZC (original w))
       (zv _) (zc _) good.1.1 good.2
     exact ⟨h,fun _ => ⟨fix,core,replete_fixed hn U R S rs _ h fix _ s good.1.2⟩⟩
   · exact ⟨fallback,fun yes => (good yes).elim⟩
 choose g good using choice
 refine ⟨θ,V,C,g,pos,keep,vl,cl,trV,trC,vsub,csub,?_⟩
 have union:=KSmalTS.union θ pos
   (fun w => ¬((∀ a:R,∀ ha:a.val∈S,g w ⟨a.val,ha⟩=f (original w) a) ∧
     Anchored hn G S U (g w) (bitSet (V w) \ ZV (original w))
       (bitSet (C w) \ ZC (original w)) (W (original w)) s))
   (fun w => ¬Old (original w))
   (fun w => Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
     (bitSet (X (original w))) (bitSet (Y (original w)))∧¬Ext w) (by
     intro w no
     by_cases old:Old (original w)
     · refine Or.inr ⟨⟨old.1.1,fun a => (mem_sdiff.mp (old.1.2.1 a)).1,
         fun a b e => (mem_sdiff.mp (old.1.2.2 a b e)).1⟩,?_⟩
       exact fun ext => no (good w ⟨old,ext⟩)
     · exact Or.inl old)
 rw [keep (fun w => ¬Old w)] at union
 exact union.trans (add_le_add oldFail bound)
end KAnchSF

namespace KMatcSc
open Finset SimpleGraph KLeafP
variable {A:Type*} [DecidableEq A] (G:SimpleGraph A)
theorem stages {K R S:Finset A} {l:ℕ} (chain:Restores G K l R S) :
   ∃ T:ℕ→Finset A,T 0=R∧T l=S ∧
     ∀ i < l,T i⊆T (i+1)∧Batch G (T (i+1)) (T (i+1) \ T i):=by
 classical
 induction chain with
 | nil S => exact ⟨fun _ => S,rfl,rfl,by simp⟩
 | @step k R S Q previous batch clean ih =>
   obtain ⟨T,first,last,steps⟩:=ih
   let U (i:ℕ):=if i≤ k then T i else S
   refine ⟨U,by simpa [U] using first,by simp [U],?_⟩
   intro i hi
   by_cases earlier:i < k
   · simpa [U,show i≤ k by omega,show i+1≤ k by omega] using steps i earlier
   · have same:i=k:=by omega
     subst i
     have eq:S \ (S \ Q)=Q:=by
       ext x
       simp only [mem_sdiff]
       have sub:=batch.1
       constructor
       · intro h; by_contra no; exact h.2 ⟨h.1,no⟩
       · intro h; exact ⟨sub h,fun t => t.2 h⟩
     simpa [U,last,eq] using (show S \ Q⊆S∧Batch G S Q from ⟨sdiff_subset,batch⟩)
theorem counts (T:ℕ→Finset A) (l:ℕ)
   (nested:∀ i < l,T i⊆T (i+1)) :
   (∑ i∈range l,(T (i+1) \ T i).card)+(T 0).card=(T l).card:=by
 have cumulative (k:ℕ) (kl:k≤ l) :
     (∑ i∈range k,(T (i+1) \ T i).card)+(T 0).card=(T k).card:=by
   induction k with
   | zero => simp
   | succ k ih =>
     rw [sum_range_succ]
     have before:=ih (by omega)
     have step:=card_sdiff_add_card_eq_card (nested k (by omega))
     omega
 exact cumulative l le_rfl
theorem schedule {K R S:Finset A} {l:ℕ} (chain:Restores G K l R S) :
   ∃ T:ℕ→Finset A,∃ cap:Fin l→ℕ,
     T 0=R∧T l=S ∧
     (∀ i:Fin l,T i.val⊆T (i.val+1) ∧
       Batch G (T (i.val+1)) (T (i.val+1) \ T i.val) ∧
       cap i=(T (i.val+1) \ T i.val).card) ∧
     (∑ i,cap i)+R.card=S.card:=by
 obtain ⟨T,first,last,steps⟩:=stages G chain
 refine ⟨T,fun i => (T (i.val+1) \ T i.val).card,first,last,
   fun i => ⟨(steps i i.isLt).1,(steps i i.isLt).2,rfl⟩,?_⟩
 have total:=counts T l (fun i hi => (steps i hi).1)
 simpa only [← Fin.sum_univ_eq_sum_range,first,last] using total
end KMatcSc

namespace KInduL
open Finset SimpleGraph KLeafP KCoreL KPerfM
open KCyclP KRandS
theorem grow {A:Type*} [DecidableEq A] (G:SimpleGraph A) (T:ℕ→Finset A)
   (l:ℕ) (steps:∀ i < l,T i⊆T (i+1)∧Batch G (T (i+1)) (T (i+1) \ T i))
   {n:ℕ} (hn:0 < n) (f:T 0 ↪ Host n)
   (V₀:Finset (Host n)) (C₀:Finset (Fin n))
   (old:Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
   (pos:∀ a,f a∈V₀) (palette:∀ a b,G.Adj a.val b.val→nd n hn (f a) (f b)∈C₀)
   (V:Fin l→Finset (Host n)) (C:Fin l→Finset (Fin n))
   (freshV:∀ i,Disjoint V₀ (V i)) (freshC:∀ i,Disjoint C₀ (C i))
   (vv:Pairwise (fun i j => Disjoint (V i) (V j)))
   (cc:Pairwise (fun i j => Disjoint (C i) (C j)))
   (ready:∀ i:Fin l,Perfect hn (V i) (C i) (T (i.val+1) \ T i.val).card) :
   ∀ k≤ l,∃ g:T k ↪ Host n,
     (∀ a:T 0,∀ ha:a.val∈T k,g ⟨a.val,ha⟩=f a) ∧
     Rainbow (nd n hn) g (fun a b => G.Adj a.val b.val) ∧
     (∀ a,g a∈V₀ ∨ ∃ i:Fin l,i.val < k∧g a∈V i) ∧
     ∀ a b,G.Adj a.val b.val →
       nd n hn (g a) (g b)∈C₀ ∨ ∃ i:Fin l,i.val < k∧nd n hn (g a) (g b)∈C i:=by
 classical
 have contained (j:ℕ) (jl:j≤ l):T 0⊆T j:=by
   induction j with
   | zero => exact Subset.rfl
   | succ j ih => exact (ih (by omega)).trans (steps j (by omega)).1
 intro k
 induction k with
 | zero => exact fun _ => ⟨f,fun _ _ => rfl,old,fun a => .inl (pos a),fun a b e => .inl (palette a b e)⟩
 | succ k ih =>
   intro kl
   obtain ⟨g,fixed,rain,loc,col⟩:=ih (by omega)
   let i:Fin l:=⟨k,by omega⟩
   let before:Finset (Fin l):=univ.filter (fun j => j.val < k)
   let oldV:=V₀∪before.biUnion V
   let oldC:=C₀∪before.biUnion C
   have places (a):g a∈oldV:=by
     rcases loc a with h|⟨j,jk,h⟩
     · exact mem_union_left _ h
     · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jk⟩,h⟩)
   have colours (a b) (edge:G.Adj a.val b.val):nd n hn (g a) (g b)∈oldC:=by
     rcases col a b edge with h|⟨j,jk,h⟩
     · exact mem_union_left _ h
     · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jk⟩,h⟩)
   have vclean:Disjoint oldV (V i):=by
     apply Finset.disjoint_left.mpr
     intro x hx xi
     rcases mem_union.mp hx with h|h
     · exact Finset.disjoint_left.mp (freshV i) h xi
     · obtain ⟨j,jk,xj⟩:=mem_biUnion.mp h
       have ne:j≠i:=fun eq => (ne_of_lt (mem_filter.mp jk).2) (congrArg Fin.val eq)
       exact Finset.disjoint_left.mp (vv ne) xj xi
   have cclean:Disjoint oldC (C i):=by
     apply Finset.disjoint_left.mpr
     intro x hx xi
     rcases mem_union.mp hx with h|h
     · exact Finset.disjoint_left.mp (freshC i) h xi
     · obtain ⟨j,jk,xj⟩:=mem_biUnion.mp h
       have ne:j≠i:=fun eq => (ne_of_lt (mem_filter.mp jk).2) (congrArg Fin.val eq)
       exact Finset.disjoint_left.mp (cc ne) xj xi
   have equality:T (k+1) \ (T (k+1) \ T k)=T k:=Finset.sdiff_sdiff_eq_self (steps k (by omega)).1
   have extend:=KInduE.matching G (T (k+1)) (T (k+1) \ T k)
     (steps k (by omega)).2 hn
   rw [equality] at extend
   obtain ⟨g',base,rain',loc',col'⟩:=extend g oldV (V i) oldC (C i) rain places colours vclean cclean (ready i)
   refine ⟨g',?_,rain',?_,?_⟩
   · intro a ha
     have here:=contained k (by omega) a.property
     exact (base ⟨a.val,here⟩ ha).trans (fixed a here)
   · intro a
     rcases mem_union.mp (loc' a) with h|h
     · rcases mem_union.mp h with h|h
       · exact .inl h
       · obtain ⟨j,jk,h⟩:=mem_biUnion.mp h
         exact .inr ⟨j,by have:=(mem_filter.mp jk).2; omega,h⟩
     · exact .inr ⟨i,Nat.lt_succ_self k,h⟩
   · intro a b edge
     rcases mem_union.mp (col' a b edge) with h|h
     · rcases mem_union.mp h with h|h
       · exact .inl h
       · obtain ⟨j,jk,h⟩:=mem_biUnion.mp h
         exact .inr ⟨j,by have:=(mem_filter.mp jk).2; omega,h⟩
     · exact .inr ⟨i,Nat.lt_succ_self k,h⟩
end KInduL

namespace KCateR
open Finset KRese KCoup KFiniL
variable {A B J Ω:Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
 [Fintype J] [DecidableEq J] [Fintype Ω]
noncomputable def productMass (r:A→B→ℝ) (f:A→B):=∏ a,r a (f a)
omit [DecidableEq B] in
theorem unary (r:A→B→ℝ) (fn:A→B→Bool) (p:A→ℝ)
   (sum:∀ a b,(∑ x:B,if fn a x=b then r a x else 0)=if b then p a else 1-p a) :
   HasLaw (productMass r) (fun f i => fn i (f i)) p:=by
 classical
 have atom (w:A→Bool):(∑ f:A→B,if (fun i => fn i (f i))=w then productMass r f else 0)=weight p w:=by
   have term (f:A→B):(if (fun i => fn i (f i))=w then productMass r f else 0) =
       ∏ a,if fn a (f a)=w a then r a (f a) else 0:=by
     by_cases e:(fun i => fn i (f i))=w
     · rw [if_pos e]; apply prod_congr rfl; intro a _; rw [if_pos (congrFun e a)]
     · rw [if_neg e]; obtain ⟨a,ne⟩:=Function.ne_iff.mp e
       exact (prod_eq_zero (mem_univ a) (if_neg ne)).symm
   simp_rw [term]
   rw [← Fintype.prod_sum (fun a x => if fn a x=w a then r a x else 0)]
   unfold weight; apply prod_congr rfl; intro a _; exact sum a (w a)
 intro E
 unfold prob mass
 simp_rw [← atom]
 rw [show (∑ w:A→Bool,if E w then ∑ f:A→B,if (fun i => fn i (f i))=w then productMass r f else 0 else 0) =
     ∑ w:A→Bool,∑ f:A→B,if E w∧(fun i => fn i (f i))=w then productMass r f else 0 by
   apply sum_congr rfl; intro w _; by_cases e:E w <;> simp [e],sum_comm]
 apply sum_congr rfl
 intro f _
 rw [sum_eq_single (fun i => fn i (f i))]
 · simp
 · intro x _ ne; simp [Ne.symm ne]
 · simp
abbrev Labels (A J:Type*):=A→Option (Option J)
private def category (Q:A→ℝ) (r:J→A→ℝ) (a:A):Option (Option J)→ℝ
 | none => 1-Q a
 | some none => Q a-∑ j,r j a
 | some (some j) => r j a
theorem split (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (X:Ω→A→Bool) (Q:A→ℝ)
   (r:J→A→ℝ) (q1:∀ i,Q i≤ 1) (r0:∀ j i,0≤ r j i) (budget:∀ i,∑ j,r j i≤ Q i)
   (law:HasLaw ρ X Q) :
   ∃ (θ:Ω × Labels A J→ℝ) (Z:J→Ω × Labels A J→A→Bool),
     (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E w.1)=prob ρ E)∧(∀ j,HasLaw θ (Z j) (r j)) ∧
     (∀ j w,bitSet (Z j w)⊆bitSet (X w.1)) ∧
     ∀ w,Pairwise (fun i j => Disjoint (bitSet (Z i w)) (bitSet (Z j w))):=by
 classical
 let R:=category Q r
 let σ:=productMass R
 let Y (z:Labels A J) (i:A):=(z i).isSome
 let part (j:J) (z:Labels A J) (i:A):=decide (z i=some (some j))
 have pos (z):0≤ σ z:=by
   apply prod_nonneg; intro a _
   cases e:z a with
   | none => exact sub_nonneg.mpr (q1 a)
   | some o => cases o with
     | none => exact sub_nonneg.mpr (budget a)
     | some j => exact r0 j a
 have yl:HasLaw σ Y Q:=by
   apply unary R (fun _ o => o.isSome) Q
   intro a b; cases b <;> simp [R,category]
 have pl (j):HasLaw σ (part j) (r j):=by
   apply unary R (fun _ o => decide (o=some (some j))) (r j)
   intro a b
   have all:(∑ o,R a o)=1:=by simp [R,category]
   have hit:(∑ o,if o=some (some j) then R a o else 0)=r j a:=by simp [R,category]
   cases b
   · have both:(∑ o,if o=some (some j) then R a o else 0)+(∑ o,if o≠some (some j) then R a o else 0)=1:=by
       rw [← sum_add_distrib,← all]; apply sum_congr rfl; intro o _; split <;> simp_all
     simp only [decide_eq_false_iff_not,Bool.false_eq_true,↓reduceIte]
     linarith
   · simpa using hit
 obtain ⟨θ,θ0,left,right,off⟩:=KFiniC.glue ρ σ nn pos X Y
   (fun a => (law (fun w => w=a)).trans (yl (fun w => w=a)).symm)
 let Z (j:J) (w:Ω × Labels A J):A→Bool:=if X w.1=Y w.2 then part j w.2 else fun _ => false
 refine ⟨θ,Z,θ0,left,fun j E => ?_,?_,?_⟩
 · apply Eq.trans _ ((right (fun z => E (part j z))).trans (pl j E))
   unfold prob; apply sum_congr rfl; intro w _
   by_cases eq:X w.1=Y w.2
   · simp [Z,eq]
   · simp [off w eq]
 · intro j w a ha
   by_cases eq:X w.1=Y w.2
   · have h:w.2 a=some (some j):=by simpa [Z,eq,part,bitSet] using ha
     simp [eq,Y,bitSet,h]
   · simp [Z,eq,bitSet] at ha
 · intro w j k jk
   apply disjoint_left.mpr; intro a ja ka
   by_cases eq:X w.1=Y w.2 <;> simp [Z,eq,part,bitSet] at ja ka
   exact jk (Option.some.inj (Option.some.inj (ja.symm.trans ka)))
end KCateR

namespace KMatcL
open Finset Filter KRese KCoup KFiniL KCyclP
 KExacR KPerfM KCateR KThin
def Ready {n l:ℕ} (hn:0 < n) (V:Finset (Host n)) (D:Finset (Fin n)) (cap:Fin l→ℕ) :=
 ∃ (T:Fin l→Finset (Host n)) (G:Fin l→Finset (Fin n)),
   (∀ i,T i⊆V)∧(∀ i,G i⊆D)∧Pairwise (fun i j => Disjoint (T i) (T j)) ∧
   Pairwise (fun i j => Disjoint (G i) (G j))∧∀ i,Perfect hn (T i) (G i) (cap i)
theorem any_bound {Ω J:Type*} [Fintype Ω] [Fintype J] (ρ:Ω→ℝ)
   (nn:∀ w,0≤ ρ w) (E:J→Ω→Prop) :
   prob ρ (fun w => ∃ j,E j w)≤ ∑ j,prob ρ (E j):=by
 classical
 unfold prob; rw [sum_comm]; apply sum_le_sum; intro w _
 by_cases h:∃ j,E j w
 · obtain ⟨j,hj⟩:=h
   rw [if_pos ⟨j,hj⟩]
   exact (by simpa [hj] using (single_le_sum (s:=univ) (f:=fun i => if E i w then ρ w else 0)
     (fun i _ => by split <;> simp [nn]) (mem_univ j)))
 · simp_all
theorem collect {A J:Type*} [DecidableEq A] (X Y:Finset A) (xy:Disjoint X Y)
   (S T:J→Finset A) (sx:∀ i,S i⊆X) (ty:∀ i,T i⊆Y)
   (ss:Pairwise (fun i j => Disjoint (S i) (S j))) (tt:Pairwise (fun i j => Disjoint (T i) (T j))) :
   Pairwise (fun i j => Disjoint (S i∪T i) (S j∪T j)):=by
 intro i j neq
 exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ss neq,xy.mono (sx i) (ty j)⟩,
   disjoint_union_right.mpr ⟨xy.symm.mono (ty i) (sx j),tt neq⟩⟩
theorem in_v {n:ℕ} (w:Field n) (x:Host n):Sum.inr x∈bitSet w ↔ x∈verts w:=by
 simp [verts,bitSet]
theorem in_c {n:ℕ} (w:Field n) (x:Fin n):Sum.inl x∈bitSet w ↔ x∈rainbowPool w:=by
 simp [rainbowPool,bitSet]
end KMatcL

namespace KPerfMF
open Finset KRese KCoup KFiniL KCyclP
 KThin KDist KExacR KRandS KPerfM
 KNibbPM
theorem lower_density (s β η:ℝ) (s0:0 < s) (s1:s < 1)
   (β0:0 < β) (β1:β≤ 1) (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance (s^2/5) (β/20)/20)
   (ηβ:η≤ β/10) (ηs:η≤ (1-s)/2)
   {n:ℕ} (hn:0 < n) (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (s^2/5) (β/20))^3*(5*n+2))
   (p:ℝ) (sp:s≤ p) {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool)
   (vl:HasLaw ρ V (fun _ => p/2)) (dl:HasLaw ρ D (fun _ => p)) :
   prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊) ≤
     (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576)):=by
 let t:=s/p
 have p0:=s0.trans_le sp
 have t0:0≤ t:=div_nonneg s0.le p0.le
 have t1:t≤ 1:=(div_le_one p0).mpr sp
 have scale:p*t=s:=by dsimp [t]; field_simp
 let mv (_:Host n):=t
 let mc (_:Fin n):=t
 let ρ₁:=extend ρ mv
 let ρ₂:=extend ρ₁ mc
 let Z (w:Ω × (Host n→Bool)):=masked true (V w.1) w.2
 let C (w:(Ω × (Host n→Bool)) × (Fin n→Bool)):=masked true (D w.1.1) w.2
 have zlaw:HasLaw ρ₁ Z (fun _ => s/2):=by
   simpa only [↓reduceIte,mv,div_mul_eq_mul_div,scale] using thin_law ρ V (fun _ => p/2) mv vl true
 have claw:HasLaw ρ₂ C (fun _ => s):=by
   simpa only [↓reduceIte,mc,scale] using thin_law ρ₁ _ (fun _ => p) mc (lift_law ρ mv D _ dl) true
 have nn₂ (w:(Ω × (Host n→Bool)) × (Fin n→Bool)):0≤ ρ₂ w :=
   mul_nonneg (mul_nonneg (nn _) (weight_nonneg mv (fun _ => t0) (fun _ => t1) _)) (weight_nonneg mc (fun _ => t0) (fun _ => t1) _)
 have bound:=KMiddRF.failure s β η s0 s1 β0 β1 η0 η1 ηγ ηβ ηs hn room cubic large ρ₂ nn₂ (fun w => Z w.1) C (lift_law ρ₁ mc Z _ zlaw) claw
 let bad (w:Ω):=¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊
 have eq:prob ρ bad=prob ρ₂ (fun w => bad w.1.1) :=
   ((marginal ρ₁ mc (fun w => bad w.1)).trans (marginal ρ mv bad)).symm
 change prob ρ bad≤ _
 rw [eq]
 apply le_trans (prob_mono ρ₂ nn₂ ?_) bound
 intro w fail ok
 apply fail
 apply enlarge hn _ _ ok <;> intro i hi <;>
   exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
theorem finish_failure (p s β γ B:ℝ) (s0:0≤ s) (sp:s≤ p) (β0:0≤ β)
   (γ0:0≤ γ) (γ1:γ≤ 1) {n:ℕ} (hn:0 < n)
   (budget:3*((p-s+β)*n+1)≤ γ*γ*n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool) (W:Ω→Field n)
   (wl:HasLaw ρ W (rates γ γ))
   (dv:∀ w,Disjoint (bitSet (V w)) (verts (W w)))
   (dc:∀ w,Disjoint (bitSet (D w)) (rainbowPool (W w)))
   (near:prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊)≤ B) :
   prob ρ (fun w => ¬Perfect hn (bitSet (V w)∪verts (W w))
     (bitSet (D w)∪rainbowPool (W w)) ⌊p*n⌋₊) ≤
     B+(2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)):=by
 classical
 let q:=⌊s*n⌋₊
 let b:=⌊β*n⌋₊
 let k:=⌊p*n⌋₊
 let a:=k-q
 have p0:=s0.trans sp
 have nr:=Nat.cast_nonneg (α:=ℝ) n
 have qk:q≤ k:=Nat.floor_mono (mul_le_mul_of_nonneg_right sp nr)
 have aq:q+a=k:=by dsimp [a]; omega
 have qL:s*n < (q:ℝ)+1:=Nat.lt_floor_add_one _
 have kU:(k:ℝ)≤ p*n:=Nat.floor_le (by positivity)
 have bU:(b:ℝ)≤ β*n:=Nat.floor_le (by positivity)
 have aeq:(q:ℝ)+a=k:=by exact_mod_cast aq
 have dg:3*((a:ℝ)+b)≤ γ*γ*n:=by nlinarith only [budget,qL,kU,bU,aeq]
 let bad (w:Field n):=∃ u,((KDegr.available (nd n hn) w u).card:ℝ) < γ*γ*n
 have df:prob ρ (fun w => bad (W w))≤ (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)):=by
   rw [wl bad]
   simpa [bad] using KDegr.degrees_failure (nd n hn) (nd_two hn) γ γ γ0 γ0 γ1 γ1
 have either (w:Ω) (fail:¬Perfect hn (bitSet (V w)∪verts (W w))
     (bitSet (D w)∪rainbowPool (W w)) k) :
     (¬middle hn (bitSet (V w)) (bitSet (D w)) q b) ∨ bad (W w):=by
   by_contra! no
   apply fail
   rw [← aq]
   apply finish hn _ _ _ _ q a b (dv w) (dc w) no.1
   intro u
   have val:γ*γ*n≤ ((KDegr.available (nd n hn) (W w) u).card:ℝ) :=
     le_of_not_gt (fun h => no.2 ⟨u,h⟩)
   have eq:(verts (W w)).filter (fun v => v≠u∧nd n hn u v∈rainbowPool (W w)) =
       KDegr.available (nd n hn) (W w) u:=by
     ext z; simp [verts,bitSet,rainbowPool,KDegr.available]; tauto
   rw [eq]; exact_mod_cast dg.trans val
 have join:prob ρ (fun w => ¬Perfect hn (bitSet (V w)∪verts (W w))
     (bitSet (D w)∪rainbowPool (W w)) k) ≤
     prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) q b)+prob ρ (fun w => bad (W w)):=by
   unfold prob
   rw [← sum_add_distrib]
   apply sum_le_sum
   intro w _
   have imp:=either w
   by_cases e:¬Perfect hn (bitSet (V w)∪verts (W w)) (bitSet (D w)∪rainbowPool (W w)) k
   <;> by_cases x:¬middle hn (bitSet (V w)) (bitSet (D w)) q b
   <;> by_cases y:bad (W w) <;> simp_all
 exact join.trans (add_le_add near df)
end KPerfMF

namespace KUnifPF
open Finset KRese KCoup KFiniL KCyclP
 KPerfM KExacR KRandS KNibbPM
theorem perfect (γ η:ℝ) (γ0:0 < γ) (γ1:γ≤ 1) (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance ((γ^2/16)^2/5) ((γ^2/16)/20)/20)
   (ηδ:η≤ (γ^2/16)/10)
   {n:ℕ} (hn:0 < n) (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance ((γ^2/16)^2/5) ((γ^2/16)/20))^3*(5*n+2))
   (p:ℝ) (p0:0≤ p) (p1:p≤ 1)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool) (W:Ω→Field n)
   (vl:HasLaw ρ V (fun _ => p/2)) (dl:HasLaw ρ D (fun _ => p))
   (wl:HasLaw ρ W (rates γ γ))
   (dv:∀ w,Disjoint (bitSet (V w)) (verts (W w)))
   (dc:∀ w,Disjoint (bitSet (D w)) (rainbowPool (W w))) :
   prob ρ (fun w => ¬Perfect hn (bitSet (V w)∪verts (W w))
     (bitSet (D w)∪rainbowPool (W w)) ⌊p*n⌋₊) ≤
     (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))+
       (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)):=by
 classical
 let δ:=γ^2/16
 let τ:=tolerance (δ^2/5) (δ/20)
 have δ0:0 < δ:=by dsimp [δ]; positivity
 have δ1:δ≤ 1:=by dsimp [δ]; linarith [pow_le_one₀ γ0.le γ1 (n:=2)]
 have grow:100≤ δ*n:=by
   have h:=mul_le_mul_of_nonneg_right ηδ (Nat.cast_nonneg n)
   change η*(n:ℝ)≤ δ/10*n at h
   linarith
 have τ0:0 < τ:=by dsimp [τ,tolerance]; positivity
 by_cases small:p≤ 2*δ
 · have budget:3*((p-0+0)*n+1)≤ γ*γ*n:=by
     have h:=mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)
     dsimp [δ] at grow h
     nlinarith only [grow,h]
   have near:prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊(0:ℝ)*n⌋₊ ⌊(0:ℝ)*n⌋₊)≤ 0:=by
     simp [prob,zero_middle]
   have bound:=KPerfMF.finish_failure p 0 0 γ 0 (by norm_num) p0
     (by norm_num) γ0.le γ1 hn budget ρ nn V D W wl dv dc near
   apply bound.trans
   have positive:0≤ (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576)):=by positivity
   linarith
 · let s:=p-δ
   have δs:δ≤ s:=by dsimp [s]; linarith
   have s0:0 < s:=δ0.trans_le δs
   have s1:s < 1:=by dsimp [s]; linarith
   have sp:s≤ p:=by dsimp [s]; linarith
   have density:τ≤ tolerance (s^2/5) (δ/20):=by
     have sq:δ^2≤ s^2:=pow_le_pow_left₀ δ0.le δs 2
     dsimp [τ,tolerance]
     gcongr
   have eta:η≤ tolerance (s^2/5) (δ/20)/20 :=
     ηγ.trans (div_le_div_of_nonneg_right density (by norm_num))
   have gap:η≤ (1-s)/2:=by
     change η≤ δ/10 at ηδ
     dsimp [s]
     linarith
   have gate:72*(6:ℝ)^4≤ (tolerance (s^2/5) (δ/20))^3*(5*n+2):=by
     apply large.trans
     exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ τ0.le density 3) (by positivity)
   have near:=KPerfMF.lower_density s δ η s0 s1 δ0 δ1 η0 η1 eta ηδ gap
     hn room cubic gate p sp ρ nn V D vl dl
   apply KPerfMF.finish_failure p s δ γ _ s0.le sp δ0.le γ0.le γ1 hn _ ρ nn V D W wl dv dc near
   dsimp [s,δ] at grow ⊢
   nlinarith only [grow]
end KUnifPF

namespace KMatcLF
open Finset KRese KCoup KFiniL KCyclP
 KExacR KPerfM KCateR KThin
 KMatcL KNibbPM
theorem simultaneous (l:ℕ) (l0:0 < l) (q η:ℝ) (q0:0 < q) (q1:q≤ 1)
   (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance (((q/l)^2/16)^2/5) (((q/l)^2/16)/20)/20)
   (ηδ:η≤ ((q/l)^2/16)/10)
   {n:ℕ} (hn:0 < n) (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (((q/l)^2/16)^2/5) (((q/l)^2/16)/20))^3*(5*n+2))
   (p:ℝ) (s:Fin l→ℝ) (p1:p≤ 1) (s0:∀ i,0≤ s i) (budget:∑ i,s i≤ p)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool) (W:Ω→Field n)
   (vl:HasLaw ρ V (fun _ => p/2)) (dl:HasLaw ρ D (fun _ => p)) (wl:HasLaw ρ W (rates q q))
   (dv:∀ w,Disjoint (bitSet (V w)) (verts (W w)))
   (dc:∀ w,Disjoint (bitSet (D w)) (rainbowPool (W w))) :
   prob ρ (fun w => ¬Ready hn (bitSet (V w)∪verts (W w)) (bitSet (D w)∪rainbowPool (W w))
     (fun i => ⌊s i*n⌋₊))≤ (l:ℝ)*
       ((2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))+
         (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8))):=by
 classical
 let γ:=q/l
 let err:=(2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))+
   (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8))
 have lp:(0:ℝ) < l:=by exact_mod_cast l0
 have lo:(1:ℝ)≤ l:=by exact_mod_cast l0
 have γ0:0 < γ:=div_pos q0 lp
 have γ1:γ≤ 1:=(div_le_one lp).mpr (q1.trans lo)
 obtain ⟨a,A,an,al,ap,asub,adis⟩:=split ρ nn V (fun _ => p/2) (fun j _ => s j/2)
   (fun _ => by linarith) (fun j _ => div_nonneg (s0 j) (by norm_num)) (fun _ => by simp_rw [div_eq_mul_inv,← sum_mul]; exact mul_le_mul_of_nonneg_right budget (by norm_num)) vl
 obtain ⟨b,B,bn,bl,bp,bsub,bdis⟩:=split a an (fun w => D w.1) (fun _ => p) (fun j _ => s j)
   (fun _ => p1) (fun j _ => s0 j) (fun _ => budget) (fun E => (al _).trans (dl E))
 obtain ⟨c,C,cn,cl,cp,csub,cdis⟩:=split b bn (fun w => W w.1.1) (rates q q)
   (fun _:Fin l => rates γ γ) (fun i => by cases i <;> exact q1)
   (fun _ i => by cases i <;> exact γ0.le) (fun i => by cases i <;> simp [rates,γ,mul_div_cancel₀,lp.ne'])
   (fun E => (bl _).trans ((al _).trans (wl E)))
 let T j w:=bitSet (A j w.1.1)∪verts (C j w)
 let G j w:=bitSet (B j w.1)∪rainbowPool (C j w)
 let E j w:=¬Perfect hn (T j w) (G j w) ⌊s j*n⌋₊
 have sv (j) (w):verts (C j w)⊆verts (W w.1.1.1):=by
   intro x h; exact (in_v _ _).mp (csub j w ((in_v _ _).mpr h))
 have sc (j) (w):rainbowPool (C j w)⊆rainbowPool (W w.1.1.1):=by
   intro x h; exact (in_c _ _).mp (csub j w ((in_c _ _).mpr h))
 have per (j):prob c (E j)≤ err :=
   KUnifPF.perfect γ η γ0 γ1 η0 η1 ηγ ηδ hn room cubic large (s j) (s0 j) ((single_le_sum (fun i _ => s0 i) (mem_univ j)).trans (budget.trans p1)) c cn
     (fun w => A j w.1.1) (fun w => B j w.1) (C j)
     (fun e => (cl _).trans ((bl _).trans (ap j e))) (fun e => (cl _).trans (bp j e)) (cp j)
     (fun w => (dv _).mono (asub j w.1.1) (sv j w)) (fun w => (dc _).mono (bsub j w.1) (sc j w))
 have bound:=any_bound c cn E
 have total:(∑ j,prob c (E j))≤ (l:ℝ)*err:=by
   simpa using sum_le_sum (s:=univ) (fun j _ => per j)
 apply le_trans _ total
 apply le_trans _ bound
 rw [← al,← bl,← cl]
 apply prob_mono c cn
 intro w fail
 by_contra! all
 apply fail
 refine ⟨fun j => T j w,fun j => G j w,fun j => union_subset_union (asub j w.1.1) (sv j w),
   fun j => union_subset_union (bsub j w.1) (sc j w),?_,?_,fun j => not_not.mp (all j)⟩
 · apply collect _ _ (dv _) _ _ (fun j => asub j w.1.1) (fun j => sv j w) (adis w.1.1)
   intro i j ne; apply disjoint_left.mpr; intro x h k
   exact disjoint_left.mp (cdis w ne) ((in_v _ _).mpr h) ((in_v _ _).mpr k)
 · apply collect _ _ (dc _) _ _ (fun j => bsub j w.1) (fun j => sc j w) (bdis w.1)
   intro i j ne; apply disjoint_left.mpr; intro x h k
   exact disjoint_left.mp (cdis w ne) ((in_c _ _).mpr h) ((in_c _ _).mpr k)
theorem polynomial (l:ℕ) (l0:0 < l) (q:ℝ) (q0:0 < q) (q1:q≤ 1)
   {n:ℕ} (hn:0 < n) (cubic:18≤ (KMatcS.scale (q/l))^3*n)
   (p:ℝ) (s:Fin l→ℝ) (p1:p≤ 1) (s0:∀ i,0≤ s i) (budget:∑ i,s i≤ p)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool) (W:Ω→Field n)
   (vl:HasLaw ρ V (fun _ => p/2)) (dl:HasLaw ρ D (fun _ => p)) (wl:HasLaw ρ W (rates q q))
   (dv:∀ w,Disjoint (bitSet (V w)) (verts (W w)))
   (dc:∀ w,Disjoint (bitSet (D w)) (rainbowPool (W w))) :
   prob ρ (fun w => ¬Ready hn (bitSet (V w)∪verts (W w)) (bitSet (D w)∪rainbowPool (W w))
     (fun i => ⌊s i*n⌋₊))≤ (l:ℝ)*
       ((2*n+1:ℕ)*(4*Real.exp (((KMatcS.scale (q/l))^3/54)/96-((KMatcS.scale (q/l))^3/54)^2*(2*n+1:ℕ)/576))+
         (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8))):=by
 have lp:(0:ℝ) < l:=by exact_mod_cast l0
 have lo:(1:ℝ)≤ l:=by exact_mod_cast l0
 have γ0:0 < q/(l:ℝ):=div_pos q0 lp
 have γ1:q/(l:ℝ)≤ 1:=(div_le_one lp).mpr (q1.trans lo)
 obtain ⟨η0,η1,ηδ⟩:=KMatcS.bounds (q/l) γ0 γ1
 obtain ⟨room,large⟩:=KMatcS.gates (q/l) γ0 γ1 n cubic
 exact simultaneous l l0 q (KMatcS.scale (q/l)) q0 q1 η0 η1
   (le_refl _) ηδ hn room cubic large p s p1 s0 budget ρ nn V D W vl dl wl dv dc
end KMatcLF

namespace KInduLLF
open Finset Filter SimpleGraph KLeafP KMatcL
open KCyclP KRese KCoup KExacR KFiniL
theorem reservoirs (l:ℕ) (l0:0 < l) (q:ℝ) (q0:0 < q) (q1:q≤ 1)
   {n:ℕ} (hn:0 < n) (cubic:18≤ (KMatcS.scale (q/l))^3*n) :
     ∀ {A:Type*} [DecidableEq A] (G:SimpleGraph A) (K R S:Finset A),
     Restores G K l R S→∀ p:ℝ,p≤ 1→(S.card:ℝ)-R.card≤ p*n →
     ∃ T:ℕ→Finset A,∃ cap:Fin l→ℕ,
       T 0=R∧T l=S ∧
       (∀ i:Fin l,T i.val⊆T (i.val+1) ∧
         Batch G (T (i.val+1)) (T (i.val+1) \ T i.val) ∧
         cap i=(T (i.val+1) \ T i.val).card) ∧
       (∑ i,cap i)+R.card=S.card ∧
       ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w) →
       ∀ (V:Ω→Host n→Bool) (C:Ω→Fin n→Bool) (W:Ω→Field n),
         HasLaw ρ V (fun _ => p/2)→HasLaw ρ C (fun _ => p)→HasLaw ρ W (rates q q) →
         (∀ w,Disjoint (bitSet (V w)) (verts (W w))) →
         (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) →
         prob ρ (fun w => ¬Ready hn (bitSet (V w)∪verts (W w))
           (bitSet (C w)∪rainbowPool (W w)) cap)≤ (l:ℝ)*
           ((2*n+1:ℕ)*(4*Real.exp (((KMatcS.scale (q/l))^3/54)/96-
             ((KMatcS.scale (q/l))^3/54)^2*(2*n+1:ℕ)/576))+
               (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8))):=by
 intro A _ G K R S chain p p1 budget
 obtain ⟨T,cap,first,last,steps,total⟩:=KMatcSc.schedule G chain
 refine ⟨T,cap,first,last,steps,total,?_⟩
 intro Ω _ ρ nn V C W vl cl wl vd cd
 have npos:(0:ℝ) < n:=by exact_mod_cast hn
 let s (i:Fin l):ℝ:=cap i/n
 have s0 (i):0≤ s i:=div_nonneg (Nat.cast_nonneg _) npos.le
 have count:(∑ i,(cap i:ℝ))+R.card=S.card:=by exact_mod_cast total
 have sum:∑ i,s i≤ p:=by
   simp only [s,← sum_div]
   apply (div_le_iff₀ npos).mpr
   linarith
 have floors:(fun i => ⌊s i*n⌋₊)=cap:=by
   funext i
   simp [s,div_mul_cancel₀ _ npos.ne']
 simpa only [floors] using KMatcLF.polynomial l l0 q q0 q1 hn cubic p s p1 s0 sum ρ nn V C W vl cl wl vd cd
end KInduLLF

namespace KAnchC
open Finset SimpleGraph KLeafP KCyclP KExacR
open KCoup KRese KStarCo KAnchSF KMatcL
theorem chain {A:Type*} [DecidableEq A] (G:SimpleGraph A) (U R S:Finset A)
   (T:ℕ→Finset A) (l:ℕ) (first:T 0=R) (last:T l=S)
   (steps:∀ i < l,T i⊆T (i+1)∧Batch G (T (i+1)) (T (i+1) \ T i))
   (cap:Fin l→ℕ) (count:∀ i,cap i=(T (i.val+1) \ T i.val).card)
   {n:ℕ} (hn:0 < n) (f:R ↪ Host n)
   (V₀ V W:Finset (Host n)) (C₀ C:Finset (Fin n)) (s:ℝ)
   (old:Anchored hn G R U f V₀ C₀ W s)
   (freshV:Disjoint V₀ V) (freshC:Disjoint C₀ C) (ready:Ready hn V C cap) :
   ∃ g:S ↪ Host n,(∀ a:R,∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a) ∧
     Anchored hn G S U g (V₀∪V) (C₀∪C) W s:=by
 classical
 subst R; subst S
 obtain ⟨Vs,Cs,vs,cs,vv,cc,good⟩:=ready
 obtain ⟨g,fix,rain,loc,col⟩:=KInduL.grow G T l steps hn f V₀ C₀
   old.1.1 old.1.2.1 old.1.2.2 Vs Cs (fun i => freshV.mono_right (vs i))
   (fun i => freshC.mono_right (cs i)) vv cc (fun i => by simpa [count i] using good i) l le_rfl
 have rs (k) (kl:k≤ l):T 0⊆T k:=by
   induction k with
   | zero => exact Subset.rfl
   | succ k ih => exact (ih (by omega)).trans (steps k (by omega)).1
 refine ⟨g,fix,⟨rain,?_,?_⟩,replete_fixed hn U (T 0) (T l) (rs l le_rfl) f g fix W s old.2⟩
 · intro a
   rcases loc a with h|⟨i,_,h⟩
   · exact mem_union_left _ h
   · exact mem_union_right _ (vs i h)
 · intro a b edge
   rcases col a b edge with h|⟨i,_,h⟩
   · exact mem_union_left _ h
   · exact mem_union_right _ (cs i h)
theorem paths {A:Type*} [DecidableEq A] (G:SimpleGraph A) (U R S:Finset A)
   {b n:ℕ} (step:KTreeS.AddsPaths G b R S) (hn:0 < n)
   (f:R ↪ Host n) (V₀ W:Finset (Host n)) (C₀:Finset (Fin n)) (s:ℝ)
   (old:Anchored hn G R U f V₀ C₀ W s) (P:Field n) (k:ℕ)
   (ready:KShorC.Robust hn (bitSet P) k) (budget:7*b≤ k)
   (freshV:Disjoint V₀ (verts P)) (freshC:Disjoint C₀ (rainbowPool P)) :
   ∃ g:S ↪ Host n,(∀ a:R,∀ ha:a.val∈S,g ⟨a.val,ha⟩=f a) ∧
     Anchored hn G S U g (V₀∪verts P) (C₀∪rainbowPool P) W s:=by
 classical
 obtain ⟨g,fix,rain,loc,col⟩:=KInduE.paths G R S step hn f V₀ C₀
   old.1.1 old.1.2.1 old.1.2.2 P k ready budget freshV freshC
 have rs:R⊆S:=by
   obtain ⟨u,v,e,left,_⟩:=step
   intro a ha
   have eq:(e (.inl ⟨a,ha⟩)).val=a:=left ⟨a,ha⟩
   rw [← eq]
   exact (e (.inl ⟨a,ha⟩)).property
 exact ⟨g,fix,⟨rain,loc,col⟩,replete_fixed hn U R S rs f g fix W s old.2⟩
theorem finish {A:Type*} [DecidableEq A] (G:SimpleGraph A) (U R₂ R₃ R₄ S:Finset A)
   (T₃ T₅:ℕ→Finset A) (l:ℕ)
   (first₃:T₃ 0=R₂) (last₃:T₃ l=R₃) (first₅:T₅ 0=R₄) (last₅:T₅ l=S)
   (steps₃:∀ i < l,T₃ i⊆T₃ (i+1)∧Batch G (T₃ (i+1)) (T₃ (i+1) \ T₃ i))
   (steps₅:∀ i < l,T₅ i⊆T₅ (i+1)∧Batch G (T₅ (i+1)) (T₅ (i+1) \ T₅ i))
   (cap₃ cap₅:Fin l→ℕ)
   (count₃:∀ i,cap₃ i=(T₃ (i.val+1) \ T₃ i.val).card)
   (count₅:∀ i,cap₅ i=(T₅ (i.val+1) \ T₅ i.val).card)
   {b n:ℕ} (step:KTreeS.AddsPaths G b R₃ R₄) (hn:0 < n)
   (f:R₂ ↪ Host n) (V₂ V₃ V₅ W:Finset (Host n)) (C₂ C₃ C₅:Finset (Fin n)) (s:ℝ)
   (old:Anchored hn G R₂ U f V₂ C₂ W s) (P:Field n) (k:ℕ)
   (ready₃:Ready hn V₃ C₃ cap₃) (ready₅:Ready hn V₅ C₅ cap₅)
   (ready₄:KShorC.Robust hn (bitSet P) k) (budget:7*b≤ k)
   (v₃:Disjoint V₂ V₃) (c₃:Disjoint C₂ C₃)
   (v₄:Disjoint (V₂∪V₃) (verts P)) (c₄:Disjoint (C₂∪C₃) (rainbowPool P))
   (v₅:Disjoint ((V₂∪V₃)∪verts P) V₅)
   (c₅:Disjoint ((C₂∪C₃)∪rainbowPool P) C₅) :
   ∃ g:S ↪ Host n,Anchored hn G S U g
     (((V₂∪V₃)∪verts P)∪V₅) (((C₂∪C₃)∪rainbowPool P)∪C₅) W s:=by
 obtain ⟨f₃,_,good₃⟩:=chain G U R₂ R₃ T₃ l first₃ last₃ steps₃ cap₃ count₃ hn f
   V₂ V₃ W C₂ C₃ s old v₃ c₃ ready₃
 obtain ⟨f₄,_,good₄⟩:=paths G U R₃ R₄ step hn f₃ (V₂∪V₃) W (C₂∪C₃) s
   good₃ P k ready₄ budget v₄ c₄
 obtain ⟨g,_,good⟩:=chain G U R₄ S T₅ l first₅ last₅ steps₅ cap₅ count₅ hn f₄
   ((V₂∪V₃)∪verts P) V₅ W ((C₂∪C₃)∪rainbowPool P) C₅ s good₄ v₅ c₅ ready₅
 exact ⟨g,good⟩
end KAnchC

namespace KAnchCF
open Finset SimpleGraph KLeafP KCyclP KExacR
open KCoup KRese KFiniL KAnchSF
open KMatcL KShorC
noncomputable def matchingError (n l:ℕ) (q:ℝ):ℝ:=(l:ℝ)*
 ((2*n+1:ℕ)*(4*Real.exp (((KMatcS.scale (q/l))^3/54)/96-
   ((KMatcS.scale (q/l))^3/54)^2*(2*n+1:ℕ)/576))+
     (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8)))
theorem finish {A:Type*} [DecidableEq A] (G:SimpleGraph A) (U R₂ R₃ R₄ S:Finset A)
   (l:ℕ) (l0:0 < l)
   (chain₃:Restores G ∅ l R₂ R₃) (chain₅:Restores G ∅ l R₄ S)
   {b n:ℕ} (step:KTreeS.AddsPaths G b R₃ R₄) (hn:0 < n)
   (large:16≤ n) (card:S.card≤ 2*n+1)
   (q p₃ p₅:ℝ) (q0:0 < q) (q1:q≤ 1) (p₃1:p₃≤ 1) (p₅1:p₅≤ 1)
   (budget₃:(R₃.card:ℝ)-R₂.card≤ p₃*n) (budget₅:(S.card:ℝ)-R₄.card≤ p₅*n)
   (cubic:18≤ (KMatcS.scale (q/l))^3*n)
   (k:ℕ) (paths:7*b≤ k) (pathBudget:(k:ℝ)≤ q^5*n/128)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (f:Ω→R₂ ↪ Host n)
   (V₂ W:Ω→Finset (Host n)) (C₂:Ω→Finset (Fin n))
   (V₃ V₅:Ω→Host n→Bool) (C₃ C₅:Ω→Fin n→Bool) (P₃ P₄ P₅:Ω→Field n)
   (vl₃:HasLaw ρ V₃ (fun _ => p₃/2)) (cl₃:HasLaw ρ C₃ (fun _ => p₃))
   (vl₅:HasLaw ρ V₅ (fun _ => p₅/2)) (cl₅:HasLaw ρ C₅ (fun _ => p₅))
   (pl₃:HasLaw ρ P₃ (rates q q)) (pl₄:HasLaw ρ P₄ (rates q q)) (pl₅:HasLaw ρ P₅ (rates q q))
   (vd₃:∀ w,Disjoint (bitSet (V₃ w)) (verts (P₃ w)))
   (cd₃:∀ w,Disjoint (bitSet (C₃ w)) (rainbowPool (P₃ w)))
   (vd₅:∀ w,Disjoint (bitSet (V₅ w)) (verts (P₅ w)))
   (cd₅:∀ w,Disjoint (bitSet (C₅ w)) (rainbowPool (P₅ w)))
   (freshV₃:∀ w,Disjoint (V₂ w) (bitSet (V₃ w)∪verts (P₃ w)))
   (freshC₃:∀ w,Disjoint (C₂ w) (bitSet (C₃ w)∪rainbowPool (P₃ w)))
   (freshV₄:∀ w,Disjoint (V₂ w∪(bitSet (V₃ w)∪verts (P₃ w))) (verts (P₄ w)))
   (freshC₄:∀ w,Disjoint (C₂ w∪(bitSet (C₃ w)∪rainbowPool (P₃ w))) (rainbowPool (P₄ w)))
   (freshV₅:∀ w,Disjoint ((V₂ w∪(bitSet (V₃ w)∪verts (P₃ w)))∪verts (P₄ w))
     (bitSet (V₅ w)∪verts (P₅ w)))
   (freshC₅:∀ w,Disjoint ((C₂ w∪(bitSet (C₃ w)∪rainbowPool (P₃ w)))∪rainbowPool (P₄ w))
     (bitSet (C₅ w)∪rainbowPool (P₅ w)))
   (s B:ℝ) (oldFail:prob ρ (fun w => ¬Anchored hn G R₂ U (f w) (V₂ w) (C₂ w) (W w) s)≤ B) :
   ∃ g:Ω→S ↪ Host n,
     prob ρ (fun w => ¬Anchored hn G S U (g w)
       (((V₂ w∪(bitSet (V₃ w)∪verts (P₃ w)))∪verts (P₄ w))∪(bitSet (V₅ w)∪verts (P₅ w)))
       (((C₂ w∪(bitSet (C₃ w)∪rainbowPool (P₃ w)))∪rainbowPool (P₄ w)) ∪
         (bitSet (C₅ w)∪rainbowPool (P₅ w))) (W w) s) ≤
       B+2*matchingError n l q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64):=by
 classical
 obtain ⟨T₃,cap₃,first₃,last₃,steps₃,_,law₃⟩:=KInduLLF.reservoirs
   l l0 q q0 q1 hn cubic G ∅ R₂ R₃ chain₃ p₃ p₃1 budget₃
 obtain ⟨T₅,cap₅,first₅,last₅,steps₅,_,law₅⟩:=KInduLLF.reservoirs
   l l0 q q0 q1 hn cubic G ∅ R₄ S chain₅ p₅ p₅1 budget₅
 let Q₃ w:=Ready hn (bitSet (V₃ w)∪verts (P₃ w)) (bitSet (C₃ w)∪rainbowPool (P₃ w)) cap₃
 let Q₅ w:=Ready hn (bitSet (V₅ w)∪verts (P₅ w)) (bitSet (C₅ w)∪rainbowPool (P₅ w)) cap₅
 let Q₄ w:=Robust hn (bitSet (P₄ w)) k
 let Old w:=Anchored hn G R₂ U (f w) (V₂ w) (C₂ w) (W w) s
 have fail₃:prob ρ (fun w => ¬Q₃ w)≤ matchingError n l q :=
   law₃ ρ nn V₃ C₃ P₃ vl₃ cl₃ pl₃ vd₃ cd₃
 have fail₅:prob ρ (fun w => ¬Q₅ w)≤ matchingError n l q :=
   law₅ ρ nn V₅ C₅ P₅ vl₅ cl₅ pl₅ vd₅ cd₅
 have fail₄:prob ρ (fun w => ¬Q₄ w)≤ (2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64):=by
   rw [pl₄ (fun v => ¬Robust hn (bitSet v) k)]
   have eq:rates (K:=Fin n) (V:=Host n) q q=(fun _ => q):=by funext a; cases a <;> rfl
   rw [eq]
   exact KShorPR.rate hn large q q0.le q1 k pathBudget
 let End (w:Ω) (g:S ↪ Host n):=Anchored hn G S U g
   (((V₂ w∪(bitSet (V₃ w)∪verts (P₃ w)))∪verts (P₄ w))∪(bitSet (V₅ w)∪verts (P₅ w)))
   (((C₂ w∪(bitSet (C₃ w)∪rainbowPool (P₃ w)))∪rainbowPool (P₄ w)) ∪
     (bitSet (C₅ w)∪rainbowPool (P₅ w))) (W w) s
 obtain ⟨fallback⟩:=Function.Embedding.nonempty_of_card_le
   (show Fintype.card S≤ Fintype.card (Host n) by simpa [Host] using card)
 have chooseEnd (w:Ω):∃ g:S ↪ Host n,Old w∧Q₃ w∧Q₄ w∧Q₅ w→End w g:=by
   by_cases good:Old w∧Q₃ w∧Q₄ w∧Q₅ w
   · obtain ⟨g,ok⟩:=KAnchC.finish G U R₂ R₃ R₄ S T₃ T₅ l
       first₃ last₃ first₅ last₅
       (fun i hi => ⟨(steps₃ ⟨i,hi⟩).1,(steps₃ ⟨i,hi⟩).2.1⟩)
       (fun i hi => ⟨(steps₅ ⟨i,hi⟩).1,(steps₅ ⟨i,hi⟩).2.1⟩)
       cap₃ cap₅ (fun i => (steps₃ i).2.2) (fun i => (steps₅ i).2.2) step hn (f w)
       (V₂ w) (bitSet (V₃ w)∪verts (P₃ w)) (bitSet (V₅ w)∪verts (P₅ w)) (W w)
       (C₂ w) (bitSet (C₃ w)∪rainbowPool (P₃ w)) (bitSet (C₅ w)∪rainbowPool (P₅ w)) s
       good.1 (P₄ w) k good.2.1 good.2.2.2 good.2.2.1 paths
       (freshV₃ w) (freshC₃ w) (freshV₄ w) (freshC₄ w) (freshV₅ w) (freshC₅ w)
     exact ⟨g,fun _ => ok⟩
   · exact ⟨fallback,fun yes => (good yes).elim⟩
 choose g valid using chooseEnd
 refine ⟨g,?_⟩
 have tails:=KSmalTR.three ρ nn (fun w => ¬Q₃ w) (fun w => ¬Q₄ w)
   (fun w => ¬Q₅ w) (fun w => ¬Q₃ w ∨ ¬Q₄ w ∨ ¬Q₅ w) (fun _ h => h)
 have all:=KSmalTS.union ρ nn (fun w => ¬End w (g w)) (fun w => ¬Old w)
   (fun w => ¬Q₃ w ∨ ¬Q₄ w ∨ ¬Q₅ w) (by
     intro w no
     by_contra! yes
     exact no (valid w ⟨yes.1,yes.2.1,yes.2.2.1,yes.2.2.2⟩))
 linarith
end KAnchCF

namespace KCaseANE
open Filter Topology KThre KCaseANS KAnchCF
noncomputable def error (n:ℕ):ℝ :=
 (14*(n:ℝ)+4)*Real.exp (-(q n)^2*n/(131072*(d n:ℝ)^12))+
 (2*Real.exp (-((beta n)^2/1048576)^2*n)+n*Real.exp (-(beta n/16)^2*d n))+
 2*matchingError n ((d n)^8) (q n)+(2*(n:ℝ)+1)^2*Real.exp (1-(q n)^5*n/64)
theorem matching_error :
   Tendsto (fun n => matchingError n ((d n)^8) (q n)) atTop (𝓝 0):=by
 have c0:0 < coefficient:=by dsimp [coefficient]; positivity
 have reg:=KThreT.regularity 56376 1024 (coefficient^3/54) (by positivity)
 have res:=KThreT.linear_concentration 2088 1024 (1/8) (by norm_num)
 have total:=(reg.const_mul 4).add (res.const_mul 2)
 simp only [mul_zero,add_zero] at total
 apply total.congr
 intro n
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have κ:(KMatcS.scale (q n/((d n)^8:ℕ)))^3/54=
     (coefficient^3/54)/(scale n:ℝ)^56376:=by
   rw [matching_scale]
   simp only [div_pow,← pow_mul]
   ring
 have reserve:-((q n/((d n)^8:ℕ))*(q n/((d n)^8:ℕ))*n)/8=
     -(1/8:ℝ)*n/(scale n:ℝ)^2088:=by
   rw [(identities n).2.2.1]
   field_simp
   <;> ring
 unfold matchingError
 simp only [κ,reserve]
 simp only [d,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,← pow_mul]
 ring
theorem exponents (n:ℕ) :
   -(q n)^2*n/(131072*(d n:ℝ)^12)=-(1/131072:ℝ)*n/(scale n:ℝ)^1576 ∧
   -((beta n)^2/1048576)^2*n=-(1/(1048576^2):ℝ)*n/(scale n:ℝ)^32 ∧
   -(beta n/16)^2*d n=-(1/256:ℝ)*(scale n:ℝ)^112 ∧
   1-(q n)^5*n/64=1-(1/64:ℝ)*n/(scale n:ℝ)^100:=by
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 dsimp [q,beta,d]
 push_cast
 refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
theorem tendsto_error:Tendsto error atTop (𝓝 0):=by
 have s1:=KThreD.concentration 1576 1 (1/131072) (by norm_num)
 have s0:=KThreD.concentration 1576 0 (1/131072) (by norm_num)
 have small:=(s1.const_mul 14).add (s0.const_mul 4)
 have star:=KThreD.concentration 32 0 (1/(1048576^2)) (by norm_num)
 have leaves:=KThreT.stars 112 1 (by decide) (1/256) (by norm_num)
 have p2:=KThreD.concentration 100 2 (1/64) (by norm_num)
 have p1:=KThreD.concentration 100 1 (1/64) (by norm_num)
 have p0:=KThreD.concentration 100 0 (1/64) (by norm_num)
 have path:=(((p2.const_mul 4).add (p1.const_mul 4)).add p0).const_mul (Real.exp 1)
 have total:=((small.add ((star.const_mul 2).add leaves)).add (matching_error.const_mul 2)).add path
 simp only [mul_zero,add_zero] at total
 apply total.congr
 intro n
 unfold error
 rw [(exponents n).1,(exponents n).2.1,(exponents n).2.2.1,(exponents n).2.2.2]
 have pathid:Real.exp (1-(1/64:ℝ)*n/(scale n:ℝ)^100) =
     Real.exp 1*Real.exp (-(1/64:ℝ)*n/(scale n:ℝ)^100):=by
   rw [← Real.exp_add]
   congr 1
   ring
 rw [pathid]
 simp only [pow_zero,pow_one,one_mul]
 ring
end KCaseANE

namespace KInduSt
open Finset SimpleGraph KLeafP KStarS
variable {A:Type*} [DecidableEq A] {K:Finset A}
def lift (S:Finset K):Finset A:=S.image Subtype.val
@[simp] theorem lift_card (S:Finset K):(lift S).card=S.card :=
 card_image_of_injective _ Subtype.val_injective
theorem lift_subset (S:Finset K):lift S⊆K:=by
 intro a ha; obtain ⟨x,_,rfl⟩:=mem_image.mp ha; exact x.property
theorem lift_mono {R S:Finset K} (rs:R⊆S):lift R⊆lift S:=image_subset_image rs
@[simp] theorem lift_sdiff (R S:Finset K):lift (R \ S)=lift R \ lift S :=
 image_sdiff R S Subtype.val_injective
@[simp] theorem lift_empty:lift (∅:Finset K)=∅:=by simp [lift]
noncomputable def equiv (S:Finset K):S ≃ lift S :=
 Equiv.ofBijective (fun x => ⟨x.val.val,mem_image_of_mem _ x.property⟩) ⟨
   fun a b eq => Subtype.ext (Subtype.ext (congrArg (fun z:lift S => z.val) eq)),by
     intro y
     obtain ⟨x,hx,eq⟩:=mem_image.mp y.property
     exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩
@[simp] theorem equiv_val (S:Finset K) (x:S):(equiv S x).val=x.val.val:=rfl
@[simp] theorem equiv_symm_val (S:Finset K) (x:lift S) :
   ((equiv S).symm x).val.val=x.val:=by
 exact congrArg Subtype.val ((equiv S).apply_symm_apply x)
theorem leaf (G:SimpleGraph A) (S:Finset K) (x y:K)
   (h:At (G.induce (K:Set A)) S x y):At G (lift S) x.val y.val:=by
 refine ⟨mem_image_of_mem _ h.1,mem_image_of_mem _ h.2.1,h.2.2.1,?_⟩
 intro z hz edge
 obtain ⟨a,ha,rfl⟩:=mem_image.mp hz
 exact congrArg Subtype.val (h.2.2.2 a ha edge)
theorem batch (G:SimpleGraph A) (S Q:Finset K)
   (h:Batch (G.induce (K:Set A)) S Q):Batch G (lift S) (lift Q):=by
 obtain ⟨qs,parent,place,leaves⟩:=h
 let p:lift Q ↪ A:=((equiv Q).symm.toEmbedding.trans parent).trans
   (Function.Embedding.subtype (fun a => a∈K))
 refine ⟨lift_mono qs,p,?_,?_⟩
 · intro x
   have h:=mem_image_of_mem Subtype.val (place ((equiv Q).symm x))
   change p x∈lift (S \ Q) at h
   rwa [lift_sdiff] at h
 · intro x
   have h:=leaf G S _ _ (leaves ((equiv Q).symm x))
   simpa [p] using h
theorem disjoint_lift {R S:Finset K} (h:Disjoint R S):Disjoint (lift R) (lift S):=by
 apply Finset.disjoint_left.mpr
 intro a ha hb
 obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
 obtain ⟨y,hy,eq⟩:=mem_image.mp hb
 exact Finset.disjoint_left.mp h hx ((Subtype.ext eq:y=x) ▸ hy)
theorem restores (G:SimpleGraph A) {keep R S:Finset K} {l:ℕ}
   (h:Restores (G.induce (K:Set A)) keep l R S) :
   Restores G (lift keep) l (lift R) (lift S):=by
 induction h with
 | nil S => exact .nil (lift S)
 | @step l R S Q previous h clean ih =>
   rw [lift_sdiff] at ih
   exact .step ih (batch G S Q h) (disjoint_lift clean)
theorem stars (G:SimpleGraph A) (R S:Finset K) (d:ℕ)
   (h:AddsStars (G.induce (K:Set A)) d R S):AddsStars G d (lift R) (lift S):=by
 classical
 obtain ⟨Q,qs,eq,parent,leaves,large⟩:=h
 let p (x:lift Q):lift R:=equiv R (parent ((equiv Q).symm x))
 refine ⟨lift Q,lift_mono qs,by rw [eq,lift_sdiff],p,?_,?_⟩
 · intro x
   have h:=leaf G S _ _ (leaves ((equiv Q).symm x))
   simpa [p] using h
 · intro y used
   obtain ⟨x,hx⟩:=used
   have used₀:∃ x,parent x=(equiv R).symm y:=by
     refine ⟨(equiv Q).symm x,?_⟩
     apply (equiv R).injective
     simpa [p] using hx
   apply (large ((equiv R).symm y) used₀).trans
   apply card_le_card_of_injOn (equiv Q)
   · intro z hz
     have h:=(mem_filter.mp hz).2
     apply mem_filter.mpr
     refine ⟨mem_univ _,?_⟩
     simpa [p,h]
   · intro a _ b _ eq; exact (equiv Q).injective eq
end KInduSt

namespace KInduSt
open Finset SimpleGraph KPathE KTreeS
theorem joined_congr {I J:Type*} (e:I ≃ J) (R:I→I→Prop) (S:J→J→Prop)
   (adj:∀ i j,S (e i) (e j) ↔ R i j) {b:ℕ} (u v:Fin b→I)
   (a c:I ⊕ (Fin b × Bool)) :
   let m:=Equiv.sumCongr e (Equiv.refl (Fin b × Bool))
   Joined S (e ∘ u) (e ∘ v) (m a) (m c) ↔ Joined R u v a c:=by
 let m:=Equiv.sumCongr e (Equiv.refl (Fin b × Bool))
 have ep (i s):(m (endpoints u v i s).1,m (endpoints u v i s).2)=
     endpoints (e ∘ u) (e ∘ v) i s:=by cases s <;> rfl
 constructor
 · intro h
   rcases h with ⟨i,j,edge,ai,cj⟩|⟨i,s,h|h⟩
   · refine Or.inl ⟨e.symm i,e.symm j,(adj _ _).mp (by simpa using edge),?_,?_⟩
     · apply m.injective; simpa [m] using ai
     · apply m.injective; simpa [m] using cj
   · have eq:=h.trans (ep i s).symm
     exact Or.inr ⟨i,s,Or.inl (Prod.ext (m.injective (congrArg Prod.fst eq))
       (m.injective (congrArg Prod.snd eq)))⟩
   · have eq:=h.trans (ep i s).symm
     exact Or.inr ⟨i,s,Or.inr (Prod.ext (m.injective (congrArg Prod.fst eq))
       (m.injective (congrArg Prod.snd eq)))⟩
 · intro h
   rcases h with ⟨i,j,edge,rfl,rfl⟩|⟨i,s,h|h⟩
   · exact Or.inl ⟨e i,e j,(adj _ _).mpr edge,rfl,rfl⟩
   · exact Or.inr ⟨i,s,Or.inl ((congrArg (fun z => (m z.1,m z.2)) h).trans (ep i s))⟩
   · exact Or.inr ⟨i,s,Or.inr ((congrArg (fun z => (m z.1,m z.2)) h).trans (ep i s))⟩
theorem paths {A:Type*} [DecidableEq A] (G:SimpleGraph A) {K:Finset A}
   (R S:Finset K) {b:ℕ} (h:AddsPaths (G.induce (K:Set A)) b R S) :
   AddsPaths G b (lift R) (lift S):=by
 classical
 obtain ⟨u,v,e,left,inj,adj⟩:=h
 let m:=Equiv.sumCongr (equiv R) (Equiv.refl (Fin b × Bool))
 let e':=m.symm.trans (e.trans (equiv S))
 refine ⟨equiv R ∘ u,equiv R ∘ v,e',?_,?_,?_⟩
 · intro a
   change (e (.inl ((equiv R).symm a))).val.val=a.val
   rw [left,equiv_symm_val]
 · intro x y eq
   apply inj
   apply (equiv R).injective
   simpa only [Function.comp_apply,apply_ite] using eq
 · intro a c
   change (G.induce (K:Set A)).Adj (e (m.symm a)).val (e (m.symm c)).val ↔ _
   apply (adj (m.symm a) (m.symm c)).trans
   have h:=joined_congr (equiv R)
     (fun x y:R => (G.induce (K:Set A)).Adj x.val y.val)
     (fun x y:lift R => G.Adj x.val y.val) (fun _ _ => Iff.rfl) u v (m.symm a) (m.symm c)
   convert h.symm using 1 <;> simp [m]
end KInduSt

namespace KInduSp
open Finset SimpleGraph KLeafP KStarS KTreeS KInduSt
theorem split {A:Type*} [DecidableEq A] (G:SimpleGraph A) (K U:Finset A)
   (tree:(G.induce (K:Set A)).IsTree) (uk:U⊆K)
   (d:ℕ) (large:16≤ d) (order:4*d^2≤ K.card) (marked:K.card≤ d^3*U.card) :
   ∃ R₁ R₂ R₃ R₄:Finset A,∃ b:ℕ,
     R₁⊆R₂∧R₂⊆R₃∧R₃⊆R₄∧R₄⊆K ∧
     d*R₁.card≤ K.card∧K.card≤ d^6*(U∩R₁).card ∧
     AddsStars G d R₁ R₂∧Restores G ∅ (d^8) R₂ R₃ ∧
     d*b≤ K.card∧AddsPaths G b R₃ R₄∧Restores G ∅ (d^8) R₄ K:=by
 classical
 let U':Finset K:=univ.filter (fun a => a.val∈U)
 have ueq:lift U'=U:=by
   ext a
   constructor
   · intro h
     obtain ⟨x,hx,rfl⟩:=mem_image.mp h
     exact (mem_filter.mp hx).2
   · intro h
     exact mem_image.mpr ⟨⟨a,uk h⟩,by simp [U',h],rfl⟩
 have ucard:U'.card=U.card:=by rw [← lift_card,ueq]
 obtain ⟨T₁,T₂,T₃,T₄,b,s₁,s₂,s₃,small,marks,star,first,pathCount,path,last⟩ :=
   KTreeS.split (G.induce (K:Set A)) tree U' d large
     (by simpa using order) (by simpa [ucard] using marked)
 have markeq:(U'∩T₁).card=(U∩lift T₁).card:=by
   rw [← lift_card]
   have eq:lift (U'∩T₁)=lift U'∩lift T₁:=image_inter _ _ Subtype.val_injective
   rw [eq,ueq]
 refine ⟨lift T₁,lift T₂,lift T₃,lift T₄,b,lift_mono s₁,lift_mono s₂,lift_mono s₃,
   lift_subset T₄,?_,?_,KInduSt.stars G T₁ T₂ d star,?_,?_,
   KInduSt.paths G T₃ T₄ path,?_⟩
 · simpa using small
 · simpa [markeq] using marks
 · simpa using KInduSt.restores G first
 · simpa using pathCount
 · simpa [KInduSt.lift] using KInduSt.restores G last
end KInduSp

namespace KSmalSSF
open Finset SimpleGraph KRese KCoup KFiniL
open KCyclP KExacR KStarCo KSmalC
open KPresSTF KAnchSF
abbrev Space (Ω:Type*) (n:ℕ):=KLargSE.Space (Ω × KSmalTL.Space n) n
def original {Ω:Type*} {n:ℕ} (w:Space Ω n):=(KLargSE.original w).1
open Classical in
theorem marked_card {A:Type*} [DecidableEq A] (U R:Finset A) :
   (univ.filter (fun a:R => a.val∈U)).card=(U∩R).card:=by
 apply card_bij (fun a _ => a.val)
 · intro a ha; exact mem_inter.mpr ⟨(mem_filter.mp ha).2,a.property⟩
 · intro a _ b _ eq; exact Subtype.ext eq
 · intro a ha
   exact ⟨⟨a,(mem_inter.mp ha).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp ha).1⟩,rfl⟩
set_option maxHeartbeats 500000 in
theorem start {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (R S U:Finset A) (d:ℕ) (step:KStarS.AddsStars G d R S)
   (q ν p β γ:ℝ) (q0:0 < q) (q1:q≤ 1) (ν0:0 < ν) (νq:ν≤ q^2/65536)
   (p1:p < 1) (β0:0 < β) (βp:β < p) (γ0:0≤ γ) (γsmall:γ≤ β^2/1048576)
   {n:ℕ} (hn:0 < n) (large:65536≤ β^2*n)
   (small:(R.card:ℝ)≤ (q^2/65536)*n)
   (lo:ν*n/2≤ ((U∩R).card:ℝ)) (hi:((U∩R).card:ℝ)≤ ν*n)
   (budget:(S.card:ℝ)-R.card≤ (1-p)*n) (card:S.card≤ 2*n+1)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (P:Ω→Field n) (pl:HasLaw ρ P (rates q q))
   (X:Ω→Host n→Bool) (Y:Ω→Fin n→Bool)
   (xl:HasLaw ρ X (fun _ => γ)) (yl:HasLaw ρ Y (fun _ => γ))
   (pv:∀ w,verts (P w)⊆bitSet (X w)) (pc:∀ w,rainbowPool (P w)⊆bitSet (Y w))
   (ZV:Ω→Finset (Host n)) (ZC:Ω→Finset (Fin n))
   (zv:∀ w,ZV w⊆bitSet (X w)) (zc:∀ w,ZC w⊆bitSet (Y w))
   (dv:∀ w,Disjoint (verts (P w)) (ZV w))
   (dc:∀ w,Disjoint (rainbowPool (P w)) (ZC w)) :
   ∃ (θ:Space Ω n→ℝ) (V:Space Ω n→Host n→Bool)
     (C:Space Ω n→Fin n→Bool) (W:Space Ω n→Field n) (g:Space Ω n→S ↪ Host n),
     (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E (original w))=prob ρ E) ∧
     HasLaw θ V (fun _ => 1-p+β)∧HasLaw θ C (fun _ => 1-p+β) ∧
     KPair.Raise ρ X γ θ V (1-p+β) original ∧ KPair.Raise ρ Y γ θ C (1-p+β) original ∧
     HasLaw θ W (rates (q/2) (q/2))∧(∀ w,bitSet (W w)⊆bitSet (P (original w))) ∧
     (∀ w,bitSet (X (original w))⊆bitSet (V w)) ∧
     (∀ w,bitSet (Y (original w))⊆bitSet (C w)) ∧
     prob θ (fun w => ¬Anchored hn G S U (g w)
       (bitSet (V w) \ (ZV (original w)∪verts (W w)))
       (bitSet (C w) \ (ZC (original w)∪rainbowPool (W w))) (verts (W w)) ((q*ν/8)*n)) ≤
       (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
         (2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d)):=by
 classical
 let label (a:R):=decide (a.val∈U)
 have count:(designated label).card=(U∩R).card:=by
   simpa [designated,label] using marked_card U R
 obtain ⟨τ,W,f,pos,left,wl,sub,fail⟩:=KPresSTF.selected
   q ν q0 q1 ν0 νq hn (G.induce (R:Set A)) (forest.induce _) label
   (by simpa using small) (by rwa [count]) (by rwa [count]) ρ nn P pl
 let XV (w:Ω × KSmalTL.Space n):=X w.1
 let YC (w:Ω × KSmalTL.Space n):=Y w.1
 let RV (w:Ω × KSmalTL.Space n):=ZV w.1∪verts (W w)
 let RC (w:Ω × KSmalTL.Space n):=ZC w.1∪rainbowPool (W w)
 have vx:HasLaw τ XV (fun _ => γ):=fun E => (left _).trans (xl E)
 have cy:HasLaw τ YC (fun _ => γ):=fun E => (left _).trans (yl E)
 have wv (w):verts (W w)⊆verts (P w.1):=by
   intro a ha
   have h:=sub w (show Sum.inr a∈bitSet (W w) by simpa [bitSet,verts] using ha)
   simpa [bitSet,verts] using h
 have wc (w):rainbowPool (W w)⊆rainbowPool (P w.1):=by
   intro a ha
   have h:=sub w (show Sum.inl a∈bitSet (W w) by simpa [bitSet,rainbowPool] using ha)
   simpa [bitSet,rainbowPool] using h
 have rv (w):RV w⊆bitSet (XV w):=union_subset (zv w.1) ((wv w).trans (pv w.1))
 have rc (w):RC w⊆bitSet (YC w):=union_subset (zc w.1) ((wc w).trans (pc w.1))
 have old:prob τ (fun w => ¬Anchored hn G R U (f w)
     (bitSet (XV w) \ RV w) (bitSet (YC w) \ RC w) (verts (W w)) ((q*ν/8)*n)) ≤
     (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768):=by
   apply (prob_mono τ pos ?_).trans fail
   intro w no good
   apply no
   refine ⟨⟨good.1.1,?_,?_⟩,?_⟩
   · intro a
     have h:=good.1.2.1 a
     have loc:f w a∈verts (P w.1)∧f w a∉verts (W w):=by
       simpa [verts,bitSet,KSmalTL.minus] using h
     exact mem_sdiff.mpr ⟨pv _ loc.1,fun bad => (mem_union.mp bad).elim
       (fun h => disjoint_left.mp (dv _) loc.1 h) loc.2⟩
   · intro a b e
     have h:=good.1.2.2 a b e
     have loc:KRandS.nd n hn (f w a) (f w b)∈rainbowPool (P w.1) ∧
         KRandS.nd n hn (f w a) (f w b)∉rainbowPool (W w):=by
       simpa [rainbowPool,KSmalTL.minus] using h
     exact mem_sdiff.mpr ⟨pc _ loc.1,fun bad => (mem_union.mp bad).elim
       (fun h => disjoint_left.mp (dc _) loc.1 h) loc.2⟩
   · simpa [anchors,designated,label] using good.2
 obtain ⟨θ,V,C,g,pos',keep,vl,cl,trV,trC,vsub,csub,bound⟩:=KAnchSF.extension
   G R S U d step p β p1 β0 βp hn large budget card τ pos f XV YC γ γ0 γsmall vx cy
   RV (fun w => verts (W w)) RC rv rc ((q*ν/8)*n) _ old
 refine ⟨θ,V,C,fun w => W (KLargSE.original w),g,pos',
   fun E => (keep _).trans (left E),vl,cl,fun D r h=>trV (fun z=>D z.1) r (KPair.lift (X:=fun z=>KReseE.flip (X z)) (W:=D) (p:=1-γ) (q:=r) (θ:=τ) (ρ:=ρ) Prod.fst left h),fun D r h=>trC (fun z=>D z.1) r (KPair.lift (X:=fun z=>KReseE.flip (Y z)) (W:=D) (p:=1-γ) (q:=r) (θ:=τ) (ρ:=ρ) Prod.fst left h),fun E => (keep _).trans (wl E),
   fun w => sub _,vsub,csub,?_⟩
 apply (prob_mono θ pos' ?_).trans bound
 intro w no good
 exact no good.2
end KSmalSSF

namespace KPathCBC
open Finset KFiniL KCateR
/-- Individual coordinates can impose different categorical events. -/
theorem cylinder {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] (rate : A → J → ℝ)
    (event : A → J → Prop) [DecidableRel event] :
    prob (productMass rate) (fun sample => ∀ a, event a (sample a)) =
      ∏ a, ∑ j, if event a j then rate a j else 0 := by
  classical
  unfold prob
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro sample _
  by_cases good : ∀ a, event a (sample a)
  · simp only [if_pos good,productMass]
    exact prod_congr rfl fun a _ => (if_pos (good a)).symm
  · push Not at good
    obtain ⟨a,no⟩ := good
    rw [if_neg (fun yes => no (yes a))]
    exact (prod_eq_zero (mem_univ a) (if_neg no)).symm
/-- Selecting different prescribed labels on disjoint coordinate sets
gives the mixed inclusion identity used by the Case B H1 reservoirs. -/
theorem mixed {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] (rate : A → J → ℝ)
    (normal : ∀ a, ∑ j, rate a j = 1) (B C : Finset A) (apart : Disjoint B C)
    (main small : J) (p q : ℝ) (pExact : ∀ a ∈ B, rate a main = p)
    (qExact : ∀ a ∈ C, rate a small = q) :
    prob (productMass rate) (fun sample => (∀ a ∈ B, sample a = main) ∧
      (∀ a ∈ C, sample a = small)) = p^B.card*q^C.card := by
  classical
  let event (a : A) (j : J) := (a ∈ B → j = main) ∧ (a ∈ C → j = small)
  have eventEq (sample : A → J) : (∀ a, event a (sample a)) ↔
      (∀ a ∈ B, sample a = main) ∧ (∀ a ∈ C, sample a = small) :=
    ⟨fun h => ⟨fun a ha => (h a).1 ha,fun a ha => (h a).2 ha⟩,
      fun h a => ⟨h.1 a,h.2 a⟩⟩
  have factor (a : A) : (∑ j, if event a j then rate a j else 0) =
      (if a ∈ B then p else 1)*(if a ∈ C then q else 1) := by
    by_cases hb : a ∈ B
    · have hc : a∉C := fun h => disjoint_left.mp apart hb h
      simp [event,hb,hc,pExact a hb]
    · by_cases hc : a ∈ C
      · simp [event,hb,hc,qExact a hc]
      · simp [event,hb,hc,normal]
  have equality : (fun sample : A → J => (∀ a ∈ B, sample a = main) ∧ (∀ a ∈ C, sample a = small)) =
      (fun sample : A → J => ∀ a, event a (sample a)) := by
    funext sample
    exact propext (eventEq sample).symm
  rw [equality]
  rw [cylinder,prod_congr rfl (fun a _ => factor a),prod_mul_distrib]
  have product (D : Finset A) (r : ℝ) : (∏ a, if a ∈ D then r else 1) = r^D.card := by
    rw [← prod_filter]
    simp
  rw [product,product]
end KPathCBC

namespace KPair
open Finset KRese KFiniL
theorem project {Ω A B:Type*} [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
 {ρ:Ω→ℝ} {X W:Ω→A→Bool} {p q:ℝ} (e:B ↪ A) (h:Mix ρ X W p q):
 Mix ρ (fun w i=>X w (e i)) (fun w i=>W w (e i)) p q:=by
 intro S T d
 have hd:Disjoint (S.map e) (T.map e):=by simpa using d
 have b:=h _ _ hd
 rw [card_map,card_map] at b
 refine Eq.trans ?_ b
 unfold prob
 apply sum_congr rfl
 intro w _
 simp [Finset.subset_iff,bitSet]
end KPair

namespace KInitR
open Finset KRese KCoup KCateR KFiniL
theorem build {A J:Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
   (r:J→A→ℝ) (r0:∀ j a,0≤ r j a) (budget:∀ a,∑ j,r j a≤ 1) :
   ∃ (ρ:(A→Option J)→ℝ) (U:(A→Option J)→A→Bool)
     (Z:J→(A→Option J)→A→Bool),
     (∀ w,0≤ ρ w)∧HasLaw ρ U (fun a => ∑ j,r j a) ∧
     (∀ j,HasLaw ρ (Z j) (r j)) ∧
     (∀ (j:J) (p q:ℝ),(∀ a,∑ k,r k a=p)→(∀ a,r j a=q)→
       KPair.Mix ρ (fun w=>KReseE.flip (U w)) (Z j) (1-p) q) ∧
     (∀ w,bitSet (U w)=univ.biUnion (fun j => bitSet (Z j w))) ∧
     (∀ j w,bitSet (Z j w)⊆bitSet (U w)) ∧
     ∀ w,Pairwise (fun j k => Disjoint (bitSet (Z j w)) (bitSet (Z k w))):=by
 classical
 let R (a:A):Option J→ℝ
   | none => 1-∑ j,r j a
   | some j => r j a
 let ρ:=productMass R
 let U (w:A→Option J) (a:A):=(w a).isSome
 let Z (j:J) (w:A→Option J) (a:A):=decide (w a=some j)
 have pos (w):0≤ ρ w:=by
   apply prod_nonneg; intro a _
   cases h:w a with
   | none => exact sub_nonneg.mpr (budget a)
   | some j => exact r0 j a
 have ul:HasLaw ρ U (fun a => ∑ j,r j a):=by
   apply unary R (fun _ o => o.isSome)
   intro a b; cases b <;> simp [R]
 have zl (j):HasLaw ρ (Z j) (r j):=by
   apply unary R (fun _ o => decide (o=some j))
   intro a b
   have all:(∑ o,R a o)=1:=by simp [R]
   have hit:(∑ o,if o=some j then R a o else 0)=r j a:=by simp [R]
   cases b
   · have both:(∑ o,if o=some j then R a o else 0)+
         (∑ o,if o≠some j then R a o else 0)=1:=by
       rw [← sum_add_distrib,← all]
       apply sum_congr rfl; intro o _; split <;> simp_all
     simp only [decide_eq_false_iff_not,Bool.false_eq_true,↓reduceIte]
     linarith
   · simpa using hit
 refine ⟨ρ,U,Z,pos,ul,zl,?_,?_,?_,?_⟩
 · intro j p q hp hq S T ds
   refine Eq.trans ?_ (KPathCBC.mixed R (fun a=>by simp [R]) S T ds none (some j)
     (1-p) q (fun a _=>congrArg (1-·) (hp a)) (fun a _=>hq a))
   unfold prob
   apply sum_congr rfl
   intro w _
   have sub:S⊆bitSet (KReseE.flip (U w)) ↔ ∀ a∈S,w a=none:=by
     simp [Finset.subset_iff,bitSet,KReseE.flip,U]
   have sub':T⊆bitSet (Z j w) ↔ ∀ a∈T,w a=some j:=by
     simp [Finset.subset_iff,bitSet,Z]
   simp [sub,sub',ρ]
 · intro w; ext a
   cases h:w a <;> simp [U,Z,bitSet,h]
 · intro j w a ha
   have h:w a=some j:=by simpa [Z,bitSet] using ha
   simp [U,bitSet,h]
 · intro w j k jk
   apply disjoint_left.mpr; intro a ja ka
   have hj:w a=some j:=by simpa [Z,bitSet] using ja
   have hk:w a=some k:=by simpa [Z,bitSet] using ka
   exact jk (Option.some.inj (hj.symm.trans hk))
end KInitR

namespace KFielP
open Finset KRese KCoup KFiniL
theorem colour_mass {K V:Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
   (c p:ℝ) (E:(K→Bool)→Prop) :
   mass (rates (V:=V) c p) (fun w => E (fun k => w (.inl k)))=prob (bitMass c) E:=by
 classical
 let e:=(Equiv.sumArrowEquivProdArrow K V Bool).symm
 unfold mass prob
 rw [← e.sum_comp,Fintype.sum_prod_type]
 have fac (k:K→Bool) (v:V→Bool) :
     weight (rates c p) (e (k,v))=bitMass c k*bitMass p v:=by
   unfold weight bitMass
   rw [Fintype.prod_sum_type]
   rfl
 have atC (k:K→Bool) (v:V→Bool):(fun i => e (k,v) (.inl i))=k:=rfl
 simp_rw [atC,fac]
 have norm:=bit_cylinders (A:=V) p ∅
 simp at norm
 apply sum_congr rfl
 intro k _
 by_cases h:E k <;> simp [h,← mul_sum,norm]
theorem marginals {K V Ω:Type*} [Fintype K] [Fintype V] [Fintype Ω]
   [DecidableEq K] [DecidableEq V] (ρ:Ω→ℝ) (W:Ω→K ⊕ V→Bool) (c p:ℝ)
   (law:HasLaw ρ W (rates c p)) :
   HasLaw ρ (fun w v => W w (.inr v)) (fun _ => p) ∧
   HasLaw ρ (fun w k => W w (.inl k)) (fun _ => c):=by
 constructor
 · intro E
   exact (law _).trans (KSmalTO.vertex_law c p E)
 · intro E
   exact (law _).trans (colour_mass c p E)
end KFielP

namespace KInitSLF
open Finset SimpleGraph KRese KCoup KFiniL
open KCyclP KExacR KAnchSF
abbrev Initial (n:ℕ):=(Fin n ⊕ Host n)→Option (Fin 6)
abbrev Space (n:ℕ):=KSmalSSF.Space (Initial n) n
noncomputable def reserveV {n:ℕ} (P:Fin 6→Field n) :=
 (univ.erase 0).biUnion (fun j => verts (P j))
noncomputable def reserveC {n:ℕ} (P:Fin 6→Field n) :=
 (univ.erase 0).biUnion (fun j => rainbowPool (P j))
set_option maxHeartbeats 500000 in
theorem start {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (R S U:Finset A) (d:ℕ) (step:KStarS.AddsStars G d R S)
   (q ν p β:ℝ) (q0:0 < q) (q6:6*q≤ 1) (ν0:0 < ν) (νq:ν≤ q^2/65536)
   (p1:p < 1) (β0:0 < β) (βp:β < p) (γsmall:6*q≤ β^2/1048576)
   {n:ℕ} (hn:0 < n) (large:65536≤ β^2*n)
   (small:(R.card:ℝ)≤ (q^2/65536)*n)
   (lo:ν*n/2≤ ((U∩R).card:ℝ)) (hi:((U∩R).card:ℝ)≤ ν*n)
   (budget:(S.card:ℝ)-R.card≤ (1-p)*n) (card:S.card≤ 2*n+1) :
   ∃ (θ:Space n→ℝ) (V:Space n→Host n→Bool) (C:Space n→Fin n→Bool)
     (P:Fin 6→Space n→Field n) (W:Space n→Field n) (g:Space n→S ↪ Host n),
     (∀ w,0≤ θ w) ∧
     HasLaw θ V (fun _ => 1-p+β)∧HasLaw θ C (fun _ => 1-p+β) ∧
     (∀ j,HasLaw θ (P j) (rates q q))∧HasLaw θ W (rates (q/2) (q/2)) ∧
     KPair.Mix θ (fun w=>KReseE.flip (V w)) (fun w x=>P 4 w (.inr x)) (p-β) q ∧
     KPair.Mix θ (fun w=>KReseE.flip (C w)) (fun w x=>P 4 w (.inl x)) (p-β) q ∧
     (∀ w,bitSet (W w)⊆bitSet (P 0 w)) ∧
     (∀ w,Pairwise (fun j k => Disjoint (bitSet (P j w)) (bitSet (P k w)))) ∧
     (∀ j w,verts (P j w)⊆bitSet (V w)) ∧
     (∀ j w,rainbowPool (P j w)⊆bitSet (C w)) ∧
     prob θ (fun w => ¬Anchored hn G S U (g w)
       (bitSet (V w) \ (reserveV (fun j => P j w)∪verts (W w)))
       (bitSet (C w) \ (reserveC (fun j => P j w)∪rainbowPool (W w))) (verts (W w)) ((q*ν/8)*n)) ≤
       (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
         (2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d)):=by
 classical
 obtain ⟨ρ,H,P,nn,hl,pl,mix,_,sub,dis⟩:=KInitR.build
   (fun _:Fin 6 => rates (K:=Fin n) (V:=Host n) q q)
   (fun _ a => by cases a <;> exact q0.le)
   (fun a => by cases a <;> simpa [rates] using q6)
 have law:HasLaw ρ H (rates (6*q) (6*q)):=by simpa [rates] using hl
 obtain ⟨xl,yl⟩:=KFielP.marginals ρ H (6*q) (6*q) law
 let X (w:Initial n) (v:Host n):=H w (.inr v)
 let Y (w:Initial n) (c:Fin n):=H w (.inl c)
 let ZV (w:Initial n):=reserveV (fun j => P j w)
 let ZC (w:Initial n):=reserveC (fun j => P j w)
 have sv (j w):verts (P j w)⊆bitSet (X w):=by
   intro a ha
   have h:=sub j w (show Sum.inr a∈bitSet (P j w) by simpa [verts,bitSet] using ha)
   simpa [X,bitSet] using h
 have sc (j w):rainbowPool (P j w)⊆bitSet (Y w):=by
   intro a ha
   have h:=sub j w (show Sum.inl a∈bitSet (P j w) by simpa [rainbowPool,bitSet] using ha)
   simpa [Y,bitSet] using h
 have zv (w):ZV w⊆bitSet (X w):=by
   intro a ha; obtain ⟨j,_,h⟩:=mem_biUnion.mp ha; exact sv j w h
 have zc (w):ZC w⊆bitSet (Y w):=by
   intro a ha; obtain ⟨j,_,h⟩:=mem_biUnion.mp ha; exact sc j w h
 have dv (w):Disjoint (verts (P 0 w)) (ZV w):=by
   apply Finset.disjoint_left.mpr
   intro a ha hb
   obtain ⟨j,hj,h⟩:=mem_biUnion.mp hb
   exact Finset.disjoint_left.mp (dis w (Ne.symm (mem_erase.mp hj).1))
     (show Sum.inr a∈bitSet (P 0 w) by simpa [verts,bitSet] using ha)
     (show Sum.inr a∈bitSet (P j w) by simpa [verts,bitSet] using h)
 have dc (w):Disjoint (rainbowPool (P 0 w)) (ZC w):=by
   apply Finset.disjoint_left.mpr
   intro a ha hb
   obtain ⟨j,hj,h⟩:=mem_biUnion.mp hb
   exact Finset.disjoint_left.mp (dis w (Ne.symm (mem_erase.mp hj).1))
     (show Sum.inl a∈bitSet (P 0 w) by simpa [rainbowPool,bitSet] using ha)
     (show Sum.inl a∈bitSet (P j w) by simpa [rainbowPool,bitSet] using h)
 obtain ⟨θ,V,C,W,g,pos,keep,vl,cl,tv,tc,wl,ws,vsub,csub,bound⟩:=KSmalSSF.start
   G forest R S U d step q ν p β (6*q) q0 (by linarith) ν0 νq p1 β0 βp
   (by positivity) γsmall hn large small lo hi budget card ρ nn (P 0) (pl 0) X Y xl yl
   (sv 0) (sc 0) ZV ZC zv zc dv dc
 refine ⟨θ,V,C,fun j w => P j (KSmalSSF.original w),W,g,pos,vl,cl,
   fun j E => (keep _).trans (pl j E),wl,?_,?_,ws,fun w => dis _,
   fun j w => (sv j _).trans (vsub w),fun j w => (sc j _).trans (csub w),bound⟩
 all_goals
   have pair:=mix 4 (6*q) q (fun a=>by cases a <;> simp [rates]) (fun a=>by cases a <;> rfl)
   rw [show p-β=1-(1-p+β) by ring]
 · exact tv (fun w x=>P 4 w (.inr x)) q (KPair.project (ρ:=ρ) (X:=fun w=>KReseE.flip (H w)) (W:=P 4) (p:=1-6*q) (q:=q) Function.Embedding.inr pair)
 · exact tc (fun w x=>P 4 w (.inl x)) q (KPair.project (ρ:=ρ) (X:=fun w=>KReseE.flip (H w)) (W:=P 4) (p:=1-6*q) (q:=q) Function.Embedding.inl pair)
end KInitSLF

namespace KCompP
open Finset KRese KCoup KFiniL
open KCateR KReseE
open KAdapS KThin
abbrev Labels' (A J:Type*):=A→Option J
theorem mask {Ω A J:Type*} [Fintype Ω] [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
 (ρ:Ω→ℝ) (nn:∀ w,0≤ρ w) (X:Ω→A→Bool) (t:ℝ) (t0:0<t)
 (xl:HasLaw ρ X (fun _=>t)) (v:J→ℝ) (v0:∀ j,0≤ v j) (vb:∑ j,v j≤ t):
 ∃ (θ:Ω × Labels' A J→ℝ) (V:J→Ω × Labels' A J→A→Bool),
 (∀ w,0≤θ w)∧(∀ E,prob θ (fun w=>E w.1)=prob ρ E)∧
 (∀ j,HasLaw θ (V j) (fun _=>v j)) ∧
 (∀ j,KPair.Track ρ X t θ (V j) (v j) Prod.fst)∧
 (∀ j w,bitSet (V j w)⊆bitSet (X w.1))∧
 ∀ w,Pairwise (fun j k=>Disjoint (bitSet (V j w)) (bitSet (V k w))):=by
 classical
 obtain ⟨σ,U,P,pos,ul,pl,_,_,_,dis⟩:=KInitR.build (fun j (_:A)=>v j/t)
   (fun j _=>div_nonneg (v0 j) t0.le) (fun _=>by rw [← sum_div]; exact (div_le_one t0).mpr vb)
 let V (j:J) (z:Ω × Labels' A J):=masked true (X z.1) (P j z.2)
 have sub (j:J) (z:Ω × Labels' A J):bitSet (V j z)=bitSet (X z.1)∩bitSet (P j z.2):=by
   ext a; simp [V,masked,bitSet]
 refine ⟨joint ρ σ,V,fun z=>mul_nonneg (nn _) (pos _),?_,?_,?_,?_,?_⟩
 · intro E
   rw [integrate]
   have norm:=KReseE.norm σ U _ ul
   unfold prob
   apply sum_congr rfl; intro w _
   by_cases h:E w <;> simp [h,norm]
 · intro j
   simpa [show t*(v j/t)=v j by field_simp,V] using
     mask_law ρ σ X (fun _=>P j) _ _ xl (fun _=>pl j)
 · exact fun j=>KPair.thin ρ σ X (fun _=>P j) t (v j/t) (v j) (fun _=>pl j) (by field_simp)
 · intro j w; rw [sub]; exact inter_subset_left
 · intro w j k ne
   rw [sub,sub]
   exact (dis _ ne).mono inter_subset_right inter_subset_right
abbrev Space (Ω A B J:Type*):=(Ω × Labels' A J) × Labels' B J
def original {Ω A B J:Type*} (w:Space Ω A B J):=w.1.1
theorem split {Ω A B J:Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype J]
   [DecidableEq A] [DecidableEq B] [DecidableEq J]
   (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (X:Ω→A→Bool) (Y:Ω→B→Bool)
   (t:ℝ) (t0:0<t) (xl:HasLaw ρ X (fun _ => 1-t)) (yl:HasLaw ρ Y (fun _ => 1-t))
   (v c:J→ℝ) (v0:∀ j,0≤ v j) (c0:∀ j,0≤ c j)
   (vb:∑ j,v j≤ t) (cb:∑ j,c j≤ t) :
   ∃ (θ:Space Ω A B J→ℝ) (V:J→Space Ω A B J→A→Bool)
     (C:J→Space Ω A B J→B→Bool),
     (∀ w,0≤ θ w)∧(∀ E,prob θ (fun w => E (original w))=prob ρ E) ∧
     (∀ j,HasLaw θ (V j) (fun _ => v j))∧(∀ j,HasLaw θ (C j) (fun _ => c j)) ∧
     (∀ j,KPair.Track ρ (fun w=>KReseE.flip (X w)) t θ (V j) (v j) original)∧
     (∀ j,KPair.Track ρ (fun w=>KReseE.flip (Y w)) t θ (C j) (c j) original)∧
     (∀ j w,Disjoint (bitSet (X (original w))) (bitSet (V j w))) ∧
     (∀ j w,Disjoint (bitSet (Y (original w))) (bitSet (C j w))) ∧
     (∀ w,Pairwise (fun j k => Disjoint (bitSet (V j w)) (bitSet (V k w)))) ∧
     (∀ w,Pairwise (fun j k => Disjoint (bitSet (C j w)) (bitSet (C k w)))):=by
 classical
 have nx:HasLaw ρ (fun w => flip (X w)) (fun _ => t):=by
   simpa using flip_law ρ X (fun _ => 1-t) xl
 have ny:HasLaw ρ (fun w => flip (Y w)) (fun _ => t):=by
   simpa using flip_law ρ Y (fun _ => 1-t) yl
 obtain ⟨τ,V,pos,left,vl,tv,vs,vd⟩:=mask ρ nn _ t t0 nx v v0 vb
 obtain ⟨θ,C,pos',keep,cl,tc,cs,cd⟩:=mask τ pos
   (fun w => KReseE.flip (Y w.1)) t t0 (fun E => (left _).trans (ny E)) c c0 cb
 refine ⟨θ,fun j w => V j w.1,C,pos',fun E => (keep _).trans (left E),
   fun j E => (keep _).trans (vl j E),cl,?_,?_,?_,?_,fun w => vd w.1,cd⟩
 · intro j D r h
   exact KPair.lift (θ:=θ) (ρ:=τ) (X:=V j) (W:=fun z=>D z.1) (p:=v j) (q:=r)
     Prod.fst keep (tv j D r h)
 · intro j D r h
   exact tc j (fun z=>D z.1) r (KPair.lift (θ:=τ) (ρ:=ρ) (X:=fun z=>KReseE.flip (Y z))
     (W:=D) (p:=t) (q:=r) Prod.fst left h)
 · intro j w
   apply disjoint_left.mpr
   intro a ha hb
   have h:=vs j w.1 hb
   have yes:X w.1.1 a=true:=(mem_filter.mp ha).2
   have no:KReseE.flip (X w.1.1) a=true:=(mem_filter.mp h).2
   simp [KReseE.flip,yes] at no
 · intro j w
   apply disjoint_left.mpr
   intro a ha hb
   have h:=cs j w hb
   have yes:Y w.1.1 a=true:=(mem_filter.mp ha).2
   have no:KReseE.flip (Y w.1.1) a=true:=(mem_filter.mp h).2
   simp [KReseE.flip,yes] at no
end KCompP

namespace KNearPA
open Finset
theorem allocate {A:Type*} [DecidableEq A] (old W:Finset A)
   (P:Fin 6→Finset A) (D:Fin 3→Finset A)
   (ps:∀ i,P i⊆old) (pp:Pairwise (fun i j => Disjoint (P i) (P j)))
   (ws:W⊆P 0) (od:∀ j,Disjoint old (D j))
   (dd:Pairwise (fun i j => Disjoint (D i) (D j))) :
   let O:=old \ ((univ.erase 0).biUnion P∪W)
   Disjoint O (D 0∪P 1) ∧
   Disjoint (O∪(D 0∪P 1)) (P 2) ∧
   Disjoint ((O∪(D 0∪P 1))∪P 2) (D 1∪P 3) ∧
   Disjoint (((O∪(D 0∪P 1))∪P 2)∪(D 1∪P 3)) (P 4) ∧
   Disjoint (((O∪(D 0∪P 1))∪P 2)∪(D 1∪P 3)) (D 2):=by
 classical
 let O:=old \ ((univ.erase 0).biUnion P∪W)
 have op (i:Fin 6) (ne:i≠0):Disjoint O (P i):=by
   apply disjoint_left.mpr
   intro a ha hp
   exact (mem_sdiff.mp ha).2 (mem_union_left _
     (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩,hp⟩))
 have oD (j):Disjoint O (D j):=(od j).mono_left sdiff_subset
 have pD (i j):Disjoint (P i) (D j):=(od j).mono_left (ps i)
 refine ⟨?_,?_,?_,?_,?_⟩
 · exact disjoint_union_right.mpr ⟨oD 0,op 1 (by decide)⟩
 · exact disjoint_union_left.mpr ⟨op 2 (by decide),
     disjoint_union_left.mpr ⟨(pD 2 0).symm,pp (by decide:(1:Fin 6)≠2)⟩⟩
 · simp only [disjoint_union_left,disjoint_union_right]
   exact ⟨⟨⟨oD 1,⟨dd (by decide:(0:Fin 3)≠1),pD 1 1⟩⟩,pD 2 1⟩,
     ⟨⟨op 3 (by decide),⟨(pD 3 0).symm,pp (by decide:(1:Fin 6)≠3)⟩⟩,
       pp (by decide:(2:Fin 6)≠3)⟩⟩
 · simp only [disjoint_union_left]
   exact ⟨⟨⟨op 4 (by decide),⟨(pD 4 0).symm,pp (by decide:(1:Fin 6)≠4)⟩⟩,
     pp (by decide:(2:Fin 6)≠4)⟩,⟨(pD 4 1).symm,pp (by decide:(3:Fin 6)≠4)⟩⟩
 · simp only [disjoint_union_left]
   exact ⟨⟨⟨oD 2,⟨dd (by decide:(0:Fin 3)≠2),pD 1 2⟩⟩,pD 2 2⟩,
     ⟨dd (by decide:(1:Fin 3)≠2),pD 3 2⟩⟩
end KNearPA

namespace KNearEF
open Finset SimpleGraph KLeafP KCyclP KExacR
open KCoup KRese KFiniL KAnchSF
open KMatcL KInitSLF KAnchCF
abbrev Space (n:ℕ):=KCompP.Space
 (KInitSLF.Space n) (Host n) (Fin n) (Fin 3)
theorem assemble {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (U R₁ R₂ R₃ R₄ S:Finset A) (d l:ℕ) (l0:0 < l)
   (stars:KStarS.AddsStars G d R₁ R₂)
   (chain₃:Restores G ∅ l R₂ R₃) (chain₅:Restores G ∅ l R₄ S)
   {b n:ℕ} (paths:KTreeS.AddsPaths G b R₃ R₄) (hn:0 < n)
   (large:16≤ n) (card₂:R₂.card≤ 2*n+1) (card:S.card≤ 2*n+1)
   (q ν p β p₃ p₅ v c:ℝ) (q0:0 < q) (q6:6*q≤ 1)
   (ν0:0 < ν) (νq:ν≤ q^2/65536) (p1:p < 1) (β0:0 < β) (βp:β < p)
   (γsmall:6*q≤ β^2/1048576) (starLarge:65536≤ β^2*n)
   (small:(R₁.card:ℝ)≤ (q^2/65536)*n)
   (lo:ν*n/2≤ ((U∩R₁).card:ℝ)) (hi:((U∩R₁).card:ℝ)≤ ν*n)
   (starBudget:(R₂.card:ℝ)-R₁.card≤ (1-p)*n)
   (p₃0:0≤ p₃) (p₅0:0≤ p₅) (p₃1:p₃≤ 1) (p₅1:p₅≤ 1) (v0:0≤ v) (c0:0≤ c)
   (budget₃:(R₃.card:ℝ)-R₂.card≤ p₃*n) (budget₅:(S.card:ℝ)-R₄.card≤ p₅*n)
   (allocV:p₃/2+p₅/2+v≤ p-β) (allocC:p₃+p₅+c≤ p-β)
   (cubic:18≤ (KMatcS.scale (q/l))^3*n)
   (k:ℕ) (pathCount:7*b≤ k) (pathBudget:(k:ℝ)≤ q^5*n/128) :
   ∃ (θ:Space n→ℝ) (V:Space n→Host n→Bool) (C:Space n→Fin n→Bool)
     (W:Space n→Field n) (g:Space n→S ↪ Host n),
     (∀ w,0≤ θ w)∧HasLaw θ V (fun _ => v)∧HasLaw θ C (fun _ => c) ∧
     HasLaw θ W (rates q q) ∧
     KPair.Mix θ V (fun w x=>W w (.inr x)) v q ∧
     KPair.Mix θ C (fun w x=>W w (.inl x)) c q ∧
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) ∧
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
     prob θ (fun w=>¬KStarCo.Core hn (g w) (fun a b=>G.Adj a.val b.val)
       (univ \ (bitSet (V w)∪verts (W w)))
       (univ \ (bitSet (C w)∪rainbowPool (W w)))) ≤
       (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
         (2*Real.exp (-(β^2/1048576)^2*n)+R₁.card*Real.exp (-(β/16)^2*d))+
         2*matchingError n l q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64):=by
 classical
 obtain ⟨ρ,X,Y,P,W,f,nn,xl,yl,pl,wl,mv,mc,ws,pp,pv,pc,startFail⟩:=KInitSLF.start
   G forest R₁ R₂ U d stars q ν p β q0 q6 ν0 νq p1 β0 βp γsmall hn starLarge
   small lo hi starBudget card₂
 let vr:Fin 3→ℝ:=![p₃/2,p₅/2,v]
 let cr:Fin 3→ℝ:=![p₃,p₅,c]
 have vr0 (j):0≤ vr j:=by fin_cases j <;> simp [vr] <;> positivity
 have cr0 (j):0≤ cr j:=by fin_cases j <;> simp [cr] <;> positivity
 have vrb:∑ j,vr j≤ p-β:=by simpa [vr,Fin.sum_univ_succ,add_assoc] using allocV
 have crb:∑ j,cr j≤ p-β:=by simpa [cr,Fin.sum_univ_succ,add_assoc] using allocC
 have rate:1-p+β=1-(p-β):=by ring
 obtain ⟨θ,DV,DC,pos,keep,dvl,dcl,tv,tc,vd,cd,vv,cc⟩:=KCompP.split ρ nn X Y
   (p-β) (by linarith) (by rwa [← rate]) (by rwa [← rate]) vr cr vr0 cr0 vrb crb
 let o:Space n→KInitSLF.Space n:=KCompP.original
 let V₂ (w:Space n):=bitSet (X (o w)) \ (reserveV (fun j => P j (o w))∪verts (W (o w)))
 let C₂ (w:Space n):=bitSet (Y (o w)) \ (reserveC (fun j => P j (o w))∪rainbowPool (W (o w)))
 have wv (z):verts (W z)⊆verts (P 0 z):=fun a ha => (in_v _ _).mp (ws z ((in_v _ _).mpr ha))
 have wc (z):rainbowPool (W z)⊆rainbowPool (P 0 z):=fun a ha => (in_c _ _).mp (ws z ((in_c _ _).mpr ha))
 have ppv (z):Pairwise (fun i j => Disjoint (verts (P i z)) (verts (P j z))):=by
   intro i j ne
   apply Finset.disjoint_left.mpr
   intro a ha hb
   exact Finset.disjoint_left.mp (pp z ne) ((in_v _ _).mpr ha) ((in_v _ _).mpr hb)
 have ppc (z):Pairwise (fun i j => Disjoint (rainbowPool (P i z)) (rainbowPool (P j z))):=by
   intro i j ne
   apply Finset.disjoint_left.mpr
   intro a ha hb
   exact Finset.disjoint_left.mp (pp z ne) ((in_c _ _).mpr ha) ((in_c _ _).mpr hb)
 have av (w:Space n):=KNearPA.allocate (bitSet (X (o w))) (verts (W (o w)))
   (fun j => verts (P j (o w))) (fun j => bitSet (DV j w)) (fun j => pv j (o w))
   (ppv (o w)) (wv (o w)) (fun j => vd j w) (vv w)
 have ac (w:Space n):=KNearPA.allocate (bitSet (Y (o w))) (rainbowPool (W (o w)))
   (fun j => rainbowPool (P j (o w))) (fun j => bitSet (DC j w)) (fun j => pc j (o w))
   (ppc (o w)) (wc (o w)) (fun j => cd j w) (cc w)
 have pl' (j):HasLaw θ (fun w => P j (o w)) (rates q q):=fun E => (keep _).trans (pl j E)
 have oldFail:prob θ (fun w => ¬Anchored hn G R₂ U (f (o w)) (V₂ w) (C₂ w)
     (verts (W (o w))) ((q*ν/8)*n)) ≤
     (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
       (2*Real.exp (-(β^2/1048576)^2*n)+R₁.card*Real.exp (-(β/16)^2*d)):=by
   exact (keep _).le.trans startFail
 obtain ⟨g,finishFail⟩:=KAnchCF.finish G U R₂ R₃ R₄ S l l0 chain₃ chain₅ paths hn
   large card q p₃ p₅ q0 (by linarith) p₃1 p₅1 budget₃ budget₅ cubic k pathCount pathBudget
   θ pos (fun w => f (o w)) V₂ (fun w => verts (W (o w))) C₂ (DV 0) (DV 1) (DC 0) (DC 1)
   (fun w => P 1 (o w)) (fun w => P 2 (o w)) (fun w => P 3 (o w))
   (by simpa [vr] using dvl 0) (by simpa [cr] using dcl 0)
   (by simpa [vr] using dvl 1) (by simpa [cr] using dcl 1) (pl' 1) (pl' 2) (pl' 3)
   (fun w => (vd 0 w).symm.mono_right (pv 1 (o w)))
   (fun w => (cd 0 w).symm.mono_right (pc 1 (o w)))
   (fun w => (vd 1 w).symm.mono_right (pv 3 (o w)))
   (fun w => (cd 1 w).symm.mono_right (pc 3 (o w)))
   (fun w => (av w).1) (fun w => (ac w).1)
   (fun w => (av w).2.1) (fun w => (ac w).2.1)
   (fun w => (av w).2.2.1) (fun w => (ac w).2.2.1) ((q*ν/8)*n) _ oldFail
 refine ⟨θ,DV 2,DC 2,fun w => P 4 (o w),g,pos,
   by simpa [vr] using dvl 2,by simpa [cr] using dcl 2,
   pl' 4,by simpa [vr] using tv 2 _ _ mv,
   by simpa [cr] using tc 2 _ _ mc,
   fun w => (vd 2 w).symm.mono_right (pv 4 (o w)),
   fun w => (cd 2 w).symm.mono_right (pc 4 (o w)),?_⟩
 apply (prob_mono θ pos ?_).trans finishFail
 intro w no good
 apply no
 refine ⟨good.1.1,?_,?_⟩
 · intro a
   refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
   intro bad
   rcases mem_union.mp bad with main|small
   · exact Finset.disjoint_left.mp (av w).2.2.2.2 (good.1.2.1 a) main
   · exact Finset.disjoint_left.mp (av w).2.2.2.1 (good.1.2.1 a) small
 · intro a b edge
   refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
   intro bad
   rcases mem_union.mp bad with main|small
   · exact Finset.disjoint_left.mp (ac w).2.2.2.2 (good.1.2.2 a b edge) main
   · exact Finset.disjoint_left.mp (ac w).2.2.2.1 (good.1.2.2 a b edge) small
end KNearEF

namespace KStarR
open Finset SimpleGraph KLeafP KStarS
open Classical in
theorem nonleaf_bound {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (R S:Finset A) (d:ℕ) (step:AddsStars G d R S) :
   ((S \ R).filter (fun x => G.degree x≠1)).card ≤
     Fintype.card A-S.card+R.card:=by
 classical
 obtain ⟨Q,qs,rfl,parent,leaf,_⟩:=step
 rw [Finset.sdiff_sdiff_eq_self qs]
 have independent (x y:Q):¬G.Adj x.val y.val:=by
   intro edge
   have eq:=(leaf x).2.2.2 y.val (qs y.property) edge
   exact (mem_sdiff.mp (parent x).property).2 (eq ▸ y.property)
 have empty:G.induce (Q:Set A)=⊥:=by
   ext x y
   exact iff_false_intro (independent x y)
 have partition:=KProtB.induced_edge_partition G Q
 have noEdges:(G.induce (Q:Set A)).edgeFinset.card=0:=by
   simp [empty]
 rw [noEdges,Nat.add_zero] at partition
 have edges:=KProtB.card_connectedComponent_add_card_edgeFinset G forest
 have positive (x:A) (hx:x∈Q):0 < G.degree x:=by
   rw [← G.card_neighborFinset_eq_degree,card_pos]
   exact ⟨(parent ⟨x,hx⟩).val,by simpa using (leaf ⟨x,hx⟩).2.2.1⟩
 have lower:Q.card+(Q.filter (fun x => G.degree x≠1)).card≤ ∑ x∈Q,G.degree x:=by
   calc
     _=∑ x∈Q,(1+(if G.degree x≠1 then 1 else 0)):=by
       simp [sum_add_distrib,card_filter]
     _≤ _:=sum_le_sum (fun x hx => by
       have:=positive x hx
       split_ifs <;> omega)
 have count:=card_sdiff_add_card_eq_card qs
 have size:=card_le_univ S
 omega
noncomputable def retained {A:Type*} [Fintype A] (G:SimpleGraph A) (k:ℕ):Finset A:=by
 classical
 exact univ.filter (fun w => ¬(G.degree w=1∧∃ v,G.Adj v w ∧
   k≤ (univ.filter (fun u => G.Adj v u∧G.degree u=1)).card))
theorem retained_bound {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (R S:Finset A) (d k:ℕ) (step:AddsStars G d R S) :
   (retained G k).card≤ 2*(Fintype.card A-S.card)+(k+2)*R.card:=by
 classical
 have badBound:=nonleaf_bound G forest R S d step
 obtain ⟨Q,qs,rfl,parent,leaf,_⟩:=step
 rw [Finset.sdiff_sdiff_eq_self qs] at badBound
 let L (v:A):=univ.filter (fun u => G.Adj v u∧G.degree u=1)
 let small (v:A):=if k≤ (L v).card then ∅ else L v
 let B:=Q.filter (fun x => G.degree x≠1)
 have cap (v:A):(small v).card≤ k:=by
   dsimp only [small]
   split_ifs with h
   · simp
   · omega
 have total:((S \ Q).biUnion small).card≤ (S \ Q).card*k:=by
   apply (card_biUnion_le ..).trans
   exact (sum_le_sum (fun v _ => cap v)).trans_eq (by simp)
 have cover:retained G k⊆(univ \ Q)∪B∪(S \ Q).biUnion small:=by
   intro x hx
   by_cases xq:x∈Q
   · by_cases deg:G.degree x=1
     · let v:=parent ⟨x,xq⟩
       have adj:G.Adj v.val x:=(leaf ⟨x,xq⟩).2.2.1.symm
       have low:¬k≤ (L v.val).card:=by
         intro high
         exact (mem_filter.mp hx).2 ⟨deg,v.val,adj,high⟩
       apply mem_union_right
       exact mem_biUnion.mpr ⟨v.val,v.property,by simp [small,low,L,adj,deg]⟩
     · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨xq,deg⟩))
   · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,xq⟩))
 have bound:=(card_le_card cover).trans (card_union_le ..)
 have first:=card_union_le (univ \ Q) B
 have outside:(univ \ Q).card=Fintype.card A-Q.card:=by
   rw [card_sdiff,inter_univ,card_univ]
 have count:=card_sdiff_add_card_eq_card qs
 have size:=card_le_univ S
 have qsize:=card_le_univ Q
 dsimp only [B] at first bound
 rw [outside] at first
 rw [Nat.add_mul,Nat.mul_comm k]
 omega
end KStarR

namespace KNearD
theorem budgets (n N a₁ a₂ a₃ a₄ d k P e η β:ℝ)
   (n0:0 < n) (P0:0 < P) (e0:0≤ e) (η0:0≤ η) (η1:η≤ 1)
   (β0:0 < β) (βP:β < P/4) (βe:β≤ e/2) (βη:β≤ η*e)
   (a₁0:0≤ a₁) (a₂0:0 < a₂) (h₁:a₁≤ a₂) (h₂:a₂≤ a₃)
   (h₃:a₃≤ a₄) (h₄:a₄≤ N) (order:N≤ (1-e)*n)
   (small:d*a₁≤ n) (hierarchy:k+2≤ P*d/4) (large:2≤ P*n/4)
   (retained:P*n≤ 2*(n+1-a₂)+(k+2)*a₁) :
   let p:=1-a₂/n
   let p₃:=(a₃-a₂)/n
   let p₅:=(N-a₄)/n
   β < p∧p < 1∧P/4≤ p ∧
   0≤ p₃∧p₃≤ 1∧0≤ p₅∧p₅≤ 1 ∧
   p₃/2+p₅/2+P/24≤ p-β∧p₃+p₅+(1-η)*e≤ p-β:=by
 have Nn:N≤ n:=by nlinarith
 have err:(k+2)*a₁≤ P*n/4:=by
   nlinarith
 have lower:P/4≤ 1-a₂/n:=by
   apply (mul_le_mul_iff_left₀ n0).mp
   rw [sub_mul,div_mul_cancel₀ _ n0.ne']
   nlinarith
 have upper:1-a₂/n < 1:=by have:=div_pos a₂0 n0; linarith
 have s₃:0≤ (a₃-a₂)/n:=div_nonneg (sub_nonneg.mpr h₂) n0.le
 have s₅:0≤ (N-a₄)/n:=div_nonneg (sub_nonneg.mpr h₄) n0.le
 have u₃:(a₃-a₂)/n≤ 1:=(div_le_one n0).mpr (by linarith)
 have u₅:(N-a₄)/n≤ 1:=(div_le_one n0).mpr (by linarith)
 have sum:(a₃-a₂)/n+(N-a₄)/n≤ (1-a₂/n)-e:=by
   apply (mul_le_mul_iff_left₀ n0).mp
   rw [add_mul,sub_mul,sub_mul,div_mul_cancel₀ _ n0.ne',div_mul_cancel₀ _ n0.ne',
     div_mul_cancel₀ _ n0.ne']
   nlinarith
 refine ⟨βP.trans_le lower,upper,lower,s₃,u₃,s₅,u₅,?_,?_⟩
 · nlinarith
 · nlinarith
end KNearD

namespace KNearTF
open Finset SimpleGraph KRese KCoup KFiniL
open KCyclP KExacR KAnchSF KAnchCF
set_option maxHeartbeats 1600000 in
theorem embed {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (K U:Finset A) (tree:(G.induce (K:Set A)).IsTree) (uk:U⊆K)
   (n d kStar:ℕ) (hn:0 < n) (large:16≤ n) (dlarge:16≤ d)
   (ambient:Fintype.card A≤ n+1) (order:4*d^2≤ K.card) (marked:K.card≤ d^3*U.card)
   (P e η q β:ℝ) (P0:0 < P) (e0:0≤ e) (η0:0≤ η) (η1:η≤ 1)
   (q0:0 < q) (q6:6*q≤ 1) (β0:0 < β) (βP:β < P/4) (βe:β≤ e/2) (βη:β≤ η*e)
   (half:(n:ℝ)/2≤ K.card) (size:(K.card:ℝ)≤ (1-e)*n)
   (core:P*n≤ (KStarR.retained G kStar).card)
   (hierarchy:(kStar:ℝ)+2≤ P*d/4) (margin:2≤ P*n/4)
   (smallGate:65536≤ (d:ℝ)*q^2) (starGate:65536≤ β^2*n)
   (initialGate:6*q≤ β^2/1048576)
   (matchingGate:18≤ (KMatcS.scale (q/(d^8:ℕ)))^3*n)
   (pathGate:896≤ (d:ℝ)*q^5) :
   ∃ ν:ℝ,1/(2*(d:ℝ)^6)≤ ν∧0 < ν∧ν≤ q^2/65536 ∧
   ∃ (θ:KNearEF.Space n→ℝ)
     (V:KNearEF.Space n→Host n→Bool)
     (C:KNearEF.Space n→Fin n→Bool)
     (W:KNearEF.Space n→Field n)
     (g:KNearEF.Space n→K ↪ Host n),
     (∀ w,0≤ θ w)∧HasLaw θ V (fun _ => P/24)∧HasLaw θ C (fun _ => (1-η)*e) ∧
     HasLaw θ W (rates q q) ∧
     KPair.Mix θ V (fun w x=>W w (.inr x)) (P/24) q ∧
     KPair.Mix θ C (fun w x=>W w (.inl x)) ((1-η)*e) q ∧
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) ∧
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
     prob θ (fun w=>¬KStarCo.Core hn (g w) (fun a b=>G.Adj a.val b.val)
       (univ \ (bitSet (V w)∪verts (W w)))
       (univ \ (bitSet (C w)∪rainbowPool (W w)))) ≤
       (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
         (2*Real.exp (-(β^2/1048576)^2*n)+n*Real.exp (-(β/16)^2*d))+
         2*matchingError n (d^8) q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64):=by
 classical
 have npos:(0:ℝ) < n:=by exact_mod_cast hn
 have dpos:(0:ℝ) < d:=by exact_mod_cast (show 0 < d by omega)
 have Nn:(K.card:ℝ)≤ n:=by nlinarith only [size,mul_nonneg e0 npos.le]
 obtain ⟨R₁,R₂,R₃,R₄,b,s₁,s₂,s₃,s₄,small,marks,stars,chain₃,pathCount,paths,chain₅⟩ :=
   KInduSp.split G K U tree uk d dlarge order marked
 have r₁k:=s₁.trans (s₂.trans (s₃.trans s₄))
 have r₂k:=s₂.trans (s₃.trans s₄)
 have r₁N:(R₁.card:ℝ)≤ K.card:=by exact_mod_cast card_le_card r₁k
 have r₁n:(R₁.card:ℝ)≤ n:=r₁N.trans Nn
 have h₁:(R₁.card:ℝ)≤ R₂.card:=by exact_mod_cast card_le_card s₁
 have h₂:(R₂.card:ℝ)≤ R₃.card:=by exact_mod_cast card_le_card s₂
 have h₃:(R₃.card:ℝ)≤ R₄.card:=by exact_mod_cast card_le_card s₃
 have h₄:(R₄.card:ℝ)≤ K.card:=by exact_mod_cast card_le_card s₄
 have smallR:(d:ℝ)*R₁.card≤ K.card:=by exact_mod_cast small
 have marksR:(K.card:ℝ)≤ (d:ℝ)^6*(U∩R₁).card:=by exact_mod_cast marks
 have markpos:0 < (U∩R₁).card:=by
   by_contra h
   have eq:(U∩R₁).card=0:=by omega
   simp only [eq,Nat.cast_zero,mul_zero] at marksR
   linarith only [marksR,half,npos]
 have r₂pos:(0:ℝ) < R₂.card:=by
   have sub:=(card_le_card (inter_subset_right (s₁:=U) (s₂:=R₁))).trans (card_le_card s₁)
   exact_mod_cast (show 0 < R₂.card by omega)
 have retain:=KStarR.retained_bound G forest R₁ R₂ d kStar stars
 have retainR:((KStarR.retained G kStar).card:ℝ) ≤
     2*((Fintype.card A:ℝ)-R₂.card)+((kStar:ℝ)+2)*R₁.card:=by
   have h:=Nat.cast_le (α:=ℝ).mpr retain
   push_cast [Nat.cast_sub (card_le_univ R₂)] at h
   exact h
 have ambientR:(Fintype.card A:ℝ)≤ n+1:=by exact_mod_cast ambient
 have raw:P*n≤ 2*((n:ℝ)+1-R₂.card)+((kStar:ℝ)+2)*R₁.card:=by
   linarith only [core,retainR,ambientR]
 let p:ℝ:=1-R₂.card/n
 let p₃:ℝ:=((R₃.card:ℝ)-R₂.card)/n
 let p₅:ℝ:=((K.card:ℝ)-R₄.card)/n
 obtain ⟨βp,p1,_,p₃0,p₃1,p₅0,p₅1,allocV,allocC⟩:=KNearD.budgets
   n K.card R₁.card R₂.card R₃.card R₄.card d kStar P e η β npos P0 e0 η0 η1 β0 βP βe βη
   (Nat.cast_nonneg _) r₂pos h₁ h₂ h₃ h₄ size (smallR.trans Nn) hierarchy margin raw
 have coreSmall:(R₁.card:ℝ)≤ (q^2/65536)*n:=by
   nlinarith
 let ν:ℝ:=(U∩R₁).card/n
 have νeq:ν*n=(U∩R₁).card:=div_mul_cancel₀ _ npos.ne'
 have ν0:0 < ν:=div_pos (by exact_mod_cast markpos) npos
 have νq:ν≤ q^2/65536:=by
   apply (div_le_iff₀ npos).mpr
   have sub:((U∩R₁).card:ℝ)≤ R₁.card:=by exact_mod_cast card_le_card (inter_subset_right (s₁:=U) (s₂:=R₁))
   exact sub.trans coreSmall
 have νmin:1/(2*(d:ℝ)^6)≤ ν:=by
   apply (div_le_div_iff₀ (by positivity) npos).mpr
   nlinarith only [marksR,half]
 have card₂:R₂.card≤ 2*n+1:=by
   have hN:(R₂.card:ℝ)≤ K.card:=by exact_mod_cast card_le_card r₂k
   have h:(R₂.card:ℝ)≤ n:=hN.trans Nn
   have h':R₂.card≤ n:=by exact_mod_cast h
   omega
 have card:K.card≤ 2*n+1:=by
   have h:K.card≤ n:=by exact_mod_cast Nn
   omega
 have budgetStar:(R₂.card:ℝ)-R₁.card≤ (1-p)*n:=by
   have eq:(1-p)*n=(R₂.card:ℝ):=by
     dsimp [p]
     rw [sub_sub_cancel,div_mul_cancel₀ _ npos.ne']
   rw [eq]; exact sub_le_self _ (Nat.cast_nonneg _)
 have budget₃:(R₃.card:ℝ)-R₂.card≤ p₃*n:=by dsimp [p₃]; rw [div_mul_cancel₀ _ npos.ne']
 have budget₅:(K.card:ℝ)-R₄.card≤ p₅*n:=by dsimp [p₅]; rw [div_mul_cancel₀ _ npos.ne']
 have pathBudget:((7*b:ℕ):ℝ)≤ q^5*n/128:=by
   have countN:(d:ℝ)*b≤ K.card:=by exact_mod_cast pathCount
   have count:(d:ℝ)*b≤ n:=countN.trans Nn
   have x:=mul_le_mul_of_nonneg_right pathGate (Nat.cast_nonneg (α:=ℝ) b)
   have y:=mul_le_mul_of_nonneg_left count (pow_nonneg q0.le 5)
   push_cast
   nlinarith only [x,y]
 obtain ⟨θ,V,C,W,g,pos,vl,cl,wl,mv,mc,vd,cd,bound⟩:=KNearEF.assemble
   G forest U R₁ R₂ R₃ R₄ K d (d^8) (by positivity) stars chain₃ chain₅ paths hn large card₂ card
   q ν p β p₃ p₅ (P/24) ((1-η)*e) q0 q6 ν0 νq p1 β0 βp initialGate starGate coreSmall
   (by rw [νeq]; linarith only [Nat.cast_nonneg (α:=ℝ) (U∩R₁).card])
   (by rw [νeq]) budgetStar p₃0 p₅0 p₃1 p₅1
   (by positivity) (mul_nonneg (sub_nonneg.mpr η1) e0) budget₃ budget₅ allocV allocC matchingGate
   (7*b) le_rfl pathBudget
 refine ⟨ν,νmin,ν0,νq,θ,V,C,W,g,pos,vl,cl,wl,mv,mc,vd,cd,bound.trans ?_⟩
 have h:=mul_le_mul_of_nonneg_right r₁n (Real.exp_pos (-(β/16)^2*d)).le
 linarith only [h]
end KNearTF

namespace KNearTU
open Finset SimpleGraph KRese KCoup KFiniL
open KCyclP KExacR KAnchSF KAnchCF
theorem embed {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
   (forest:G.IsAcyclic) (K U:Finset A) (tree:(G.induce (K:Set A)).IsTree) (uk:U⊆K)
   (n d kStar:ℕ) (hn:0 < n) (large:16≤ n) (dlarge:16≤ d)
   (ambient:Fintype.card A≤ n+1) (order:4*d^2≤ K.card) (marked:K.card≤ d^3*U.card)
   (P e η q β:ℝ) (P0:0 < P) (e0:0≤ e) (η0:0≤ η) (η1:η≤ 1)
   (q0:0 < q) (q6:6*q≤ 1) (β0:0 < β) (βP:β < P/4) (βe:β≤ e/2) (βη:β≤ η*e)
   (half:(n:ℝ)/2≤ K.card) (size:(K.card:ℝ)≤ (1-e)*n)
   (core:P*n≤ (KStarR.retained G kStar).card)
   (hierarchy:(kStar:ℝ)+2≤ P*d/4) (margin:2≤ P*n/4)
   (smallGate:65536≤ (d:ℝ)*q^2) (starGate:65536≤ β^2*n)
   (initialGate:6*q≤ β^2/1048576)
   (matchingGate:18≤ (KMatcS.scale (q/(d^8:ℕ)))^3*n)
   (pathGate:896≤ (d:ℝ)*q^5) :
   ∃ (θ:KNearEF.Space n→ℝ)
     (V:KNearEF.Space n→Host n→Bool)
     (C:KNearEF.Space n→Fin n→Bool)
     (W:KNearEF.Space n→Field n)
     (g:KNearEF.Space n→K ↪ Host n),
     (∀ w,0≤ θ w)∧HasLaw θ V (fun _ => P/24)∧HasLaw θ C (fun _ => (1-η)*e) ∧
     HasLaw θ W (rates q q) ∧
     KPair.Mix θ V (fun w x=>W w (.inr x)) (P/24) q ∧
     KPair.Mix θ C (fun w x=>W w (.inl x)) ((1-η)*e) q ∧
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) ∧
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
     prob θ (fun w=>¬KStarCo.Core hn (g w) (fun a b=>G.Adj a.val b.val)
       (univ \ (bitSet (V w)∪verts (W w)))
       (univ \ (bitSet (C w)∪rainbowPool (W w)))) ≤
       (14*(n:ℝ)+4)*Real.exp (-q^2*n/(131072*(d:ℝ)^12))+
         (2*Real.exp (-(β^2/1048576)^2*n)+n*Real.exp (-(β/16)^2*d))+
         2*matchingError n (d^8) q+(2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64):=by
 obtain ⟨ν,νmin,ν0,νq,θ,V,C,W,g,pos,vl,cl,wl,mv,mc,vd,cd,bound⟩ :=
   KNearTF.embed G forest K U tree uk n d kStar hn large dlarge ambient order marked
     P e η q β P0 e0 η0 η1 q0 q6 β0 βP βe βη half size core hierarchy margin smallGate starGate
     initialGate matchingGate pathGate
 have dpos:(0:ℝ) < d:=by exact_mod_cast (show 0 < d by omega)
 have npos:(0:ℝ) < n:=by exact_mod_cast hn
 have tail:Real.exp (-q^2*ν^2*n/32768)≤ Real.exp (-q^2*n/(131072*(d:ℝ)^12)):=by
   have sq:=pow_le_pow_left₀ (by positivity:0≤ 1/(2*(d:ℝ)^6)) νmin 2
   have h:=mul_le_mul_of_nonneg_left sq (show 0≤ q^2*n by positivity)
   have eq:-q^2*(1/(2*(d:ℝ)^6))^2*n/32768=-q^2*n/(131072*(d:ℝ)^12):=by
     field_simp
     <;> ring
   rw [← eq]
   apply Real.exp_le_exp.mpr
   nlinarith only [h]
 refine ⟨θ,V,C,W,g,pos,vl,cl,wl,mv,mc,vd,cd,?_⟩
 apply bound.trans
 have h:=mul_le_mul_of_nonneg_left tail (show 0≤ 14*(n:ℝ)+4 by positivity)
 linarith only [h]
end KNearTU

namespace KPathTC
open Finset KLeaf KRandS
def encode (n:ℕ):Fin n ↪ ℕ :=
 ⟨fun d => d.val+1,fun a b h => Fin.ext (by change a.val+1=b.val+1 at h; omega)⟩
theorem encode_image (n:ℕ):univ.map (encode n)=Icc 1 n:=by
 ext d
 constructor
 · intro h
   obtain ⟨a,_,rfl⟩:=mem_map.mp h
   exact mem_Icc.mpr ⟨by change 1≤ a.val+1; omega,by have:=a.isLt; change a.val+1≤ n; omega⟩
 · intro h
   have h':=mem_Icc.mp h
   let a:Fin n:=⟨d-1,by omega⟩
   exact mem_map.mpr ⟨a,mem_univ _,by change d-1+1=d; omega⟩
def colour {n:ℕ} (u v:Fin (2*n+1)):ℕ:=min (u-v).val (v-u).val
theorem colour_eq {n:ℕ} (hn:0 < n) {u v:Fin (2*n+1)} (different:u≠v) :
   colour u v=encode n (nd n hn u v):=by
 let d:=nd n hn u v
 have mem:v∈endpoints u d:=(nd_eq_iff hn different d).mp rfl
 have small:d.val+1≤ n:=d.isLt
 have negVal:(-step d).val=2*n+1-(d.val+1):=by
   rw [← zero_sub,Fin.val_sub]
   change (2*n+1-(d.val+1)) % (2*n+1)=_
   apply Nat.mod_eq_of_lt
   omega
 have order:d.val+1≤ (-step d).val:=by rw [negVal]; omega
 simp only [endpoints,mem_insert,mem_singleton] at mem
 change min (u-v).val (v-u).val=d.val+1
 rcases mem with h|h
 · rw [h,show u-(u+step d)=-step d by abel,show u+step d-u=step d by abel]
   exact min_eq_right order
 · rw [h,show u-(u-step d)=step d by abel,show u-step d-u=-step d by abel]
   exact min_eq_left order
end KPathTC

namespace KPathBS
open Filter
abbrev height (k:ℕ):=Nat.sqrt (Nat.sqrt (Nat.log 2 k))
theorem host_growth (lower degree:ℕ) :
   ∀ᶠ p:ℕ × ℕ in atTop,∀ k≤ KThre.scale p.1,p.2≤ k →
     lower≤ k∧k^degree≤ p.1:=by
 obtain ⟨N,hN⟩:=eventually_atTop.1 (KThre.power_le degree)
 exact eventually_atTop.2 ⟨(N,lower),fun p hp k hk h =>
   ⟨hp.2.trans h,(Nat.pow_le_pow_left hk degree).trans (hN p.1 hp.1)⟩⟩
theorem host_event {P:ℕ→Prop} (h:∀ᶠ n in atTop,P n) :
   ∀ᶠ p:ℕ × ℕ in atTop,P p.1:=by
 obtain ⟨N,hN⟩:=eventually_atTop.1 h
 exact eventually_atTop.2 ⟨(N,0),fun p hp => hN p.1 hp.1⟩
theorem height_growth (exponent:ℕ) :
   ∀ᶠ k:ℕ in atTop,2^(exponent*(height k)^3)≤ k:=by
 filter_upwards [eventually_ge_atTop (2^(exponent^4))] with k hk
 have nonzero:k≠0:=by
   have hp:0 < 2^(exponent^4):=by positivity
   omega
 let b:=Nat.sqrt (Nat.log 2 k)
 let h:=Nat.sqrt b
 have logLower:exponent^4≤ Nat.log 2 k:=Nat.le_log_of_pow_le (by decide) hk
 have exSquare:exponent^2≤ b:=Nat.le_sqrt'.mpr (by calc
   _=exponent^4:=by ring
   _≤ _:=logLower)
 have ex:exponent≤ h:=Nat.le_sqrt'.mpr exSquare
 have hSquare:h^2≤ b:=Nat.sqrt_le' _
 have bSquare:b^2≤ Nat.log 2 k:=Nat.sqrt_le' _
 have quad:h^4≤ Nat.log 2 k:=by
   calc
     _=(h^2)^2:=by ring
     _≤ b^2:=by gcongr
     _≤ _:=bSquare
 have product:exponent*h^3≤ h^4:=by
   calc
     _≤ h*h^3:=by gcongr
     _=h^4:=by ring
 calc
   _≤ 2^Nat.log 2 k:=Nat.pow_le_pow_right (by decide) (product.trans quad)
   _≤ _:=Nat.pow_log_le_self 2 nonzero
end KPathBS

namespace KPathBD
open Filter KPathBS
theorem height_in_window (lower:ℕ) :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k→lower≤ height k:=by
 filter_upwards [host_growth (2^(lower^4)) 1] with pair good
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 have bound:=Nat.le_log_of_pow_le (by decide) (good k hk near).1
 have h₁:lower^2≤ Nat.sqrt (Nat.log 2 k):=Nat.le_sqrt'.mpr (by
   calc
     _=lower^4:=by ring
     _≤ _:=bound)
 exact Nat.le_sqrt'.mpr h₁
theorem min_eq {n k h:ℕ} (kpos:0 < k) (big:12800≤ 2^h) :
   min (n/(6400*k)/2) (n/(k*2^h))=n/(k*2^h):=by
 rw [Nat.div_div_eq_div_mul]
 apply min_eq_right
 have denom:6400*k*2≤ k*2^h:=by
   calc
     _=k*12800:=by ring
     _≤ _:=Nat.mul_le_mul_left k big
 have d:n/(k*2^h)*(6400*k*2)≤ n:=by
   calc
     _≤ n/(k*2^h)*(k*2^h):=Nat.mul_le_mul_left _ denom
     _≤ _:=Nat.div_mul_le_self _ _
 exact (Nat.le_div_iff_mul_le (by positivity)).mpr d
theorem density {n k h:ℕ} (kpos:0 < k) (big:2*(k*2^h)≤ n) :
   let m:=n/(k*2^h)
   1/(2*(2:ℝ)^h)≤ (m:ℝ)*k/n∧(m:ℝ)*k/n≤ 1/(2:ℝ)^h:=by
 let e:=k*2^h
 let m:=n/e
 change 1/(2*(2:ℝ)^h)≤ (m:ℝ)*k/n∧(m:ℝ)*k/n≤ 1/(2:ℝ)^h
 have ep:0 < e:=by dsimp [e]; positivity
 have npos:0 < n:=by change 2*e≤ n at big; omega
 have nr:0 < (n:ℝ):=by exact_mod_cast npos
 have exactN:m*e+n%e=n:=Nat.div_add_mod' n e
 have modSmall:n%e < e:=Nat.mod_lt _ ep
 have twice:n≤ 2*(m*e):=by change 2*e≤ n at big; omega
 have upper:m*e≤ n:=Nat.div_mul_le_self _ _
 constructor
 · apply (le_div_iff₀ nr).mpr
   rw [div_mul_eq_mul_div]
   apply (div_le_iff₀ (by positivity:0 < 2*(2:ℝ)^h)).mpr
   have scaled:(n:ℝ)≤ 2*((m:ℝ)*(k*(2:ℝ)^h)):=by
     exact_mod_cast twice
   simpa only [one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using scaled
 · apply (div_le_iff₀ nr).mpr
   rw [div_mul_eq_mul_div]
   apply (le_div_iff₀ (by positivity:0 < (2:ℝ)^h)).mpr
   have scaled:(m:ℝ)*(k*(2:ℝ)^h)≤ n:=by exact_mod_cast upper
   simpa only [one_mul,mul_assoc] using scaled
noncomputable def dyadic (k exponent:ℕ):ℝ :=
 1/(2:ℝ)^(exponent*(height k)^3)
theorem inverse_pow (exponent power:ℕ) :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     1≤ (k:ℝ)*(dyadic k exponent)^power:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth (exponent*power))
 filter_upwards [host_growth K 1] with pair good
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 have bound:(2:ℝ)^((exponent*power)*(height k)^3)≤ k:=by
   exact_mod_cast hK k (good k hk near).1
 unfold dyadic
 rw [div_pow,one_pow,← pow_mul,mul_one_div]
 have expEq:exponent*(height k)^3*power=exponent*power*(height k)^3:=by ring
 rw [expEq]
 exact (le_div_iff₀ (by positivity)).mpr (by simpa using bound)
theorem separate (large small power slack:ℕ) (r:small*power+slack≤ large) :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     dyadic k large≤ (dyadic k small)^power/(2:ℝ)^slack:=by
 filter_upwards [height_in_window 1] with pair good
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 have hp:1≤ (height k)^3:=by
   have h:=good k hk near
   simpa using Nat.pow_le_pow_left h 3
 have slackLe:slack≤ slack*(height k)^3:=by
   simpa using Nat.mul_le_mul_left slack hp
 have powLess:(small*(height k)^3)*power+slack≤ large*(height k)^3:=by
   calc
     _≤ (small*(height k)^3)*power+slack*(height k)^3:=Nat.add_le_add_left slackLe _
     _=(small*power+slack)*(height k)^3:=by ring
     _≤ _:=Nat.mul_le_mul_right _ r
 unfold dyadic
 rw [div_pow,one_pow,div_div,← pow_mul,← pow_add]
 exact one_div_le_one_div_of_le (by positivity)
   (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤ 2) powLess)
def rowsAtRate (n k stride exponent:ℕ):ℕ :=
 stride*(n/(stride*k*2^(exponent*(height k)^3)))
theorem rounded {n k stride exponent:ℕ} (kpos:0 < k) (spos:0 < stride)
   (big:2*(stride*k*2^(exponent*(height k)^3))≤ n) :
   dyadic k exponent/2≤ (rowsAtRate n k stride exponent:ℝ)*k/n ∧
     (rowsAtRate n k stride exponent:ℝ)*k/n≤ dyadic k exponent:=by
 have result:=density (h:=exponent*(height k)^3) (Nat.mul_pos spos kpos) big
 dsimp only at result
 have lo:dyadic k exponent/2=1/(2*(2:ℝ)^(exponent*(height k)^3)):=by
   unfold dyadic
   rw [div_div,mul_comm]
 have mid:(rowsAtRate n k stride exponent:ℝ)*k/n =
     (↑(n/(stride*k*2^(exponent*(height k)^3))):ℝ)*(↑(stride*k):ℝ)/n:=by
   unfold rowsAtRate
   push_cast
   ring
 rw [lo,mid]
 exact result
theorem rounding_gate (stride exponent:ℕ) :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     2*(stride*k*2^(exponent*(height k)^3))≤ pair.1:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth exponent)
 filter_upwards [host_growth (max K (2*stride)) 3] with pair good
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 obtain ⟨large,host⟩:=good k hk near
 have a:2*stride≤ k:=(le_max_right _ _).trans large
 have b:2^(exponent*(height k)^3)≤ k:=hK k ((le_max_left _ _).trans large)
 calc
   _=(2*stride)*k*2^(exponent*(height k)^3):=by ring
   _≤ k*k*k:=Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b
   _=k^3:=by ring
   _≤ _:=host
theorem faster_inverse (e power bound:ℕ) :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     (bound:ℝ)≤ (k:ℝ)*(dyadic k e)^power:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth (e*power+bound))
 filter_upwards [host_growth K 1,height_in_window 1] with pair good heightGood
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 have v:=heightGood k hk near
 have kBig:(2:ℝ)^((e*power+bound)*(height k)^3)≤ k:=by
   exact_mod_cast hK k (good k hk near).1
 have b₀:bound≤ 2^(bound*(height k)^3):=by
   have seed:bound < 2^bound:=Nat.lt_two_pow_self
   have atLeast:1≤ (height k)^3:=by simpa using Nat.pow_le_pow_left v 3
   exact seed.le.trans (Nat.pow_le_pow_right (by decide) (by
     simpa using Nat.mul_le_mul_left bound atLeast))
 have bBig:(bound:ℝ)≤ (2:ℝ)^(bound*(height k)^3):=by exact_mod_cast b₀
 unfold dyadic
 rw [div_pow,one_pow,← pow_mul,mul_one_div]
 apply (le_div_iff₀ (by positivity)).mpr
 calc
   _≤ (2:ℝ)^(bound*(height k)^3)*(2:ℝ)^((e*(height k)^3)*power):=by gcongr
   _=(2:ℝ)^((e*power+bound)*(height k)^3):=by rw [←pow_add]; congr 1; ring
   _≤ _:=kBig
end KPathBD

namespace KPathBMR
open Filter KPathBS KPathBD
noncomputable abbrev mu (k:ℕ):=dyadic k 1
noncomputable abbrev alpha (k:ℕ):=dyadic k 2
noncomputable abbrev lambda (k:ℕ):=dyadic k 6000
noncomputable abbrev beta (k:ℕ):=dyadic k 12000
noncomputable abbrev xi (k:ℕ):=dyadic k 70000
theorem le_one (k e:ℕ):dyadic k e≤ 1:=by
 unfold dyadic
 have h:(1:ℝ)≤ (2:ℝ)^(e*(height k)^3):=one_le_pow₀ (by norm_num)
 exact (div_le_one (by positivity)).mpr h
theorem gates :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     mu k/3+beta k+alpha k≤ mu k ∧
     5*lambda k≤ (alpha k)^2194/1200000 ∧
     7*xi k≤ (beta k/2)^5/400 ∧
     8*xi k≤ 2*(beta k/2)^2 ∧
     xi k≤ beta k/4∧2*beta k≤ lambda k/4170 ∧
     xi k+lambda k≤ 1/(4*(2:ℝ)^(height k)):=by
 filter_upwards [height_in_window 2,separate 2 1 1 1 (by decide),separate 12000 1 1 3 (by decide),
   separate 6000 2 2194 23 (by decide),separate 70000 12000 5 20 (by decide),
   separate 12000 6000 1 14 (by decide),separate 70000 1 1 0 (by decide),
   separate 6000 1 1 0 (by decide)] with pair heightBound alpha' beta' lam abs middle xis lams
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 have am:alpha k≤ mu k/2:=by simpa only [alpha,mu,pow_one] using alpha' k hk near
 have bm:beta k≤ mu k/8:=by simpa only [beta,mu,pow_one,show (2:ℝ)^3=8 by norm_num] using beta' k hk near
 have lA:lambda k≤ (alpha k)^2194/8388608:=by
   simpa only [lambda,alpha,show (2:ℝ)^23=8388608 by norm_num] using lam k hk near
 have xb:xi k≤ (beta k)^5/1048576:=by
   simpa only [xi,beta,show (2:ℝ)^20=1048576 by norm_num] using abs k hk near
 have bL:beta k≤ lambda k/16384:=by
   simpa only [beta,lambda,pow_one,show (2:ℝ)^14=16384 by norm_num] using middle k hk near
 have xm:xi k≤ mu k:=by simpa only [xi,mu,pow_one,pow_zero,div_one] using xis k hk near
 have lm:lambda k≤ mu k:=by simpa only [lambda,mu,pow_one,pow_zero,div_one] using lams k hk near
 have h:=heightBound k hk near
 have cube:height k+3≤ (height k)^3:=by
   have s:4≤ (height k)^2:=by simpa using (Nat.pow_le_pow_left h 2)
   have mul:=Nat.mul_le_mul_right (height k) s
   have hc:(height k)^2*height k=(height k)^3:=by ring
   omega
 have μ:mu k≤ 1/(8*(2:ℝ)^(height k)):=by
   unfold mu dyadic
   rw [one_mul,show (8:ℝ)=2^3 by norm_num,← pow_add,Nat.add_comm 3 (height k)]
   exact one_div_le_one_div_of_le (by positivity)
     (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤ 2) cube)
 have b0:0≤ beta k:=by unfold beta dyadic; positivity
 have b1:beta k≤ 1:=le_one _ _
 have b5b2:(beta k)^5≤ (beta k)^2:=by
   rw [show (5:ℕ)=2+3 by decide,pow_add]
   simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ b0 b1 (n:=3)) (sq_nonneg (beta k))
 have b2b:(beta k)^2≤ beta k:=by
   simpa [pow_two] using mul_le_mul_of_nonneg_left b1 b0
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 · nlinarith only [am,bm,show 0≤ mu k by unfold mu dyadic; positivity]
 · nlinarith only [lA,show 0≤ (alpha k)^2194 by unfold alpha dyadic; positivity]
 · rw [div_pow]
   nlinarith only [xb,show 0≤ (beta k)^5 by positivity]
 · rw [div_pow]
   nlinarith only [xb,b5b2,sq_nonneg (beta k)]
 · nlinarith only [xb,b5b2,b2b,b0]
 · nlinarith only [bL,show 0≤ lambda k by unfold lambda dyadic; positivity]
 · have dp:0 < (2:ℝ)^(height k):=by positivity
   have up:(xi k+lambda k)*(4*(2:ℝ)^(height k))≤ 1:=by
     have m:=(le_div_iff₀ (show 0 < 8*(2:ℝ)^(height k) by positivity)).mp
       (show mu k≤ _ from μ)
     have s:=mul_le_mul_of_nonneg_right (add_le_add xm lm) dp.le
     nlinarith only [m,s]
   exact (le_div_iff₀ (by positivity)).mpr up
end KPathBMR

namespace KPathBC
open Filter KPathBS KPathBD KPathBMR
def firstCount (n k:ℕ):=min (n/(6400*k)/2) (n/(k*2^(height k)))
def secondCount (n k:ℕ):=rowsAtRate n k 1 70000
def thirdGroups (n k:ℕ):=n/(3*k*2^(6000*(height k)^3))
abbrev thirdCount (n k:ℕ):=3*thirdGroups n k
theorem sizes :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     let m:=firstCount pair.1 k
     let m₂:=secondCount pair.1 k
     let m₃:=thirdCount pair.1 k
     let ε:=((m:ℝ)*k)/pair.1
     let q:=(1-1/(2:ℝ)^((height k)^2))*ε
     0 < pair.1∧1920≤ k∧2^(height k)≤ k∧1920*k^3≤ pair.1 ∧
     1/(2*(2:ℝ)^(height k))≤ ε∧ε≤ 1/2^50∧2*ε/3≤ q∧q≤ 1 ∧
     2*(m₂+m₃)≤ m∧0 < thirdGroups pair.1 k ∧
     xi k/2≤ ((m₂:ℝ)*k)/pair.1∧((m₂:ℝ)*k)/pair.1≤ xi k ∧
     lambda k/2≤ ((m₃:ℝ)*k)/pair.1∧((m₃:ℝ)*k)/pair.1≤ lambda k:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth 1)
 filter_upwards [host_growth (max 1920 K) 4,height_in_window 50,rounding_gate 1 70000,
   rounding_gate 3 6000,KPathBMR.gates] with pair grow heightEnough secondGate thirdGate rates
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 let H:=height k
 let m:=firstCount n k
 let m₂:=secondCount n k
 let m₃:=thirdCount n k
 let ε:ℝ:=((m:ℝ)*k)/n
 let q:ℝ:=(1-1/(2:ℝ)^(H^2))*ε
 obtain ⟨kLarge,nLarge⟩:=grow k hk near
 have hkBig:1920≤ k:=(le_max_left _ _).trans kLarge
 have kn:k≤ n:=by
   have p:k^1≤ k^4:=Nat.pow_le_pow_right (by omega) (by decide)
   simpa using p.trans nLarge
 have hn:0 < n:=by omega
 have n0:0 < (n:ℝ):=by exact_mod_cast hn
 have k0:0 < (k:ℝ):=by exact_mod_cast (show 0 < k by omega)
 have heightBig:50≤ H:=heightEnough k hk near
 have H3:H≤ H^3:=by
   have p:H^1≤ H^3:=Nat.pow_le_pow_right (by omega) (by decide)
   simpa using p
 have heightFit:2^H≤ k:=by
   have hh:=hK k ((le_max_right _ _).trans kLarge)
   simp only [one_mul] at hh
   exact (Nat.pow_le_pow_right (by decide) H3).trans hh
 have power:1920*k^3≤ n:=by
   calc
     _≤ k*k^3:=Nat.mul_le_mul_right _ hkBig
     _=k^4:=by ring
     _≤ n:=nLarge
 have big:2*(k*2^H)≤ n:=by
   calc
     _≤ k*(k*k):=Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ heightFit)
     _≤ _:=by
          have:=Nat.pow_le_pow_right (by omega:0 < k) (show 3≤ 4 by decide)
          simpa [pow_succ,Nat.mul_assoc] using this.trans nLarge
 have cond:12800≤ 2^H :=
   (by decide:12800≤ 2^50).trans (Nat.pow_le_pow_right (by decide) heightBig)
 have me:m=n/(k*2^H):=min_eq (by omega) cond
 have eBounds:1/(2*(2:ℝ)^H)≤ ε∧ε≤ 1/(2:ℝ)^H:=by
   dsimp [ε]
   rw [me]
   exact density (by omega) big
 have high:ε≤ 1/2^50:=eBounds.2.trans (one_div_le_one_div_of_le (by positivity)
   (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤ 2) heightBig))
 have ε0:0≤ ε:=(by positivity:0≤ 1/(2*(2:ℝ)^H)).trans eBounds.1
 have ηSmall:1/(2:ℝ)^(H^2)≤ 1/3:=by
   have t:2≤ H^2:=by
     have v:=Nat.pow_le_pow_left heightBig 2
     norm_num at v
     omega
   exact one_div_le_one_div_of_le (by norm_num)
     ((by norm_num:(3:ℝ)≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) t))
 have ql:2*ε/3≤ q:=by
   dsimp [q]
   nlinarith only [mul_le_mul_of_nonneg_right ηSmall ε0]
 have qh:q≤ 1:=by
   dsimp [q]
   nlinarith only [high,mul_nonneg (by positivity:0≤ 1/(2:ℝ)^(H^2)) ε0]
 have ss:xi k/2≤ ((m₂:ℝ)*k)/n∧((m₂:ℝ)*k)/n≤ xi k:=rounded
   (by omega) (by decide) (secondGate k hk near)
 have tt:lambda k/2≤ ((m₃:ℝ)*k)/n∧((m₃:ℝ)*k)/n≤ lambda k:=rounded
   (by omega) (by decide) (thirdGate k hk near)
 have minor:=(rates k hk near).2.2.2.2.2.2
 have half:2*(m₂+m₃)≤ m:=by
   have eps:2*(xi k+lambda k)≤ ε:=by
     have z:=mul_le_mul_of_nonneg_left minor (show 0≤ (2:ℝ) by norm_num)
     have same:2*(1/(4*(2:ℝ)^H))=1/(2*(2:ℝ)^H):=by ring
     exact (z.trans_eq same).trans eBounds.1
   have comp:(2*((m₂:ℝ)+m₃))*k/n≤ (m:ℝ)*k/n:=by
     change _≤ ε
     nlinarith only [ss.2,tt.2,eps,
       show (2*((m₂:ℝ)+m₃))*k/n=2*((m₂:ℝ)*k/n+(m₃:ℝ)*k/n) by ring]
   have raw:=(div_le_div_iff_of_pos_right n0).mp comp
   have c:(2*((m₂:ℝ)+m₃))≤ (m:ℝ):=by
     by_contra! bad
     exact (not_lt_of_ge raw) (mul_lt_mul_of_pos_right bad k0)
   exact_mod_cast c
 have ht:0 < thirdGroups n k:=by
   by_contra! bad
   have z:thirdGroups n k=0:=by omega
   have z':(m₃:ℝ)=0:=by simp [m₃,z]
   have lam:0 < lambda k/2:=by unfold lambda dyadic; positivity
   rw [z',zero_mul,zero_div] at tt
   exact (not_le_of_gt lam) tt.1
 exact ⟨hn,hkBig,heightFit,power,eBounds.1,high,ql,qh,half,ht,ss.1,ss.2,tt.1,tt.2⟩
end KPathBC

namespace KPathS
open Finset SimpleGraph
theorem tree_degree {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   [DecidableRel G.Adj] (tree:G.IsTree) (x u v:V)
   (hu:G.Adj x u) (hv:G.Adj x v) (uv:u≠v) (degree:G.degree x=2) :
   let s:Set V:={x}ᶜ
   let a:s:=⟨u,hu.ne.symm⟩
   let b:s:=⟨v,hv.ne.symm⟩
   let H:=(G.induce s) ⊔ edge a b
   H.IsTree∧∀ y:s,H.degree y=G.degree y.val:=by
 classical
 let s:Set V:={x}ᶜ
 let a:s:=⟨u,hu.ne.symm⟩
 let b:s:=⟨v,hv.ne.symm⟩
 let H:=G.induce s ⊔ edge a b
 change H.IsTree∧∀ y:s,H.degree y=G.degree y.val
 have ab:a≠b:=fun h => uv (congrArg Subtype.val h)
 have neighbors:({u,v}:Finset V)=G.neighborFinset x:=by
   apply eq_of_subset_of_card_le
   · intro y hy
     rcases mem_insert.mp hy with rfl|hy
     · exact (G.mem_neighborFinset x _).mpr hu
     · obtain rfl:=mem_singleton.mp hy
       exact (G.mem_neighborFinset x _).mpr hv
   · rw [G.card_neighborFinset_eq_degree,degree,card_pair uv]
 have only (y:V) (e:G.Adj x y):y=u ∨ y=v:=by
   have found:=(G.mem_neighborFinset x y).mpr e
   rw [← neighbors] at found
   simpa only [mem_insert,mem_singleton] using found
 have no:¬G.Adj u v:=by
   intro e
   let p:G.Walk u v:=.cons e .nil
   let q:G.Walk u v:=.cons hu.symm (.cons hv .nil)
   have pPath:p.IsPath:=by
     rw [SimpleGraph.Walk.isPath_def]
     simp [p,uv]
   have qPath:q.IsPath:=by
     rw [SimpleGraph.Walk.isPath_def]
     simp [q,hu.ne.symm,hv.ne,uv]
   have same:(⟨p,pPath⟩:G.Path u v)=⟨q,qPath⟩ :=
     (tree.isAcyclic.subsingleton_path u v).allEq _ _
   have len:=congrArg (fun r:G.Path u v => r.val.length) same
   simp [p,q] at len
 let f (z:V):s:=if h:z=x then a else ⟨z,h⟩
 have fx:f x=a:=by simp [f]
 have fv:f v=b:=by simp [f,hv.ne.symm,b]
 have fu:f u=a:=by simp [f,hu.ne.symm,a]
 have edgeAB:H.Adj a b:=Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ab⟩)
 have step {y z:V} (e:G.Adj y z):H.Reachable (f y) (f z):=by
   by_cases hy:y=x
   · subst y
     rcases only z e with rfl|rfl
     · rw [fx,fu]
     · rw [fx,fv]
       exact edgeAB.reachable
   · by_cases hz:z=x
     · subst z
       rcases only y e.symm with rfl|rfl
       · rw [fu,fx]
       · rw [fv,fx]
         exact edgeAB.symm.reachable
     · have adj:H.Adj (f y) (f z):=Or.inl (by
         change G.Adj (f y).val (f z).val
         simpa only [f,dif_neg hy,dif_neg hz] using e)
       exact adj.reachable
 have lift {y z:V} (p:G.Walk y z):H.Reachable (f y) (f z):=by
   induction p with
   | nil => exact Reachable.rfl
   | cons e _ rest => exact (step e).trans rest
 have ff (z:s):f z.val=z:=by
   have hz:z.val≠x:=z.property
   apply Subtype.ext
   simp [f,hz]
 have connected:H.Connected:=by
   letI:Nonempty s:=⟨a⟩
   refine Connected.mk ?_
   intro y z
   obtain ⟨p⟩:=tree.connected y.val z.val
   simpa only [ff] using lift p
 constructor
 · refine isTree_iff_connected_and_card.mpr ⟨connected,?_⟩
   rw [Nat.card_eq_fintype_card,← edgeFinset_card,Nat.card_eq_fintype_card]
   have hCard:H.edgeFinset.card=G.edgeFinset.card-2+1:=by
     change (G.induce s ⊔ edge a b).edgeFinset.card=_
     rw [(G.induce s).card_edgeFinset_sup_edge (show ¬(G.induce s).Adj a b from no) ab]
     change (G.induce ({x}ᶜ:Set V)).edgeFinset.card+1=_
     rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet,degree]
   have cWorld:Fintype.card s+1=Fintype.card V:=by
     change Fintype.card (↥({x}ᶜ:Set V))+1=Fintype.card V
     rw [Fintype.card_compl_set,show Fintype.card (↥({x}:Set V))=1 from Fintype.card_subtype_eq x]
     have nx:0 < Fintype.card V:=Fintype.card_pos_iff.mpr ⟨x⟩
     omega
   have cTree:=tree.card_edgeFinset
   have enough:2≤ G.edgeFinset.card:=degree ▸ G.degree_le_card_edgeFinset x
   omega
 · have degInduce (y:s) :
       (G.induce s).degree y=((G.neighborFinset y.val).erase x).card:=by
     have eq:((G.induce s).neighborFinset y).map (Function.Embedding.subtype _) =
         (G.neighborFinset y.val).erase x:=by
       rw [map_neighborFinset_induce]
       ext z
       simp [s,and_comm]
     have h:=congrArg Finset.card eq
     simpa [card_map,card_neighborFinset_eq_degree] using h
   have added (y z:s) (neq:y≠z) (old:¬(G.induce s).Adj y z)
       (inc:∀ q:s,(edge a b).Adj y q ↔ q=z)
       (adjX:G.Adj y.val x):H.degree y=G.degree y.val:=by
     have nf:H.neighborFinset y=insert z ((G.induce s).neighborFinset y):=by
       ext q
       simp only [mem_neighborFinset,mem_insert]
       change (G.induce s).Adj y q ∨ (edge a b).Adj y q ↔ _
       rw [inc,or_comm]
     have notMem:z∉(G.induce s).neighborFinset y:=fun h => old (((G.induce s).mem_neighborFinset _ _).mp h)
     rw [← card_neighborFinset_eq_degree,nf,card_insert_of_notMem notMem,
       card_neighborFinset_eq_degree,degInduce,card_erase_add_one ((G.mem_neighborFinset _ _).mpr adjX),
       card_neighborFinset_eq_degree]
   intro y
   by_cases hy:y=a
   · subst y
     exact added a b ab no (fun q => by simp [edge_adj,ab]; rintro rfl; exact ab) hu.symm
   by_cases hy':y=b
   · subst y
     exact added b a ab.symm (fun h => no h.symm)
       (fun q => by simp [edge_adj,ab.symm]; rintro rfl; exact ab.symm) hv.symm
   have noX:¬G.Adj y.val x:=by
     intro e
     rcases only y.val e.symm with h|h
     · exact hy (Subtype.ext h)
     · exact hy' (Subtype.ext h)
   have same:H.neighborFinset y=(G.induce s).neighborFinset y:=by
     ext z
     simp only [mem_neighborFinset]
     change (G.induce s).Adj y z ∨ (edge a b).Adj y z ↔ _
     simp [edge_adj,hy,hy']
   rw [← card_neighborFinset_eq_degree,same,card_neighborFinset_eq_degree,degInduce,
     erase_eq_of_notMem (fun h => noX ((G.mem_neighborFinset _ _).mp h)),card_neighborFinset_eq_degree]
universe u
set_option maxHeartbeats 600000 in
open Classical in
theorem remove (limit:ℕ) :
   ∀ {V:Type u} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
     G.IsTree→∀ (S:Finset V),S.card≤ limit→(∀ x∈S,G.degree x=2) →
     ∃ H:SimpleGraph {x:V // x∉S},H.IsTree ∧
       (∀ y,Nat.card (H.neighborSet y)=G.degree y.val) ∧
       ∀ y z,G.Adj y.val z.val→H.Adj y z:=by
 classical
 induction limit using Nat.strong_induction_on with
 | h n ih =>
   intro V _ _ G _ tree S small degrees
   by_cases empty:S=∅
   · subst S
     let e:{z:V // z∉(∅:Finset V)} ≃ V :=
       ⟨Subtype.val,fun z => ⟨z,by simp⟩,fun _ => rfl,fun _ => rfl⟩
     let K:=G.comap e
     let iso:=SimpleGraph.Iso.comap e G
     refine ⟨K,iso.isTree_iff.mpr tree,?_,fun _ _ h => h⟩
     intro y
     calc
       _=Nat.card (G.neighborSet (iso y)):=Nat.card_congr (iso.mapNeighborSet y)
       _=_:=by rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]; rfl
   · obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr empty
     have deg:=degrees x hx
     have two:(G.neighborFinset x).card=2:=by rwa [card_neighborFinset_eq_degree]
     obtain ⟨a,b,ne,neighbors⟩:=card_eq_two.mp two
     have ha:G.Adj x a:=(G.mem_neighborFinset x a).mp (by rw [neighbors]; simp)
     have hb:G.Adj x b:=(G.mem_neighborFinset x b).mp (by rw [neighbors]; simp)
     let V':Set V:={x}ᶜ
     let a':V':=⟨a,ha.ne.symm⟩
     let b':V':=⟨b,hb.ne.symm⟩
     let G':SimpleGraph V':=G.induce V' ⊔ edge a' b'
     have one:G'.IsTree∧∀ y:V',G'.degree y=G.degree y.val :=
       tree_degree G tree x a b ha hb ne deg
     let T:=(S.erase x).subtype (fun z => z≠x)
     have members (y:V'):y∈T ↔ y.val∈S:=by
       have hy:y.val≠x:=y.property
       rw [show y∈T ↔ y.val∈S.erase x from Finset.mem_subtype]
       simp [hy]
     have count:T.card≤ (S.erase x).card:=by
       apply card_le_card_of_injOn Subtype.val
       · intro y hy
         exact mem_erase.mpr ⟨y.property,(members y).mp hy⟩
       · exact Subtype.val_injective.injOn
     have smaller:T.card < n:=by
       have h:=card_erase_add_one hx
       omega
     obtain ⟨K,kt,kd,ke⟩:=ih T.card smaller G' one.1 T le_rfl (fun y hy => by
       rw [one.2]
       exact degrees y.val ((members y).mp hy))
     let e:{z:V // z∉S} ≃ {y:V' // y∉T} :=
       ⟨fun z => ⟨⟨z.val,fun eq => z.property (eq.symm ▸ hx)⟩,fun hh => z.property ((members _).mp hh)⟩,
         fun y => ⟨y.val.val,fun hh => y.property ((members _).mpr hh)⟩,
         fun _ => rfl,fun _ => rfl⟩
     let J:=K.comap e
     let iso:=SimpleGraph.Iso.comap e K
     refine ⟨J,iso.isTree_iff.mpr kt,?_,?_⟩
     · intro y
       exact (Nat.card_congr (iso.mapNeighborSet y)).trans ((kd (e y)).trans (one.2 (e y).val))
     · intro y z adj
       exact ke (e y) (e z) (Or.inl adj)
end KPathS

namespace KPathBCo
open Finset
private def inner {k:ℕ} (i:Fin (k-1)):Fin (k+1) :=
 ⟨i.val+1,by have:=i.isLt; omega⟩
private theorem inner_injective {k:ℕ}:Function.Injective (@inner k):=by
 intro i j h
 apply Fin.ext
 have eq:=congrArg Fin.val h
 change i.val+1=j.val+1 at eq
 omega
theorem removed {n B m k:ℕ} (room:m≤ B)
   (Q:Fin B→Fin (k+1)→Fin (n+1))
   (injective:∀ a i b j,Q a i=Q b j→a=b∧i=j) :
   ∃ R:Finset (Fin (n+1)),R.card=m*(k-1) ∧
     (∀ x,x∈R ↔
       ∃ (a:Fin B) (j:Fin (k+1)),a.val < m∧0 < j.val∧j.val < k∧Q a j=x) ∧
     (∀ a j,m≤ a.val→Q a j∉R) ∧
     (∀ a j,j=0 ∨ j=Fin.last k→Q a j∉R) ∧
     (univ \ R).card=n+1-m*(k-1):=by
 let idx:=Fin.castLEEmb room
 let f (q:Fin m × Fin (k-1)):=Q (idx q.1) (inner q.2)
 let R:=univ.image f
 have inj:Function.Injective f:=by
   rintro ⟨a,i⟩ ⟨b,j⟩ h
   obtain ⟨ha,hi⟩:=injective _ _ _ _ h
   exact Prod.ext (idx.injective ha) (inner_injective hi)
 have count:R.card=m*(k-1):=by
   change (univ.image f).card=_
   rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod]
   simp
 have description (x):x∈R ↔
     ∃ (a:Fin B) (j:Fin (k+1)),a.val < m∧0 < j.val∧j.val < k∧Q a j=x:=by
   constructor
   · intro h
     obtain ⟨⟨a,j⟩,_,eq⟩:=mem_image.mp h
     refine ⟨idx a,inner j,a.isLt,?_,?_,eq⟩
     · change 0 < j.val+1
       omega
     · have:=j.isLt
       change j.val+1 < k
       omega
   · rintro ⟨a,j,ha,j0,jk,rfl⟩
     let x:Fin m:=⟨a.val,ha⟩
     let y:Fin (k-1):=⟨j.val-1,by omega⟩
     have aEq:idx x=a:=Fin.ext rfl
     have jEq:inner y=j:=by
       apply Fin.ext
       change j.val-1+1=j.val
       omega
     refine mem_image.mpr ⟨(x,y),mem_univ _,?_⟩
     change Q (idx x) (inner y)=Q a j
     rw [aEq,jEq]
 refine ⟨R,count,description,?_,?_,?_⟩
 · intro a j ge h
   obtain ⟨b,i,small,_,_,eq⟩:=(description _).mp h
   obtain ⟨same,_⟩:=injective _ _ _ _ eq
   subst b
   omega
 · intro a j hj h
   obtain ⟨b,i,_,lo,hi,eq⟩:=(description _).mp h
   obtain ⟨_,same⟩:=injective _ _ _ _ eq
   subst i
   rcases hj with rfl|rfl
   · simp at lo
   · simp at hi
 · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,count]
open SimpleGraph
open Classical in
theorem tree {n B m k:ℕ} (room:m≤ B)
   (G:SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] (isTree:G.IsTree)
   (Q:Fin B→Fin (k+1)→Fin (n+1))
   (injective:∀ a i b j,Q a i=Q b j→a=b∧i=j)
   (bare:∀ a (j:Fin (k+1)),0 < j.val→j.val < k→G.degree (Q a j)=2) :
   ∃ (R:Finset (Fin (n+1))) (H:SimpleGraph {x:Fin (n+1) // x∉R}),
     (∀ x,x∈R ↔
       ∃ (a:Fin B) (j:Fin (k+1)),a.val < m∧0 < j.val∧j.val < k∧Q a j=x) ∧
     Fintype.card {x:Fin (n+1) // x∉R}=n+1-m*(k-1)∧H.IsTree ∧
     (∀ y z,G.Adj y.val z.val→H.Adj y z) ∧
     ∀ cutoff,(B-m)*(k-1)≤ (KStarR.retained H cutoff).card:=by
 classical
 obtain ⟨R,_,desc,unused,_,count⟩:=removed room Q injective
 have degree (x:Fin (n+1)) (hx:x∈R):G.degree x=2:=by
   obtain ⟨a,j,_,j0,jk,rfl⟩:=(desc x).mp hx
   exact bare a j j0 jk
 obtain ⟨H,treeH,degH,adjH⟩:=KPathS.remove R.card G isTree R le_rfl degree
 let idx (i:Fin (B-m)):Fin B:=⟨m+i.val,by have:=i.isLt; omega⟩
 have idxInj:Function.Injective idx:=by
   intro i j h
   apply Fin.ext
   have v:=congrArg Fin.val h
   change m+i.val=m+j.val at v
   omega
 let mark (q:Fin (B-m) × Fin (k-1)):{x:Fin (n+1) // x∉R} :=
   ⟨Q (idx q.1) (inner q.2),unused _ _ (by dsimp [idx]; omega)⟩
 have markInj:Function.Injective mark:=by
   rintro ⟨a,i⟩ ⟨b,j⟩ h
   have val:Q (idx a) (inner i)=Q (idx b) (inner j):=congrArg Subtype.val h
   obtain ⟨ha,hi⟩:=injective _ _ _ _ val
   exact Prod.ext (idxInj ha) (inner_injective hi)
 have markDegree (q):H.degree (mark q)=2:=by
   rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,degH]
   change G.degree (Q (idx q.1) (inner q.2))=2
   apply bare
   · change 0 < q.2.val+1
     omega
   · have:=q.2.isLt
     change q.2.val+1 < k
     omega
 have convert:Fintype.card {x:Fin (n+1) // x∉R}=(univ \ R).card:=by
   rw [Fintype.card_subtype]
   congr 1
   ext x
   simp
 refine ⟨R,H,desc,convert.trans count,treeH,adjH,?_⟩
 intro cutoff
 have subset:univ.image mark⊆KStarR.retained H cutoff:=by
   intro y hy
   obtain ⟨q,_,rfl⟩:=mem_image.mp hy
   simp [KStarR.retained,markDegree]
 have cmark:(univ.image mark).card=(B-m)*(k-1):=by
   rw [card_image_of_injective _ markInj,card_univ,Fintype.card_prod]
   simp
 rw [← cmark]
 exact card_le_card subset
end KPathBCo

namespace KPathBE
open Finset SimpleGraph
theorem incident {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   [DecidableRel G.Adj] {B k:ℕ} (Q:Fin B→Fin (k+1)→V)
   (inj:∀ a i b j,Q a i=Q b j→a=b∧i=j)
   (adj:∀ a (j:Fin k),G.Adj (Q a j.castSucc) (Q a j.succ))
   (bare:∀ a (j:Fin (k+1)),0 < j.val→j.val < k→G.degree (Q a j)=2)
   (a:Fin B) (j:Fin (k+1)) (j0:0 < j.val) (jk:j.val < k)
   (v:V) (hv:G.Adj (Q a j) v) :
   ∃ t:Fin k,s(Q a j,v)=s(Q a t.castSucc,Q a t.succ):=by
 let l:Fin k:=⟨j.val-1,by omega⟩
 let r:Fin k:=⟨j.val,jk⟩
 have hl:l.succ=j:=Fin.ext (by dsimp [l]; omega)
 have hr:r.castSucc=j:=Fin.ext rfl
 have lAdj:G.Adj (Q a j) (Q a l.castSucc):=hl ▸ (adj a l).symm
 have rAdj:G.Adj (Q a j) (Q a r.succ):=hr ▸ adj a r
 have apart:Q a l.castSucc≠Q a r.succ:=by
   intro h
   have vEq:=congrArg Fin.val (inj _ _ _ _ h).2
   change j.val-1=j.val+1 at vEq
   omega
 have pair:({Q a l.castSucc,Q a r.succ}:Finset V)=G.neighborFinset (Q a j):=by
   apply eq_of_subset_of_card_le
   · intro u hu
     simp only [mem_insert,mem_singleton] at hu
     rcases hu with rfl|rfl
     · exact (G.mem_neighborFinset _ _).mpr lAdj
     · exact (G.mem_neighborFinset _ _).mpr rAdj
   · rw [card_pair apart,card_neighborFinset_eq_degree,bare a j j0 jk]
 have found:=(G.mem_neighborFinset _ _).mpr hv
 rw [← pair] at found
 simp only [mem_insert,mem_singleton] at found
 rcases found with rfl|rfl
 · exact ⟨l,Sym2.eq_iff.mpr (Or.inr ⟨congrArg (Q a) hl.symm,rfl⟩)⟩
 · exact ⟨r,Sym2.eq_iff.mpr (Or.inl ⟨congrArg (Q a) hr.symm,rfl⟩)⟩
noncomputable def coreEdges {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (R:Finset V):Finset (Sym2 V):=by
 classical
 exact G.edgeFinset.filter (fun e => ∀ x∈e,x∉R)
theorem mem_coreEdges {V:Type*} [Fintype V] [DecidableEq V]
   {G:SimpleGraph V} [DecidableRel G.Adj] {R:Finset V} {e:Sym2 V} :
   e∈coreEdges G R ↔ e∈G.edgeFinset∧∀ x∈e,x∉R:=by
 classical
 simp [coreEdges]
theorem untouched {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   [DecidableRel G.Adj] {B m k:ℕ} (room:m≤ B) (long:2≤ k)
   (Q:Fin B→Fin (k+1)→V)
   (inj:∀ a i b j,Q a i=Q b j→a=b∧i=j)
   (adj:∀ a (j:Fin k),G.Adj (Q a j.castSucc) (Q a j.succ))
   (bare:∀ a (j:Fin (k+1)),0 < j.val→j.val < k→G.degree (Q a j)=2)
   (R:Finset V)
   (desc:∀ x,x∈R ↔ ∃ (a:Fin B) (j:Fin (k+1)),a.val < m ∧
     0 < j.val∧j.val < k∧Q a j=x) :
   (coreEdges G R).card=G.edgeFinset.card-m*k:=by
 classical
 let idx:=Fin.castLEEmb room
 let f (p:Fin m × Fin k):Sym2 V:=s(Q (idx p.1) p.2.castSucc,Q (idx p.1) p.2.succ)
 let F:=univ.image f
 have fInj:Function.Injective f:=by
   rintro ⟨a,i⟩ ⟨b,j⟩ e
   change s(Q (idx a) i.castSucc,Q (idx a) i.succ) =
     s(Q (idx b) j.castSucc,Q (idx b) j.succ) at e
   rcases Sym2.eq_iff.mp e with ⟨p,_⟩|⟨p,q⟩
   · obtain ⟨e₁,e₂⟩:=inj _ _ _ _ p
     exact Prod.ext (idx.injective e₁) (Fin.castSucc_injective _ e₂)
   · have t:=congrArg Fin.val (inj _ _ _ _ p).2
     have t':=congrArg Fin.val (inj _ _ _ _ q).2
     simp only [Fin.val_castSucc,Fin.val_succ] at t t'
     omega
 have cardF:F.card=m*k:=by
   change (univ.image f).card=_
   rw [card_image_of_injective _ fInj,card_univ,Fintype.card_prod]
   simp
 have sub:F⊆G.edgeFinset:=by
   intro e he
   obtain ⟨⟨a,j⟩,_,rfl⟩:=mem_image.mp he
   exact mem_edgeFinset.mpr (adj _ j)
 have touch (e:Sym2 V) (he:e∈G.edgeFinset):e∈F ↔ ∃ x∈e,x∈R:=by
   constructor
   · intro h
     obtain ⟨⟨a,j⟩,_,rfl⟩:=mem_image.mp h
     by_cases first:j.val=0
     · refine ⟨Q (idx a) j.succ,Sym2.mem_iff.mpr (Or.inr rfl),(desc _).mpr ?_⟩
       exact ⟨idx a,j.succ,a.isLt,by simp,by simpa [first] using (show 1 < k by omega),rfl⟩
     · refine ⟨Q (idx a) j.castSucc,Sym2.mem_iff.mpr (Or.inl rfl),(desc _).mpr ?_⟩
       exact ⟨idx a,j.castSucc,a.isLt,Nat.pos_of_ne_zero first,j.isLt,rfl⟩
   · rintro ⟨x,hx,hR⟩
     obtain ⟨a,j,ai,j0,jk,rfl⟩:=(desc x).mp hR
     obtain ⟨v,rfl⟩:=Sym2.mem_iff_exists.mp hx
     obtain ⟨l,eq⟩:=incident G Q inj adj bare a j j0 jk v (mem_edgeFinset.mp he)
     let b:Fin m:=⟨a.val,ai⟩
     have hba:idx b=a:=Fin.ext rfl
     refine mem_image.mpr ⟨(b,l),mem_univ _,?_⟩
     change s(Q (idx b) l.castSucc,Q (idx b) l.succ)=_
     rw [hba]
     exact eq.symm
 have eq:coreEdges G R=G.edgeFinset \ F:=by
   ext e
   simp only [mem_coreEdges,mem_sdiff]
   constructor
   · rintro ⟨he,clean⟩
     exact ⟨he,fun h => by obtain ⟨x,hx,hR⟩:=(touch e he).mp h; exact clean x hx hR⟩
   · rintro ⟨he,clean⟩
     exact ⟨he,fun x hx hR => clean ((touch e he).mpr ⟨x,hx,hR⟩)⟩
 rw [eq,card_sdiff_of_subset sub,cardF]
end KPathBE

namespace KPathBCN
open Finset SimpleGraph KPathTC
def Ready {n:ℕ} (T:SimpleGraph (Fin (n+1))) (R:Finset (Fin (n+1))) (m k:ℕ)
   (U V:Finset (Fin (2*n+1))) (C C₀:Finset (Fin n)):Prop :=
 ∃ (g:Fin (n+1)→Fin (2*n+1)) (D:Finset ℕ),
   D.card=m*k∧D⊆Icc 1 n∧(C∪C₀).map (encode n)⊆D ∧
   Set.InjOn g {x | x∉R} ∧
   (∀ x,x∉R→ g x∉U∪V) ∧
   (∀ x y,x∉R→y∉R→T.Adj x y→colour (g x) (g y)∉D) ∧
   ∀ x y u v,x∉R→y∉R→u∉R→v∉R→T.Adj x y→T.Adj u v →
     colour (g x) (g y)=colour (g u) (g v)→s(x,y)=s(u,v)
end KPathBCN

namespace KPathBU
open Finset SimpleGraph KCyclP KRandS
 KPathTC KStarCo
theorem complete {n B m k:ℕ} (hn:0 < n) (room:m≤ B) (long:2≤ k) (limit:m*k≤ n)
   (G:SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] (tree:G.IsTree)
   (Q:Fin B→Fin (k+1)→Fin (n+1))
   (inj:∀ a i b j,Q a i=Q b j→a=b∧i=j)
   (adj:∀ a (j:Fin k),G.Adj (Q a j.castSucc) (Q a j.succ))
   (bare:∀ a (j:Fin (k+1)),0 < j.val→j.val < k→G.degree (Q a j)=2)
   (R:Finset (Fin (n+1)))
   (desc:∀ x,x∈R ↔ ∃ (a:Fin B) (j:Fin (k+1)),a.val < m ∧
     0 < j.val∧j.val < k∧Q a j=x)
   (H:SimpleGraph {x:Fin (n+1) // x∉R})
   (kept:∀ x y,G.Adj x.val y.val→H.Adj x y)
   (f:{x:Fin (n+1) // x∉R} ↪ Host n)
   (U V:Finset (Host n)) (C C₀:Finset (Fin n))
   (good:Core hn f H.Adj (univ \ (U∪V)) (univ \ (C∪C₀))) :
   ∃ (g:Fin (n+1)→Host n) (D:Finset ℕ),
     D.card=m*k∧D⊆Icc 1 n∧(C∪C₀).map (encode n)⊆D ∧
     Set.InjOn g {x | x∉R} ∧
     (∀ x,x∉R→ g x∉U∪V) ∧
     (∀ x y,x∉R→y∉R→G.Adj x y→colour (g x) (g y)∉D) ∧
     ∀ x y u v,x∉R→y∉R→u∉R→v∉R→G.Adj x y→G.Adj u v →
       colour (g x) (g y)=colour (g u) (g v)→s(x,y)=s(u,v):=by
 classical
 let g (x:Fin (n+1)):=if h:x∉R then f ⟨x,h⟩ else 0
 have gEq (x) (h:x∉R):g x=f ⟨x,h⟩:=dif_pos h
 let em:Sym2 (Fin (n+1))→Fin n :=
   Sym2.lift ⟨fun x y => nd n hn (g x) (g y),fun x y => nd_symm hn (g x) (g y)⟩
 have emEq (x y):em s(x,y)=nd n hn (g x) (g y):=rfl
 let edges:=KPathBE.coreEdges G R
 have data {x y:Fin (n+1)} (h:s(x,y)∈edges):G.Adj x y∧x∉R∧y∉R:=by
   obtain ⟨he,hr⟩:=KPathBE.mem_coreEdges.mp h
   exact ⟨mem_edgeFinset.mp he,hr x (Sym2.mem_iff.mpr (Or.inl rfl)),
     hr y (Sym2.mem_iff.mpr (Or.inr rfl))⟩
 have equalEdges {x y u v:Fin (n+1)} (hx:x∉R) (hy:y∉R) (hu:u∉R)
     (hv:v∉R) (hxy:G.Adj x y) (huv:G.Adj u v)
     (same:nd n hn (g x) (g y)=nd n hn (g u) (g v)):s(x,y)=s(u,v):=by
   rw [gEq x hx,gEq y hy,gEq u hu,gEq v hv] at same
   rcases good.1 (kept ⟨x,hx⟩ ⟨y,hy⟩ hxy) (kept ⟨u,hu⟩ ⟨v,hv⟩ huv) same with ⟨a,b⟩|⟨a,b⟩
   · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩)
   · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩)
 have emInj:Set.InjOn em edges:=by
   intro x hx y hy h
   induction x using Sym2.ind with
   | h a b =>
     induction y using Sym2.ind with
     | h c d =>
       obtain ⟨ab,ha,hb⟩:=data hx
       obtain ⟨cd,hc,hd⟩:=data hy
       exact equalEdges ha hb hc hd ab cd h
 have cardG:G.edgeFinset.card=n:=by
   have h:=tree.card_edgeFinset
   simpa using Nat.add_right_cancel (show G.edgeFinset.card+1=n+1 by simpa using h)
 have edgeCount:edges.card=n-m*k:=by
   change (KPathBE.coreEdges G R).card=_
   rw [KPathBE.untouched G room long Q inj adj bare R desc,cardG]
 let used:=edges.image em
 let D₀:=univ \ used
 let D:=D₀.map (encode n)
 have usedCard:used.card=n-m*k:=by
   change (edges.image em).card=_
   rw [card_image_of_injOn emInj,edgeCount]
 have dSize:D.card=m*k:=by
   change (D₀.map _).card=_
   rw [card_map]
   change (univ \ used).card=_
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,usedCard]
   omega
 have reserve:C∪C₀⊆D₀:=by
   refine subset_sdiff.mpr ⟨subset_univ _,?_⟩
   rw [Finset.disjoint_left]
   intro d hd hd'
   obtain ⟨e,he,eq⟩:=mem_image.mp hd'
   have no:em e∉C∪C₀:=by
     induction e using Sym2.ind with
     | h a b =>
       obtain ⟨ab,ha,hb⟩:=data he
       rw [emEq,gEq a ha,gEq b hb]
       exact (mem_sdiff.mp (good.2.2 _ _ (kept _ _ ab))).2
   exact no (eq.symm ▸ hd)
 have diff {x y} (hx:x∉R) (hy:y∉R) (h:G.Adj x y):g x≠g y:=by
   rw [gEq x hx,gEq y hy]
   exact fun eq => h.ne (congrArg Subtype.val (f.injective eq))
 refine ⟨g,D,dSize,?_,map_subset_map.mpr reserve,?_,?_,?_,?_⟩
 · rw [← encode_image]
   exact map_subset_map.mpr (subset_univ _)
 · intro x hx y hy eq
   rw [gEq x hx,gEq y hy] at eq
   exact congrArg Subtype.val (f.injective eq)
 · intro x hx
   rw [gEq x hx]
   exact (mem_sdiff.mp (good.2.1 _)).2
 · intro x y hx hy ab h
   rw [colour_eq hn (diff hx hy ab)] at h
   obtain ⟨d,hd,deq⟩:=mem_map.mp h
   have eq:=(encode n).injective deq
   have xs:s(x,y)∈edges :=
     KPathBE.mem_coreEdges.mpr ⟨mem_edgeFinset.mpr ab,fun z hz => by
       rcases Sym2.mem_iff.mp hz with rfl|rfl <;> assumption⟩
   exact (mem_sdiff.mp hd).2 (mem_image.mpr ⟨s(x,y),xs,(emEq x y).trans eq.symm⟩)
 · intro x y u v hx hy hu hv xy uv e
   rw [colour_eq hn (diff hx hy xy),colour_eq hn (diff hu hv uv)] at e
   exact equalEdges hx hy hu hv xy uv ((encode n).injective e)
end KPathBU

namespace KPathBCS
theorem sizes {n k m:ℕ} (klarge:3≤ k) (host:12800*k≤ n)
   (few:m≤ n/(6400*k)/2) :
   let B:=n/(6400*k)
   (24/1000000:ℝ)*n≤ ((B-m)*(k-1):ℕ) ∧
     n≤ 2*(n+1-m*(k-1))∧m*k≤ n:=by
 let d:=6400*k
 let B:=n/d
 change (24/1000000:ℝ)*n≤ ((B-m)*(k-1):ℕ) ∧
   n≤ 2*(n+1-m*(k-1))∧m*k≤ n
 have dp:0 < d:=by dsimp [d]; positivity
 have mod:=Nat.mod_lt n dp
 have div:=Nat.div_add_mod' n d
 have lower:n≤ 2*(B*d):=by change B*d+n%d=n at div; omega
 have upper:B*d≤ n:=Nat.div_mul_le_self _ _
 have mB:m≤ B:=few.trans (Nat.div_le_self _ _)
 have mHalf:2*m≤ B:=by
   have h:=Nat.div_mul_le_self B 2
   change m≤ B/2 at few
   omega
 have coreN:n≤ 38400*((B-m)*(k-1)):=by
   have unused:B≤ 2*(B-m):=by omega
   have mul:=Nat.mul_le_mul_right k unused
   have kept:25600*k≤ 38400*(k-1):=by omega
   calc
     _≤ 2*(B*d):=lower
     _=12800*(B*k):=by dsimp [d]; ring
     _≤ 12800*(2*(B-m)*k):=Nat.mul_le_mul_left _ mul
     _=(B-m)*(25600*k):=by ring
     _≤ (B-m)*(38400*(k-1)):=Nat.mul_le_mul_left _ kept
     _=_:=by ring
 have e:6400*(m*k)≤ n:=by
   calc
     _=m*d:=by dsimp [d]; ring
     _≤ B*d:=Nat.mul_le_mul_right _ mB
     _≤ _:=upper
 have lost:m*(k-1)≤ m*k:=Nat.mul_le_mul_left _ (by omega)
 refine ⟨?_,by omega,by omega⟩
 have h:(n:ℝ)≤ 38400*((B-m)*(k-1):ℕ):=by exact_mod_cast coreN
 have n0:0≤ (n:ℝ):=Nat.cast_nonneg _
 nlinarith only [h,n0]
theorem paletteMargin {n k m:ℕ} (hn:0 < n) (mpos:0 < m)
   (η:ℝ) (gate:4≤ η*k) :
   let ε:ℝ:=((m:ℝ)*k)/n
   let E:ℝ:=((m:ℝ)*(k-1)-1)/n
   let q:ℝ:=(1-η)*ε
   η*ε/2≤ E-q:=by
 let ε:ℝ:=((m:ℝ)*k)/n
 let E:ℝ:=((m:ℝ)*(k-1)-1)/n
 let q:ℝ:=(1-η)*ε
 change η*ε/2≤ E-q
 have npos:0 < (n:ℝ):=by exact_mod_cast hn
 have mp:(1:ℝ)≤ m:=by exact_mod_cast mpos
 have exactE:E-q=(η*((m:ℝ)*k)-m-1)/n:=by
   dsimp [E,q,ε]
   field_simp
   <;> ring
 have eps:η*ε/2=(η*((m:ℝ)*k)/2)/n:=by
   dsimp [ε]
   ring
 rw [exactE,eps]
 apply (div_le_div_iff_of_pos_right npos).mpr
 nlinarith only [mp,mul_le_mul_of_nonneg_right gate (show 0≤ (m:ℝ) by positivity)]
end KPathBCS

namespace KPathBCR
open Filter KPathBS KPathBC KPathBD
 KPathBMR
set_option maxHeartbeats 1200000 in
theorem gates :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     let m:=firstCount pair.1 k
     let η:ℝ:=1/2^((height k)^2)
     let ε:ℝ:=(m:ℝ)*k/pair.1
     let e:ℝ:=((m:ℝ)*(k-1)-1)/pair.1
     let q:=(1-η)*ε
     let γ:=2*mu k
     let β:=η*ε/4
     ∃ η':ℝ,0≤ η'∧η'≤ 1∧(1-η')*e=q ∧
       0 < γ∧6*γ≤ 1∧0 < β∧β < (24/1000000:ℝ)/4∧β≤ e/2∧β≤ η'*e ∧
       6*γ≤ β^2/1048576∧1/8≤ β*(k:ℝ)^2:=by
 filter_upwards [sizes,height_in_window 50,faster_inverse 1 1 4] with pair sizes heightEnough fast
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 let m:=firstCount n k
 let h:=height k
 let η:ℝ:=1/2^(h^2)
 let ε:ℝ:=(m:ℝ)*k/n
 let e:ℝ:=((m:ℝ)*(k-1)-1)/n
 let q:=(1-η)*ε
 let γ:=2*mu k
 let β:=η*ε/4
 obtain ⟨hn,_,_,_,eLow,eHigh,qLow,_,_⟩:=sizes k hk near
 have high:50≤ h:=heightEnough k hk near
 have h0:0 < h:=by omega
 have η0:0 < η:=by dsimp [η]; positivity
 have η1:η≤ 1:=div_le_one (by positivity) |>.mpr (one_le_pow₀ (by norm_num))
 have ε0:0 < ε:=(by positivity:0 < 1/(2*(2:ℝ)^h)).trans_le eLow
 have mpos:0 < m:=by
   by_contra! notPositive
   have mz:m=0:=by omega
   simp [ε,mz] at ε0
 have q0:0 < q:=(by positivity:0 < 2*ε/3).trans_le qLow
 have μ0:0 < mu k:=by unfold mu dyadic; positivity
 have h23:h^2≤ h^3:=Nat.pow_le_pow_right h0 (by decide)
 have h13:h≤ h^3:=by
   simpa using Nat.pow_le_pow_right h0 (show 1≤ 3 by decide)
 have μle (j:ℕ) (le:j≤ h^3):mu k≤ 1/(2:ℝ)^j:=by
   unfold mu dyadic
   rw [one_mul]
   exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)
 have μk:4≤ (k:ℝ)*mu k:=by simpa using fast k hk near
 have gate:4≤ η*(k:ℝ):=by
   have bound:=mul_le_mul_of_nonneg_right (show mu k≤ η from μle _ h23) (Nat.cast_nonneg k)
   nlinarith only [μk,bound]
 have slack:2*β≤ e-q:=by
   convert KPathBCS.paletteMargin hn mpos η gate using 1 <;> dsimp [e,q,ε,β] <;> ring
 have β0:0 < β:=by dsimp [β]; positivity
 have e0:0 < e:=by linarith only [slack,q0,β0]
 let η':=(e-q)/e
 have η0':0≤ η':=div_nonneg (by linarith only [β0,slack]) e0.le
 have η1':η'≤ 1:=(div_le_one e0).mpr (by linarith only [q0])
 have effect:η'*e=e-q:=by dsimp [η']; field_simp
 have βupper:β < (24/1000000:ℝ)/4:=by
   have h:=mul_le_mul_of_nonneg_right η1 ε0.le
   dsimp [β]
   linarith only [h,show ε≤ 1/2^50 from eHigh]
 have εhalf:mu k/2≤ ε:=by
   have h:=div_le_div_of_nonneg_right (μle _ h13) (by norm_num:(0:ℝ)≤ 2)
   exact h.trans_eq (by ring) |>.trans eLow
 have betaLower:(mu k)^2/8≤ β:=by
   have h₁:=mul_le_mul (μle _ h23) εhalf (by positivity:0≤ mu k/2) η0.le
   dsimp [β]
   nlinarith only [h₁]
 have βk:1/8≤ β*(k:ℝ)^2:=by
   nlinarith
 have hexponent:30+2*(h^2+h)≤ h^3:=by
   have hsq:50*h≤ h^2:=by simpa only [pow_two] using Nat.mul_le_mul_right h high
   have hcube:50*h^2≤ h^3:=by
     rw [show h^3=h*h^2 by ring]
     exact Nat.mul_le_mul_right (h^2) high
   omega
 have βdyadic:1/(8*(2:ℝ)^(h^2+h))≤ β:=by
   calc
     _=η*(1/(2*(2:ℝ)^h))/4:=by dsimp [η]; rw [pow_add]; ring
     _≤ _:=by dsimp [β]; gcongr
 have initial:6*γ≤ β^2/1048576:=by
   have b:=pow_le_pow_left₀ (by positivity:0≤ 1/(8*(2:ℝ)^(h^2+h))) βdyadic 2
   have lower:1/(64*(2:ℝ)^(2*(h^2+h)))≤ β^2:=by
     simpa only [div_pow,one_pow,mul_pow,← pow_mul,Nat.mul_comm _ 2,
       show (8:ℝ)^2=64 by norm_num] using b
   have small:=μle _ hexponent
   have eq:12*(1/(2:ℝ)^(30+2*(h^2+h))) ≤
       (1/(64*(2:ℝ)^(2*(h^2+h))))/1048576:=by
     rw [pow_add]
     have p:0 < (2:ℝ)^(2*(h^2+h)):=by positivity
     field_simp
     norm_num
   dsimp [γ]
   nlinarith only [mul_le_mul_of_nonneg_left small (by norm_num:(0:ℝ)≤ 12),eq,lower]
 have γUpper:6*γ≤ 1:=by
   have h:=μle 4 ((by omega:4≤ h).trans h13)
   norm_num at h
   dsimp [γ]
   linarith only [h]
 have exactRate:(1-η')*e=q:=by linarith only [effect]
 have γ0:0 < γ:=by dsimp [γ]; positivity
 have βhalf:β≤ e/2:=by linarith only [q0,slack]
 have βeta:β≤ η'*e:=by linarith only [slack,effect,β0]
 exact ⟨η',η0',η1',exactRate,γ0,γUpper,β0,βupper,βhalf,βeta,initial,βk⟩
end KPathBCR

namespace KSharNR
open Filter Topology KCaseANS KAnchCF
private theorem scale_mono {x y:ℝ} (hx:0≤ x) (h:x≤ y) :
   KMatcS.scale x≤ KMatcS.scale y:=by
 simp only [KMatcS.formula]
 gcongr
private theorem error_mono {n l:ℕ} {x y:ℝ} (hx:0 < x) (h:x≤ y)
   (hl:0 < l) (gate:162≤ (KMatcS.scale (x/l))^3*n) :
   matchingError n l y≤ matchingError n l x:=by
 let a:=(KMatcS.scale (x/l))^3/54
 let b:=(KMatcS.scale (y/l))^3/54
 have xl:0≤ x/l:=by positivity
 have xy:x/(l:ℝ)≤ y/l:=by gcongr
 have sx:0≤ KMatcS.scale (x/l):=by rw [KMatcS.formula]; positivity
 have ab:a≤ b:=by dsimp [a,b]; gcongr; exact scale_mono xl xy
 have an:3≤ a*n:=by dsimp [a]; linarith only [gate]
 have a0:0≤ a:=by dsimp [a]; positivity
 let N:ℝ:=(2*n+1:ℕ)
 have Nform:N=2*(n:ℝ)+1:=by simp [N]
 have lower:6≤ (a+b)*N:=by rw [Nform]; nlinarith [mul_nonneg (sub_nonneg.mpr ab) (Nat.cast_nonneg (α:=ℝ) n)]
 have expo:b/96-b^2*N/576≤ a/96-a^2*N/576:=by
   nlinarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr lower)]
 unfold matchingError
 change _*(N*(4*Real.exp (b/96-b^2*N/576))+_)≤ _*(N*(4*Real.exp (a/96-a^2*N/576))+_)
 gcongr
 exact xl.trans xy
theorem estimates:∀ᶠ n:ℕ in atTop,∀ γ β:ℝ,q n≤ γ→beta n≤ β →
   let D:=d n
   (65536≤ (D:ℝ)*γ^2∧65536≤ β^2*n ∧
     18≤ (KMatcS.scale (γ/((D^8:ℕ):ℝ)))^3*n∧896≤ (D:ℝ)*γ^5) ∧
   (14*(n:ℝ)+4)*Real.exp (-γ^2*n/(131072*(D:ℝ)^12))+
     (2*Real.exp (-(β^2/1048576)^2*n)+n*Real.exp (-(β/16)^2*D))+
     2*matchingError n (D^8) γ+(2*(n:ℝ)+1)^2*Real.exp (1-γ^5*n/64)≤ 1/10:=by
 have c0:0 < coefficient:=by unfold coefficient; positivity
 have grow:=(KThre.n_div_power 56376).const_mul_atTop (pow_pos c0 3)
 filter_upwards [gates,grow.eventually_ge_atTop 162,
   KCaseANE.tendsto_error.eventually_le_const (by norm_num:(0:ℝ) < 1/10)] with n g large err
 intro γ β hq hb
 dsimp only
 obtain ⟨_,hd,q0,_,b0,_,sm,st,_,mt,pt⟩:=g
 have hratio:q n/(((d n)^8:ℕ):ℝ)≤ γ/(((d n)^8:ℕ):ℝ):=by gcongr
 have qr:0≤ q n/(((d n)^8:ℕ):ℝ):=by positivity
 have big:162≤ (KMatcS.scale (q n/(((d n)^8:ℕ):ℝ)))^3*n:=by
   rw [matching_scale]
   have eq:(coefficient/(KThre.scale n:ℝ)^18792)^3*n =
       coefficient^3*((n:ℝ)/(KThre.scale n:ℝ)^56376):=by
     simp only [div_pow,← pow_mul]
     ring
   rwa [eq]
 have mon:=scale_mono qr hratio
 have sx:0≤ KMatcS.scale (q n/(((d n)^8:ℕ):ℝ)):=by rw [KMatcS.formula]; positivity
 constructor
 · exact ⟨sm.trans (by gcongr),st.trans (by gcongr),mt.trans (by gcongr),pt.trans (by gcongr)⟩
 · apply le_trans _ err
   unfold KCaseANE.error
   have hm:=error_mono q0 hq (pow_pos (by omega:0 < d n) 8) big
   gcongr
end KSharNR

namespace KPathBCN
open Filter Finset SimpleGraph KCyclP KExacR KRese
 KCoup KFiniL KPathBS KPathBC
 KPathBD KPathBMR KPathTC
set_option maxHeartbeats 1800000 in
theorem embed :
   ∀ᶠ pair:ℕ × ℕ in atTop,∀ k≤ KThre.scale pair.1,pair.2≤ k →
     let m:=firstCount pair.1 k
     let B:=pair.1/(6400*k)
     let q:ℝ:=(1-1/(2:ℝ)^((height k)^2))*((m:ℝ)*k/pair.1)
     ∀ (T:SimpleGraph (Fin (pair.1+1))) [DecidableRel T.Adj],T.IsTree →
     ∀ Q:Fin B→Fin (k+1)→Fin (pair.1+1),
       (∀ a i b j,Q a i=Q b j→a=b∧i=j) →
       (∀ a (j:Fin k),T.Adj (Q a j.castSucc) (Q a j.succ)) →
       (∀ a (j:Fin (k+1)),0 < j.val→j.val < k→T.degree (Q a j)=2) →
     ∃ (R:Finset (Fin (pair.1+1))) (θ:KNearEF.Space pair.1→ℝ)
       (U:KNearEF.Space pair.1→Host pair.1→Bool)
       (C:KNearEF.Space pair.1→Fin pair.1→Bool)
       (W:KNearEF.Space pair.1→Field pair.1),
       (∀ x,x∈R ↔ ∃ (a:Fin B) (j:Fin (k+1)),a.val < m ∧
         0 < j.val∧j.val < k∧Q a j=x) ∧
       (∀ w,0≤ θ w)∧(∑ w,θ w)=1∧HasLaw θ U (fun _ => 1/1000000) ∧
       HasLaw θ C (fun _ => q)∧HasLaw θ W (rates (mu k) (mu k)) ∧
       KPair.Mix θ U (fun w x=>W w (.inr x)) (1/1000000) (mu k) ∧
       KPair.Mix θ C (fun w x=>W w (.inl x)) q (mu k) ∧
       (∀ w,Disjoint (bitSet (U w)) (verts (W w))) ∧
       (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
       prob θ (fun w => ¬Ready T R m k (bitSet (U w)) (verts (W w))
         (bitSet (C w)) (rainbowPool (W w)))≤ 1/10:=by
 classical
 filter_upwards [host_growth 400000 26,KPathBCR.gates,
   host_event KSharNR.estimates,host_event (KThre.power_le 257),
   inverse_pow 1 1] with pair growth margins rates scaleBound inverse
 obtain ⟨n,threshold⟩:=pair
 intro k hk near
 dsimp only
 let m:=firstCount n k
 let B:=n/(6400*k)
 let η:ℝ:=1/2^((height k)^2)
 let ε:ℝ:=(m:ℝ)*k/n
 let e:ℝ:=((m:ℝ)*(k-1)-1)/n
 let q:ℝ:=(1-η)*ε
 let γ:ℝ:=mu k
 let β:ℝ:=η*ε/4
 let d:=KCaseANS.d n
 let P:ℝ:=24/1000000
 intro T _ tree Q inj adj bare
 obtain ⟨large,nlarge⟩:=growth k hk near
 have kpos:0 < k:=by omega
 have kBound:k≤ n:=by
   have mon:=Nat.pow_le_pow_right kpos (show 1≤ 26 by decide)
   simpa only [pow_one] using mon.trans nlarge
 have hn:0 < n:=kpos.trans_le kBound
 have Np:(0:ℝ) < n:=by exact_mod_cast hn
 have nhost:12800*k≤ n:=by
   calc
     _≤ k*k:=Nat.mul_le_mul_right _ (by omega)
     _=k^2:=by ring
     _≤ k^26:=Nat.pow_le_pow_right kpos (by decide)
     _≤ n:=nlarge
 have halfB:m≤ B/2:=min_le_left _ _
 have room:m≤ B:=halfB.trans (Nat.div_le_self _ _)
 obtain ⟨coreSize,halfN,mn⟩:=KPathBCS.sizes (by omega:3≤ k) nhost halfB
 obtain ⟨R,H,removed,count,treeH,kept,dense⟩:=KPathBCo.tree room T tree Q inj bare
 let I:={x:Fin (n+1) // x∉R}
 let K:Finset I:=univ
 have Ksize:K.card=n+1-m*(k-1):=(card_univ).trans count
 have half:(n:ℝ)/2≤ K.card:=by
   have h:(n:ℝ)≤ 2*((n+1-m*(k-1):ℕ):ℝ):=by exact_mod_cast halfN
   rw [Ksize]
   linarith only [h]
 let L:=KThre.scale n
 have kL:k≤ L:=hk
 have ks:k≤ d:=kL.trans (by
   change L≤ L^128
   simpa only [pow_one] using Nat.pow_le_pow_right (kpos.trans_le kL) (show 1≤ 128 by decide))
 have order:4*d^2≤ K.card:=by
   have enough:8*d^2≤ n:=calc
     _≤ L*L^256:=by
       change 8*(L^128)^2≤ _
       rw [← pow_mul]
       exact Nat.mul_le_mul_right _ (by omega)
     _=L^257:=by rw [pow_succ L 256,Nat.mul_comm]
     _≤ n:=scaleBound
   omega
 have marked:K.card≤ d^3*K.card:=by
   have h:0 < d^3:=pow_pos (kpos.trans_le ks) 3
   simpa using Nat.mul_le_mul_right K.card (show 1≤ d^3 by omega)
 have keptCore:P*n≤ (KStarR.retained H 0).card :=
   coreSize.trans (by exact_mod_cast dense 0)
 have Pd:(400000:ℝ)≤ d:=by exact_mod_cast large.trans ks
 have Pn:(400000:ℝ)≤ n:=by exact_mod_cast large.trans kBound
 have hierarchy:(0:ℝ)+2≤ P*d/4:=by dsimp [P]; linarith only [Pd]
 have margin:2≤ P*n/4:=by dsimp [P]; linarith only [Pn]
 have size:(K.card:ℝ)=(1-e)*n:=by
   have sub:m*(k-1)≤ n+1:=(Nat.mul_le_mul_left _ (Nat.sub_le k 1)).trans (mn.trans (by omega))
   rw [Ksize,Nat.cast_sub sub,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1≤ k by omega)]
   dsimp [e]
   rw [sub_mul,one_mul,div_mul_cancel₀ _ Np.ne']
   push_cast
   ring
 obtain ⟨η',η0,η1,colourRate,twop,two6,β0,βP,βe,βη,twoi,βk⟩:=margins k hk near
 have γ0:0 < γ:=by dsimp [γ]; linarith only [twop]
 have γ6:6*γ≤ 1:=by dsimp [γ]; linarith only [two6]
 have initial:6*γ≤ β^2/1048576:=by
   change 6*(2*γ)≤ β^2/1048576 at twoi
   linarith only [twoi,γ0]
 have γk:1≤ γ*(k:ℝ):=by
   have h:1≤ (k:ℝ)*mu k:=by simpa only [pow_one] using inverse k hk near
   dsimp [γ]
   nlinarith only [h]
 have d16:16≤ d:=by omega
 have Lpos:0 < (L:ℝ):=by exact_mod_cast kpos.trans_le kL
 have kr:(k:ℝ)≤ L:=by exact_mod_cast kL
 have bigL:(8:ℝ)≤ L:=by exact_mod_cast (show 8≤ L by omega)
 have qle:KCaseANS.q n≤ γ:=by
   apply (div_le_iff₀ (pow_pos Lpos 20)).mpr
   have power:(L:ℝ)≤ (L:ℝ)^20:=by
     simpa using pow_le_pow_right₀ (by linarith:(1:ℝ)≤ L) (show 1≤ 20 by decide)
   exact γk.trans (mul_le_mul_of_nonneg_left (kr.trans power) γ0.le)
 have ble:KCaseANS.beta n≤ β:=by
   apply (div_le_iff₀ (pow_pos Lpos 8)).mpr
   have bound:8*(k:ℝ)^2≤ (L:ℝ)^8:=calc
     _≤ (L:ℝ)*(L:ℝ)^2:=by gcongr
     _=(L:ℝ)^3:=by ring
     _≤ _:=pow_le_pow_right₀ (by linarith) (by decide)
   change 1/8≤ β*(k:ℝ)^2 at βk
   calc
     1≤ 8*(β*(k:ℝ)^2):=by linarith only [βk]
     _=β*(8*(k:ℝ)^2):=by ring
     _≤ _:=mul_le_mul_of_nonneg_left bound β0.le
 obtain ⟨⟨small,star,matched,paths⟩,errorBound⟩:=rates γ β qle ble
 have enough:16≤ n:=by omega
 have ambient:Fintype.card I≤ n+1:=by change Fintype.card {x:Fin (n+1) // x∉R}≤ _; rw [count]; omega
 have induced:(H.induce (K:Set I)).IsTree:=by
   change (H.induce ((univ:Finset I):Set I)).IsTree
   rw [coe_univ]
   exact (SimpleGraph.induceUnivIso H).isTree_iff.mpr treeH
 have epos:0≤ e:=by
   have h:β≤ e/2:=βe
   have hp:0 < β:=β0
   linarith only [h,hp]
 obtain ⟨θ,U,C,W,f,nn,vLaw,cLaw,wLaw,mv,mc,vApart,cApart,failed⟩ :=
   KNearTU.embed H treeH.isAcyclic K K induced Subset.rfl
     n d 0 hn enough d16 ambient order marked P e η' γ β (by norm_num [P])
     epos η0 η1 γ0 γ6 β0 βP βe βη half size.le keptCore
     (by exact_mod_cast hierarchy) margin small star initial matched paths
 have norm:=KReseE.norm θ U _ vLaw
 have total:prob θ (fun w => ¬Ready T R m k (bitSet (U w)) (verts (W w))
     (bitSet (C w)) (rainbowPool (W w)))≤ 1/10:=by
   apply (prob_mono θ nn ?_).trans (failed.trans errorBound)
   intro w notReady good
   apply notReady
   let all:I ↪ K:=⟨fun x => ⟨x,mem_univ _⟩,fun x y h => congrArg Subtype.val h⟩
   refine KPathBU.complete hn room (by omega) mn T tree Q inj adj bare R removed H kept
     (all.trans (f w)) (bitSet (U w)) (verts (W w)) (bitSet (C w)) (rainbowPool (W w))
     ⟨?_,fun a => good.2.1 (all a),fun a b ab => good.2.2 (all a) (all b) ab⟩
   intro a b c d ab cd eq
   rcases good.1 (u:=all a) (v:=all b) (x:=all c) (y:=all d) ab cd eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
   · exact Or.inl ⟨all.injective h₁,all.injective h₂⟩
   · exact Or.inr ⟨all.injective h₁,all.injective h₂⟩
 have colourExact:(1-η')*e=q:=colourRate
 have vertexExact:P/24=1/1000000:=by norm_num [P]
 rw [colourExact] at cLaw mc
 rw [vertexExact] at vLaw mv
 exact ⟨R,θ,U,C,W,removed,nn,norm,vLaw,cLaw,wLaw,mv,mc,vApart,cApart,total⟩
end KPathBCN
open Finset Filter KRese KCoup KFiniL KCyclP
open KExacR KPathTC KPathBS KPathBC KPathBMR KPathBCN
private theorem reprSet {n:ℕ} (S:Finset ℕ) (h:S⊆Icc 1 n) :
    ∃ A:Finset (Fin n),S=A.map (encode n):=by
 rw [← encode_image] at h
 exact (Finset.subset_map_iff.mp h).imp fun A ha=>by aesop
private theorem jointField {Ω:Type} [Fintype Ω] {n:ℕ} (θ:Ω→ℝ) (W:Ω→Field n) (p:ℝ)
 (wl:HasLaw θ W (rates p p)) (A:Finset (Host n)) (B:Finset (Fin n)):
 prob θ (fun w=>A⊆verts (W w) ∧ B⊆rainbowPool (W w))=p^(A.card+B.card):=by
 classical
 let D:=B.disjSum A
 have same:(fun w=>A⊆verts (W w) ∧ B⊆rainbowPool (W w))=(fun w=>D⊆bitSet (W w)):=by
   funext w; apply propext
   constructor
   · rintro ⟨h,g⟩ (b|a) hb
     · simpa [bitSet] using (show W w (.inl b)=true from (mem_filter.mp (g (by simpa [D] using hb))).2)
     · simpa [bitSet] using (show W w (.inr a)=true from (mem_filter.mp (h (by simpa [D] using hb))).2)
   · intro h
     exact ⟨fun a ha=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (show Sum.inr a∈D by simp [D,ha]))).2⟩,
       fun b hb=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (show Sum.inl b∈D by simp [D,hb]))).2⟩⟩
 rw [same]
 refine (wl (fun t=>D⊆bitSet t)).trans ?_
 have eq:rates (K:=Fin n) (V:=Host n) p p=fun _=>p:=by funext a; cases a <;> rfl
 rw [eq]
 refine Eq.trans ?_ ((KDegr.cylinder (fun _=>p) D).trans (by simp [D,add_comm]))
 unfold mass
 apply sum_congr rfl; intro i _
 by_cases h:D⊆bitSet i <;> simp [h]
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1.H1 := by
 classical
 unfold OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1.H1
 obtain ⟨⟨N,b⟩,ok⟩:=eventually_atTop.1 KPathBCN.embed
 filter_upwards [eventually_ge_atTop N,KThre.scale_tendsto.eventually
   (eventually_ge_atTop ((b+8340)^2))] with n hn large
 dsimp only
 intro k hk gap T _ tree Q inj adj bare
 have fit:k≤ KThre.scale n:=hk.trans (Nat.sqrt_le_self _)
 have big:b+8340≤ Nat.sqrt (KThre.scale n):=Nat.le_sqrt.mpr (by simpa [pow_two] using large)
 change Nat.sqrt (KThre.scale n) < k+8340 at gap
 obtain ⟨R,θ,U,C,W,desc,nn,norm,_,_,wl,mv,mc,vd,cd,bad⟩ :=
   ok (n,b) (show (N,b)≤(n,b) from ⟨hn,le_rfl⟩) k fit (by change b≤k; omega) T tree Q inj adj bare
 let Ω:=KNearEF.Space n
 let e:Fin (Fintype.card Ω) ≃ Ω:=(Fintype.equivFin Ω).symm
 let m:=firstCount n k
 let Good (z:Ω):=Ready T R m k (bitSet (U z)) (verts (W z)) (bitSet (C z)) (rainbowPool (W z))
 have keep (E:Ω→Prop):prob (θ ∘ e) (fun i=>E (e i))=prob θ E:=by
   unfold prob
   exact e.sum_comp (fun z=>if E z then θ z else 0)
 have minor:mu k=1/(2:ℝ)^((height k)^3):=by simp [mu,KPathBD.dyadic]
 refine ⟨Fintype.card Ω,θ ∘ e,fun i=>bitSet (U (e i)),fun i=>verts (W (e i)),
   fun i=>(bitSet (C (e i))).map (encode n),fun i=>(rainbowPool (W (e i))).map (encode n),
   ⟨fun i=>nn _,(e.sum_comp θ).trans norm,?_,?_,?_,?_⟩,univ.filter (fun i=>Good (e i)),?_,?_⟩
 · intro i
   rw [← encode_image]
   refine ⟨vd _,?_,map_subset_map.mpr (subset_univ _),map_subset_map.mpr (subset_univ _)⟩
   simpa using cd (e i)
 · intro A B d
   have h:=(keep _).trans (mv A B d)
   rw [minor] at h
   refine Eq.trans ?_ h
   unfold prob
   apply sum_congr rfl; intro i _
   split <;> split <;> first | rfl | contradiction
 · intro A B sub d
   obtain ⟨A,rfl⟩:=reprSet A (subset_union_left.trans sub)
   obtain ⟨B,rfl⟩:=reprSet B (subset_union_right.trans sub)
   have h:=(keep _).trans (mc A B (by simpa using d))
   rw [minor] at h
   rw [card_map,card_map]
   refine Eq.trans ?_ h
   unfold prob
   apply sum_congr rfl; intro i _
   simp only [map_subset_map]
   split <;> split <;> first | rfl | contradiction
 · intro A B sub
   obtain ⟨B,rfl⟩:=reprSet B sub
   have h:=(keep _).trans (jointField θ W _ wl A B)
   rw [minor] at h
   rw [card_map]
   refine Eq.trans ?_ h
   unfold prob
   apply sum_congr rfl; intro i _
   simp only [map_subset_map]
 · have eq:(∑ i ∈ univ.filter (fun i=>Good (e i)),(θ ∘ e) i)+prob θ (fun z=>¬Good z)=1:=by
     rw [← keep,← norm,← e.sum_comp θ,sum_filter]
     unfold prob
     rw [← sum_add_distrib]
     apply sum_congr rfl; intro i _
     by_cases h:Good (e i) <;> simp [h]
   change prob θ (fun z=>¬Good z)≤ 1/10 at bad
   linarith
 · intro i hi
   obtain ⟨g,D,count,sub,used,one,avoid,clear,rain⟩:=(mem_filter.mp hi).2
   refine ⟨g,D,count,sub,by rwa [← map_union],?_,?_,?_,?_⟩
   all_goals simp only [desc] at one avoid clear rain
   · exact one
   · exact avoid
   · exact clear
   · exact rain
