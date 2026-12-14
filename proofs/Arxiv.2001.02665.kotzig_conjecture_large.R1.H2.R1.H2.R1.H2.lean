import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1
import Mathlib

/-!
# Uniform completion of bare paths in the near-distance colouring

This proves step H2 of the reduction in PR #145179. It formalizes the completion
argument of Montgomery, Pokrovskiy and Sudakov (arXiv 2001.02665). The endpoints
may be chosen after observing the reservoirs. The path construction handles
all admissible colour sets on a single event of mass at least one half.

The proof builds finite matching estimates, constructs switches and absorbers,
and combines the path layers. PathBH2.complete applies these estimates at the
required scales. PathBH2Target.solution derives the laws used by that theorem
from the three marginal identities in the submitted target.
-/

-- H2 proof by @XxNekroZxX, using the Kotzig research by @nickLayman and collaborators.
-- Research source: nickLayman/open-math-agents, commit 8768d107b8479ab3333bd7164c00a297c054719d.
-- H2 reduction by @Katsurado, lefttosolve2/open-math-agents PR #145179.

section
namespace KzNibbleTime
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
end KzNibbleTime
end

section
namespace KzNibblePolynomialTime
theorem controlled (ε:ℝ) (ε0:0 < ε) (ε1:ε≤ 1) :
   ∃ (m:ℕ) (δ:ℝ),0 < δ∧δ≤ 1 ∧
     (Real.exp (-δ))^m+32*m*δ^2≤ ε/2 ∧
     Real.exp (-2)*ε^2/16≤ (Real.exp (-2*δ))^m ∧
     (m:ℝ)*ε^3≤ 4096∧ε^2/1024≤ δ:=by
 obtain ⟨m,δ,δ0,_elapsed,loss,decay,rounds,step⟩:=KzNibbleTime.controlled ε ε0 ε1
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
   have h:(128*(t+2)+ε)*ε≤ 641:=by nlinarith only [tBound',square]
   have h':=mul_le_mul_of_nonneg_right h ε0.le
   nlinarith only [h',ε0]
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
end KzNibblePolynomialTime
end

section
namespace KzNibblePolynomialMargin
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
 obtain ⟨m,δ,δ0,δ1,loss,decay,rounds,step⟩:=KzNibblePolynomialTime.controlled ε ε0 ε1
 let a:ℝ:=Real.exp (-2)/16
 let B:ℝ:=67108864
 let K:ℝ:=k+4
 let ζ:ℝ:=a*c*ε^7/(B*K)
 have a0:0 < a:=by dsimp [a]; positivity
 have a1:a≤ 1:=by
   have h:Real.exp (-2)≤ 1:=Real.exp_le_one_iff.mpr (by norm_num)
   dsimp [a]; linarith
 have K4:4≤ K:=by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) k]
 have K0:0 < K:=by linarith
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
 have C0:0≤ C:=by dsimp [C]; positivity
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
end KzNibblePolynomialMargin
end

section
namespace KzLeaf
open Finset
def step {n:ℕ} (c:Fin n):Fin (2*n+1):=⟨c.val+1,by omega⟩
theorem step_ne_neg {n:ℕ} (c d:Fin n):step c ≠ -step d:=by
 have hn:step d ≠ 0:=by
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
theorem disjoint_endpoints {n:ℕ} (a:Fin (2*n+1)) {c d:Fin n} (h:c ≠ d) :
   Disjoint (endpoints a c) (endpoints a d):=by
 apply Finset.disjoint_left.mpr
 intro z hc hd
 exact h (signs_unique (signed_difference hc) (signed_difference hd) (Or.inl rfl))
theorem midpoint_injective {n:ℕ} {a b:Fin (2*n+1)} (h:a+a=b+b):a=b:=by
 have hh:=congrArg Fin.val h
 simp only [Fin.val_add] at hh
 have mod:2*a.val ≡ 2*b.val [MOD 2*n+1]:=by simpa [Nat.ModEq,two_mul] using hh
 have cop:(2*n+1).Coprime 2:=Nat.coprime_two_right.mpr ⟨n,rfl⟩
 exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop mod).eq_of_lt_of_lt a.isLt b.isLt)
end KzLeaf
end

section
namespace KzSwitcher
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
theorem choose_bases {V:Type*} [DecidableEq V] {t b:ℕ}
   (edges:Fin t→Finset (V × V)) (avoid:Finset V)
   (load:∀ i w,((edges i).filter (fun e => e.1=w ∨ e.2=w)).card≤ b)
   (room:∀ i:Fin t,(avoid.card+2*i.val)*b < (edges i).card) :
   ∃ f:Fin t→V × V,(∀ i,f i∈edges i∧(f i).1 ∉ avoid∧(f i).2 ∉ avoid) ∧
     Pairwise (fun i j => Disjoint ({(f i).1,(f i).2}:Finset V) {(f j).1,(f j).2}):=by
 let foot (e:V × V):Finset V:={e.1,e.2}
 let ok (i:Fin t) (e:V × V):=e∈edges i∧e.1 ∉ avoid∧e.2 ∉ avoid
 obtain ⟨f,hf,sep⟩:=pack foot (fun _ => (∅:Finset Unit)) 2 0 t ok (by
   intro i X D hx _
   let B:=avoid ∪ X
   let incident (w:V):=(edges i).filter (fun e => e.1=w ∨ e.2=w)
   have count:(B.biUnion incident).card≤ (avoid.card+2*i.val)*b:=by
     calc
       _≤ ∑ w∈B,(incident w).card:=card_biUnion_le
       _≤ ∑ _w∈B,b:=sum_le_sum fun w _ => load i w
       _=B.card*b:=by simp
       _≤ _:=Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_left (by omega) _))
   obtain ⟨e,hm,hnot⟩:∃ e∈edges i,e ∉ B.biUnion incident:=by
     by_contra! h
     exact (Nat.not_le_of_lt (room i)) ((card_le_card h).trans count)
   have f1:e.1 ∉ B:=fun h => hnot (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hm,Or.inl rfl⟩⟩)
   have f2:e.2 ∉ B:=fun h => hnot (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hm,Or.inr rfl⟩⟩)
   have fB:Disjoint (foot e) B:=by simpa [foot,disjoint_insert_left] using And.intro f1 f2
   exact ⟨e,⟨hm,fun h => f1 (mem_union_left _ h),fun h => f2 (mem_union_left _ h)⟩,
     (card_insert_le _ _).trans (by simp),by simp,fB.mono_right subset_union_right,by simp⟩)
 exact ⟨f,fun i => (hf i).1,fun _ _ h => (sep h).1⟩
end KzSwitcher
end

section
namespace KzReservoir
open Finset
def Cylinders {Ω A:Type*} [DecidableEq A] (space:Finset Ω) (mass:Ω→ℝ)
   (coins:Ω→Finset A) (p:ℝ):Prop :=
 ∀ s:Finset A,(∑ w∈space,if s ⊆ coins w then mass w else 0)=p^s.card
theorem block_transform {Ω A I:Type*} [DecidableEq A] [DecidableEq I]
   (space:Finset Ω) (mass:Ω→ℝ) (coins:Ω→Finset A) (p z:ℝ)
   (iid:Cylinders space mass coins p) (s:Finset I) (block:I→Finset A)
   (sep:(s:Set I).PairwiseDisjoint block) :
   (∑ w∈space,mass w*z^((s.filter (fun i => block i ⊆ coins w)).card)) =
     ∏ i∈s,(1+(z-1)*p^(block i).card):=by
 classical
 let h (w:Ω) (i:I):ℝ:=if block i ⊆ coins w then z-1 else 0
 have expand (w):z^((s.filter (fun i => block i ⊆ coins w)).card) =
     ∑ t∈s.powerset,∏ i∈t,h w i:=by
   rw [← prod_one_add]
   calc
     _=∏ i∈s,(if block i ⊆ coins w then z else 1):=by rw [prod_ite]; simp
     _=_:=by
       apply prod_congr rfl
       intro i _
       by_cases e:block i ⊆ coins w <;> simp [h,e]
 have term (t:Finset I) (w):(∏ i∈t,h w i) =
     if t.biUnion block ⊆ coins w then (z-1)^t.card else 0:=by
   by_cases he:t.biUnion block ⊆ coins w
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
   _=∑ w∈space,(if t.biUnion block ⊆ coins w then mass w else 0)*(z-1)^t.card:=by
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
   (∑ w∈space,if (s.filter (fun i => block i ⊆ coins w)).card≤ k then mass w else 0) ≤
     2^k*(1-p^b/2)^s.card:=by
 classical
 let count w:=(s.filter (fun i => block i ⊆ coins w)).card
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
     (if s ⊆ bitSet w then bitMass p w else 0)=∏ i,fac i (w i):=by
   by_cases h:s ⊆ bitSet w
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
end KzReservoir
end

section
namespace KzRandomSwitcher
open Finset KzReservoir
variable {V K:Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
def neighbours (colour:V→V→K) (v:V) (d:K):Finset V :=
 univ.filter (fun z => z ≠ v∧colour v z=d)
def edges (colour:V→V→K) (X Z:Finset V) (d:K):Finset (V × V) :=
 (X ×ˢ Z).filter (fun e => e.1 ≠ e.2∧colour e.1 e.2=d)
omit [Fintype K] in
theorem edge_load (colour:V→V→K) (sym:∀ u v,colour u v=colour v u)
   (two:∀ u d,(neighbours colour u d).card=2) (X Z:Finset V) (d:K) (w:V) :
   ((edges colour X Z d).filter (fun e => e.1=w ∨ e.2=w)).card≤ 4:=by
 let N:=neighbours colour w d
 let L:=N.image (fun v => (w,v))
 let R:=N.image (fun v => (v,w))
 have sub:(edges colour X Z d).filter (fun e => e.1=w ∨ e.2=w) ⊆ L ∪ R:=by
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
open KzLeaf
private theorem no_loop {n:ℕ} (u:Fin (2*n+1)) (d:Fin n):u ∉ endpoints u d:=by
 have hn:step d ≠ 0:=by intro h; have:=congrArg Fin.val h; simp [step] at this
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
private theorem label_exists {n:ℕ} {u v:Fin (2*n+1)} (h:u ≠ v) :
   ∃ d:Fin n,v∈endpoints u d:=by
 obtain ⟨d,_,hd⟩:=mem_biUnion.mp ((palette_covers u).symm ▸ mem_erase.mpr ⟨h.symm,mem_univ _⟩)
 exact ⟨d,hd⟩
noncomputable def nd (n:ℕ) (hn:0 < n) (u v:Fin (2*n+1)):Fin n :=
 if h:u ≠ v then (label_exists h).choose else ⟨0,hn⟩
theorem nd_eq_iff {n:ℕ} (hn:0 < n) {u v:Fin (2*n+1)} (huv:u ≠ v) (d:Fin n) :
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
   have ne:v ≠ u:=fun e => no_loop u d (e ▸ h)
   exact ⟨mem_univ _,ne,(nd_eq_iff hn ne.symm d).mpr h⟩
end KzRandomSwitcher
end

section
namespace KzPermutation
open Finset
variable {I:Type*} [Fintype I] [DecidableEq I]
private def fiber (A T:Finset I):Finset (Equiv.Perm I) :=
 univ.filter (fun σ => A.map σ.toEmbedding=T)
private theorem fibers_equal (A T:Finset I) (h:A.card=T.card) :
   (fiber A A).card=(fiber A T).card:=by
 classical
 obtain ⟨π,hπ⟩:=Equiv.Perm.exists_map_finset_eq A T h
 refine card_bij' (fun σ _ => σ.trans π) (fun τ _ => τ.trans π.symm) ?_ ?_ ?_ ?_
 · intro σ hσ
   apply mem_filter.mpr
   have e:=(mem_filter.mp hσ).2
   refine ⟨mem_univ _,?_⟩
   calc
     _=(A.map σ.toEmbedding).map π.toEmbedding:=by rw [Finset.map_map]; rfl
     _=T:=by rw [e,hπ]
 · intro τ hτ
   apply mem_filter.mpr
   have e:=(mem_filter.mp hτ).2
   refine ⟨mem_univ _,?_⟩
   calc
     _=(A.map τ.toEmbedding).map π.symm.toEmbedding:=by rw [Finset.map_map]; rfl
     _=A:=by rw [e,← hπ,Finset.map_map]; simp
 · intro σ _; ext; simp
 · intro τ _; ext; simp
def inside (A B:Finset I):Finset (Equiv.Perm I) :=
 univ.filter (fun σ => A.map σ.toEmbedding ⊆ B)
theorem inside_count (A B:Finset I) :
   (inside A B).card*(Fintype.card I).choose A.card =
     (Fintype.card (Equiv.Perm I))*B.card.choose A.card:=by
 classical
 have count (C:Finset I):(inside A C).card=C.card.choose A.card*(fiber A A).card:=by
   let t:=C.powersetCard A.card
   have e:inside A C=univ.filter (fun σ:Equiv.Perm I => A.map σ.toEmbedding∈t):=by
     ext σ
     simp [inside,t,mem_powersetCard]
   rw [e,← sum_card_fiberwise_eq_card_filter,sum_const_nat (m:=(fiber A A).card)]
   · simp [t]
   · intro y hy
     exact (fibers_equal A y (mem_powersetCard.mp hy).2.symm).symm
 have total:=count (univ:Finset I)
 have all:inside A (univ:Finset I)=univ:=by ext; simp [inside]
 rw [all,card_univ,card_univ] at total
 rw [count,total]
 ring
private theorem desc_ratio (n b a:ℕ) (hb:b≤ n) :
   b.descFactorial a*n^a≤ n.descFactorial a*b^a:=by
 induction a with
 | zero => simp
 | succ a ih =>
   by_cases h:a≤ b
   · have hb':b-a+a=b:=Nat.sub_add_cancel h
     have hn':n-a+a=n:=Nat.sub_add_cancel (h.trans hb)
     have factor:(b-a)*n≤ (n-a)*b:=by nlinarith [Nat.mul_le_mul_right a hb]
     rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
     calc
       _=((b-a)*n)*(b.descFactorial a*n^a):=by ring
       _≤ ((n-a)*b)*(n.descFactorial a*b^a):=Nat.mul_le_mul factor ih
       _=_:=by ring
   · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega:b < a+1)]; simp
theorem choose_ratio (n b a:ℕ) (hb:b≤ n) :
   b.choose a*n^a≤ n.choose a*b^a:=by
 apply Nat.le_of_mul_le_mul_left (c:=a.factorial) _ (Nat.factorial_pos _)
 simpa [← Nat.mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose] using desc_ratio n b a hb
def independentInside (k:ℕ) (A B:Finset I):Finset (Fin k→Equiv.Perm I) :=
 Fintype.piFinset (fun _ => inside A B)
theorem independent_bound {n:ℕ} (hn:Fintype.card I=n) (pos:0 < n) (k:ℕ) (A B:Finset I) :
   ((independentInside k A B).card:ℝ) / Fintype.card (Fin k→Equiv.Perm I) ≤
     ((B.card:ℝ)/n)^(k*A.card):=by
 have hA:A.card≤ n:=hn ▸ card_le_univ A
 have hB:B.card≤ n:=hn ▸ card_le_univ B
 have hn':0 < (n:ℝ):=by exact_mod_cast pos
 have ch:0 < (n.choose A.card:ℝ):=by exact_mod_cast Nat.choose_pos hA
 have perms:0 < (Fintype.card (Equiv.Perm I):ℝ):=by exact_mod_cast Fintype.card_pos
 have eqn:=inside_count A B
 rw [hn] at eqn
 have eqr:((inside A B).card:ℝ)*(n.choose A.card) =
     Fintype.card (Equiv.Perm I)*B.card.choose A.card:=by exact_mod_cast eqn
 have ratio:((inside A B).card:ℝ)/Fintype.card (Equiv.Perm I) =
     (B.card.choose A.card:ℝ)/n.choose A.card:=by
   rw [div_eq_div_iff perms.ne' ch.ne']; linarith
 have bound:((B.card.choose A.card:ℝ)/n.choose A.card)≤ ((B.card:ℝ)/n)^A.card:=by
   rw [div_pow,div_le_div_iff₀ ch (pow_pos hn' _)]
   exact_mod_cast (by simpa [Nat.mul_comm] using choose_ratio n B.card A.card hB :
     B.card.choose A.card*n^A.card≤ B.card^A.card*n.choose A.card)
 simpa [independentInside,Fintype.card_piFinset,Fintype.card_fun,← div_pow,pow_mul,
   Nat.mul_comm k A.card] using (pow_le_pow_left₀ (by positivity) (ratio.le.trans bound) k)
theorem choose_upper (n a:ℕ) (ha:0 < a) :
   (n.choose a:ℝ)≤ (3*(n:ℝ)/a)^a:=by
 have aa:(0:ℝ) < a:=by exact_mod_cast ha
 have fac:(0:ℝ) < a.factorial:=by exact_mod_cast Nat.factorial_pos _
 have e:=Real.pow_div_factorial_le_exp (a:ℝ) aa.le a
 have e':Real.exp (a:ℝ)≤ (3:ℝ)^a:=by
   rw [show Real.exp (a:ℝ)=Real.exp 1 ^ a by simp [← Real.exp_nat_mul]]
   exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
 have term:=(div_le_iff₀ fac).mp (e.trans e')
 have rat:(1:ℝ)/a.factorial≤ (3:ℝ)^a/(a:ℝ)^a:=by
   rw [div_le_div_iff₀ fac (pow_pos aa _)]
   simpa using term
 calc
   _≤ (n:ℝ)^a/a.factorial:=Nat.choose_le_pow_div _ _
   _≤ (n:ℝ)^a*((3:ℝ)^a/(a:ℝ)^a):=by
     simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left rat (show 0≤ (n:ℝ)^a by positivity)
   _=_:=by rw [div_pow,mul_pow]; ring
theorem small_cut_bound {n t:ℕ} (ht:0 < t) (small:4*t≤ n) :
   (n.choose t:ℝ)*n.choose (2*t)*(((2*t:ℕ):ℝ)/n)^(25*t)≤ (1/100:ℝ)^t:=by
 have t0:(0:ℝ) < t:=by exact_mod_cast ht
 have n0:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
 let x:ℝ:=2*t/n
 have xpos:0 < x:=by dsimp [x]; positivity
 have xsmall:x≤ 1/2:=by
   apply (div_le_iff₀ n0).mpr
   have h:4*(t:ℝ)≤ n:=by exact_mod_cast small
   linarith
 have h1:(n.choose t:ℝ)≤ (6/x)^t:=by
   convert choose_upper n t ht using 2
   dsimp [x]
   field_simp
   ring
 have h2:(n.choose (2*t):ℝ)≤ (3/x)^(2*t):=by
   convert choose_upper n (2*t) (by omega) using 2
   push_cast
   dsimp [x]
   field_simp
 have fac:(6/x)*((3/x)^2)*x^25=54*x^22:=by field_simp; ring
 have bound:54*x^22≤ 1/100:=by
   have e:=pow_le_pow_left₀ xpos.le xsmall 22
   norm_num at e ⊢
   linarith
 push_cast
 change _*x^(25*t)≤ _
 calc
   _≤ ((6/x)^t*(3/x)^(2*t))*x^(25*t) :=
     mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
   _=(54*x^22)^t:=by rw [← fac,pow_mul,pow_mul,← mul_pow,← mul_pow]
   _≤ _:=pow_le_pow_left₀ (by positivity) bound _
theorem large_cut_bound {n:ℕ} (hn:0 < n) :
   (n.choose (n/4+1):ℝ)^2*(((n-(n/4+1):ℕ):ℝ)/n)^(25*(n/4+1))≤ 1/4:=by
 let r:=n/4+1
 have hr:0 < r:=Nat.succ_pos _
 have rn:r≤ n:=by dsimp [r]; omega
 have n4:n≤ 4*r:=by dsimp [r]; omega
 have npos:0 < (n:ℝ):=by exact_mod_cast hn
 have q:(((n-r:ℕ):ℝ)/n)≤ 3/4:=by
   apply (div_le_iff₀ npos).mpr
   rw [Nat.cast_sub rn]
   have h:(n:ℝ)≤ 4*r:=by exact_mod_cast n4
   linarith
 have bin:(n.choose r:ℝ)≤ (2:ℝ)^n:=by exact_mod_cast Nat.choose_le_two_pow n r
 have h2:((2:ℝ)^n)^2≤ ((4:ℝ)^4)^r:=by
   rw [← pow_mul,← pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul]
   exact pow_le_pow_right₀ (by norm_num) (by omega)
 have rate:(4:ℝ)^4*(3/4)^25≤ 1/4:=by norm_num
 change (n.choose r:ℝ)^2*_^(25*r)≤ 1/4
 calc
   _≤ ((4:ℝ)^4)^r*(3/4)^(25*r):=mul_le_mul ((pow_le_pow_left₀ (by positivity) bin 2).trans h2)
     (pow_le_pow_left₀ (by positivity) q _) (by positivity) (by positivity)
   _=((4:ℝ)^4*(3/4)^25)^r:=by rw [pow_mul (3/4:ℝ),mul_pow]
   _≤ (1/4:ℝ)^r:=pow_le_pow_left₀ (by positivity) rate _
   _≤ _:=by simpa using pow_le_pow_of_le_one (by norm_num:0≤ (1/4:ℝ)) (by norm_num) hr
end KzPermutation
end

section
namespace KzTemplate
open Finset
variable {I J:Type*} [DecidableEq I] [DecidableEq J]
noncomputable def nbr (adj:I→J→Prop) (A:Finset I) (B:Finset J):Finset J:=by
 classical exact B.filter (fun y => ∃ x∈A,adj x y)
omit [DecidableEq I] [DecidableEq J] in
theorem mem_nbr {adj:I→J→Prop} {A:Finset I} {B:Finset J} {y:J} :
   y∈nbr adj A B ↔ y∈B∧∃ x∈A,adj x y:=by classical exact mem_filter
omit [DecidableEq I] [DecidableEq J] in
theorem nbr_mono {adj:I→J→Prop} {A A':Finset I} {B B':Finset J}
   (ha:A ⊆ A') (hb:B ⊆ B'):nbr adj A B ⊆ nbr adj A' B':=by
 intro y hy
 obtain ⟨yb,x,hx,e⟩:=mem_nbr.mp hy
 exact mem_nbr.mpr ⟨hb yb,x,ha hx,e⟩
theorem matching_of_expansion (adj:I→J→Prop) (X:Finset I) (Y:Finset J)
   (balance:X.card=Y.card) (r:ℕ)
   (left:∀ A ⊆ X,A.card≤ r→A.card≤ (nbr adj A Y).card)
   (right:∀ B ⊆ Y,B.card≤ r→B.card≤ (nbr (fun y x => adj x y) B X).card)
   (meet:∀ A ⊆ X,∀ B ⊆ Y,r < A.card→ r < B.card→∃ x∈A,∃ y∈B,adj x y) :
   ∃ f:X ↪ J,(∀ x:X,adj x.val (f x))∧univ.image f=Y:=by
 classical
 have expansion (A:Finset I) (hA:A ⊆ X):A.card≤ (nbr adj A Y).card:=by
   by_cases h:A.card≤ r
   · exact left A hA h
   let B:=Y \ nbr adj A Y
   have free {x y} (hx:x∈A) (hy:y∈B):¬ adj x y:=fun e =>
     (mem_sdiff.mp hy).2 (mem_nbr.mpr ⟨(mem_sdiff.mp hy).1,x,hx,e⟩)
   have small:B.card≤ r:=by
     by_contra! big
     obtain ⟨x,hx,y,hy,e⟩:=meet A hA B sdiff_subset (by omega) big
     exact free hx hy e
   have sub:nbr (fun y x => adj x y) B X ⊆ X \ A:=by
     intro x hx
     obtain ⟨xX,y,hy,e⟩:=mem_nbr.mp hx
     exact mem_sdiff.mpr ⟨xX,fun ha => free ha hy e⟩
   have bound:=(right B sdiff_subset small).trans (card_le_card sub)
   have size:=card_sdiff_add_card_eq_card (s:=nbr adj A Y) (t:=Y) (fun y hy => (mem_nbr.mp hy).1)
   have size':=card_sdiff_add_card_eq_card hA
   change B.card+_=_ at size
   omega
 let opt (x:X):=nbr adj {x.val} Y
 obtain ⟨f,hf,ok⟩:=(all_card_le_biUnion_card_iff_existsInjective' opt).mp (by
   intro A
   let A':=A.image Subtype.val
   have sub:A' ⊆ X:=by intro x hx; obtain ⟨a,_,rfl⟩:=mem_image.mp hx; exact a.property
   have same:A.biUnion opt=nbr adj A' Y:=by
     ext y
     constructor
     · intro hy; obtain ⟨a,ha,hy⟩:=mem_biUnion.mp hy
       obtain ⟨yY,x,hx,e⟩:=mem_nbr.mp hy
       exact mem_nbr.mpr ⟨yY,x,(mem_singleton.mp hx).symm ▸ mem_image_of_mem _ ha,e⟩
     · intro hy; obtain ⟨yY,x,hx,e⟩:=mem_nbr.mp hy
       obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
       exact mem_biUnion.mpr ⟨a,ha,mem_nbr.mpr ⟨yY,_,mem_singleton_self _,e⟩⟩
   rw [same]
   simpa [A',card_image_of_injective _ Subtype.val_injective] using expansion A' sub)
 refine ⟨⟨f,hf⟩,?_,?_⟩
 · intro x
   obtain ⟨_,z,hz,e⟩:=mem_nbr.mp (ok x)
   exact mem_singleton.mp hz ▸ e
 · apply eq_of_subset_of_card_le
   · intro y hy; obtain ⟨x,_,rfl⟩:=mem_image.mp hy; exact (mem_nbr.mp (ok x)).1
   · simp [card_image_of_injective _ hf,balance]
private theorem half_part {A P Q:Finset I} (cover:A ⊆ P ∪ Q) :
   ∃ B ⊆ A,(B ⊆ P ∨ B ⊆ Q)∧B.card=(A.card+1)/2:=by
 have sub:A ⊆ (A ∩ P) ∪ (A ∩ Q):=by
   intro x hx
   rcases mem_union.mp (cover hx) with hp|hq
   exacts [mem_union_left _ (mem_inter.mpr ⟨hx,hp⟩),mem_union_right _ (mem_inter.mpr ⟨hx,hq⟩)]
 have size:=(card_le_card sub).trans (card_union_le _ _)
 by_cases h:(A.card+1)/2≤ (A ∩ P).card
 · obtain ⟨B,hB,e⟩:=exists_subset_card_eq h
   exact ⟨B,hB.trans inter_subset_left,Or.inl (hB.trans inter_subset_right),e⟩
 · obtain ⟨B,hB,e⟩:=exists_subset_card_eq (show (A.card+1)/2≤ (A ∩ Q).card by omega)
   exact ⟨B,hB.trans inter_subset_left,Or.inr (hB.trans inter_subset_right),e⟩
def Patch (adj:I→J→Prop) (P:Finset I) (Q:Finset J) (r:ℕ):Prop :=
 (∀ A ⊆ P,A.card≤ r→2*A.card≤ (nbr adj A Q).card) ∧
 (∀ B ⊆ Q,B.card≤ r→2*B.card≤ (nbr (fun y x => adj x y) B P).card) ∧
 (∀ A ⊆ P,∀ B ⊆ Q,r < A.card→ r < B.card→∃ x∈A,∃ y∈B,adj x y)
theorem robust_template (adj:I→J→Prop) (P Q:Finset I) (Y Z:Finset J) (r:ℕ)
   (patch:∀ P'∈({P,Q}:Finset (Finset I)),∀ Y'∈({Y,Z}:Finset (Finset J)),Patch adj P' Y' r)
   (Z':Finset J) (selected:Z' ⊆ Z) (balance:(P ∪ Q).card=(Y ∪ Z').card) :
   ∃ f:(P ∪ Q:Finset I) ↪ J,(∀ x:(P ∪ Q:Finset I),adj x.val (f x))∧univ.image f=Y ∪ Z':=by
 classical
 apply matching_of_expansion adj _ _ balance (2*r)
 · intro A hA small
   obtain ⟨A',sub,side,size⟩:=half_part hA
   have solve (P') (hp:P'∈({P,Q}:Finset (Finset I))) (hs:A' ⊆ P') :
       A.card≤ (nbr adj A (Y ∪ Z')).card:=by
     have b:=(patch P' hp Y (by simp)).1 A' hs (by omega)
     have e:=card_le_card (nbr_mono (adj:=adj) sub (subset_union_left (s₂:=Z') (s₁:=Y)))
     omega
   rcases side with h|h
   exacts [solve _ (by simp) h,solve _ (by simp) h]
 · intro B hb small
   obtain ⟨B',sub,side,size⟩:=half_part hb
   have solve (Y') (hy:Y'∈({Y,Z}:Finset (Finset J))) (hs:B' ⊆ Y') :
       B.card≤ (nbr (fun y x => adj x y) B (P ∪ Q)).card:=by
     have b:=(patch P (by simp) Y' hy).2.1 B' hs (by omega)
     have e:=card_le_card (nbr_mono (adj:=fun y x => adj x y) sub (subset_union_left (s₂:=Q) (s₁:=P)))
     omega
   rcases side with h|h
   exacts [solve _ (by simp) h,solve _ (by simp) (h.trans selected)]
 · intro A ha B hb bigA bigB
   obtain ⟨A',aA,ap,sizeA⟩:=half_part ha
   obtain ⟨B',bB,by',sizeB⟩:=half_part hb
   have solve (P') (hp:P'∈({P,Q}:Finset (Finset I))) (Y') (hy:Y'∈({Y,Z}:Finset (Finset J)))
       (ha':A' ⊆ P') (hb':B' ⊆ Y'):∃ x∈A,∃ y∈B,adj x y:=by
     obtain ⟨x,hx,y,hy,e⟩:=(patch _ hp _ hy).2.2 A' ha' B' hb' (by omega) (by omega)
     exact ⟨x,aA hx,y,bB hy,e⟩
   rcases ap with a|a <;> rcases by' with b|b
   · exact solve P (by simp) Y (by simp) a b
   · exact solve P (by simp) Z (by simp) a (b.trans selected)
   · exact solve Q (by simp) Y (by simp) a b
   · exact solve Q (by simp) Z (by simp) a (b.trans selected)
end KzTemplate
end

section
namespace KzExpander
open Finset KzPermutation KzTemplate
variable {I:Type*} [Fintype I] [DecidableEq I]
abbrev Sample (I:Type*):=Fin 25→Equiv.Perm I
private noncomputable def prob {Ω:Type*} [Fintype Ω] (S:Finset Ω):ℝ:=(S.card:ℝ) / Fintype.card Ω
private theorem union_prob {Ω J:Type*} [DecidableEq Ω] [Fintype Ω] (s:Finset J) (E:J→Finset Ω) :
   prob (s.biUnion E)≤ ∑ j∈s,prob (E j):=by
 unfold prob
 simp_rw [div_eq_mul_inv]
 rw [← sum_mul]
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 exact_mod_cast (card_biUnion_le:(s.biUnion E).card≤ _)
private def cuts (I:Type*) [Fintype I] [DecidableEq I] (t b:ℕ) (dest:Finset I→Finset I) :
   Finset (Sample I) :=
 (((univ:Finset I).powersetCard t) ×ˢ (univ.powersetCard b)).biUnion
   (fun e => independentInside 25 e.1 (dest e.2))
private theorem cut_bound {n:ℕ} (hn:Fintype.card I=n) (npos:0 < n) (t b d:ℕ)
   (dest:Finset I→Finset I) (size:∀ B:Finset I,B.card=b→(dest B).card=d) :
   prob (cuts I t b dest)≤ (n.choose t:ℝ)*n.choose b*((d:ℝ)/n)^(25*t):=by
 apply (union_prob _ _).trans
 calc
   _≤ ∑ _e∈((univ:Finset I).powersetCard t ×ˢ (univ:Finset I).powersetCard b),((d:ℝ)/n)^(25*t):=by
     apply sum_le_sum
     intro e he
     obtain ⟨ha,hb⟩:=mem_product.mp he
     have h1:=(mem_powersetCard.mp ha).2
     have h2:=size e.2 (mem_powersetCard.mp hb).2
     simpa [h1,h2,prob] using independent_bound hn npos 25 e.1 (dest e.2)
   _=_:=by simp [hn]
private def small (I:Type*) [Fintype I] [DecidableEq I] (n:ℕ) :=
 (Ico 1 (n/4+1)).biUnion (fun t => cuts I t (2*t) id)
private def large (I:Type*) [Fintype I] [DecidableEq I] (n:ℕ) :=
 cuts I (n/4+1) (n/4+1) (fun B => Bᶜ)
private theorem small_prob {n:ℕ} (hn:Fintype.card I=n) (npos:0 < n) :
   prob (small I n)≤ 1/99:=by
 apply (union_prob _ _).trans
 calc
   _≤ ∑ t∈Ico 1 (n/4+1),(1/100:ℝ)^t:=by
     apply sum_le_sum
     intro t ht
     obtain ⟨lo,hi⟩:=mem_Ico.mp ht
     exact (cut_bound hn npos t (2*t) (2*t) id (fun _ h => h)).trans (small_cut_bound (by omega) (by omega))
   _≤ _:=by
     have h:=geom_sum_Ico_le_of_lt_one (K:=ℝ) (x:=1/100) (m:=1) (n:=n/4+1) (by norm_num) (by norm_num)
     norm_num at h ⊢
     exact h
private theorem large_prob {n:ℕ} (hn:Fintype.card I=n) (npos:0 < n) :
   prob (large I n)≤ 1/4:=by
 have h:=cut_bound hn npos (n/4+1) (n/4+1) (n-(n/4+1)) (fun B => Bᶜ)
   (fun B hB => by simp [card_compl,hB,hn])
 simpa [large,← pow_two] using h.trans (by simpa [pow_two] using large_cut_bound npos)
def adj (σ:Sample I) (x y:I):Prop:=∃ j,σ j x=y
private def rev (σ:Sample I):Sample I:=fun j => (σ j).symm
omit [Fintype I] [DecidableEq I] in
private theorem inv_inv (σ:Sample I):rev (rev σ)=σ:=rfl
private theorem mem_cuts {t b:ℕ} {dest:Finset I→Finset I} {A B:Finset I} {σ:Sample I}
   (ha:A.card=t) (hb:B.card=b) (inside:∀ j,∀ x∈A,σ j x∈dest B) :
   σ∈cuts I t b dest:=by
 refine mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,
   mem_powersetCard.mpr ⟨subset_univ _,hb⟩⟩,?_⟩
 apply Fintype.mem_piFinset.mpr
 intro j
 apply mem_filter.mpr
 refine ⟨mem_univ _,?_⟩
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
 exact inside _ _ hx
private theorem expands {n:ℕ} (hn:Fintype.card I=n) {σ:Sample I} (good:σ ∉ small I n)
   (A:Finset I) (hs:A.card≤ n/4):2*A.card≤ (nbr (adj σ) A univ).card:=by
 by_contra! fail
 let N:=nbr (adj σ) A univ
 obtain ⟨B,nb,_,bc⟩:=exists_subsuperset_card_eq (subset_univ N) fail.le
   (show 2*A.card≤ (univ:Finset I).card by simp [hn]; omega)
 apply good
 refine mem_biUnion.mpr ⟨A.card,mem_Ico.mpr ⟨by omega,by omega⟩,mem_cuts rfl bc ?_⟩
 intro j x hx
 exact nb (mem_nbr.mpr ⟨mem_univ _,x,hx,j,rfl⟩)
private theorem joined {n:ℕ} {σ:Sample I} (good:σ ∉ large I n)
   (A B:Finset I) (ha:n/4 < A.card) (hb:n/4 < B.card) :
   ∃ x∈A,∃ y∈B,adj σ x y:=by
 by_contra! empty
 obtain ⟨U,ua,hu⟩:=exists_subset_card_eq ha
 obtain ⟨W,wb,hw⟩:=exists_subset_card_eq hb
 apply good
 apply mem_cuts hu hw
 intro j x hx
 exact mem_compl.mpr (fun he => empty x (ua hx) _ (wb he) ⟨j,rfl⟩)
theorem exists_patch [Nonempty I] :
   ∃ σ:Sample I,Patch (adj σ) univ univ (Fintype.card I/4):=by
 classical
 let n:=Fintype.card I
 let S:=small I n
 let R:=S.image rev
 let L:=large I n
 let bad:=(S ∪ R) ∪ L
 have npos:0 < n:=Fintype.card_pos
 have hS:prob S≤ 1/99:=small_prob rfl npos
 have hL:prob L≤ 1/4:=large_prob rfl npos
 have hR:R.card=S.card:=card_image_of_injective _ (Function.LeftInverse.injective inv_inv)
 have h1:=card_union_le S R
 have h2:=card_union_le (S ∪ R) L
 have hbad:(bad.card:ℝ)≤ S.card+(R.card:ℝ)+L.card:=by
   exact_mod_cast (show bad.card≤ S.card+R.card+L.card by dsimp [bad]; omega)
 have Ωpos:0 < (Fintype.card (Sample I):ℝ):=by exact_mod_cast Fintype.card_pos
 have hbad':prob bad < 1:=by
   unfold prob at *
   rw [div_lt_one Ωpos]
   rw [div_le_iff₀ Ωpos] at hS hL
   rw [hR] at hbad
   linarith
 obtain ⟨σ,_,ok⟩:∃ σ∈(univ:Finset (Sample I)),σ ∉ bad:=by
   by_contra! full
   have all:=card_le_card full
   have h:=(div_lt_one Ωpos).mp hbad'
   exact (not_lt_of_ge (by exact_mod_cast (by simpa using all:Fintype.card (Sample I)≤ bad.card))) h
 have sgood:σ ∉ S:=fun h => ok (mem_union_left _ (mem_union_left _ h))
 have rgood:rev σ ∉ S:=fun h => ok (mem_union_left _ (mem_union_right _ (inv_inv σ ▸ mem_image_of_mem rev h)))
 have lgood:σ ∉ L:=fun h => ok (mem_union_right _ h)
 refine ⟨σ,fun A _ => expands rfl sgood A,?_,fun A _ B _ => joined lgood A B⟩
 intro B _ hs
 have eq:(fun y x => adj σ x y)=adj (rev σ):=by
   funext y x
   apply propext
   constructor
   · rintro ⟨j,h⟩
     exact ⟨j,(σ j).symm_apply_eq.mpr h.symm⟩
   · rintro ⟨j,h⟩
     exact ⟨j,((σ j).symm_apply_eq.mp h).symm⟩
 rw [eq]
 exact expands rfl rgood B hs
end KzExpander
end

section
namespace KzRobustGraph
open Finset KzExpander KzTemplate
private theorem pull {I V:Type*} [Fintype I] [DecidableEq V] (f:I ↪ V) (A:Finset V)
   (sub:A ⊆ univ.map f):∃ T:Finset I,T.map f=A:=by
 classical
 refine ⟨univ.filter (fun i => f i∈A),?_⟩
 ext v
 constructor
 · intro h; obtain ⟨i,hi,rfl⟩:=mem_map.mp h; exact (mem_filter.mp hi).2
 · intro h; obtain ⟨i,_,rfl⟩:=mem_map.mp (sub h); exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
private theorem lift_nbr {I J X Y:Type*} [Fintype J] [DecidableEq X] [DecidableEq Y]
   (f:I ↪ X) (g:J ↪ Y) (a:I→J→Prop) (E:X→Y→Prop)
   (edge:∀ i j,a i j→E (f i) (g j)) (S:Finset I) :
   (nbr a S univ).map g ⊆ nbr E (S.map f) (univ.map g):=by
 intro y hy
 obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
 obtain ⟨_,i,hi,e⟩:=mem_nbr.mp hj
 exact mem_nbr.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,_,mem_map.mpr ⟨i,hi,rfl⟩,edge i j e⟩
private theorem lift_patch {I J X Y:Type*} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y]
   (f:I ↪ X) (g:J ↪ Y) (a:I→J→Prop) (E:X→Y→Prop)
   (edge:∀ i j,a i j→E (f i) (g j)) {r:ℕ} (h:Patch a univ univ r) :
   Patch E (univ.map f) (univ.map g) r:=by
 refine ⟨?_,?_,?_⟩
 · intro A sub size
   obtain ⟨S,rfl⟩:=pull f A sub
   simp only [card_map] at size ⊢
   exact (h.1 S (subset_univ _) size).trans (by simpa using card_le_card (lift_nbr f g a E edge S))
 · intro B sub size
   obtain ⟨S,rfl⟩:=pull g B sub
   simp only [card_map] at size ⊢
   have sub:=lift_nbr g f (fun j i => a i j) (fun y x => E x y) (fun j i => edge i j) S
   exact (h.2.1 S (subset_univ _) size).trans (by simpa using card_le_card sub)
 · intro A ha B hb sa sb
   obtain ⟨S,rfl⟩:=pull f A ha
   obtain ⟨T,rfl⟩:=pull g B hb
   obtain ⟨i,hi,j,hj,e⟩:=h.2.2 S (subset_univ _) T (subset_univ _) (by simpa using sa) (by simpa using sb)
   exact ⟨_,mem_map.mpr ⟨_,hi,rfl⟩,_,mem_map.mpr ⟨_,hj,rfl⟩,edge _ _ e⟩
abbrev Base (h:ℕ):=Fin 2 × Fin h
abbrev Left (h:ℕ):=Fin 3 × Fin h
abbrev Right (h:ℕ):=Bool × Base h
private def source {h:ℕ} (q:Bool):Base h ↪ Left h :=
 if q then ⟨fun i => (i.1.succ,i.2),fun _ _ e => Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst e)) (congrArg (fun v:Left h => v.2) e)⟩
 else ⟨fun i => (i.1.castSucc,i.2),fun _ _ e => Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst e)) (congrArg (fun v:Left h => v.2) e)⟩
def target {h:ℕ} (q:Bool):Base h ↪ Right h :=
 ⟨fun i => (q,i),fun _ _ e => congrArg Prod.snd e⟩
private def graph {h:ℕ} (σ:Sample (Base h)) (x:Left h) (y:Right h):Prop :=
 ∃ q:Bool,∃ i,source q i=x∧adj σ i y.2
private theorem degrees {h:ℕ} (σ:Sample (Base h)) :
   (∀ x,(nbr (graph σ) {x} univ).card≤ 100) ∧
   (∀ y,(nbr (fun y x => graph σ x y) {y} univ).card≤ 50):=by
 constructor
 · intro x
   let images:=(univ:Finset (Bool × Fin 25 × Fin 2)).image (fun u => (u.1,σ u.2.1 (u.2.2,x.2)))
   have sub:nbr (graph σ) {x} univ ⊆ images:=by
     rintro ⟨b,v⟩ hy
     obtain ⟨_,z,hz,q,⟨i,w⟩,eq,j,ej⟩:=mem_nbr.mp hy
     have xz:=mem_singleton.mp hz
     have wv:w=x.2:=by cases q <;> exact congrArg Prod.snd (eq.trans xz)
     exact mem_image.mpr ⟨(b,j,i),mem_univ _,by dsimp; rw [← wv,ej]⟩
   exact (card_le_card sub).trans (card_image_le.trans (by decide))
 · intro y
   let images:=(univ:Finset (Bool × Fin 25)).image (fun u => source u.1 ((σ u.2).symm y.2))
   have sub:nbr (fun y x => graph σ x y) {y} univ ⊆ images:=by
     intro x hx
     obtain ⟨_,z,hz,q,i,eq,j,ej⟩:=mem_nbr.mp hx
     have zy:=mem_singleton.mp hz
     have inv:(σ j).symm y.2=i:=(σ j).symm_apply_eq.mpr ((congrArg Prod.snd zy).symm.trans ej.symm)
     exact mem_image.mpr ⟨(q,j),mem_univ _,by dsimp; rw [inv,eq]⟩
   exact (card_le_card sub).trans (card_image_le.trans (by decide))
theorem exists_robust_graph (h:ℕ) (pos:0 < h) :
   ∃ E:Left h→Right h→Prop,
     (∀ x,(nbr E {x} univ).card≤ 100)∧(∀ y,(nbr (fun y x => E x y) {y} univ).card≤ 50) ∧
     ∀ Z' ⊆ (univ.map (target true):Finset (Right h)),Z'.card=h →
       ∃ f:Left h ↪ Right h,(∀ x,E x (f x))∧univ.image f=univ.map (target false) ∪ Z':=by
 classical
 let _:Nonempty (Fin h):=⟨⟨0,pos⟩⟩
 obtain ⟨σ,patch⟩:=exists_patch (I:=Base h)
 refine ⟨graph σ,(degrees σ).1,(degrees σ).2,?_⟩
 let P:=(univ:Finset (Base h)).map (source false)
 let Q:=(univ:Finset (Base h)).map (source true)
 let Y:=(univ:Finset (Base h)).map (target false)
 let Z:=(univ:Finset (Base h)).map (target true)
 have cover:P ∪ Q=univ:=by
   apply eq_univ_of_forall
   rintro ⟨i,w⟩
   fin_cases i
   · exact mem_union_left _ (mem_map.mpr ⟨(0,w),mem_univ _,rfl⟩)
   · exact mem_union_left _ (mem_map.mpr ⟨(1,w),mem_univ _,rfl⟩)
   · exact mem_union_right _ (mem_map.mpr ⟨(1,w),mem_univ _,rfl⟩)
 have shapes (b d:Bool):Patch (graph σ) (univ.map (source b)) (univ.map (target d)) _ :=
   lift_patch _ _ _ _ (fun i _ hi => ⟨b,i,rfl,hi⟩) patch
 intro Z' hZ size
 have dis:Disjoint Y Z:=by
   apply disjoint_left.mpr
   intro v hY hZ
   obtain ⟨a,_,eq⟩:=mem_map.mp hY
   obtain ⟨b,_,eq'⟩:=mem_map.mp hZ
   exact Bool.false_ne_true (congrArg Prod.fst (eq.trans eq'.symm))
 have bal:(P ∪ Q).card=(Y ∪ Z').card:=by
   rw [cover,card_union_of_disjoint (dis.mono_right hZ),size]
   simp [Y,Left,Base,Nat.mul_comm]; omega
 obtain ⟨f,ef,image⟩:=robust_template (graph σ) P Q Y Z _ (by
   intro A hA B hB
   rcases mem_insert.mp hA with rfl|ap <;> rcases mem_insert.mp hB with rfl|bp
   · exact shapes false false
   · rw [mem_singleton.mp bp]; exact shapes false true
   · rw [mem_singleton.mp ap]; exact shapes true false
   · rw [mem_singleton.mp ap,mem_singleton.mp bp]; exact shapes true true) Z' hZ bal
 let iso:Left h ≃ (P ∪ Q:Finset (Left h)) :=
   ⟨fun x => ⟨x,cover ▸ mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
 refine ⟨iso.toEmbedding.trans f,fun x => ef (iso x),?_⟩
 rw [← image]
 ext y
 simp only [mem_image,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
 constructor
 · rintro ⟨x,hx⟩; exact ⟨_,hx⟩
 · rintro ⟨x,hx⟩; exact ⟨iso.symm x,by simpa using hx⟩
end KzRobustGraph
end

section
namespace KzDistributive
open Finset KzRandomSwitcher
variable {V K:Type*} [DecidableEq V] [DecidableEq K]
structure Covers (colour:V→V→K) (M:Finset (V × V)) (S T:Finset V) (C:Finset K):Prop where
 sources:M.image Prod.fst=S
 targets:M.image Prod.snd ⊆ T
 colours:M.image (fun e => colour e.1 e.2)=C
 source_inj:Set.InjOn Prod.fst (M:Set (V × V))
 target_inj:Set.InjOn Prod.snd (M:Set (V × V))
 colour_inj:Set.InjOn (fun e:V × V => colour e.1 e.2) (M:Set (V × V))
end KzDistributive
end

section
namespace KzCoupling
open Finset KzReservoir KzRandomSwitcher
variable {A:Type*} [Fintype A]
noncomputable def weight (p:A→ℝ) (w:A→Bool):ℝ :=
 ∏ i,if w i then p i else 1-p i
noncomputable def mass [DecidableEq A] (p:A→ℝ) (bad:(A→Bool)→Prop):ℝ:=by
 classical exact ∑ w,if bad w then weight p w else 0
theorem weight_nonneg (p:A→ℝ) (hp:∀ i,0≤ p i) (hp':∀ i,p i≤ 1) (w) :
   0≤ weight p w:=by
 apply prod_nonneg
 intro i _; split <;> linarith [hp i,hp' i]
theorem decreasing_mass [DecidableEq A] (a b:A→ℝ)
   (ha:∀ i,0≤ a i) (hab:∀ i,a i≤ b i) (hb:∀ i,b i≤ 1)
   (bad:(A→Bool)→Prop)
   (decr:∀ u v,bitSet u ⊆ bitSet v→bad v→bad u):mass b bad≤ mass a bad:=by
 classical
 let F (i:A) (x y:Bool):ℝ:=if x then (if y then a i else 0) else (if y then b i-a i else 1-b i)
 let joint (u v:A→Bool):=∏ i,F i (u i) (v i)
 have pos (u v):0≤ joint u v:=by
   apply prod_nonneg
   intro i _
   cases h:u i <;> cases h':v i <;> simp [F,ha,hab,hb,sub_nonneg]
 have left (u:A→Bool):(∑ v,joint u v)=weight a u:=by
   dsimp only [joint,weight]
   rw [← Fintype.prod_sum]
   apply prod_congr rfl
   intro i _
   cases e:u i <;> simp [F]
 have right (v:A→Bool):(∑ u,joint u v)=weight b v:=by
   dsimp only [joint,weight]
   rw [← Fintype.prod_sum (fun i x => F i x (v i))]
   apply prod_congr rfl
   intro i _
   cases e:v i <;> simp [F]
 have zero (u v) (h:¬ bitSet u ⊆ bitSet v):joint u v=0:=by
   obtain ⟨i,hi,hn⟩:=not_subset.mp h
   have h1:=(mem_filter.mp hi).2
   have h2:v i=false:=by simpa [bitSet] using hn
   exact prod_eq_zero (mem_univ i) (by simp [F,h1,h2])
 calc
   mass b bad=∑ v,∑ u,if bad v then joint u v else 0:=by
     unfold mass
     apply sum_congr rfl; intro v _
     by_cases e:bad v <;> simp [e,right]
   _=∑ u,∑ v,if bad v then joint u v else 0:=sum_comm
   _≤ ∑ u,∑ v,if bad u then joint u v else 0:=by
     apply sum_le_sum; intro u _
     apply sum_le_sum; intro v _
     by_cases hv:bad v <;> by_cases hu:bad u <;> simp [hv,hu,pos]
     have eq:=zero u v (fun sub => hu (decr u v sub hv))
     simp [eq]
   _=mass a bad:=by
     unfold mass
     apply sum_congr rfl; intro u _
     by_cases e:bad u <;> simp [e,left]
variable {K V:Type*} [Fintype K] [Fintype V]
def rates (η μ:ℝ):K ⊕ V→ℝ:=Sum.elim (fun _ => η) (fun _ => μ)
def rainbowPool (w:K ⊕ V→Bool):Finset K:=univ.filter (fun d => w (Sum.inl d))
theorem palette_pgf [DecidableEq K] [DecidableEq V] (η μ z:ℝ) :
   (∑ w:K ⊕ V→Bool,weight (rates η μ) w*z^(rainbowPool w).card) =
     (1+(z-1)*η)^(Fintype.card K):=by
 classical
 let F (a:K ⊕ V) (b:Bool):ℝ:=Sum.elim (fun _:K => if b then η*z else 1-η)
   (fun _:V => if b then μ else 1-μ) a
 have factor (w:K ⊕ V→Bool):weight (rates η μ) w*z^(rainbowPool w).card=∏ i,F i (w i):=by
   have zpow:z^(rainbowPool w).card=∏ i:K,if w (Sum.inl i) then z else 1:=by
     rw [prod_ite]; simp [rainbowPool]
   rw [zpow,weight,Fintype.prod_sum_type,Fintype.prod_sum_type]
   simp only [rates,Sum.elim_inl,Sum.elim_inr,F]
   rw [mul_right_comm,← prod_mul_distrib]
   congr 1
   apply prod_congr rfl
   intro i _
   cases e:w (Sum.inl i) <;> simp
 simp_rw [factor]
 rw [← Fintype.prod_sum,Fintype.prod_sum_type]
 have left (d:K):(∑ b:Bool,F (Sum.inl d) b)=1+(z-1)*η:=by simp [F]; ring
 have right (v:V):(∑ b:Bool,F (Sum.inr v) b)=1:=by simp [F]
 simp_rw [left,right]
 simp
private theorem mgf_tail [DecidableEq A] (p:A→ℝ) (hp:∀ i,0≤ p i) (hp':∀ i,p i≤ 1)
   (bad:(A→Bool)→Prop) (X:(A→Bool)→ℝ) (u:ℝ) (hu:∀ w,bad w→u≤ X w) :
   mass p bad*Real.exp u≤ ∑ w,weight p w*Real.exp (X w):=by
 classical
 unfold mass
 rw [sum_mul]
 apply sum_le_sum
 intro w _
 by_cases e:bad w
 · rw [if_pos e]
   exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu w e)) (weight_nonneg p hp hp' w)
 · rw [if_neg e,zero_mul]
   exact mul_nonneg (weight_nonneg p hp hp' w) (Real.exp_pos _).le
theorem size_tails [DecidableEq K] [DecidableEq V] (η μ:ℝ) (hη:0≤ η) (hμ:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1) :
   let n:ℝ:=Fintype.card K
   mass (rates (K:=K) (V:=V) η μ) (fun w => ((rainbowPool w).card:ℝ) < η*n/4)≤ Real.exp (-η*n/4) ∧
   mass (rates (K:=K) (V:=V) η μ) (fun w => 2*η*n < ((rainbowPool w).card:ℝ))≤ Real.exp (-η*n/4):=by
 classical
 intro n
 have lo (a:K ⊕ V):0≤ rates η μ a:=by cases a <;> assumption
 have hi (a:K ⊕ V):rates η μ a≤ 1:=by cases a <;> assumption
 have pgf (s:ℝ):(∑ w:K ⊕ V→Bool,weight (rates η μ) w*Real.exp ((rainbowPool w).card*s)) ≤
     Real.exp (n*((Real.exp s-1)*η)):=by
   simp_rw [Real.exp_nat_mul]
   rw [palette_pgf]
   have nn:0≤ 1+(Real.exp s-1)*η:=by nlinarith [mul_nonneg (Real.exp_pos s).le hη]
   change _≤ Real.exp ((Fintype.card K:ℝ)*_)
   rw [Real.exp_nat_mul]
   exact pow_le_pow_left₀ nn (by linarith [Real.add_one_le_exp ((Real.exp s-1)*η)]) _
 have npos:0≤ n:=Nat.cast_nonneg _
 have handle (s u:ℝ) (bad:(K ⊕ V→Bool)→Prop)
     (event:∀ w,bad w→u≤ (rainbowPool w).card*s)
     (rate:n*((Real.exp s-1)*η)-u≤ -η*n/4) :
     mass (rates η μ) bad≤ Real.exp (-η*n/4):=by
   have h:=(mgf_tail _ lo hi bad _ u event).trans (pgf s)
   apply le_trans ((le_div_iff₀ (Real.exp_pos u)).mpr h)
   rw [← Real.exp_sub]
   exact Real.exp_le_exp.mpr rate
 constructor
 · apply handle (-1) (-η*n/4) _ (fun _ h => by linarith)
   have e:Real.exp (-1)≤ 1/2:=by
     rw [Real.exp_neg]
     rw [inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
     linarith [Real.exp_one_gt_two]
   nlinarith [mul_le_mul_of_nonneg_right e (mul_nonneg hη npos)]
 · apply handle 1 (2*η*n) _ (fun _ h => by linarith)
   have e:Real.exp 1≤ 11/4:=by linarith [Real.exp_one_lt_d9]
   nlinarith [mul_le_mul_of_nonneg_right e (mul_nonneg hη npos)]
end KzCoupling
end

section
namespace KzDegrees
open Finset KzReservoir KzCoupling KzRandomSwitcher
variable {A K V:Type*} [Fintype A] [Fintype K] [Fintype V] [DecidableEq A] [DecidableEq K] [DecidableEq V]
theorem cylinder (p:A→ℝ) (s:Finset A) :
   (∑ w:A→Bool,if s ⊆ bitSet w then weight p w else 0)=∏ i∈s,p i:=by
 classical
 let fac (i:A) (b:Bool):ℝ:=if b then p i else if i∈s then 0 else 1-p i
 have term (w):(if s ⊆ bitSet w then weight p w else 0)=∏ i,fac i (w i):=by
   by_cases h:s ⊆ bitSet w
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
end KzDegrees
end

section
namespace KzShiftEnergy
open Finset KzCoupling KzReservoir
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
end KzShiftEnergy
end

section
namespace KzCyclicPrescribed
open Finset KzLeaf KzReservoir KzRandomSwitcher KzCoupling KzDistributive KzShiftEnergy
abbrev Host (n:ℕ):=Fin (2*n+1)
end KzCyclicPrescribed
end

section
namespace KzFinishingLaw
open Finset KzReservoir KzCoupling KzDistributive KzRandomSwitcher
open  KzCyclicPrescribed KzDegrees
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
theorem prob_mono (ρ:Ω→ℝ) (pos:∀ ω,0≤ ρ ω) {E F:Ω→Prop}
   (sub:∀ ω,E ω→F ω):prob ρ E≤ prob ρ F:=by
 classical
 unfold prob
 apply sum_le_sum
 intro ω _
 by_cases e:E ω
 · simp [e,sub ω e]
 · by_cases f:F ω <;> simp [e,f,pos]
def middle {n:ℕ} (hn:0 < n) (V₂:Finset (Host n)) (D:Finset (Fin n)) (q b:ℕ):Prop :=
 ∀ X:Finset (Host n),Disjoint X V₂→X.card≤ q →
   ∃ (S:Finset (Host n)) (G:Finset (Fin n)) (M:Finset (Host n × Host n)),
     S ⊆ X∧G ⊆ D∧X.card≤ S.card+b∧Covers (nd n hn) M S V₂ G
end KzFinishingLaw
end

section
namespace KzBoundedDifferences
open Finset KzReservoir KzFinishingLaw
noncomputable def mean {m:ℕ} (p:ℝ) (f:(Fin m→Bool)→ℝ) :=
 ∑ w,bitMass p w*f w
def Bounded {m:ℕ} (f:(Fin m→Bool)→ℝ) (L:ℝ):Prop :=
 ∀ (i:Fin m) (w v:Fin m→Bool),(∀ j,j ≠ i→w j=v j)→|f w-f v|≤ L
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
end KzBoundedDifferences
end

section
namespace KzCorrelationTail
open Finset KzShiftEnergy KzBoundedDifferences KzReservoir KzCoupling KzFinishingLaw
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
 have zero (j) (ne:l j ≠ r j):θ j=0:=by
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
   (KzBoundedDifferences.tail p (2*M) t x p0 p1 (by positivity) t0 tt _ (lipschitz l r M load p p0 p1))
 intro w far
 have a:=abs_sub_le (score l r p w) (mean p (score l r p)) 0
 simp only [sub_zero] at a
 linarith [bias l r p p0 p1]
end KzCorrelationTail
end

section
namespace KzCyclicRegularity
open Finset KzLeaf KzReservoir KzCyclicPrescribed KzRandomSwitcher KzShiftEnergy
open KzCorrelationTail KzFinishingLaw
noncomputable def offset {n:ℕ} (hn:0 < n) (x:Host n):=nd n hn 0 x
theorem colour_fibre {n:ℕ} (hn:0 < n) (i:Fin n) :
   (univ.filter (fun x => offset hn x=i)).card≤ 3:=by
 have sub:univ.filter (fun x => offset hn x=i) ⊆ insert 0 (endpoints 0 i):=by
   intro x hx
   by_cases e:x=0
   · simp [e]
   · exact mem_insert_of_mem ((nd_eq_iff hn (fun h => e h.symm) i).mp (mem_filter.mp hx).2)
 exact (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [endpoints_card]))
private theorem opposite {n:ℕ} (hn:0 < n) {x y:Host n} (hx:x ≠ 0) (hy:y ≠ 0)
   (eq:offset hn x=offset hn y):x=y ∨ x=-y:=by
 let i:=offset hn y
 have a:x∈endpoints 0 i:=(nd_eq_iff hn hx.symm i).mp eq
 have b:y∈endpoints 0 i:=(nd_eq_iff hn hy.symm i).mp rfl
 simp only [endpoints,zero_add,zero_sub,mem_insert,mem_singleton] at a b
 rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
theorem colour_collision {n:ℕ} (hn:0 < n) (d:Host n) (ne:d ≠ 0) :
   (univ.filter (fun x => offset hn x=offset hn (x+d))).card≤ 3:=by
 let F:=univ.filter (fun x:Host n => x+x=-d)
 have one:F.card≤ 1:=by
   apply card_le_one.mpr
   intro x hx y hy
   exact midpoint_injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
 have sub:univ.filter (fun x => offset hn x=offset hn (x+d)) ⊆ insert 0 (insert (-d) F):=by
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
 ∀ d:G,d ≠ 0→|corr (fun x => centred p (w (label x))) d| < κ*Fintype.card G
theorem failure (label:G→Fin m) (size:m≤ Fintype.card G)
   (fibre:∀ i,(univ.filter (fun x => label x=i)).card≤ 3)
   (collide:∀ d:G,d ≠ 0→(univ.filter (fun x => label x=label (x+d))).card≤ 3)
   (p κ:ℝ) (p0:0≤ p) (p1:p≤ 1) (κ0:0 < κ) (κ1:κ≤ 1) :
   prob (bitMass p) (fun w => ¬Regular label p κ w) ≤
     Fintype.card G*(2*Real.exp (κ/96-κ^2*Fintype.card G/576)):=by
 classical
 let N:ℝ:=Fintype.card G
 let t:=κ/288
 let B (d:G) (w:Fin m→Bool):=d ≠ 0∧κ*N≤ |corr (fun x => centred p (w (label x))) d|
 have each (d:G):prob (bitMass p) (B d)≤ 2*Real.exp (κ/96-κ^2*N/576):=by
   by_cases ne:d=0
   · simp [ne,B,prob]; positivity
   have h:=KzCorrelationTail.tail label (fun x => label (x+d)) 6 (load label fibre d)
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
end KzCyclicRegularity
end

section
namespace KzNibbleVariance
open Finset KzReservoir KzFinishingLaw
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
   s^(X ∪ Y).card - s^X.card*s^Y.card≤ (1-s)*(X ∩ Y).card:=by
 rw [← pow_add,← card_union_add_card_inter X Y,pow_add]
 have un:=pow_le_one₀ s0 s1 (n:=(X ∪ Y).card)
 have inter:=pow_le_one₀ s0 s1 (n:=(X ∩ Y).card)
 nlinarith [loss_pow s s0 s1 (X ∩ Y).card,
   mul_nonneg (sub_nonneg.mpr un) (sub_nonneg.mpr inter)]
private theorem overlap_sum (T:Finset I) (row:I→Finset A) (X:Finset A) (L:ℕ)
   (load:∀ a∈X,(T.filter (fun i => a∈row i)).card≤ L) :
   (∑ j∈T,(X ∩ row j).card)≤ X.card*L:=by
 classical
 have eq (j):(X ∩ row j).card=∑ a∈X,if a∈row j then 1 else 0:=by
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
 (T.filter (fun i => row i ⊆ coins ω)).card
theorem moments (ρ:Ω→ℝ) (coins:Ω→Finset A) (s:ℝ) (s0:0≤ s) (s1:s≤ 1)
   (law:Cylinders univ ρ coins s) (T:Finset I) (row:I→Finset A) (L:ℕ)
   (load:∀ a,(T.filter (fun i => a∈row i)).card≤ L) :
   let μ:=∑ i∈T,s^(row i).card
   (∑ ω,ρ ω*survivors T row coins ω)=μ ∧
   (∑ ω,ρ ω*((survivors T row coins ω:ℝ)-μ)^2) ≤
     (1-s)*L*(∑ i∈T,((row i).card:ℝ)):=by
 classical
 intro μ
 let Z (i:I) (ω:Ω):ℝ:=if row i ⊆ coins ω then 1 else 0
 have count (ω:Ω):(survivors T row coins ω:ℝ)=∑ i∈T,Z i ω:=by
   simp [survivors,Z]
 have norm:(∑ ω,ρ ω)=1:=by simpa using law ∅
 have mean (i:I):(∑ ω,ρ ω*Z i ω)=s^(row i).card:=by
   simpa [Z,mul_ite] using law (row i)
 have both (i j:I):(∑ ω,ρ ω*(Z i ω*Z j ω))=s^(row i ∪ row j).card:=by
   rw [← law (row i ∪ row j)]
   apply sum_congr rfl
   intro ω _
   by_cases a:row i ⊆ coins ω <;> by_cases b:row j ⊆ coins ω <;> simp [Z,Finset.union_subset_iff,a,b]
 have avg:(∑ ω,ρ ω*survivors T row coins ω)=μ:=by
   simp_rw [count,mul_sum]
   rw [sum_comm]
   simp only [mean,μ]
 refine ⟨avg,?_⟩
 have second:(∑ ω,ρ ω*(survivors T row coins ω:ℝ)^2) =
     ∑ i∈T,∑ j∈T,s^(row i ∪ row j).card:=by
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
   _≤ ∑ i∈T,∑ j∈T,(1-s)*((row i ∩ row j).card:ℝ) :=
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
   (codeg:∀ u v,u ≠ v→(star u ∩ star v).card≤ k)
   (arity:∀ a,(univ.filter (fun v => a∈star v)).card≤ 3)
   (x:V) (T:Finset I) (coin:I ↪ A) (l r:I→V)
   (incident:∀ i∈T,coin i∈star x∧coin i∈star (l i)∧coin i∈star (r i))
   (distinct:∀ i∈T,l i ≠ r i∧l i ≠ x∧r i ≠ x)
   (z:ℝ) (z0:0≤ z) :
   let degree (ω:Ω):=(T.filter (fun i => star (l i) ∪ star (r i) ⊆ coins ω)).card
   prob ρ (fun ω => star x ⊆ coins ω ∧
       z+(1-s)*(3*k)*T.card≤ |(degree ω:ℝ)-T.card*s^(2*D)|)*z^2 ≤
     (1-s)*(3*k)*(T.card*(2*D)):=by
 classical
 intro degree
 let row (i:I):=(star (l i) ∪ star (r i)) \ star x
 have sizes (i:I) (hi:i∈T):(row i).card≤ 2*D∧2*D≤ (row i).card+3*k:=by
   have lr:=card_union_add_card_inter (star (l i)) (star (r i))
   have rem:=card_sdiff_add_card_inter (star (l i) ∪ star (r i)) (star x)
   have overlapBound:=card_union_le (star (l i) ∩ star x) (star (r i) ∩ star x)
   rw [← union_inter_distrib_right] at overlapBound
   have h:=distinct i hi
   have c₁:=codeg _ _ h.1
   have c₂:=codeg _ _ h.2.1
   have c₃:=codeg _ _ h.2.2
   simp only [regular] at lr
   dsimp [row]; omega
 let touch (v:V):=T.filter (fun i => v=l i ∨ v=r i)
 have few (v:V) (ne:v ≠ x):(touch v).card≤ k:=by
   have incl:(touch v).map coin ⊆ star x ∩ star v:=by
     intro a ha
     obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
     obtain ⟨ti,e⟩:=mem_filter.mp hi
     have inc:=incident i ti
     exact mem_inter.mpr ⟨inc.1,e.elim (fun eq => eq ▸ inc.2.1) (fun eq => eq ▸ inc.2.2)⟩
   simpa using (card_le_card incl).trans (codeg x v ne.symm)
 have load (a:A):(T.filter (fun i => a∈row i)).card≤ 3*k:=by
   let W:=univ.filter (fun v => a∈star v∧v ≠ x)
   have sw:W.card≤ 3:=(card_le_card (show W ⊆ univ.filter (fun v => a∈star v) from
     fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)).trans (arity a)
   have incl:T.filter (fun i => a∈row i) ⊆ W.biUnion touch:=by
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
 have sub (ω:Ω) (hx:star x ⊆ coins ω):degree ω=survivors T row coins ω:=by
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
end KzNibbleVariance
end

section
namespace KzNibbleRound
open Finset KzReservoir KzFinishingLaw
variable {Ω I A V:Type*} [Fintype Ω] [DecidableEq A] [DecidableEq V]
def selected (coins:Ω→Finset A) (coin:I ↪ A) (support:I→Finset A) (i:I) (ω:Ω):Prop :=
 coin i ∉ coins ω∧(support i).erase (coin i) ⊆ coins ω
theorem edge_probability (ρ:Ω→ℝ) (coins:Ω→Finset A) (s:ℝ)
   (law:Cylinders univ ρ coins s) (coin:I ↪ A) (support:I→Finset A) (i:I)
   (inc:coin i∈support i) :
   prob ρ (selected coins coin support i)=(1-s)*s^((support i).card-1):=by
 classical
 have partition (ω:Ω) :
     (if (support i).erase (coin i) ⊆ coins ω then ρ ω else 0) =
     (if selected coins coin support i ω then ρ ω else 0) +
     (if support i ⊆ coins ω then ρ ω else 0):=by
   have eq:support i ⊆ coins ω ↔ coin i∈coins ω∧(support i).erase (coin i) ⊆ coins ω:=by
     rw [← insert_subset_iff,insert_erase inc]
   by_cases a:coin i∈coins ω <;> by_cases b:(support i).erase (coin i) ⊆ coins ω <;>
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
   (inc:∀ i∈T,coin i∈xstar∧xstar ⊆ support i∧(support i).card≤ 3*D) :
   prob ρ (fun ω => ¬xstar ⊆ coins ω∧∀ i∈T,¬selected coins coin support i ω) ≤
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
     (if ¬xstar ⊆ coins ω∧∀ i∈T,¬selected coins coin support i ω then ρ ω else 0) +
     (if xstar ⊆ coins ω then ρ ω else 0) +
     (∑ i∈T,if selected coins coin support i ω then ρ ω else 0)=ρ ω:=by
   have sum:(∑ i∈T,if selected coins coin support i ω then ρ ω else 0) =
       (if (hit ω).Nonempty then ρ ω else 0):=by
     rw [sum_ite,either_none_or_one _ (one ω)]
     simp [hit]
   rw [sum]
   by_cases surv:xstar ⊆ coins ω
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
   have power:=KzNibbleVariance.loss_pow s s0 s1 ((support i).card-1)
   have degree:(((support i).card-1:ℕ):ℝ)≤ 3*D:=by exact_mod_cast (show (support i).card-1≤ 3*D by have:=(inc i ti).2.2; omega)
   linarith [mul_le_mul_of_nonneg_left degree (sub_nonneg.mpr s1)]
 have lower:=sum_le_sum (s:=T) (fun i hi => item i hi)
 simp only [sum_const,nsmul_eq_mul] at lower
 have cap:T.card≤ D:=by
   have:T.map coin ⊆ xstar:=fun a ha => by
     obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
     exact (inc i hi).1
   simpa [size] using card_le_card this
 have cmp:=mul_le_mul_of_nonneg_right (show (T.card:ℝ)≤ D by exact_mod_cast cap) (show 0≤ 3*D*(1-s)^2 by positivity)
 have missing:=KzNibbleVariance.loss_pow s s0 s1 D
 let W (ω:Ω):=¬xstar ⊆ coins ω∧∀ i∈T,¬selected coins coin support i ω
 have wsum:prob ρ W=∑ ω,if ¬xstar ⊆ coins ω∧∀ i∈T,¬selected coins coin support i ω then ρ ω else 0:=by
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
end KzNibbleRound
end

section
namespace KzNibblePadding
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
theorem codegree [DecidableEq V] [DecidableEq I] (star:V→Finset I) (D:ℕ) (u v:V) (ne:u ≠ v) :
   (pad star D u ∩ pad star D v).card=(star u ∩ star v).card:=by
 have eq:pad star D u ∩ pad star D v=(star u ∩ star v).map Function.Embedding.inl:=by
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
end KzNibblePadding
end

section
namespace KzHypergraphRound
open Finset KzReservoir KzFinishingLaw KzNibblePadding KzNibbleRound
variable {V I:Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
def incident (E:Finset I) (ends:I→Finset V) (v:V):=E.filter (fun i => v∈ends i)
abbrev Coins (E:Finset I) (ends:I→Finset V) (D:ℕ):=Coin (incident E ends) D
def live (E:Finset I) (ends:I→Finset V) (D:ℕ) (w:Coins E ends D→Bool):Finset V :=
 univ.filter (fun v => pad (incident E ends) D v ⊆ bitSet w)
noncomputable def matchingEdges (E:Finset I) (ends:I→Finset V) (D:ℕ)
   (w:Coins E ends D→Bool):Finset I:=by
 classical exact E.filter (fun i => selected bitSet Function.Embedding.inl
   (fun j => (ends j).biUnion (pad (incident E ends) D)) i w)
def residual (E:Finset I) (ends:I→Finset V) (D:ℕ) (w:Coins E ends D→Bool):Finset I :=
 E.filter (fun i => ends i ⊆ live E ends D w)
theorem one_round (E:Finset I) (ends:I→Finset V) (D k:ℕ)
   (three:∀ i∈E,(ends i).card=3) (cap:∀ v,(incident E ends v).card≤ D)
   (thin:∀ x v,x ≠ v→(incident E ends x ∩ incident E ends v).card≤ k)
   (s z:ℝ) (s0:0≤ s) (s1:s≤ 1) (z0:0≤ z) :
   (∀ w,(matchingEdges E ends D w:Set I).PairwiseDisjoint ends ∧
     Disjoint ((matchingEdges E ends D w).biUnion ends) (live E ends D w)) ∧
   ∀ x,let d:ℝ:=(incident E ends x).card
     prob (bitMass s) (fun w => x ∉ live E ends D w∧x ∉ (matchingEdges E ends D w).biUnion ends)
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
 have cod (u v:V) (ne:u ≠ v):(st u ∩ st v).card≤ k :=
   (codegree (incident E ends) D u v ne).trans_le (thin u v ne)
 have match_iff (i:I) (w:Coins E ends D→Bool) :
     i∈matchingEdges E ends D w ↔ i∈E∧selected bitSet c sup i w:=by
   simp [matchingEdges,c,sup,st]
 have alive_iff (v:V) (w:Coins E ends D→Bool):v∈live E ends D w ↔ st v ⊆ bitSet w:=by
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
       l ≠ r∧l ≠ x∧r ≠ x∧(ends i).erase x={l,r}:=by
     by_cases hi:i∈T
     · have h:=ti i hi
       have size:((ends i).erase x).card=2:=by rw [card_erase_of_mem h.2,three i h.1]
       obtain ⟨l,r,ne,eq⟩:=card_eq_two.mp size
       have out:x ∉ ({l,r}:Finset V):=eq ▸ notMem_erase x (ends i)
       exact ⟨l,r,fun _ => ⟨ne,fun e => out (e ▸ mem_insert_self _ _),
         fun e => out (e ▸ mem_insert_of_mem (mem_singleton_self _)),eq⟩⟩
     · exact ⟨x,x,fun h => (hi h).elim⟩
   choose l r split using pair
   have ends_eq (i:I) (hi:i∈T):ends i=insert x {l i,r i}:=by
     rw [← (split i hi).2.2.2,insert_erase (ti i hi).2]
   have bound:=KzNibbleVariance.residual_degree (bitMass s) (fun _ => bitMass_nonneg s0 s1 _)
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
       T.filter (fun i => st (l i) ∪ st (r i) ⊆ bitSet w):=by
     ext i
     by_cases hi:i∈T
     · have h:=ti i hi
       simp [incident,residual,hi,h.1,ends_eq i hi,insert_subset_iff,singleton_subset_iff,alive,alive_iff,union_subset_iff]
     · have ex:¬(i∈E∧x∈ends i):=fun h => hi (mem_filter.mpr h)
       simp [hi,incident,residual]; tauto
   simpa only [eq] using far
end KzHypergraphRound
end

section
namespace KzNibbleChoice
open Finset KzReservoir KzFinishingLaw KzNibblePadding KzHypergraphRound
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
   (thin:∀ x v,x ≠ v→(incident E ends x ∩ incident E ends v).card≤ k)
   (minDegree:∀ x∈X,lo≤ (incident E ends x).card)
   (s z a b t:ℝ) (s0:0≤ s) (s1:s≤ 1) (z0:0 < z) (a0:0 < a) (b0:0 < b) (t0:0 < t)
   (budget:X.card*((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2)/a +
     Fintype.card V*((1-s)*(3*k)*(D*(2*D))/z^2)/b+(1-s)*3*(X.card*D)/t^2 < 1) :
   ∃ w:Coins E ends D→Bool,
     ((X \ (live E ends D w ∪ (matchingEdges E ends D w).biUnion ends)).card:ℝ) < a ∧
     ((univ.filter (fun x => x∈live E ends D w ∧
       z+(1-s)*(3*k)*D≤ |((incident (residual E ends D w) ends x).card:ℝ) -
         (incident E ends x).card*s^(2*D)|)).card:ℝ) < b ∧
     |((X ∩ live E ends D w).card:ℝ) - X.card*s^D| < t:=by
 classical
 let ρ:=@bitMass (Coins E ends D) _ s
 have nn (w):0≤ ρ w:=bitMass_nonneg s0 s1 w
 have law:=bit_cylinders (A:=Coins E ends D) s
 have norm:∑ ω,ρ ω=1:=by simpa [ρ] using law ∅
 let W x w:=x ∉ live E ends D w∧x ∉ (matchingEdges E ends D w).biUnion ends
 let B x w:=x∈live E ends D w∧z+(1-s)*(3*k)*D ≤
   |((incident (residual E ends D w) ends x).card:ℝ) - (incident E ends x).card*s^(2*D)|
 let st:=pad (incident E ends) D
 let R w:=|((X ∩ live E ends D w).card:ℝ) - X.card*s^D|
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
 have surv (w):KzNibbleVariance.survivors X st bitSet w=(X ∩ live E ends D w).card:=by
   apply congrArg Finset.card
   ext v
   simp [live,st]
 have rs:prob ρ (fun w => t≤ R w)≤ (1-s)*3*(X.card*D)/t^2:=by
   apply (le_div_iff₀ (sq_pos_of_pos t0)).mpr
   have h:=KzNibbleVariance.deviation ρ nn bitSet s s0 s1 law X st 3 arit t t0.le
   simp_rw [surv,show ∀ v,(st v).card=D from fun v => regular _ _ _ (cap v)] at h
   simpa [R] using h
 obtain ⟨w,hw,hb,hr⟩:=pick ρ nn norm (fun w => a≤ (count X W w:ℝ))
   (fun w => b≤ (count univ B w:ℝ)) (fun w => t≤ R w) (by
     simp only [card_univ] at bs
     linarith)
 have eq:X \ (live E ends D w ∪ (matchingEdges E ends D w).biUnion ends) =
     X.filter (fun v => W v w):=by ext v; simp [W,not_or]
 refine ⟨w,?_,?_,lt_of_not_ge hr⟩
 · have cEq:(X.filter (fun v => W v w)).card=count X W w:=by
     apply congrArg Finset.card; ext v; simp
   rw [eq,cEq]; exact lt_of_not_ge hw
 · simpa [count,B] using lt_of_not_ge hb
end KzNibbleChoice
end

section
namespace KzNibbleStep
open Finset KzHypergraphRound KzNibbleChoice
variable {V I:Type*} [DecidableEq V] [DecidableEq I]
def prune (E:Finset I) (ends:I→Finset V) (B:Finset V):Finset I :=
 E.filter (fun i => Disjoint (ends i) B)
theorem prune_loss (E:Finset I) (ends:I→Finset V) (B:Finset V)
   (x:V) (k:ℕ)
   (thin:∀ v∈B,(incident E ends x ∩ incident E ends v).card≤ k) :
   (incident E ends x).card≤ (incident (prune E ends B) ends x).card+B.card*k:=by
 classical
 let T:=incident E ends x
 let T':=incident (prune E ends B) ends x
 have sub:T' ⊆ T:=by
   intro i hi
   obtain ⟨h,xm⟩:=mem_filter.mp hi
   exact mem_filter.mpr ⟨(mem_filter.mp h).1,xm⟩
 have diff:T \ T' ⊆ B.biUnion (fun v => T ∩ incident E ends v):=by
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
 fromEdges:matching ⊆ E
 nextSub:nextEdges ⊆ E
 sourceSub:nextSources ⊆ X
 pairwise:(matching:Set I).PairwiseDisjoint ends
 separate:Disjoint (matching.biUnion ends) (nextEdges.biUnion ends)
 uncovered:((X \ (matching.biUnion ends ∪ nextSources)).card:ℝ)≤ waste
 size:(nextSources.card:ℝ)≤ X.card*s^D+t
 upper:∀ v,(incident nextEdges ends v).card≤ D'
 lower:∀ v∈nextSources,lo'≤ (incident nextEdges ends v).card
theorem step [Fintype V] [Fintype I] (E:Finset I) (ends:I→Finset V) (X:Finset V)
   (D k lo D' lo':ℕ) (three:∀ i∈E,(ends i).card=3) (cap:∀ v,(incident E ends v).card≤ D)
   (thin:∀ x v,x ≠ v→(incident E ends x ∩ incident E ends v).card≤ k)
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
 let Y:=(X ∩ A) \ B
 let F':=prune F ends B
 have bs:(B.card:ℝ) < b:=bad
 have xm:M ⊆ E:=filter_subset _ _
 have fx:F ⊆ E:=filter_subset _ _
 have f'f:F' ⊆ F:=filter_subset _ _
 have yX:Y ⊆ X:=sdiff_subset.trans inter_subset_left
 have sat:F.biUnion ends ⊆ A:=by
   intro x hx
   obtain ⟨i,hi,xi⟩:=mem_biUnion.mp hx
   exact (mem_filter.mp hi).2 xi
 have chosen:=(one_round E ends D k three cap thin s z s0 s1 z0.le).1 w
 have regular (v:V) (hv:v∈A) (out:v ∉ B) :
     |((incident F ends v).card:ℝ)-(incident E ends v).card*s^(2*D)| < err:=by
   exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,hv,far⟩))
 have subset (v):incident F' ends v ⊆ incident F ends v:=filter_subset_filter _ f'f
 have coveredSub:F'.biUnion ends ⊆ F.biUnion ends:=by
   intro v hv
   obtain ⟨i,hi,vi⟩:=mem_biUnion.mp hv
   exact mem_biUnion.mpr ⟨i,f'f hi,vi⟩
 refine ⟨⟨M,F',Y,xm,f'f.trans fx,yX,chosen.1,chosen.2.mono_right (coveredSub.trans sat),?_,?_,?_,?_⟩⟩
 · have lost:X \ (M.biUnion ends ∪ Y) ⊆ (X \ (A ∪ M.biUnion ends)) ∪ B:=by
     intro x hx
     simp only [Y,mem_sdiff,mem_union,mem_inter] at hx ⊢
     tauto
   have cnt:=(card_le_card lost).trans (card_union_le _ _)
   have num:((X \ (M.biUnion ends ∪ Y)).card:ℝ)≤ (X \ (A ∪ M.biUnion ends)).card+B.card:=by exact_mod_cast cnt
   change ((X \ (A ∪ M.biUnion ends)).card:ℝ) < a at waste
   linarith
 · have h:=(abs_lt.mp sz).2
   have sub:Y ⊆ X ∩ A:=sdiff_subset
   have c:(Y.card:ℝ)≤ (X ∩ A).card:=by exact_mod_cast card_le_card sub
   change _ - _ < _ at h
   dsimp only [A] at c
   linarith
 · intro v
   by_cases mem:v∈A∧v ∉ B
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
end KzNibbleStep
end

section
namespace KzNibbleIteration
open Finset KzHypergraphRound KzNibbleStep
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
private theorem vertices_mono {P Q:Finset I} (ends:I→Finset V) (pq:P ⊆ Q) :
   P.biUnion ends ⊆ Q.biUnion ends:=by
 intro v hv
 obtain ⟨i,hi,vi⟩:=mem_biUnion.mp hv
 exact mem_biUnion.mpr ⟨i,pq hi,vi⟩
theorem iterate [Fintype V] [Fintype I] (ends:I→Finset V) (k:ℕ)
   (st:ℕ→State) (rate:ℕ→Rates) (m:ℕ)
   (valid:∀ j < m,Admissible (Fintype.card V) k (st (j+1)) (st j) (rate j))
   (E:Finset I) (X:Finset V) (three:∀ i∈E,(ends i).card=3)
   (cap:∀ v,(incident E ends v).card≤ (st m).cap)
   (thin:∀ x v,x ≠ v→(incident E ends x ∩ incident E ends v).card≤ k)
   (minDeg:∀ x∈X,(st m).low≤ (incident E ends x).card)
   (size:(X.card:ℝ)≤ (st m).sources) :
   ∃ M ⊆ E,(M:Set I).PairwiseDisjoint ends ∧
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
   refine ⟨z.matching ∪ N,union_subset z.fromEdges (nSub.trans z.nextSub),?_,?_⟩
   · intro i hi j hj ne
     rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
     · exact z.pairwise a b ne
     · exact sep a b
     · exact (sep b a).symm
     · exact nMatch a b ne
   · have incl:X \ (z.matching ∪ N).biUnion ends ⊆
         (X \ (z.matching.biUnion ends ∪ z.nextSources)) ∪ (z.nextSources \ N.biUnion ends):=by
       intro x hx
       simp only [union_biUnion,mem_sdiff,mem_union] at hx ⊢
       tauto
     have add:=(card_le_card incl).trans (card_union_le _ _)
     have total:((X \ (z.matching ∪ N).biUnion ends).card:ℝ) ≤
         (X \ (z.matching.biUnion ends ∪ z.nextSources)).card+(z.nextSources \ N.biUnion ends).card:=by exact_mod_cast add
     rw [sum_range_succ]
     have w:=z.uncovered
     dsimp [r] at w
     linarith
end KzNibbleIteration
end

section
namespace KzNibbleSchedule
open KzNibbleIteration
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
end KzNibbleSchedule
end

section
namespace KzNibbleScaling
open KzNibbleIteration KzNibbleSchedule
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
end KzNibbleScaling
end

section
namespace KzRainbowNibble
open Finset KzDistributive KzHypergraphRound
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
   (a b:Node V K) (ne:a ≠ b) :
   (incident E (ends c) a ∩ incident E (ends c) b).card≤ k:=by
 classical
 have split (u v:Node V K):incident E (ends c) u ∩ incident E (ends c) v =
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
 · have n:x ≠ x':=fun eq => ne (congrArg Sum.inl eq)
   simp [fun e:V × V => show ¬(x=e.1∧x'=e.1) from fun h => n (h.1.trans h.2.symm)]
 · simpa using xy x y'
 · simpa using left x d'
 · simpa [and_comm] using xy x' y
 · have n:y ≠ y':=fun eq => ne (eq ▸ rfl)
   simp [fun e:V × V => show ¬(y=e.2∧y'=e.2) from fun h => n (h.1.trans h.2.symm)]
 · simpa using right y d'
 · simpa [and_comm] using left x' d
 · simpa [and_comm] using right y' d
 · have n:d ≠ d':=fun eq => ne (eq ▸ rfl)
   simp [fun e:V × V => show ¬(d=c e.1 e.2∧d'=c e.1 e.2) from fun h => n (h.1.trans h.2.symm)]
end KzRainbowNibble
end

section
namespace KzRegularizedMatching
open Finset KzRandomSwitcher KzCyclicPrescribed KzDistributive KzFinishingLaw
def Regularized {n:ℕ} (hn:0 < n) (Z:Finset (Host n)) (D:Finset (Fin n))
   (p γ:ℝ) (q a:ℕ):Prop :=
 let N:=2*Fintype.card (Host n)+Fintype.card (Fin n)
 ∀ U:Finset (Host n),U.card=q→Disjoint U Z →
   ∃ (S:Finset (Host n)) (E:Finset (Host n × Host n)),
     S ⊆ U∧U.card≤ S.card+a∧E ⊆ U ×ˢ Z∧(∀ e∈E,nd n hn e.1 e.2∈D) ∧
     (∀ x,(E.filter (fun e => x=e.1)).card≤ ⌈(p+γ)*N⌉₊) ∧
     (∀ y,(E.filter (fun e => y=e.2)).card≤ ⌈(p+γ)*N⌉₊) ∧
     (∀ d,(E.filter (fun e => d=nd n hn e.1 e.2)).card≤ ⌈(p+γ)*N⌉₊) ∧
     (∀ x∈S,⌊(p-γ)*N⌋₊≤ (E.filter (fun e => x=e.1)).card)
theorem local_bounds {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (dis:Disjoint U Z)
   (E:Finset (Host n × Host n)) (sub:E ⊆ U ×ˢ Z) :
   (∀ x d,(E.filter (fun e => x=e.1∧d=nd n hn e.1 e.2)).card≤ 2) ∧
   (∀ y d,(E.filter (fun e => y=e.2∧d=nd n hn e.1 e.2)).card≤ 2):=by
 have diff {x y} (e:(x,y)∈E):x ≠ y:=by
   have h:=mem_product.mp (sub e)
   exact fun eq => disjoint_left.mp dis h.1 (eq ▸ h.2)
 constructor
 · intro x d
   let N:=neighbours (nd n hn) x d
   have incl:E.filter (fun e => x=e.1∧d=nd n hn e.1 e.2) ⊆ N.image (fun y => (x,y)):=by
     rintro ⟨u,v⟩ e
     obtain ⟨he,rfl,rfl⟩:=mem_filter.mp e
     exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(diff he).symm,rfl⟩,rfl⟩
   exact (card_le_card incl).trans (card_image_le.trans (nd_two hn x d).le)
 · intro y d
   let N:=neighbours (nd n hn) y d
   have incl:E.filter (fun e => y=e.2∧d=nd n hn e.1 e.2) ⊆ N.image (fun x => (x,y)):=by
     rintro ⟨u,v⟩ e
     obtain ⟨he,rfl,rfl⟩:=mem_filter.mp e
     exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,diff he,nd_symm hn _ _⟩,rfl⟩
   exact (card_le_card incl).trans (card_image_le.trans (nd_two hn y d).le)
end KzRegularizedMatching
end

section
namespace KzReservoirCounts
open Finset KzLeaf KzRandomSwitcher KzCyclicPrescribed KzReservoir KzShiftEnergy KzCyclicRegularity
noncomputable def raw {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (D:Finset (Fin n)) :=
 (U ×ˢ Z).filter (fun e => nd n hn e.1 e.2∈D)
private theorem translation {n:ℕ} (hn:0 < n) (u v:Host n) (ne:u ≠ v) :
   nd n hn u v=offset hn (v-u):=by
 let i:=nd n hn u v
 have pos:(0:Host n) ≠ v-u:=(sub_ne_zero.mpr ne.symm).symm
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
     · have ne:x ≠ y:=fun eq => disjoint_left.mp sep hx (eq ▸ yz)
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
     · have ne:y ≠ x:=fun eq => disjoint_left.mp sep xu (eq ▸ hy)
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
 have sub:(raw hn U (bitSet w) D).filter (fun e => d=nd n hn e.1 e.2) ⊆ plus ∪ minus:=by
   rintro ⟨u,v⟩ he
   obtain ⟨raw',eq⟩:=mem_filter.mp he
   obtain ⟨uv,_⟩:=mem_filter.mp raw'
   obtain ⟨hu,hv⟩:=mem_product.mp uv
   have ne:u ≠ v:=fun e => disjoint_left.mp sep hu (e ▸ hv)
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
end KzReservoirCounts
end

section
namespace KzRegularization
open Finset KzHypergraphRound KzNibbleStep KzCyclicPrescribed KzDistributive
open KzRegularizedMatching KzRainbowNibble KzRandomSwitcher
theorem trim {n:ℕ} (hn:0 < n) (U Z:Finset (Host n)) (D:Finset (Fin n))
   (E:Finset (Host n × Host n)) (rect:E ⊆ U ×ˢ Z) (sep:Disjoint U Z)
   (pal:∀ e∈E,nd n hn e.1 e.2∈D)
   (A B:Finset (Host n)) (C:Finset (Fin n)) (lo hi:ℕ)
   (left:∀ x ∉ A,(E.filter (fun e => x=e.1)).card≤ hi)
   (right:∀ y ∉ B,(E.filter (fun e => y=e.2)).card≤ hi)
   (col:∀ d ∉ C,(E.filter (fun e => d=nd n hn e.1 e.2)).card≤ hi)
   (low:∀ x∈U \ A,lo+2*(A.card+B.card+C.card)≤ (E.filter (fun e => x=e.1)).card) :
   ∃ (F:Finset (Host n × Host n)),F ⊆ U ×ˢ Z∧(∀ e∈F,nd n hn e.1 e.2∈D) ∧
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
 let bad:=A.map L ∪ B.map R ∪ C.map P
 let F:=prune E en bad
 have bs:bad.card≤ A.card+B.card+C.card:=by
   have a:=card_union_le (A.map L) (B.map R)
   have b:=card_union_le (A.map L ∪ B.map R) (C.map P)
   simp only [card_map] at a b; dsimp only [bad]; omega
 have fs:F ⊆ E:=filter_subset _ _
 have rawCap (v:Node (Host n) (Fin n)) (good:v ∉ bad):(incident E en v).card≤ hi:=by
   rcases v with x|y|d
   · have h:x ∉ A:=fun hx => good (mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)))
     simpa [incident,en,ends] using left x h
   · have h:y ∉ B:=fun hy => good (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨y,hy,rfl⟩)))
     simpa [incident,en,ends] using right y h
   · have h:d ∉ C:=fun hd => good (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩))
     simpa [incident,en,ends,c] using col d h
 have cap (v:Node (Host n) (Fin n)):(incident F en v).card≤ hi:=by
   by_cases hv:v ∉ bad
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
 have good:L x ∉ bad:=by
   simpa [bad,L,R,P,mem_map] using (mem_sdiff.mp hx).2
 have loc:=KzRegularizedMatching.local_bounds hn U Z sep E rect
 have lower:=prune_loss E en bad (L x) 2 (fun v vb =>
   thin E c 2 (by decide) loc.1 loc.2 _ _ (fun eq => good (eq ▸ vb)))
 have src:=low x hx
 simp only [incident,en,ends,L,Function.Embedding.inl_apply,mem_insert,Sum.inl.injEq,Sum.inl_ne_inr,
   mem_singleton,or_false] at lower
 change _≤ (#(F.filter (fun e => x=e.1)))+bad.card*2 at lower
 omega
end KzRegularization
end

section
namespace KzRegularizedPair
open Finset KzLeaf KzCyclicPrescribed KzDistributive KzRandomSwitcher KzReservoir
open KzReservoirCounts KzShiftEnergy KzCyclicRegularity KzRegularizedMatching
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
 have ls (x:Host n) (hx:x∈U) (out:x ∉ A) :
     |(((E.filter (fun e => x=e.1)).card:ℝ)-r*Z.card)| < τ:=by
   rw [show (((E.filter (fun e => x=e.1)).card:ℝ)-r*Z.card)=_ from left_count hn U Z v sep r x hx]
   exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,far⟩⟩))
 have rs (y:Host n) (hy:y∈Z) (out:y ∉ B) :
     |(((E.filter (fun e => y=e.2)).card:ℝ)-r*q)| < τ:=by
   rw [← qs,show (((E.filter (fun e => y=e.2)).card:ℝ)-r*U.card)=_ from right_count hn U Z v sep r y hy]
   exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,far⟩⟩))
 have cu (d:Fin n) (out:d ∉ C):(E.filter (fun e => d=c e.1 e.2)).card≤ cap:=by
   have clean:step d ∉ C₀∧-step d ∉ C₀:=by simpa [C,not_or] using out
   have high (j) (ok:j ∉ C₀):(∑ a∈U,centred μ (w (a+j))) < τ :=
     (le_abs_self _).trans_lt (lt_of_not_ge (fun big => ok (mem_filter.mpr ⟨mem_univ _,big⟩)))
   have edge:=colour_upper hn U w T sep μ d
   rw [qs] at edge
   change ((E.filter (fun e => d=c e.1 e.2)).card:ℝ)≤ _ at edge
   apply (Nat.cast_le (α:=ℝ)).mp
   change _≤ (⌈(p+γ)*(5*n+2)⌉₊:ℝ)
   linarith [high _ clean.1,high _ clean.2]
 have rect:E ⊆ U ×ˢ Z:=filter_subset _ _
 have upperL (x:Host n) (out:x ∉ A):(E.filter (fun e => x=e.1)).card≤ cap:=by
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
 have upperR (y:Host n) (out:y ∉ B):(E.filter (fun e => y=e.2)).card≤ cap:=by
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
 obtain ⟨F,sub,pal,src,tgt,clr,low⟩:=KzRegularization.trim hn U Z T E rect sep (fun _ he => (mem_filter.mp he).2)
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
   (show ∃ (S:Finset (Host n)) (F:Finset (Host n × Host n)),S ⊆ U∧U.card≤ S.card+h∧F ⊆ U ×ˢ Z ∧
     (∀ e∈F,c e.1 e.2∈T)∧(∀ x,(F.filter (fun e => x=e.1)).card≤ cap) ∧
     (∀ y,(F.filter (fun e => y=e.2)).card≤ cap)∧(∀ d,(F.filter (fun e => d=c e.1 e.2)).card≤ cap) ∧
     (∀ x∈S,lo≤ (F.filter (fun e => x=e.1)).card) from ⟨U \ A,F,sdiff_subset,by omega,sub,pal,src,tgt,clr,low⟩)
end KzRegularizedPair
end

section
namespace KzMiddleReservoir
open Finset Filter KzReservoir KzCyclicPrescribed KzShiftEnergy KzReservoirCounts
open KzCyclicRegularity KzRegularizedPair KzRegularizedMatching KzFinishingLaw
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
open KzCoupling
end KzMiddleReservoir
end

section
namespace KzNibbleFinite
open KzNibbleIteration KzNibbleSchedule KzNibbleScaling Finset
theorem profile (N k m:ℕ) (c ε δ ζ:ℝ)
   (c0:0 < c) (_ep:0 < ε) (δ0:0 < δ) (ζ0:0 < ζ)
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
 have Kpos:0 < K:=by linarith
 let C:=c*u^m
 have C0:0 < C:=by dsimp [C]; positivity
 let slack:=ε-(q^m+32*m*δ^2)
 have slack0:0 < slack:=sub_pos.mpr stop
 let room:=min 1 (min C (min (δ*C) slack))
 have pos:0 < room:=lt_min (by norm_num) (lt_min C0 (lt_min (mul_pos δ0 C0) slack0))
 have den:0 < 4*((m:ℝ)+1)*K:=by positivity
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
end KzNibbleFinite
end

section
namespace KzNibblePolynomialProfile
open KzNibblePolynomialMargin KzNibbleIteration Finset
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
     have h:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤ (m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m]) K0.le
     nlinarith only [h,K4]
   have h:=mul_le_mul_of_nonneg_right factor ζ0.le
   have h':=mul_le_mul_of_nonneg_right (le_trans (by simpa using h) drift) (Nat.cast_nonneg N)
   nlinarith only [h',gate1,K4]
 have room:1+3*k*δ≤ ζ*N:=by
   have h:=mul_le_mul_of_nonneg_left δ1 (show (0:ℝ)≤ 3*k by positivity)
   dsimp [K] at gate1
   nlinarith only [h,gate1,show (0:ℝ)≤ k by positivity]
 have variance:24*k*δ*(c+2)≤ ζ^3*N:=by
   have h:24*k*δ*(c+2)≤ 24*(k:ℝ)*3:=by
     have hδ:24*(k:ℝ)*δ≤ 24*k:=by
       simpa using mul_le_mul_of_nonneg_left δ1 (show (0:ℝ)≤ 24*k by positivity)
     exact mul_le_mul hδ (show c+2≤ 3 by linarith) (by linarith) (by positivity)
   dsimp [K] at gate
   linarith
 have sources:24*δ≤ ζ^2*N:=by linarith
 obtain ⟨pos,lt,st,r,valid,cap,low,start,finish⟩:=KzNibbleFinite.profile N k m c ε δ ζ
   c0 ε0 δ0 ζ0 loss budget N0 rounding room variance sources
 rw [zeq] at pos lt cap low
 exact ⟨pos,lt,m,st,r,valid,cap,low,start,finish⟩
end KzNibblePolynomialProfile
end

section
namespace KzDenseMatchingFinite
open Finset KzHypergraphRound KzNibbleIteration KzNibblePolynomialMargin
universe u v
theorem near_perfect (k:ℕ) (c ε:ℝ) (c0:0 < c) (c1:c≤ 1)
   (ε0:0 < ε) (ε1:ε≤ 1)
   {V:Type u} {I:Type v} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
   (large:72*((k:ℝ)+4)^4≤ (tolerance c ε)^3*Fintype.card V)
   (E:Finset I) (ends:I→Finset V) (X:Finset V)
   (three:∀ i∈E,(ends i).card=3)
   (cap:∀ v,(incident E ends v).card≤ ⌈(c+tolerance c ε)*Fintype.card V⌉₊)
   (codeg:∀ x v,x ≠ v→(incident E ends x ∩ incident E ends v).card≤ k)
   (minD:∀ x∈X,⌊(c-tolerance c ε)*Fintype.card V⌋₊≤ (incident E ends x).card) :
   ∃ M ⊆ E,(M:Set I).PairwiseDisjoint ends ∧
     ((X \ M.biUnion ends).card:ℝ)≤ ε*Fintype.card V:=by
 obtain ⟨_,_,m,st,r,valid,upper,lower,start,finish⟩ :=
   KzNibblePolynomialProfile.profile (Fintype.card V) k c ε c0 c1 ε0 ε1 large
 obtain ⟨M,sub,match',loss⟩:=iterate ends k st r m valid E X three
   (fun v => upper ▸ cap v) codeg (fun x hx => lower ▸ minD x hx)
   (by rw [start]; exact_mod_cast X.card_le_univ)
 exact ⟨M,sub,match',loss.trans finish⟩
end KzDenseMatchingFinite
end

section
namespace KzRainbowNibbleFinite
open Finset KzDistributive KzHypergraphRound KzRainbowNibble KzNibblePolynomialMargin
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
   ∃ M ⊆ E,Covers c M (M.image Prod.fst) (M.image Prod.snd) (M.image (fun e => c e.1 e.2)) ∧
     ((X \ M.image Prod.fst).card:ℝ)≤ ε*(2*Fintype.card V+Fintype.card K):=by
 classical
 let N:=2*Fintype.card V+Fintype.card K
 let L:V ↪ Node V K:=Function.Embedding.inl
 have size:Fintype.card (Node V K)=N:=by simp [Node,N]; omega
 obtain ⟨M,sub,match',loss⟩:=KzDenseMatchingFinite.near_perfect k p ε p0 p1 ep e1 (V:=Node V K) (I:=V × V) (by simpa [size,N] using large) E (ends c) (X.map L)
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
end KzRainbowNibbleFinite
end

section
namespace KzRegularizedMatchingFinite
open Finset KzRandomSwitcher KzCyclicPrescribed KzDistributive KzFinishingLaw
 KzRegularizedMatching KzNibblePolynomialMargin
theorem cyclic_middle (p ε:ℝ) (p0:0 < p) (p1:p≤ 1) (ep:0 < ε) (e1:ε≤ 1)
   {n:ℕ} (hn:0 < n) (Z:Finset (Host n)) (D:Finset (Fin n)) (q a b:ℕ)
   (large:72*(6:ℝ)^4≤ (tolerance p ε)^3*(5*n+2))
   (room:q≤ Zᶜ.card) (loss:a+ε*(5*n+2)≤ (b:ℝ))
   (good:Regularized hn Z D p (tolerance p ε) q a):middle hn Z D q b:=by
 classical
 intro X dis small
 have sub:X ⊆ Zᶜ:=fun x hx => mem_compl.mpr (disjoint_left.mp dis hx)
 obtain ⟨U,xU,clean,size⟩:=exists_subsuperset_card_eq sub small room
 have sep:Disjoint U Z:=disjoint_left.mpr (fun v uv => mem_compl.mp (clean uv))
 obtain ⟨S,E,sU,near,rect,pal,src,tgt,clr,low⟩:=good U size sep
 have loc:=local_bounds hn U Z sep E rect
 have N:2*Fintype.card (Host n)+Fintype.card (Fin n)=5*n+2:=by simp [Host]; omega
 have NR:2*(Fintype.card (Host n):ℝ)+Fintype.card (Fin n)=5*n+2:=by exact_mod_cast N
 push_cast at src tgt clr low
 obtain ⟨M,mE,cov,short⟩:=KzRainbowNibbleFinite.near_perfect 2 (by decide) p ε p0 p1 ep e1 (V:=Host n) (K:=Fin n) (by rw [NR]; norm_num at large ⊢; exact large) (nd n hn) E S
   loc.1 loc.2 src tgt clr low
 let M':=M.filter (fun e => e.1∈X)
 let S':=M'.image Prod.fst
 let G:=M'.image (fun e => nd n hn e.1 e.2)
 have mM:M' ⊆ M:=filter_subset _ _
 have sx:S' ⊆ X:=by
   intro x hx
   obtain ⟨e,he,rfl⟩:=mem_image.mp hx
   exact (mem_filter.mp he).2
 have unused:X \ S' ⊆ (U \ S) ∪ (S \ M.image Prod.fst):=by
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
end KzRegularizedMatchingFinite
end

section
namespace KzMiddleReservoirFinite
open Finset KzReservoir KzCyclicPrescribed KzShiftEnergy KzReservoirCounts
open KzCyclicRegularity KzRegularizedPair KzRegularizedMatching KzFinishingLaw
open KzMiddleReservoir KzNibblePolynomialMargin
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
 apply KzRegularizedMatchingFinite.cyclic_middle p ε p0 p1 ε0 ε1 hn (bitSet w) (bitSet v) q h _ large _ _ pair
 · have total:=card_compl (bitSet w)
   simp [Host] at total
   have can:(q:ℝ)+(bitSet w).card≤ 2*n+1:=by linarith [qU,zhi,τr,r1.le,room]
   have nat:q+(bitSet w).card≤ 2*n+1:=by exact_mod_cast can
   omega
 · have f:=Nat.lt_floor_add_one (β*n)
   dsimp [ε]
   nlinarith only [f,hU,τβ,nr,room,mul_le_mul_of_nonneg_left nr β0.le]
open KzCoupling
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
end KzMiddleReservoirFinite
end

section
namespace KzShortPathPack
open Finset KzCyclicPrescribed KzRandomSwitcher KzLeaf KzReservoir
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
private theorem mid {n:ℕ} (hn:0 < n) {x y v:Host n} (xy:x ≠ y) (yv:y ≠ v) (xv:x ≠ v)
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
   ∃ x,x ∉ S:=by
 obtain ⟨x,_,h⟩:=exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ) (by simpa using room)
 exact ⟨x,h⟩
theorem path_avoiding {n:ℕ} (hn:0 < n) (u v:Host n) (uv:u ≠ v) (X:Finset (Host n)) (D:Finset (Fin n))
   (room:X.card+4*D.card+8 < 2*n+1) :
   ∃ P:Path₃ n,P.u=u∧P.v=v∧Valid hn P∧Disjoint (inner P) X∧Disjoint (palette hn P) D:=by
 classical
 let c:=nd n hn
 let N (s:Finset (Fin n)) (w:Host n):=s.biUnion (neighbours c w)
 have bound s w:(N s w).card≤ 2*s.card:=by
   simpa [N,Nat.mul_comm] using card_biUnion_le_card_mul s (neighbours c w) 2 (fun d _ => (nd_two hn w d).le)
 have good {s:Finset (Fin n)} {w z:Host n} (ne:z ≠ w) (free:z ∉ N s w):c w z ∉ s :=
   fun hd => free (mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨mem_univ _,ne,rfl⟩⟩)
 let B:=insert u (insert v (X ∪ N D u))
 have bcard:B.card≤ X.card+2*D.card+2:=by
   have h:=card_insert_le u (insert v (X ∪ N D u))
   have h':=card_insert_le v (X ∪ N D u)
   have h'':=card_union_le X (N D u)
   dsimp only [B]; have:=bound D u; omega
 obtain ⟨x,xo⟩:=unused B (by simp [Host]; omega)
 have xout:x ≠ u∧x ≠ v∧x ∉ X∧x ∉ N D u:=by simpa [B] using xo
 let a:=c u x
 have af:a ∉ D:=good xout.1 xout.2.2.2
 let D':=insert a D
 let midpoints:=univ.filter (fun z:Host n => z+z=x+v)
 have midcap:midpoints.card≤ 1:=card_le_one.mpr (fun _ hi _ hj =>
   midpoint_injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
 let C:=insert u (insert v (insert x (X ∪ midpoints ∪ N D' x ∪ N D' v)))
 have ccard:C.card≤ X.card+4*D.card+8:=by
   have h:=card_insert_le u (insert v (insert x (X ∪ midpoints ∪ N D' x ∪ N D' v)))
   have h':=card_insert_le v (insert x (X ∪ midpoints ∪ N D' x ∪ N D' v))
   have h'':=card_insert_le x (X ∪ midpoints ∪ N D' x ∪ N D' v)
   have z:=card_union_le (X ∪ midpoints ∪ N D' x) (N D' v)
   have z':=card_union_le (X ∪ midpoints) (N D' x)
   have z'':=card_union_le X midpoints
   have dx:=bound D' x
   have dv:=bound D' v
   have sc:D'.card≤ D.card+1:=card_insert_le ..
   dsimp only [C]; omega
 obtain ⟨y,yo⟩:=unused C (by simp [Host]; omega)
 have yout:y ≠ u∧y ≠ v∧y ≠ x∧y ∉ X∧y+y ≠ x+v∧y ∉ N D' x∧y ∉ N D' v:=by
   simpa [C,midpoints,and_assoc] using yo
 obtain ⟨yu,yv,yx,yX,no,yNx,yNv⟩:=yout
 have middle:=good yx yNx
 have last:c y v ∉ D':=by change nd n hn y v ∉ D'; rw [nd_symm hn y v]; exact good yv yNv
 have mc:c x y ≠ c y v:=fun eq => no (mid hn yx.symm yv xout.2.1 eq)
 refine ⟨⟨u,x,y,v⟩,rfl,rfl,⟨?_,?_⟩,?_,?_⟩
 · simpa [List.nodup_cons,and_assoc] using (show u ≠ x∧u ≠ y∧u ≠ v∧x ≠ y∧x ≠ v∧y ≠ v by grind)
 · change [a,c x y,c y v].Nodup
   simp [D'] at middle last
   simp [List.nodup_cons]; grind
 · simp [inner,Finset.disjoint_left]; grind
 · change Disjoint {a,c x y,c y v} D
   simp [D'] at middle last
   simp [Finset.disjoint_left]; grind
theorem pack {n:ℕ} (hn:0 < n) (u v:Host n) (uv:u ≠ v) (m:ℕ) (room:14*m+8 < 2*n+1) :
   ∃ f:Fin m→Path₃ n,(∀ i,(f i).u=u∧(f i).v=v∧Valid hn (f i)) ∧
     Pairwise (fun i j => Disjoint (block hn (f i)) (block hn (f j))):=by
 obtain ⟨f,all,sep⟩:=KzSwitcher.pack inner (palette hn) 2 3 m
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
end KzShortPathPack
end

section
namespace KzShortConnections
open Finset Filter KzReservoir KzCyclicPrescribed KzShortPathPack KzFinishingLaw
def Robust {n:ℕ} (hn:0 < n) (s:Finset (Fin n ⊕ Host n)) (k:ℕ):=∀ u v:Host n,u ≠ v →
 ∀ B:Finset (Fin n ⊕ Host n),B.card≤ k →
   ∃ P:Path₃ n,P.u=u∧P.v=v∧Valid hn P∧block hn P ⊆ s∧Disjoint (block hn P) B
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
   z.1 ≠ z.2∧∃ B:Finset (Fin n ⊕ Host n),B.card≤ k ∧
     ¬∃ P:Path₃ n,P.u=z.1∧P.v=z.2∧Valid hn P∧block hn P ⊆ bitSet w∧Disjoint (block hn P) B
 let lim:=(2:ℝ)^k*(1-p^5/2)^m
 have nn:0≤ lim:=by
   have:=pow_le_one₀ p0 p1 (n:=5)
   dsimp [lim]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
 have one (z:Host n × Host n):prob (bitMass p) (bad z)≤ lim:=by
   by_cases ne:z.1=z.2
   · simpa [prob,bad,ne] using nn
   obtain ⟨f,ok,apart⟩:=pack hn z.1 z.2 ne m room
   let C (i:Fin m):=block hn (f i)
   let low (w:Fin n ⊕ Host n→Bool):=(univ.filter (fun i => C i ⊆ bitSet w)).card≤ k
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
   (size:7*m≤ k) (u v:Fin m→Host n) (ne:∀ i,u i ≠ v i) :
   ∃ f:Fin m→Path₃ n,(∀ i,(f i).u=u i∧(f i).v=v i∧Valid hn (f i)∧block hn (f i) ⊆ s ∧
     Disjoint (inner (f i)) (univ.image u ∪ univ.image v)) ∧
     Pairwise (fun i j => Disjoint (block hn (f i)) (block hn (f j))):=by
 classical
 let T:=univ.image u ∪ univ.image v
 let F:Finset (Fin n ⊕ Host n):=T.image Sum.inr
 have bound:F.card≤ 2*m:=by
   have hu:(univ.image u).card≤ m:=(card_image_le).trans_eq (by simp)
   have hv:(univ.image v).card≤ m:=(card_image_le).trans_eq (by simp)
   have t:=card_union_le (univ.image u) (univ.image v)
   have f:F.card≤ T.card:=card_image_le
   dsimp [T] at f; omega
 obtain ⟨f,works,apart⟩:=KzSwitcher.pack (block hn) (fun _ => (∅:Finset Unit)) 5 0 m
   (fun i P => P.u=u i∧P.v=v i∧Valid hn P∧block hn P ⊆ s∧Disjoint (inner P) T)
   (fun i X _ xs _ => by
     obtain ⟨P,pu,pv,valid,sub,fresh⟩:=ok (u i) (v i) (ne i) (F ∪ X)
       (by have:=card_union_le F X; have:=i.isLt; omega)
     have sep:Disjoint (inner P) T:=by
       apply disjoint_left.mpr
       intro z hz ht
       exact disjoint_left.mp fresh (inr_mem_disjSum.mpr hz) (mem_union_left _ (mem_image_of_mem _ ht))
     exact ⟨P,⟨pu,pv,valid,sub,sep⟩,block_size hn _,by simp,fresh.mono_right subset_union_right,by simp⟩)
 exact ⟨f,fun i => (works i).1,fun _ _ h => (apart h).1⟩
end KzShortConnections
end

section
namespace KzInducedEdgeTail
open Finset Filter KzReservoir KzBoundedDifferences KzFinishingLaw KzRandomSwitcher KzCyclicPrescribed
private noncomputable def tally {m:ℕ} (E:Finset (Fin m × Fin m)) (w:Fin m→Bool):ℝ :=
 ∑ e∈E,if w e.1=true∧w e.2=true then 1 else 0
private theorem mean_tally {m:ℕ} (p:ℝ) (E:Finset (Fin m × Fin m)) (loop:∀ e∈E,e.1 ≠ e.2) :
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
       card_insert_of_notMem (by simpa using loop e he:e.1 ∉ ({e.2}:Finset _)),card_singleton] at eq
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
end KzInducedEdgeTail
end

section
namespace KzSmallTreeOccupancy
open Finset Filter KzReservoir KzCoupling KzFinishingLaw
 KzCyclicPrescribed KzRandomSwitcher KzInducedEdgeTail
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
end KzSmallTreeOccupancy
end

section
namespace KzReservoirEnlargement
open Finset KzReservoir KzCoupling KzFinishingLaw
variable {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
def flip (w:A→Bool) (i:A):=!(w i)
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
end KzReservoirEnlargement
end

section
namespace KzFiniteCoupling
open Finset KzFinishingLaw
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
     ∀ w,X w.1 ≠ Y w.2→θ w=0:=by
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
end KzFiniteCoupling
end

section
namespace KzCategoricalReservoir
open Finset KzReservoir KzCoupling KzFinishingLaw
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
     (∀ j w,bitSet (Z j w) ⊆ bitSet (X w.1)) ∧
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
 obtain ⟨θ,θ0,left,right,off⟩:=KzFiniteCoupling.glue ρ σ nn pos X Y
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
end KzCategoricalReservoir
end

section
namespace KzMatchingLayers
open Finset Filter KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
   KzCategoricalReservoir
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
end KzMatchingLayers
end

section
namespace KzFieldProjection
open Finset KzReservoir KzCoupling KzFinishingLaw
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
   exact (law _).trans (KzSmallTreeOccupancy.vertex_law c p E)
 · intro E
   exact (law _).trans (colour_mass c p E)
end KzFieldProjection
end

section
namespace KzAffineAvoidance
open Finset
variable {G:Type*} [Fintype G] [DecidableEq G]
theorem first (f:G × G × G→G)
   (inj:∀ b c,Function.Injective (fun a => f (a,b,c))) (v:G) :
   (univ.filter (fun x => f x=v)).card≤ (Fintype.card G)^2:=by
 have h:=card_le_card_of_injOn (s:=univ.filter (fun x => f x=v))
   (t:=(univ:Finset (G × G))) Prod.snd (fun _ _ => mem_univ _) (by
     intro x hx y hy eq
     rcases x with ⟨a,b,c⟩
     rcases y with ⟨a',b',c'⟩
     have eb:b=b':=congrArg Prod.fst eq
     have ec:c=c':=congrArg Prod.snd eq
     subst b'; subst c'
     have ea:=inj b c ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
     exact Prod.ext ea rfl)
 simpa [Fintype.card_prod,pow_two] using h
theorem second (f:G × G × G→G)
   (inj:∀ a c,Function.Injective (fun b => f (a,b,c))) (v:G) :
   (univ.filter (fun x => f x=v)).card≤ (Fintype.card G)^2:=by
 have h:=card_le_card_of_injOn (s:=univ.filter (fun x => f x=v))
   (t:=(univ:Finset (G × G))) (fun x => (x.1,x.2.2))
   (fun _ _ => mem_univ _) (by
     intro x hx y hy eq
     rcases x with ⟨a,b,c⟩
     rcases y with ⟨a',b',c'⟩
     have ea:a=a':=congrArg Prod.fst eq
     have ec:c=c':=congrArg Prod.snd eq
     subst a'; subst c'
     have eb:=inj a c ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
     exact Prod.ext rfl (Prod.ext eb rfl))
 simpa [Fintype.card_prod,pow_two] using h
theorem third (f:G × G × G→G)
   (inj:∀ a b,Function.Injective (fun c => f (a,b,c))) (v:G) :
   (univ.filter (fun x => f x=v)).card≤ (Fintype.card G)^2:=by
 have h:=card_le_card_of_injOn (s:=univ.filter (fun x => f x=v))
   (t:=(univ:Finset (G × G))) (fun x => (x.1,x.2.1))
   (fun _ _ => mem_univ _) (by
     intro x hx y hy eq
     rcases x with ⟨a,b,c⟩
     rcases y with ⟨a',b',c'⟩
     have ea:a=a':=congrArg Prod.fst eq
     have eb:b=b':=congrArg Prod.snd eq
     subst a'; subst b'
     have ec:=inj a b ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
     exact Prod.ext rfl (Prod.ext rfl ec))
 simpa [Fintype.card_prod,pow_two] using h
theorem avoid {I:Type*} [Fintype I] (f:I→G × G × G→G) (v:I→G)
   (small:∀ i,(univ.filter (fun x => f i x=v i)).card≤ (Fintype.card G)^2)
   (room:Fintype.card I < Fintype.card G) :
   ∃ x,∀ i,f i x ≠ v i:=by
 classical
 let bad:=univ.biUnion (fun i => univ.filter (fun x => f i x=v i))
 have cap:bad.card≤ Fintype.card I*(Fintype.card G)^2:=by
   simpa [bad] using card_biUnion_le_card_mul (univ:Finset I)
     (fun i => univ.filter (fun x => f i x=v i)) ((Fintype.card G)^2) (fun i _ => small i)
 have pos:0 < Fintype.card G:=Nat.zero_le _ |>.trans_lt room
 have strict:bad.card < (univ:Finset (G × G × G)).card:=by
   apply cap.trans_lt
   simpa [Fintype.card_prod,pow_two,Nat.mul_assoc] using
     Nat.mul_lt_mul_of_pos_right room (show 0 < (Fintype.card G)^2 from Nat.pow_pos pos)
 obtain ⟨x,_,hx⟩:=exists_mem_notMem_of_card_lt_card strict
 refine ⟨x,fun i eq => hx ?_⟩
 exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
end KzAffineAvoidance
end

section
namespace PathSwitchCoordinates
open Finset KzAffineAvoidance
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def linear (a b c:ℤ) (s:G) (x:G × G × G):G :=
 a • x.1+b • x.2.1+c • x.2.2+s
theorem fiber (a b c:ℤ) (s v:G)
   (unit:a=1 ∨ a= -1 ∨ b=1 ∨ b= -1 ∨ c=1 ∨ c= -1) :
   (univ.filter (fun x => linear a b c s x=v)).card≤ (Fintype.card G)^2:=by
 rcases unit with h|h|h|h|h|h
 · apply first
   intro y z x x' eq
   simpa [linear,h] using eq
 · apply first
   intro y z x x' eq
   simpa [linear,h] using eq
 · apply second
   intro x z y y' eq
   simpa [linear,h] using eq
 · apply second
   intro x z y y' eq
   simpa [linear,h] using eq
 · apply third
   intro x y z z' eq
   simpa [linear,h] using eq
 · apply third
   intro x y z z' eq
   simpa [linear,h] using eq
def path (c k:G) (x:G × G × G):Fin 6→G :=
 ![0,c,c+x.1,c+x.1+x.2.1,c+x.1+x.2.1-x.2.2,c+k]
def alternative (c k:G) (x:G × G × G):Fin 6→G :=
 ![0,c+k+k,c+k+x.1+x.2.1-x.2.2,c+k+x.1+x.2.1,c+k+x.1,c+k]
def increments (k:G) (x:G × G × G):Fin 4→G :=
 ![x.1,x.2.1,x.2.2,x.1+x.2.1-x.2.2-k]
omit [Fintype G] [DecidableEq G] in
theorem edges (c k:G) (x:G × G × G) :
   (fun i:Fin 5 => path c k x i.succ-path c k x i.castSucc) =
     ![c,x.1,x.2.1,-x.2.2,-(increments k x 3)] ∧
   (fun i:Fin 5 => alternative c k x i.succ-alternative c k x i.castSucc) =
     ![c+k+k,increments k x 3,x.2.2,-x.2.1,-x.1]:=by
 constructor <;> funext i <;> fin_cases i <;> simp [path,alternative,increments] <;> abel
theorem midpoint {n:ℕ} (c₁ c₂:Fin (2*n+1)) :
   ∃ k,c₂=c₁+k+k:=by
 have inj:Function.Injective (fun k:Fin (2*n+1) => k+k) :=
   fun _ _ eq => KzLeaf.midpoint_injective eq
 obtain ⟨k,hk⟩:=(Finite.surjective_of_injective inj) (c₂-c₁)
 change k+k=c₂-c₁ at hk
 exact ⟨k,by rw [add_assoc,hk]; abel⟩
end PathSwitchCoordinates
end

section
namespace PathSwitchAvoidance
open Finset KzAffineAvoidance PathSwitchCoordinates
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def coefficients:Fin 27→ℤ × ℤ × ℤ :=
 ![(1,0,0),(1,0,0),(1,0,0),(1,0,0),
   (1,1,0),(1,1,0),(1,1,0),(1,1,0),
   (1,1,-1),(1,1,-1),(1,1,-1),(1,1,-1),
   (0,1,0),(0,0,1),(0,1,-1),
   (1,-1,0),(1,1,0),(1,0,-1),(1,0,1),(0,-1,1),(2,1,-1),
   (0,1,-1),(0,1,1),(-1,0,1),(1,2,-1),(-1,-1,2),(1,1,0)]
def offsets (c k:G):Fin 27→G :=
 ![0,-k,c,c+k,0,-k,c,c+k,0,-k,c,c+k,0,0,0,
   0,0,0,0,k,-k,0,0,k,-k,k,-k]
def constraint (c k:G) (i:Fin 27) (x:G × G × G):G :=
 linear (coefficients i).1 (coefficients i).2.1 (coefficients i).2.2 (offsets c k i) x
theorem fiber_bound (c k:G) (i:Fin 27) :
   (univ.filter (fun x => constraint c k i x=0)).card≤ (Fintype.card G)^2:=by
 apply fiber
 fin_cases i <;> norm_num [coefficients]
theorem increment_fiber (k v:G) (i:Fin 4) :
   (univ.filter (fun x => increments k x i=v)).card≤ (Fintype.card G)^2:=by
 fin_cases i
 · apply first; intro b c a a' eq; simpa [increments] using eq
 · apply second; intro a c b b' eq; simpa [increments] using eq
 · apply third; intro a b c c' eq; simpa [increments] using eq
 · apply first; intro b c a a' eq; simpa [increments] using eq
theorem choose (c k:G) (F:Finset G)
   (room:27+4*F.card < Fintype.card G) :
   ∃ x:G × G × G,(∀ i,constraint c k i x ≠ 0) ∧
     ∀ i,increments k x i ∉ F:=by
 classical
 let f:Fin 27 ⊕ (Fin 4 × F)→G × G × G→G :=
   Sum.elim (constraint c k) (fun t x => increments k x t.1)
 let v:Fin 27 ⊕ (Fin 4 × F)→G:=Sum.elim (fun _ => 0) (fun t => t.2.val)
 have bound (i):(univ.filter (fun x => f i x=v i)).card≤ (Fintype.card G)^2:=by
   rcases i with i|⟨i,z⟩
   · exact fiber_bound c k i
   · exact increment_fiber k z i
 have size:Fintype.card (Fin 27 ⊕ (Fin 4 × F)) < Fintype.card G:=by
   simpa using room
 obtain ⟨x,h⟩:=avoid f v bound size
 refine ⟨x,fun i => h (.inl i),?_⟩
 intro i hi
 exact h (.inr (i,⟨_,hi⟩)) rfl
def pairs:Fin 6→Fin 4 × Fin 4:=![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
omit [Fintype G] [DecidableEq G] in
theorem pair_constraints (c k:G) (x:G × G × G) (i:Fin 6) :
   constraint c k ⟨15+2*i.val,by omega⟩ x =
     increments k x (pairs i).1-increments k x (pairs i).2 ∧
   constraint c k ⟨16+2*i.val,by omega⟩ x =
     increments k x (pairs i).1+increments k x (pairs i).2:=by
 fin_cases i <;> constructor <;>
   simp [constraint,coefficients,offsets,linear,pairs,increments] <;> abel
omit [Fintype G] [DecidableEq G] in
theorem signed_pairs (c k:G) (x:G × G × G)
   (h:∀ i,constraint c k i x ≠ 0) (i:Fin 6) :
   increments k x (pairs i).1 ≠ increments k x (pairs i).2 ∧
   increments k x (pairs i).1 ≠ -increments k x (pairs i).2:=by
 obtain ⟨diff,sum⟩:=pair_constraints c k x i
 constructor
 · intro eq
   apply h ⟨15+2*i.val,by omega⟩
   rw [diff,eq,sub_self]
 · intro eq
   apply h ⟨16+2*i.val,by omega⟩
   rw [sum,eq,neg_add_cancel]
def partials (x:G × G × G):Fin 3→G :=
 ![x.1,x.1+x.2.1,x.1+x.2.1-x.2.2]
def forbidden (c k:G):Fin 4→G:=![0,k,-c,-(c+k)]
omit [Fintype G] [DecidableEq G] in
theorem vertex_constraint (c k:G) (x:G × G × G) (i:Fin 3) (j:Fin 4) :
   constraint c k ⟨4*i.val+j.val,by omega⟩ x=partials x i-forbidden c k j:=by
 fin_cases i <;> fin_cases j <;>
   simp [constraint,coefficients,offsets,linear,partials,forbidden] <;> abel
omit [Fintype G] [DecidableEq G] in
theorem levels (c k:G) (x:G × G × G)
   (h:∀ i,constraint c k i x ≠ 0) :
   ∀ i j,partials x i ≠ forbidden c k j:=by
 intro i j eq
 apply h ⟨4*i.val+j.val,by omega⟩
 rw [vertex_constraint,eq,sub_self]
omit [Fintype G] [DecidableEq G] in
theorem partials_injective (c k:G) (x:G × G × G)
   (h:∀ i,constraint c k i x ≠ 0):Function.Injective (partials x):=by
 have hb:=h 12
 have hc:=h 13
 have hbc:=h 14
 simp [constraint,coefficients,offsets,linear] at hb hc hbc
 intro i j eq
 fin_cases i <;> fin_cases j <;>
   simp_all [partials,sub_eq_iff_eq_add,eq_sub_iff_add_eq]
omit [Fintype G] [DecidableEq G] in
theorem path_simple (c k:G) (x:G × G × G)
   (c0:c ≠ 0) (k0:k ≠ 0) (end0:c+k ≠ 0)
   (h:∀ i,constraint c k i x ≠ 0):Function.Injective (path c k x):=by
 have hp:=partials_injective c k x h
 have hl:=levels c k x h
 have zero (i):c+partials x i ≠ 0:=by
   intro eq
   apply hl i 2
   change partials x i=-c
   apply add_left_cancel (a:=c)
   simpa using eq
 have start (i):c+partials x i ≠ c:=by
   intro eq
   apply hl i 0
   change partials x i=0
   apply add_left_cancel (a:=c)
   simpa using eq
 have finish (i):c+partials x i ≠ c+k :=
   fun eq => hl i 1 (add_left_cancel eq)
 have inj:Function.Injective (fun i => c+partials x i) :=
   fun _ _ eq => hp (add_left_cancel eq)
 have form:path c k x =
     ![0,c,c+partials x 0,c+partials x 1,c+partials x 2,c+k]:=by
   funext i; fin_cases i <;> simp [path,partials,add_assoc,sub_eq_add_neg]
 rw [form]
 clear h hp hl form
 simp_all [Function.Injective,Fin.forall_fin_succ]
 exact ⟨⟨(fun eq => c0 eq.symm),(fun eq => zero.1 eq.symm),(fun eq => zero.2.1 eq.symm),(fun eq => zero.2.2 eq.symm),(fun eq => end0 eq.symm)⟩,
   (fun eq => finish.1 eq.symm),(fun eq => finish.2.1 eq.symm),(fun eq => finish.2.2 eq.symm)⟩
omit [Fintype G] [DecidableEq G] in
theorem alternative_simple (c k:G) (x:G × G × G)
   (c0:c+k+k ≠ 0) (k0:k ≠ 0) (end0:c+k ≠ 0)
   (h:∀ i,constraint c k i x ≠ 0):Function.Injective (alternative c k x):=by
 have hp:=partials_injective c k x h
 have hl:=levels c k x h
 have zero (i):c+k+partials x i ≠ 0:=by
   intro eq
   apply hl i 3
   change partials x i=-(c+k)
   apply add_left_cancel (a:=c+k)
   simpa using eq
 have start (i):c+k+partials x i ≠ c+k+k :=
   fun eq => hl i 1 (add_left_cancel eq)
 have finish (i):c+k+partials x i ≠ c+k:=by
   intro eq
   apply hl i 0
   change partials x i=0
   apply add_left_cancel (a:=c+k)
   simpa using eq
 have inj:Function.Injective (fun i => c+k+partials x i) :=
   fun _ _ eq => hp (add_left_cancel eq)
 have form:alternative c k x =
     ![0,c+k+k,c+k+partials x 2,c+k+partials x 1,c+k+partials x 0,c+k]:=by
   funext i; fin_cases i <;> simp [alternative,partials,add_assoc,sub_eq_add_neg]
 rw [form]
 clear h hp hl form
 simp_all [Function.Injective,Fin.forall_fin_succ]
 exact ⟨⟨(fun eq => c0 eq.symm),(fun eq => zero.2.2 eq.symm),
   (fun eq => zero.2.1 eq.symm),(fun eq => zero.1 eq.symm),(fun eq => end0 eq.symm)⟩,
   (fun eq => start.2.2 eq.symm),(fun eq => start.2.1 eq.symm),(fun eq => start.1 eq.symm)⟩
theorem pair_cover (i j:Fin 4) (ne:i ≠ j) :
   (∃ t,pairs t=(i,j)) ∨ (∃ t,pairs t=(j,i)):=by
 fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | decide
omit [Fintype G] [DecidableEq G] in
theorem signed_distinct (c k:G) (x:G × G × G)
   (h:∀ i,constraint c k i x ≠ 0) (i j:Fin 4) (ne:i ≠ j) :
   increments k x i ≠ increments k x j ∧
   increments k x i ≠ -increments k x j:=by
 rcases pair_cover i j ne with ⟨t,eq⟩|⟨t,eq⟩
 · have ht:=signed_pairs c k x h t
   simpa only [eq] using ht
 · have ht:=signed_pairs c k x h t
   rw [eq] at ht
   refine ⟨fun e => ht.1 e.symm,?_⟩
   intro e
   apply ht.2
   simpa using (congrArg Neg.neg e).symm
end PathSwitchAvoidance
end

section
namespace PathSwitchCores
open Finset KzLeaf PathSwitchCoordinates PathSwitchAvoidance
theorem choose {n:ℕ} (c₁ c₂:Fin (2*n+1))
   (c₁0:c₁ ≠ 0) (c₂0:c₂ ≠ 0) (different:c₁ ≠ c₂) (opposite:c₁ ≠ -c₂)
   (F:Finset (Fin (2*n+1))) (room:27+4*F.card < 2*n+1) :
   ∃ k x,c₂=c₁+k+k∧Function.Injective (path c₁ k x) ∧
     Function.Injective (alternative c₁ k x) ∧
     (∀ i,increments k x i ∉ F) ∧
     (∀ i j,i ≠ j→increments k x i ≠ increments k x j ∧
       increments k x i ≠ -increments k x j):=by
 obtain ⟨k,hk⟩:=midpoint c₁ c₂
 have k0:k ≠ 0:=by
   intro eq
   rw [eq,add_zero,add_zero] at hk
   exact different hk.symm
 have end0:c₁+k ≠ 0:=by
   intro eq
   apply opposite
   apply eq_neg_iff_add_eq_zero.mpr
   calc c₁+c₂=(c₁+k)+(c₁+k):=by rw [hk]; abel
        _=0:=by rw [eq]; simp
 obtain ⟨x,h,avoid⟩:=PathSwitchAvoidance.choose c₁ k F (by simpa using room)
 refine ⟨k,x,hk,path_simple c₁ k x c₁0 k0 end0 h,?_,avoid,?_⟩
 · apply alternative_simple c₁ k x _ k0 end0 h
   rwa [← hk]
 · exact signed_distinct c₁ k x h
def signedPalette {n:ℕ} (D:Finset (Fin n)):Finset (Fin (2*n+1)) :=
 insert 0 (D.image step ∪ D.image (fun i => -step i))
theorem signedPalette_card {n:ℕ} (D:Finset (Fin n)) :
   (signedPalette D).card≤ 2*D.card+1:=by
 have h:=card_insert_le (0:Fin (2*n+1)) (D.image step ∪ D.image (fun i => -step i))
 have u:=card_union_le (D.image step) (D.image (fun i => -step i))
 have p:=card_image_le (f:=@step n) (s:=D)
 have m:=card_image_le (f:=fun i:Fin n => -step i) (s:=D)
 dsimp [signedPalette]; omega
theorem palette_avoid {n:ℕ} (D:Finset (Fin n)) (z:Fin (2*n+1))
   (h:z ∉ signedPalette D) :
   z ≠ 0∧∀ i∈D,z ≠ step i∧z ≠ -step i:=by
 constructor
 · intro eq; exact h (eq ▸ mem_insert_self _ _)
 · intro i hi
   constructor
   · intro eq; apply h
     exact mem_insert_of_mem (mem_union_left _ (eq ▸ mem_image_of_mem step hi))
   · intro eq; apply h
     exact mem_insert_of_mem (mem_union_right _ (eq ▸ mem_image_of_mem (fun i => -step i) hi))
theorem orient {n:ℕ} (c₁ c₂ t:Fin (2*n+1)) (nonself:c₂ ≠ -c₂) :
   ∃ c k,(c=c₂ ∨ c= -c₂)∧c=c₁+k+k∧c₁+k ≠ t:=by
 obtain ⟨k,hk⟩:=midpoint c₁ c₂
 by_cases free:c₁+k ≠ t
 · exact ⟨c₂,k,Or.inl rfl,hk,free⟩
 obtain ⟨l,hl⟩:=midpoint c₁ (-c₂)
 refine ⟨-c₂,l,Or.inr rfl,hl,?_⟩
 intro bad
 have eq:k=l:=add_left_cancel ((not_ne_iff.mp free).trans bad.symm)
 apply nonself
 calc c₂=c₁+k+k:=hk
      _=c₁+l+l:=by rw [eq]
      _=-c₂:=hl.symm
theorem coloured {n:ℕ} (c₁ c₂:Fin n) (different:c₁ ≠ c₂)
   (t:Fin (2*n+1)) (D:Finset (Fin n)) (room:47+8*D.card < 2*n+1) :
   ∃ c k x,(c=step c₂ ∨ c= -step c₂)∧c=step c₁+k+k∧step c₁+k ≠ t ∧
     Function.Injective (path (step c₁) k x) ∧
     Function.Injective (alternative (step c₁) k x) ∧
     (∀ i,increments k x i ∉ signedPalette (insert c₁ (insert c₂ D))) ∧
     (∀ i j,i ≠ j→increments k x i ≠ increments k x j ∧
       increments k x i ≠ -increments k x j):=by
 have positive (c:Fin n):step c ≠ 0:=by
   intro eq
   have hv:=congrArg Fin.val eq
   simp [step] at hv
 have distinct:step c₁ ≠ step c₂:=by
   intro eq
   apply different
   exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
 obtain ⟨c,k,sign,hk,free⟩:=orient (step c₁) (step c₂) t (step_ne_neg c₂ c₂)
 have nonzero:c ≠ 0:=by rcases sign with rfl|rfl <;> simpa using positive c₂
 have same:step c₁ ≠ c:=by
   rcases sign with rfl|rfl
   · exact distinct
   · exact step_ne_neg c₁ c₂
 have opposite:step c₁ ≠ -c:=by
   rcases sign with rfl|rfl
   · exact step_ne_neg c₁ c₂
   · simpa using distinct
 let F:=signedPalette (insert c₁ (insert c₂ D))
 have cap:F.card≤ 2*D.card+5:=by
   have h:=signedPalette_card (insert c₁ (insert c₂ D))
   have h₁:=card_insert_le c₁ (insert c₂ D)
   have h₂:=card_insert_le c₂ D
   dsimp [F]; omega
 obtain ⟨l,x,hl,p,q,avoid,rainbow⟩:=choose (step c₁) c (positive c₁) nonzero same opposite F
   (by omega)
 have eq:l=k:=KzLeaf.midpoint_injective (by
   apply add_left_cancel (a:=step c₁)
   simpa only [add_assoc] using hl.symm.trans hk)
 subst l
 exact ⟨c,k,x,sign,hk,free,p,q,avoid,rainbow⟩
end PathSwitchCores
end

section
namespace KzSignedColours
open Finset KzLeaf KzRandomSwitcher
noncomputable def label {n:ℕ} (hn:0 < n) (a:Fin (2*n+1)):Fin n :=
 nd n hn 0 a
theorem label_eq {n:ℕ} (hn:0 < n) {a:Fin (2*n+1)} (ha:a ≠ 0) (d:Fin n) :
   label hn a=d ↔ a=step d ∨ a= -step d:=by
 simpa [label,endpoints] using nd_eq_iff hn ha.symm d
theorem label_signed {n:ℕ} (hn:0 < n) {a b:Fin (2*n+1)}
   (ha:a ≠ 0) (hb:b ≠ 0) :
   label hn a=label hn b ↔ a=b ∨ a= -b:=by
 constructor
 · intro eq
   have x:=(label_eq hn ha (label hn b)).mp eq
   have y:=(label_eq hn hb (label hn b)).mp rfl
   rcases x with x|x <;> rcases y with y|y
   · exact Or.inl (x.trans y.symm)
   · exact Or.inr (x.trans (by simpa only [neg_neg] using (congrArg Neg.neg y).symm))
   · exact Or.inr (x.trans (congrArg Neg.neg y).symm)
   · exact Or.inl (x.trans y.symm)
 · rintro (rfl|eq)
   · rfl
   · have h:=(label_eq hn hb (label hn b)).mp rfl
     apply (label_eq hn ha (label hn b)).mpr
     rcases h with h|h
     · exact Or.inr (eq.trans (congrArg Neg.neg h))
     · exact Or.inl (eq.trans (by simpa only [neg_neg] using congrArg Neg.neg h))
theorem label_neg {n:ℕ} (hn:0 < n) {a:Fin (2*n+1)} (ha:a ≠ 0) :
   label hn (-a)=label hn a :=
 (label_signed hn (neg_ne_zero.mpr ha) ha).mpr (Or.inr rfl)
theorem label_step {n:ℕ} (hn:0 < n) (d:Fin n):label hn (step d)=d:=by
 apply (label_eq hn _ d).mpr (Or.inl rfl)
 intro eq
 have h:=congrArg Fin.val eq
 simp [step] at h
theorem edge_label {n:ℕ} (hn:0 < n) {u v:Fin (2*n+1)} (h:u ≠ v) :
   nd n hn u v=label hn (v-u):=by
 have nz:v-u ≠ 0:=sub_ne_zero.mpr h.symm
 have sign:=(label_eq hn nz (label hn (v-u))).mp rfl
 apply (nd_eq_iff hn h _).mpr
 simp only [endpoints,mem_insert,mem_singleton]
 rcases sign with sign|sign
 · left
   exact (sub_eq_iff_eq_add.mp sign).trans (add_comm _ _)
 · right
   exact (sub_eq_iff_eq_add.mp sign).trans (by abel)
theorem edges {n m:ℕ} (hn:0 < n) (P:Fin (m+1)→Fin (2*n+1))
   (inj:Function.Injective P) :
   (fun i:Fin m => nd n hn (P i.castSucc) (P i.succ)) =
     (fun i => label hn (P i.succ-P i.castSucc)):=by
 funext i
 apply edge_label hn
 intro eq
 have h:=congrArg Fin.val (inj eq)
 simp at h
theorem avoid {n:ℕ} (hn:0 < n) (D:Finset (Fin n)) {a:Fin (2*n+1)}
   (h:a ∉ PathSwitchCores.signedPalette D):label hn a ∉ D:=by
 have out:=PathSwitchCores.palette_avoid D a h
 intro mem
 have sign:=(label_eq hn out.1 (label hn a)).mp rfl
 exact sign.elim (out.2 _ mem).1 (out.2 _ mem).2
end KzSignedColours
end

section
namespace PathEntranceShift
open Finset
theorem choose {n m:ℕ} (s:Fin m→Fin (2*n+1))
   (Y F:Finset (Fin (2*n+1)))
   (room:(m+1)*Y.card+m*F.card+m^2 < 2*n+1) :
   ∃ z,z ∉ Y∧(∀ i,z+s i ∉ Y∧z+s i ∉ F) ∧
     ∀ i j,z+s i ≠ -(z+s j):=by
 classical
 let vertices:=univ.biUnion (fun i => Y.image (fun a => a-s i))
 let colours:=univ.biUnion (fun i => F.image (fun a => a-s i))
 let equal (i j:Fin m):=univ.filter (fun z:Fin (2*n+1) => z+z= -(s i+s j))
 let opposite:=univ.biUnion (fun i => univ.biUnion (equal i))
 let bad:=Y ∪ vertices ∪ colours ∪ opposite
 have vc:vertices.card≤ m*Y.card:=by
   simpa only [vertices,card_univ,Fintype.card_fin] using
     card_biUnion_le_card_mul (univ:Finset (Fin m))
       (fun i => Y.image (fun a => a-s i)) Y.card (fun _ _ => card_image_le)
 have fc:colours.card≤ m*F.card:=by
   simpa only [colours,card_univ,Fintype.card_fin] using
     card_biUnion_le_card_mul (univ:Finset (Fin m))
       (fun i => F.image (fun a => a-s i)) F.card (fun _ _ => card_image_le)
 have ec (i j:Fin m):(equal i j).card≤ 1:=by
   apply card_le_one.mpr
   intro a ha b hb
   exact KzLeaf.midpoint_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
 have oc:opposite.card≤ m^2:=by
   have row (i:Fin m):(univ.biUnion (equal i)).card≤ m:=by
     simpa using card_biUnion_le_card_mul (univ:Finset (Fin m)) (equal i) 1
       (fun j _ => ec i j)
   simpa only [opposite,card_univ,Fintype.card_fin,pow_two] using
     card_biUnion_le_card_mul (univ:Finset (Fin m))
       (fun i => univ.biUnion (equal i)) m (fun i _ => row i)
 have bc:bad.card≤ (m+1)*Y.card+m*F.card+m^2:=by
   have h₁:=card_union_le Y vertices
   have h₂:=card_union_le (Y ∪ vertices) colours
   have h₃:=card_union_le (Y ∪ vertices ∪ colours) opposite
   dsimp only [bad]
   nlinarith
 obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card
   (s:=bad) (t:=univ) (by simpa using bc.trans_lt room)
 have out:z ∉ Y∧z ∉ vertices∧z ∉ colours∧z ∉ opposite:=by
   simpa only [bad,mem_union,not_or,and_assoc] using hz
 refine ⟨z,out.1,?_,?_⟩
 · intro i
   constructor
   · intro h
     exact out.2.1 (mem_biUnion.mpr ⟨i,mem_univ _,
       mem_image.mpr ⟨z+s i,h,by simp⟩⟩)
   · intro h
     exact out.2.2.1 (mem_biUnion.mpr ⟨i,mem_univ _,
       mem_image.mpr ⟨z+s i,h,by simp⟩⟩)
 · intro i j eq
   apply out.2.2.2
   apply mem_biUnion.mpr
   refine ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
   calc z+z=((z+s i)+(z+s j))-(s i+s j):=by abel
        _=-(s i+s j):=by rw [eq,neg_add_cancel,zero_sub]
end PathEntranceShift
end

section
namespace PathAbsorberEntrance
open Finset KzLeaf KzRandomSwitcher KzSignedColours PathSwitchCores
theorem entrance {n m:ℕ} (hn:0 < n) (c:Fin m ↪ Fin n)
   (u v:Fin (2*n+1)) (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:(m+1)*(X.card+2)+m*(2*(m+D.card)+1)+m^2 < 2*n+1) :
   ∃ (a:Fin (2*n+1)) (y:Fin m ↪ Fin (2*n+1)) (d:Fin m ↪ Fin n),
     a ≠ u∧a ≠ v∧a ∉ X ∧
     (∀ i,y i ≠ u∧y i ≠ a∧y i ≠ v∧y i ∉ X) ∧
     (∀ i,d i ∉ univ.image c ∪ D) ∧
     (∀ i,nd n hn u (y i)=d i∧nd n hn (y i) a=c i):=by
 classical
 let s:Fin m→Fin (2*n+1):=fun i => step (c i)
 let B:=insert u (insert v X)
 let Y:=B.image (fun a => a-u)
 let F:=signedPalette (univ.image c ∪ D)
 have yc:Y.card≤ X.card+2:=by
   have h:=card_image_le (s:=B) (f:=fun a => a-u)
   have h₁:=card_insert_le u (insert v X)
   have h₂:=card_insert_le v X
   dsimp only [Y,B] at *
   omega
 have fc:F.card≤ 2*(m+D.card)+1:=by
   have h:=signedPalette_card (univ.image c ∪ D)
   have h₁:=card_union_le (univ.image c) D
   have h₂:=card_image_le (s:=univ) (f:=c)
   simp only [card_univ,Fintype.card_fin] at h₂
   dsimp only [F]
   omega
 have cap:(m+1)*Y.card+m*F.card+m^2 < 2*n+1:=by
   exact lt_of_le_of_lt (Nat.add_le_add_right
     (Nat.add_le_add (Nat.mul_le_mul_left _ yc) (Nat.mul_le_mul_left _ fc)) _) room
 obtain ⟨z,free,avoid,opposite⟩:=PathEntranceShift.choose s Y F cap
 have outside (b:Fin (2*n+1)) (h:b ∉ Y) :
     u+b ≠ u∧u+b ≠ v∧u+b ∉ X:=by
   have hb:u+b ∉ B:=by
     intro mem
     exact h (mem_image.mpr ⟨u+b,mem,by abel⟩)
   simpa only [B,mem_insert,not_or] using hb
 have si:Function.Injective s:=by
   intro i j eq
   apply c.injective
   exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
 have nz (i:Fin m):z+s i ≠ 0:=(palette_avoid _ _ (avoid i).2).1
 let d:Fin m→Fin n:=fun i => label hn (z+s i)
 have di:Function.Injective d:=by
   intro i j eq
   have h:=(label_signed hn (nz i) (nz j)).mp eq
   rcases h with h|h
   · exact si (add_left_cancel h)
   · exact (opposite i j h).elim
 let y:Fin m→Fin (2*n+1):=fun i => u+(z+s i)
 have yi:Function.Injective y:=by
   intro i j eq
   exact si (add_left_cancel (add_left_cancel eq))
 have ya (i:Fin m):y i ≠ u+z:=by
   intro eq
   have h:s i=0:=add_left_cancel (a:=z) (by simpa only [add_zero] using add_left_cancel eq)
   have hv:=congrArg Fin.val h
   simp [s,step] at hv
 refine ⟨u+z,⟨y,yi⟩,⟨d,di⟩,(outside z free).1,(outside z free).2.1,
   (outside z free).2.2,?_,?_,?_⟩
 · intro i
   exact ⟨(outside _ (avoid i).1).1,ya i,(outside _ (avoid i).1).2.1,
     (outside _ (avoid i).1).2.2⟩
 · intro i
   exact KzSignedColours.avoid hn _ (avoid i).2
 · intro i
   constructor
   · change nd n hn u (u+(z+s i))=label hn (z+s i)
     rw [edge_label hn (outside _ (avoid i).1).1.symm]
     congr 1
     abel
   · apply (nd_eq_iff hn (ya i) (c i)).mpr
     apply mem_insert_of_mem
     apply mem_singleton.mpr
     change u+z=(u+(z+step (c i)))-step (c i)
     abel
end PathAbsorberEntrance
end

section
namespace PathJunctions
open Finset
theorem choose {V:Type*} [Fintype V] [DecidableEq V] (m:ℕ)
   (u v:V) (uv:u ≠ v) (X:Finset V)
   (room:X.card+2+m≤ Fintype.card V) :
   ∃ a:Fin (m+1+1) ↪ V,a 0=u∧a (Fin.last (m+1))=v ∧
     (∀ i:Fin m,a i.castSucc.succ ∉ X) ∧
     (∀ i,a i=u ∨ a i=v ∨ a i ∉ X):=by
 let B:=insert u (insert v X)
 have cap:m≤ (univ \ B).card:=by
   have h₁:=card_insert_le u (insert v X)
   have h₂:=card_insert_le v X
   rw [card_sdiff_of_subset (subset_univ _),card_univ]
   dsimp only [B] at *
   omega
 obtain ⟨S,subset,size⟩:=exists_subset_card_eq cap
 let e:Fin m ≃ S:=(Fintype.equivFinOfCardEq (by simpa using size)).symm
 let f:Fin m→V:=fun i => e i
 have fi:Function.Injective f:=Subtype.val_injective.comp e.injective
 have out (i:Fin m):f i ≠ u∧f i ≠ v∧f i ∉ X:=by
   have h:=(mem_sdiff.mp (subset (e i).property)).2
   simpa only [B,mem_insert,not_or] using h
 let a:Fin (m+1+1)→V:=Fin.cons u (Fin.snoc f v)
 have ai:Function.Injective a:=by
   apply Fin.cons_injective_of_injective
   · simp only [Fin.range_snoc,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
     exact ⟨uv,fun i eq => (out i).1 eq⟩
   · apply Fin.snoc_injective_of_injective fi
     rintro ⟨i,eq⟩
     exact (out i).2.1 eq
 have first:a 0=u:=rfl
 have last:a (Fin.last (m+1))=v:=by simp [a]
 refine ⟨⟨a,ai⟩,first,last,?_,?_⟩
 · intro i
   simpa [a] using (out i).2.2
 · intro i
   induction i using Fin.cases with
   | zero => exact Or.inl first
   | succ i =>
     induction i using Fin.lastCases with
     | last => exact Or.inr (Or.inl last)
     | cast i => exact Or.inr (Or.inr (by simpa [a] using (out i).2.2))
end PathJunctions
end

section
namespace PathSwitchTranslation
open Finset
theorem translate {n:ℕ} (u v t:Fin (2*n+1)) (different:t ≠ v-u)
   (S X F:Finset (Fin (2*n+1)))
   (room:S.card*X.card+2*F.card+1 < 2*n+1) :
   ∃ z,(∀ s∈S,z+s ∉ X)∧z-u ∉ F∧v-(z+t) ∉ F ∧
     z-u ≠ v-(z+t)∧z-u ≠ -(v-(z+t)):=by
 classical
 let vertices:=S.biUnion (fun s => X.image (fun a => a-s))
 let first:=F.image (fun a => u+a)
 let last:=F.image (fun a => v-t-a)
 let equal:=univ.filter (fun z:Fin (2*n+1) => z+z=u+v-t)
 let bad:=vertices ∪ first ∪ last ∪ equal
 have vc:vertices.card≤ S.card*X.card:=by
   apply card_biUnion_le_card_mul
   intro s _
   exact card_image_le
 have fc:first.card≤ F.card:=card_image_le
 have lc:last.card≤ F.card:=card_image_le
 have ec:equal.card≤ 1:=by
   apply card_le_one.mpr
   intro a ha b hb
   exact KzLeaf.midpoint_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
 have bc:bad.card≤ S.card*X.card+2*F.card+1:=by
   have h₁:=card_union_le vertices first
   have h₂:=card_union_le (vertices ∪ first) last
   have h₃:=card_union_le (vertices ∪ first ∪ last) equal
   dsimp only [bad]; omega
 obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card
   (s:=bad) (t:=univ) (by simpa using bc.trans_lt room)
 have out:z ∉ vertices∧z ∉ first∧z ∉ last∧z ∉ equal:=by
   simpa [bad,not_or,and_assoc] using hz
 refine ⟨z,?_,?_,?_,?_,?_⟩
 · intro s hs hx
   apply out.1
   apply mem_biUnion.mpr
   refine ⟨s,hs,mem_image.mpr ⟨z+s,hx,?_⟩⟩
   simp
 · intro h
   apply out.2.1
   exact mem_image.mpr ⟨z-u,h,by abel⟩
 · intro h
   apply out.2.2.1
   exact mem_image.mpr ⟨v-(z+t),h,by abel⟩
 · intro eq
   apply out.2.2.2
   apply mem_filter.mpr
   refine ⟨mem_univ _,?_⟩
   calc z+z=(z-u-(v-(z+t)))+(u+v-t):=by abel
        _=u+v-t:=by rw [eq,sub_self,zero_add]
 · intro eq
   apply different
   apply Eq.symm
   apply sub_eq_zero.mp
   calc v-u-t=(z-u)+(v-(z+t)):=by abel
        _=0:=by rw [eq,neg_add_cancel]
end PathSwitchTranslation
end

section
namespace PathSwitchJoin
open Finset PathSwitchCoordinates PathSwitchCores
def join {G:Type*} [AddCommGroup G] (u v z:G) (P:Fin 6→G):Fin 8→G :=
 Fin.cons u (Fin.snoc (fun i => z+P i) v)
theorem injective {G:Type*} [AddCommGroup G] (u v z:G) (P:Fin 6→G)
   (uv:u ≠ v) (inj:Function.Injective P)
   (left:∀ i,z+P i ≠ u) (right:∀ i,z+P i ≠ v) :
   Function.Injective (join u v z P):=by
 apply Fin.cons_injective_of_injective
 · simp only [Fin.range_snoc,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
   exact ⟨uv,left⟩
 · apply Fin.snoc_injective_of_injective
   · intro i j eq
     exact inj (add_left_cancel eq)
   · rintro ⟨i,eq⟩
     exact right i eq
theorem inner {G:Type*} [AddCommGroup G] (u v z:G) (P:Fin 6→G) (i:Fin 6) :
   join u v z P i.castSucc.succ=z+P i:=by
 simp [join]
theorem increments {G:Type*} [AddCommGroup G] (u v z t:G) (P:Fin 6→G)
   (start:P 0=0) (finish:P 5=t) :
   (fun i:Fin 7 => join u v z P i.succ-join u v z P i.castSucc) =
     Fin.cons (z-u) (Fin.snoc (fun i:Fin 5 => P i.succ-P i.castSucc) (v-(z+t))):=by
 funext i
 fin_cases i
 · change (z+P 0)-u=z-u
   rw [start,add_zero]
 · change (z+P 1)-(z+P 0)=P 1-P 0
   abel
 · change (z+P 2)-(z+P 1)=P 2-P 1
   abel
 · change (z+P 3)-(z+P 2)=P 3-P 2
   abel
 · change (z+P 4)-(z+P 3)=P 4-P 3
   abel
 · change (z+P 5)-(z+P 4)=P 5-P 4
   abel
 · change v-(z+P 5)=v-(z+t)
   rw [finish]
end PathSwitchJoin
end

section
namespace PathSwitchAssembly
open Finset KzLeaf PathSwitchCoordinates PathSwitchCores
open PathSwitchJoin
theorem assemble {n:ℕ} (c₁ c₂:Fin n) (different:c₁ ≠ c₂)
   (u v:Fin (2*n+1)) (uv:u ≠ v)
   (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:12*X.card+8*D.card+100 < 2*n+1) :
   ∃ c k x z,(c=step c₂ ∨ c= -step c₂)∧c=step c₁+k+k ∧
     Function.Injective (join u v z (path (step c₁) k x)) ∧
     Function.Injective (join u v z (alternative (step c₁) k x)) ∧
     (∀ i,z+path (step c₁) k x i ∉ X) ∧
     (∀ i,z+alternative (step c₁) k x i ∉ X) ∧
     (∀ i,PathSwitchCoordinates.increments k x i ∉
       signedPalette (insert c₁ (insert c₂ D))) ∧
     (∀ i j,i ≠ j→PathSwitchCoordinates.increments k x i ≠
       PathSwitchCoordinates.increments k x j ∧
       PathSwitchCoordinates.increments k x i ≠
       -PathSwitchCoordinates.increments k x j) ∧
     z-u ∉ signedPalette (insert c₁ (insert c₂ D)) ∧
     v-(z+(step c₁+k)) ∉ signedPalette (insert c₁ (insert c₂ D)) ∧
     (∀ i,z-u ≠ PathSwitchCoordinates.increments k x i ∧
       z-u ≠ -PathSwitchCoordinates.increments k x i) ∧
     (∀ i,v-(z+(step c₁+k)) ≠ PathSwitchCoordinates.increments k x i ∧
       v-(z+(step c₁+k)) ≠ -PathSwitchCoordinates.increments k x i) ∧
     z-u ≠ v-(z+(step c₁+k))∧z-u ≠ -(v-(z+(step c₁+k))):=by
 classical
 obtain ⟨c,k,x,sign,hk,free,p,q,avoid,rainbow⟩ :=
   coloured c₁ c₂ different (v-u) D (by omega)
 let B:=signedPalette (insert c₁ (insert c₂ D))
 let I:=PathSwitchCoordinates.increments k x
 let S:=univ.image (path (step c₁) k x) ∪ univ.image (alternative (step c₁) k x)
 let Y:=insert u (insert v X)
 let F:=B ∪ univ.image I ∪ univ.image (fun i => -I i)
 have sc:S.card≤ 12:=by
   have h:=card_union_le (univ.image (path (step c₁) k x))
     (univ.image (alternative (step c₁) k x))
   have h₁:=card_image_le (s:=univ) (f:=path (step c₁) k x)
   have h₂:=card_image_le (s:=univ) (f:=alternative (step c₁) k x)
   simp only [card_univ,Fintype.card_fin] at h₁ h₂
   dsimp only [S]; omega
 have yc:Y.card≤ X.card+2:=by
   have h:=card_insert_le u (insert v X)
   have h':=card_insert_le v X
   dsimp only [Y]; omega
 have bc:B.card≤ 2*D.card+5:=by
   have h:=signedPalette_card (insert c₁ (insert c₂ D))
   have h₁:=card_insert_le c₁ (insert c₂ D)
   have h₂:=card_insert_le c₂ D
   dsimp only [B]; omega
 have fc:F.card≤ 2*D.card+13:=by
   have h₁:=card_union_le B (univ.image I)
   have h₂:=card_union_le (B ∪ univ.image I) (univ.image (fun i => -I i))
   have h₃:=card_image_le (s:=univ) (f:=I)
   have h₄:=card_image_le (s:=univ) (f:=fun i => -I i)
   simp only [card_univ,Fintype.card_fin] at h₃ h₄
   dsimp only [F]; omega
 have cap:S.card*Y.card+2*F.card+1 < 2*n+1:=by
   have h:=Nat.mul_le_mul sc yc
   nlinarith
 obtain ⟨z,vertices,left,right,outer,opposite⟩ :=
   PathSwitchTranslation.translate u v (step c₁+k) free S Y F cap
 have vp (i:Fin 6):z+path (step c₁) k x i ∉ Y :=
   vertices _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
 have vq (i:Fin 6):z+alternative (step c₁) k x i ∉ Y :=
   vertices _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
 have unpack (a:Fin (2*n+1)) (h:a ∉ Y):a ≠ u∧a ≠ v∧a ∉ X:=by
   simpa only [Y,mem_insert,not_or] using h
 have outside (a:Fin (2*n+1)) (h:a ∉ F) :
     a ∉ B∧∀ i,a ≠ I i∧a ≠ -I i:=by
   constructor
   · intro hB
     exact h (mem_union_left _ (mem_union_left _ hB))
   · intro i
     constructor
     · intro eq
       exact h (mem_union_left _ (mem_union_right _ (eq ▸ mem_image_of_mem I (mem_univ i))))
     · intro eq
       exact h (mem_union_right _ (eq ▸ mem_image_of_mem (fun j => -I j) (mem_univ i)))
 refine ⟨c,k,x,z,sign,hk,?_,?_,?_,?_,avoid,rainbow,
   (outside _ left).1,(outside _ right).1,(outside _ left).2,(outside _ right).2,outer,opposite⟩
 · exact PathSwitchJoin.injective u v z _ uv p
     (fun i => (unpack _ (vp i)).1) (fun i => (unpack _ (vp i)).2.1)
 · exact PathSwitchJoin.injective u v z _ uv q
     (fun i => (unpack _ (vq i)).1) (fun i => (unpack _ (vq i)).2.1)
 · exact fun i => (unpack _ (vp i)).2.2
 · exact fun i => (unpack _ (vq i)).2.2
end PathSwitchAssembly
end

section
namespace PathSwitchColours
open Finset KzLeaf KzRandomSwitcher PathSwitchCoordinates
open PathSwitchJoin KzSignedColours
theorem joined {n:ℕ} (hn:0 < n) (u v z t:Fin (2*n+1))
   (P:Fin 6→Fin (2*n+1)) (start:P 0=0) (finish:P 5=t)
   (inj:Function.Injective (join u v z P)) :
   (fun i:Fin 7 => nd n hn (join u v z P i.castSucc) (join u v z P i.succ)) =
     Fin.cons (label hn (z-u))
       (Fin.snoc (fun i:Fin 5 => label hn (P i.succ-P i.castSucc))
         (label hn (v-(z+t)))):=by
 rw [KzSignedColours.edges hn _ inj]
 change label hn ∘ (fun i:Fin 7 => join u v z P i.succ-join u v z P i.castSucc)=_
 rw [PathSwitchJoin.increments u v z t P start finish,Fin.comp_cons,Fin.comp_snoc]
 rfl
theorem path_colours {n:ℕ} (hn:0 < n) (c₁:Fin n) (k:Fin (2*n+1))
   (x:Fin (2*n+1) × Fin (2*n+1) × Fin (2*n+1))
   (u v z:Fin (2*n+1))
   (nonzero:∀ i,PathSwitchCoordinates.increments k x i ≠ 0)
   (inj:Function.Injective (join u v z (path (step c₁) k x))) :
   (fun i:Fin 7 => nd n hn (join u v z (path (step c₁) k x) i.castSucc)
     (join u v z (path (step c₁) k x) i.succ)) =
     Fin.cons (label hn (z-u)) (Fin.snoc
       (Fin.cons c₁ (fun i => label hn (PathSwitchCoordinates.increments k x i)))
       (label hn (v-(z+(step c₁+k))))):=by
 rw [joined hn u v z (step c₁+k) _ (by rfl) (by rfl) inj]
 congr 2
 change label hn ∘ (fun i:Fin 5 => path (step c₁) k x i.succ-path (step c₁) k x i.castSucc)=_
 rw [(PathSwitchCoordinates.edges (step c₁) k x).1]
 funext i
 fin_cases i
 · exact label_step hn c₁
 · rfl
 · rfl
 · exact label_neg hn (nonzero 2)
 · exact label_neg hn (nonzero 3)
theorem alternative_colours {n:ℕ} (hn:0 < n) (c₁ c₂:Fin n) (k:Fin (2*n+1))
   (x:Fin (2*n+1) × Fin (2*n+1) × Fin (2*n+1))
   (u v z:Fin (2*n+1))
   (sign:step c₁+k+k=step c₂ ∨ step c₁+k+k= -step c₂)
   (nonzero:∀ i,PathSwitchCoordinates.increments k x i ≠ 0)
   (inj:Function.Injective (join u v z (alternative (step c₁) k x))) :
   (fun i:Fin 7 => nd n hn (join u v z (alternative (step c₁) k x) i.castSucc)
     (join u v z (alternative (step c₁) k x) i.succ)) =
     Fin.cons (label hn (z-u)) (Fin.snoc
       (Fin.cons c₂ (fun i:Fin 4 => label hn (PathSwitchCoordinates.increments k x i.rev)))
       (label hn (v-(z+(step c₁+k))))):=by
 rw [joined hn u v z (step c₁+k) _ (by rfl) (by rfl) inj]
 congr 2
 change label hn ∘ (fun i:Fin 5 => alternative (step c₁) k x i.succ-alternative (step c₁) k x i.castSucc)=_
 rw [(PathSwitchCoordinates.edges (step c₁) k x).2]
 funext i
 fin_cases i
 · change label hn (step c₁+k+k)=c₂
   apply (label_eq hn _ c₂).mpr sign
   rcases sign with h|h
   · rw [h]; intro eq; have hv:=congrArg Fin.val eq; simp [step] at hv
   · rw [h]; intro eq
     have h':=neg_eq_zero.mp eq
     have hv:=congrArg Fin.val h'
     simp [step] at hv
 · rfl
 · rfl
 · exact label_neg hn (nonzero 1)
 · exact label_neg hn (nonzero 0)
end PathSwitchColours
end

section
namespace PathSwitcher
open Finset KzLeaf KzRandomSwitcher PathSwitchCoordinates
open PathSwitchCores PathSwitchJoin KzSignedColours
def sequence {A:Type*} (L c R:A) (J:Fin 4→A):Fin 7→A :=
 Fin.cons L (Fin.snoc (Fin.cons c J) R)
theorem sequence_injective {A:Type*} (L c R:A) (J:Fin 4→A)
   (inj:Function.Injective J) (lc:L ≠ c) (rc:R ≠ c) (lr:L ≠ R)
   (cj:∀ i,c ≠ J i) (lj:∀ i,L ≠ J i) (rj:∀ i,R ≠ J i) :
   Function.Injective (sequence L c R J):=by
 apply Fin.cons_injective_of_injective
 · simp only [Fin.range_snoc,Fin.range_cons,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
   exact ⟨lr,lc,fun i eq => lj i eq.symm⟩
 · apply Fin.snoc_injective_of_injective
   · apply Fin.cons_injective_of_injective
     · rintro ⟨i,eq⟩
       exact cj i eq.symm
     · exact inj
   · simp only [Fin.range_cons,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
     exact ⟨rc,fun i eq => rj i eq.symm⟩
theorem sequence_palette {A:Type*} [DecidableEq A] (L c R:A) (J:Fin 4→A) :
   univ.image (sequence L c R J)=insert c (insert L (insert R (univ.image J))):=by
 ext a
 simp only [mem_insert,mem_image,mem_univ,true_and]
 change (a∈Set.range (sequence L c R J)) ↔ _
 rw [sequence,Fin.range_cons,Fin.range_snoc,Fin.range_cons]
 simp only [Set.mem_insert_iff,Set.mem_range]
 tauto
theorem reverse_palette {A:Type*} [DecidableEq A] (J:Fin 4→A) :
   univ.image (fun i:Fin 4 => J i.rev)=univ.image J:=by
 ext a
 simp only [mem_image,mem_univ,true_and]
 constructor
 · rintro ⟨i,h⟩; exact ⟨i.rev,h⟩
 · rintro ⟨i,h⟩; exact ⟨i.rev,by simpa using h⟩
theorem switcher {n:ℕ} (hn:0 < n) (c₁ c₂:Fin n) (different:c₁ ≠ c₂)
   (u v:Fin (2*n+1)) (uv:u ≠ v)
   (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:12*X.card+8*D.card+100 < 2*n+1) :
   ∃ (P Q:Fin 8→Fin (2*n+1)) (C:Finset (Fin n)),
     Function.Injective P∧Function.Injective Q ∧
     P 0=u∧P 7=v∧Q 0=u∧Q 7=v ∧
     (∀ i:Fin 6,P i.castSucc.succ ∉ X∧Q i.castSucc.succ ∉ X) ∧
     C.card=6∧Disjoint C D∧c₁ ∉ C∧c₂ ∉ C ∧
     Function.Injective (fun i:Fin 7 => nd n hn (P i.castSucc) (P i.succ)) ∧
     Function.Injective (fun i:Fin 7 => nd n hn (Q i.castSucc) (Q i.succ)) ∧
     univ.image (fun i:Fin 7 => nd n hn (P i.castSucc) (P i.succ))=insert c₁ C ∧
     univ.image (fun i:Fin 7 => nd n hn (Q i.castSucc) (Q i.succ))=insert c₂ C:=by
 classical
 obtain ⟨c,k,x,z,sign,hk,p,q,vp,vq,avoid,rainbow,left,right,li,ri,lr,opposite⟩ :=
   PathSwitchAssembly.assemble c₁ c₂ different u v uv X D room
 let I:=PathSwitchCoordinates.increments k x
 let J:Fin 4→Fin n:=fun i => label hn (I i)
 let L:=label hn (z-u)
 let R:=label hn (v-(z+(step c₁+k)))
 let C:=insert L (insert R (univ.image J))
 let P:=join u v z (path (step c₁) k x)
 let Q:=join u v z (alternative (step c₁) k x)
 have nz (i:Fin 4):I i ≠ 0:=(palette_avoid _ _ (avoid i)).1
 have l0:=(palette_avoid _ _ left).1
 have r0:=(palette_avoid _ _ right).1
 have ij:Function.Injective J:=by
   intro i j eq
   by_contra ne
   have h:=(label_signed hn (nz i) (nz j)).mp eq
   exact h.elim (rainbow i j ne).1 (rainbow i j ne).2
 have lJ (i:Fin 4):L ≠ J i:=by
   intro eq
   have h:=(label_signed hn l0 (nz i)).mp eq
   exact h.elim (li i).1 (li i).2
 have rJ (i:Fin 4):R ≠ J i:=by
   intro eq
   have h:=(label_signed hn r0 (nz i)).mp eq
   exact h.elim (ri i).1 (ri i).2
 have lR:L ≠ R:=by
   intro eq
   have h:=(label_signed hn l0 r0).mp eq
   exact h.elim lr opposite
 have jf (i:Fin 4):J i ∉ insert c₁ (insert c₂ D):=KzSignedColours.avoid hn _ (avoid i)
 have lf:L ∉ insert c₁ (insert c₂ D):=KzSignedColours.avoid hn _ left
 have rf:R ∉ insert c₁ (insert c₂ D):=KzSignedColours.avoid hn _ right
 have dis:Disjoint C (insert c₁ (insert c₂ D)):=by
   apply disjoint_left.mpr
   intro a ha hb
   rcases mem_insert.mp ha with rfl|ha
   · exact lf hb
   rcases mem_insert.mp ha with rfl|ha
   · exact rf hb
   obtain ⟨i,_,rfl⟩:=mem_image.mp ha
   exact jf i hb
 have cc:C.card=6:=by
   have rnot:R ∉ univ.image J:=by
     simpa using (fun i eq => rJ i eq.symm:∀ i,J i ≠ R)
   have lnot:L ∉ insert R (univ.image J):=by
     simpa using And.intro lR (fun i eq => lJ i eq.symm:∀ i,J i ≠ L)
   dsimp only [C]
   rw [card_insert_of_notMem lnot,card_insert_of_notMem rnot,card_image_of_injective _ ij]
   simp
 have pc:=PathSwitchColours.path_colours hn c₁ k x u v z nz p
 have qc:=PathSwitchColours.alternative_colours hn c₁ c₂ k x u v z
   (by rwa [← hk]) nz q
 change (fun i:Fin 7 => nd n hn (P i.castSucc) (P i.succ))=sequence L c₁ R J at pc
 change (fun i:Fin 7 => nd n hn (Q i.castSucc) (Q i.succ))=
   sequence L c₂ R (fun i => J i.rev) at qc
 have constraints (c':Fin n) (hc:c'∈insert c₁ (insert c₂ D)) :
     L ≠ c'∧R ≠ c'∧∀ i,c' ≠ J i:=by
   refine ⟨fun eq => lf (eq ▸ hc),fun eq => rf (eq ▸ hc),?_⟩
   intro i eq
   exact jf i (eq ▸ hc)
 have c₁f:=constraints c₁ (mem_insert_self _ _)
 have c₂f:=constraints c₂ (mem_insert_of_mem (mem_insert_self _ _))
 refine ⟨P,Q,C,p,q,rfl,rfl,rfl,rfl,?_,cc,?_,?_,?_,?_,?_,?_,?_⟩
 · intro i
   simpa only [P,Q,PathSwitchJoin.inner] using And.intro (vp i) (vq i)
 · exact dis.mono_right (by intro a h; exact mem_insert_of_mem (mem_insert_of_mem h))
 · intro h; exact disjoint_left.mp dis h (mem_insert_self _ _)
 · intro h; exact disjoint_left.mp dis h (mem_insert_of_mem (mem_insert_self _ _))
 · rw [pc]
   exact sequence_injective L c₁ R J ij c₁f.1 c₁f.2.1 lR c₁f.2.2 lJ rJ
 · rw [qc]
   exact sequence_injective L c₂ R (fun i => J i.rev)
     (ij.comp (fun _ _ h => Fin.rev_injective h)) c₂f.1 c₂f.2.1 lR
     (fun i => c₂f.2.2 i.rev) (fun i => lJ i.rev) (fun i => rJ i.rev)
 · rw [pc,sequence_palette]
 · rw [qc,sequence_palette,reverse_palette]
end PathSwitcher
end

section
namespace PathSwitchPacking
open Finset KzRandomSwitcher
structure Pair (n:ℕ) where
 first:Fin 8→Fin (2*n+1)
 second:Fin 8→Fin (2*n+1)
 palette:Finset (Fin n)
def Pair.vertices {n:ℕ} (g:Pair n):Finset (Fin (2*n+1)) :=
 univ.image (fun i:Fin 6 => g.first i.castSucc.succ) ∪
   univ.image (fun i:Fin 6 => g.second i.castSucc.succ)
structure Pair.Works {n:ℕ} (hn:0 < n) (u v:Fin (2*n+1)) (a b:Fin n)
   (g:Pair n):Prop where
 first_injective:Function.Injective g.first
 second_injective:Function.Injective g.second
 first_start:g.first 0=u
 first_finish:g.first 7=v
 second_start:g.second 0=u
 second_finish:g.second 7=v
 card:g.palette.card=6
 first_fresh:a ∉ g.palette
 second_fresh:b ∉ g.palette
 first_rainbow:Function.Injective (fun i:Fin 7 => nd n hn (g.first i.castSucc) (g.first i.succ))
 second_rainbow:Function.Injective (fun i:Fin 7 => nd n hn (g.second i.castSucc) (g.second i.succ))
 first_colours:univ.image (fun i:Fin 7 => nd n hn (g.first i.castSucc) (g.first i.succ))=insert a g.palette
 second_colours:univ.image (fun i:Fin 7 => nd n hn (g.second i.castSucc) (g.second i.succ))=insert b g.palette
theorem vertices_card {n:ℕ} (g:Pair n):g.vertices.card≤ 12:=by
 have h:=card_union_le (univ.image (fun i:Fin 6 => g.first i.castSucc.succ))
   (univ.image (fun i:Fin 6 => g.second i.castSucc.succ))
 have h₁:=card_image_le (s:=univ) (f:=fun i:Fin 6 => g.first i.castSucc.succ)
 have h₂:=card_image_le (s:=univ) (f:=fun i:Fin 6 => g.second i.castSucc.succ)
 simp only [card_univ,Fintype.card_fin] at h₁ h₂
 dsimp only [Pair.vertices]
 omega
theorem one {n:ℕ} (hn:0 < n) (u v:Fin (2*n+1)) (uv:u ≠ v)
   (a b:Fin n) (ab:a ≠ b) (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:12*X.card+8*D.card+100 < 2*n+1) :
   ∃ g:Pair n,g.Works hn u v a b∧Disjoint g.vertices X∧Disjoint g.palette D:=by
 obtain ⟨P,Q,C,pi,qi,p₀,p₁,q₀,q₁,avoid,cc,cd,ac,bc,pr,qr,pc,qc⟩ :=
   PathSwitcher.switcher hn a b ab u v uv X D room
 refine ⟨⟨P,Q,C⟩,⟨pi,qi,p₀,p₁,q₀,q₁,cc,ac,bc,pr,qr,pc,qc⟩,?_,cd⟩
 apply disjoint_left.mpr
 intro w hw hx
 rcases mem_union.mp hw with hw|hw
 · obtain ⟨i,_,rfl⟩:=mem_image.mp hw
   exact (avoid i).1 hx
 · obtain ⟨i,_,rfl⟩:=mem_image.mp hw
   exact (avoid i).2 hx
theorem pack {n t:ℕ} (hn:0 < n) (u v:Fin t→Fin (2*n+1))
   (a b:Fin t→Fin n) (uv:∀ i,u i ≠ v i) (ab:∀ i,a i ≠ b i)
   (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:12*(X.card+12*t)+8*(D.card+6*t)+100 < 2*n+1) :
   ∃ G:Fin t→Pair n,
     (∀ i,(G i).Works hn (u i) (v i) (a i) (b i) ∧
       Disjoint (G i).vertices X∧Disjoint (G i).palette D) ∧
     Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
       Disjoint (G i).palette (G j).palette):=by
 classical
 obtain ⟨G,ok,apart⟩:=KzSwitcher.pack Pair.vertices Pair.palette 12 6 t
   (fun i g => g.Works hn (u i) (v i) (a i) (b i) ∧
     Disjoint g.vertices X∧Disjoint g.palette D) (by
     intro i Vdone Cdone hv hc
     have vcap:=card_union_le X Vdone
     have ccap:=card_union_le D Cdone
     have vi:=i.isLt
     obtain ⟨g,works,vs,cs⟩:=one hn (u i) (v i) (uv i) (a i) (b i) (ab i)
       (X ∪ Vdone) (D ∪ Cdone) (by omega)
     exact ⟨g,⟨works,vs.mono_right subset_union_left,cs.mono_right subset_union_left⟩,
       vertices_card g,works.card.le,vs.mono_right subset_union_right,cs.mono_right subset_union_right⟩)
 exact ⟨G,fun i => (ok i).1,apart⟩
end PathSwitchPacking
end

section
namespace PathAppend
open Finset
variable {V K:Type*} {l m:ℕ}
def append (P:Fin (l+1)→V) (Q:Fin (m+1)→V):Fin (l+m+1)→V :=
 fun i => Fin.append (fun j:Fin l => P j.castSucc) Q ⟨i.val,by omega⟩
theorem right (P:Fin (l+1)→V) (Q:Fin (m+1)→V) (i:Fin (m+1)) :
   append P Q ⟨l+i.val,by omega⟩=Q i:=by
 exact Fin.append_right (fun j:Fin l => P j.castSucc) Q i
theorem left (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (joint:P (Fin.last l)=Q 0) (i:Fin (l+1)) :
   append P Q ⟨i.val,by omega⟩=P i:=by
 by_cases h:i.val < l
 · exact Fin.append_left (fun j:Fin l => P j.castSucc) Q ⟨i.val,h⟩
 · have hi:i=Fin.last l:=Fin.ext (by simp; omega)
   subst i
   simpa only [Fin.val_last,Fin.val_zero,Nat.add_zero] using (right P Q 0).trans joint.symm
theorem endpoints (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (joint:P (Fin.last l)=Q 0) :
   append P Q 0=P 0∧append P Q (Fin.last (l+m))=Q (Fin.last m):=by
 constructor
 · exact left P Q joint 0
 · exact right P Q (Fin.last m)
theorem injective (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (p:Function.Injective P) (q:Function.Injective Q)
   (separate:∀ i:Fin l,∀ j:Fin (m+1),P i.castSucc ≠ Q j) :
   Function.Injective (append P Q):=by
 have h:=Fin.append_injective_iff.mpr ⟨p.comp (Fin.castSucc_injective l),q,separate⟩
 intro i j eq
 exact Fin.ext (congrArg Fin.val (h eq))
theorem support [DecidableEq V] (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (joint:P (Fin.last l)=Q 0) (i:Fin (l+m+1)) :
   append P Q i∈univ.image P ∪ univ.image Q:=by
 by_cases h:i.val < l
 · have eq:=left P Q joint (⟨i.val,by omega⟩:Fin (l+1))
   rw [show append P Q i=P ⟨i.val,by omega⟩ from eq]
   exact mem_union_left _ (mem_image_of_mem P (mem_univ _))
 · let j:Fin (m+1):=⟨i.val-l,by omega⟩
   have eq:append P Q i=Q j:=by
     convert right P Q j using 1
     congr 1
     apply Fin.ext
     dsimp [j]
     omega
   rw [eq]
   exact mem_union_right _ (mem_image_of_mem Q (mem_univ _))
theorem injective_of_intersection (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (p:Function.Injective P) (q:Function.Injective Q)
   (intersect:∀ i j,P i=Q j→i=Fin.last l) :
   Function.Injective (append P Q):=by
 apply injective P Q p q
 intro i j eq
 have h:=congrArg Fin.val (intersect i.castSucc j eq)
 simp only [Fin.val_castSucc,Fin.val_last] at h
 omega
theorem colours (c:V→V→K) (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (joint:P (Fin.last l)=Q 0) :
   (fun i:Fin (l+m) => c (append P Q i.castSucc) (append P Q i.succ)) =
     Fin.append (fun i:Fin l => c (P i.castSucc) (P i.succ))
       (fun i:Fin m => c (Q i.castSucc) (Q i.succ)):=by
 funext i
 refine Fin.addCases (fun j => ?_) (fun j => ?_) i
 · rw [Fin.append_left]
   have a:=left P Q joint j.castSucc
   have b:=left P Q joint j.succ
   simp only [Fin.val_castSucc,Fin.val_succ] at a b
   change c (append P Q ⟨j.val,by omega⟩) (append P Q ⟨j.val+1,by omega⟩)=_
   rw [a,b]
 · rw [Fin.append_right]
   have a:=right P Q j.castSucc
   have b:=right P Q j.succ
   simp only [Fin.val_castSucc,Fin.val_succ] at a b
   change c (append P Q ⟨l+j.val,by omega⟩) (append P Q ⟨l+j.val+1,by omega⟩)=_
   rw [a]
   simpa only [Nat.add_assoc] using congrArg (c (Q j.castSucc)) b
theorem colour_image [DecidableEq K] (c:V→V→K)
   (P:Fin (l+1)→V) (Q:Fin (m+1)→V) (joint:P (Fin.last l)=Q 0) :
   univ.image (fun i:Fin (l+m) => c (append P Q i.castSucc) (append P Q i.succ)) =
     univ.image (fun i:Fin l => c (P i.castSucc) (P i.succ)) ∪
     univ.image (fun i:Fin m => c (Q i.castSucc) (Q i.succ)):=by
 rw [colours c P Q joint]
 ext a
 simp only [mem_union,mem_image,mem_univ,true_and]
 constructor
 · rintro ⟨i,eq⟩
   revert eq
   refine Fin.addCases (fun j => ?_) (fun j => ?_) i
   · intro eq; exact Or.inl ⟨j,by simpa using eq⟩
   · intro eq; exact Or.inr ⟨j,by simpa using eq⟩
 · rintro (⟨i,eq⟩|⟨i,eq⟩)
   · exact ⟨i.castAdd m,by simpa using eq⟩
   · exact ⟨i.natAdd l,by simpa using eq⟩
theorem rainbow (c:V→V→K) (P:Fin (l+1)→V) (Q:Fin (m+1)→V)
   (joint:P (Fin.last l)=Q 0)
   (p:Function.Injective (fun i:Fin l => c (P i.castSucc) (P i.succ)))
   (q:Function.Injective (fun i:Fin m => c (Q i.castSucc) (Q i.succ)))
   (separate:∀ i:Fin l,∀ j:Fin m,c (P i.castSucc) (P i.succ) ≠ c (Q j.castSucc) (Q j.succ)) :
   Function.Injective (fun i:Fin (l+m) => c (append P Q i.castSucc) (append P Q i.succ)):=by
 rw [colours c P Q joint]
 exact Fin.append_injective_iff.mpr ⟨p,q,separate⟩
end PathAppend
end

section
namespace PathChain
open Finset PathAppend
theorem union_last {A:Type*} [DecidableEq A] {t:ℕ} (S:Fin (t+1)→Finset A) :
   (univ.biUnion (fun i:Fin t => S i.castSucc)) ∪ S (Fin.last t)=univ.biUnion S:=by
 ext a
 simp only [mem_union,mem_biUnion,mem_univ,true_and]
 constructor
 · rintro (⟨i,h⟩|h)
   · exact ⟨i.castSucc,h⟩
   · exact ⟨Fin.last t,h⟩
 · rintro ⟨i,h⟩
   induction i using Fin.lastCases with
   | last => exact Or.inr h
   | cast i => exact Or.inl ⟨i,h⟩
theorem chain {V K:Type*} [DecidableEq V] [DecidableEq K] (c:V→V→K)
   (k t:ℕ) (a:Fin (t+1) ↪ V) (P:Fin t→Fin (k+1)→V)
   (W:Fin t→Finset V)
   (inj:∀ i,Function.Injective (P i))
   (start:∀ i,P i 0=a i.castSucc) (finish:∀ i,P i (Fin.last k)=a i.succ)
   (cover:∀ i j,P i j=a i.castSucc ∨ P i j=a i.succ ∨ P i j∈W i)
   (fresh:∀ i,Disjoint (W i) (univ.image a))
   (apart:Pairwise (fun i j => Disjoint (W i) (W j)))
   (rainbow:∀ i,Function.Injective (fun j:Fin k => c (P i j.castSucc) (P i j.succ)))
   (palettes:Pairwise (fun i j =>
     Disjoint (univ.image (fun s:Fin k => c (P i s.castSucc) (P i s.succ)))
       (univ.image (fun s:Fin k => c (P j s.castSucc) (P j s.succ))))) :
   ∃ R:Fin (k*t+1)→V,Function.Injective R∧R 0=a 0 ∧
     R (Fin.last (k*t))=a (Fin.last t) ∧
     (∀ j,R j∈univ.image a ∪ univ.biUnion W) ∧
     Function.Injective (fun j:Fin (k*t) => c (R j.castSucc) (R j.succ)) ∧
     univ.image (fun j:Fin (k*t) => c (R j.castSucc) (R j.succ)) =
       univ.biUnion (fun i => univ.image (fun j:Fin k => c (P i j.castSucc) (P i j.succ))):=by
 induction t with
 | zero =>
   simp only [Nat.mul_zero] at ⊢
   refine ⟨fun _ => a 0,?_,rfl,?_,?_,?_,?_⟩
   · intro i j _; apply Fin.ext; omega
   · rfl
   · intro j
     exact mem_union_left _ (mem_image_of_mem a (mem_univ 0))
   · intro i; exact i.elim0
   · simp
 | succ t ih =>
   let a':Fin (t+1) ↪ V:=⟨fun i => a i.castSucc,a.injective.comp (Fin.castSucc_injective _)⟩
   have subset:univ.image a' ⊆ univ.image a:=by
     intro x hx
     obtain ⟨i,_,rfl⟩:=mem_image.mp hx
     exact mem_image_of_mem a (mem_univ i.castSucc)
   obtain ⟨R,ri,r₀,r₁,rs,rr,rc⟩:=ih a' (fun i => P i.castSucc) (fun i => W i.castSucc)
     (fun i => inj i.castSucc) (fun i => start i.castSucc)
     (fun i => by simpa only [a',Function.Embedding.coeFn_mk,Fin.castSucc_succ] using finish i.castSucc)
     (fun i j => by simpa only [a',Function.Embedding.coeFn_mk,Fin.castSucc_succ] using cover i.castSucc j)
     (fun i => (fresh i.castSucc).mono_right subset)
     (fun i j ne => apart (fun eq => ne (Fin.castSucc_injective _ eq)))
     (fun i => rainbow i.castSucc)
     (fun i j ne => palettes (fun eq => ne (Fin.castSucc_injective _ eq)))
   let last:=Fin.last t
   have joint:R (Fin.last (k*t))=P last 0:=r₁.trans (start last).symm
   have intersection (i:Fin (k*t+1)) (j:Fin (k+1)) (eq:R i=P last j):i=Fin.last (k*t):=by
     rcases cover last j with h|h|h
     · exact ri (eq.trans (h.trans r₁.symm))
     · have mem:=rs i
       rcases mem_union.mp mem with mem|mem
       · obtain ⟨l,_,hl⟩:=mem_image.mp mem
         have idx:=a.injective (hl.trans (eq.trans h))
         have val:=congrArg Fin.val idx
         simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_last,last] at val
         omega
       · obtain ⟨l,_,hl⟩:=mem_biUnion.mp mem
         exact (disjoint_left.mp (fresh l.castSucc) hl
           (eq.symm ▸ h.symm ▸ mem_image_of_mem a (mem_univ last.succ))).elim
     · rcases mem_union.mp (rs i) with mem|mem
       · exact (disjoint_left.mp (fresh last) h (eq ▸ subset mem)).elim
       · obtain ⟨l,_,hl⟩:=mem_biUnion.mp mem
         exact (disjoint_left.mp (apart (Fin.castSucc_ne_last l)) hl (eq.symm ▸ h)).elim
   have colours_apart (i:Fin (k*t)) (j:Fin k) :
       c (R i.castSucc) (R i.succ) ≠ c (P last j.castSucc) (P last j.succ):=by
     intro eq
     have mem:c (R i.castSucc) (R i.succ)∈univ.biUnion
         (fun l:Fin t => univ.image (fun j:Fin k => c (P l.castSucc j.castSucc) (P l.castSucc j.succ))) :=
       rc ▸ mem_image_of_mem _ (mem_univ i)
     obtain ⟨l,_,hl⟩:=mem_biUnion.mp mem
     exact disjoint_left.mp (palettes (Fin.castSucc_ne_last l)) hl
       (eq.symm ▸ mem_image_of_mem _ (mem_univ j))
   rw [Nat.mul_succ]
   refine ⟨append R (P last),injective_of_intersection R (P last) ri (inj last) intersection,
     (endpoints R (P last) joint).1.trans r₀,?_,?_,?_,?_⟩
   · exact (endpoints R (P last) joint).2.trans (finish last)
   · intro j
     rcases mem_union.mp (support R (P last) joint j) with h|h
     · obtain ⟨i,_,eq⟩:=mem_image.mp h
       rw [← eq]
       rcases mem_union.mp (rs i) with h|h
       · exact mem_union_left _ (subset h)
       · obtain ⟨l,_,hl⟩:=mem_biUnion.mp h
         exact mem_union_right _ (mem_biUnion.mpr ⟨l.castSucc,mem_univ _,hl⟩)
     · obtain ⟨i,_,eq⟩:=mem_image.mp h
       rw [← eq]
       rcases cover last i with h|h|h
       · exact mem_union_left _ (h.symm ▸ mem_image_of_mem a (mem_univ last.castSucc))
       · exact mem_union_left _ (h.symm ▸ mem_image_of_mem a (mem_univ last.succ))
       · exact mem_union_right _ (mem_biUnion.mpr ⟨last,mem_univ _,h⟩)
   · exact PathAppend.rainbow c R (P last) joint rr (rainbow last) colours_apart
   · rw [colour_image c R (P last) joint,rc]
     exact union_last (fun i => univ.image (fun j:Fin k => c (P i j.castSucc) (P i j.succ)))
end PathChain
end

section
namespace PathSwitchSelection
open Finset KzRandomSwitcher PathSwitchPacking
def select {n t:ℕ} (G:Fin t→Pair n) (j:Fin (t+1)) (i:Fin t) :
   Fin 8→Fin (2*n+1):=if i.castSucc < j then (G i).first else (G i).second
theorem first_cover {n:ℕ} {hn:0 < n} {u v:Fin (2*n+1)} {a b:Fin n}
   {g:Pair n} (w:g.Works hn u v a b) (i:Fin 8) :
   g.first i=u ∨ g.first i=v ∨ g.first i∈g.vertices:=by
 induction i using Fin.cases with
 | zero => exact Or.inl w.first_start
 | succ i =>
   induction i using Fin.lastCases with
   | last => exact Or.inr (Or.inl w.first_finish)
   | cast i => exact Or.inr (Or.inr (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
theorem second_cover {n:ℕ} {hn:0 < n} {u v:Fin (2*n+1)} {a b:Fin n}
   {g:Pair n} (w:g.Works hn u v a b) (i:Fin 8) :
   g.second i=u ∨ g.second i=v ∨ g.second i∈g.vertices:=by
 induction i using Fin.cases with
 | zero => exact Or.inl w.second_start
 | succ i =>
   induction i using Fin.lastCases with
   | last => exact Or.inr (Or.inl w.second_finish)
   | cast i => exact Or.inr (Or.inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
theorem selected {n t:ℕ} (hn:0 < n) (a:Fin (t+1)→Fin (2*n+1))
   (d:Fin (t+1)→Fin n) (G:Fin t→Pair n)
   (works:∀ i,(G i).Works hn (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ))
   (j:Fin (t+1)) (i:Fin t) :
   Function.Injective (select G j i)∧select G j i 0=a i.castSucc ∧
     select G j i 7=a i.succ ∧
     (∀ s,select G j i s=a i.castSucc ∨ select G j i s=a i.succ ∨ select G j i s∈(G i).vertices) ∧
     Function.Injective (fun s:Fin 7 => nd n hn (select G j i s.castSucc) (select G j i s.succ)) ∧
     univ.image (fun s:Fin 7 => nd n hn (select G j i s.castSucc) (select G j i s.succ))=
       insert (d (j.succAbove i)) (G i).palette:=by
 by_cases h:i.castSucc < j
 · simp only [select,h,if_true,Fin.succAbove_of_castSucc_lt _ _ h]
   exact ⟨(works i).first_injective,(works i).first_start,(works i).first_finish,
     first_cover (works i),(works i).first_rainbow,(works i).first_colours⟩
 · simp only [select,h,if_false,Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
   exact ⟨(works i).second_injective,(works i).second_start,(works i).second_finish,
     second_cover (works i),(works i).second_rainbow,(works i).second_colours⟩
theorem image_omit {A:Type*} [DecidableEq A] {t:ℕ} (d:Fin (t+1) ↪ A) (j:Fin (t+1)) :
   univ.image (fun i:Fin t => d (j.succAbove i))=(univ.image d).erase (d j):=by
 ext a
 constructor
 · intro h
   obtain ⟨i,_,rfl⟩:=mem_image.mp h
   exact mem_erase.mpr ⟨fun eq => Fin.succAbove_ne j i (d.injective eq),mem_image_of_mem d (mem_univ _)⟩
 · intro h
   obtain ⟨i,_,eq⟩:=mem_image.mp (mem_erase.mp h).2
   have ij:i ≠ j:=fun e => (mem_erase.mp h).1 (eq.symm.trans (congrArg d e))
   obtain ⟨s,hs⟩:=Fin.exists_succAbove_eq ij
   exact mem_image.mpr ⟨s,mem_univ _,(congrArg d hs).trans eq⟩
theorem palette_union {A:Type*} [DecidableEq A] {t:ℕ} (d:Fin (t+1) ↪ A)
   (C:Fin t→Finset A) (j:Fin (t+1)) :
   univ.biUnion (fun i => insert (d (j.succAbove i)) (C i)) =
     (univ.biUnion C) ∪ (univ.image d).erase (d j):=by
 rw [← image_omit d j]
 ext a
 simp only [mem_biUnion,mem_union,mem_insert,mem_image,mem_univ,true_and]
 constructor
 · rintro ⟨i,h|h⟩
   · exact Or.inr ⟨i,h.symm⟩
   · exact Or.inl ⟨i,h⟩
 · rintro (⟨i,h⟩|⟨i,h⟩)
   · exact ⟨i,Or.inr h⟩
   · exact ⟨i,Or.inl h.symm⟩
theorem chain {n t:ℕ} (hn:0 < n) (a:Fin (t+1) ↪ Fin (2*n+1))
   (d:Fin (t+1) ↪ Fin n) (G:Fin t→Pair n)
   (works:∀ i,(G i).Works hn (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ))
   (freshV:∀ i,Disjoint (G i).vertices (univ.image a))
   (freshC:∀ i,Disjoint (G i).palette (univ.image d))
   (apart:Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
     Disjoint (G i).palette (G j).palette)) (j:Fin (t+1)) :
   ∃ R:Fin (7*t+1)→Fin (2*n+1),Function.Injective R∧R 0=a 0 ∧
     R (Fin.last (7*t))=a (Fin.last t) ∧
     (∀ s,R s∈univ.image a ∪ univ.biUnion (fun i => (G i).vertices)) ∧
     Function.Injective (fun s:Fin (7*t) => nd n hn (R s.castSucc) (R s.succ)) ∧
     univ.image (fun s:Fin (7*t) => nd n hn (R s.castSucc) (R s.succ)) =
       (univ.biUnion (fun i => (G i).palette)) ∪ (univ.image d).erase (d j):=by
 have h:=selected hn a d G works j
 have sep:Pairwise (fun i l =>
     Disjoint (univ.image (fun s:Fin 7 => nd n hn (select G j i s.castSucc) (select G j i s.succ)))
       (univ.image (fun s:Fin 7 => nd n hn (select G j l s.castSucc) (select G j l s.succ)))):=by
   intro i l ne
   rw [(h i).2.2.2.2.2,(h l).2.2.2.2.2]
   apply disjoint_left.mpr
   intro b hi hl
   rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hl with hl|hl
   · exact ne (Fin.succAbove_right_injective (d.injective (hi.symm.trans hl)))
   · exact disjoint_left.mp (freshC l) hl (hi.symm ▸ mem_image_of_mem d (mem_univ _))
   · exact disjoint_left.mp (freshC i) hi (hl.symm ▸ mem_image_of_mem d (mem_univ _))
   · exact disjoint_left.mp (apart ne).2 hi hl
 obtain ⟨R,ri,r₀,r₁,rs,rr,rc⟩:=PathChain.chain (nd n hn) 7 t a (select G j)
   (fun i => (G i).vertices) (fun i => (h i).1) (fun i => (h i).2.1)
   (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1) freshV
   (fun _ _ ne => (apart ne).1) (fun i => (h i).2.2.2.2.1) sep
 refine ⟨R,ri,r₀,r₁,rs,rr,?_⟩
 rw [rc]
 calc
   _=univ.biUnion (fun i => insert (d (j.succAbove i)) (G i).palette):=by
     apply biUnion_congr rfl
     intro i _
     exact (h i).2.2.2.2.2
   _=_:=palette_union d (fun i => (G i).palette) j
theorem common_palette_card {n t:ℕ} (G:Fin t→Pair n)
   (size:∀ i,(G i).palette.card=6)
   (apart:Pairwise (fun i j => Disjoint (G i).palette (G j).palette)) :
   (univ.biUnion (fun i => (G i).palette)).card=6*t:=by
 rw [card_biUnion (fun _ _ _ _ ne => apart ne)]
 simp [size,Nat.mul_comm]
end PathSwitchSelection
end

section
namespace PathAbsorberData
open Finset KzRandomSwitcher PathSwitchPacking
theorem prepare {n:ℕ} (hn:0 < n) (c:Fin 100 ↪ Fin n)
   (u v:Fin (2*n+1)) (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:101*X.card+200*D.card+40000 < 2*n+1) :
   ∃ (a:Fin (2*n+1)) (y:Fin 100 ↪ Fin (2*n+1)) (d:Fin 100 ↪ Fin n)
     (b:Fin 100 ↪ Fin (2*n+1)) (G:Fin 99→Pair n),
     a ≠ u∧a ≠ v∧a ∉ X ∧
     (∀ i,y i ≠ u∧y i ≠ a∧y i ≠ v∧y i ∉ X) ∧
     (∀ i,d i ∉ univ.image c ∪ D) ∧
     (∀ i,nd n hn u (y i)=d i∧nd n hn (y i) a=c i) ∧
     b 0=a∧b 99=v ∧
     (∀ i,b i=a ∨ b i=v ∨ b i ∉ X ∪ univ.image y ∪ {u}) ∧
     (∀ i,(G i).Works hn (b i.castSucc) (b i.succ) (d i.castSucc) (d i.succ) ∧
       Disjoint (G i).vertices (X ∪ univ.image y ∪ {u} ∪ univ.image b) ∧
       Disjoint (G i).palette (univ.image c ∪ D ∪ univ.image d)) ∧
     Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
       Disjoint (G i).palette (G j).palette):=by
 classical
 obtain ⟨a,y,d,au,av,ax,ys,ds,edges⟩ :=
   PathAbsorberEntrance.entrance hn c u v X D (by omega)
 let Z:=X ∪ univ.image y ∪ {u}
 have zc:Z.card≤ X.card+101:=by
   have h₁:=card_union_le X (univ.image y)
   have h₂:=card_union_le (X ∪ univ.image y) {u}
   have h₃:=card_image_le (s:=univ) (f:=y)
   simp only [card_univ,Fintype.card_fin,card_singleton] at h₂ h₃
   dsimp only [Z]
   omega
 obtain ⟨b,b₀,b₁,_,bs⟩:=PathJunctions.choose 98 a v av Z (by
   simp only [Fintype.card_fin]
   omega)
 have vc:(Z ∪ univ.image b).card≤ X.card+201:=by
   have h₁:=card_union_le Z (univ.image b)
   have h₂:=card_image_le (s:=univ) (f:=b)
   simp only [card_univ,Fintype.card_fin] at h₂
   omega
 have cc:(univ.image c ∪ D ∪ univ.image d).card≤ D.card+200:=by
   have h₁:=card_union_le (univ.image c) D
   have h₂:=card_union_le (univ.image c ∪ D) (univ.image d)
   have h₃:=card_image_le (s:=univ) (f:=c)
   have h₄:=card_image_le (s:=univ) (f:=d)
   simp only [card_univ,Fintype.card_fin] at h₃ h₄
   omega
 have adjacent {A:Type} (f:Fin 100 ↪ A) (i:Fin 99):f i.castSucc ≠ f i.succ:=by
   intro eq
   have h:=congrArg Fin.val (f.injective eq)
   simp at h
 obtain ⟨G,works,apart⟩:=PathSwitchPacking.pack hn
   (fun i:Fin 99 => b i.castSucc) (fun i => b i.succ)
   (fun i => d i.castSucc) (fun i => d i.succ) (adjacent b) (adjacent d)
   (Z ∪ univ.image b) (univ.image c ∪ D ∪ univ.image d) (by nlinarith only [vc,cc,room])
 exact ⟨a,y,d,b,G,au,av,ax,ys,ds,edges,b₀,b₁,bs,works,apart⟩
end PathAbsorberData
end

section
namespace KzTwoEdgePath
open Finset
def path {V:Type*} (u w v:V):Fin 3→V:=![u,w,v]
theorem injective {V:Type*} (u w v:V) (uw:u ≠ w) (wv:w ≠ v) (uv:u ≠ v) :
   Function.Injective (path u w v):=by
 intro i j eq
 fin_cases i <;> fin_cases j <;> simp_all [path]
theorem cover {V:Type*} (u w v:V) (i:Fin 3) :
   path u w v i=u ∨ path u w v i=w ∨ path u w v i=v:=by
 fin_cases i <;> simp [path]
theorem colours {V K:Type*} (c:V→V→K) (u w v:V) :
   (fun i:Fin 2 => c (path u w v i.castSucc) (path u w v i.succ))=![c u w,c w v]:=by
 funext i
 fin_cases i <;> rfl
theorem rainbow {V K:Type*} (c:V→V→K) (u w v:V) (ne:c u w ≠ c w v) :
   Function.Injective (fun i:Fin 2 => c (path u w v i.castSucc) (path u w v i.succ)):=by
 rw [colours]
 intro i j eq
 fin_cases i <;> fin_cases j <;> simp_all
theorem palette {V K:Type*} [DecidableEq K] (c:V→V→K) (u w v:V) :
   univ.image (fun i:Fin 2 => c (path u w v i.castSucc) (path u w v i.succ))={c u w,c w v}:=by
 rw [colours]
 ext a
 constructor
 · intro h
   obtain ⟨i,_,rfl⟩:=mem_image.mp h
   fin_cases i <;> simp
 · intro h
   rcases mem_insert.mp h with h|h
   · exact mem_image.mpr ⟨0,mem_univ _,h.symm⟩
   · exact mem_image.mpr ⟨1,mem_univ _,(mem_singleton.mp h).symm⟩
end KzTwoEdgePath
end

section
namespace PathEntranceCompletion
open Finset PathAppend
theorem complete {V K:Type*} [DecidableEq V] [DecidableEq K] {l:ℕ}
   (colour:V→V→K) (u w a v:V) (R:Fin (l+1)→V)
   (ri:Function.Injective R) (r₀:R 0=a) (r₁:R (Fin.last l)=v)
   (uw:u ≠ w) (wa:w ≠ a) (ua:u ≠ a)
   (avoid:∀ i,R i ≠ u∧R i ≠ w)
   (c d:K) (U A:Finset K) (da:d∈A) (du:d ∉ U) (fresh:c ∉ U ∪ A)
   (left:colour u w=d) (right:colour w a=c)
   (rr:Function.Injective (fun i:Fin l => colour (R i.castSucc) (R i.succ)))
   (rc:univ.image (fun i:Fin l => colour (R i.castSucc) (R i.succ))=U ∪ A.erase d) :
   ∃ P:Fin (2+l+1)→V,Function.Injective P∧P 0=u∧P (Fin.last (2+l))=v ∧
     (∀ i,P i=u ∨ P i=w ∨ ∃ j,P i=R j) ∧
     Function.Injective (fun i:Fin (2+l) => colour (P i.castSucc) (P i.succ)) ∧
     univ.image (fun i:Fin (2+l) => colour (P i.castSucc) (P i.succ))=insert c (U ∪ A):=by
 let E:=KzTwoEdgePath.path u w a
 have ei:Function.Injective E:=KzTwoEdgePath.injective u w a uw wa ua
 have joint:E (Fin.last 2)=R 0:=r₀.symm
 have dc:d ≠ c:=by
   intro eq
   exact fresh (mem_union_right _ (eq ▸ da))
 have er:Function.Injective (fun i:Fin 2 => colour (E i.castSucc) (E i.succ)) :=
   KzTwoEdgePath.rainbow colour u w a (by rwa [left,right])
 have ec:univ.image (fun i:Fin 2 => colour (E i.castSucc) (E i.succ))={d,c}:=by
   rw [KzTwoEdgePath.palette,left,right]
 have sep (i:Fin 2) (j:Fin (l+1)):E i.castSucc ≠ R j:=by
   fin_cases i
   · exact (avoid j).1.symm
   · exact (avoid j).2.symm
 have different (i:Fin 2) (j:Fin l) :
     colour (E i.castSucc) (E i.succ) ≠ colour (R j.castSucc) (R j.succ):=by
   intro eq
   have he:colour (R j.castSucc) (R j.succ)∈({d,c}:Finset K) :=
     eq ▸ ec ▸ mem_image_of_mem _ (mem_univ i)
   have hr:colour (R j.castSucc) (R j.succ)∈U ∪ A.erase d :=
     rc ▸ mem_image_of_mem _ (mem_univ j)
   rcases mem_insert.mp he with h|h
   · rw [h] at hr
     exact (mem_union.mp hr).elim du (fun mem => (mem_erase.mp mem).1 rfl)
   · have h':=mem_singleton.mp h
     rw [h'] at hr
     exact fresh ((mem_union.mp hr).elim (mem_union_left _) (fun mem => mem_union_right _ (mem_erase.mp mem).2))
 refine ⟨append E R,PathAppend.injective E R ei ri sep,
   (endpoints E R joint).1,(endpoints E R joint).2.trans r₁,?_,
   PathAppend.rainbow colour E R joint er rr different,?_⟩
 · intro i
   rcases mem_union.mp (support E R joint i) with h|h
   · obtain ⟨j,_,eq⟩:=mem_image.mp h
     rcases KzTwoEdgePath.cover u w a j with h|h|h
     · exact Or.inl (eq.symm.trans h)
     · exact Or.inr (Or.inl (eq.symm.trans h))
     · exact Or.inr (Or.inr ⟨0,eq.symm.trans (h.trans r₀.symm)⟩)
   · obtain ⟨j,_,eq⟩:=mem_image.mp h
     exact Or.inr (Or.inr ⟨j,eq.symm⟩)
 · rw [colour_image colour E R joint,ec,rc]
   ext b
   simp only [mem_union,mem_insert,mem_singleton,mem_erase]
   constructor
   · rintro ((h|h)|(h|⟨_,h⟩))
     · exact Or.inr (Or.inr (h.symm ▸ da))
     · exact Or.inl h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr h)
   · rintro (h|(h|h))
     · exact Or.inl (Or.inr h)
     · exact Or.inr (Or.inl h)
     · by_cases eq:b=d
       · exact Or.inl (Or.inl eq)
       · exact Or.inr (Or.inr ⟨eq,h⟩)
end PathEntranceCompletion
end

section
namespace PathAbsorber
open Finset KzRandomSwitcher PathSwitchPacking
set_option maxRecDepth 8192 in
theorem absorber {n:ℕ} (hn:0 < n) (c:Fin 100 ↪ Fin n)
   (u v:Fin (2*n+1)) (uv:u ≠ v)
   (X:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:101*X.card+200*D.card+40000 < 2*n+1) :
   ∃ (C:Finset (Fin n)) (U:Finset (Fin (2*n+1))),
     C.card=694∧Disjoint C (univ.image c ∪ D)∧U.card≤ 1500 ∧
     Disjoint U (insert u (insert v X)) ∧
     ∀ j:Fin 100,∃ P:Fin 696→Fin (2*n+1),Function.Injective P ∧
       P 0=u∧P 695=v∧(∀ i:Fin 694,P i.castSucc.succ∈U) ∧
       Function.Injective (fun i:Fin 695 => nd n hn (P i.castSucc) (P i.succ)) ∧
       univ.image (fun i:Fin 695 => nd n hn (P i.castSucc) (P i.succ))=insert (c j) C:=by
 classical
 obtain ⟨a,y,d,b,G,au,av,ax,ys,ds,edge,b₀,b₁,bs,works,apart⟩ :=
   PathAbsorberData.prepare hn c u v X D room
 let A:=univ.image d
 let B:=univ.biUnion (fun i => (G i).palette)
 let W:=univ.biUnion (fun i => (G i).vertices)
 let C:=A ∪ B
 let raw:=insert u (univ.image y ∪ univ.image b ∪ W)
 let U:=raw \ {u,v}
 have bf:Disjoint B (univ.image c ∪ D ∪ A):=by
   apply disjoint_left.mpr
   intro z hz hd
   obtain ⟨i,_,hi⟩:=mem_biUnion.mp hz
   exact disjoint_left.mp (works i).2.2 hi hd
 have af:Disjoint A (univ.image c ∪ D):=by
   apply disjoint_left.mpr
   intro z hz hd
   obtain ⟨i,_,rfl⟩:=mem_image.mp hz
   exact ds i hd
 have cf:Disjoint C (univ.image c ∪ D) :=
   disjoint_union_left.mpr ⟨af,bf.mono_right subset_union_left⟩
 have cc:C.card=694:=by
   have bc:=PathSwitchSelection.common_palette_card G
     (fun i => (works i).1.card) (fun _ _ ne => (apart ne).2)
   dsimp only [C]
   rw [card_union_of_disjoint (bf.mono_right subset_union_right).symm,
     card_image_of_injective _ d.injective,card_univ,Fintype.card_fin]
   dsimp only [B] at *
   omega
 have wc:W.card≤ 99*12:=by
   simpa only [W,card_univ,Fintype.card_fin] using card_biUnion_le_card_mul
     (univ:Finset (Fin 99)) (fun i => (G i).vertices) 12 (fun i _ => vertices_card (G i))
 have uc:U.card≤ 1500:=by
   have h₁:=card_image_le (s:=univ) (f:=y)
   have h₂:=card_image_le (s:=univ) (f:=b)
   have h₃:=card_union_le (univ.image y) (univ.image b)
   have h₄:=card_union_le (univ.image y ∪ univ.image b) W
   have h₅:=card_insert_le u (univ.image y ∪ univ.image b ∪ W)
   have h₆:U.card≤ raw.card:=card_le_card sdiff_subset
   simp only [card_univ,Fintype.card_fin] at h₁ h₂
   dsimp only [raw] at h₆
   omega
 have uf:Disjoint U (insert u (insert v X)):=by
   apply disjoint_left.mpr
   intro z hz hx
   have notpair:z ≠ u∧z ≠ v:=by
     simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp hz).2
   have zx:z∈X:=by
     rcases mem_insert.mp hx with h|h
     · exact (notpair.1 h).elim
     rcases mem_insert.mp h with h|h
     · exact (notpair.2 h).elim
     · exact h
   rcases mem_insert.mp (mem_sdiff.mp hz).1 with h|h
   · exact notpair.1 h
   rcases mem_union.mp h with h|h
   · rcases mem_union.mp h with h|h
     · obtain ⟨i,_,rfl⟩:=mem_image.mp h
       exact (ys i).2.2.2 zx
     · obtain ⟨i,_,rfl⟩:=mem_image.mp h
       rcases bs i with h|h|h
       · exact ax (h ▸ zx)
       · exact notpair.2 h
       · exact h (mem_union_left _ (mem_union_left _ zx))
   · obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
     exact disjoint_left.mp (works i).2.1 hi
       (mem_union_left _ (mem_union_left _ (mem_union_left _ zx)))
 have bclean (i:Fin 100):b i ≠ u∧∀ j,b i ≠ y j:=by
   rcases bs i with h|h|h
   · rw [h]
     exact ⟨au,fun j => (ys j).2.1.symm⟩
   · rw [h]
     exact ⟨uv.symm,fun j => (ys j).2.2.1.symm⟩
   · constructor
     · intro eq
       exact h (mem_union_right _ (mem_singleton.mpr eq))
     · intro j eq
       exact h (mem_union_left _ (mem_union_right _ (eq.symm ▸ mem_image_of_mem y (mem_univ j))))
 have tail_clean (z:Fin (2*n+1)) (hz:z∈univ.image b ∪ W) :
     z ≠ u∧∀ j,z ≠ y j:=by
   rcases mem_union.mp hz with h|h
   · obtain ⟨i,_,rfl⟩:=mem_image.mp h
     exact bclean i
   · obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
     constructor
     · intro eq
       exact disjoint_left.mp (works i).2.1 hi
         (mem_union_left _ (mem_union_right _ (mem_singleton.mpr eq)))
     · intro j eq
       exact disjoint_left.mp (works i).2.1 hi
         (mem_union_left _ (mem_union_left _ (mem_union_right _
           (eq.symm ▸ mem_image_of_mem y (mem_univ j)))))
 refine ⟨C,U,cc,cf,uc,uf,?_⟩
 intro j
 obtain ⟨R,ri,r₀,r₁,rs,rr,rc⟩:=PathSwitchSelection.chain hn b d G
   (fun i => (works i).1)
   (fun i => (works i).2.1.mono_right subset_union_right)
   (fun i => (works i).2.2.mono_right subset_union_right) apart j
 have da:d j∈A:=mem_image_of_mem d (mem_univ j)
 have db:d j ∉ B:=fun h => disjoint_left.mp bf h (mem_union_right _ da)
 have cj:c j ∉ B ∪ A:=by
   intro h
   rcases mem_union.mp h with h|h
   · exact disjoint_left.mp bf h
       (mem_union_left _ (mem_union_left _ (mem_image_of_mem c (mem_univ j))))
   · exact disjoint_left.mp af h (mem_union_left _ (mem_image_of_mem c (mem_univ j)))
 obtain ⟨P,pi,p₀,p₁,ps,pr,pc⟩:=PathEntranceCompletion.complete (nd n hn) u (y j) a v R
   ri (r₀.trans b₀) (r₁.trans b₁) (ys j).1.symm (ys j).2.1 au.symm
   (fun i => ⟨(tail_clean _ (rs i)).1,(tail_clean _ (rs i)).2 j⟩)
   (c j) (d j) B A da db cj (edge j).1 (edge j).2 rr rc
 refine ⟨P,pi,p₀,p₁,?_,pr,?_⟩
 · intro i
   have pu:P i.castSucc.succ ≠ u:=by
     intro eq
     have h:=congrArg Fin.val (pi (eq.trans p₀.symm))
     simp at h
   have pv:P i.castSucc.succ ≠ v:=by
     intro eq
     have h:=congrArg Fin.val (pi (eq.trans p₁.symm))
     simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last] at h
     omega
   apply mem_sdiff.mpr
   constructor
   · rcases ps i.castSucc.succ with h|h|⟨s,h⟩
     · exact mem_insert.mpr (Or.inl h)
     · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _
         (h.symm ▸ mem_image_of_mem y (mem_univ j))))
     · have mem:=rs s
       rw [← h] at mem
       rcases mem_union.mp mem with mem|mem
       · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ mem))
       · exact mem_insert_of_mem (mem_union_right _ mem)
   · simpa only [mem_insert,mem_singleton,not_or] using And.intro pu pv
 · simpa only [C,union_comm] using pc
end PathAbsorber
end

section
namespace PathAbsorberPool
open Finset KzRandomSwitcher KzReservoir
structure Candidate (n:ℕ) where
 vertices:Finset (Fin (2*n+1))
 colours:Finset (Fin n)
def Works {n:ℕ} (hn:0 < n) (c:Fin 100 ↪ Fin n)
   (u v:Fin (2*n+1)) (g:Candidate n):Prop :=
 g.colours.card=694∧Disjoint g.colours (univ.image c) ∧
 Disjoint g.vertices {u,v} ∧
 ∀ j:Fin 100,∃ P:Fin 696→Fin (2*n+1),Function.Injective P ∧
   P 0=u∧P 695=v∧(∀ i:Fin 694,P i.castSucc.succ∈g.vertices) ∧
   Function.Injective (fun i:Fin 695 => nd n hn (P i.castSucc) (P i.succ)) ∧
   univ.image (fun i:Fin 695 => nd n hn (P i.castSucc) (P i.succ))=insert (c j) g.colours
theorem pack {n t:ℕ} (hn:0 < n) (c:Fin 100 ↪ Fin n) (u v:Fin (2*n+1)) (uv:u ≠ v)
   (room:290300*t+40000 < 2*n+1) :
   ∃ G:Fin t→Candidate n,
     (∀ i,Works hn c u v (G i)∧(G i).vertices.card≤ 1500) ∧
     Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
       Disjoint (G i).colours (G j).colours):=by
 obtain ⟨G,valid,separate⟩:=KzSwitcher.pack Candidate.vertices Candidate.colours 1500 694 t
   (fun _ => Works hn c u v) (by
     intro i X D hx hd
     have hi:=i.isLt.le
     obtain ⟨C,U,hc,hcd,hu,hux,paths⟩ :=
       PathAbsorber.absorber hn c u v uv X D (by omega)
     have pairSub:({u,v}:Finset (Fin (2*n+1))) ⊆ insert u (insert v X):=by
       intro x hx
       simp only [mem_insert,mem_singleton] at hx
       simp only [mem_insert]
       exact hx.imp_right Or.inl
     have xSub:X ⊆ insert u (insert v X):=fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)
     exact ⟨⟨U,C⟩,⟨hc,hcd.mono_right subset_union_left,hux.mono_right pairSub,paths⟩,
       hu,hc.le,hux.mono_right xSub,hcd.mono_right subset_union_right⟩)
 exact ⟨G,fun i => ⟨(valid i).1,(valid i).2.1⟩,separate⟩
def Candidate.footprint {n:ℕ} (g:Candidate n):Finset (Fin n ⊕ Fin (2*n+1)) :=
 g.colours.disjSum g.vertices
theorem footprint_disjoint {n:ℕ} {g h:Candidate n} (hv:Disjoint g.vertices h.vertices)
   (hc:Disjoint g.colours h.colours):Disjoint g.footprint h.footprint:=by
 rw [disjoint_left]
 rintro (x | x) hx hy
 · exact disjoint_left.mp hc (by simpa [Candidate.footprint] using hx)
     (by simpa [Candidate.footprint] using hy)
 · exact disjoint_left.mp hv (by simpa [Candidate.footprint] using hx)
     (by simpa [Candidate.footprint] using hy)
theorem exists_avoids {A I:Type*} [DecidableEq A] (s:Finset I) (foot:I→Finset A)
   (apart:(s:Set I).PairwiseDisjoint foot) (bad:Finset A) (many:bad.card < s.card) :
   ∃ i∈s,Disjoint (foot i) bad:=by
 classical
 by_contra! none
 have hit (i:I) (hi:i∈s):∃ x,x∈foot i∧x∈bad:=by
   simpa only [disjoint_left,not_forall,not_not,exists_prop] using none i hi
 obtain ⟨defaultIndex,defaultMem⟩:=card_pos.mp (Nat.zero_lt_of_lt many)
 obtain ⟨fallback,_⟩:=hit defaultIndex defaultMem
 let f (i:I):A:=if h:i∈s then (hit i h).choose else
   fallback
 have selected (i:I) (hi:i∈s):f i∈foot i∧f i∈bad:=by
   simp only [f,dif_pos hi]
   exact (hit i hi).choose_spec
 have count:=card_le_card_of_injOn f (fun i hi => (selected i hi).2) (by
   intro i hi j hj eq
   by_contra ne
   exact disjoint_left.mp (apart hi hj ne) (selected i hi).1 (eq ▸ (selected j hj).1))
 exact (not_le_of_gt many) count
theorem fixed_request_lower_tail {n t:ℕ} {Ω:Type*} (space:Finset Ω) (mass:Ω→ℝ)
   (coins:Ω→Finset (Fin n ⊕ Fin (2*n+1))) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (G:Fin t→Candidate n)
   (vCap:∀ i,(G i).vertices.card≤ 1500) (cCap:∀ i,(G i).colours.card≤ 694)
   (apart:Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
     Disjoint (G i).colours (G j).colours)) (k:ℕ) :
   (∑ w∈space,if (univ.filter (fun i => (G i).footprint ⊆ coins w)).card≤ k then mass w else 0) ≤
     2^k*(1-p^2194/2)^t:=by
 classical
 simpa only [card_univ,Fintype.card_fin] using
   (block_tail space mass coins p hm hp hp' iid univ (fun i => (G i).footprint)
     (fun _ _ _ _ hij => footprint_disjoint (apart hij).1 (apart hij).2)
     (b:=2194) (fun i _ => by
       rw [Candidate.footprint,card_disjSum]
       exact (Nat.add_le_add (cCap i) (vCap i))) k)
def Robust {n:ℕ} (hn:0 < n) (c:Fin 100 ↪ Fin n) (u v:Fin (2*n+1))
   (sample:Finset (Fin n ⊕ Fin (2*n+1))) (k:ℕ):Prop :=
 ∀ bad:Finset (Fin n ⊕ Fin (2*n+1)),bad.card≤ k →
   ∃ g:Candidate n,Works hn c u v g∧g.vertices.card≤ 1500 ∧
     g.footprint ⊆ sample∧Disjoint g.footprint bad
open Classical in
theorem fixed_request_failure {n t:ℕ} {Ω:Type*} (hn:0 < n)
   (c:Fin 100 ↪ Fin n) (u v:Fin (2*n+1)) (uv:u ≠ v)
   (room:290300*t+40000 < 2*n+1) (space:Finset Ω) (mass:Ω→ℝ)
   (coins:Ω→Finset (Fin n ⊕ Fin (2*n+1))) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (k:ℕ) :
   (∑ w∈space,if ¬ Robust hn c u v (coins w) k then mass w else 0) ≤
     2^k*(1-p^2194/2)^t:=by
 obtain ⟨G,valid,separate⟩:=pack hn c u v uv room
 let survivors (w:Ω):=univ.filter (fun i => (G i).footprint ⊆ coins w)
 have few (w:Ω) (failure:¬ Robust hn c u v (coins w) k) :
     (survivors w).card≤ k:=by
   by_contra! many
   apply failure
   intro bad cap
   obtain ⟨i,hi,clean⟩:=exists_avoids (survivors w) (fun i => (G i).footprint)
     (fun _ _ _ _ ne => footprint_disjoint (separate ne).1 (separate ne).2) bad
     (cap.trans_lt many)
   exact ⟨G i,(valid i).1,(valid i).2,(mem_filter.mp hi).2,clean⟩
 apply le_trans _ (fixed_request_lower_tail space mass coins p hm hp hp' iid G
   (fun i => (valid i).2) (fun i => (valid i).1.1.le) separate k)
 apply sum_le_sum
 intro w hw
 by_cases failure:¬ Robust hn c u v (coins w) k
 · rw [if_pos failure,if_pos (few w failure)]
 · rw [if_neg failure]
   split
   · exact hm w hw
   · exact le_rfl
open Classical in
theorem uniform_failure {n t:ℕ} {Ω:Type*} (hn:0 < n)
   (room:290300*t+40000 < 2*n+1) (space:Finset Ω) (mass:Ω→ℝ)
   (coins:Ω→Finset (Fin n ⊕ Fin (2*n+1))) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (k:ℕ) :
   (∑ w∈space,if ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v ∧
     ¬ Robust hn c u v (coins w) k then mass w else 0) ≤
     ((2*n+1:ℕ)^2*n^100:ℕ)*(2^k*(1-p^2194/2)^t):=by
 let Request:=Fin (2*n+1) × Fin (2*n+1) × (Fin 100 ↪ Fin n)
 let bad (r:Request) (w:Ω):=r.1 ≠ r.2.1 ∧
   ¬ Robust hn r.2.2 r.1 r.2.1 (coins w) k
 let bound:ℝ:=2^k*(1-p^2194/2)^t
 have boundNonneg:0≤ bound:=by
   have pPow:=pow_le_one₀ hp hp' (n:=2194)
   apply mul_nonneg (by positivity)
   exact pow_nonneg (by linarith) _
 have one (r:Request) (_:r∈(univ:Finset Request)) :
     (∑ w∈space,if bad r w then mass w else 0)≤ bound:=by
   by_cases h:r.1=r.2.1
   · simpa [bad,h] using boundNonneg
   · simpa [bad,h,bound] using
       fixed_request_failure hn r.2.2 r.1 r.2.1 h room space mass coins p hm hp hp' iid k
 have countEmb:Fintype.card (Fin 100 ↪ Fin n)≤ n^100:=by
   simpa using (Fintype.card_le_of_injective
     (fun e:Fin 100 ↪ Fin n => (e:Fin 100→Fin n))
     (fun _ _ eq => Function.Embedding.ext (congrFun eq)))
 have count:Fintype.card Request≤ (2*n+1)^2*n^100:=by
   simpa only [Request,Fintype.card_prod,Fintype.card_fin,pow_two,Nat.mul_assoc] using
     Nat.mul_le_mul_left ((2*n+1)*(2*n+1)) countEmb
 have combined:=union_bound space mass hm (univ:Finset Request) bad bound one
 have reindex (w:Ω):(∃ j∈(univ:Finset Request),bad j w) ↔
     ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v∧¬ Robust hn c u v (coins w) k:=by
   constructor
   · rintro ⟨⟨u,v,c⟩,_,h⟩
     exact ⟨u,v,c,h⟩
   · rintro ⟨u,v,c,h⟩
     exact ⟨(u,v,c),mem_univ _,h⟩
 simp only [reindex,card_univ] at combined
 exact combined.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) boundNonneg)
open Classical in
theorem uniform_rate {n:ℕ} {Ω:Type*} (hn:0 < n) (large:40000≤ n)
   (space:Finset Ω) (mass:Ω→ℝ)
   (coins:Ω→Finset (Fin n ⊕ Fin (2*n+1))) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (k:ℕ)
   (budget:(k:ℝ)≤ p^2194*(n:ℝ)/1200000) :
   (∑ w∈space,if ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v ∧
     ¬ Robust hn c u v (coins w) k then mass w else 0) ≤
     ((2*n+1:ℕ)^2*n^100:ℕ)*Real.exp (1-p^2194*(n:ℝ)/1200000):=by
 let count:=n/300000
 have room:290300*count+40000 < 2*n+1:=by dsimp [count]; omega
 apply (uniform_failure hn room space mass coins p hm hp hp' iid k).trans
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 have rateNonneg:=pow_nonneg hp 2194
 have rateLeOne:=pow_le_one₀ hp hp' (n:=2194)
 have z:0≤ 1-p^2194/2:=by linarith
 have zexp:1-p^2194/2≤ Real.exp (-(p^2194/2)):=by
   linarith [Real.add_one_le_exp (-(p^2194/2))]
 have nBound:(n:ℝ)≤ 300000*(count:ℝ)+299999:=by
   exact_mod_cast (show n≤ 300000*count+299999 by dsimp [count]; omega)
 calc
   _≤ (Real.exp 1)^k*(Real.exp (-(p^2194/2)))^count:=by
     exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _)
       (pow_le_pow_left₀ z zexp _) (pow_nonneg z _) (by positivity)
   _=Real.exp ((k:ℝ)+(count:ℝ)*(-(p^2194/2))):=by
     rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
   _≤ _:=by
     apply Real.exp_le_exp.mpr
     nlinarith only [budget,rateLeOne,mul_le_mul_of_nonneg_left nBound rateNonneg]
theorem unequal_rate {n:ℕ} (hn:0 < n) (large:40000≤ n) (η μ:ℝ)
   (η₀:0≤ η) (η₁:η≤ 1) (μ₀:0≤ μ) (μ₁:μ≤ 1) (k:ℕ)
   (budget:(k:ℝ)≤ (min η μ)^2194*(n:ℝ)/1200000) :
   KzCoupling.mass (KzCoupling.rates η μ)
     (fun w => ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v∧¬ Robust hn c u v (bitSet w) k) ≤
     ((2*n+1:ℕ)^2*n^100:ℕ)*Real.exp (1-(min η μ)^2194*(n:ℝ)/1200000):=by
 classical
 let event (w:(Fin n ⊕ Fin (2*n+1))→Bool):=∃ u v,∃ c:Fin 100 ↪ Fin n,
   u ≠ v∧¬ Robust hn c u v (bitSet w) k
 have decr:∀ x y,bitSet x ⊆ bitSet y→event y→event x:=by
   intro x y sub
   rintro ⟨u,v,c,ne,fail⟩
   refine ⟨u,v,c,ne,?_⟩
   intro good
   apply fail
   intro blocked cap
   obtain ⟨g,path,vc,inSmall,fresh⟩:=good blocked cap
   exact ⟨g,path,vc,inSmall.trans sub,fresh⟩
 let p:=min η μ
 have p₀:0≤ p:=le_min η₀ μ₀
 have p₁:p≤ 1:=(min_le_left _ _).trans η₁
 have compare:=KzCoupling.decreasing_mass
   (fun _:Fin n ⊕ Fin (2*n+1) => p) (KzCoupling.rates η μ)
   (fun _ => p₀)
   (fun i => by cases i <;> simp [KzCoupling.rates,p])
   (fun i => by cases i <;> simp [KzCoupling.rates,η₁,μ₁]) event decr
 apply compare.trans
 calc
   KzCoupling.mass (fun _ => p) event =
       ∑ w:(Fin n ⊕ Fin (2*n+1))→Bool,
         if ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v∧¬ Robust hn c u v (bitSet w) k
         then bitMass p w else 0:=by
     unfold KzCoupling.mass
     apply sum_congr rfl
     intro w _
     by_cases h:event w
     · have h':∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v ∧
           ¬ Robust hn c u v (bitSet w) k:=h
       rw [if_pos h,if_pos h']
       rfl
     · have h':¬ (∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v ∧
           ¬ Robust hn c u v (bitSet w) k):=h
       rw [if_neg h,if_neg h']
   _≤ _:=uniform_rate hn large univ (bitMass p) bitSet p
     (fun w _ => bitMass_nonneg p₀ p₁ w) p₀ p₁ (bit_cylinders p) k budget
end PathAbsorberPool
end

section
namespace PathDistributive
open Finset PathAbsorberPool KzRandomSwitcher
theorem allocate {n t:ℕ} (hn:0 < n) (u v:Fin t→Fin (2*n+1))
   (request:Fin t→Fin 100 ↪ Fin n) (sample:Finset (Fin n ⊕ Fin (2*n+1)))
   (excludedV:Finset (Fin (2*n+1))) (excludedC:Finset (Fin n)) (k:ℕ)
   (available:∀ i,Robust hn (request i) (u i) (v i) sample k)
   (room:excludedV.card+excludedC.card+2194*t≤ k) :
   ∃ G:Fin t→Candidate n,
     (∀ i,Works hn (request i) (u i) (v i) (G i)∧(G i).footprint ⊆ sample ∧
       Disjoint (G i).vertices excludedV∧Disjoint (G i).colours excludedC) ∧
     Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
       Disjoint (G i).colours (G j).colours):=by
 let allowed i (g:Candidate n):=Works hn (request i) (u i) (v i) g∧g.footprint ⊆ sample ∧
   Disjoint g.vertices excludedV∧Disjoint g.colours excludedC
 obtain ⟨G,valid,apart⟩:=KzSwitcher.pack Candidate.vertices Candidate.colours
     1500 694 t allowed (by
   intro i X D hv hc
   let bad:=(excludedC ∪ D).disjSum (excludedV ∪ X)
   have cap:bad.card≤ k:=by
     rw [show bad=(excludedC ∪ D).disjSum (excludedV ∪ X) from rfl,card_disjSum]
     have cu:=card_union_le excludedC D
     have vu:=card_union_le excludedV X
     have it:=i.isLt.le
     omega
   obtain ⟨g,works,vs,inside,clean⟩:=available i bad cap
   have vclean:Disjoint g.vertices (excludedV ∪ X):=by
     rw [disjoint_left]
     intro x gx bx
     have gx':Sum.inr x∈g.footprint:=inr_mem_disjSum.mpr gx
     exact disjoint_left.mp clean gx' (inr_mem_disjSum.mpr bx)
   have cclean:Disjoint g.colours (excludedC ∪ D):=by
     rw [disjoint_left]
     intro d gd bd
     have gd':Sum.inl d∈g.footprint:=inl_mem_disjSum.mpr gd
     exact disjoint_left.mp clean gd' (inl_mem_disjSum.mpr bd)
   exact ⟨g,⟨works,inside,vclean.mono_right subset_union_left,cclean.mono_right subset_union_left⟩,
     vs,works.1.le,vclean.mono_right subset_union_right,cclean.mono_right subset_union_right⟩)
 exact ⟨G,fun i => (valid i).1,apart⟩
noncomputable def coloursOf {n:ℕ} (hn:0 < n) (P:Fin 696→Fin (2*n+1)):Finset (Fin n) :=
 univ.image (fun j:Fin 695 => nd n hn (P j.castSucc) (P j.succ))
theorem select_paths {n t:ℕ} (hn:0 < n) (u v:Fin t→Fin (2*n+1))
   (request:Fin t→Fin 100 ↪ Fin n) (G:Fin t→Candidate n)
   (valid:∀ i,Works hn (request i) (u i) (v i) (G i))
   (apart:Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
     Disjoint (G i).colours (G j).colours))
   (reserved:Finset (Fin n)) (clean:∀ i,Disjoint (G i).colours reserved)
   (choice:Fin t→Fin 100) (picked:Fin t ↪ Fin n)
   (pick:∀ i,request i (choice i)=picked i)
   (within:∀ i,picked i∈reserved) :
   ∃ P:Fin t→Fin 696→Fin (2*n+1),
     (∀ i,Function.Injective (P i)∧P i 0=u i∧P i 695=v i ∧
       (∀ j:Fin 694,P i j.castSucc.succ∈(G i).vertices) ∧
       Function.Injective (fun j:Fin 695 => nd n hn (P i j.castSucc) (P i j.succ))) ∧
     Pairwise (fun i j => Disjoint (coloursOf hn (P i)) (coloursOf hn (P j))) ∧
     univ.biUnion (fun i => coloursOf hn (P i)) =
       (univ.biUnion fun i => (G i).colours) ∪ univ.image picked:=by
 classical
 choose P pinj first last inside rainbow palette using (fun i => (valid i).2.2.2 (choice i))
 have colourEq (i:Fin t):coloursOf hn (P i)=insert (picked i) (G i).colours:=by
   exact (palette i).trans (congrArg (fun z => insert z (G i).colours) (pick i))
 refine ⟨P,fun i => ⟨pinj i,first i,last i,inside i,rainbow i⟩,?_,?_⟩
 · intro i j ne
   rw [colourEq,colourEq,disjoint_left]
   intro d di dj
   rcases mem_insert.mp di with hi|hi <;> rcases mem_insert.mp dj with hj|hj
   · exact ne (picked.injective (hi.symm.trans hj))
   · exact disjoint_left.mp (clean j) hj (hi ▸ within i)
   · exact disjoint_left.mp (clean i) hi (hj ▸ within j)
   · exact disjoint_left.mp (apart ne).2 hi hj
 · ext d
   simp only [colourEq,mem_biUnion,mem_insert,mem_union,mem_image,mem_univ,true_and]
   grind
theorem absorb_with_template {n t:ℕ} (hn:0 < n) (u v:Fin t→Fin (2*n+1))
   (request:Fin t→Fin 100 ↪ Fin n) (sample:Finset (Fin n ⊕ Fin (2*n+1)))
   (terminals:Finset (Fin (2*n+1))) (fixed flexible:Finset (Fin n)) (k take:ℕ)
   (fixedInside:∀ d∈fixed,Sum.inl d∈sample)
   (fixedFlex:Disjoint fixed flexible)
   (available:∀ i,Robust hn (request i) (u i) (v i) sample k)
   (room:terminals.card+(fixed ∪ flexible).card+2194*t≤ k)
   (matching:∀ D ⊆ flexible,D.card=take →
     ∃ (choice:Fin t→Fin 100) (picked:Fin t ↪ Fin n),
       (∀ i,request i (choice i)=picked i)∧univ.image picked=fixed ∪ D) :
   ∃ base:Finset (Fin n),base.card=694*t+fixed.card ∧
     (∀ d∈base,Sum.inl d∈sample)∧Disjoint base flexible ∧
     ∀ D ⊆ flexible,D.card=take →
       ∃ (P:Fin t→Fin 696→Fin (2*n+1)) (W:Fin t→Finset (Fin (2*n+1))),
         (∀ i,Function.Injective (P i)∧P i 0=u i∧P i 695=v i ∧
           (∀ j:Fin 694,P i j.castSucc.succ∈W i) ∧
           Function.Injective (fun j:Fin 695 => nd n hn (P i j.castSucc) (P i j.succ))) ∧
         (∀ i,Disjoint (W i) terminals∧∀ x∈W i,Sum.inr x∈sample) ∧
         Pairwise (fun i j => Disjoint (W i) (W j)) ∧
         Pairwise (fun i j => Disjoint (coloursOf hn (P i)) (coloursOf hn (P j))) ∧
         univ.biUnion (fun i => coloursOf hn (P i))=base ∪ D:=by
 classical
 obtain ⟨G,info,apart⟩:=allocate hn u v request sample terminals
   (fixed ∪ flexible) k available room
 let aux:=univ.biUnion (fun i => (G i).colours)
 have fresh:Disjoint aux (fixed ∪ flexible):=by
   rw [disjoint_left]
   intro d hd hr
   obtain ⟨i,_,hi⟩:=mem_biUnion.mp hd
   exact disjoint_left.mp (info i).2.2.2 hi hr
 have total:aux.card=694*t:=by
   dsimp only [aux]
   rw [card_biUnion (fun _ _ _ _ ne => (apart ne).2)]
   simp [fun i => (info i).1.1,Nat.mul_comm]
 refine ⟨aux ∪ fixed,?_,?_,?_,?_⟩
 · rw [card_union_of_disjoint (fresh.mono_right subset_union_left),total]
 · intro d hd
   rcases mem_union.mp hd with ha|hf
   · obtain ⟨i,_,hi⟩:=mem_biUnion.mp ha
     exact (info i).2.1 (inl_mem_disjSum.mpr hi)
   · exact fixedInside d hf
 · exact disjoint_union_left.mpr ⟨fresh.mono_right subset_union_right,fixedFlex⟩
 · intro D sub size
   obtain ⟨choice,picked,chooseEq,colourImage⟩:=matching D sub size
   have allowed (i:Fin t):picked i∈fixed ∪ flexible:=by
     have mem:picked i∈univ.image picked:=mem_image_of_mem picked (mem_univ _)
     rw [colourImage] at mem
     rcases mem_union.mp mem with hf|hd
     · exact mem_union_left _ hf
     · exact mem_union_right _ (sub hd)
   obtain ⟨P,valid,coloursApart,image⟩:=select_paths hn u v request G
     (fun i => (info i).1) apart (fixed ∪ flexible) (fun i => (info i).2.2.2)
     choice picked chooseEq allowed
   refine ⟨P,(fun i => (G i).vertices),valid,?_,(fun _ _ ne => (apart ne).1),coloursApart,?_⟩
   · exact fun i => ⟨(info i).2.2.1,fun _ h => (info i).2.1 (inr_mem_disjSum.mpr h)⟩
   · rw [image,colourImage,union_assoc]
end PathDistributive
end

section
namespace PathTemplate
open Finset KzRobustGraph KzTemplate
def palette {n h:ℕ} (encode:Right h ↪ Fin n) (side:Bool):Finset (Fin n) :=
 (univ.map (target side)).map encode
theorem palettes_disjoint {n h:ℕ} (encode:Right h ↪ Fin n) :
   Disjoint (palette encode false) (palette encode true):=by
 rw [disjoint_left]
 intro d df dt
 obtain ⟨u,hu,rfl⟩:=mem_map.mp df
 obtain ⟨v,hv,eq⟩:=mem_map.mp dt
 have ueq:=encode.injective eq
 obtain ⟨a,_,ha⟩:=mem_map.mp hu
 obtain ⟨b,_,hb⟩:=mem_map.mp hv
 exact Bool.false_ne_true (congrArg Prod.fst (ha.trans (ueq.symm.trans hb.symm)))
theorem cardinality {n h:ℕ} (encode:Right h ↪ Fin n) (side:Bool) :
   (palette encode side).card=2*h:=by
 simp [palette,Base,Fintype.card_prod]
theorem exists_requests {n h:ℕ} (hpos:0 < h) (hroom:100≤ n)
   (encode:Right h ↪ Fin n) :
   ∃ request:Fin (3*h)→Fin 100 ↪ Fin n,
     ∀ D ⊆ palette encode true,D.card=h →
       ∃ (choice:Fin (3*h)→Fin 100) (picked:Fin (3*h) ↪ Fin n),
         (∀ i,request i (choice i)=picked i)∧univ.image picked=palette encode false ∪ D:=by
 classical
 obtain ⟨edge,degree,_,matchGraph⟩:=exists_robust_graph h hpos
 let index:Fin (3*h) ≃ Left h :=
   (Fintype.equivFinOfCardEq (by simp [Left,Fintype.card_prod])).symm
 let neighbours (i:Fin (3*h)):=(nbr edge {index i} univ).map encode
 have pad (i:Fin (3*h)):∃ c:Fin 100 ↪ Fin n,neighbours i ⊆ univ.image c:=by
   have small:(neighbours i).card≤ 100:=by simpa [neighbours] using degree (index i)
   obtain ⟨s,sub,size⟩:=exists_superset_card_eq small (by simpa using hroom)
   let e:=(s.equivFinOfCardEq size).symm
   let c:Fin 100 ↪ Fin n:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
   refine ⟨c,?_⟩
   intro d hd
   exact mem_image.mpr ⟨e.symm ⟨d,sub hd⟩,mem_univ _,by simp [c]⟩
 choose request contains using pad
 refine ⟨request,?_⟩
 intro D sub size
 let pull:=univ.filter (fun r:Right h => encode r∈D)
 have pullMap:pull.map encode=D:=by
   ext d
   constructor
   · intro hd
     obtain ⟨r,hr,rfl⟩:=mem_map.mp hd
     exact (mem_filter.mp hr).2
   · intro hd
     obtain ⟨r,_,rfl⟩:=mem_map.mp (sub hd)
     exact mem_map.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
 have pullSub:pull ⊆ univ.map (target true):=by
   intro r hr
   obtain ⟨s,hs,eq⟩:=mem_map.mp (sub (mem_filter.mp hr).2)
   exact (encode.injective eq) ▸ hs
 have pullSize:pull.card=h:=(card_map encode).symm.trans ((congrArg card pullMap).trans size)
 obtain ⟨f,good,selected⟩:=matchGraph pull pullSub pullSize
 let picked:=index.toEmbedding.trans (f.trans encode)
 have chooseColour (i:Fin (3*h)):∃ j,request i j=picked i:=by
   have here:f (index i)∈nbr edge {index i} univ :=
     mem_nbr.mpr ⟨mem_univ _,index i,mem_singleton.mpr rfl,good _⟩
   obtain ⟨j,_,eq⟩:=mem_image.mp (contains i (mem_map.mpr ⟨_,here,rfl⟩))
   exact ⟨j,eq⟩
 choose choice eq using chooseColour
 refine ⟨choice,picked,eq,?_⟩
 have selectedImage:univ.image picked=(univ.image f).map encode:=by
   ext d
   constructor
   · rintro hd
     obtain ⟨i,_,rfl⟩:=mem_image.mp hd
     exact mem_map.mpr ⟨f (index i),mem_image_of_mem f (mem_univ _),rfl⟩
   · rintro hd
     obtain ⟨r,hr,rfl⟩:=mem_map.mp hd
     obtain ⟨i,_,rfl⟩:=mem_image.mp hr
     exact mem_image.mpr ⟨index.symm i,mem_univ _,by simp [picked]⟩
 rw [selectedImage,selected,map_union,pullMap]
 rfl
end PathTemplate
end

section
namespace PathBBlocks
open Finset PathAbsorberPool PathDistributive
 PathTemplate KzRobustGraph KzRandomSwitcher
theorem absorb {n h:ℕ} (hn:0 < n) (hpos:0 < h) (manyColours:100≤ n)
   (encode:Right h ↪ Fin n) (u v:Fin (3*h)→Fin (2*n+1))
   (uv:∀ i,u i ≠ v i)
   (sample:Finset (Fin n ⊕ Fin (2*n+1))) (terminals:Finset (Fin (2*n+1))) (k:ℕ)
   (fixedInside:∀ d∈palette encode false,Sum.inl d∈sample)
   (available:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,Robust hn c x y sample k)
   (room:terminals.card+6586*h≤ k) :
   ∃ base:Finset (Fin n),base.card=2084*h ∧
     (∀ d∈base,Sum.inl d∈sample)∧Disjoint base (palette encode true) ∧
     ∀ D ⊆ palette encode true,D.card=h →
       ∃ (P:Fin (3*h)→Fin 696→Fin (2*n+1)) (W:Fin (3*h)→Finset (Fin (2*n+1))),
         (∀ i,Function.Injective (P i)∧P i 0=u i∧P i 695=v i ∧
           (∀ j:Fin 694,P i j.castSucc.succ∈W i) ∧
           Function.Injective (fun j:Fin 695 => nd n hn (P i j.castSucc) (P i j.succ))) ∧
         (∀ i,Disjoint (W i) terminals∧∀ x∈W i,Sum.inr x∈sample) ∧
         Pairwise (fun i j => Disjoint (W i) (W j)) ∧
         Pairwise (fun i j => Disjoint (coloursOf hn (P i)) (coloursOf hn (P j))) ∧
         univ.biUnion (fun i => coloursOf hn (P i))=base ∪ D:=by
 obtain ⟨req,matching⟩:=exists_requests hpos manyColours encode
 have separate:=palettes_disjoint encode
 have reserve:(palette encode false ∪ palette encode true).card=4*h:=by
   rw [card_union_of_disjoint separate,cardinality,cardinality]
   omega
 obtain ⟨base,size,inside,fresh,all⟩:=absorb_with_template hn u v req sample terminals
   (palette encode false) (palette encode true) k h fixedInside separate
   (fun i => available (u i) (v i) (uv i) (req i)) (by rw [reserve]; omega) matching
 rw [cardinality] at size
 exact ⟨base,by omega,inside,fresh,all⟩
end PathBBlocks
end

section
namespace PathBatchChain
open Finset
noncomputable def palette {V K:Type*} [DecidableEq K] {k:ℕ}
   (colour:V→V→K) (P:Fin (k+1)→V):Finset K :=
 univ.image (fun j:Fin k => colour (P j.castSucc) (P j.succ))
theorem join {V K I:Type*} [DecidableEq V] [DecidableEq K] [Fintype I]
   (colour:V→V→K) (k t:ℕ)
   (A:I × Fin (t+1) ↪ V) (P:I × Fin t→Fin (k+1)→V)
   (W:I × Fin t→Finset V)
   (inj:∀ i,Function.Injective (P i))
   (start:∀ i,P i 0=A (i.1,i.2.castSucc))
   (finish:∀ i,P i (Fin.last k)=A (i.1,i.2.succ))
   (cover:∀ i j,P i j=A (i.1,i.2.castSucc) ∨ P i j=A (i.1,i.2.succ) ∨ P i j∈W i)
   (fresh:∀ i,Disjoint (W i) (univ.image A))
   (apart:Pairwise (fun i j => Disjoint (W i) (W j)))
   (rainbow:∀ i,Function.Injective (fun j:Fin k => colour (P i j.castSucc) (P i j.succ)))
   (colourApart:Pairwise (fun i j => Disjoint (palette colour (P i)) (palette colour (P j)))) :
   ∃ R:I→Fin (k*t+1)→V,
     (∀ i,Function.Injective (R i)∧R i 0=A (i,0) ∧
       R i (Fin.last (k*t))=A (i,Fin.last t) ∧
       (∀ j,R i j∈univ.image (fun q => A (i,q)) ∪ univ.biUnion (fun q => W (i,q))) ∧
       Function.Injective (fun j:Fin (k*t) => colour (R i j.castSucc) (R i j.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
     Pairwise (fun i j => Disjoint (palette colour (R i)) (palette colour (R j))) ∧
     univ.biUnion (fun i => palette colour (R i))=univ.biUnion (fun j => palette colour (P j)) ∧
     (∀ i,palette colour (R i)=univ.biUnion (fun j => palette colour (P (i,j)))):=by
 classical
 let row (i:I):Fin (t+1) ↪ V :=
   ⟨fun j => A (i,j),fun _ _ h => congrArg Prod.snd (A.injective h)⟩
 have rowSubset (i:I):univ.image (row i) ⊆ univ.image A:=by
   intro x hx
   obtain ⟨j,_,rfl⟩:=mem_image.mp hx
   exact mem_image_of_mem A (mem_univ (i,j))
 have each (i:I):=PathChain.chain colour k t (row i) (fun j => P (i,j)) (fun j => W (i,j))
   (fun j => inj (i,j)) (fun j => start (i,j)) (fun j => finish (i,j))
   (fun j q => cover (i,j) q) (fun j => (fresh (i,j)).mono_right (rowSubset i))
   (fun _ _ ne => apart (fun e => ne (congrArg Prod.snd e)))
   (fun j => rainbow (i,j)) (fun _ _ ne => colourApart (fun e => ne (congrArg Prod.snd e)))
 choose R ri rs re rv rr rc using each
 have rowPalette (i:I):palette colour (R i) =
     univ.biUnion (fun j => palette colour (P (i,j))):=rc i
 refine ⟨R,fun i => ⟨ri i,rs i,re i,rv i,rr i⟩,?_,?_,?_,rowPalette⟩
 · intro i j ne
   apply disjoint_left.mpr
   intro x xi xj
   obtain ⟨a,_,rfl⟩:=mem_image.mp xi
   obtain ⟨b,_,eq⟩:=mem_image.mp xj
   have right:=eq ▸ rv j b
   rcases mem_union.mp (rv i a) with li|li <;> rcases mem_union.mp right with lj|lj
   · obtain ⟨l,_,le⟩:=mem_image.mp li
     obtain ⟨r,_,re'⟩:=mem_image.mp lj
     exact ne (congrArg Prod.fst (A.injective (le.trans re'.symm)))
   · obtain ⟨r,_,hr⟩:=mem_biUnion.mp lj
     exact disjoint_left.mp (fresh (j,r)) hr (rowSubset i li)
   · obtain ⟨l,_,hl⟩:=mem_biUnion.mp li
     exact disjoint_left.mp (fresh (i,l)) hl (rowSubset j lj)
   · obtain ⟨l,_,hl⟩:=mem_biUnion.mp li
     obtain ⟨r,_,hr⟩:=mem_biUnion.mp lj
     exact disjoint_left.mp (apart (fun e => ne (congrArg Prod.fst e))) hl hr
 · intro i j ne
   rw [rowPalette,rowPalette,disjoint_left]
   intro d di dj
   obtain ⟨l,_,hl⟩:=mem_biUnion.mp di
   obtain ⟨r,_,hr⟩:=mem_biUnion.mp dj
   exact disjoint_left.mp (colourApart (fun e => ne (congrArg Prod.fst e))) hl hr
 · ext d
   simp only [mem_biUnion,mem_univ,true_and,rowPalette]
   constructor
   · rintro ⟨i,j,hd⟩
     exact ⟨(i,j),hd⟩
   · rintro ⟨⟨i,j⟩,hd⟩
     exact ⟨i,j,hd⟩
end PathBatchChain
end

section
namespace PathBChains
open Finset PathAbsorberPool PathTemplate KzRobustGraph
 KzRandomSwitcher PathBatchChain
theorem absorb {n h t:ℕ} {I:Type*} [Fintype I] (hn:0 < n) (hpos:0 < h)
   (manyColours:100≤ n) (encode:Right h ↪ Fin n)
   (index:Fin (3*h) ≃ I × Fin t) (A:I × Fin (t+1) ↪ Fin (2*n+1))
   (sample:Finset (Fin n ⊕ Fin (2*n+1))) (k:ℕ)
   (junctions:∀ i (j:Fin (t+1)),j ≠ 0→j ≠ Fin.last t→Sum.inr (A (i,j))∈sample)
   (fixedInside:∀ d∈PathTemplate.palette encode false,Sum.inl d∈sample)
   (available:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,Robust hn c x y sample k)
   (room:(univ.image A).card+6586*h≤ k) :
   ∃ base:Finset (Fin n),base.card=2084*h∧(∀ d∈base,Sum.inl d∈sample) ∧
     Disjoint base (PathTemplate.palette encode true) ∧
     ∀ D ⊆ PathTemplate.palette encode true,D.card=h →
       ∃ R:I→Fin (695*t+1)→Fin (2*n+1),
         (∀ i,Function.Injective (R i)∧R i 0=A (i,0) ∧
           R i (Fin.last (695*t))=A (i,Fin.last t) ∧
           (∀ j,j ≠ 0→j ≠ Fin.last (695*t)→Sum.inr (R i j)∈sample) ∧
           Function.Injective (fun j:Fin (695*t) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
         Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
         Pairwise (fun i j => Disjoint (PathBatchChain.palette (nd n hn) (R i))
           (PathBatchChain.palette (nd n hn) (R j))) ∧
         univ.biUnion (fun i => PathBatchChain.palette (nd n hn) (R i))=base ∪ D:=by
 classical
 let start (i:Fin (3*h)):=A ((index i).1,(index i).2.castSucc)
 let finish (i:Fin (3*h)):=A ((index i).1,(index i).2.succ)
 have diff (i:Fin (3*h)):start i ≠ finish i:=by
   intro eq
   have vals:=congrArg (fun q:I × Fin (t+1) => q.2.val) (A.injective eq)
   simp only [Fin.val_castSucc,Fin.val_succ] at vals
   omega
 obtain ⟨base,size,inSample,clean,all⟩:=PathBBlocks.absorb hn hpos
   manyColours encode start finish diff sample (univ.image A) k fixedInside available room
 refine ⟨base,size,inSample,clean,?_⟩
 intro D sub sizeD
 obtain ⟨P,W,paths,spaces,vertexApart,colourApart,image⟩:=all D sub sizeD
 let tile (q:I × Fin t):=P (index.symm q)
 let foot (q:I × Fin t):=W (index.symm q)
 have first (q:I × Fin t):tile q 0=A (q.1,q.2.castSucc):=by
   simpa [tile,start] using (paths (index.symm q)).2.1
 have last (q:I × Fin t):tile q (Fin.last 695)=A (q.1,q.2.succ):=by
   simpa [tile,finish] using (paths (index.symm q)).2.2.1
 have cover (q:I × Fin t) (j:Fin 696) :
     tile q j=A (q.1,q.2.castSucc) ∨ tile q j=A (q.1,q.2.succ) ∨ tile q j∈foot q:=by
   by_cases zero:j.val=0
   · rw [show j=0 from Fin.ext zero]
     exact Or.inl (first q)
   by_cases endIdx:j.val=695
   · rw [show j=Fin.last 695 from Fin.ext endIdx]
     exact Or.inr (Or.inl (last q))
   let a:Fin 694:=⟨j.val-1,by have:=j.isLt; omega⟩
   have ja:a.castSucc.succ=j:=by
     apply Fin.ext
     simp only [a,Fin.val_succ,Fin.val_castSucc]
     omega
   exact Or.inr (Or.inr (ja ▸ (paths (index.symm q)).2.2.2.1 a))
 obtain ⟨R,data,vertices,colours,used,_⟩:=join (nd n hn) 695 t A tile foot
   (fun q => (paths (index.symm q)).1) first last cover
   (fun q => (spaces (index.symm q)).1)
   (fun _ _ ne => vertexApart (fun eq => ne (index.symm.injective eq)))
   (fun q => (paths (index.symm q)).2.2.2.2)
   (fun _ _ ne => colourApart (fun eq => ne (index.symm.injective eq)))
 refine ⟨R,?_,vertices,colours,?_⟩
 · intro i
   obtain ⟨inj,a,b,sup,rainbow⟩:=data i
   refine ⟨inj,a,b,?_,rainbow⟩
   intro j j₀ jt
   rcases mem_union.mp (sup j) with x|x
   · obtain ⟨pos,_,eq⟩:=mem_image.mp x
     have nz:pos ≠ 0:=by
       intro zero
       subst pos
       exact j₀ (inj (eq.symm.trans a.symm))
     have nl:pos ≠ Fin.last t:=by
       intro z
       subst pos
       exact jt (inj (eq.symm.trans b.symm))
     exact eq ▸ junctions i pos nz nl
   · obtain ⟨q,_,hq⟩:=mem_biUnion.mp x
     exact (spaces (index.symm (i,q))).2 _ hq
 · rw [used,← image]
   ext d
   constructor
   · intro hd
     obtain ⟨q,_,hq⟩:=mem_biUnion.mp hd
     exact mem_biUnion.mpr ⟨index.symm q,mem_univ _,hq⟩
   · intro hd
     obtain ⟨q,_,hq⟩:=mem_biUnion.mp hd
     exact mem_biUnion.mpr ⟨index q,mem_univ _,by simpa [tile,PathBatchChain.palette,
       PathDistributive.coloursOf] using hq⟩
end PathBChains
end

section
namespace PathPalettePadding
open Finset KzRobustGraph PathTemplate
theorem encode {n h:ℕ} (F G:Finset (Fin n))
   (disj:Disjoint F G) (fCard:F.card=2*h) (gCard:G.card=2*h) :
   ∃ E:Right h ↪ Fin n,palette E false=F∧palette E true=G:=by
 let base:Base h ≃ Fin (2*h):=Fintype.equivFinOfCardEq (by simp [Base,Fintype.card_prod])
 let f:=base.trans (F.equivFinOfCardEq fCard).symm
 let g:=base.trans (G.equivFinOfCardEq gCard).symm
 let E:Right h ↪ Fin n :=
   ⟨fun q => if q.1 then (g q.2).val else (f q.2).val,by
     rintro ⟨b,x⟩ ⟨c,y⟩ h
     cases b <;> cases c <;> simp at h
     · rw [h]
     · exact (disjoint_left.mp disj (f x).property (h.symm ▸ (g y).property)).elim
     · exact (disjoint_left.mp disj (f y).property (h ▸ (g x).property)).elim
     · rw [h]⟩
 refine ⟨E,?_,?_⟩
 · ext d
   constructor
   · intro hd
     obtain ⟨u,hu,rfl⟩:=mem_map.mp hd
     obtain ⟨x,_,rfl⟩:=mem_map.mp hu
     exact (f x).property
   · intro hd
     let x:=f.symm ⟨d,hd⟩
     exact mem_map.mpr ⟨target false x,mem_map_of_mem _ (mem_univ x),
       congrArg Subtype.val (f.apply_symm_apply ⟨d,hd⟩)⟩
 · ext d
   constructor
   · intro hd
     obtain ⟨u,hu,rfl⟩:=mem_map.mp hd
     obtain ⟨x,_,rfl⟩:=mem_map.mp hu
     exact (g x).property
   · intro hd
     let x:=g.symm ⟨d,hd⟩
     exact mem_map.mpr ⟨target true x,mem_map_of_mem _ (mem_univ x),
       congrArg Subtype.val (g.apply_symm_apply ⟨d,hd⟩)⟩
theorem prepare {n h r:ℕ} (D S:Finset (Fin n)) (sep:Disjoint D S)
   (req:D.card≤ h) (rSmall:r≤ h) (enough:4*h≤ S.card) :
   ∃ (E:Right h ↪ Fin n) (P:Finset (Fin n)),
     palette E false ⊆ S∧D ⊆ palette E true ∧
     P ⊆ S∧P ⊆ palette E true∧P.card=h-r ∧
     ∀ R ⊆ D,R.card=r→R ∪ P ⊆ palette E true∧(R ∪ P).card=h:=by
 obtain ⟨F,_,FS,fCard⟩:=exists_subsuperset_card_eq (empty_subset S)
   (show (∅:Finset (Fin n)).card≤ 2*h by simp) (show 2*h≤ S.card by omega)
 let T:=S \ F
 have tCard:T.card=S.card-2*h:=by
   change (S \ F).card=_
   rw [card_sdiff_of_subset FS,fCard]
 obtain ⟨P,_,PT,pCard⟩:=exists_subsuperset_card_eq (empty_subset T)
   (show (∅:Finset (Fin n)).card≤ h-r by simp) (show h-r≤ T.card by omega)
 have disj:Disjoint D T:=sep.mono_right sdiff_subset
 have initial:D ∪ P ⊆ D ∪ T:=union_subset_union Subset.rfl PT
 have dSize:(D ∪ P).card≤ 2*h:=by
   have sum:=card_union_le D P
   omega
 have enoughFlex:2*h≤ (D ∪ T).card:=by
   have sub:=card_le_card (subset_union_right:T ⊆ D ∪ T)
   omega
 obtain ⟨G,inside,gSub,gCard⟩:=exists_subsuperset_card_eq initial dSize enoughFlex
 have Fsep:Disjoint F G:=by
   refine disjoint_left.mpr fun x hx hg => ?_
   rcases mem_union.mp (gSub hg) with hd|ht
   · exact disjoint_left.mp sep hd (FS hx)
   · exact (mem_sdiff.mp ht).2 hx
 obtain ⟨E,fEq,gEq⟩:=encode F G Fsep fCard gCard
 refine ⟨E,P,?_⟩
 rw [fEq,gEq]
 refine ⟨FS,subset_union_left.trans inside,PT.trans sdiff_subset,subset_union_right.trans inside,pCard,?_⟩
 intro R sub card
 refine ⟨(union_subset_union sub Subset.rfl).trans inside,?_⟩
 rw [card_union_of_disjoint (disj.mono sub PT),card,pCard]
 omega
end PathPalettePadding
end

section
namespace PathFinishingPalette
open Finset
theorem split {C:Type*} [DecidableEq C]
   (D large middle reserve:Finset C) (x y z slack spend:ℕ)
   (targetSize:D.card=x+y+z)
   (inside:large ∪ (middle ∪ reserve) ⊆ D)
   (largeFree:Disjoint large (middle ∪ reserve))
   (buffersFree:Disjoint middle reserve)
   (middleEnough:spend≤ middle.card)
   (middleSize:y=slack+spend)
   (tailSize:z=reserve.card+(middle.card-spend))
   (ready₁ ready₂:Finset C→Prop)
   (first:∀ A:Finset C,large ⊆ A→A.card=x+slack →
     ∃ P ⊆ A,P.card=x∧ready₁ P)
   (second:∀ L:Finset C,Disjoint L middle→L.card=slack →
     ∃ Q ⊆ L ∪ middle,Q.card=y∧L ⊆ Q∧ready₂ Q) :
   ∃ P Q R:Finset C,P.card=x∧Q.card=y ∧
     R ⊆ middle∧R.card=middle.card-spend ∧
     Disjoint P Q∧Disjoint P (reserve ∪ R)∧Disjoint Q (reserve ∪ R) ∧
     P ∪ Q ∪ (reserve ∪ R)=D∧ready₁ P∧ready₂ Q:=by
 let A:=D \ (middle ∪ reserve)
 have reservedIn:middle ∪ reserve ⊆ D:=subset_union_right.trans inside
 have largeIn:large ⊆ A:=by
   intro c hc
   exact mem_sdiff.mpr ⟨inside (mem_union_left _ hc),fun bad => disjoint_left.mp largeFree hc bad⟩
 have cardA:A.card=x+slack:=by
   dsimp [A]
   rw [card_sdiff_of_subset reservedIn,card_union_of_disjoint buffersFree,targetSize]
   omega
 obtain ⟨P,pSub,pCard,hP⟩:=first A largeIn cardA
 let L:=A \ P
 have cardL:L.card=slack:=by
   dsimp [L]
   rw [card_sdiff_of_subset pSub,cardA,pCard]
   omega
 have leftFree:Disjoint L middle:=by
   refine disjoint_left.mpr fun c hc hm => ?_
   exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2 (mem_union_left _ hm)
 obtain ⟨Q,qSub,qCard,leftUsed,hQ⟩:=second L leftFree cardL
 let R:=middle \ Q
 have qUnion:Q ∪ R=L ∪ middle:=by
   ext c
   simp only [R,mem_union,mem_sdiff]
   constructor
   · exact fun h => h.elim (fun h => mem_union.mp (qSub h)) (fun h => Or.inr h.1)
   · intro h
     by_cases hq:c∈Q
     · exact Or.inl hq
     · exact Or.inr ⟨h.resolve_left (fun h => hq (leftUsed h)),hq⟩
 have qFree:Disjoint Q R:=disjoint_left.mpr fun _ hq hr => (mem_sdiff.mp hr).2 hq
 have cardR:R.card=middle.card-spend:=by
   have count:=congrArg Finset.card qUnion
   rw [card_union_of_disjoint qFree,card_union_of_disjoint leftFree,qCard,cardL] at count
   omega
 refine ⟨P,Q,R,pCard,qCard,sdiff_subset,cardR,?_,?_,?_,?_,hP,hQ⟩
 · refine disjoint_left.mpr fun c hp hq => ?_
   rcases mem_union.mp (qSub hq) with hl|hm
   · exact (mem_sdiff.mp hl).2 hp
   · exact (mem_sdiff.mp (pSub hp)).2 (mem_union_left _ hm)
 · refine disjoint_left.mpr fun c hp ht => ?_
   rcases mem_union.mp ht with h0|hr
   · exact (mem_sdiff.mp (pSub hp)).2 (mem_union_right _ h0)
   · exact (mem_sdiff.mp (pSub hp)).2 (mem_union_left _ (mem_sdiff.mp hr).1)
 · refine disjoint_left.mpr fun c hq ht => ?_
   rcases mem_union.mp ht with h0|hr
   · rcases mem_union.mp (qSub hq) with hl|hm
     · exact (mem_sdiff.mp (mem_sdiff.mp hl).1).2 (mem_union_right _ h0)
     · exact disjoint_left.mp buffersFree hm h0
   · exact disjoint_left.mp qFree hq hr
 · have plUnion:P ∪ L=A:=by
     ext c
     simp only [L,mem_union,mem_sdiff]
     exact ⟨fun h => h.elim (fun h => pSub h) And.left,
       fun h => if hp:c∈P then Or.inl hp else Or.inr ⟨h,hp⟩⟩
   calc
     P ∪ Q ∪ (reserve ∪ R)=P ∪ (Q ∪ R) ∪ reserve:=by ac_rfl
     _=(P ∪ L) ∪ (middle ∪ reserve):=by rw [qUnion]; ac_rfl
     _=D:=by rw [plUnion]; exact sdiff_union_of_subset reservedIn
end PathFinishingPalette
end

section
namespace PathFinishingBatch
open Finset
structure Batch {V C I:Type*} [DecidableEq V] [DecidableEq C] (k:ℕ)
   (col:V→V→C) (ends:I→Bool→V) (U:Finset V) (D:Finset C) where
 path:I→Fin (k+1)→V
 injective_vertex:Function.Injective (fun a:I × Fin (k+1) => path a.1 a.2)
 injective_colour:Function.Injective
   (fun a:I × Fin k => col (path a.1 a.2.castSucc) (path a.1 a.2.succ))
 first:∀ i,path i 0=ends i false
 last:∀ i,path i (Fin.last k)=ends i true
 interior:∀ i j,j ≠ 0→j ≠ Fin.last k→path i j∈U
 allowed:∀ i (j:Fin k),col (path i j.castSucc) (path i j.succ)∈D
variable {V C I J:Type*} [DecidableEq V] [DecidableEq C]
def Batch.join {k:ℕ} {col:V→V→C} {ends:I ⊕ J→Bool→V}
   {U W:Finset V} {D F:Finset C}
   (outside:Function.Injective (fun q:(I ⊕ J) × Bool => ends q.1 q.2))
   (fresh:∀ i b,ends i b ∉ U ∪ W)
   (apartV:Disjoint U W) (apartC:Disjoint D F)
   (A:Batch k col (fun i => ends (.inl i)) U D)
   (B:Batch k col (fun j => ends (.inr j)) W F) :
   Batch k col ends (U ∪ W) (D ∪ F):=by
 let path:=Sum.elim A.path B.path
 have classA (i:I) (j:Fin (k+1)) :
     (∃ b,A.path i j=ends (.inl i) b) ∨ A.path i j∈U:=by
   by_cases h0:j=0
   · exact Or.inl ⟨false,h0 ▸ A.first i⟩
   by_cases hk:j=Fin.last k
   · exact Or.inl ⟨true,hk ▸ A.last i⟩
   exact Or.inr (A.interior i j h0 hk)
 have classB (i:J) (j:Fin (k+1)) :
     (∃ b,B.path i j=ends (.inr i) b) ∨ B.path i j∈W:=by
   by_cases h0:j=0
   · exact Or.inl ⟨false,h0 ▸ B.first i⟩
   by_cases hk:j=Fin.last k
   · exact Or.inl ⟨true,hk ▸ B.last i⟩
   exact Or.inr (B.interior i j h0 hk)
 have cross (i:I) (j:J) (a b:Fin (k+1)):A.path i a ≠ B.path j b:=by
   intro eq
   rcases classA i a with ⟨u,hu⟩|hu <;> rcases classB j b with ⟨v,hv⟩|hv
   · have hp:(Sum.inl i,u)=(Sum.inr j,v):=outside (hu.symm.trans (eq.trans hv))
     have hsum:(Sum.inl i:I ⊕ J)=Sum.inr j:=congrArg Prod.fst hp
     cases hsum
   · apply fresh (.inl i) u
     apply mem_union_right
     rw [← hu,eq]
     exact hv
   · apply fresh (.inr j) v
     apply mem_union_left
     rw [← hv,← eq]
     exact hu
   · exact disjoint_left.mp apartV hu (eq.symm ▸ hv)
 have crossColour (i:I) (j:J) (a b:Fin k) :
     col (A.path i a.castSucc) (A.path i a.succ) ≠
       col (B.path j b.castSucc) (B.path j b.succ):=by
   intro eq
   exact disjoint_left.mp apartC (A.allowed i a) (eq.symm ▸ B.allowed j b)
 refine ⟨path,?_,?_,?_,?_,?_,?_⟩
 · rintro ⟨i,a⟩ ⟨j,b⟩ h
   cases i with
   | inl i =>
     cases j with
     | inl j =>
       have same:(i,a)=(j,b):=A.injective_vertex h
       exact congrArg (fun q:I × Fin (k+1) => (Sum.inl q.1,q.2)) same
     | inr j => exact (cross i j a b h).elim
   | inr i =>
     cases j with
     | inl j => exact (cross j i b a h.symm).elim
     | inr j =>
       have same:(i,a)=(j,b):=B.injective_vertex h
       exact congrArg (fun q:J × Fin (k+1) => (Sum.inr q.1,q.2)) same
 · rintro ⟨i,a⟩ ⟨j,b⟩ h
   cases i with
   | inl i =>
     cases j with
     | inl j =>
       have same:(i,a)=(j,b):=A.injective_colour h
       exact congrArg (fun q:I × Fin k => (Sum.inl q.1,q.2)) same
     | inr j => exact (crossColour i j a b h).elim
   | inr i =>
     cases j with
     | inl j => exact (crossColour j i b a h.symm).elim
     | inr j =>
       have same:(i,a)=(j,b):=B.injective_colour h
       exact congrArg (fun q:J × Fin k => (Sum.inr q.1,q.2)) same
 · rintro (i|j)
   · exact A.first i
   · exact B.first j
 · rintro (i|j)
   · exact A.last i
   · exact B.last j
 · rintro (i|j) a h0 hk
   · exact mem_union_left _ (A.interior i a h0 hk)
   · exact mem_union_right _ (B.interior j a h0 hk)
 · rintro (i|j) a
   · exact mem_union_left _ (A.allowed i a)
   · exact mem_union_right _ (B.allowed j a)
def Batch.of_family {k:ℕ} (col:V→V→C) (ends:I→Bool→V)
   (U:Finset V) (D:Finset C) (path:I→Fin (k+1)→V)
   (rowVertex:∀ i,Function.Injective (path i))
   (rowColour:∀ i,Function.Injective (fun j:Fin k => col (path i j.castSucc) (path i j.succ)))
   (vertices:Pairwise (fun i j => Disjoint (univ.image (path i)) (univ.image (path j))))
   (palettes:Pairwise (fun i j =>
     Disjoint (univ.image (fun t:Fin k => col (path i t.castSucc) (path i t.succ)))
       (univ.image (fun t:Fin k => col (path j t.castSucc) (path j t.succ)))))
   (first:∀ i,path i 0=ends i false)
   (last:∀ i,path i (Fin.last k)=ends i true)
   (interior:∀ i j,j ≠ 0→j ≠ Fin.last k→path i j∈U)
   (allowed:∀ i (j:Fin k),col (path i j.castSucc) (path i j.succ)∈D) :
   Batch k col ends U D:=by
 refine ⟨path,?_,?_,first,last,interior,allowed⟩
 · rintro ⟨i,j⟩ ⟨a,b⟩ h
   have same:i=a:=by
     by_contra ne
     exact disjoint_left.mp (vertices ne) (mem_image_of_mem _ (mem_univ j))
       (mem_image.mpr ⟨b,mem_univ _,h.symm⟩)
   subst a
   exact Prod.ext rfl (rowVertex i h)
 · rintro ⟨i,j⟩ ⟨a,b⟩ h
   have same:i=a:=by
     by_contra ne
     exact disjoint_left.mp (palettes ne) (mem_image_of_mem _ (mem_univ j))
       (mem_image.mpr ⟨b,mem_univ _,h.symm⟩)
   subst a
   exact Prod.ext rfl (rowColour i h)
variable {K:Type*}
def Batch.used [Fintype I] {k:ℕ} {col:V→V→C} {ends:I→Bool→V}
   {U:Finset V} {D:Finset C} (A:Batch k col ends U D):Finset C :=
 univ.image fun q:I × Fin k => col (A.path q.1 q.2.castSucc) (A.path q.1 q.2.succ)
theorem Batch.card_used [Fintype I] {k:ℕ} {col:V→V→C} {ends:I→Bool→V}
   {U:Finset V} {D:Finset C} (A:Batch k col ends U D) :
   A.used.card=Fintype.card I*k:=by
 rw [used,card_image_of_injective _ A.injective_colour,card_univ,Fintype.card_prod,Fintype.card_fin]
theorem Batch.used_subset [Fintype I] {k:ℕ} {col:V→V→C} {ends:I→Bool→V}
   {U:Finset V} {D:Finset C} (A:Batch k col ends U D):A.used ⊆ D:=by
 intro c hc
 obtain ⟨⟨i,j⟩,_,rfl⟩:=mem_image.mp hc
 exact A.allowed i j
def Batch.restrict [Fintype I] {k:ℕ} {col:V→V→C} {ends:I→Bool→V}
   {U:Finset V} {D:Finset C} (A:Batch k col ends U D) :
   Batch k col ends U A.used :=
 { A with allowed:=fun i j => mem_image_of_mem _ (mem_univ (i,j)) }
theorem finish [Fintype I] [Fintype J] [Fintype K] {k:ℕ}
   (col:V→V→C) (ends:(I ⊕ J) ⊕ K→Bool→V)
   (U₁ U₂ U₃:Finset V) (D large middle reserve:Finset C)
   (slack spend:ℕ)
   (outside:Function.Injective (fun q:((I ⊕ J) ⊕ K) × Bool => ends q.1 q.2))
   (fresh:∀ i b,ends i b ∉ (U₁ ∪ U₂) ∪ U₃)
   (apart₁₂:Disjoint U₁ U₂) (apart₃:Disjoint (U₁ ∪ U₂) U₃)
   (targetSize:D.card=Fintype.card I*k+Fintype.card J*k+Fintype.card K*k)
   (inside:large ∪ (middle ∪ reserve) ⊆ D)
   (largeFree:Disjoint large (middle ∪ reserve))
   (buffersFree:Disjoint middle reserve)
   (middleEnough:spend≤ middle.card)
   (middleSize:Fintype.card J*k=slack+spend)
   (tailSize:Fintype.card K*k=reserve.card+(middle.card-spend))
   (first:∀ A:Finset C,large ⊆ A→A.card=Fintype.card I*k+slack →
     Nonempty (Batch k col (fun i => ends (.inl (.inl i))) U₁ A))
   (second:∀ L:Finset C,Disjoint L middle→L.card=slack →
     ∃ B:Batch k col (fun j => ends (.inl (.inr j))) U₂ (L ∪ middle),L ⊆ B.used)
   (third:∀ R:Finset C,R ⊆ middle→R.card=middle.card-spend →
     Nonempty (Batch k col (fun i => ends (.inr i)) U₃ (reserve ∪ R))) :
   ∃ B:Batch k col ends ((U₁ ∪ U₂) ∪ U₃) D,B.used=D:=by
 let ready₁ (P:Finset C):=Nonempty (Batch k col (fun i => ends (.inl (.inl i))) U₁ P)
 let ready₂ (Q:Finset C):=Nonempty (Batch k col (fun j => ends (.inl (.inr j))) U₂ Q)
 have run₁ (A:Finset C) (sub:large ⊆ A) (size:A.card=Fintype.card I*k+slack) :
     ∃ P ⊆ A,P.card=Fintype.card I*k∧ready₁ P:=by
   obtain ⟨B⟩:=first A sub size
   exact ⟨B.used,B.used_subset,B.card_used,⟨B.restrict⟩⟩
 have run₂ (L:Finset C) (apart:Disjoint L middle) (size:L.card=slack) :
     ∃ Q ⊆ L ∪ middle,Q.card=Fintype.card J*k∧L ⊆ Q∧ready₂ Q:=by
   obtain ⟨B,cover⟩:=second L apart size
   exact ⟨B.used,B.used_subset,B.card_used,cover,⟨B.restrict⟩⟩
 obtain ⟨P,Q,R,_,_,rSub,rSize,pq,pr,qr,all,hP,hQ⟩ :=
   PathFinishingPalette.split D large middle reserve _ _ _ slack spend targetSize
     inside largeFree buffersFree middleEnough middleSize tailSize ready₁ ready₂ run₁ run₂
 obtain ⟨A⟩:=hP
 obtain ⟨B⟩:=hQ
 obtain ⟨C₃⟩:=third R rSub rSize
 have outer:Function.Injective (fun q:(I ⊕ J) × Bool => ends (.inl q.1) q.2):=by
   intro a b eq
   have v:(Sum.inl a.1,a.2)=(Sum.inl b.1,b.2):=outside eq
   have v₁:(Sum.inl a.1:(I ⊕ J) ⊕ K)=Sum.inl b.1:=congrArg Prod.fst v
   have v₂:a.2=b.2:=congrArg (fun q:((I ⊕ J) ⊕ K) × Bool => q.2) v
   exact Prod.ext (Sum.inl.inj v₁) v₂
 let AB:=Batch.join (ends:=fun i => ends (.inl i)) outer (fun i b h => fresh (.inl i) b (mem_union_left _ h)) apart₁₂ pq A B
 let ABC:=Batch.join outside fresh apart₃ (disjoint_union_left.mpr ⟨pr,qr⟩) AB C₃
 have B':Batch k col ends ((U₁ ∪ U₂) ∪ U₃) D:=all ▸ ABC
 refine ⟨B',eq_of_subset_of_card_le B'.used_subset ?_⟩
 rw [B'.card_used,targetSize,Fintype.card_sum,Fintype.card_sum,add_mul,add_mul]
end PathFinishingBatch
end

section
namespace PathFixedPalette
open Finset PathAbsorberPool KzRandomSwitcher
 KzCyclicPrescribed PathFinishingBatch
theorem absorb {n h t r:ℕ} {I:Type*} [Fintype I]
   (hn:0 < n) (hpos:0 < h) (large:100≤ n)
   (index:Fin (3*h) ≃ I × Fin t) (A:I × Fin (t+1) ↪ Host n)
   (D:Finset (Fin n)) (sample:Finset (Fin n ⊕ Host n)) (budget:ℕ)
   (dSmall:D.card≤ h) (rSmall:r≤ h) (sampleLarge:4*h≤ sample.toLeft.card)
   (external:Disjoint D sample.toLeft)
   (junctions:∀ i (j:Fin (t+1)),j ≠ 0→j ≠ Fin.last t→Sum.inr (A (i,j))∈sample)
   (available:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,Robust hn c x y sample budget)
   (room:(univ.image A).card+6586*h≤ budget) :
   ∃ R:Finset (Fin n),R ⊆ sample.toLeft∧R.card=Fintype.card I*(695*t)-r∧Disjoint D R ∧
     ∀ Q ⊆ D,Q.card=r →
       ∃ B:Batch (695*t) (nd n hn) (fun i bit => if bit then A (i,Fin.last t) else A (i,0))
         sample.toRight (R ∪ Q),B.used=R ∪ Q:=by
 obtain ⟨E,P,fixed,_,padSub,padFlex,padCard,requests⟩ :=
   PathPalettePadding.prepare D sample.toLeft external dSmall rSmall sampleLarge
 obtain ⟨base,baseCard,baseSample,baseApart,complete⟩:=PathBChains.absorb
   hn hpos large E index A sample budget junctions (fun d hd => mem_toLeft.mp (fixed hd)) available room
 let R:=base ∪ P
 have baseSub:base ⊆ sample.toLeft:=fun _ hd => mem_toLeft.mpr (baseSample _ hd)
 have reserveSub:R ⊆ sample.toLeft:=union_subset baseSub padSub
 have reserveSize:R.card=2085*h-r:=by
   change (base ∪ P).card=_
   rw [card_union_of_disjoint (baseApart.mono_right padFlex),baseCard,padCard]
   omega
 have indexCard:=Fintype.card_congr index
 simp only [Fintype.card_fin,Fintype.card_prod] at indexCard
 have eqCount:Fintype.card I*(695*t)=2085*h:=by
   calc
     _=695*(Fintype.card I*t):=by ring
     _=_:=by rw [← indexCard]; ring
 refine ⟨R,reserveSub,by rwa [eqCount],external.mono_right reserveSub,?_⟩
 intro Q sub size
 obtain ⟨allowed,qCard⟩:=requests Q sub size
 obtain ⟨Y,data,vsep,csep,paletteEq⟩:=complete (Q ∪ P) allowed qCard
 have unionEq:base ∪ (Q ∪ P)=R ∪ Q:=by dsimp [R]; ac_rfl
 let paths:=Batch.of_family (nd n hn) (fun i bit => if bit then A (i,Fin.last t) else A (i,0))
   sample.toRight (R ∪ Q) Y
   (fun i => (data i).1) (fun i => (data i).2.2.2.2) vsep csep
   (fun i => (data i).2.1) (fun i => (data i).2.2.1)
   (fun i j h0 hk => mem_toRight.mpr ((data i).2.2.2.1 j h0 hk))
   (fun i j => by
     have q:nd n hn (Y i j.castSucc) (Y i j.succ) ∈
         univ.biUnion (fun i => PathBatchChain.palette (nd n hn) (Y i)) :=
       mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ j)⟩
     rwa [paletteEq,unionEq] at q)
 refine ⟨paths,eq_of_subset_of_card_le paths.used_subset ?_⟩
 rw [paths.card_used,eqCount,card_union_of_disjoint ((external.mono sub reserveSub).symm),reserveSize,size]
 omega
end PathFixedPalette
end

section
namespace PathBatchJunctions
open Finset
theorem choose {V:Type*} [DecidableEq V] {m t:ℕ}
   (outside:Fin m × Bool ↪ V) (W:Finset V) (fresh:∀ q,outside q ∉ W)
   (room:m*t≤ W.card) :
   ∃ A:Fin m × Fin (t+1+1) ↪ V,
     (∀ i,A (i,0)=outside (i,false)) ∧
     (∀ i,A (i,Fin.last (t+1))=outside (i,true)) ∧
     ∀ i j,j ≠ 0→j ≠ Fin.last (t+1)→A (i,j)∈W:=by
 obtain ⟨J,subJ,size⟩:=exists_subset_card_eq room
 let junc:=(Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]) :
   Fin m × Fin t ≃ Fin (m*t)).trans (J.equivFinOfCardEq size).symm
 let place (i:Fin m):Fin (t+1+1)→V :=
   Fin.cons (outside (i,false)) (Fin.snoc (fun j => (junc (i,j)).val) (outside (i,true)))
 have first (i:Fin m):place i 0=outside (i,false):=rfl
 have last (i:Fin m):place i (Fin.last (t+1))=outside (i,true):=by simp [place]
 have middle (i:Fin m) (j:Fin t):place i j.castSucc.succ=(junc (i,j)).val:=by simp [place]
 let point (q:Fin m × Fin (t+1+1)):=place q.1 q.2
 have indexCase (j:Fin (t+1+1)):j=0 ∨ j=Fin.last (t+1) ∨ ∃ k:Fin t,j=k.castSucc.succ:=by
   induction j using Fin.cases with
   | zero => exact Or.inl rfl
   | succ j =>
     induction j using Fin.lastCases with
     | last => exact Or.inr (Or.inl (Fin.ext rfl))
     | cast j => exact Or.inr (Or.inr ⟨j,rfl⟩)
 have marks (i:Fin m) (k:Fin t):(junc (i,k)).val∈W:=subJ (junc (i,k)).property
 have inj:Function.Injective point:=by
   rintro ⟨i,a⟩ ⟨j,b⟩ h
   change place i a=place j b at h
   rcases indexCase a with rfl|rfl|⟨x,rfl⟩ <;> rcases indexCase b with rfl|rfl|⟨y,rfl⟩
   · rw [first,first] at h
     exact Prod.ext (congrArg (fun q:Fin m × Bool => q.1) (outside.injective h)) rfl
   · rw [first,last] at h
     have no:false=true:=congrArg Prod.snd (outside.injective h)
     cases no
   · rw [first,middle] at h
     exact (fresh (i,false) (h.symm ▸ marks j y)).elim
   · rw [last,first] at h
     have no:true=false:=congrArg Prod.snd (outside.injective h)
     cases no
   · rw [last,last] at h
     exact Prod.ext (congrArg (fun q:Fin m × Bool => q.1) (outside.injective h)) rfl
   · rw [last,middle] at h
     exact (fresh (i,true) (h.symm ▸ marks j y)).elim
   · rw [middle,first] at h
     exact (fresh (j,false) (h ▸ marks i x)).elim
   · rw [middle,last] at h
     exact (fresh (j,true) (h ▸ marks i x)).elim
   · rw [middle,middle] at h
     obtain ⟨sameRow,sameSlot⟩:=Prod.mk.inj (junc.injective (Subtype.ext h))
     subst j
     subst y
     rfl
 refine ⟨⟨point,inj⟩,first,last,?_⟩
 intro i j h0 ht
 obtain ⟨k,rfl⟩:=(indexCase j).resolve_left h0 |>.resolve_left ht
 change place i k.castSucc.succ∈W
 rw [middle]
 exact marks i k
end PathBatchJunctions
end

section
namespace PathLayerReservoir
open Finset KzReservoir KzFinishingLaw KzCyclicPrescribed KzCoupling
 KzCategoricalReservoir KzMatchingLayers KzNibblePolynomialMargin
def Ready {n l t:ℕ} (hn:0 < n) (V:Finset (Host n)) (D:Finset (Fin n))
   (width loss vCap cCap:ℕ):Prop :=
 ∃ (Z:Fin l→Finset (Host n)) (F:Fin t→Finset (Fin n)),
   (∀ i,Z i ⊆ V)∧(∀ j,F j ⊆ D) ∧
   Pairwise (fun i j => Disjoint (Z i) (Z j)) ∧
   Pairwise (fun i j => Disjoint (F i) (F j)) ∧
   (∀ i,(Z i).card≤ vCap)∧(∀ j,(F j).card≤ cCap) ∧
   ∀ i j,middle hn (Z i) (F j) width loss
theorem cylinders_of_law {A Ω:Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
   (ρ:Ω→ℝ) (X:Ω→A→Bool) (p:ℝ) (law:HasLaw ρ X (fun _ => p)) :
   Cylinders univ ρ (fun ω => bitSet (X ω)) p:=by
 classical
 intro s
 have h:=law (fun z => s ⊆ bitSet z)
 have right:mass (fun _ => p) (fun z:A→Bool => s ⊆ bitSet z)=p^s.card:=by
   apply Eq.trans _ (bit_cylinders (A:=A) p s)
   unfold mass
   apply sum_congr rfl
   intro z _
   by_cases e:s ⊆ bitSet z <;> simp [e,weight,bitMass]
 apply Eq.trans _ (h.trans right)
 unfold prob
 apply sum_congr rfl
 intro w _
 by_cases h:s ⊆ bitSet (X w) <;> simp [h]
theorem failure {n l t:ℕ} (hn:0 < n)
   (r β η p q:ℝ) (r0:0 < r) (r1:r < 1)
   (β0:0 < β) (β1:β≤ 1) (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance (r^2/5) (β/20)/20)
   (ηβ:η≤ β/10) (ηr:η≤ (1-r)/2)
   (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
   (p1:p≤ 1) (q1:q≤ 1)
   (vBudget:l*(r/2)≤ p) (cBudget:t*r≤ q)
   (δ:ℝ) (δ0:0≤ δ) (δ1:δ≤ 1) (vCap cCap:ℕ)
   (vSize:(r/2+2*δ)*Fintype.card (Host n)≤ vCap)
   (cSize:(r+2*δ)*Fintype.card (Fin n)≤ cCap)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool)
   (vLaw:HasLaw ρ V (fun _ => p)) (dLaw:HasLaw ρ D (fun _ => q)) :
   prob ρ (fun w => ¬Ready (l:=l) (t:=t) hn (bitSet (V w)) (bitSet (D w))
     ⌊r*n⌋₊ ⌊β*n⌋₊ vCap cCap)≤ (l:ℝ)*t *
       ((2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))) +
       l*Real.exp (-δ^2*Fintype.card (Host n))+t*Real.exp (-δ^2*Fintype.card (Fin n)):=by
 classical
 obtain ⟨a,A,an,al,ap,asub,adis⟩:=split ρ nn V (fun _ => p) (fun (_:Fin l) _ => r/2)
   (fun _ => p1) (fun _ _ => by positivity) (fun _ => by simpa using vBudget) vLaw
 obtain ⟨b,B,bn,bl,bp,bsub,bdis⟩:=split a an (fun w => D w.1) (fun _ => q) (fun (_:Fin t) _ => r)
   (fun _ => q1) (fun _ _ => r0.le) (fun _ => by simpa using cBudget) (fun E => (al _).trans (dLaw E))
 let bad (ij:Fin l × Fin t) w:=¬middle hn
   (bitSet (A ij.1 w.1)) (bitSet (B ij.2 w)) ⌊r*n⌋₊ ⌊β*n⌋₊
 let bound:ℝ:=(2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))
 have individual (ij:Fin l × Fin t):prob b (bad ij)≤ bound :=
   KzMiddleReservoirFinite.failure r β η r0 r1 β0 β1 η0 η1 ηγ ηβ ηr
     hn room cubic large b bn (fun w => A ij.1 w.1) (B ij.2)
     (fun E => (bl _).trans (ap ij.1 E)) (bp ij.2)
 let vBad (i:Fin l) (w:(Ω × Labels (Host n) (Fin l)) × Labels (Fin n) (Fin t)):=vCap < (bitSet (A i w.1)).card
 let cBad (j:Fin t) w:=cCap < (bitSet (B j w)).card
 let vBound:=Real.exp (-δ^2*Fintype.card (Host n))
 let cBound:=Real.exp (-δ^2*Fintype.card (Fin n))
 have vTail (i:Fin l):prob b (vBad i)≤ vBound:=by
   refine (prob_mono b bn ?_).trans (palette_tail b bn
     (fun w => bitSet (A i w.1)) (r/2) δ (by positivity) (by linarith) δ0 δ1
     (cylinders_of_law b _ _ (fun E => (bl _).trans (ap i E))))
   intro w h
   exact vSize.trans_lt (by exact_mod_cast h)
 have cTail (j:Fin t):prob b (cBad j)≤ cBound:=by
   refine (prob_mono b bn ?_).trans (palette_tail b bn
     (fun w => bitSet (B j w)) r δ r0.le r1.le δ0 δ1 (cylinders_of_law b _ _ (bp j)))
   intro w h
   exact cSize.trans_lt (by exact_mod_cast h)
 let E:(Fin l × Fin t) ⊕ (Fin l ⊕ Fin t)→_→Prop :=
   Sum.elim bad (Sum.elim vBad cBad)
 let total:(Fin l × Fin t) ⊕ (Fin l ⊕ Fin t)→ℝ :=
   Sum.elim (fun _ => bound) (Sum.elim (fun _ => vBound) (fun _ => cBound))
 have each (j):prob b (E j)≤ total j:=by
   rcases j with ij|(i|j)
   · exact individual ij
   · exact vTail i
   · exact cTail j
 rw [← al,← bl]
 calc
   _≤ prob b (fun w => ∃ j,E j w):=by
     apply prob_mono b bn
     intro w fail
     by_contra! no
     exact fail ⟨(fun i => bitSet (A i w.1)),(fun j => bitSet (B j w)),
       (fun i => asub i w.1),(fun j => bsub j w),(adis w.1),(bdis w),
       (fun i => Nat.le_of_not_gt (no (.inr (.inl i)))),
       (fun j => Nat.le_of_not_gt (no (.inr (.inr j)))),
       (fun i j => not_not.mp (no (.inl (i,j))))⟩
   _≤ ∑ j,prob b (E j):=any_bound b bn E
   _≤ ∑ j,total j:=sum_le_sum fun j _ => each j
   _=_:=by simp [Fintype.sum_sum_type,Fintype.card_prod,Nat.cast_mul,total,bound,vBound,cBound,add_assoc]
end PathLayerReservoir
end

section
namespace PathFixedEvent
open Finset KzCyclicPrescribed KzRandomSwitcher KzReservoir KzCoupling
 PathAbsorberPool KzFinishingLaw PathFinishingBatch
theorem largeParts {n:ℕ} (hn:0 < n) {sample:Finset (Fin n ⊕ Host n)} {budget:ℕ}
   (large:100≤ n)
   (robust:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,Robust hn c x y sample budget) :
   budget < sample.toLeft.card∧budget < sample.toRight.card:=by
 let u:Host n:=0
 let v:Host n:=⟨1,by omega⟩
 have different:u ≠ v:=by
   intro eq
   have val:(0:ℕ)=1:=congrArg Fin.val eq
   omega
 let request:Fin 100 ↪ Fin n:=Fin.castLEEmb large
 have good:=robust u v different request
 constructor
 · by_contra! small
   let X:=sample.toLeft.disjSum (∅:Finset (Host n))
   have xs:X.card≤ budget:=by simpa [X,card_disjSum] using small
   obtain ⟨g,work,_,inside,clean⟩:=good X xs
   have nonempty:g.colours.Nonempty:=card_pos.mp (by rw [work.1]; decide)
   obtain ⟨d,hd⟩:=nonempty
   have mem:Sum.inl d∈g.footprint:=inl_mem_disjSum.mpr hd
   exact disjoint_left.mp clean mem (inl_mem_disjSum.mpr (mem_toLeft.mpr (inside mem)))
 · by_contra! small
   let X:=(∅:Finset (Fin n)).disjSum sample.toRight
   have xs:X.card≤ budget:=by simpa [X,card_disjSum] using small
   obtain ⟨g,work,_,inside,clean⟩:=good X xs
   obtain ⟨P,_,_,_,vertices,_,_⟩:=work.2.2.2 (0:Fin 100)
   have mem:Sum.inr (P (0:Fin 694).castSucc.succ)∈g.footprint:=inr_mem_disjSum.mpr (vertices 0)
   exact disjoint_left.mp clean mem (inr_mem_disjSum.mpr (mem_toRight.mpr (inside mem)))
theorem from_robust {n m h t k r budget:ℕ} (hn:0 < n) (hpos:0 < h)
   (large:100≤ n) (length:k=695*(t+1))
   (blockIndex:Fin (3*h) ≃ Fin m × Fin (t+1))
   (sample:Finset (Fin n ⊕ Host n)) (room:m*(t+2)+6586*h≤ budget)
   (robust:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,Robust hn c x y sample budget) :
   ∀ (D:Finset (Fin n)) (outside:Fin m × Bool ↪ Host n),
     D.card≤ h→ r≤ h→Disjoint D sample.toLeft→(∀ q,outside q ∉ sample.toRight) →
     ∃ R:Finset (Fin n),R ⊆ sample.toLeft∧R.card=m*k-r∧Disjoint D R ∧
       ∀ Q ⊆ D,Q.card=r →
         ∃ B:Batch k (nd n hn) (fun i bit => outside (i,bit)) sample.toRight (R ∪ Q),
           B.used=R ∪ Q:=by
 subst k
 intro D outside dSmall rSmall clean fresh
 obtain ⟨cRoom,vRoom⟩:=largeParts hn large robust
 have cEnough:4*h≤ sample.toLeft.card:=by omega
 have vEnough:m*t≤ sample.toRight.card:=by
   have m1:=Nat.mul_le_mul_left m (show t≤ t+2 by omega)
   omega
 obtain ⟨A,first,last,junctions⟩:=PathBatchJunctions.choose outside sample.toRight fresh vEnough
 have reserve:(univ.image A).card+6586*h≤ budget:=by
   rw [card_image_of_injective _ A.injective,card_univ,Fintype.card_prod,Fintype.card_fin]
   simpa [Nat.add_assoc] using room
 obtain ⟨R,rSub,rCard,rApart,finish⟩:=PathFixedPalette.absorb hn hpos large blockIndex A
   D sample budget dSmall rSmall cEnough clean (fun i j h0 hk => mem_toRight.mp (junctions i j h0 hk))
   robust reserve
 have ends:(fun i bit => if bit then A (i,Fin.last (t+1)) else A (i,0)) =
     (fun i bit => outside (i,bit)):=by
   funext i b
   cases b
   · exact first i
   · exact last i
 refine ⟨R,rSub,by simpa using rCard,rApart,?_⟩
 intro Q qSub qSize
 rw [← ends]
 exact finish Q qSub qSize
theorem failure {n:ℕ} (hn:0 < n) (large:40000≤ n) (η μ:ℝ)
   (η₀:0≤ η) (η₁:η≤ 1) (μ₀:0≤ μ) (μ₁:μ≤ 1) (k:ℕ)
   (budget:(k:ℝ)≤ (min η μ)^2194*(n:ℝ)/1200000)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ)
   (S:Ω→Fin n ⊕ Host n→Bool) (law:HasLaw ρ S (rates η μ)) :
   prob ρ (fun w => ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v∧¬Robust hn c u v (bitSet (S w)) k) ≤
     ((2*n+1:ℕ)^2*n^100:ℕ)*Real.exp (1-(min η μ)^2194*(n:ℝ)/1200000):=by
 rw [law (fun w => ∃ u v,∃ c:Fin 100 ↪ Fin n,u ≠ v∧¬Robust hn c u v (bitSet w) k)]
 exact unequal_rate hn large η μ η₀ η₁ μ₀ μ₁ k budget
end PathFixedEvent
end

section
namespace PathLayerRepletion
open Finset KzReservoir KzCoupling KzFinishingLaw
 KzCyclicPrescribed KzRandomSwitcher
theorem failure {n:ℕ} (hn:0 < n) (p:ℝ) (p0:0≤ p) (p1:p≤ 1)
   (threshold:ℕ) (enough:(threshold:ℝ)≤ 2*p^2*n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (law:HasLaw ρ V (fun _ => p)) :
   prob ρ (fun w => ∃ d,(edges (nd n hn) (bitSet (V w)) (bitSet (V w)) d).card≤ threshold) ≤
     2*n*Real.exp (-(p^4*n)/768):=by
 classical
 let t:ℝ:=p^2/192
 let lim:=2*Real.exp (-(p^4*n)/768)
 let bad (d:Fin n) (w:Ω) :=
   (edges (nd n hn) (bitSet (V w)) (bitSet (V w)) d).card≤ threshold
 have individual (d:Fin n):prob ρ (bad d)≤ lim:=by
   let dev (w:Host n→Bool):=p^2*n ≤
     |((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) - p^2*(edges (nd n hn) univ univ d).card|
   have t4:t*4≤ 1:=by
     dsimp [t]
     linarith [pow_le_one₀ p0 p1 (n:=2)]
   calc
     _≤ prob ρ (fun w => dev (V w)):=by
       apply prob_mono ρ nn
       intro w h
       have low:((edges (nd n hn) (bitSet (V w)) (bitSet (V w)) d).card:ℝ)≤ threshold :=
         by exact_mod_cast h
       dsimp [dev]
       rw [KzInducedEdgeTail.edges_count]
       push_cast
       apply le_trans _ (neg_le_abs _)
       nlinarith only [low,enough,sq_nonneg p,mul_nonneg (sq_nonneg p) (Nat.cast_nonneg (α:=ℝ) n)]
     _=prob (bitMass p) dev:=by
       rw [law dev]
       rfl
     _≤ 2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*(p^2*n)) :=
       KzInducedEdgeTail.internal_tail hn d p t (p^2*n) p0 p1 (by dsimp [t]; positivity) t4
     _≤ lim:=by
       apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
       have n1:(1:ℝ)≤ n:=by exact_mod_cast hn
       have h:=mul_le_mul_of_nonneg_left (show 2*(n:ℝ)+1≤ 3*n by linarith) (sq_nonneg (t*4))
       dsimp [t] at h ⊢
       nlinarith only [h,mul_nonneg (pow_nonneg p0 4) (Nat.cast_nonneg (α:=ℝ) n)]
 calc
   _≤ ∑ d,prob ρ (bad d):=KzMatchingLayers.any_bound ρ nn bad
   _≤ ∑ _:Fin n,lim:=sum_le_sum fun d _ => individual d
   _=_:=by simp [lim]; ring
end PathLayerRepletion
end

section
namespace PathNearCatalogue
open Finset KzReservoir KzFinishingLaw KzCyclicPrescribed
 KzCategoricalReservoir KzNibblePolynomialMargin KzRandomSwitcher
def Ready {n l t:ℕ} (hn:0 < n) (U:Finset (Host n)) (D:Finset (Fin n))
   (width loss vCap cCap threshold:ℕ):Prop :=
 ∃ V W:Finset (Host n),V ⊆ U∧W ⊆ U∧Disjoint V W ∧
   (∀ d,threshold < (edges (nd n hn) V V d).card) ∧
   PathLayerReservoir.Ready (l:=l) (t:=t) hn W D width loss vCap cCap
theorem union_le {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (E F:Ω→Prop) :
   prob ρ (fun w => E w ∨ F w)≤ prob ρ E+prob ρ F:=by
 classical
 unfold prob
 rw [← sum_add_distrib]
 apply sum_le_sum
 intro w _
 by_cases hE:E w <;> by_cases hF:F w <;> simp [hE,hF,nn]
theorem failure {n l t:ℕ} (hn:0 < n)
   (r β η p q a b:ℝ) (r0:0 < r) (r1:r < 1)
   (β0:0 < β) (β1:β≤ 1) (η0:0 < η) (η1:η≤ 1/8)
   (ηγ:η≤ tolerance (r^2/5) (β/20)/20)
   (ηβ:η≤ β/10) (ηr:η≤ (1-r)/2)
   (room:10≤ η*n) (cubic:18≤ η^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
   (p1:p≤ 1) (q1:q≤ 1) (a0:0≤ a) (b0:0≤ b) (ab:a+b≤ p)
   (vBudget:l*(r/2)≤ b) (cBudget:t*r≤ q)
   (δ:ℝ) (δ0:0≤ δ) (δ1:δ≤ 1) (vCap cCap threshold:ℕ)
   (vSize:(r/2+2*δ)*Fintype.card (Host n)≤ vCap)
   (cSize:(r+2*δ)*Fintype.card (Fin n)≤ cCap)
   (markRoom:(threshold:ℝ)≤ 2*a^2*n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (U:Ω→Host n→Bool) (D:Ω→Fin n→Bool)
   (uLaw:HasLaw ρ U (fun _ => p)) (dLaw:HasLaw ρ D (fun _ => q)) :
   prob ρ (fun w => ¬Ready (l:=l) (t:=t) hn (bitSet (U w)) (bitSet (D w))
     ⌊r*n⌋₊ ⌊β*n⌋₊ vCap cCap threshold) ≤
     2*n*Real.exp (-(a^4*n)/768)+((l:ℝ)*t *
       ((2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))) +
       l*Real.exp (-δ^2*Fintype.card (Host n))+t*Real.exp (-δ^2*Fintype.card (Fin n))):=by
 classical
 let rate (j:Bool) (_:Host n):=if j then b else a
 have nonneg (j:Bool) (v:Host n):0≤ rate j v:=by cases j <;> assumption
 have splits (v:Host n):∑ j,rate j v≤ p:=by
   simpa [rate,Fintype.sum_bool,add_comm] using ab
 obtain ⟨θ,V,θn,θlaw,Vlaw,Vsub,Vapart⟩ :=
   split ρ nn U (fun _ => p) rate (fun _ => p1) nonneg splits uLaw
 let failMark (w:Ω × Labels (Host n) Bool) :=
   ∃ d,(edges (nd n hn) (bitSet (V false w)) (bitSet (V false w)) d).card≤ threshold
 let failLayer (w:Ω × Labels (Host n) Bool) :=
   ¬PathLayerReservoir.Ready (l:=l) (t:=t) hn
     (bitSet (V true w)) (bitSet (D w.1)) ⌊r*n⌋₊ ⌊β*n⌋₊ vCap cCap
 have mark:=PathLayerRepletion.failure hn a a0 (by linarith) threshold markRoom θ θn
   (V false) (Vlaw false)
 have layers:=PathLayerReservoir.failure hn r β η b q r0 r1 β0 β1 η0 η1 ηγ ηβ ηr
   room cubic large (by linarith) q1 vBudget cBudget δ δ0 δ1 vCap cCap vSize cSize θ θn
   (V true) (fun w => D w.1) (Vlaw true) (fun E => (θlaw _).trans (dLaw E))
 rw [← θlaw]
 calc
   _≤ prob θ (fun w => failMark w ∨ failLayer w):=by
     apply prob_mono θ θn
     intro w no
     by_contra! good
     refine no ⟨bitSet (V false w),bitSet (V true w),Vsub false w,Vsub true w,
       Vapart w (by decide),?_ ,not_not.mp good.2⟩
     intro d
     exact lt_of_not_ge (fun h => good.1 ⟨d,h⟩)
   _≤ prob θ failMark+prob θ failLayer:=union_le θ θn failMark failLayer
   _≤ _:=add_le_add mark layers
end PathNearCatalogue
end

section
namespace PathThreeIndexed
open Finset KzShortPathPack KzCyclicPrescribed KzRandomSwitcher
def indexed {n:ℕ} (P:Path₃ n):Fin 4→Host n:=![P.u,P.x,P.y,P.v]
theorem indexed_injective {n:ℕ} {hn:0 < n} {P:Path₃ n} (valid:Valid hn P) :
   Function.Injective (indexed P):=by
 have distinct:=valid.distinct
 simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
 intro i j same
 fin_cases i <;> fin_cases j <;> simp_all [indexed]
theorem indexed_rainbow {n:ℕ} {hn:0 < n} {P:Path₃ n} (valid:Valid hn P) :
   Function.Injective (fun j:Fin 3 => nd n hn (indexed P j.castSucc) (indexed P j.succ)):=by
 have distinct:=valid.rainbow
 simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
 intro i j same
 fin_cases i <;> fin_cases j <;> simp_all [indexed]
theorem indexed_palette {n:ℕ} (hn:0 < n) (P:Path₃ n) :
   PathBatchChain.palette (nd n hn) (indexed P)=palette hn P:=by
 ext d
 simp only [PathBatchChain.palette,palette,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
 constructor
 · rintro ⟨i,eq⟩
   fin_cases i
   · exact Or.inl eq.symm
   · exact Or.inr (Or.inl eq.symm)
   · exact Or.inr (Or.inr eq.symm)
 · rintro (eq|eq|eq)
   · exact ⟨0,eq.symm⟩
   · exact ⟨1,eq.symm⟩
   · exact ⟨2,eq.symm⟩
theorem indexed_cover {n:ℕ} (P:Path₃ n) (j:Fin 4) :
   indexed P j=P.u ∨ indexed P j=P.v ∨ indexed P j∈inner P:=by
 fin_cases j <;> simp [indexed,KzShortPathPack.inner]
theorem add_edge {n:ℕ} {hn:0 < n} (P:Path₃ n) (valid:Valid hn P) (v:Host n)
   (vertexFresh:∀ j,indexed P j ≠ v)
   (colourFresh:nd n hn P.v v ∉ palette hn P) :
   ∃ Q:Fin 5→Host n,Function.Injective Q∧Q 0=P.u∧Q 4=v ∧
     (∀ j,Q j∈univ.image (indexed P) ∪ {v}) ∧
     Function.Injective (fun j:Fin 4 => nd n hn (Q j.castSucc) (Q j.succ)) ∧
     PathBatchChain.palette (nd n hn) Q=insert (nd n hn P.v v) (palette hn P):=by
 let E:Fin 2→Host n:=![P.v,v]
 have eInj:Function.Injective E:=by
   have ne:P.v ≠ v:=vertexFresh 3
   intro i j eq
   fin_cases i <;> fin_cases j <;> simp_all [E]
 have compatible:indexed P (Fin.last 3)=E 0:=rfl
 have meet (i:Fin 4) (j:Fin 2) (eq:indexed P i=E j):i=Fin.last 3:=by
   fin_cases j
   · exact indexed_injective valid eq
   · exact (vertexFresh i eq).elim
 let Q:=PathAppend.append (indexed P) E
 refine ⟨Q,PathAppend.injective_of_intersection _ _ (indexed_injective valid) eInj meet,
   (PathAppend.endpoints _ _ compatible).1,
   (PathAppend.endpoints _ _ compatible).2,?_⟩
 refine ⟨?_,?_,?_⟩
 · intro j
   rcases mem_union.mp (PathAppend.support _ _ compatible j) with pre|tail
   · exact mem_union_left _ pre
   · obtain ⟨i,_,eq⟩:=mem_image.mp tail
     fin_cases i
     · exact mem_union_left _ (mem_image.mpr ⟨Fin.last 3,mem_univ _,compatible.trans eq⟩)
     · exact mem_union_right _ (mem_singleton.mpr eq.symm)
 · apply PathAppend.rainbow _ _ _ compatible (indexed_rainbow valid)
   · intro i j _
     exact Subsingleton.elim i j
   · intro i j h
     fin_cases j
     apply colourFresh
     rw [← indexed_palette hn P]
     exact mem_image.mpr ⟨i,mem_univ _,h⟩
 · unfold PathBatchChain.palette
   rw [PathAppend.colour_image _ _ _ compatible]
   have c:univ.image (fun i:Fin 3 => nd n hn ((indexed P) i.castSucc) ((indexed P) i.succ)) =
       palette hn P:=indexed_palette hn P
   rw [c]
   have e:univ.image (fun i:Fin 1 => nd n hn (E i.castSucc) (E i.succ))={nd n hn P.v v}:=by
     ext d
     simp only [mem_image,mem_univ,true_and,mem_singleton]
     constructor
     · rintro ⟨i,eq⟩
       fin_cases i
       exact eq.symm
     · intro eq
       exact ⟨0,eq.symm⟩
   rw [e,union_comm,singleton_union]
end PathThreeIndexed
end

section
namespace PathPrescribedConnectors
open Finset KzShortPathPack KzCyclicPrescribed
abbrev Mark (ell:ℕ):=(Fin ell × Bool) ⊕ Bool
def startMark {ell:ℕ}:Fin (ell+1)→Mark ell :=
 Fin.cases (.inr false) (fun j => .inl (j,true))
def endMark {ell:ℕ}:Fin (ell+1)→Mark ell :=
 Fin.lastCases (.inr true) (fun j => .inl (j,false))
theorem start_ne_end {ell:ℕ} (i j:Fin (ell+1)):startMark i ≠ endMark j:=by
 let side:Mark ell→Bool:=Sum.elim Prod.snd Bool.not
 have first (i:Fin (ell+1)):side (startMark i)=true:=by
   induction i using Fin.cases with
   | zero => simp [startMark,side]
   | succ i => simp [startMark,side]
 have last (i:Fin (ell+1)):side (endMark i)=false:=by
   induction i using Fin.lastCases with
   | last => simp [endMark,side]
   | cast i => simp [endMark,side]
 intro eq
 exact (show true ≠ false by decide) ((first i).symm.trans ((congrArg side eq).trans (last j)))
theorem start_injective {ell:ℕ}:Function.Injective (@startMark ell):=by
 intro i j
 induction i using Fin.cases <;> induction j using Fin.cases <;> simp [startMark]
theorem end_injective {ell:ℕ}:Function.Injective (@endMark ell):=by
 intro i j
 induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [endMark]
theorem mark_vertices {V:Type*} [DecidableEq V] {m ell:ℕ}
   (outside:Fin m × Bool ↪ V) (E:Fin m × Fin ell→V × V)
   (different:∀ i,(E i).1 ≠ (E i).2)
   (away:∀ i,(E i).1 ∉ univ.image outside∧(E i).2 ∉ univ.image outside)
   (apart:Pairwise (fun i j => Disjoint ({(E i).1,(E i).2}:Finset V) {(E j).1,(E j).2})) :
   ∃ points:Fin m × Mark ell ↪ V,
     (∀ i b,points (i,.inr b)=outside (i,b)) ∧
     (∀ i j,points (i,.inl (j,false))=(E (i,j)).1∧points (i,.inl (j,true))=(E (i,j)).2):=by
 let edgeVertex (q:Fin m × Fin ell) (b:Bool):=if b then (E q).2 else (E q).1
 have edgeMem (q:Fin m × Fin ell) (b:Bool) :
     edgeVertex q b∈({(E q).1,(E q).2}:Finset V):=by cases b <;> simp [edgeVertex]
 have edgeFresh (q:Fin m × Fin ell) (b:Bool):edgeVertex q b ∉ univ.image outside:=by
   cases b
   · exact (away q).1
   · exact (away q).2
 let f (q:Fin m × Mark ell):=q.2.elim
   (fun j => edgeVertex (q.1,j.1) j.2) (fun b => outside (q.1,b))
 refine ⟨⟨f,?_⟩,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩⟩
 rintro ⟨i,(⟨j,b⟩|b)⟩ ⟨i',(⟨j',b'⟩|b')⟩ eq
 · change edgeVertex (i,j) b=edgeVertex (i',j') b' at eq
   have same:(i,j)=(i',j'):=by
     by_contra ne
     exact disjoint_left.mp (apart ne) (edgeMem (i,j) b) (eq ▸ edgeMem (i',j') b')
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
   have side:b=b':=by
     have ediff:=different (i,j)
     cases b <;> cases b' <;> simp_all [edgeVertex,eq_comm]
   rw [side]
 · change edgeVertex (i,j) b=outside (i',b') at eq
   exact (edgeFresh (i,j) b (eq.symm ▸ mem_image_of_mem outside (mem_univ (i',b')))).elim
 · change outside (i,b)=edgeVertex (i',j') b' at eq
   exact (edgeFresh (i',j') b' (eq ▸ mem_image_of_mem outside (mem_univ (i,b)))).elim
 · have same:(i,b)=(i',b'):=outside.injective eq
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
   rfl
theorem connect {n m ell:ℕ} (hn:0 < n) (s:Finset (Fin n ⊕ Host n)) (k:ℕ)
   (ok:KzShortConnections.Robust hn s k) (budget:7*(m*(ell+1))≤ k)
   (points:Fin m × Mark ell ↪ Host n) :
   ∃ P:Fin m × Fin (ell+1)→Path₃ n,
     (∀ q,(P q).u=points (q.1,startMark q.2)∧(P q).v=points (q.1,endMark q.2) ∧
       Valid hn (P q)∧block hn (P q) ⊆ s∧Disjoint (inner (P q)) (univ.image points)) ∧
     Pairwise (fun i j => Disjoint (block hn (P i)) (block hn (P j))):=by
 classical
 let index:Fin (m*(ell+1)) ≃ (Fin m × Fin (ell+1)) :=
   (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
 let U (i:Fin (m*(ell+1))):=points ((index i).1,startMark (index i).2)
 let V (i:Fin (m*(ell+1))):=points ((index i).1,endMark (index i).2)
 have diff (i:Fin (m*(ell+1))):U i ≠ V i:=fun h =>
   start_ne_end (index i).2 (index i).2 (congrArg Prod.snd (points.injective h))
 obtain ⟨F,data,apart⟩:=KzShortConnections.connect hn s k (m*(ell+1)) ok budget U V diff
 have markSub:univ.image points ⊆ univ.image U ∪ univ.image V:=by
   intro x hx
   obtain ⟨⟨i,(⟨j,b⟩|b)⟩,_,rfl⟩:=mem_image.mp hx
   · cases b
     · exact mem_union_right _ (mem_image.mpr ⟨index.symm (i,j.castSucc),mem_univ _,by simp [V,endMark]⟩)
     · exact mem_union_left _ (mem_image.mpr ⟨index.symm (i,j.succ),mem_univ _,by simp [U,startMark]⟩)
   · cases b
     · exact mem_union_left _ (mem_image.mpr ⟨index.symm (i,0),mem_univ _,by simp [U,startMark]⟩)
     · exact mem_union_right _ (mem_image.mpr ⟨index.symm (i,Fin.last ell),mem_univ _,by simp [V,endMark]⟩)
 refine ⟨fun q => F (index.symm q),?_,?_⟩
 · intro q
   obtain ⟨start,finish,valid,sub,fresh⟩:=data (index.symm q)
   exact ⟨by simpa [U] using start,by simpa [V] using finish,valid,sub,fresh.mono_right markSub⟩
 · exact fun _ _ ne => apart (fun h => ne (index.symm.injective h))
end PathPrescribedConnectors
end

section
namespace PathFourBlocks
open Finset KzCyclicPrescribed KzRandomSwitcher KzShortPathPack
 PathThreeIndexed PathPrescribedConnectors
theorem build {n m ell:ℕ} (hn:0 < n)
   (points:Fin m × Mark ell ↪ Host n)
   (label:Fin m × Fin ell ↪ Fin n)
   (edgeColour:∀ i j,nd n hn (points (i,.inl (j,false))) (points (i,.inl (j,true)))=label (i,j))
   (s:Finset (Fin n ⊕ Host n)) (clean:∀ i,Sum.inl (label i) ∉ s)
   (P:Fin m × Fin (ell+1)→Path₃ n)
   (data:∀ q,(P q).u=points (q.1,startMark q.2)∧(P q).v=points (q.1,endMark q.2) ∧
     Valid hn (P q)∧block hn (P q) ⊆ s∧Disjoint (inner (P q)) (univ.image points)) :
   ∃ Q:Fin m × Fin ell→Fin 5→Host n,
     ∀ i j,Function.Injective (Q (i,j)) ∧
       Q (i,j) 0=points (i,startMark j.castSucc) ∧
       Q (i,j) 4=points (i,startMark j.succ) ∧
       (∀ a,Q (i,j) a=points (i,startMark j.castSucc) ∨
         Q (i,j) a=points (i,startMark j.succ) ∨
         Q (i,j) a∈insert (points (i,endMark j.castSucc)) (inner (P (i,j.castSucc)))) ∧
       Function.Injective (fun a:Fin 4 => nd n hn (Q (i,j) a.castSucc) (Q (i,j) a.succ)) ∧
       PathBatchChain.palette (nd n hn) (Q (i,j)) =
         insert (label (i,j)) (palette hn (P (i,j.castSucc))):=by
 have one (q:Fin m × Fin ell) :
     ∃ R:Fin 5→Host n,
       Function.Injective R ∧
       R 0=points (q.1,startMark q.2.castSucc) ∧
       R 4=points (q.1,startMark q.2.succ) ∧
       (∀ a,R a=points (q.1,startMark q.2.castSucc) ∨
         R a=points (q.1,startMark q.2.succ) ∨
         R a∈insert (points (q.1,endMark q.2.castSucc)) (inner (P (q.1,q.2.castSucc)))) ∧
       Function.Injective (fun a:Fin 4 => nd n hn (R a.castSucc) (R a.succ)) ∧
       PathBatchChain.palette (nd n hn) R =
         insert (label q) (palette hn (P (q.1,q.2.castSucc))):=by
   let connector:=P (q.1,q.2.castSucc)
   obtain ⟨start,finish,valid,inside,avoids⟩:=data (q.1,q.2.castSucc)
   let next:=points (q.1,startMark q.2.succ)
   have vertexFresh (a:Fin 4):indexed connector a ≠ next:=by
     intro eq
     rcases indexed_cover connector a with first|last|interior
     · have same:=points.injective (start.symm.trans (first.symm.trans eq))
       have jEq:q.2.castSucc=q.2.succ:=start_injective (congrArg Prod.snd same)
       have vals:=congrArg Fin.val jEq
       simp only [Fin.val_castSucc,Fin.val_succ] at vals
       omega
     · have same:=points.injective (eq.symm.trans (last.trans finish))
       exact start_ne_end q.2.succ q.2.castSucc (congrArg Prod.snd same)
     · exact disjoint_left.mp avoids interior (eq.symm ▸ mem_image_of_mem points (mem_univ _))
   have colourEq:nd n hn connector.v next=label q:=by
     change nd n hn (P (q.1,q.2.castSucc)).v next=label q
     rw [finish]
     simpa [startMark,endMark,next] using edgeColour q.1 q.2
   have colourFresh:nd n hn connector.v next ∉ palette hn connector:=by
     rw [colourEq]
     exact fun haveColour => clean q (inside (inl_mem_disjSum.mpr haveColour))
   obtain ⟨R,inj,first,last,support,rainbow,colours⟩ :=
     add_edge connector valid next vertexFresh colourFresh
   refine ⟨R,inj,first.trans start,last,?_,rainbow,?_⟩
   · intro a
     rcases mem_union.mp (support a) with old|new
     · obtain ⟨j,_,eq⟩:=mem_image.mp old
       rw [← eq]
       rcases indexed_cover connector j with left|right|interior
       · exact Or.inl (left.trans start)
       · exact Or.inr (Or.inr (mem_insert.mpr (Or.inl (right.trans finish))))
       · exact Or.inr (Or.inr (mem_insert_of_mem interior))
     · exact Or.inr (Or.inl (mem_singleton.mp new))
   · exact colours.trans (congrArg (fun c => insert c (palette hn connector)) colourEq)
 choose Q works using one
 exact ⟨Q,fun i j => works (i,j)⟩
theorem prefixes {n m ell:ℕ} (hn:0 < n)
   (points:Fin m × Mark ell ↪ Host n) (label:Fin m × Fin ell ↪ Fin n)
   (edgeColour:∀ i j,nd n hn (points (i,.inl (j,false))) (points (i,.inl (j,true)))=label (i,j))
   (s:Finset (Fin n ⊕ Host n)) (clean:∀ i,Sum.inl (label i) ∉ s)
   (P:Fin m × Fin (ell+1)→Path₃ n)
   (data:∀ q,(P q).u=points (q.1,startMark q.2)∧(P q).v=points (q.1,endMark q.2) ∧
     Valid hn (P q)∧block hn (P q) ⊆ s∧Disjoint (inner (P q)) (univ.image points))
   (apart:Pairwise (fun i j => Disjoint (block hn (P i)) (block hn (P j)))) :
   ∃ R:Fin m→Fin (4*ell+1)→Host n,
     (∀ i,Function.Injective (R i)∧R i 0=points (i,.inr false) ∧
       R i (Fin.last (4*ell))=points (i,startMark (Fin.last ell)) ∧
       (∀ j,R i j∈(univ.image fun q => points (i,startMark q)) ∪
         univ.biUnion (fun q:Fin ell => insert (points (i,endMark q.castSucc)) (inner (P (i,q.castSucc))))) ∧
       Function.Injective (fun j:Fin (4*ell) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
     (∀ i,PathBatchChain.palette (nd n hn) (R i) =
       univ.biUnion (fun q:Fin ell => insert (label (i,q)) (palette hn (P (i,q.castSucc))))):=by
 let A:Fin m × Fin (ell+1) ↪ Host n :=
   ⟨fun q => points (q.1,startMark q.2),fun _ _ eq => by
     have h:=points.injective eq
     exact Prod.ext (congrArg (fun q:Fin m × Mark ell => q.1) h)
       (start_injective (congrArg (fun q:Fin m × Mark ell => q.2) h))⟩
 let connector (q:Fin m × Fin ell):=(q.1,q.2.castSucc)
 have connectorInj:Function.Injective connector:=by
   intro i j eq
   exact Prod.ext (congrArg (fun q:Fin m × Fin (ell+1) => q.1) eq)
     (Fin.castSucc_injective _ (congrArg (fun q:Fin m × Fin (ell+1) => q.2) eq))
 let mark (q:Fin m × Fin ell):=points (q.1,endMark q.2.castSucc)
 let W (q:Fin m × Fin ell):=insert (mark q) (inner (P (connector q)))
 have avoided (q:Fin m × Fin ell):Disjoint (W q) (univ.image A):=by
   rw [disjoint_left]
   intro z hz hA
   obtain ⟨i,_,eq⟩:=mem_image.mp hA
   rcases mem_insert.mp hz with h|h
   · exact start_ne_end i.2 q.2.castSucc (congrArg Prod.snd (points.injective (eq.trans h)))
   · exact disjoint_left.mp (data (connector q)).2.2.2.2 h
       (mem_image.mpr ⟨(i.1,startMark i.2),mem_univ _,eq⟩)
 have spaceApart:Pairwise (fun i j => Disjoint (W i) (W j)):=by
   intro i j ne
   rw [disjoint_left]
   intro z zi zj
   rcases mem_insert.mp zi with left|left <;> rcases mem_insert.mp zj with right|right
   · have same:=points.injective (left.symm.trans right)
     exact ne (Prod.ext (congrArg (fun q:Fin m × Mark ell => q.1) same)
       (Fin.castSucc_injective _ (end_injective (congrArg (fun q:Fin m × Mark ell => q.2) same))))
   · exact disjoint_left.mp (data (connector j)).2.2.2.2 right
       (mem_image.mpr ⟨(i.1,endMark i.2.castSucc),mem_univ _,left.symm⟩)
   · exact disjoint_left.mp (data (connector i)).2.2.2.2 left
       (mem_image.mpr ⟨(j.1,endMark j.2.castSucc),mem_univ _,right.symm⟩)
   · have a:Sum.inr z∈block hn (P (connector i)):=inr_mem_disjSum.mpr left
     exact disjoint_left.mp (apart (fun eq => ne (connectorInj eq))) a (inr_mem_disjSum.mpr right)
 obtain ⟨Q,valid⟩:=build hn points label edgeColour s clean P data
 have qpal (i:Fin m × Fin ell):PathBatchChain.palette (nd n hn) (Q i) =
     insert (label i) (palette hn (P (connector i))):=(valid i.1 i.2).2.2.2.2.2
 have pairwiseColours:Pairwise (fun i j =>
     Disjoint (PathBatchChain.palette (nd n hn) (Q i)) (PathBatchChain.palette (nd n hn) (Q j))):=by
   intro i j ne
   rw [qpal,qpal,disjoint_left]
   intro d di dj
   rcases mem_insert.mp di with l|l <;> rcases mem_insert.mp dj with r|r
   · exact ne (label.injective (l.symm.trans r))
   · exact clean i ((data (connector j)).2.2.2.1 (inl_mem_disjSum.mpr (l ▸ r)))
   · exact clean j ((data (connector i)).2.2.2.1 (inl_mem_disjSum.mpr (r ▸ l)))
   · have a:Sum.inl d∈block hn (P (connector i)):=inl_mem_disjSum.mpr l
     exact disjoint_left.mp (apart (fun eq => ne (connectorInj eq))) a (inl_mem_disjSum.mpr r)
 obtain ⟨R,result,sa,_,_,row⟩:=PathBatchChain.join (nd n hn) 4 ell A Q W
   (fun i => (valid i.1 i.2).1) (fun i => (valid i.1 i.2).2.1)
   (fun i => (valid i.1 i.2).2.2.1) (fun i => (valid i.1 i.2).2.2.2.1)
   avoided spaceApart (fun i => (valid i.1 i.2).2.2.2.2.1) pairwiseColours
 refine ⟨R,result,sa,?_⟩
 intro i
 simpa only [qpal,connector] using row i
end PathFourBlocks
end

section
namespace PathAppendBatches
open Finset PathBatchChain
theorem append {V K I:Type*} [DecidableEq V] [DecidableEq K] [Fintype I]
   (colour:V→V→K) (l m:ℕ)
   (P:I→Fin (l+1)→V) (Q:I→Fin (m+1)→V)
   (pinj:∀ i,Function.Injective (P i)) (qinj:∀ i,Function.Injective (Q i))
   (joint:∀ i,P i (Fin.last l)=Q i 0)
   (intersection:∀ i a b,P i a=Q i b→a=Fin.last l)
   (pr:∀ i,Function.Injective (fun a:Fin l => colour (P i a.castSucc) (P i a.succ)))
   (qr:∀ i,Function.Injective (fun a:Fin m => colour (Q i a.castSucc) (Q i a.succ)))
   (freshColours:∀ i,Disjoint (palette colour (P i)) (palette colour (Q i)))
   (vertexApart:Pairwise (fun i j => Disjoint (univ.image (P i) ∪ univ.image (Q i))
     (univ.image (P j) ∪ univ.image (Q j))))
   (colourApart:Pairwise (fun i j => Disjoint (palette colour (P i) ∪ palette colour (Q i))
     (palette colour (P j) ∪ palette colour (Q j)))) :
   ∃ R:I→Fin (l+m+1)→V,
     (∀ i,Function.Injective (R i)∧R i 0=P i 0 ∧
       R i (Fin.last (l+m))=Q i (Fin.last m) ∧
       (univ.image (R i) ⊆ univ.image (P i) ∪ univ.image (Q i)) ∧
       Function.Injective (fun a:Fin (l+m) => colour (R i a.castSucc) (R i a.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
     Pairwise (fun i j => Disjoint (palette colour (R i)) (palette colour (R j))) ∧
     univ.biUnion (fun i => palette colour (R i)) =
       (univ.biUnion fun i => palette colour (P i)) ∪ univ.biUnion (fun i => palette colour (Q i)):=by
 let R (i:I):=PathAppend.append (P i) (Q i)
 have support (i:I):univ.image (R i) ⊆ univ.image (P i) ∪ univ.image (Q i):=by
   intro x hx
   obtain ⟨j,_,rfl⟩:=mem_image.mp hx
   exact PathAppend.support (P i) (Q i) (joint i) j
 have pal (i:I):palette colour (R i)=palette colour (P i) ∪ palette colour (Q i) :=
   PathAppend.colour_image colour (P i) (Q i) (joint i)
 refine ⟨R,?_,?_,?_,?_⟩
 · intro i
   have ends:=PathAppend.endpoints (P i) (Q i) (joint i)
   refine ⟨PathAppend.injective_of_intersection _ _ (pinj i) (qinj i) (intersection i),
     ends.1,ends.2,support i,?_⟩
   apply PathAppend.rainbow colour (P i) (Q i) (joint i) (pr i) (qr i)
   intro a b eq
   exact disjoint_left.mp (freshColours i)
     (mem_image_of_mem _ (mem_univ a))
     (mem_image.mpr ⟨b,mem_univ _,eq.symm⟩)
 · exact fun i j ne => (vertexApart ne).mono (support i) (support j)
 · intro i j ne
   rw [pal,pal]
   exact colourApart ne
 · ext d
   simp only [pal,mem_biUnion,mem_univ,true_and,mem_union]
   exact exists_or
end PathAppendBatches
end

section
namespace PathSmallColourAssembly
open Finset KzCyclicPrescribed KzRandomSwitcher KzShortPathPack
 PathThreeIndexed PathPrescribedConnectors
theorem assemble {n m ell:ℕ} (hn:0 < n)
   (points:Fin m × Mark ell ↪ Host n) (label:Fin m × Fin ell ↪ Fin n)
   (edgeColour:∀ i j,nd n hn (points (i,.inl (j,false))) (points (i,.inl (j,true)))=label (i,j))
   (s:Finset (Fin n ⊕ Host n)) (clean:∀ i,Sum.inl (label i) ∉ s)
   (P:Fin m × Fin (ell+1)→Path₃ n)
   (data:∀ q,(P q).u=points (q.1,startMark q.2)∧(P q).v=points (q.1,endMark q.2) ∧
     Valid hn (P q)∧block hn (P q) ⊆ s∧Disjoint (inner (P q)) (univ.image points))
   (apart:Pairwise (fun i j => Disjoint (block hn (P i)) (block hn (P j)))) :
   ∃ R:Fin m→Fin (4*ell+3+1)→Host n,
     (∀ i,Function.Injective (R i)∧R i 0=points (i,.inr false) ∧
       R i (Fin.last (4*ell+3))=points (i,.inr true) ∧
       (∀ j,R i j∈univ.image points ∨ Sum.inr (R i j)∈s) ∧
       Function.Injective (fun j:Fin (4*ell+3) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
     Pairwise (fun i j => Disjoint (PathBatchChain.palette (nd n hn) (R i))
       (PathBatchChain.palette (nd n hn) (R j))) ∧
     univ.biUnion (fun i => PathBatchChain.palette (nd n hn) (R i)) =
       univ.image label ∪ univ.biUnion (fun q => palette hn (P q)):=by
 classical
 let pal {k:ℕ}:=@PathBatchChain.palette (Host n) (Fin n) _ k (nd n hn)
 let last (i:Fin m):=(i,Fin.last ell)
 let tail (i:Fin m):=indexed (P (last i))
 obtain ⟨pre,props,preApart,prePal⟩:=PathFourBlocks.prefixes hn points label edgeColour s clean P data apart
 have tailClass (i:Fin m) (j:Fin 4) :
     tail i j=points (i,startMark (Fin.last ell)) ∨
     tail i j=points (i,endMark (Fin.last ell)) ∨ tail i j∈inner (P (last i)):=by
   rcases indexed_cover (P (last i)) j with a|b|c
   · exact Or.inl (a.trans (data (last i)).1)
   · exact Or.inr (Or.inl (b.trans (data (last i)).2.1))
   · exact Or.inr (Or.inr c)
 have innerClean (q:Fin m × Fin (ell+1)) {z:Host n} (hz:z∈inner (P q)) (a:Fin m × Mark ell) :
     points a ≠ z:=fun eq => disjoint_left.mp (data q).2.2.2.2 hz
       (mem_image.mpr ⟨a,mem_univ _,eq⟩)
 have innerApart {q r:Fin m × Fin (ell+1)} (ne:q ≠ r) {z:Host n}
     (hz:z∈inner (P q)) (hr:z∈inner (P r)):False:=by
   have zq:Sum.inr z∈block hn (P q):=inr_mem_disjSum.mpr hz
   exact disjoint_left.mp (apart ne) zq (inr_mem_disjSum.mpr hr)
 have meet (i j:Fin m) (a:Fin (4*ell+1)) (b:Fin 4)
     (eq:pre i a=tail j b):i=j∧a=Fin.last (4*ell):=by
   have support:=(props i).2.2.2.1 a
   rcases tailClass j b with first|finish|inside
   · have h:pre i a=points (j,startMark (Fin.last ell)):=eq.trans first
     have same:i=j:=by
       rcases mem_union.mp support with start|other
       · obtain ⟨q,_,hq⟩:=mem_image.mp start
         exact congrArg Prod.fst (points.injective (hq.trans h))
       · obtain ⟨q,_,hq⟩:=mem_biUnion.mp other
         rcases mem_insert.mp hq with marked|old
         · exact (start_ne_end (Fin.last ell) q.castSucc
             (congrArg Prod.snd (points.injective (h.symm.trans marked)))).elim
         · exact (innerClean (i,q.castSucc) old _ h.symm).elim
     subst j
     exact ⟨rfl,(props i).1 (h.trans (props i).2.2.1.symm)⟩
   · have h:pre i a=points (j,endMark (Fin.last ell)):=eq.trans finish
     rcases mem_union.mp support with start|other
     · obtain ⟨q,_,hq⟩:=mem_image.mp start
       exact (start_ne_end _ _ (congrArg Prod.snd (points.injective (hq.trans h)))).elim
     · obtain ⟨q,_,hq⟩:=mem_biUnion.mp other
       rcases mem_insert.mp hq with marked|old
       · have markEq:=end_injective (congrArg Prod.snd (points.injective (marked.symm.trans h)))
         exact (Fin.castSucc_ne_last q markEq).elim
       · exact (innerClean (i,q.castSucc) old _ h.symm).elim
   · have h:pre i a∈inner (P (last j)):=eq ▸ inside
     rcases mem_union.mp support with start|other
     · obtain ⟨q,_,hq⟩:=mem_image.mp start
       exact (innerClean (last j) h _ hq).elim
     · obtain ⟨q,_,hq⟩:=mem_biUnion.mp other
       rcases mem_insert.mp hq with marked|old
       · exact (innerClean (last j) h _ marked.symm).elim
       · exact (innerApart (fun e => Fin.castSucc_ne_last q (congrArg Prod.snd e)) old h).elim
 have tailApart:Pairwise (fun i j => Disjoint (univ.image (tail i)) (univ.image (tail j))):=by
   intro i j ne
   rw [disjoint_left]
   intro z hi hj
   obtain ⟨a,_,ha⟩:=mem_image.mp hi
   obtain ⟨b,_,hb⟩:=mem_image.mp hj
   have sideI:(∃ c:Mark ell,points (i,c)=z) ∨ z∈inner (P (last i)):=by
     rcases tailClass i a with first|finish|inside
     · exact Or.inl ⟨_,first.symm.trans ha⟩
     · exact Or.inl ⟨_,finish.symm.trans ha⟩
     · exact Or.inr (ha ▸ inside)
   have sideJ:(∃ c:Mark ell,points (j,c)=z) ∨ z∈inner (P (last j)):=by
     rcases tailClass j b with first|finish|inside
     · exact Or.inl ⟨_,first.symm.trans hb⟩
     · exact Or.inl ⟨_,finish.symm.trans hb⟩
     · exact Or.inr (hb ▸ inside)
   rcases sideI with ⟨a,ha⟩|ha <;> rcases sideJ with ⟨b,hb⟩|hb
   · exact ne (congrArg Prod.fst (points.injective (ha.trans hb.symm)))
   · exact innerClean (last j) hb _ ha
   · exact innerClean (last i) ha _ hb
   · exact innerApart (fun eq => ne (congrArg Prod.fst eq)) ha hb
 have mixedApart (i j:Fin m) (ne:i ≠ j) :
     Disjoint (univ.image (pre i)) (univ.image (tail j)):=by
   rw [disjoint_left]
   intro z hi hj
   obtain ⟨a,_,ha⟩:=mem_image.mp hi
   obtain ⟨b,_,hb⟩:=mem_image.mp hj
   exact ne (meet i j a b (ha.trans hb.symm)).1
 let rowLabels (i:Fin m):=univ.image (fun q:Fin ell => label (i,q))
 let rowConnectors (i:Fin m):=univ.biUnion (fun q:Fin (ell+1) => palette hn (P (i,q)))
 have tailPal (i:Fin m) :
     PathBatchChain.palette (nd n hn) (tail i)=palette hn (P (last i)):=indexed_palette hn _
 have rowPal (i:Fin m):pal (pre i) ∪ pal (tail i)=rowLabels i ∪ rowConnectors i:=by
   dsimp only [pal]
   rw [prePal,tailPal]
   ext c
   simp only [rowLabels,rowConnectors,last,mem_union,mem_biUnion,mem_image,mem_insert,mem_univ,true_and]
   constructor
   · rintro (⟨q,h|h⟩|h)
     · exact Or.inl ⟨q,h.symm⟩
     · exact Or.inr ⟨q.castSucc,h⟩
     · exact Or.inr ⟨Fin.last ell,h⟩
   · rintro (⟨q,h⟩|⟨q,h⟩)
     · exact Or.inl ⟨q,Or.inl h.symm⟩
     · induction q using Fin.lastCases with
       | last => exact Or.inr h
       | cast q => exact Or.inl ⟨q,Or.inr h⟩
 have connectorColour {q:Fin m × Fin (ell+1)} {c:Fin n} (hc:c∈palette hn (P q)) :
     Sum.inl c∈s:=(data q).2.2.2.1 (inl_mem_disjSum.mpr hc)
 have colourDisj {q r:Fin m × Fin (ell+1)} (ne:q ≠ r) {c:Fin n}
     (hc:c∈palette hn (P q)) (hd:c∈palette hn (P r)):False:=by
   have c1:Sum.inl c∈block hn (P q):=inl_mem_disjSum.mpr hc
   exact disjoint_left.mp (apart ne) c1 (inl_mem_disjSum.mpr hd)
 have joined (i:Fin m):pre i (Fin.last (4*ell))=tail i 0 :=
   (props i).2.2.1.trans (data (last i)).1.symm
 obtain ⟨R,result,vertexDisjoint,colourDisjoint,paletteUnion⟩ :=
   PathAppendBatches.append (nd n hn) (4*ell) 3 pre tail
     (fun i => (props i).1) (fun i => indexed_injective (data (last i)).2.2.1) joined
     (fun i a b eq => (meet i i a b eq).2)
     (fun i => (props i).2.2.2.2) (fun i => indexed_rainbow (data (last i)).2.2.1)
     (by
       intro i
       rw [prePal,tailPal,disjoint_left]
       intro c hc hd
       obtain ⟨q,_,hq⟩:=mem_biUnion.mp hc
       rcases mem_insert.mp hq with h|h
       · exact clean (i,q) (h ▸ connectorColour hd)
       · exact colourDisj (fun e => Fin.castSucc_ne_last q (congrArg Prod.snd e)) h hd)
     (fun _ _ ne => disjoint_union_left.mpr
       ⟨disjoint_union_right.mpr ⟨preApart ne,mixedApart _ _ ne⟩,
        disjoint_union_right.mpr ⟨(mixedApart _ _ ne.symm).symm,tailApart ne⟩⟩)
     (by
       intro i j ne
       change Disjoint (pal (pre i) ∪ pal (tail i)) (pal (pre j) ∪ pal (tail j))
       rw [rowPal,rowPal,disjoint_left]
       intro c ci cj
       rcases mem_union.mp ci with l|l <;> rcases mem_union.mp cj with r|r
       · obtain ⟨a,_,ha⟩:=mem_image.mp l
         obtain ⟨b,_,hb⟩:=mem_image.mp r
         exact ne (congrArg Prod.fst (label.injective (ha.trans hb.symm)))
       · obtain ⟨a,_,rfl⟩:=mem_image.mp l
         obtain ⟨b,_,hb⟩:=mem_biUnion.mp r
         exact clean (i,a) (connectorColour hb)
       · obtain ⟨a,_,rfl⟩:=mem_image.mp r
         obtain ⟨b,_,hb⟩:=mem_biUnion.mp l
         exact clean (j,a) (connectorColour hb)
       · obtain ⟨a,_,ha⟩:=mem_biUnion.mp l
         obtain ⟨b,_,hb⟩:=mem_biUnion.mp r
         exact colourDisj (fun e => ne (congrArg Prod.fst e)) ha hb)
 refine ⟨R,?_,vertexDisjoint,colourDisjoint,?_⟩
 · intro i
   obtain ⟨inj,start,finish,inside,rainbow⟩:=result i
   have rightEnd:tail i (Fin.last 3)=points (i,.inr true):=by
     change (P (last i)).v=points (i,.inr true)
     simpa [last,endMark] using (data (last i)).2.1
   refine ⟨inj,start.trans (props i).2.1,finish.trans rightEnd,?_,rainbow⟩
   intro j
   rcases mem_union.mp (inside (mem_image_of_mem _ (mem_univ j))) with preMem|tailMem
   · obtain ⟨a,_,eq⟩:=mem_image.mp preMem
     rw [← eq]
     rcases mem_union.mp ((props i).2.2.2.1 a) with start|foot
     · obtain ⟨q,_,eq⟩:=mem_image.mp start
       exact Or.inl (mem_image.mpr ⟨(i,startMark q),mem_univ _,eq⟩)
     · obtain ⟨q,_,hq⟩:=mem_biUnion.mp foot
       rcases mem_insert.mp hq with mark|inner
       · exact Or.inl (mem_image.mpr ⟨(i,endMark q.castSucc),mem_univ _,mark.symm⟩)
       · exact Or.inr ((data (i,q.castSucc)).2.2.2.1 (inr_mem_disjSum.mpr inner))
   · obtain ⟨a,_,eq⟩:=mem_image.mp tailMem
     rw [← eq]
     rcases tailClass i a with start|finish|inside
     · exact Or.inl (mem_image.mpr ⟨(i,startMark (Fin.last ell)),mem_univ _,start.symm⟩)
     · exact Or.inl (mem_image.mpr ⟨(i,endMark (Fin.last ell)),mem_univ _,finish.symm⟩)
     · exact Or.inr ((data (last i)).2.2.2.1 (inr_mem_disjSum.mpr inside))
 · rw [paletteUnion]
   ext c
   simp only [mem_union,mem_biUnion,mem_image,mem_univ,true_and]
   constructor
   · rintro (⟨i,hi⟩|⟨i,hi⟩)
     · have h:c∈rowLabels i ∪ rowConnectors i:=rowPal i ▸ mem_union_left _ hi
       rcases mem_union.mp h with l|r
       · obtain ⟨j,_,hj⟩:=mem_image.mp l
         exact Or.inl ⟨(i,j),hj⟩
       · obtain ⟨j,_,hj⟩:=mem_biUnion.mp r
         exact Or.inr ⟨(i,j),hj⟩
     · exact Or.inr ⟨last i,(tailPal i) ▸ hi⟩
   · rintro (⟨⟨i,j⟩,hj⟩|⟨⟨i,j⟩,hj⟩)
     · have h:c∈pal (pre i) ∪ pal (tail i) :=
         (rowPal i).symm ▸ mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,hj⟩)
       exact (mem_union.mp h).imp (fun a => ⟨i,a⟩) (fun a => ⟨i,a⟩)
     · have h:c∈pal (pre i) ∪ pal (tail i) :=
         (rowPal i).symm ▸ mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
       exact (mem_union.mp h).imp (fun a => ⟨i,a⟩) (fun a => ⟨i,a⟩)
end PathSmallColourAssembly
end

section
namespace PathPrescribedEdges
open Finset KzRandomSwitcher
theorem choose_edges {n slots:ℕ} (hn:0 < n)
   (vertices terminals:Finset (Fin (2*n+1))) (required spare:Finset (Fin n))
   (enoughSlots:required.card≤ slots) (enoughColours:slots≤ (required ∪ spare).card)
   (replete:∀ d∈required ∪ spare,(terminals.card+2*slots)*4 <
     (edges (nd n hn) vertices vertices d).card) :
   ∃ (label:Fin slots ↪ Fin n) (E:Fin slots→Fin (2*n+1) × Fin (2*n+1)),
     required ⊆ univ.image label∧univ.image label ⊆ required ∪ spare ∧
     (∀ i,(E i).1∈vertices∧(E i).2∈vertices∧(E i).1 ≠ (E i).2 ∧
       (E i).1 ∉ terminals∧(E i).2 ∉ terminals∧nd n hn (E i).1 (E i).2=label i) ∧
     Pairwise (fun i j => Disjoint ({(E i).1,(E i).2}:Finset (Fin (2*n+1))) {(E j).1,(E j).2}):=by
 classical
 obtain ⟨selected,includes,within,size⟩:=exists_subsuperset_card_eq
   (subset_union_left:required ⊆ required ∪ spare) enoughSlots enoughColours
 let iso:=(selected.equivFinOfCardEq size).symm
 let label:Fin slots ↪ Fin n:=iso.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
 have labelSet:univ.image label=selected:=by
   ext d
   constructor
   · intro h
     obtain ⟨i,_,rfl⟩:=mem_image.mp h
     exact (iso i).property
   · intro h
     exact mem_image.mpr ⟨iso.symm ⟨d,h⟩,mem_univ _,by simp [label]⟩
 obtain ⟨E,good,apart⟩:=KzSwitcher.choose_bases
   (fun i => edges (nd n hn) vertices vertices (label i)) terminals
   (fun i w => edge_load (nd n hn) (nd_symm hn) (nd_two hn) vertices vertices (label i) w)
   (fun i => lt_of_le_of_lt (by have:=i.isLt; omega) (replete (label i) (within (iso i).property)))
 refine ⟨label,E,labelSet ▸ includes,labelSet ▸ within,?_,apart⟩
 intro i
 obtain ⟨edge,first,last⟩:=good i
 obtain ⟨membership,different,rightColour⟩:=mem_filter.mp edge
 exact ⟨(mem_product.mp membership).1,(mem_product.mp membership).2,different,first,last,rightColour⟩
end PathPrescribedEdges
end

section
namespace PathSmallColourCover
open Finset KzCyclicPrescribed KzRandomSwitcher PathPrescribedConnectors
theorem cover {n m ell:ℕ} (hn:0 < n) (outside:Fin m × Bool ↪ Host n)
   (vertices:Finset (Host n)) (required spare:Finset (Fin n))
   (s:Finset (Fin n ⊕ Host n)) (k:ℕ)
   (enoughSlots:required.card≤ m*ell) (enoughColours:m*ell≤ (required ∪ spare).card)
   (replete:∀ d∈required ∪ spare,((univ.image outside).card+2*(m*ell))*4 <
     (edges (nd n hn) vertices vertices d).card)
   (separate:∀ d∈required ∪ spare,Sum.inl d ∉ s)
   (connectors:KzShortConnections.Robust hn s k) (budget:7*(m*(ell+1))≤ k) :
   ∃ R:Fin m→Fin (4*ell+3+1)→Host n,
     (∀ i,Function.Injective (R i)∧R i 0=outside (i,false) ∧
       R i (Fin.last (4*ell+3))=outside (i,true) ∧
       (∀ j,j ≠ 0→j ≠ Fin.last (4*ell+3)→R i j∈vertices ∨ Sum.inr (R i j)∈s) ∧
       Function.Injective (fun j:Fin (4*ell+3) => nd n hn (R i j.castSucc) (R i j.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (R i)) (univ.image (R j))) ∧
     Pairwise (fun i j => Disjoint (PathBatchChain.palette (nd n hn) (R i))
       (PathBatchChain.palette (nd n hn) (R j))) ∧
     required ⊆ univ.biUnion (fun i => PathBatchChain.palette (nd n hn) (R i)) ∧
     ∀ d∈univ.biUnion (fun i => PathBatchChain.palette (nd n hn) (R i)),
       d∈required ∪ spare ∨ Sum.inl d∈s:=by
 obtain ⟨labels,E,requiredIn,allowed,edgeData,edgesApart⟩:=PathPrescribedEdges.choose_edges
   hn vertices (univ.image outside) required spare enoughSlots enoughColours replete
 let index:Fin m × Fin ell ≃ Fin (m*ell) :=
   Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
 let sorted (q:Fin m × Fin ell):=E (index q)
 let picked:=index.toEmbedding.trans labels
 have samePalette:univ.image picked=univ.image labels:=by
   ext d
   constructor
   · intro h
     obtain ⟨q,_,eq⟩:=mem_image.mp h
     exact mem_image.mpr ⟨index q,mem_univ _,eq⟩
   · intro h
     obtain ⟨q,_,eq⟩:=mem_image.mp h
     exact mem_image.mpr ⟨index.symm q,mem_univ _,by simpa [picked] using eq⟩
 obtain ⟨points,endpoints,marked⟩:=mark_vertices outside sorted
   (fun q => (edgeData (index q)).2.2.1)
   (fun q => ⟨(edgeData (index q)).2.2.2.1,(edgeData (index q)).2.2.2.2.1⟩)
   (fun _ _ ne => edgesApart (fun eq => ne (index.injective eq)))
 obtain ⟨P,data,apart⟩:=connect hn s k connectors budget points
 have labelEq (i:Fin m) (j:Fin ell) :
     nd n hn (points (i,.inl (j,false))) (points (i,.inl (j,true)))=picked (i,j):=by
   rw [(marked i j).1,(marked i j).2]
   exact (edgeData (index (i,j))).2.2.2.2.2
 obtain ⟨R,result,vert,colours,total⟩:=PathSmallColourAssembly.assemble hn points picked
   labelEq s (fun q => separate _ (allowed (mem_image_of_mem labels (mem_univ (index q))))) P data apart
 have first (i:Fin m):R i 0=outside (i,false):=(result i).2.1.trans (endpoints i false)
 have last (i:Fin m):R i (Fin.last (4*ell+3))=outside (i,true) :=
   (result i).2.2.1.trans (endpoints i true)
 refine ⟨R,?_,vert,colours,?_,?_⟩
 · intro i
   refine ⟨(result i).1,first i,last i,?_,(result i).2.2.2.2⟩
   intro j nonfirst nonlast
   rcases (result i).2.2.2.1 j with markedMem|sampled
   · obtain ⟨⟨row,(⟨a,b⟩|b)⟩,_,eq⟩:=mem_image.mp markedMem
     · left
       cases b
       · rw [← eq,(marked row a).1]
         exact (edgeData (index (row,a))).1
       · rw [← eq,(marked row a).2]
         exact (edgeData (index (row,a))).2.1
     · rw [endpoints] at eq
       have same:row=i:=by
         by_contra ne
         apply disjoint_left.mp (vert (fun eq:i=row => ne eq.symm))
           (mem_image_of_mem (R i) (mem_univ j))
         cases b
         · exact mem_image.mpr ⟨0,mem_univ _,(first row).trans eq⟩
         · exact mem_image.mpr ⟨Fin.last (4*ell+3),mem_univ _,(last row).trans eq⟩
       subst row
       cases b
       · exact (nonfirst ((result i).1 (eq.symm.trans (first i).symm))).elim
       · exact (nonlast ((result i).1 (eq.symm.trans (last i).symm))).elim
   · exact Or.inr sampled
 · rw [total,samePalette]
   exact requiredIn.trans subset_union_left
 · intro d hd
   rw [total,samePalette] at hd
   rcases mem_union.mp hd with selected|extra
   · exact Or.inl (allowed selected)
   · obtain ⟨q,_,hq⟩:=mem_biUnion.mp extra
     exact Or.inr ((data q).2.2.2.1 (inl_mem_disjSum.mpr hq))
end PathSmallColourCover
end

section
namespace PathSmallEvent
open Finset KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
 KzRandomSwitcher PathFinishingBatch KzCategoricalReservoir KzMatchingLayers
def Ready {n:ℕ} (hn:0 < n) (S:Finset (Fin n ⊕ Host n))
   (slots threshold budget:ℕ):Prop :=
 ∃ A B:Finset (Fin n ⊕ Host n),A ⊆ S∧B ⊆ S∧Disjoint A B ∧
   slots≤ A.toLeft.card ∧
   (∀ d,threshold < (edges (nd n hn) A.toRight A.toRight d).card) ∧
   KzShortConnections.Robust hn B budget
theorem from_reservoir {n m ell k s budget:ℕ} (hn:0 < n) (length:k=4*ell+3)
   (size:s≤ m*ell) (room:7*(m*(ell+1))≤ budget)
   (V:Finset (Host n)) (C:Finset (Fin n))
   (good:Ready hn (C.disjSum V) (m*ell) ((2*m+2*(m*ell))*4) budget) :
   ∀ D:Finset (Fin n),Disjoint D C→D.card≤ s →
     ∀ outside:Fin m × Bool ↪ Host n,
       ∃ B:Batch k (nd n hn) (fun i bit => outside (i,bit)) V (D ∪ C),D ⊆ B.used:=by
 subst k
 classical
 obtain ⟨A,B,aSub,bSub,apart,slots,replete,ok⟩:=good
 intro D avoid small outside
 have vertA:A.toRight ⊆ V:=(subset_disjSum.mp aSub).2
 have vertB:B.toRight ⊆ V:=(subset_disjSum.mp bSub).2
 have clrA:A.toLeft ⊆ C:=(subset_disjSum.mp aSub).1
 have clrB:B.toLeft ⊆ C:=(subset_disjSum.mp bSub).1
 have count:(univ.image outside).card=2*m:=by
   rw [card_image_of_injective _ outside.injective,card_univ,Fintype.card_prod,Fintype.card_fin]
   simp [Nat.mul_comm]
 have pad:m*ell≤ (D ∪ A.toLeft).card:=slots.trans (card_le_card subset_union_right)
 have sep:∀ d∈D ∪ A.toLeft,Sum.inl d ∉ B:=by
   intro d hd hb
   rcases mem_union.mp hd with h|h
   · exact disjoint_left.mp avoid h (clrB (mem_toLeft.mpr hb))
   · exact disjoint_left.mp apart (mem_toLeft.mp h) hb
 obtain ⟨Y,info,vsep,csep,covers,allowed⟩:=PathSmallColourCover.cover hn outside
   A.toRight D A.toLeft B budget (small.trans size) pad (by simpa [count] using fun d _ => replete d)
   sep ok room
 let P:=Batch.of_family (nd n hn) (fun i bit => outside (i,bit)) V (D ∪ C) Y
   (fun i => (info i).1) (fun i => (info i).2.2.2.2) vsep csep
   (fun i => (info i).2.1) (fun i => (info i).2.2.1)
   (fun i j h0 hk => ((info i).2.2.2.1 j h0 hk).elim (fun h => vertA h) (fun h => vertB (mem_toRight.mpr h)))
   (fun i j => by
     have h:=allowed _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ j)⟩)
     exact h.elim (fun h => union_subset_union Subset.rfl clrA h) (fun h => mem_union_right _ (clrB (mem_toLeft.mpr h))))
 refine ⟨P,?_⟩
 intro d hd
 obtain ⟨i,_,hi⟩:=mem_biUnion.mp (covers hd)
 obtain ⟨j,_,eq⟩:=mem_image.mp hi
 exact mem_image.mpr ⟨(i,j),mem_univ _,eq⟩
theorem failure {n:ℕ} (hn:0 < n) (q a b δ:ℝ)
   (a0:0≤ a) (b0:0≤ b) (ab:a+b≤ q) (q1:q≤ 1)
   (δ0:0≤ δ) (δ1:δ≤ 1)
   (slots threshold budget candidates:ℕ)
   (slotsRoom:(slots:ℝ)≤ (a-2*δ)*n) (edgeRoom:(threshold:ℝ)≤ 2*a^2*n)
   (connectorRoom:14*candidates+8 < 2*n+1)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (S:Ω→Fin n ⊕ Host n→Bool) (law:HasLaw ρ S (fun _ => q)) :
   prob ρ (fun w => ¬Ready hn (bitSet (S w)) slots threshold budget) ≤
     Real.exp (-δ^2*n)+(2*n*Real.exp (-(a^4*n)/768) +
       (2*(n:ℝ)+1)^2*((2:ℝ)^budget*(1-b^5/2)^candidates)):=by
 classical
 let rate (j:Bool) (_:Fin n ⊕ Host n):=if j then b else a
 have nonneg (j) (v):0≤ rate j v:=by cases j <;> assumption
 have ratesTotal (v):∑ j,rate j v≤ q:=by simpa [rate,Fintype.sum_bool,add_comm] using ab
 obtain ⟨θ,T,θn,θlaw,Tlaw,Tsub,Tapart⟩ :=
   split ρ nn S (fun _ => q) rate (fun _ => q1) nonneg ratesTotal law
 let A:=T false
 let B:=T true
 have lawA:HasLaw θ A (rates a a):=by
   have same:rate false=rates a a:=by funext v; cases v <;> rfl
   exact same ▸ Tlaw false
 obtain ⟨lawV,lawC⟩:=KzFieldProjection.marginals θ A a a lawA
 let small (w:Ω × Labels (Fin n ⊕ Host n) Bool):=slots > (bitSet (A w)).toLeft.card
 let sparse (w:Ω × Labels (Fin n ⊕ Host n) Bool) :=
   ∃ d,(edges (nd n hn) (bitSet (A w)).toRight (bitSet (A w)).toRight d).card≤ threshold
 let missing (w:Ω × Labels (Fin n ⊕ Host n) Bool) :=
   ¬KzShortConnections.Robust hn (bitSet (B w)) budget
 have top (w):bitSet (fun d:Fin n => A w (.inl d))=(bitSet (A w)).toLeft:=by
   ext d
   simp [bitSet]
 have bottom (w):bitSet (fun v:Host n => A w (.inr v))=(bitSet (A w)).toRight:=by
   ext v
   simp [bitSet]
 have smallBound:prob θ small≤ Real.exp (-δ^2*n):=by
   let W w:=KzReservoirEnlargement.flip (fun d:Fin n => A w (.inl d))
   have flipC:=KzReservoirEnlargement.flip_law θ (fun w d => A w (.inl d)) (fun _ => a) lawC
   have comp (w):bitSet (W w)=(bitSet (A w)).toLeftᶜ:=by
     rw [← top]
     ext d
     simp [W,bitSet,KzReservoirEnlargement.flip]
   have a1:a≤ 1:=by linarith
   refine (prob_mono θ θn (F:=fun w => ((1-a)+2*δ)*Fintype.card (Fin n) <
     ((bitSet (W w)).card:ℝ)) ?_).trans ?_
   · intro w low
     have low':((bitSet (A w)).toLeft.card:ℝ) < slots:=by exact_mod_cast low
     have inside:(bitSet (A w)).toLeft.card≤ n:=by simpa using card_le_univ ((bitSet (A w)).toLeft)
     rw [comp,card_compl,Fintype.card_fin,Nat.cast_sub inside]
     linarith only [low',slotsRoom]
   · simpa only [Fintype.card_fin] using palette_tail θ θn (fun w => bitSet (W w))
       (1-a) δ (by linarith) (by linarith) δ0 δ1
       (PathLayerReservoir.cylinders_of_law θ W (1-a) flipC)
 have sparseBound:prob θ sparse≤ 2*n*Real.exp (-(a^4*n)/768):=by
   simpa only [sparse,bottom] using PathLayerRepletion.failure hn a a0 (by linarith)
     threshold edgeRoom θ θn (fun w v => A w (.inr v)) lawV
 have missingBound:prob θ missing≤ (2*(n:ℝ)+1)^2*((2:ℝ)^budget*(1-b^5/2)^candidates):=by
   unfold missing
   rw [Tlaw true (fun u => ¬KzShortConnections.Robust hn (bitSet u) budget)]
   exact KzShortConnections.robust_tail hn b b0 (by linarith) candidates budget connectorRoom
 rw [← θlaw]
 calc
   _≤ prob θ (fun w => small w ∨ (sparse w ∨ missing w)):=by
     apply prob_mono θ θn
     intro w no
     by_contra! good
     exact no ⟨bitSet (A w),bitSet (B w),Tsub false w,Tsub true w,Tapart w (by decide),
       Nat.le_of_not_gt good.1,fun d => lt_of_not_ge (fun h => good.2.1 ⟨d,h⟩),not_not.mp good.2.2⟩
   _≤ prob θ small+prob θ (fun w => sparse w ∨ missing w):=PathNearCatalogue.union_le θ θn _ _
   _≤ _:=add_le_add smallBound ((PathNearCatalogue.union_le θ θn _ _).trans
     (add_le_add sparseBound missingBound))
end PathSmallEvent
end

section
namespace PathLayerOrder
abbrev Slot (l:ℕ):=(Fin (l+1) × Bool) ⊕ Fin l
def index {l:ℕ}:Slot l→Fin (3*l+2)
 | .inl (q,false) => ⟨3*q.val,by have:=q.isLt; omega⟩
 | .inl (q,true) => ⟨3*q.val+1,by have:=q.isLt; omega⟩
 | .inr q => ⟨3*q.val+2,by have:=q.isLt; omega⟩
theorem index_injective (l:ℕ):Function.Injective (@index l):=by
 rintro (⟨i,b⟩|i) (⟨j,d⟩|j) eq
 · cases b <;> cases d
   · have vals:=congrArg Fin.val eq
     change 3*i.val=3*j.val at vals
     rw [show i=j from Fin.ext (by omega)]
   · have vals:=congrArg Fin.val eq
     change 3*i.val=3*j.val+1 at vals
     omega
   · have vals:=congrArg Fin.val eq
     change 3*i.val+1=3*j.val at vals
     omega
   · have vals:=congrArg Fin.val eq
     change 3*i.val+1=3*j.val+1 at vals
     rw [show i=j from Fin.ext (by omega)]
 · cases b
   · have vals:=congrArg Fin.val eq
     change 3*i.val=3*j.val+2 at vals
     omega
   · have vals:=congrArg Fin.val eq
     change 3*i.val+1=3*j.val+2 at vals
     omega
 · cases d
   · have vals:=congrArg Fin.val eq
     change 3*i.val+2=3*j.val at vals
     omega
   · have vals:=congrArg Fin.val eq
     change 3*i.val+2=3*j.val+1 at vals
     omega
 · have vals:=congrArg Fin.val eq
   change 3*i.val+2=3*j.val+2 at vals
   rw [show i=j from Fin.ext (by omega)]
theorem index_surjective (l:ℕ):Function.Surjective (@index l):=by
 intro j
 have within:=j.isLt
 by_cases rem0:j.val%3=0
 · let q:Fin (l+1):=⟨j.val/3,by omega⟩
   refine ⟨.inl (q,false),Fin.ext ?_⟩
   change 3*(j.val/3)=j.val
   omega
 by_cases rem1:j.val%3=1
 · let q:Fin (l+1):=⟨j.val/3,by omega⟩
   refine ⟨.inl (q,true),Fin.ext ?_⟩
   change 3*(j.val/3)+1=j.val
   omega
 · let q:Fin l:=⟨j.val/3,by omega⟩
   refine ⟨.inr q,Fin.ext ?_⟩
   change 3*(j.val/3)+2=j.val
   omega
noncomputable def order (l:ℕ):Slot l ≃ Fin (3*l+2) :=
 Equiv.ofBijective index ⟨index_injective l,index_surjective l⟩
theorem edge_slots {l:ℕ} (j:Fin (3*l+1)) :
   (∃ q:Fin (l+1),(order l).symm j.castSucc=.inl (q,false) ∧
     (order l).symm j.succ=.inl (q,true)) ∨
   (∃ q:Fin l,(order l).symm j.castSucc=.inl (q.castSucc,true) ∧
     (order l).symm j.succ=.inr q) ∨
   (∃ q:Fin l,(order l).symm j.castSucc=.inr q ∧
     (order l).symm j.succ=.inl (q.succ,false)):=by
 have within:=j.isLt
 have atIndex (j:Fin (3*l+2)) (q:Slot l) (h:index q=j):(order l).symm j=q :=
   (Equiv.symm_apply_eq _).mpr h.symm
 by_cases rem0:j.val%3=0
 · let q:Fin (l+1):=⟨j.val/3,by omega⟩
   refine Or.inl ⟨q,atIndex _ _ (Fin.ext ?_),atIndex _ _ (Fin.ext ?_)⟩
   · change 3*(j.val/3)=j.val
     omega
   · change 3*(j.val/3)+1=j.val+1
     omega
 by_cases rem1:j.val%3=1
 · let q:Fin l:=⟨j.val/3,by omega⟩
   refine Or.inr (Or.inl ⟨q,atIndex _ _ (Fin.ext ?_),atIndex _ _ (Fin.ext ?_)⟩)
   · change 3*(j.val/3)+1=j.val
     omega
   · change 3*(j.val/3)+2=j.val+1
     omega
 · let q:Fin l:=⟨j.val/3,by omega⟩
   refine Or.inr (Or.inr ⟨q,atIndex _ _ (Fin.ext ?_),atIndex _ _ (Fin.ext ?_)⟩)
   · change 3*(j.val/3)+2=j.val
     omega
   · change 3*(j.val/3+1)=j.val+1
     omega
end PathLayerOrder
end

section
namespace PathLayerSurvival
open Finset
theorem splice {A B:Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
   (left right:Finset A) (middle:Finset B) (f g:A→B) (a b extra:ℕ)
   (fInj:Set.InjOn f left) (gInj:Set.InjOn g right)
   (fMaps:∀ x∈left,f x∈middle) (gMaps:∀ x∈right,g x∈middle)
   (leftLarge:Fintype.card A≤ left.card+a) (rightLarge:Fintype.card A≤ right.card+b)
   (middleSmall:middle.card≤ Fintype.card A+extra) :
   ∃ (domain:Finset A) (next:A→A),(univ \ domain).card≤ a+b+extra ∧
     Set.InjOn next domain∧∀ x∈domain,x∈left∧next x∈right∧f x=g (next x):=by
 classical
 let domain:=left.filter (fun x => f x∈right.image g)
 have hit (x:A) (hx:x∈domain):∃ y∈right,g y=f x :=
   mem_image.mp (mem_filter.mp hx).2
 let next (x:A):=if hx:x∈domain then (hit x hx).choose else x
 have spec (x:A) (hx:x∈domain):x∈left∧next x∈right∧f x=g (next x):=by
   have h:=(hit x hx).choose_spec
   exact ⟨(mem_filter.mp hx).1,by simpa [next,hx] using h.1,by simpa [next,hx] using h.2.symm⟩
 have intersection:domain.image f=left.image f ∩ right.image g:=by
   ext z
   constructor
   · intro hz
     obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
     obtain ⟨xl,middle⟩:=mem_filter.mp hx
     exact mem_inter.mpr ⟨mem_image_of_mem f xl,middle⟩
   · intro hz
     obtain ⟨⟨x,xl,rfl⟩,xr⟩:=(mem_inter.mp hz).imp_left mem_image.mp
     exact mem_image_of_mem f (mem_filter.mpr ⟨xl,xr⟩)
 have unionSub:left.image f ∪ right.image g ⊆ middle:=by
   intro z hz
   rcases mem_union.mp hz with zl|zr
   · obtain ⟨x,hx,rfl⟩:=mem_image.mp zl
     exact fMaps x hx
   · obtain ⟨x,hx,rfl⟩:=mem_image.mp zr
     exact gMaps x hx
 have count:=card_union_add_card_inter (left.image f) (right.image g)
 have imageCard:(domain.image f).card=domain.card :=
   card_image_of_injOn (fun _ hx _ hy e => fInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 e)
 rw [← intersection,imageCard,card_image_of_injOn fInj,card_image_of_injOn gInj] at count
 have unionBound:=(card_le_card unionSub).trans middleSmall
 refine ⟨domain,next,?_,?_,spec⟩
 · rw [card_sdiff_of_subset (subset_univ _),card_univ]
   omega
 · intro x hx y hy eq
   obtain ⟨xl,_,fx⟩:=spec x hx
   obtain ⟨yl,_,fy⟩:=spec y hy
   exact fInj xl yl (fx.trans ((congrArg g eq).trans fy.symm))
theorem survive {A:Type*} [Fintype A] [DecidableEq A] (l r:ℕ)
   (next:Fin l→A→A) (domain:Fin l→Finset A)
   (injectiveOn:∀ i,Set.InjOn (next i) (domain i))
   (loss:∀ i,(univ \ domain i).card≤ r) :
   ∃ (S:Finset A) (position:Fin (l+1)→A→A),
     Fintype.card A≤ S.card+l*r ∧
     (∀ a∈S,position 0 a=a) ∧
     (∀ i,Set.InjOn (position i) S) ∧
     ∀ i (a:A),a∈S →
       position i.castSucc a∈domain i∧position i.succ a=next i (position i.castSucc a):=by
 induction l with
 | zero =>
     refine ⟨univ,fun _ a => a,by simp,fun _ _ => rfl,fun _ _ _ _ _ h => h,?_⟩
     exact fun i => i.elim0
 | succ l ih =>
     obtain ⟨S,pos,count,first,inj,edge⟩:=ih (fun i => next i.castSucc)
       (fun i => domain i.castSucc) (fun i => injectiveOn i.castSucc) (fun i => loss i.castSucc)
     let last:=Fin.last l
     let keep:=S.filter (fun a => pos last a∈domain last)
     let drop:=S.filter (fun a => pos last a ∉ domain last)
     have dropBound:drop.card≤ r:=by
       apply le_trans _ (loss last)
       apply card_le_card_of_injOn (pos last)
       · intro a ha
         exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
       · intro a ha b hb eq
         exact inj last (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq
     have partition:keep.card+drop.card=S.card :=
       card_filter_add_card_filter_not (s:=S) (fun a => pos last a∈domain last)
     let endPos (a:A):=next last (pos last a)
     let row:Fin (l+2)→A→A:=Fin.snoc pos endPos
     refine ⟨keep,row,by rw [Nat.succ_mul]; omega,?_,?_,?_⟩
     · intro a ha
       simpa [row] using first a (mem_filter.mp ha).1
     · intro i a ha b hb eq
       induction i using Fin.lastCases with
       | last =>
           have e:endPos a=endPos b:=by simpa [row] using eq
           exact inj last (mem_filter.mp ha).1 (mem_filter.mp hb).1
             (injectiveOn last (mem_filter.mp ha).2 (mem_filter.mp hb).2 e)
       | cast i =>
           exact inj i (mem_filter.mp ha).1 (mem_filter.mp hb).1 (by simpa [row] using eq)
     · intro i a ha
       induction i using Fin.lastCases with
       | last => simpa [row,endPos,last,Fin.succ_last] using (mem_filter.mp ha).2
       | cast i =>
           simpa only [row,← Fin.castSucc_succ,Fin.snoc_castSucc] using
             edge i a (mem_filter.mp ha).1
theorem link_matchings {A B:Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
   (l lossLeft lossRight excess:ℕ) (left right:Fin l→Finset A) (middle:Fin l→Finset B)
   (f g:Fin l→A→B)
   (fInj:∀ i,Set.InjOn (f i) (left i)) (gInj:∀ i,Set.InjOn (g i) (right i))
   (fMaps:∀ i x,x∈left i→f i x∈middle i)
   (gMaps:∀ i x,x∈right i→ g i x∈middle i)
   (leftLarge:∀ i,Fintype.card A≤ (left i).card+lossLeft)
   (rightLarge:∀ i,Fintype.card A≤ (right i).card+lossRight)
   (middleSmall:∀ i,(middle i).card≤ Fintype.card A+excess) :
   ∃ (S:Finset A) (position:Fin (l+1)→A→A) (joinVertex:Fin l→A→B),
     Fintype.card A≤ S.card+l*(lossLeft+lossRight+excess) ∧
     (∀ a∈S,position 0 a=a)∧(∀ i,Set.InjOn (position i) S) ∧
     (∀ i,Set.InjOn (joinVertex i) S) ∧
     ∀ i x,x∈S→position i.castSucc x∈left i∧position i.succ x∈right i ∧
       joinVertex i x∈middle i ∧
       f i (position i.castSucc x)=joinVertex i x∧g i (position i.succ x)=joinVertex i x:=by
 choose domain next deficit inj step using fun i =>
   splice (left i) (right i) (middle i) (f i) (g i) lossLeft lossRight excess
     (fInj i) (gInj i) (fMaps i) (gMaps i) (leftLarge i) (rightLarge i) (middleSmall i)
 obtain ⟨S,position,count,first,positionInj,traverse⟩ :=
   survive l (lossLeft+lossRight+excess) next domain inj deficit
 let joinVertex (i:Fin l) (x:A):=f i (position i.castSucc x)
 have matching (i:Fin l) (x:A) (hx:x∈S) :
     position i.castSucc x∈left i∧position i.succ x∈right i ∧
     f i (position i.castSucc x)=g i (position i.succ x):=by
   obtain ⟨inDomain,eq⟩:=traverse i x hx
   rw [eq]
   exact step i _ inDomain
 refine ⟨S,position,joinVertex,count,first,positionInj,?_,?_⟩
 · intro i x hx y hy eq
   exact positionInj i.castSucc hx hy <|
     fInj i (matching i x hx).1 (matching i y hy).1 eq
 · intro i x hx
   obtain ⟨lmem,rmem,agree⟩:=matching i x hx
   exact ⟨lmem,rmem,fMaps i _ lmem,rfl,agree.symm⟩
end PathLayerSurvival
end

section
namespace PathLayerEmbedding
open PathLayerOrder
abbrev Coordinates (l:ℕ) (A B:Type*):=(Fin (l+1) × A × Bool) ⊕ (Fin l × B)
end PathLayerEmbedding
end

section
namespace PathLayerColours
open PathLayerEmbedding
abbrev Edge (l:ℕ) (A:Type*):=(Fin (l+1) × A) ⊕ ((Fin l × A) ⊕ (Fin l × A))
def Active {l:ℕ} {A:Type*} (left right:Fin l→Finset A):Edge l A→Prop
 | .inl _ => True
 | .inr (.inl (q,a)) => a∈left q
 | .inr (.inr (q,a)) => a∈right q
def ends {l:ℕ} {A B V:Type*} (place:Coordinates l A B→V)
   (f g:Fin l→A→B):Edge l A→V × V
 | .inl (q,a) => (place (.inl (q,a,false)),place (.inl (q,a,true)))
 | .inr (.inl (q,a)) => (place (.inl (q.castSucc,a,true)),place (.inr (q,f q a)))
 | .inr (.inr (q,a)) => (place (.inr (q,g q a)),place (.inl (q.succ,a,false)))
end PathLayerColours
end

section
namespace PathLayerPool
open Finset PathLayerOrder PathLayerEmbedding PathLayerColours
def occupied {l:ℕ} {A V:Type*} (middle:Fin l→Finset V):Coordinates l A V→Prop
 | .inl _ => True
 | .inr (i,v) => v∈middle i
def place {l:ℕ} {A V:Type*} (marked:Fin (l+1) × A × Bool ↪ V):Coordinates l A V→V
 | .inl q => marked q
 | .inr q => q.2
theorem paths {A V K:Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
   {l:ℕ} (a b e:ℕ) (left right:Fin l→Finset A) (middle:Fin l→Finset V)
   (f g:Fin l→A→V) (marked:Fin (l+1) × A × Bool ↪ V)
   (vertices:Set V) (colour:V→V→K) (pool:Set K)
   (separate:Pairwise (fun i j => Disjoint (middle i) (middle j)))
   (markedOut:∀ i,Disjoint (univ.image marked) (middle i))
   (markedIn:∀ q,marked q∈vertices) (midIn:∀ i,↑(middle i) ⊆ vertices)
   (fInj:∀ i,Set.InjOn (f i) (left i)) (gInj:∀ i,Set.InjOn (g i) (right i))
   (fMaps:∀ i x,x∈left i→f i x∈middle i)
   (gMaps:∀ i x,x∈right i→ g i x∈middle i)
   (leftLarge:∀ i,Fintype.card A≤ (left i).card+a)
   (rightLarge:∀ i,Fintype.card A≤ (right i).card+b)
   (middleSmall:∀ i,(middle i).card≤ Fintype.card A+e)
   (colInj:Set.InjOn
     (fun j => colour (ends (place marked) f g j).1 (ends (place marked) f g j).2) {j | Active left right j})
   (within:∀ j,Active left right j→colour (ends (place marked) f g j).1 (ends (place marked) f g j).2∈pool) :
   ∃ (S:Finset A) (P:S × Fin (3*l+2) ↪ V),
     Fintype.card A≤ S.card+l*(a+b+e) ∧
     (∀ q,P q∈vertices) ∧
     Function.Injective (fun q:S × Fin (3*l+1) => colour (P (q.1,q.2.castSucc)) (P (q.1,q.2.succ))) ∧
     ∀ q:S × Fin (3*l+1),colour (P (q.1,q.2.castSucc)) (P (q.1,q.2.succ))∈pool:=by
 have inj:Set.InjOn (place marked) {q | occupied middle q}:=by
   rintro (p|⟨i,v⟩) hp (q|⟨j,w⟩) hq eq
   · exact congrArg Sum.inl (marked.injective eq)
   · change marked p=w at eq
     exact (disjoint_left.mp (markedOut j) (mem_image.mpr ⟨p,mem_univ _,eq⟩) hq).elim
   · change v=marked q at eq
     exact (disjoint_left.mp (markedOut i) (mem_image.mpr ⟨q,mem_univ _,eq.symm⟩) hp).elim
   · change v=w at eq
     subst w
     have same:i=j:=by
       by_contra neq
       exact disjoint_left.mp (separate neq) hp hq
     subst j
     rfl
 obtain ⟨S,pos,mid,count,_,posInj,midInj,steps⟩ :=
   PathLayerSurvival.link_matchings l a b e left right middle f g
     fInj gInj fMaps gMaps leftLarge rightLarge middleSmall
 let coord (x:S):Slot l→ Coordinates l A V
   | .inl (i,d) => .inl (i,pos i x.val,d)
   | .inr i => .inr (i,mid i x.val)
 have valid (x:S) (j:Slot l):occupied middle (coord x j):=by
   rcases j with ⟨i,d⟩|i
   · trivial
   · exact (steps i x.val x.property).2.2.1
 have coordInj:Function.Injective (fun q:S × Slot l => coord q.1 q.2):=by
   rintro ⟨x,(⟨i,d⟩|i)⟩ ⟨y,(⟨j,c⟩|j)⟩ h
   · change Sum.inl (i,pos i x.val,d)=Sum.inl (j,pos j y.val,c) at h
     obtain ⟨rfl,h'⟩:=Prod.mk.inj (Sum.inl.inj h)
     obtain ⟨hx,rfl⟩:=Prod.mk.inj h'
     rw [show x=y from Subtype.ext (posInj i x.property y.property hx)]
   · cases h
   · cases h
   · change Sum.inr (i,mid i x.val)=Sum.inr (j,mid j y.val) at h
     obtain ⟨rfl,h'⟩:=Prod.mk.inj (Sum.inr.inj h)
     rw [show x=y from Subtype.ext (midInj i x.property y.property h')]
 let P:S × Fin (3*l+2) ↪ V :=
   ⟨fun q => place marked (coord q.1 ((order l).symm q.2)),fun x y h => by
     have same:(x.1,(order l).symm x.2)=(y.1,(order l).symm y.2) :=
       coordInj (inj (valid x.1 _) (valid y.1 _) h)
     exact Prod.ext (congrArg (fun q:S × Slot l => q.1) same)
       ((order l).symm.injective (congrArg (fun q:S × Slot l => q.2) same))⟩
 have key (x:S) (j:Fin (3*l+1)) :
     ∃ h:Edge l A,Active left right h ∧
       P (x,j.castSucc)=(ends (place marked) f g h).1 ∧
       P (x,j.succ)=(ends (place marked) f g h).2:=by
   rcases edge_slots j with ⟨i,h₁,h₂⟩|⟨i,h₁,h₂⟩|⟨i,h₁,h₂⟩
   · refine ⟨.inl (i,pos i x.val),trivial,?_,?_⟩ <;> simp [P,h₁,h₂,coord,ends,place]
   · obtain ⟨ld,_,_,hf,_⟩:=steps i x.val x.property
     refine ⟨.inr (.inl (i,pos i.castSucc x.val)),ld,?_,?_⟩ <;> simp [P,h₁,h₂,coord,ends,place,hf]
   · obtain ⟨_,rd,_,_,hg⟩:=steps i x.val x.property
     refine ⟨.inr (.inr (i,pos i.succ x.val)),rd,?_,?_⟩ <;> simp [P,h₁,h₂,coord,ends,place,hg]
 refine ⟨S,P,count,?_,?_,?_⟩
 · intro q
   change place marked (coord q.1 ((order l).symm q.2))∈vertices
   generalize h:(order l).symm q.2=j
   rcases j with ⟨i,d⟩|i
   · exact markedIn _
   · exact midIn i (valid q.1 (.inr i))
 · rintro ⟨x,i⟩ ⟨y,j⟩ eq
   obtain ⟨h,hh,ha,hb⟩:=key x i
   obtain ⟨d,hd,da,db⟩:=key y j
   have same:h=d:=colInj hh hd (by
     change colour (P (x,i.castSucc)) (P (x,i.succ))=colour (P (y,j.castSucc)) (P (y,j.succ)) at eq
     rwa [ha,hb,da,db] at eq)
   subst d
   obtain ⟨rows,indices⟩:=Prod.mk.inj (P.injective (ha.trans da.symm))
   exact Prod.ext rows (Fin.castSucc_injective _ indices)
 · rintro ⟨x,j⟩
   obtain ⟨h,ok,h₁,h₂⟩:=key x j
   change colour (P (x,j.castSucc)) (P (x,j.succ))∈pool
   rw [h₁,h₂]
   exact within h ok
end PathLayerPool
end

section
namespace PathMatchingRows
open Finset KzDistributive
theorem index {A V C:Type*} [Fintype A] [DecidableEq A] [DecidableEq V] [DecidableEq C]
   [Nonempty V] (col:V→V→C) (src:A ↪ V)
   (S T:Finset V) (D:Finset C) (M:Finset (V × V)) (loss:ℕ)
   (chosen:S ⊆ univ.image src) (count:Fintype.card A≤ S.card+loss)
   (matching:Covers col M S T D) :
   ∃ (rows:Finset A) (f:A→V),
     Fintype.card A≤ rows.card+loss ∧
     Set.InjOn f rows∧(∀ a∈rows,f a∈T) ∧
     Set.InjOn (fun a => col (src a) (f a)) rows ∧
     ∀ a∈rows,col (src a) (f a)∈D:=by
 classical
 let rows:=univ.filter (fun i => src i∈S)
 have selected:∀ a∈rows,∃ v,(src a,v)∈M:=by
   intro a ha
   have hs:=(mem_filter.mp ha).2
   rw [← matching.sources] at hs
   obtain ⟨⟨u,v⟩,hm,he⟩:=mem_image.mp hs
   change u=src a at he
   exact ⟨v,he ▸ hm⟩
 let f (a:A):=if h:a∈rows then Classical.choose (selected a h) else Classical.arbitrary V
 have assigned (a:A) (ha:a∈rows):(src a,f a)∈M:=by
   simpa [f,ha] using Classical.choose_spec (selected a ha)
 have image:rows.image src=S:=by
   ext x
   constructor
   · intro h
     obtain ⟨a,ha,rfl⟩:=mem_image.mp h
     exact (mem_filter.mp ha).2
   · intro h
     obtain ⟨a,_,rfl⟩:=mem_image.mp (chosen h)
     exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ a,h⟩,rfl⟩
 have cards:rows.card=S.card:=by
   rw [← image,card_image_of_injective _ src.injective]
 refine ⟨rows,f,by rwa [cards],?_,?_,?_,?_⟩
 · intro a ha b hb h
   have same:(src a,f a)=(src b,f b):=matching.target_inj (assigned a ha) (assigned b hb) h
   exact src.injective (congrArg Prod.fst same)
 · intro a ha
   exact matching.targets (mem_image_of_mem Prod.snd (assigned a ha))
 · intro a ha b hb h
   have same:(src a,f a)=(src b,f b):=matching.colour_inj (assigned a ha) (assigned b hb) h
   exact src.injective (congrArg Prod.fst same)
 · intro a ha
   rw [← matching.colours]
   exact mem_image_of_mem _ (assigned a ha)
end PathMatchingRows
end

section
namespace PathLayerCore
open Finset KzCyclicPrescribed KzRandomSwitcher KzFinishingLaw
 PathLayerColours
def label {l:ℕ} {A:Type*}:Edge l A→Option (Fin l × Bool)
 | .inl _ => none
 | .inr (.inl (i,_)) => some (i,false)
 | .inr (.inr (i,_)) => some (i,true)
theorem cores {n l w:ℕ} (hn:0 < n) (a b e:ℕ)
   (marked:Fin (l+1) × Fin w × Bool ↪ Host n)
   (Z:Fin l→Finset (Host n)) (pal:Option (Fin l × Bool)→Finset (Fin n))
   (U:Finset (Host n)) (D:Finset (Fin n))
   (separate:Pairwise (fun i j => Disjoint (Z i) (Z j)))
   (markedOut:∀ i,Disjoint (univ.image marked) (Z i))
   (markedIn:∀ q,marked q∈U) (midIn:∀ i,Z i ⊆ U)
   (small:∀ i,(Z i).card≤ w+e)
   (palApart:Pairwise (fun i j => Disjoint (pal i) (pal j)))
   (palIn:∀ j,pal j ⊆ D)
   (markedInj:Function.Injective (fun q:Fin (l+1) × Fin w =>
     nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))))
   (markedCol:∀ q:Fin (l+1) × Fin w,
     nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))∈pal none)
   (left:∀ i,middle hn (Z i) (pal (some (i,false))) w a)
   (right:∀ i,middle hn (Z i) (pal (some (i,true))) w b) :
   ∃ (S:Finset (Fin w)) (P:S × Fin (3*l+2) ↪ Host n),
     w≤ S.card+l*(a+b+e) ∧
     (∀ q,P q∈U) ∧
     Function.Injective (fun q:S × Fin (3*l+1) =>
       nd n hn (P (q.1,q.2.castSucc)) (P (q.1,q.2.succ))) ∧
     ∀ q:S × Fin (3*l+1),nd n hn (P (q.1,q.2.castSucc)) (P (q.1,q.2.succ))∈D:=by
 classical
 let src (i:Fin l) (side:Bool):Fin w ↪ Host n :=
   if side then
     ⟨fun x => marked (i.succ,x,false),fun _ _ h => congrArg (fun p:Fin (l+1) × Fin w × Bool => p.2.1)
       (marked.injective h)⟩
   else
     ⟨fun x => marked (i.castSucc,x,true),fun _ _ h => congrArg (fun p:Fin (l+1) × Fin w × Bool => p.2.1)
       (marked.injective h)⟩
 have catalogue (i:Fin l) (side:Bool) (loss:ℕ)
     (good:middle hn (Z i) (pal (some (i,side))) w loss) :
     ∃ (rows:Finset (Fin w)) (f:Fin w→Host n),
       w≤ rows.card+loss∧Set.InjOn f rows∧(∀ x∈rows,f x∈Z i) ∧
       Set.InjOn (fun x => nd n hn (src i side x) (f x)) rows ∧
       ∀ x∈rows,nd n hn (src i side x) (f x)∈pal (some (i,side)):=by
   let X:=univ.image (src i side)
   have sub:X ⊆ univ.image marked:=by
     intro v hv
     obtain ⟨x,_,rfl⟩:=mem_image.mp hv
     cases side
     · exact mem_image_of_mem marked (mem_univ (i.castSucc,x,true))
     · exact mem_image_of_mem marked (mem_univ (i.succ,x,false))
   have size:X.card=w:=by simp [X,card_image_of_injective _ (src i side).injective]
   obtain ⟨S,G,M,sSub,gSub,count,covers⟩:=good X ((markedOut i).mono_left sub) size.le
   rw [size] at count
   obtain ⟨rows,f,card,inj,map,colInj,colIn⟩ :=
     PathMatchingRows.index (nd n hn) (src i side) S (Z i) G M loss sSub
       (by simpa using count) covers
   exact ⟨rows,f,by simpa using card,inj,map,colInj,fun x hx => gSub (colIn x hx)⟩
 choose L f lc fi fm lf fl using fun i => catalogue i false a (left i)
 choose R g rc gi gm rg gr using fun i => catalogue i true b (right i)
 let col:=nd n hn
 let c (j:Edge l (Fin w)) :=
   col (ends (PathLayerPool.place marked) f g j).1
     (ends (PathLayerPool.place marked) f g j).2
 have allowed (j:Edge l (Fin w)) (h:Active L R j):c j∈pal (label j):=by
   rcases j with q|(⟨i,x⟩|⟨i,x⟩)
   · exact markedCol q
   · exact fl i x h
   · change nd n hn (g i x) (marked (i.succ,x,false))∈pal (some (i,true))
     rw [nd_symm hn]
     exact gr i x h
 have distinct:Set.InjOn c {j | Active L R j}:=by
   intro x hx y hy eq
   have tag:label x=label y:=by
     by_contra h
     exact disjoint_left.mp (palApart h) (allowed x hx) (eq.symm ▸ allowed y hy)
   rcases x with x|(⟨i,x⟩|⟨i,x⟩) <;> rcases y with y|(⟨j,y⟩|⟨j,y⟩)
   · exact congrArg Sum.inl (markedInj eq)
   · cases tag
   · cases tag
   · cases tag
   · obtain rfl:i=j:=congrArg Prod.fst (Option.some.inj tag)
     have eq':x=y:=lf i hx hy eq
     subst y
     rfl
   · have flag:false=true:=congrArg Prod.snd (Option.some.inj tag)
     cases flag
   · cases tag
   · have flag:true=false:=congrArg Prod.snd (Option.some.inj tag)
     cases flag
   · obtain rfl:i=j:=congrArg Prod.fst (Option.some.inj tag)
     change nd n hn (g i x) (marked (i.succ,x,false)) =
       nd n hn (g i y) (marked (i.succ,y,false)) at eq
     rw [nd_symm hn (g i x),nd_symm hn (g i y)] at eq
     have eq':x=y:=rg i hx hy eq
     subst y
     rfl
 simpa using PathLayerPool.paths a b e L R Z f g marked (↑U:Set (Host n))
   col (↑D:Set (Fin n)) separate markedOut markedIn midIn fi gi fm gm
   (fun i => by simpa using lc i) (fun i => by simpa using rc i)
   (fun i => by simpa using small i) distinct (fun j h => palIn _ (allowed j h))
end PathLayerCore
end

section
namespace PathLayerTerminalConnectors
open Finset KzCyclicPrescribed KzShortPathPack
theorem choose {n m d:ℕ} (hn:0 < n) (s:Finset (Fin n ⊕ Host n)) (k:ℕ)
   (available:KzShortConnections.Robust hn s k) (budget:7*(2*m)≤ k)
   (outside:Fin m × Bool ↪ Host n) (core:Fin m × Fin (d+1) ↪ Host n)
   (apart:Disjoint (univ.image outside) (univ.image core)) :
   ∃ F:Fin m × Bool→Path₃ n,
     (∀ i,(F (i,false)).u=outside (i,false)∧(F (i,false)).v=core (i,0) ∧
       (F (i,true)).u=core (i,Fin.last d)∧(F (i,true)).v=outside (i,true)) ∧
     (∀ q,Valid hn (F q)∧block hn (F q) ⊆ s ∧
       Disjoint (inner (F q)) (univ.image outside)) ∧
     Pairwise (fun i j => Disjoint (block hn (F i)) (block hn (F j))):=by
 classical
 let index:Fin (2*m) ≃ Fin m × Bool:=(Fintype.equivFinOfCardEq
   (by simp [Fintype.card_prod,Nat.mul_comm])).symm
 let front (i:Fin (2*m)):=if (index i).2 then core ((index i).1,Fin.last d)
   else outside ((index i).1,false)
 let back (i:Fin (2*m)):=if (index i).2 then outside ((index i).1,true)
   else core ((index i).1,0)
 have different (i:Fin (2*m)):front i ≠ back i:=by
   intro eq
   cases b:(index i).2
   · have h:outside ((index i).1,false)=core ((index i).1,0):=by simpa [front,back,b] using eq
     exact disjoint_left.mp apart (mem_image_of_mem _ (mem_univ _))
       (h.symm ▸ mem_image_of_mem core (mem_univ ((index i).1,0)))
   · have h:core ((index i).1,Fin.last d)=outside ((index i).1,true):=by simpa [front,back,b] using eq
     exact disjoint_left.mp apart (mem_image_of_mem _ (mem_univ _))
       (h ▸ mem_image_of_mem core (mem_univ ((index i).1,Fin.last d)))
 obtain ⟨R,data,separate⟩:=KzShortConnections.connect hn s k (2*m) available budget front back different
 let F (q:Fin m × Bool):=R (index.symm q)
 have outsideSub:univ.image outside ⊆ univ.image front ∪ univ.image back:=by
   intro z hz
   obtain ⟨⟨i,b⟩,_,rfl⟩:=mem_image.mp hz
   cases b
   · exact mem_union_left _ (mem_image.mpr ⟨index.symm (i,false),mem_univ _,by simp [front]⟩)
   · exact mem_union_right _ (mem_image.mpr ⟨index.symm (i,true),mem_univ _,by simp [back]⟩)
 refine ⟨F,?_,?_,?_⟩
 · intro i
   have left:=data (index.symm (i,false))
   have right:=data (index.symm (i,true))
   exact ⟨by simpa [F,front] using left.1,by simpa [F,back] using left.2.1,
     by simpa [F,front] using right.1,by simpa [F,back] using right.2.1⟩
 · intro q
   exact ⟨(data (index.symm q)).2.2.1,(data (index.symm q)).2.2.2.1,
     (data (index.symm q)).2.2.2.2.mono_right outsideSub⟩
 · exact fun _ _ ne => separate (fun eq => ne (index.symm.injective eq))
end PathLayerTerminalConnectors
end

section
namespace PathFrame
open Finset PathBatchChain
theorem frame {V K I:Type*} [DecidableEq V] [DecidableEq K] [Fintype I]
   (colour:V→V→K) (a b c:ℕ)
   (L:I→Fin (a+1)→V) (M:I→Fin (b+1)→V) (R:I→Fin (c+1)→V)
   (linj:∀ i,Function.Injective (L i)) (minj:∀ i,Function.Injective (M i))
   (rinj:∀ i,Function.Injective (R i))
   (lm:∀ i,L i (Fin.last a)=M i 0) (mr:∀ i,M i (Fin.last b)=R i 0)
   (lmOnly:∀ i j k,L i j=M i k→j=Fin.last a)
   (mrOnly:∀ i j k,M i j=R i k→j=Fin.last b)
   (lrApart:∀ i,Disjoint (univ.image (L i)) (univ.image (R i)))
   (lc:∀ i,Function.Injective (fun j:Fin a => colour (L i j.castSucc) (L i j.succ)))
   (mc:∀ i,Function.Injective (fun j:Fin b => colour (M i j.castSucc) (M i j.succ)))
   (rc:∀ i,Function.Injective (fun j:Fin c => colour (R i j.castSucc) (R i j.succ)))
   (baseClean:∀ i,Disjoint (palette colour (L i)) (palette colour (M i)))
   (tailClean:∀ i,Disjoint (palette colour (L i) ∪ palette colour (M i)) (palette colour (R i)))
   (vertexRows:Pairwise (fun i j => Disjoint
     (univ.image (L i) ∪ univ.image (M i) ∪ univ.image (R i))
     (univ.image (L j) ∪ univ.image (M j) ∪ univ.image (R j))))
   (colourRows:Pairwise (fun i j => Disjoint
     (palette colour (L i) ∪ palette colour (M i) ∪ palette colour (R i))
     (palette colour (L j) ∪ palette colour (M j) ∪ palette colour (R j)))) :
   ∃ P:I→Fin (a+b+c+1)→V,
     (∀ i,Function.Injective (P i)∧P i 0=L i 0∧P i (Fin.last (a+b+c))=R i (Fin.last c) ∧
       (univ.image (P i) ⊆ univ.image (L i) ∪ univ.image (M i) ∪ univ.image (R i)) ∧
       Function.Injective (fun j:Fin (a+b+c) => colour (P i j.castSucc) (P i j.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (P i)) (univ.image (P j))) ∧
     Pairwise (fun i j => Disjoint (palette colour (P i)) (palette colour (P j))) ∧
     univ.biUnion (fun i => palette colour (P i)) =
       (univ.biUnion fun i => palette colour (L i)) ∪
       (univ.biUnion fun i => palette colour (M i)) ∪ univ.biUnion (fun i => palette colour (R i)):=by
 let pre (i:I):=PathAppend.append (L i) (M i)
 have preInj (i:I):=PathAppend.injective_of_intersection
   (L i) (M i) (linj i) (minj i) (lmOnly i)
 have preEnds (i:I):=PathAppend.endpoints (L i) (M i) (lm i)
 have preSupport (i:I):univ.image (pre i) ⊆ univ.image (L i) ∪ univ.image (M i):=by
   intro x hx
   obtain ⟨j,_,rfl⟩:=mem_image.mp hx
   exact PathAppend.support (L i) (M i) (lm i) j
 have prePal (i:I):palette colour (pre i)=palette colour (L i) ∪ palette colour (M i) :=
   PathAppend.colour_image colour (L i) (M i) (lm i)
 have preRainbow (i:I):=PathAppend.rainbow colour (L i) (M i) (lm i) (lc i) (mc i)
   (fun j k eq => disjoint_left.mp (baseClean i)
     (mem_image_of_mem _ (mem_univ j)) (mem_image.mpr ⟨k,mem_univ _,eq.symm⟩))
 have meet (i:I) (j:Fin (a+b+1)) (k:Fin (c+1)) (eq:pre i j=R i k) :
     j=Fin.last (a+b):=by
   have hj:=preSupport i (mem_image_of_mem _ (mem_univ j))
   rcases mem_union.mp hj with left|core
   · exact (disjoint_left.mp (lrApart i) left (mem_image.mpr ⟨k,mem_univ _,eq.symm⟩)).elim
   · obtain ⟨q,_,h⟩:=mem_image.mp core
     have last:=mrOnly i q k (h.trans eq)
     exact preInj i (h.symm.trans (last ▸ (preEnds i).2.symm))
 have preAll (i:I):univ.image (pre i) ∪ univ.image (R i) ⊆
     univ.image (L i) ∪ univ.image (M i) ∪ univ.image (R i):=by
   intro x hx
   rcases mem_union.mp hx with h|h
   · exact mem_union_left _ (preSupport i h)
   · exact mem_union_right _ h
 obtain ⟨P,info,vApart,cApart,allColours⟩:=PathAppendBatches.append colour (a+b) c pre R
   preInj rinj (fun i => (preEnds i).2.trans (mr i)) meet preRainbow rc
   (fun i => by rw [prePal]; exact tailClean i)
   (fun i j ne => (vertexRows ne).mono (preAll i) (preAll j))
   (fun i j ne => by
     change Disjoint (palette colour (pre i) ∪ palette colour (R i))
       (palette colour (pre j) ∪ palette colour (R j))
     rw [prePal,prePal]
     exact colourRows ne)
 refine ⟨P,?_,vApart,cApart,?_⟩
 · intro i
   obtain ⟨pi,first,last,support,rainbow⟩:=info i
   exact ⟨pi,first.trans (preEnds i).1,last,support.trans (preAll i),rainbow⟩
 · rw [allColours]
   congr 1
   ext d
   simp only [prePal,mem_biUnion,mem_univ,true_and,mem_union]
   exact exists_or
end PathFrame
end

section
namespace PathLayerAttach
open Finset KzCyclicPrescribed KzRandomSwitcher KzShortPathPack
 PathThreeIndexed
theorem complete {n m d:ℕ} (hn:0 < n) (dpos:0 < d)
   (s:Finset (Fin n ⊕ Host n)) (k:ℕ)
   (available:KzShortConnections.Robust hn s k) (budget:7*(2*m)≤ k)
   (outside:Fin m × Bool ↪ Host n) (core:Fin m × Fin (d+1) ↪ Host n)
   (apart:Disjoint (univ.image outside) (univ.image core))
   (outsideFresh:∀ q,Sum.inr (outside q) ∉ s)
   (coreFresh:∀ q,Sum.inr (core q) ∉ s)
   (coreRainbow:Function.Injective (fun q:Fin m × Fin d =>
     nd n hn (core (q.1,q.2.castSucc)) (core (q.1,q.2.succ))))
   (colourFresh:∀ q:Fin m × Fin d,Sum.inl (nd n hn (core (q.1,q.2.castSucc)) (core (q.1,q.2.succ))) ∉ s) :
   ∃ P:Fin m→Fin (3+d+3+1)→Host n,
     (∀ i,Function.Injective (P i)∧P i 0=outside (i,false) ∧
       P i (Fin.last (3+d+3))=outside (i,true) ∧
       (∀ j,j ≠ 0→j ≠ Fin.last (3+d+3) →
         P i j∈univ.image core ∨ Sum.inr (P i j)∈s) ∧
       Function.Injective (fun j:Fin (3+d+3) => nd n hn (P i j.castSucc) (P i j.succ))) ∧
     Pairwise (fun i j => Disjoint (univ.image (P i)) (univ.image (P j))) ∧
     Pairwise (fun i j => Disjoint (PathBatchChain.palette (nd n hn) (P i))
       (PathBatchChain.palette (nd n hn) (P j))) ∧
     ∀ i (j:Fin (3+d+3)),(∃ q:Fin m × Fin d,
       nd n hn (P i j.castSucc) (P i j.succ)=nd n hn (core (q.1,q.2.castSucc)) (core (q.1,q.2.succ))) ∨
       Sum.inl (nd n hn (P i j.castSucc) (P i j.succ))∈s:=by
 classical
 obtain ⟨F,ends,valid,sep⟩:=PathLayerTerminalConnectors.choose hn s k available budget outside core apart
 let c:=nd n hn
 let L (i:Fin m):=indexed (F (i,false))
 let M (i:Fin m) (j:Fin (d+1)):=core (i,j)
 let R (i:Fin m):=indexed (F (i,true))
 let ip (q:Fin m × Bool):=KzShortPathPack.inner (F q)
 let pal {a:ℕ}:=@PathBatchChain.palette (Host n) (Fin n) _ a c
 have outCore (i:Fin m × Bool) (j:Fin m × Fin (d+1)):outside i ≠ core j:=by
   intro eq
   exact disjoint_left.mp apart (mem_image_of_mem _ (mem_univ i))
     (eq.symm ▸ mem_image_of_mem core (mem_univ j))
 have innerIn (q:Fin m × Bool) {z} (hz:z∈ip q):Sum.inr z∈s :=
   (valid q).2.1 (inr_mem_disjSum.mpr hz)
 have innerApart {q r:Fin m × Bool} (ne:q ≠ r) {z} (hq:z∈ip q) (hr:z∈ip r):False:=by
   have mem:Sum.inr z∈block hn (F q):=inr_mem_disjSum.mpr hq
   exact disjoint_left.mp (sep ne) mem (inr_mem_disjSum.mpr hr)
 have Lclass (i:Fin m) (j:Fin 4) :
     L i j=outside (i,false) ∨ L i j=core (i,0) ∨ L i j∈ip (i,false):=by
   simpa only [L,ip,(ends i).1,(ends i).2.1] using indexed_cover (F (i,false)) j
 have Rclass (i:Fin m) (j:Fin 4) :
     R i j=core (i,Fin.last d) ∨ R i j=outside (i,true) ∨ R i j∈ip (i,true):=by
   simpa only [R,ip,(ends i).2.2.1,(ends i).2.2.2] using indexed_cover (F (i,true)) j
 have Li (i:Fin m):Function.Injective (L i):=indexed_injective (valid _).1
 have Ri (i:Fin m):Function.Injective (R i):=indexed_injective (valid _).1
 have lfirst (i:Fin m):L i 0=outside (i,false):=(ends i).1
 have llast (i:Fin m):L i (Fin.last 3)=core (i,0):=(ends i).2.1
 have rfirst (i:Fin m):R i 0=core (i,Fin.last d):=(ends i).2.2.1
 have rlast (i:Fin m):R i (Fin.last 3)=outside (i,true):=(ends i).2.2.2
 have lmOnly (i:Fin m) (j:Fin 4) (q:Fin (d+1)) (eq:L i j=M i q):j=Fin.last 3:=by
   rcases Lclass i j with a|a|a
   · exact (outCore _ _ (a.symm.trans eq)).elim
   · exact Li i (a.trans (llast i).symm)
   · apply (coreFresh (i,q) ?_).elim
     change Sum.inr (M i q)∈s
     rw [← eq]
     exact innerIn (i,false) a
 have mrOnly (i:Fin m) (q:Fin (d+1)) (j:Fin 4) (eq:M i q=R i j):q=Fin.last d:=by
   rcases Rclass i j with a|a|a
   · exact congrArg Prod.snd (core.injective (eq.trans a))
   · exact (outCore _ _ (a.symm.trans eq.symm)).elim
   · apply (coreFresh (i,q) ?_).elim
     change Sum.inr (M i q)∈s
     rw [eq]
     exact innerIn (i,true) a
 have coreEnds (i:Fin m):core (i,0) ≠ core (i,Fin.last d):=by
   intro eq
   have vals:=congrArg (fun q:Fin m × Fin (d+1) => q.2.val) (core.injective eq)
   simp only [Fin.val_zero,Fin.val_last] at vals
   omega
 have opposite (i:Fin m):(i,false) ≠ (i,true):=by
   intro eq
   exact (show false ≠ true by decide) (congrArg Prod.snd eq)
 have lrApart (i:Fin m):Disjoint (univ.image (L i)) (univ.image (R i)):=by
   rw [disjoint_left]
   intro z hl hr
   obtain ⟨a,_,ha⟩:=mem_image.mp hl
   obtain ⟨b,_,hb⟩:=mem_image.mp hr
   have eql:=Lclass i a
   have eqr:=Rclass i b
   rw [ha] at eql
   rw [hb] at eqr
   rcases eql with x|x|x <;> rcases eqr with y|y|y
   · exact outCore _ _ (x.symm.trans y)
   · have h:=congrArg Prod.snd (outside.injective (x.symm.trans y))
     exact (show false ≠ true by decide) h
   · exact outsideFresh (i,false) (x ▸ innerIn (i,true) y)
   · exact coreEnds i (x.symm.trans y)
   · exact outCore _ _ (y.symm.trans x)
   · exact coreFresh (i,0) (x ▸ innerIn (i,true) y)
   · exact coreFresh (i,Fin.last d) (y ▸ innerIn (i,false) x)
   · exact outsideFresh (i,true) (y ▸ innerIn (i,false) x)
   · exact innerApart (opposite i) x y
 let vertices (i:Fin m):=univ.image (L i) ∪ univ.image (M i) ∪ univ.image (R i)
 have vertexClass (i:Fin m) (z:Host n) (h:z∈vertices i) :
     (∃ b,outside (i,b)=z) ∨ (∃ j,core (i,j)=z) ∨ ∃ b,z∈ip (i,b):=by
   rcases mem_union.mp h with h|h
   · rcases mem_union.mp h with h|h
     · obtain ⟨j,_,e⟩:=mem_image.mp h
       rcases Lclass i j with a|a|a
       · exact Or.inl ⟨false,a.symm.trans e⟩
       · exact Or.inr (Or.inl ⟨0,a.symm.trans e⟩)
       · exact Or.inr (Or.inr ⟨false,e ▸ a⟩)
     · obtain ⟨j,_,e⟩:=mem_image.mp h
       exact Or.inr (Or.inl ⟨j,e⟩)
   · obtain ⟨j,_,e⟩:=mem_image.mp h
     rcases Rclass i j with a|a|a
     · exact Or.inr (Or.inl ⟨Fin.last d,a.symm.trans e⟩)
     · exact Or.inl ⟨true,a.symm.trans e⟩
     · exact Or.inr (Or.inr ⟨true,e ▸ a⟩)
 have vertexRows:Pairwise (fun i j => Disjoint (vertices i) (vertices j)):=by
   intro i j ne
   rw [disjoint_left]
   intro z hi hj
   rcases vertexClass i z hi with ⟨a,x⟩|⟨a,x⟩|⟨a,x⟩ <;>
     rcases vertexClass j z hj with ⟨b,y⟩|⟨b,y⟩|⟨b,y⟩
   · exact ne (congrArg Prod.fst (outside.injective (x.trans y.symm)))
   · exact outCore _ _ (x.trans y.symm)
   · exact outsideFresh (i,a) (x.symm ▸ innerIn (j,b) y)
   · exact outCore _ _ (y.trans x.symm)
   · exact ne (congrArg Prod.fst (core.injective (x.trans y.symm)))
   · exact coreFresh (i,a) (x.symm ▸ innerIn (j,b) y)
   · exact outsideFresh (j,b) (y.symm ▸ innerIn (i,a) x)
   · exact coreFresh (j,b) (y.symm ▸ innerIn (i,a) x)
   · exact innerApart (fun eq => ne (congrArg Prod.fst eq)) x y
 have palL (i:Fin m):pal (L i)=palette hn (F (i,false)):=indexed_palette hn _
 have palR (i:Fin m):pal (R i)=palette hn (F (i,true)):=indexed_palette hn _
 have connectorColourIn {q:Fin m × Bool} {d:Fin n} (hd:d∈palette hn (F q)):Sum.inl d∈s :=
   (valid q).2.1 (inl_mem_disjSum.mpr hd)
 have conColourApart {q r:Fin m × Bool} (ne:q ≠ r) :
     Disjoint (palette hn (F q)) (palette hn (F r)):=by
   rw [disjoint_left]
   intro d hd h
   have mem:Sum.inl d∈block hn (F q):=inl_mem_disjSum.mpr hd
   exact disjoint_left.mp (sep ne) mem (inl_mem_disjSum.mpr h)
 have coreColourOut (i:Fin m) {z} (hz:z∈pal (M i)):Sum.inl z ∉ s:=by
   obtain ⟨j,_,rfl⟩:=mem_image.mp hz
   exact colourFresh (i,j)
 have coreApart:Pairwise (fun i j => Disjoint (pal (M i)) (pal (M j))):=by
   intro i j ne
   rw [disjoint_left]
   intro z left right
   obtain ⟨a,_,ea⟩:=mem_image.mp left
   obtain ⟨b,_,eb⟩:=mem_image.mp right
   have same:(i,a)=(j,b):=coreRainbow (ea.trans eb.symm)
   exact ne (congrArg Prod.fst same)
 have mixedColour (i:Fin m) (q:Fin m × Bool):Disjoint (pal (M i)) (palette hn (F q)):=by
   rw [disjoint_left]
   intro d hd h
   exact coreColourOut i hd (connectorColourIn h)
 have colourRows:Pairwise (fun i j => Disjoint (pal (L i) ∪ pal (M i) ∪ pal (R i))
     (pal (L j) ∪ pal (M j) ∪ pal (R j))):=by
   intro i j ne
   rw [palL,palL,palR,palR]
   have conn (a b:Bool):Disjoint (palette hn (F (i,a))) (palette hn (F (j,b))) :=
     conColourApart (fun eq => ne (congrArg Prod.fst eq))
   simp only [disjoint_union_left,disjoint_union_right]
   repeat' apply And.intro
   all_goals first
     | exact conn _ _
     | exact (mixedColour j _).symm
     | exact mixedColour i _
     | exact coreApart ne
 obtain ⟨P,info,vsep,csep,used⟩:=PathFrame.frame c 3 d 3 L M R Li
   (fun _ _ _ eq => congrArg Prod.snd (core.injective eq)) Ri llast (fun i => (rfirst i).symm)
   lmOnly mrOnly lrApart (fun _ => indexed_rainbow (valid _).1)
   (fun i a b eq => by
     have same:(i,a)=(i,b):=coreRainbow eq
     exact congrArg Prod.snd same) (fun _ => indexed_rainbow (valid _).1)
   (fun i => by change Disjoint (pal (L i)) (pal (M i)); rw [palL]; exact (mixedColour i _).symm)
   (fun i => by
     change Disjoint (pal (L i) ∪ pal (M i)) (pal (R i))
     rw [palL,palR]
     exact disjoint_union_left.mpr ⟨conColourApart (opposite i),mixedColour i _⟩)
   vertexRows colourRows
 refine ⟨P,?_,vsep,csep,?_⟩
 · intro i
   obtain ⟨inj,first,last,support,rainbow⟩:=info i
   refine ⟨inj,first.trans (lfirst i),last.trans (rlast i),?_,rainbow⟩
   intro j ne0 nelast
   rcases vertexClass i _ (support (mem_image_of_mem _ (mem_univ j))) with ⟨b,h⟩|⟨q,h⟩|⟨b,h⟩
   · cases b
     · exact (ne0 (inj (h.symm.trans ((info i).2.1.trans (lfirst i)).symm))).elim
     · exact (nelast (inj (h.symm.trans ((info i).2.2.1.trans (rlast i)).symm))).elim
   · exact Or.inl (mem_image.mpr ⟨(i,q),mem_univ _,h⟩)
   · exact Or.inr (innerIn _ h)
 · intro i j
   let z:=c (P i j.castSucc) (P i j.succ)
   have mem:z∈univ.biUnion (fun i => pal (P i)) :=
     mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ j)⟩
   change (univ.biUnion (fun i => pal (P i)))=_ at used
   rw [used] at mem
   rcases mem_union.mp mem with prev|tail
   · rcases mem_union.mp prev with head|coreMem
     · obtain ⟨i,_,hi⟩:=mem_biUnion.mp head
       change z∈pal (L i) at hi
       rw [palL] at hi
       exact Or.inr (connectorColourIn hi)
     · obtain ⟨i,_,hi⟩:=mem_biUnion.mp coreMem
       obtain ⟨a,_,eq⟩:=mem_image.mp hi
       exact Or.inl ⟨(i,a),eq.symm⟩
   · obtain ⟨i,_,hi⟩:=mem_biUnion.mp tail
     change z∈pal (R i) at hi
     rw [palR] at hi
     exact Or.inr (connectorColourIn hi)
end PathLayerAttach
end

section
namespace PathNearCover
open Finset KzCyclicPrescribed KzRandomSwitcher
 KzFinishingLaw PathFinishingBatch
theorem assemble {n l w m k:ℕ} (hn:0 < n) (length:k=3+(3*l+1)+3)
   (a b e:ℕ) (room:m+l*(a+b+e)≤ w)
   (outside:Fin m × Bool ↪ Host n)
   (marked:Fin (l+1) × Fin w × Bool ↪ Host n)
   (Z:Fin l→Finset (Host n)) (pal:Option (Fin l × Bool)→Finset (Fin n))
   (U W:Finset (Host n)) (Dcore D:Finset (Fin n))
   (sample:Finset (Fin n ⊕ Host n)) (budget:ℕ)
   (separate:Pairwise (fun i j => Disjoint (Z i) (Z j)))
   (markedOut:∀ i,Disjoint (univ.image marked) (Z i))
   (markedIn:∀ q,marked q∈U) (midIn:∀ i,Z i ⊆ U)
   (small:∀ i,(Z i).card≤ w+e)
   (palApart:Pairwise (fun i j => Disjoint (pal i) (pal j)))
   (palIn:∀ j,pal j ⊆ Dcore)
   (markedInj:Function.Injective (fun q:Fin (l+1) × Fin w =>
     nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))))
   (markedCol:∀ q:Fin (l+1) × Fin w,
     nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))∈pal none)
   (left:∀ i,middle hn (Z i) (pal (some (i,false))) w a)
   (right:∀ i,middle hn (Z i) (pal (some (i,true))) w b)
   (outsideFresh:∀ q,outside q ∉ U ∪ W)
   (connectors:KzShortConnections.Robust hn sample budget)
   (enough:7*(2*m)≤ budget)
   (connectorVerts:∀ v,Sum.inr v∈sample→v∈W)
   (connectorColours:∀ d,Sum.inl d∈sample→d∈D)
   (vertApart:Disjoint U W)
   (colourApart:∀ d∈Dcore,Sum.inl d ∉ sample)
   (coreAllowed:Dcore ⊆ D) :
   Nonempty (Batch k (nd n hn) (fun i bit => outside (i,bit)) (U ∪ W) D):=by
 subst k
 obtain ⟨S,P,count,vertices,rainbow,colours⟩:=PathLayerCore.cores hn
   a b e marked Z pal U Dcore separate markedOut markedIn midIn small palApart palIn
   markedInj markedCol left right
 have enoughRows:m≤ S.card:=by omega
 let select:=Fin.castLEEmb enoughRows |>.trans (S.equivFin.symm.toEmbedding)
 let core:Fin m × Fin (3*l+1+1) ↪ Host n:=(select.prodMap (Function.Embedding.refl _)).trans P
 have inCore (q:Fin m × Fin (3*l+1+1)):core q∈U:=vertices (select q.1,q.2)
 have colourCore (q:Fin m × Fin (3*l+1)) :
     nd n hn (core (q.1,q.2.castSucc)) (core (q.1,q.2.succ))∈Dcore:=colours (select q.1,q.2)
 have rc:Function.Injective (fun q:Fin m × Fin (3*l+1) =>
     nd n hn (core (q.1,q.2.castSucc)) (core (q.1,q.2.succ))):=by
   intro x y h
   exact (select.prodMap (Function.Embedding.refl (Fin (3*l+1)))).injective (rainbow h)
 have apart:Disjoint (univ.image outside) (univ.image core):=by
   refine disjoint_left.mpr fun v hv hw => ?_
   obtain ⟨x,_,rfl⟩:=mem_image.mp hv
   obtain ⟨q,_,eq⟩:=mem_image.mp hw
   exact outsideFresh x (mem_union_left _ (eq ▸ inCore q))
 obtain ⟨Y,valid,vsep,csep,used⟩:=PathLayerAttach.complete hn (show 0 < 3*l+1 by omega)
   sample budget connectors enough outside core apart
   (fun q h => outsideFresh q (mem_union_right _ (connectorVerts _ h)))
   (fun q h => disjoint_left.mp vertApart (inCore q) (connectorVerts _ h))
   rc (fun q => colourApart _ (colourCore q))
 refine ⟨⟨Y,?_,?_,(fun i => (valid i).2.1),(fun i => (valid i).2.2.1),?_,?_⟩⟩
 · rintro ⟨i,j⟩ ⟨a,b⟩ h
   have same:i=a:=by
     by_contra ne
     exact disjoint_left.mp (vsep ne) (mem_image_of_mem _ (mem_univ j))
       (mem_image.mpr ⟨b,mem_univ _,h.symm⟩)
   subst a
   exact Prod.ext rfl ((valid i).1 h)
 · rintro ⟨i,j⟩ ⟨a,b⟩ h
   have same:i=a:=by
     by_contra ne
     exact disjoint_left.mp (csep ne) (mem_image_of_mem _ (mem_univ j))
       (mem_image.mpr ⟨b,mem_univ _,h.symm⟩)
   subst a
   exact Prod.ext rfl ((valid i).2.2.2.2 h)
 · intro i j h0 hk
   rcases (valid i).2.2.2.1 j h0 hk with h|h
   · obtain ⟨q,_,eq⟩:=mem_image.mp h
     rw [← eq]
     exact mem_union_left _ (inCore q)
   · exact mem_union_right _ (connectorVerts _ h)
 · intro i j
   rcases used i j with ⟨q,h⟩|h
   · rw [h]
     exact coreAllowed (colourCore q)
   · exact connectorColours _ h
end PathNearCover
end

section
namespace PathLayerMarks
open Finset KzRandomSwitcher
theorem choose {n l w:ℕ} (hn:0 < n) (V:Finset (Fin (2*n+1))) (D:Finset (Fin n))
   (room:(l+1)*w≤ D.card)
   (replete:∀ d∈D,(2*((l+1)*w))*4 < (edges (nd n hn) V V d).card) :
   ∃ (marked:Fin (l+1) × Fin w × Bool ↪ Fin (2*n+1)),
     (∀ q,marked q∈V) ∧
     Function.Injective (fun q:Fin (l+1) × Fin w =>
       nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))) ∧
     ∀ q:Fin (l+1) × Fin w,
       nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))∈D:=by
 classical
 obtain ⟨label,E,_,inside,edge,apart⟩:=PathPrescribedEdges.choose_edges hn
   V ∅ ∅ D (by simp) (by simpa using room) (by simpa using replete)
 let idx:Fin (l+1) × Fin w ≃ Fin ((l+1)*w) :=
   Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
 let point (q:Fin (l+1) × Fin w × Bool):Fin (2*n+1) :=
   if q.2.2 then (E (idx (q.1,q.2.1))).2 else (E (idx (q.1,q.2.1))).1
 have pointMem (i:Fin (l+1)) (a:Fin w) (b:Bool) :
     point (i,a,b)∈({(E (idx (i,a))).1,(E (idx (i,a))).2}:Finset _):=by
   cases b <;> simp [point]
 have inj:Function.Injective point:=by
   rintro ⟨i,a,b⟩ ⟨j,c,d⟩ same
   have pair:(i,a)=(j,c):=by
     by_contra ne
     exact disjoint_left.mp (apart (fun h => ne (idx.injective h)))
       (pointMem i a b) (same.symm ▸ pointMem j c d)
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj pair
   cases b <;> cases d
   · rfl
   · exact ((edge (idx (i,a))).2.2.1 same).elim
   · exact ((edge (idx (i,a))).2.2.1 same.symm).elim
   · rfl
 let marked:Fin (l+1) × Fin w × Bool ↪ Fin (2*n+1):=⟨point,inj⟩
 have colour (q:Fin (l+1) × Fin w) :
     nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true))=label (idx q) :=
   (edge (idx q)).2.2.2.2.2
 refine ⟨marked,?_,?_,?_⟩
 · rintro ⟨i,a,b⟩
   cases b
   · exact (edge (idx (i,a))).1
   · exact (edge (idx (i,a))).2.1
 · intro q r eq
   change nd n hn (marked (q.1,q.2,false)) (marked (q.1,q.2,true)) =
     nd n hn (marked (r.1,r.2,false)) (marked (r.1,r.2,true)) at eq
   rw [colour,colour] at eq
   exact idx.injective (label.injective eq)
 · intro q
   rw [colour]
   simpa using inside (mem_image_of_mem label (mem_univ (idx q)))
end PathLayerMarks
end

section
namespace PathNearReservoir
open Finset KzCyclicPrescribed KzRandomSwitcher
 KzFinishingLaw PathFinishingBatch
theorem nearCover {n l w m k:ℕ} (hn:0 < n) (length:k=3+(3*l+1)+3)
   (a b e:ℕ) (room:m+l*(a+b+e)≤ w)
   (outside:Fin m × Bool ↪ Host n)
   (U V W:Finset (Host n)) (C D:Finset (Fin n))
   (Z:Fin l→Finset (Host n)) (F:Fin l × Bool→Finset (Fin n))
   (vSub:V ⊆ U) (wApart:Disjoint U W)
   (separate:Pairwise (fun i j => Disjoint (Z i) (Z j)))
   (zSub:∀ i,Z i ⊆ U) (vApart:∀ i,Disjoint V (Z i))
   (small:∀ i,(Z i).card≤ w+e)
   (fApart:Pairwise (fun i j => Disjoint (F i) (F j)))
   (fSub:∀ j,F j ⊆ D) (cSub:C ⊆ D)
   (cApart:∀ j,Disjoint (F j) C)
   (spare:(l+1)*w≤ (D \ (C ∪ univ.biUnion F)).card)
   (replete:∀ d∈D \ (C ∪ univ.biUnion F),
     (2*((l+1)*w))*4 < (edges (nd n hn) V V d).card)
   (left:∀ i,middle hn (Z i) (F (i,false)) w a)
   (right:∀ i,middle hn (Z i) (F (i,true)) w b)
   (fresh:∀ q,outside q ∉ U ∪ W)
   (budget:ℕ) (enough:7*(2*m)≤ budget)
   (connectors:KzShortConnections.Robust hn (C.disjSum W) budget) :
   Nonempty (Batch k (nd n hn) (fun i bit => outside (i,bit)) (U ∪ W) D):=by
 let free:=D \ (C ∪ univ.biUnion F)
 let pal (j:Option (Fin l × Bool)):=j.elim free F
 obtain ⟨marked,marks,markedInj,markedCol⟩:=PathLayerMarks.choose hn V free spare replete
 have out (i:Fin l):Disjoint (univ.image marked) (Z i):=by
   apply (vApart i).mono_left
   intro v hv
   obtain ⟨q,_,rfl⟩:=mem_image.mp hv
   exact marks q
 have noF (j:Fin l × Bool):Disjoint free (F j):=by
   refine disjoint_left.mpr fun d hd hf => ?_
   exact (mem_sdiff.mp hd).2 (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hf⟩))
 have pals:Pairwise (fun i j => Disjoint (pal i) (pal j)):=by
   rintro (_|i) (_|j) ne
   · exact (ne rfl).elim
   · exact noF j
   · exact (noF i).symm
   · exact fApart (fun h => ne (congrArg some h))
 have inCore (j):pal j ⊆ D \ C:=by
   intro d h
   cases j with
   | none =>
     exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hC =>
       (mem_sdiff.mp h).2 (mem_union_left _ hC)⟩
   | some j =>
     exact mem_sdiff.mpr ⟨fSub j h,fun hC => disjoint_left.mp (cApart j) h hC⟩
 exact PathNearCover.assemble hn length a b e room outside marked Z pal U W
   (D \ C) D (C.disjSum W) budget separate out (fun q => vSub (marks q)) zSub small
   pals inCore markedInj markedCol left right fresh connectors enough
   (fun _ h => inr_mem_disjSum.mp h) (fun _ h => cSub (inl_mem_disjSum.mp h)) wApart
   (fun _ h h' => (mem_sdiff.mp h).2 (inl_mem_disjSum.mp h')) sdiff_subset
end PathNearReservoir
end

section
namespace PathConnectorReservoir
open Finset KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
 KzCategoricalReservoir KzMatchingLayers
def Ready {n:ℕ} (hn:0 < n) (W:Finset (Fin n ⊕ Host n)) (budget cap:ℕ):Prop :=
 ∃ S ⊆ W,KzShortConnections.Robust hn S budget∧S.toLeft.card≤ cap
theorem failure {n:ℕ} (hn:0 < n) (p q δ:ℝ)
   (p0:0≤ p) (pq:p≤ q) (q1:q≤ 1) (δ0:0≤ δ) (δ1:δ≤ 1)
   (candidates budget cap:ℕ) (size:14*candidates+8 < 2*n+1)
   (capLarge:(p+2*δ)*n≤ (cap:ℝ))
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (W:Ω→Fin n ⊕ Host n→Bool) (law:HasLaw ρ W (fun _ => q)) :
   prob ρ (fun w => ¬Ready hn (bitSet (W w)) budget cap) ≤
     (2*(n:ℝ)+1)^2*((2:ℝ)^budget*(1-p^5/2)^candidates)+Real.exp (-δ^2*n):=by
 classical
 obtain ⟨θ,B,θn,θlaw,Blaw,Bsub,_⟩ :=
   split ρ nn W (fun _ => q) (fun (_:Unit) _ => p) (fun _ => q1)
     (fun _ _ => p0) (fun _ => by simpa using pq) law
 let P:=B ()
 let failure₁ (w:Ω × Labels (Fin n ⊕ Host n) Unit) :=
   ¬KzShortConnections.Robust hn (bitSet (P w)) budget
 let failure₂ (w:Ω × Labels (Fin n ⊕ Host n) Unit):=cap < (bitSet (P w)).toLeft.card
 let E (b:Bool):=if b then failure₂ else failure₁
 have prop₁ :
     prob θ failure₁≤ (2*(n:ℝ)+1)^2*((2:ℝ)^budget*(1-p^5/2)^candidates):=by
   unfold failure₁
   rw [Blaw () (fun u => ¬KzShortConnections.Robust hn (bitSet u) budget)]
   exact KzShortConnections.robust_tail hn p p0 (pq.trans q1) candidates budget size
 have eq:(rates (K:=Fin n) (V:=Host n) p p)=fun _ => p:=by funext j; cases j <;> rfl
 have lawC:=(KzFieldProjection.marginals θ P p p (eq.symm ▸ Blaw ())).2
 have identify (w):bitSet (fun d:Fin n => P w (.inl d))=(bitSet (P w)).toLeft:=by
   ext d
   simp [bitSet]
 have prop₂:prob θ failure₂≤ Real.exp (-δ^2*n):=by
   refine (prob_mono θ θn (F:=fun w => (p+2*δ)*Fintype.card (Fin n) <
     ((bitSet (fun d:Fin n => P w (.inl d))).card:ℝ)) ?_).trans ?_
   · intro w hw
     change cap < (bitSet (P w)).toLeft.card at hw
     exact (by simpa only [identify,Fintype.card_fin] using
       capLarge.trans_lt (show (cap:ℝ) < ((bitSet (P w)).toLeft.card:ℝ) by exact_mod_cast hw))
   · simpa only [Fintype.card_fin] using palette_tail θ θn (fun w => bitSet (fun d:Fin n => P w (.inl d)))
       p δ p0 (pq.trans q1) δ0 δ1 (PathLayerReservoir.cylinders_of_law θ _ p lawC)
 rw [← θlaw]
 calc
   _≤ prob θ (fun w => ∃ b,E b w):=by
     apply prob_mono θ θn
     intro w no
     by_contra! good
     have missing:¬failure₁ w:=by simpa [E] using good false
     have enough:¬failure₂ w:=by simpa [E] using good true
     exact no ⟨bitSet (P w),Bsub () w,not_not.mp missing,Nat.le_of_not_gt enough⟩
   _≤ ∑ b,prob θ (E b):=any_bound θ θn E
   _=prob θ failure₂+prob θ failure₁:=by simp [E]
   _=prob θ failure₁+prob θ failure₂:=add_comm _ _
   _≤ _:=add_le_add prop₁ prop₂
end PathConnectorReservoir
end

section
namespace PathNearEvent
open Finset KzFinishingLaw KzCyclicPrescribed KzRandomSwitcher
 PathFinishingBatch
theorem from_catalogues {n l w loss vCap cCap cap m k budget:ℕ}
   (hn:0 < n) (length:k=3+(3*l+1)+3)
   (width:m+l*(loss+loss+(vCap-w))≤ w)
   (U W:Finset (Host n)) (C C₀:Finset (Fin n))
   (vApart:Disjoint U W) (cApart:Disjoint C C₀)
   (main:PathNearCatalogue.Ready (l:=l) (t:=l*2) hn U C w loss vCap cCap
     (2*((l+1)*w)*4))
   (connector:PathConnectorReservoir.Ready hn (C₀.disjSum W) budget cap)
   (enough:7*(2*m)≤ budget) :
   ∀ D:Finset (Fin n),C ∪ C₀ ⊆ D→(l+1)*w+cap+(l*2)*cCap≤ D.card →
     ∀ outside:Fin m × Bool ↪ Host n,(∀ q,outside q ∉ U ∪ W) →
       Nonempty (Batch k (nd n hn) (fun i bit => outside (i,bit)) (U ∪ W) D):=by
 classical
 obtain ⟨V,Zpool,vSub,zSub,separated,replete,ready⟩:=main
 obtain ⟨Z,G,zIn,gIn,zApart,gApart,zSmall,gSmall,matchMid⟩:=ready
 obtain ⟨S,sSub,robust,cSmall⟩:=connector
 let iso:Fin l × Bool ≃ Fin (l*2) :=
   Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
 let F (j:Fin l × Bool):=G (iso j)
 have left:∀ i,middle hn (Z i) (F (i,false)) w loss:=fun i => matchMid i (iso (i,false))
 have right:∀ i,middle hn (Z i) (F (i,true)) w loss:=fun i => matchMid i (iso (i,true))
 have vI:S.toRight ⊆ W:=(subset_disjSum.mp sSub).2
 have cI:S.toLeft ⊆ C₀:=(subset_disjSum.mp sSub).1
 have fI (j):F j ⊆ C:=gIn (iso j)
 have smallF:(univ.biUnion F).card≤ (l*2)*cCap:=by
   calc
     _≤ ∑ j,(F j).card:=card_biUnion_le
     _≤ ∑ _:Fin l × Bool,cCap:=sum_le_sum fun j _ => gSmall (iso j)
     _=_:=by simp [Fintype.card_prod]
 intro D includes Dsize outside fresh
 have poolIn:S.toLeft ∪ univ.biUnion F ⊆ D:=by
   intro d hd
   rcases mem_union.mp hd with hs|hg
   · exact includes (mem_union_right _ (cI hs))
   · obtain ⟨j,_,hj⟩:=mem_biUnion.mp hg
     exact includes (mem_union_left _ (fI j hj))
 have freeRoom:(l+1)*w≤ (D \ (S.toLeft ∪ univ.biUnion F)).card:=by
   have count:=card_sdiff_add_card_eq_card poolIn
   have union:=card_union_le S.toLeft (univ.biUnion F)
   omega
 have smaller:vCap≤ w+(vCap-w):=by omega
 have narrow:Nonempty (Batch k (nd n hn) (fun i bit => outside (i,bit)) (U ∪ S.toRight) D):=by
   apply PathNearReservoir.nearCover hn length loss loss (vCap-w) width
     outside U V S.toRight S.toLeft D Z F vSub (vApart.mono_right vI) zApart
     (fun i => (zIn i).trans zSub) (fun i => separated.mono_right (zIn i))
     (fun i => (zSmall i).trans smaller)
     (fun _ _ ne => gApart (fun h => ne (iso.injective h)))
     (fun j => (fI j).trans (subset_union_left.trans includes))
     (cI.trans (subset_union_right.trans includes))
     (fun j => cApart.mono (fI j) cI)
     freeRoom (fun d _ => replete d) left right
     (fun q h => fresh q (union_subset_union Subset.rfl vI h)) budget enough
   rwa [toLeft_disjSum_toRight]
 obtain ⟨B⟩:=narrow
 exact ⟨{ B with interior:=fun i j h0 hk =>
   union_subset_union Subset.rfl vI (B.interior i j h0 hk) }⟩
end PathNearEvent
end

section
namespace PathCylinderLaw
open Finset KzReservoir KzCoupling KzFinishingLaw
private theorem partition {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (P Q:Ω→Prop) :
   prob ρ (fun w => P w∧¬Q w)=prob ρ P - prob ρ (fun w => P w∧Q w):=by
 classical
 unfold prob
 rw [← sum_sub_distrib]
 apply sum_congr rfl
 intro w _
 by_cases p:P w <;> by_cases q:Q w <;> simp [p,q]
open Classical in
private theorem expand {A Ω:Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
   (ρ:Ω→ℝ) (X:Ω→A→Bool) (E:(A→Bool)→Prop) :
   prob ρ (fun w => E (X w))=∑ x,if E x then prob ρ (fun w => X w=x) else 0:=by
 classical
 calc
   _=∑ x:A→Bool,∑ w,if E x∧X w=x then ρ w else 0:=by
     unfold prob
     rw [sum_comm]
     apply sum_congr rfl
     intro w _
     rw [sum_eq_single (X w)]
     · simp
     · intro x _ ne
       simp [Ne.symm ne]
     · simp
   _=_:=by
     apply sum_congr rfl
     intro x _
     unfold prob
     by_cases h:E x
     · rw [if_pos h]
       apply sum_congr rfl
       intro w _
       by_cases e:X w=x <;> simp [h,e]
     · simp [h]
private def event {A:Type*} [Fintype A] [DecidableEq A]
   (S B:Finset A) (x:A→Bool):Prop :=
 S ⊆ bitSet x∧∀ a∈B,a ∉ bitSet x
private theorem split {T A:Type*} [Fintype T] [Fintype A] [DecidableEq A]
   (θ:T→ℝ) (Z:T→A→Bool) (S B:Finset A) (a:A) :
   prob θ (fun w => event S (insert a B) (Z w)) =
     prob θ (fun w => event S B (Z w)) - prob θ (fun w => event (insert a S) B (Z w)):=by
 have h₁:(fun w => event S (insert a B) (Z w)) =
   (fun w => event S B (Z w)∧a ∉ bitSet (Z w)):=by
   funext w
   apply propext
   simp only [event,forall_mem_insert]
   tauto
 have h₂:(fun w => event (insert a S) B (Z w)) =
   (fun w => event S B (Z w)∧a∈bitSet (Z w)):=by
   funext w
   apply propext
   simp only [event,insert_subset_iff]
   tauto
 rw [h₁,h₂]
 exact partition θ _ _
theorem determine {A Ω Λ:Type*} [Fintype A] [DecidableEq A] [Fintype Ω] [Fintype Λ]
   (ρ:Ω→ℝ) (σ:Λ→ℝ) (X:Ω→A→Bool) (Y:Λ→A→Bool)
   (cyl:∀ S,prob ρ (fun w => S ⊆ bitSet (X w))=prob σ (fun w => S ⊆ bitSet (Y w))) :
   ∀ E:(A→Bool)→Prop,prob ρ (fun w => E (X w))=prob σ (fun w => E (Y w)):=by
 classical
 have mixed (B S:Finset A) :
     prob ρ (fun w => event S B (X w))=prob σ (fun w => event S B (Y w)):=by
   induction B using Finset.induction_on generalizing S with
   | empty => simpa [event] using cyl S
   | @insert a B _ ih => rw [split ρ X S B a,split σ Y S B a,ih,ih]
 have exactEvent (x z:A→Bool) :
     event (bitSet x) (univ \ bitSet x) z ↔ z=x:=by
   constructor
   · intro h
     funext a
     have atA:a∈bitSet z ↔ a∈bitSet x:=by
       refine ⟨fun hz => ?_,fun hx => h.1 hx⟩
       by_contra hx
       exact h.2 a (mem_sdiff.mpr ⟨mem_univ _,hx⟩) hz
     have h':z a=true ↔ x a=true:=by simpa [bitSet] using atA
     cases e₁:z a <;> cases e₂:x a <;> simp_all
   · rintro rfl
     exact ⟨Subset.rfl,fun _ h => (mem_sdiff.mp h).2⟩
 intro E
 rw [expand,expand]
 apply sum_congr rfl
 intro x _
 have atom:=mixed (univ \ bitSet x) (bitSet x)
 simp_rw [exactEvent x] at atom
 rw [atom]
theorem of_inclusion {A Ω:Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
   (ρ:Ω→ℝ) (X:Ω→A→Bool) (p:A→ℝ)
   (incl:∀ S,prob ρ (fun w => S ⊆ bitSet (X w))=∏ a∈S,p a) :
   HasLaw ρ X p:=by
 classical
 have c (S:Finset A):prob (weight p) (fun w:A→Bool => S ⊆ bitSet (id w)) =
     ∏ a∈S,p a:=by
   rw [← KzDegrees.cylinder p S]
   unfold prob
   apply sum_congr rfl
   intro w _
   by_cases h:S ⊆ bitSet w <;> simp [h]
 intro E
 have law:=determine ρ (weight p) X id (fun S => (incl S).trans (c S).symm) E
 refine law.trans ?_
 unfold prob mass
 apply sum_congr rfl
 intro w _
 by_cases h:E w <;> simp [h]
end PathCylinderLaw
end

section
namespace PathTargetColours
open Finset KzLeaf KzRandomSwitcher PathFinishingBatch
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
theorem colour_eq {n:ℕ} (hn:0 < n) {u v:Fin (2*n+1)} (different:u ≠ v) :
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
def toTarget {n k:ℕ} {I:Type*} (hn:0 < n) {E:I→Bool→Fin (2*n+1)}
   {U:Finset (Fin (2*n+1))} {D:Finset (Fin n)}
   (A:Batch k (nd n hn) E U D):Batch k colour E U (D.map (encode n)):=by
 have eq (i:I) (j:Fin k) :
     colour (A.path i j.castSucc) (A.path i j.succ) =
       encode n (nd n hn (A.path i j.castSucc) (A.path i j.succ)):=by
   apply colour_eq hn
   intro h
   have he:(i,j.castSucc)=(i,j.succ):=A.injective_vertex h
   have hv:=congrArg (fun p:I × Fin (k+1) => p.2.val) he
   simp at hv
 refine { A with injective_colour:=?_,allowed:=?_ }
 · rintro ⟨i,j⟩ ⟨a,b⟩ h
   change colour (A.path i j.castSucc) (A.path i j.succ) =
     colour (A.path a b.castSucc) (A.path a b.succ) at h
   rw [eq,eq] at h
   exact A.injective_colour ((encode n).injective h)
 · intro i j
   rw [eq]
   exact mem_map_of_mem _ (A.allowed i j)
end PathTargetColours
end

section
namespace PathTargetLaw
open Finset KzReservoir KzCoupling KzFinishingLaw
 KzCyclicPrescribed PathTargetColours
def pull (n:ℕ) (D:Finset ℕ):Finset (Fin n) :=
 univ.filter (fun d => encode n d∈D)
theorem pull_map {n:ℕ} {D:Finset ℕ} (within:D ⊆ Icc 1 n) :
   (pull n D).map (encode n)=D:=by
 ext d
 constructor
 · intro h
   obtain ⟨x,hx,rfl⟩:=mem_map.mp h
   exact (mem_filter.mp hx).2
 · intro h
   have existsX:d∈univ.map (encode n):=by rw [encode_image]; exact within h
   obtain ⟨x,_,rfl⟩:=mem_map.mp existsX
   exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
def bits {A:Type*} [DecidableEq A] (S:Finset A) (a:A):Bool:=decide (a∈S)
@[simp] theorem bitSet_bits {A:Type*} [Fintype A] [DecidableEq A] (S:Finset A) :
   bitSet (bits S)=S:=by ext a; simp [bitSet,bits]
theorem major {n:ℕ} {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ)
   (U:Ω→Finset (Host n)) (C:Ω→Finset ℕ) (p q:ℝ)
   (vertices:∀ A,prob ρ (fun i => A ⊆ U i)=p^A.card)
   (colours:∀ B,B ⊆ Icc 1 n→prob ρ (fun i => B ⊆ C i)=q^B.card) :
   HasLaw ρ (fun i => bits (U i)) (fun _ => p) ∧
     HasLaw ρ (fun i => bits (pull n (C i))) (fun _ => q):=by
 constructor
 · apply PathCylinderLaw.of_inclusion
   intro A
   simpa using vertices A
 · apply PathCylinderLaw.of_inclusion
   intro B
   have sub:B.map (encode n) ⊆ Icc 1 n:=by
     rw [← encode_image]
     exact map_subset_map.mpr (subset_univ B)
   have same (i:Ω):B ⊆ pull n (C i) ↔ B.map (encode n) ⊆ C i:=by
     constructor
     · intro h d hd
       obtain ⟨a,ha,rfl⟩:=mem_map.mp hd
       exact (mem_filter.mp (h ha)).2
     · intro h a ha
       exact mem_filter.mpr ⟨mem_univ _,h (mem_map_of_mem _ ha)⟩
   simpa only [bitSet_bits,same,prod_const,card_map] using colours (B.map (encode n)) sub
theorem minor {n:ℕ} {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ)
   (V₀:Ω→Finset (Host n)) (C₀:Ω→Finset ℕ) (μ:ℝ)
   (joint:∀ A B,B ⊆ Icc 1 n →
     prob ρ (fun i => A ⊆ V₀ i∧B ⊆ C₀ i)=μ^(A.card+B.card)) :
   HasLaw ρ (fun i => bits ((pull n (C₀ i)).disjSum (V₀ i))) (rates μ μ):=by
 apply PathCylinderLaw.of_inclusion
 intro S
 let B:=S.toLeft.map (encode n)
 have sub:B ⊆ Icc 1 n:=by
   rw [← encode_image]
   exact map_subset_map.mpr (subset_univ S.toLeft)
 have same (i:Ω) :
     S ⊆ (pull n (C₀ i)).disjSum (V₀ i) ↔ S.toRight ⊆ V₀ i∧B ⊆ C₀ i:=by
   rw [subset_disjSum,and_comm]
   apply and_congr_right
   intro _
   constructor
   · intro h d hd
     obtain ⟨a,ha,rfl⟩:=mem_map.mp hd
     exact (mem_filter.mp (h ha)).2
   · intro h a ha
     exact mem_filter.mpr ⟨mem_univ _,h (mem_map_of_mem _ ha)⟩
 have count:S.toRight.card+B.card=S.card:=by
   change S.toRight.card+(S.toLeft.map (encode n)).card=S.card
   rw [card_map,add_comm,card_toLeft_add_card_toRight]
 have vals:∏ a∈S,(rates μ μ) a=μ^S.card:=by
   have each (a:Fin n ⊕ Host n):rates μ μ a=μ:=by cases a <;> rfl
   simp [each]
 rw [vals]
 simp_rw [bitSet_bits,same]
 simpa only [count] using joint S.toRight B sub
end PathTargetLaw
end

section
namespace PathBEvent
open Finset KzCyclicPrescribed KzRandomSwitcher PathFinishingBatch
theorem complete {n k m m₁ m₂ m₃ ℓ w loss vCap cCap cap nearBudget d shortBudget h t absBudget:ℕ}
   (hn:0 < n) (big:100≤ n) (hpos:0 < h)
   (rows:m₁+m₂+m₃=m) (nearLength:k=3+(3*ℓ+1)+3)
   (smallLength:k=4*d+3) (absLength:k=695*(t+1))
   (blockIndex:Fin (3*h) ≃ Fin m₃ × Fin (t+1))
   (width:m₁+ℓ*(loss+loss+(vCap-w))≤ w)
   (nearRoom:7*(2*m₁)≤ nearBudget)
   (shortRoom:7*(m₂*(d+1))≤ shortBudget)
   (absRoom:m₃*(t+2)+6586*h≤ absBudget)
   (slack spend:ℕ) (secondSize:m₂*k=slack+spend) (slackSmall:slack≤ m₂*d)
   (paletteRoom:(ℓ+1)*w+cap+(ℓ*2)*cCap≤ m₁*k+slack)
   (U W₁ W₂ W₃:Finset (Host n)) (C D₁ D₂ D₃ target:Finset (Fin n))
   (apartNear:Disjoint U W₁)
   (apart₂:Disjoint (U ∪ W₁) W₂) (apart₃:Disjoint ((U ∪ W₁) ∪ W₂) W₃)
   (apartC:Disjoint C D₁)
   (apartC₂:Disjoint (C ∪ D₁) D₂)
   (apartC₃:Disjoint ((C ∪ D₁) ∪ D₂) D₃)
   (inside:((C ∪ D₁) ∪ D₂) ∪ D₃ ⊆ target)
   (targetSize:target.card=m*k)
   (d₂Size:spend≤ D₂.card) (d₂Small:D₂.card≤ h)
   (tailRoom:D₂.card-spend≤ m₃*k)
   (nearMain:PathNearCatalogue.Ready (l:=ℓ) (t:=ℓ*2) hn U C w loss vCap cCap
     (2*((ℓ+1)*w)*4))
   (nearSmall:PathConnectorReservoir.Ready hn (D₁.disjSum W₁) nearBudget cap)
   (small:PathSmallEvent.Ready hn (D₂.disjSum W₂)
     (m₂*d) ((2*m₂+2*(m₂*d))*4) shortBudget)
   (absorber:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,
     PathAbsorberPool.Robust hn c x y (D₃.disjSum W₃) absBudget)
   (outside:Fin m × Bool ↪ Host n)
   (fresh:∀ q,outside q ∉ ((U ∪ W₁) ∪ W₂) ∪ W₃) :
   ∃ B:Batch k (nd n hn) (fun i bit => outside (i,bit)) (((U ∪ W₁) ∪ W₂) ∪ W₃) target,
     B.used=target:=by
 let idx:(Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ≃ Fin m :=
   Fintype.equivFinOfCardEq (by simpa [Fintype.card_sum] using rows)
 let row₁:Fin m₁ ↪ Fin m:=⟨fun i => idx (.inl (.inl i)),fun _ _ h => by
   simpa using idx.injective h⟩
 let row₂:Fin m₂ ↪ Fin m:=⟨fun i => idx (.inl (.inr i)),fun _ _ h => by
   simpa using idx.injective h⟩
 let row₃:Fin m₃ ↪ Fin m:=⟨fun i => idx (.inr i),fun _ _ h => by
   simpa using idx.injective h⟩
 let e₁:=(row₁.prodMap (Function.Embedding.refl Bool)).trans outside
 let e₂:=(row₂.prodMap (Function.Embedding.refl Bool)).trans outside
 let e₃:=(row₃.prodMap (Function.Embedding.refl Bool)).trans outside
 obtain ⟨R,rSub,rSize,d₂R,run₃⟩:=PathFixedEvent.from_robust (r:=D₂.card-spend) hn hpos big absLength
   blockIndex (D₃.disjSum W₃) absRoom absorber D₂ e₃ d₂Small (by omega)
   (by simpa using apartC₃.mono_left (subset_union_right:D₂ ⊆ (C ∪ D₁) ∪ D₂))
   (by
     rintro ⟨i,b⟩ h
     change outside (row₃ i,b)∈(D₃.disjSum W₃).toRight at h
     exact fresh (row₃ i,b) (mem_union_right _ (by simpa using h)))
 have rInside:R ⊆ D₃:=by simpa using rSub
 let ends (i:(Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) (b:Bool):=outside (idx i,b)
 have endsInj:Function.Injective (fun q:((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) × Bool => ends q.1 q.2) :=
   ((idx.toEmbedding.prodMap (Function.Embedding.refl Bool)).trans outside).injective
 have finishSize:target.card=m₁*k+m₂*k+m₃*k:=by rw [targetSize,← rows,add_mul,add_mul]
 have allIn:(C ∪ D₁) ∪ (D₂ ∪ R) ⊆ target:=by
   intro c hc
   rcases mem_union.mp hc with h|h
   · exact inside (mem_union_left _ (mem_union_left _ h))
   · rcases mem_union.mp h with h|h
     · exact inside (mem_union_left _ (mem_union_right _ h))
     · exact inside (mem_union_right _ (rInside h))
 have reservedApart:Disjoint (C ∪ D₁) (D₂ ∪ R) :=
   disjoint_union_right.mpr ⟨apartC₂,apartC₃.mono subset_union_left rInside⟩
 have run₁ (A:Finset (Fin n)) (sub:C ∪ D₁ ⊆ A) (size:A.card=Fintype.card (Fin m₁)*k+slack) :
     Nonempty (Batch k (nd n hn) (fun i => ends (.inl (.inl i))) (U ∪ W₁) A):=by
   have sizeA:(ℓ+1)*w+cap+(ℓ*2)*cCap≤ A.card:=by
     rw [size]
     simpa using paletteRoom
   exact PathNearEvent.from_catalogues hn nearLength width U W₁ C D₁ apartNear apartC
     nearMain nearSmall nearRoom A sub sizeA e₁
     (fun q h => fresh (row₁ q.1,q.2) (mem_union_left _ (mem_union_left _ h)))
 have run₂ (L:Finset (Fin n)) (apart:Disjoint L D₂) (size:L.card=slack) :
     ∃ B:Batch k (nd n hn) (fun j => ends (.inl (.inr j))) W₂ (L ∪ D₂),L ⊆ B.used :=
   PathSmallEvent.from_reservoir hn smallLength slackSmall shortRoom W₂ D₂ small L apart size.le e₂
 have runR (Q:Finset (Fin n)) (sub:Q ⊆ D₂) (size:Q.card=D₂.card-spend) :
     Nonempty (Batch k (nd n hn) (fun i => ends (.inr i)) W₃ (R ∪ Q)):=by
   obtain ⟨B,_⟩:=run₃ Q sub size
   simp only [toRight_disjSum] at B
   exact ⟨B⟩
 have rSize':R.card=m₃*k-(D₂.card-spend):=by simpa using rSize
 have tailSize:m₃*k=R.card+(D₂.card-spend):=by omega
 obtain ⟨B,_⟩:=finish (nd n hn) ends (U ∪ W₁) W₂ W₃
   target (C ∪ D₁) D₂ R slack spend endsInj (fun i b => fresh (idx i,b)) apart₂ apart₃
   (by simpa using finishSize) allIn reservedApart d₂R d₂Size (by simpa using secondSize)
   (by simpa using tailSize) run₁ run₂ runR
 let Y:Batch k (nd n hn) (fun i bit => outside (i,bit)) (((U ∪ W₁) ∪ W₂) ∪ W₃) target :=
   ⟨(fun i => B.path (idx.symm i)),
     (fun _ _ h => (idx.symm.toEmbedding.prodMap (Function.Embedding.refl (Fin (k+1)))).injective
       (B.injective_vertex h)),
     (fun _ _ h => (idx.symm.toEmbedding.prodMap (Function.Embedding.refl (Fin k))).injective
       (B.injective_colour h)),
     (fun i => by simpa [ends] using B.first (idx.symm i)),
     (fun i => by simpa [ends] using B.last (idx.symm i)),
     (fun i => B.interior (idx.symm i)),(fun i => B.allowed (idx.symm i))⟩
 exact ⟨Y,eq_of_subset_of_card_le Y.used_subset (by simpa [Y.card_used] using targetSize.le)⟩
end PathBEvent
end

section
namespace PathTargetOutput
open Finset KzCyclicPrescribed KzRandomSwitcher PathFinishingBatch
 PathTargetColours PathTargetLaw
theorem paths {n k m:ℕ} (hn:0 < n) (kpos:0 < k)
   (U:Finset (Host n)) (D:Finset ℕ) (within:D ⊆ Icc 1 n)
   (E:Fin m→Fin (k+1)→Host n)
   (ends:∀ a j b l,(j=0 ∨ j=Fin.last k)→(l=0 ∨ l=Fin.last k) →
     E a j=E b l→a=b∧j=l)
   (fresh:∀ a j,j=0 ∨ j=Fin.last k→E a j ∉ U)
   (solve:∀ outside:Fin m × Bool ↪ Host n,(∀ q,outside q ∉ U) →
     Nonempty (Batch k (nd n hn) (fun i bit => outside (i,bit)) U (pull n D))) :
   ∃ Y:Fin m→Fin (k+1)→Host n,
     (∀ a j b l,Y a j=Y b l→a=b∧j=l) ∧
     (∀ a j,j=0 ∨ j=Fin.last k→Y a j=E a j) ∧
     (∀ a j,0 < j.val→j.val < k→Y a j∈U) ∧
     (∀ a (j:Fin k),colour (Y a j.castSucc) (Y a j.succ)∈D) ∧
     ∀ a (j:Fin k) b (l:Fin k),colour (Y a j.castSucc) (Y a j.succ) =
       colour (Y b l.castSucc) (Y b l.succ)→a=b∧j=l:=by
 let slot (b:Bool):Fin (k+1):=if b then Fin.last k else 0
 have endSlot (b):slot b=0 ∨ slot b=Fin.last k:=by cases b <;> simp [slot]
 have different:(0:Fin (k+1)) ≠ Fin.last k:=by
   intro eq
   have vals:(0:ℕ)=k:=congrArg Fin.val eq
   omega
 have slotInj:Function.Injective slot:=by
   intro a b h
   cases a <;> cases b <;> simp [slot,different,Ne.symm different] at h ⊢
 let outside:Fin m × Bool ↪ Host n :=
   ⟨fun q => E q.1 (slot q.2),fun q r h => by
     obtain ⟨row,pos⟩:=ends _ _ _ _ (endSlot q.2) (endSlot r.2) h
     exact Prod.ext row (slotInj pos)⟩
 obtain ⟨A⟩:=solve outside (fun q => fresh _ _ (endSlot q.2))
 have B:Batch k colour (fun i bit => outside (i,bit)) U D:=pull_map within ▸ toTarget hn A
 refine ⟨B.path,?_,?_,?_,B.allowed,?_⟩
 · intro a j b l h
   exact Prod.mk.inj (B.injective_vertex h)
 · intro a j h
   rcases h with rfl|rfl
   · exact B.first a
   · exact B.last a
 · intro a j h0 hk
   apply B.interior a j
   · intro eq
     subst j
     simp at h0
   · intro eq
     subst j
     simp at hk
 · intro a j b l h
   exact Prod.mk.inj (B.injective_colour h)
end PathTargetOutput
end

section
namespace PathTargetWeighted
open Finset KzCyclicPrescribed KzRandomSwitcher PathFinishingBatch
 PathTargetColours PathTargetLaw KzFinishingLaw
def Uniform {n:ℕ} (k m:ℕ) (U V:Finset (Host n)) (C C₀:Finset ℕ):Prop :=
 ∀ D:Finset ℕ,D.card=m*k→D ⊆ Icc 1 n→C ∪ C₀ ⊆ D →
   ∀ E:Fin m→Fin (k+1)→Host n,
     (∀ a j b l,(j=0 ∨ j=Fin.last k)→(l=0 ∨ l=Fin.last k) →
       E a j=E b l→a=b∧j=l) →
     (∀ a j,j=0 ∨ j=Fin.last k→E a j ∉ U ∪ V) →
     ∃ Y:Fin m→Fin (k+1)→Host n,
       (∀ a j b l,Y a j=Y b l→a=b∧j=l) ∧
       (∀ a j,j=0 ∨ j=Fin.last k→Y a j=E a j) ∧
       (∀ a j,0 < j.val→j.val < k→Y a j∈U ∪ V) ∧
       (∀ a (j:Fin k),colour (Y a j.castSucc) (Y a j.succ)∈D) ∧
       ∀ a (j:Fin k) b (l:Fin k),colour (Y a j.castSucc) (Y a j.succ) =
         colour (Y b l.castSucc) (Y b l.succ)→a=b∧j=l
theorem of_batches {n k m:ℕ} (hn:0 < n) (kpos:0 < k)
   (U V:Finset (Host n)) (C C₀:Finset ℕ)
   (batches:∀ D:Finset (Fin n),D.card=m*k→pull n (C ∪ C₀) ⊆ D →
     ∀ outside:Fin m × Bool ↪ Host n,(∀ q,outside q ∉ U ∪ V) →
       Nonempty (Batch k (nd n hn) (fun i bit => outside (i,bit)) (U ∪ V) D)) :
   Uniform k m U V C C₀:=by
 intro D card within wells E ends fresh
 have h:=congrArg Finset.card (pull_map within)
 rw [card_map,card] at h
 have sub:pull n (C ∪ C₀) ⊆ pull n D:=by
   intro c hc
   exact mem_filter.mpr ⟨mem_univ _,wells (mem_filter.mp hc).2⟩
 exact PathTargetOutput.paths hn kpos (U ∪ V) D within E ends fresh
   (batches (pull n D) h sub)
theorem good_half {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (norm:∑ i,ρ i=1)
   (P:Ω→Prop) (limit:prob ρ (fun w => ¬P w)≤ 1/2) :
   ∃ H:Finset Ω,1/2≤ ∑ i∈H,ρ i∧∀ i∈H,P i:=by
 classical
 refine ⟨univ.filter P,?_,fun w hw => (mem_filter.mp hw).2⟩
 rw [sum_filter]
 have total:(∑ w,if P w then ρ w else 0)+prob ρ (fun w => ¬P w)=1:=by
   unfold prob
   rw [← sum_add_distrib,← norm]
   apply sum_congr rfl
   intro w _
   by_cases hw:P w <;> simp [hw]
 linarith
end PathTargetWeighted
end

section
namespace PathBUniform
open Finset KzCyclicPrescribed KzRandomSwitcher PathFinishingBatch
 PathTargetLaw
theorem complete {n k m m₁ m₂ m₃ ℓ w loss vCap cCap cap nearBudget d shortBudget h t absBudget:ℕ}
   (hn:0 < n) (big:100≤ n) (hpos:0 < h)
   (rows:m₁+m₂+m₃=m) (nearLength:k=3+(3*ℓ+1)+3)
   (smallLength:k=4*d+3) (absLength:k=695*(t+1))
   (blockIndex:Fin (3*h) ≃ Fin m₃ × Fin (t+1))
   (width:m₁+ℓ*(loss+loss+(vCap-w))≤ w)
   (nearRoom:7*(2*m₁)≤ nearBudget)
   (shortRoom:7*(m₂*(d+1))≤ shortBudget)
   (absRoom:m₃*(t+2)+6586*h≤ absBudget)
   (slack spend:ℕ) (secondSize:m₂*k=slack+spend) (slackSmall:slack≤ m₂*d)
   (paletteRoom:(ℓ+1)*w+cap+(ℓ*2)*cCap≤ m₁*k+slack)
   (U V W₁ W₂ W₃:Finset (Host n)) (C D₁ D₂ D₃:Finset (Fin n)) (L L₀:Finset ℕ)
   (w₁:W₁ ⊆ V) (w₂:W₂ ⊆ V) (w₃:W₃ ⊆ V)
   (apartNear:Disjoint U W₁)
   (apart₂:Disjoint (U ∪ W₁) W₂) (apart₃:Disjoint ((U ∪ W₁) ∪ W₂) W₃)
   (apartC:Disjoint C D₁)
   (apartC₂:Disjoint (C ∪ D₁) D₂)
   (apartC₃:Disjoint ((C ∪ D₁) ∪ D₂) D₃)
   (inside:((C ∪ D₁) ∪ D₂) ∪ D₃ ⊆ pull n (L ∪ L₀))
   (d₂Size:spend≤ D₂.card) (d₂Small:D₂.card≤ h)
   (tailRoom:D₂.card-spend≤ m₃*k)
   (nearMain:PathNearCatalogue.Ready (l:=ℓ) (t:=ℓ*2) hn U C w loss vCap cCap
     (2*((ℓ+1)*w)*4))
   (nearSmall:PathConnectorReservoir.Ready hn (D₁.disjSum W₁) nearBudget cap)
   (small:PathSmallEvent.Ready hn (D₂.disjSum W₂)
     (m₂*d) ((2*m₂+2*(m₂*d))*4) shortBudget)
   (absorber:∀ x y,x ≠ y→∀ c:Fin 100 ↪ Fin n,
     PathAbsorberPool.Robust hn c x y (D₃.disjSum W₃) absBudget) :
   PathTargetWeighted.Uniform k m U V L L₀:=by
 apply PathTargetWeighted.of_batches hn (by omega)
 intro D card dSub outside fresh
 have takeAll:((U ∪ W₁) ∪ W₂) ∪ W₃ ⊆ U ∪ V:=by
   exact union_subset (union_subset (union_subset subset_union_left (w₁.trans subset_union_right))
     (w₂.trans subset_union_right)) (w₃.trans subset_union_right)
 obtain ⟨B,_⟩:=PathBEvent.complete hn big hpos rows nearLength smallLength absLength
   blockIndex width nearRoom shortRoom absRoom slack spend secondSize slackSmall paletteRoom
   U W₁ W₂ W₃ C D₁ D₂ D₃ D apartNear apart₂ apart₃ apartC apartC₂ apartC₃ (inside.trans dSub)
   card d₂Size d₂Small tailRoom nearMain nearSmall small absorber outside (fun q h => fresh q (takeAll h))
 exact ⟨{ B with interior:=fun a j jl jr => takeAll (B.interior a j jl jr) }⟩
end PathBUniform
end

section
namespace PathBWeighted
universe u
open Finset KzCyclicPrescribed KzRandomSwitcher PathTargetLaw
 KzReservoir KzFinishingLaw KzCategoricalReservoir
theorem complete {n k m m₁ m₂ m₃ ℓ w loss vCap cCap cap nearBudget d shortBudget h t absBudget:ℕ}
   (hn:0 < n) (big:100≤ n) (hpos:0 < h)
   (rows:m₁+m₂+m₃=m) (nearLength:k=3+(3*ℓ+1)+3)
   (smallLength:k=4*d+3) (absLength:k=695*(t+1))
   (blockIndex:Fin (3*h) ≃ Fin m₃ × Fin (t+1))
   (width:m₁+ℓ*(loss+loss+(vCap-w))≤ w)
   (nearRoom:7*(2*m₁)≤ nearBudget) (shortRoom:7*(m₂*(d+1))≤ shortBudget)
   (absRoom:m₃*(t+2)+6586*h≤ absBudget) (absCap:h≤ m₃*k)
   (slack spend:ℕ) (secondSize:m₂*k=slack+spend) (slackSmall:slack≤ m₂*d)
   (paletteRoom:(ℓ+1)*w+cap+(ℓ*2)*cCap≤ m₁*k+slack)
   {Ω:Type u} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ j,0≤ ρ j) (norm:∑ j,ρ j=1)
   (U V:Ω→Finset (Host n)) (C C₀:Ω→Finset ℕ)
   (vApart:∀ j,Disjoint (U j) (V j)) (cApart:∀ j,Disjoint (C j) (C₀ j))
   (μ a b c:ℝ) (a0:0≤ a) (b0:0≤ b) (c0:0≤ c) (ratesFit:a+b+c≤ μ) (μ1:μ≤ 1)
   (law:HasLaw ρ (fun j => bits ((pull n (C₀ j)).disjSum (V j))) (fun _ => μ))
   (err₁ err₂ err₃ err₄ err₅:ℝ) (limit:err₁+err₂+err₃+err₄+err₅≤ 1/2)
   (bound₁:prob ρ (fun j => ¬PathNearCatalogue.Ready (l:=ℓ) (t:=ℓ*2)
     hn (U j) (pull n (C j)) w loss vCap cCap (2*((ℓ+1)*w)*4))≤ err₁)
   (bound₂:∀ {S:Type u} [Fintype S] (θ:S→ℝ),(∀ j,0≤ θ j) →
     ∀ X:S→Fin n ⊕ Host n→Bool,HasLaw θ X (fun _ => a) →
     prob θ (fun j => ¬PathConnectorReservoir.Ready hn (bitSet (X j)) nearBudget cap)≤ err₂)
   (bound₃:∀ {S:Type u} [Fintype S] (θ:S→ℝ),(∀ j,0≤ θ j) →
     ∀ X:S→Fin n ⊕ Host n→Bool,HasLaw θ X (fun _ => b) →
     prob θ (fun j => ¬PathSmallEvent.Ready hn (bitSet (X j)) (m₂*d)
       ((2*m₂+2*(m₂*d))*4) shortBudget)≤ err₃)
   (bound₄:∀ {S:Type u} [Fintype S] (θ:S→ℝ),(∀ j,0≤ θ j) →
     ∀ X:S→Fin n ⊕ Host n→Bool,HasLaw θ X (fun _ => c) →
     prob θ (fun j => ∃ x y,∃ f:Fin 100 ↪ Fin n,x ≠ y ∧
       ¬PathAbsorberPool.Robust hn f x y (bitSet (X j)) absBudget)≤ err₄)
   (bound₅:∀ {S:Type u} [Fintype S] (θ:S→ℝ),(∀ j,0≤ θ j) →
     ∀ X:S→Fin n ⊕ Host n→Bool,HasLaw θ X (fun _ => b) →
     prob θ (fun j => ¬(spend≤ (bitSet (X j)).toLeft.card∧(bitSet (X j)).toLeft.card≤ h))≤ err₅) :
   ∃ H:Finset Ω,1/2≤ ∑ j∈H,ρ j ∧
     ∀ j∈H,PathTargetWeighted.Uniform k m (U j) (V j) (C j) (C₀ j):=by
 classical
 let rate (j:Fin 3) (_:Fin n ⊕ Host n):=(![a,b,c]:Fin 3→ℝ) j
 have rates0 (j) (u):0≤ rate j u:=by fin_cases j <;> first | exact a0 | exact b0 | exact c0
 have rateSum (u):∑ j,rate j u≤ μ:=by
   simpa [rate,Fin.sum_univ_succ,add_assoc] using ratesFit
 obtain ⟨θ,X,θnn,keep,lawX,inside,apart⟩:=split ρ nn
   (fun j => bits ((pull n (C₀ j)).disjSum (V j))) (fun _ => μ) rate
   (fun _ => μ1) rates0 rateSum law
 let S:=Ω × (Labels (Fin n ⊕ Host n) (Fin 3))
 let pool (i:Fin 3) (j:S):=bitSet (X i j)
 let bad₁ (j:S):=¬PathNearCatalogue.Ready (l:=ℓ) (t:=ℓ*2)
   hn (U j.1) (pull n (C j.1)) w loss vCap cCap (2*((ℓ+1)*w)*4)
 let bad₂ (j:S):=¬PathConnectorReservoir.Ready hn (pool 0 j) nearBudget cap
 let bad₃ (j:S):=¬PathSmallEvent.Ready hn (pool 1 j) (m₂*d) ((2*m₂+2*(m₂*d))*4) shortBudget
 let bad₄ (j:S):=∃ x y,∃ f:Fin 100 ↪ Fin n,x ≠ y ∧
   ¬PathAbsorberPool.Robust hn f x y (pool 2 j) absBudget
 let bad₅ (j:S):=¬(spend≤ (pool 1 j).toLeft.card∧(pool 1 j).toLeft.card≤ h)
 let bad:Fin 5→S→Prop:=![bad₁,bad₂,bad₃,bad₄,bad₅]
 let error:Fin 5→ℝ:=![err₁,err₂,err₃,err₄,err₅]
 have e₁:prob θ bad₁≤ err₁:=(keep _).le.trans bound₁
 have e₂:prob θ bad₂≤ err₂:=bound₂ θ θnn (X 0) (lawX 0)
 have e₃:prob θ bad₃≤ err₃:=bound₃ θ θnn (X 1) (lawX 1)
 have e₄:prob θ bad₄≤ err₄:=bound₄ θ θnn (X 2) (lawX 2)
 have e₅:prob θ bad₅≤ err₅:=bound₅ θ θnn (X 1) (lawX 1)
 have each (j):prob θ (bad j)≤ error j:=by
   fin_cases j <;> first | exact e₁ | exact e₂ | exact e₃ | exact e₄ | exact e₅
 let good (j:Ω):=PathTargetWeighted.Uniform k m (U j) (V j) (C j) (C₀ j)
 have done (j:S) (yes:∀ i,¬bad i j):good j.1:=by
   let W (i:Fin 3):=(pool i j).toRight
   let D (i:Fin 3):=(pool i j).toLeft
   have con (i:Fin 3):(pool i j) ⊆ (pull n (C₀ j.1)).disjSum (V j.1):=by
     simpa only [bitSet_bits] using inside i j
   have wSub (i):W i ⊆ V j.1:=(subset_disjSum.mp (con i)).2
   have dSub (i):D i ⊆ pull n (C₀ j.1):=(subset_disjSum.mp (con i)).1
   have wApart:Pairwise (fun i i' => Disjoint (W i) (W i')):=by
     intro i i' ne
     apply disjoint_left.mpr
     exact fun v hv hv' => disjoint_left.mp (apart j ne) (mem_toRight.mp hv) (mem_toRight.mp hv')
   have dApart:Pairwise (fun i i' => Disjoint (D i) (D i')):=by
     intro i i' ne
     apply disjoint_left.mpr
     exact fun v hv hv' => disjoint_left.mp (apart j ne) (mem_toLeft.mp hv) (mem_toLeft.mp hv')
   have mainApart (i):Disjoint (U j.1) (W i):=(vApart j.1).mono_right (wSub i)
   have colourApart (i):Disjoint (pull n (C j.1)) (D i):=by
     refine disjoint_left.mpr fun v hc hd => ?_
     exact disjoint_left.mp (cApart j.1) (mem_filter.mp hc).2 (mem_filter.mp (dSub i hd)).2
   have allIn:(((pull n (C j.1)) ∪ D 0) ∪ D 1) ∪ D 2 ⊆ pull n (C j.1 ∪ C₀ j.1):=by
     have l:pull n (C j.1) ⊆ pull n (C j.1 ∪ C₀ j.1) :=
       fun x hx => mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_filter.mp hx).2⟩
     have r (i):D i ⊆ pull n (C j.1 ∪ C₀ j.1) :=
       fun x hx => mem_filter.mpr ⟨mem_univ _,mem_union_right _ (mem_filter.mp (dSub i hx)).2⟩
     exact union_subset (union_subset (union_subset l (r 0)) (r 1)) (r 2)
   have num:spend≤ (D 1).card∧(D 1).card≤ h:=not_not.mp (yes 4)
   have main:=not_not.mp (yes 0)
   have connector:=not_not.mp (yes 1)
   have small:=not_not.mp (yes 2)
   have absorb:∀ x y,x ≠ y→∀ f:Fin 100 ↪ Fin n,
       PathAbsorberPool.Robust hn f x y (pool 2 j) absBudget:=by
     intro x y ne f
     by_contra h
     exact yes 3 ⟨x,y,f,ne,h⟩
   apply PathBUniform.complete hn big hpos rows nearLength smallLength absLength
     blockIndex width nearRoom shortRoom absRoom slack spend secondSize slackSmall paletteRoom
     (U j.1) (V j.1) (W 0) (W 1) (W 2) (pull n (C j.1)) (D 0) (D 1) (D 2) (C j.1) (C₀ j.1)
     (wSub 0) (wSub 1) (wSub 2) (mainApart 0)
     (disjoint_union_left.mpr ⟨mainApart 1,wApart (by decide)⟩)
     (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨mainApart 2,wApart (by decide)⟩,wApart (by decide)⟩)
     (colourApart 0)
     (disjoint_union_left.mpr ⟨colourApart 1,dApart (by decide)⟩)
     (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨colourApart 2,dApart (by decide)⟩,dApart (by decide)⟩)
     allIn num.1 num.2 (by omega)
   · exact main
   · simpa [D,W,toLeft_disjSum_toRight] using connector
   · simpa [D,W,toLeft_disjSum_toRight] using small
   · simpa [D,W,toLeft_disjSum_toRight] using absorb
 have totalBad:prob ρ (fun j => ¬good j)≤ 1/2:=by
   rw [← keep]
   calc
     _≤ prob θ (fun j => ∃ i,bad i j):=by
       apply prob_mono θ θnn
       intro j no
       by_contra! yes
       exact no (done j yes)
     _≤ ∑ i,prob θ (bad i):=KzMatchingLayers.any_bound θ θnn bad
     _≤ ∑ i,error i:=sum_le_sum (fun i _ => each i)
     _≤ _:=by simpa [error,Fin.sum_univ_succ,add_assoc] using limit
 exact PathTargetWeighted.good_half ρ norm good totalBad
end PathBWeighted
end

section
namespace PathBScales
open Filter
abbrev cap (n:ℕ):=Nat.sqrt (2^Nat.sqrt (Nat.log 2 n))
abbrev height (k:ℕ):=Nat.sqrt (Nat.sqrt (Nat.log 2 k))
theorem host_growth (lower degree:ℕ) :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340→lower≤ k∧k^degree≤ n:=by
 let B:=lower+8340
 let N:=max (2^(degree^2)) (2^((B^2)^2))
 filter_upwards [eventually_ge_atTop N] with n nLarge
 intro k kn near
 let z:=Nat.sqrt (Nat.log 2 n)
 have nn:n ≠ 0:=by
   have h:=(le_max_left (2^(degree^2)) (2^((B^2)^2))).trans nLarge
   have hp:0 < 2^(degree^2):=by positivity
   omega
 have zd:degree≤ z:=Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide)
   ((le_max_left (2^(degree^2)) (2^((B^2)^2))).trans nLarge))
 have zb:B^2≤ z:=Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide)
   ((le_max_right (2^(degree^2)) (2^((B^2)^2))).trans nLarge))
 have capLarge:B≤ cap n:=by
   apply Nat.le_sqrt'.mpr
   have seed:B^2 < 2^(B^2):=Nat.lt_two_pow_self
   exact seed.le.trans (Nat.pow_le_pow_right (by decide) zb)
 have capSmall:k≤ 2^z:=kn.trans (Nat.sqrt_le_self _)
 have exponent:z*degree≤ Nat.log 2 n:=(Nat.mul_le_mul_left z zd).trans (Nat.sqrt_le _)
 refine ⟨by dsimp [B] at capLarge; omega,?_⟩
 calc
   _≤ (2^z)^degree:=by gcongr
   _=2^(z*degree):=(pow_mul ..).symm
   _≤ 2^Nat.log 2 n:=Nat.pow_le_pow_right (by decide) exponent
   _≤ n:=Nat.pow_log_le_self 2 nn
theorem height_growth (exponent:ℕ) :
   ∀ᶠ k:ℕ in atTop,2^(exponent*(height k)^3)≤ k:=by
 filter_upwards [eventually_ge_atTop (2^(exponent^4))] with k hk
 have nonzero:k ≠ 0:=by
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
theorem length_forms {k:ℕ} (residue:k%12=7) (factor:695 ∣ k) :
   ∃ l d t:ℕ,k=3+(3*l+1)+3∧k=4*d+3∧k=695*(t+1):=by
 have lower:7≤ k:=by omega
 obtain ⟨s,hs⟩:=factor
 have hpos:1≤ s:=by omega
 refine ⟨(k-7)/3,(k-3)/4,s-1,?_,?_,?_⟩ <;> omega
theorem exp_decay (power degree:ℕ) (c δ:ℝ) (c0:0 < c) (δ0:0 < δ) :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     ∀ a:ℝ,0≤ a→c≤ a*(k:ℝ)^power →
       (n:ℝ)^degree*Real.exp (-(a*n)) < δ:=by
 let d:=degree+1
 let F:ℝ:=((2*d).factorial:ℝ)
 let C:=(c*c)^d
 have F0:0 < F:=by dsimp [F]; positivity
 have C0:0 < C:=by dsimp [C]; positivity
 obtain ⟨N,hN⟩:=exists_nat_gt (F/(δ*C))
 filter_upwards [host_growth 1 (2*power),eventually_ge_atTop (max 1 N)] with n host nN
 intro k hk hk' a a0 hac
 have n0:0 < (n:ℝ):=by exact_mod_cast ((le_max_left 1 N).trans nN)
 have largeN:F < δ*C*n:=by
   have h:=hN.trans_le (Nat.cast_le.mpr ((le_max_right 1 N).trans nN))
   exact (div_lt_iff₀ (mul_pos δ0 C0)).mp h |>.trans_eq (by ring)
 have hPow:(k:ℝ)^(2*power)≤ n:=by exact_mod_cast (host k hk hk').2
 have sq:c*c≤ a^2*n:=by
   calc
     _=c^2:=by ring
     _≤ (a*(k:ℝ)^power)^2:=pow_le_pow_left₀ c0.le hac _
     _=a^2*(k:ℝ)^(2*power):=by rw [mul_pow,← pow_mul,Nat.mul_comm power]
     _≤ _:=by gcongr
 let x:=a*n
 have x0:0≤ x:=by dsimp [x]; positivity
 have weak:(c*c)*n≤ x^2:=by
   dsimp [x]
   nlinarith only [mul_le_mul_of_nonneg_right sq n0.le]
 have largeX:C*(n:ℝ)^d≤ x^(2*d):=by
   calc
     _=((c*c)*n)^d:=by rw [mul_pow]
     _≤ (x^2)^d:=by gcongr
     _=_:=by rw [pow_mul]
 have ev:=(div_le_iff₀ F0).mp (Real.pow_div_factorial_le_exp x x0 (2*d))
 have comparison:(n:ℝ)^degree*F < δ*(C*(n:ℝ)^d):=by
   calc
     _ < (n:ℝ)^degree*(δ*C*n):=mul_lt_mul_of_pos_left largeN (by positivity)
     _=_:=by dsimp [d]; rw [pow_succ]; ring
 rw [Real.exp_neg,← div_eq_mul_inv]
 apply (div_lt_iff₀ (Real.exp_pos _)).mpr
 refine lt_of_mul_lt_mul_right ?_ F0.le
 calc
   _ < δ*(C*(n:ℝ)^d):=comparison
   _≤ δ*(Real.exp x*F):=mul_le_mul_of_nonneg_left (largeX.trans ev) δ0.le
   _=_:=by ring
end PathBScales
end

section
namespace PathBDensity
open Filter PathBScales
theorem height_in_window (lower:ℕ) :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340→lower≤ height k:=by
 filter_upwards [host_growth (2^(lower^4)) 1] with n good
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
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     1≤ (k:ℝ)*(dyadic k exponent)^power:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth (exponent*power))
 filter_upwards [host_growth K 1] with n good
 intro k hk near
 have bound:(2:ℝ)^((exponent*power)*(height k)^3)≤ k:=by
   exact_mod_cast hK k (good k hk near).1
 unfold dyadic
 rw [div_pow,one_pow,← pow_mul,mul_one_div]
 have expEq:exponent*(height k)^3*power=exponent*power*(height k)^3:=by ring
 rw [expEq]
 exact (le_div_iff₀ (by positivity)).mpr (by simpa using bound)
theorem separate (large small power slack:ℕ) (r:small*power+slack≤ large) :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     dyadic k large≤ (dyadic k small)^power/(2:ℝ)^slack:=by
 filter_upwards [height_in_window 1] with n good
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
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     2*(stride*k*2^(exponent*(height k)^3))≤ n:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth exponent)
 filter_upwards [host_growth (max K (2*stride)) 3] with n good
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
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     (bound:ℝ)≤ (k:ℝ)*(dyadic k e)^power:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth (e*power+bound))
 filter_upwards [host_growth K 1,height_in_window 1] with n good heightGood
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
end PathBDensity
end

section
namespace PathBMinorRates
open Filter PathBScales PathBDensity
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
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     mu k/3+beta k+alpha k≤ mu k ∧
     5*lambda k≤ (alpha k)^2194/1200000 ∧
     7*xi k≤ (beta k/2)^5/400 ∧
     8*xi k≤ 2*(beta k/2)^2 ∧
     xi k≤ beta k/4∧2*beta k≤ lambda k/4170 ∧
     xi k+lambda k≤ 1/(4*(2:ℝ)^(height k)):=by
 filter_upwards [height_in_window 2,separate 2 1 1 1 (by decide),separate 12000 1 1 3 (by decide),
   separate 6000 2 2194 23 (by decide),separate 70000 12000 5 20 (by decide),
   separate 12000 6000 1 14 (by decide),separate 70000 1 1 0 (by decide),
   separate 6000 1 1 0 (by decide)] with n heightBound alpha' beta' lam abs middle xis lams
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
end PathBMinorRates
end

section
namespace PathBCounts
open Filter PathBScales PathBDensity PathBMinorRates
def firstCount (n k:ℕ):=min (n/(6400*k)/2) (n/(k*2^(height k)))
def secondCount (n k:ℕ):=rowsAtRate n k 1 70000
def thirdGroups (n k:ℕ):=n/(3*k*2^(6000*(height k)^3))
abbrev thirdCount (n k:ℕ):=3*thirdGroups n k
theorem sizes :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     let m:=firstCount n k
     let m₂:=secondCount n k
     let m₃:=thirdCount n k
     let ε:=((m:ℝ)*k)/n
     let q:=(1-1/(2:ℝ)^((height k)^2))*ε
     0 < n∧1920≤ k∧2^(height k)≤ k∧1920*k^3≤ n ∧
     1/(2*(2:ℝ)^(height k))≤ ε∧ε≤ 1/2^50∧2*ε/3≤ q∧q≤ 1 ∧
     2*(m₂+m₃)≤ m∧0 < thirdGroups n k ∧
     xi k/2≤ ((m₂:ℝ)*k)/n∧((m₂:ℝ)*k)/n≤ xi k ∧
     lambda k/2≤ ((m₃:ℝ)*k)/n∧((m₃:ℝ)*k)/n≤ lambda k:=by
 obtain ⟨K,hK⟩:=eventually_atTop.1 (height_growth 1)
 filter_upwards [host_growth (max 1920 K) 4,height_in_window 50,rounding_gate 1 70000,
   rounding_gate 3 6000,PathBMinorRates.gates] with n grow heightEnough secondGate thirdGate rates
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
end PathBCounts
end

section
namespace PathBMinorBudgets
open PathBMinorRates
theorem finite {n k m₂ g d t spend:ℕ} (smallLength:k=4*d+3) (absLength:k=695*(t+1))
   (spendRoom:spend≤ m₂*k)
   (shortAlloc:((m₂*k:ℕ):ℝ)≤ xi k*n)
   (absLow:lambda k*n/2≤ (((3*g)*k:ℕ):ℝ))
   (absAlloc:(((3*g)*k:ℕ):ℝ)≤ lambda k*n)
   (absGate:5*lambda k≤ (alpha k)^2194/1200000)
   (shortGate:7*xi k≤ (beta k/2)^5/400)
   (markGate:8*xi k≤ 2*(beta k/2)^2)
   (spareGate:xi k≤ beta k/4)
   (tailGate:2*beta k≤ lambda k/4170) :
   let h:=g*(t+1)
   ((spend:ℝ)≤ beta k*n/4)∧2*beta k*n≤ h ∧
     ((m₂*d:ℕ):ℝ)≤ beta k*n/4 ∧
     ((((2*m₂+2*(m₂*d))*4):ℕ):ℝ)≤ 2*(beta k/2)^2*n ∧
     (((7*(m₂*(d+1))):ℕ):ℝ)≤ (beta k/2)^5*n/400 ∧
     (((3*g*(t+2)+6586*h):ℕ):ℝ)≤ (alpha k)^2194*n/1200000:=by
 let h:=g*(t+1)
 have dm:d+1≤ k:=by omega
 have shortSteps:m₂*(d+1)≤ m₂*k:=Nat.mul_le_mul_left _ dm
 have shortCast:((m₂*(d+1):ℕ):ℝ)≤ ((m₂*k:ℕ):ℝ):=by exact_mod_cast shortSteps
 have spendCast:(spend:ℝ)≤ ((m₂*k:ℕ):ℝ):=by exact_mod_cast spendRoom
 have bPos:0≤ beta k:=by unfold beta PathBDensity.dyadic; positivity
 have n0:0≤ (n:ℝ):=Nat.cast_nonneg _
 have core:((m₂*(d+1):ℕ):ℝ)≤ xi k*n:=shortCast.trans shortAlloc
 have count:(3*g)*k=2085*h:=by rw [absLength]; dsimp [h]; ring
 have countR:(((3*g)*k:ℕ):ℝ)=2085*(h:ℝ):=by exact_mod_cast count
 have size:3*g*(t+2)+6586*h≤ 5*((3*g)*k):=by
   have d:t+2≤ k:=by omega
   have p:=Nat.mul_le_mul_left (3*g) d
   omega
 have sizeR:(((3*g*(t+2)+6586*h):ℕ):ℝ)≤ 5*(((3*g)*k:ℕ):ℝ):=by exact_mod_cast size
 change _∧_∧_∧_∧_∧(((3*g*(t+2)+6586*h):ℕ):ℝ)≤ _
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · nlinarith only [spendCast,shortAlloc,mul_le_mul_of_nonneg_right spareGate n0,mul_nonneg bPos n0]
 · nlinarith only [countR,absLow,mul_le_mul_of_nonneg_right tailGate n0]
 · have mcast:((m₂*d:ℕ):ℝ)≤ ((m₂*(d+1):ℕ):ℝ):=by
     exact_mod_cast Nat.mul_le_mul_left m₂ (show d≤ d+1 by omega)
   nlinarith only [mcast,core,mul_le_mul_of_nonneg_right spareGate n0]
 · push_cast at core ⊢
   nlinarith only [core,mul_le_mul_of_nonneg_right markGate n0]
 · push_cast at core ⊢
   nlinarith only [core,mul_le_mul_of_nonneg_right shortGate n0]
 · nlinarith only [sizeR,absAlloc,mul_le_mul_of_nonneg_right absGate n0]
end PathBMinorBudgets
end

section
namespace PathBBudgets
theorem core {m m₂ m₃ k l d:ℕ} (rows:m₂+m₃≤ m)
   (nearLength:k=3+(3*l+1)+3) (smallLength:k=4*d+3)
   (long:3≤ d) :
   let m₁:=m-(m₂+m₃)
   let slack:=m₂*k/5
   let spend:=m₂*k-slack
   let extra:=slack/(6*k)
   let w:=m₁+extra
   let loss:=extra/(4*(l+1))
   let cap:=slack/4
   m₁+m₂+m₃=m∧m₂*k=slack+spend∧slack≤ m₂*d∧w≤ m ∧
     m₁+l*(loss+loss+(w+loss-w))≤ w ∧
     (l+1)*w+cap+(l*2)*(w+loss)≤ m₁*k+slack:=by
 let m₁:=m-(m₂+m₃)
 let slack:=m₂*k/5
 let spend:=m₂*k-slack
 let extra:=slack/(6*k)
 let w:=m₁+extra
 let loss:=extra/(4*(l+1))
 let cap:=slack/4
 change m₁+m₂+m₃=m∧m₂*k=slack+spend∧slack≤ m₂*d∧w≤ m∧_∧_
 have kpos:0 < k:=by omega
 have ktrue:1≤ k:=kpos
 have slackSmall:slack≤ m₂*k:=Nat.div_le_self _ _
 have keep:m₁+m₂+m₃=m:=by dsimp [m₁]; omega
 have slackSlots:slack≤ m₂*d:=by
   have lens:k≤ 5*d:=by omega
   apply Nat.div_le_of_le_mul
   calc
     m₂*k≤ m₂*(5*d):=Nat.mul_le_mul_left m₂ lens
     _=_:=by ring
 have extraBound:6*(k*extra)≤ slack:=by
   calc
     _=(slack/(6*k))*(6*k):=by dsimp [extra]; ring
     _≤ _:=Nat.div_mul_le_self _ _
 have extraSmall:extra≤ k*extra:=by
   simpa using Nat.mul_le_mul_right extra ktrue
 have extra₂:extra≤ m₂:=by
   have h:k*extra≤ k*m₂:=by rw [Nat.mul_comm k m₂]; omega
   exact Nat.le_of_mul_le_mul_left h kpos
 have wSmall:w≤ m:=by dsimp [w]; omega
 have lost:(4*(l+1))*loss≤ extra:=by
   simpa [loss,Nat.mul_comm] using Nat.div_mul_le_self extra (4*(l+1))
 have deficit:l*(loss+loss+loss)≤ extra:=by
   calc
     _=(3*l)*loss:=by ring
     _≤ (4*(l+1))*loss:=Nat.mul_le_mul_right _ (by omega)
     _≤ _:=lost
 have slackForReserve:(3*l+1)*extra+cap+(l*2)*loss≤ slack:=by
   have kBound:(3*l+1)*extra≤ k*extra:=Nat.mul_le_mul_right _ (by omega)
   have lossBound:(l*2)*loss≤ extra:=(Nat.mul_le_mul_right _ (by omega)).trans lost
   have capBound:cap*4≤ slack:=Nat.div_mul_le_self _ _
   omega
 refine ⟨keep,by dsimp [spend]; omega,slackSlots,wSmall,?_,?_⟩
 · change m₁+l*(loss+loss+(w+loss-w))≤ w
   have sub:w+loss-w=loss:=Nat.add_sub_cancel_left w loss
   rw [sub]
   exact Nat.add_le_add_left deficit m₁
 · change (l+1)*w+cap+(l*2)*(w+loss)≤ m₁*k+slack
   have k₀:3*l+1≤ k:=by omega
   calc
     _=(3*l+1)*m₁+((3*l+1)*extra+cap+(l*2)*loss):=by dsimp [w]; ring
     _≤ k*m₁+slack:=Nat.add_le_add (Nat.mul_le_mul_right _ k₀) slackForReserve
     _=_:=by ring
end PathBBudgets
end

section
namespace PathBNearWidth
private theorem division (x d:ℕ) (dp:0 < d) (room:2*d≤ x) :
   x≤ 2*d*(x/d):=by
 have mod:=Nat.mod_lt x dp
 have sum:=Nat.div_add_mod' x d
 have lower:x≤ 2*(x/d*d):=by omega
 simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lower
theorem loss {n k count l:ℕ}
   (kpos:0 < k) (layers:l+1≤ k)
   (room:1920*k^3≤ n) (source:n≤ 2*k*count) :
   let slack:=count/5
   let extra:=slack/(6*k)
   let loss:=extra/(4*(l+1))
   n≤ 1920*k^3*loss∧0 < loss:=by
 let slack:=count/5
 let extra:=slack/(6*k)
 let loss:=extra/(4*(l+1))
 change n≤ 1920*k^3*loss∧0 < loss
 have kp:1≤ k:=kpos
 have square:k≤ k*k:=by simpa using Nat.mul_le_mul_left k kp
 have cubic:k*k≤ k^3:=by
   have:=Nat.mul_le_mul_left (k*k) kp
   simpa [pow_succ,Nat.mul_assoc] using this
 have hCount:10≤ count:=by
   apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
   calc
     _=20*k:=by ring
     _≤ 1920*k^3:=Nat.mul_le_mul (by norm_num) (square.trans cubic)
     _≤ _:=room.trans source
 have s1:n≤ 20*k*slack:=by
   calc
     _≤ (2*k)*count:=source
     _≤ (2*k)*(2*5*slack):=Nat.mul_le_mul_left _ (division count 5 (by decide) hCount)
     _=_:=by ring
 have hSlack:12*k≤ slack:=by
   apply Nat.le_of_mul_le_mul_left _ (show 0 < 20*k by positivity)
   calc
     _=240*(k*k):=by ring
     _≤ 1920*k^3:=Nat.mul_le_mul (by norm_num) cubic
     _≤ _:=room.trans s1
 have s2:n≤ 240*(k*k)*extra:=by
   calc
     _≤ (20*k)*slack:=s1
     _≤ (20*k)*(2*(6*k)*extra) :=
       Nat.mul_le_mul_left _ (division slack (6*k) (by positivity) (by omega))
     _=_:=by ring
 have hExtra:8*(l+1)≤ extra:=by
   apply Nat.le_of_mul_le_mul_left _ (show 0 < 240*(k*k) by positivity)
   calc
     _=(1920*(k*k))*(l+1):=by ring
     _≤ (1920*(k*k))*k:=Nat.mul_le_mul_left _ layers
     _=1920*k^3:=by ring
     _≤ _:=room.trans s2
 have s3:n≤ 1920*k^3*loss:=by
   calc
     _≤ (240*(k*k))*extra:=s2
     _≤ (240*(k*k))*(2*(4*(l+1))*loss) :=
       Nat.mul_le_mul_left _ (division extra (4*(l+1)) (by positivity) (by omega))
     _=(1920*(k*k)*loss)*(l+1):=by ring
     _≤ (1920*(k*k)*loss)*k:=Nat.mul_le_mul_left _ layers
     _=_:=by ring
 refine ⟨s3,?_⟩
 apply Nat.pos_of_ne_zero
 intro h
 have np:0 < n:=(by positivity:0 < 1920*k^3).trans_le room
 rw [h,Nat.mul_zero] at s3
 exact (not_le_of_gt np) s3
end PathBNearWidth
end

section
namespace PathBNearInputs
theorem finite {n k m w loss l:ℕ} (hn:0 < n) (kpos:0 < k)
   (width:w≤ m) (wide:m≤ 2*w)
   (lossSmall:loss≤ w) (lossPos:0 < loss) (lossLower:n≤ 1920*k^3*loss)
   (layers:3*(l+1)≤ k) (h:ℕ) (heightFit:2^h≤ k)
   (ε:ℝ) (εeq:ε=((m:ℝ)*k)/n) (εlow:1/(2*(2:ℝ)^h)≤ ε)
   (εhigh:ε≤ 1/2^50) (q:ℝ) (qLow:2*ε/3≤ q) :
   let r:ℝ:=(w:ℝ)/n
   let β:ℝ:=(loss:ℝ)/n
   let δ:ℝ:=β/16
   0 < r∧r≤ 1/2∧0 < β∧β≤ 1 ∧
     1/4≤ r*(k:ℝ)^2∧1/1920≤ β*(k:ℝ)^3 ∧
     (l:ℝ)*(r/2)≤ 1/2000000∧(2*(l:ℝ))*r≤ q ∧
     (r/2+2*δ)*(2*n+1)≤ (w+loss:ℕ)∧(r+2*δ)*n≤ (w+loss:ℕ) ∧
     (((2*((l+1)*w)*4):ℕ):ℝ)≤ 2*(1/2000000:ℝ)^2*n:=by
 let r:ℝ:=(w:ℝ)/n
 let β:ℝ:=(loss:ℝ)/n
 let δ:ℝ:=β/16
 have np:0 < (n:ℝ):=by exact_mod_cast hn
 have kp:0 < (k:ℝ):=by exact_mod_cast kpos
 have wpos:0 < (w:ℝ):=by exact_mod_cast lossPos.trans_le lossSmall
 have lpos:0 < (loss:ℝ):=by exact_mod_cast lossPos
 have r0:0 < r:=div_pos wpos np
 have β0:0 < β:=div_pos lpos np
 have rN:r*n=w:=div_mul_cancel₀ _ np.ne'
 have βN:β*n=loss:=div_mul_cancel₀ _ np.ne'
 have nr1:(1:ℝ)≤ n:=by exact_mod_cast hn
 have kr1:(1:ℝ)≤ k:=by exact_mod_cast kpos
 have loss1:(1:ℝ)≤ loss:=by exact_mod_cast lossPos
 have dl:3*((l:ℝ)+1)≤ k:=by exact_mod_cast layers
 have lowerW:ε≤ 2*(r*k):=by
   rw [εeq,show 2*(r*k)=(2*(w:ℝ)*k)/n by dsimp [r]; ring]
   apply (div_le_div_iff_of_pos_right np).mpr
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) kp.le
 have upperW:r*k≤ ε:=by
   rw [εeq,show r*k=((w:ℝ)*k)/n by dsimp [r]; ring]
   apply (div_le_div_iff_of_pos_right np).mpr
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast width) kp.le
 have r1:r≤ 1/2:=by
   have rk:=mul_le_mul_of_nonneg_left kr1 r0.le
   norm_num at εhigh ⊢
   linarith only [rk,upperW,εhigh]
 have β1:β≤ 1:=by
   have bw:β≤ r:=(div_le_div_iff_of_pos_right np).mpr (by exact_mod_cast lossSmall)
   linarith only [bw,r1]
 have powFit:(2:ℝ)^h≤ k:=by exact_mod_cast heightFit
 have rLower:1/4≤ r*(k:ℝ)^2:=by
   have e:=(div_le_iff₀ (show 0 < 2*(2:ℝ)^h by positivity)).mp (εlow.trans lowerW)
   have g:=mul_le_mul_of_nonneg_left powFit (show 0≤ 4*r*k by positivity)
   nlinarith only [e,g]
 have bLower:1/1920≤ β*(k:ℝ)^3:=by
   have h:(n:ℝ)≤ 1920*(k:ℝ)^3*loss:=by exact_mod_cast lossLower
   have scale:(1/1920:ℝ)*n≤ (β*(k:ℝ)^3)*n:=by
     nlinarith only [h,show (β*(k:ℝ)^3)*n=(loss:ℝ)*k^3 by rw [← βN]; ring]
   by_contra! small
   exact (not_lt_of_ge scale) (mul_lt_mul_of_pos_right small np)
 have wℓ:((l:ℝ)+1)*r≤ ε/3:=by
   have comp:=mul_le_mul_of_nonneg_right dl r0.le
   nlinarith only [comp,upperW]
 have βshape:β*(2*n+1)≤ 3*loss:=by
   have m:=mul_le_mul_of_nonneg_left (show (2:ℝ)*n+1≤ 3*n by linarith only [nr1]) β0.le
   nlinarith only [m,βN]
 have markEq:(((2*((l+1)*w)*4):ℕ):ℝ)=8*(((l:ℝ)+1)*r)*n:=by
   push_cast
   rw [← rN]
   ring
 refine ⟨r0,r1,β0,β1,rLower,bLower,?_,?_,?_,?_,?_⟩
 · nlinarith only [wℓ,εhigh,r0.le]
 · nlinarith only [wℓ,qLow,r0.le]
 · push_cast
   try dsimp [δ]
   nlinarith only [βshape,loss1,r1,rN]
 · push_cast
   try dsimp [δ]
   nlinarith only [rN,βN,lpos]
 · rw [markEq]
   have p:ε/3≤ 1/(4*(2000000:ℝ)^2):=by norm_num at εhigh ⊢; linarith
   have c:=mul_le_mul_of_nonneg_right (wℓ.trans p) np.le
   nlinarith only [c]
end PathBNearInputs
end

section
namespace PathBRegularity
open Filter PathBScales KzNibblePolynomialMargin
noncomputable def scale (r β:ℝ):=tolerance (r^2/5) (β/20)/20
theorem basic (r β:ℝ) (r0:0 < r) (r1:r≤ 1/2) (β0:0 < β) (β1:β≤ 1) :
   0 < scale r β∧scale r β≤ 1/8∧scale r β≤ β/10∧scale r β≤ (1-r)/2:=by
 have c0:0 < tolerance (r^2/5) (β/20):=by unfold tolerance; positivity
 have r2:r^2/5≤ 1:=by
   have:=pow_le_one₀ r0.le (show r≤ 1 by linarith) (n:=2)
   linarith
 have small:(β/20)^7≤ β/20:=by
   have b:=pow_le_one₀ (show 0≤ β/20 by positivity) (show β/20≤ 1 by linarith) (n:=6)
   calc
     _=(β/20)^6*(β/20):=by ring
     _≤ _:=by simpa using mul_le_mul_of_nonneg_right b (show 0≤ β/20 by positivity)
 have c1:tolerance (r^2/5) (β/20)≤ β:=by
   unfold tolerance
   have e:Real.exp (-2)≤ 1:=Real.exp_le_one_iff.mpr (by norm_num)
   calc
     _≤ 1*1*(β/20)/1073741824:=by gcongr
     _≤ _:=by linarith
 unfold scale
 exact ⟨by positivity,by linarith,by linarith,by linarith⟩
theorem polynomial (c d:ℝ) (c0:0 < c) (d0:0 < d) :
   ∃ a:ℝ,0 < a∧∀ (k:ℕ) (r β:ℝ),0≤ r→0≤ β →
     c≤ r*(k:ℝ)^2→d≤ β*(k:ℝ)^3→a≤ scale r β*(k:ℝ)^25:=by
 let C:ℝ:=Real.exp (-2)/(5*20^8*1073741824)
 refine ⟨C*c^2*d^7,by dsimp [C]; positivity,?_⟩
 intro k r β r0 β0 hr hβ
 calc
   _≤ C*(r*(k:ℝ)^2)^2*(β*(k:ℝ)^3)^7:=by gcongr
   _=_:=by unfold scale tolerance; dsimp [C]; ring
theorem eventually_gates (c d:ℝ) (c0:0 < c) (d0:0 < d) :
   ∃ b:ℝ,0 < b∧∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     ∀ r β:ℝ,0 < r→ r≤ 1/2→0 < β→β≤ 1 →
     c≤ r*(k:ℝ)^2→d≤ β*(k:ℝ)^3 →
     10≤ scale r β*n∧18≤ (scale r β)^3*n ∧
     72*(6:ℝ)^4≤ (tolerance (r^2/5) (β/20))^3*(5*n+2) ∧
     b≤ ((scale r β)^3/54)^2/576*(k:ℝ)^150:=by
 obtain ⟨a,a0,scaleBound⟩:=polynomial c d c0 d0
 let b:=a^6/(54^2*576)
 refine ⟨b,by dsimp [b]; positivity,?_⟩
 obtain ⟨K,hK⟩:=exists_nat_gt (18/a^3)
 filter_upwards [host_growth K 76] with n range
 intro k hk near r β r0 r1 β0 β1 hr hb
 obtain ⟨kLarge,host⟩:=range k hk near
 obtain ⟨η0,η1,_,_⟩:=basic r β r0 r1 β0 β1
 let η:=scale r β
 have size:18≤ a^3*(k:ℝ):=by
   have cc:=(div_lt_iff₀ (show 0 < a^3 by positivity)).mp
     (hK.trans_le (Nat.cast_le.mpr kLarge))
   linarith
 have scale₀:=scaleBound k r β r0.le β0.le hr hb
 have mid:a^3≤ η^3*(k:ℝ)^75:=by
   calc
     _≤ (η*(k:ℝ)^25)^3:=pow_le_pow_left₀ a0.le scale₀ _
     _=_:=by ring
 have cub:18≤ η^3*n:=by
   have host':(k:ℝ)^76≤ n:=by exact_mod_cast host
   calc
     _≤ a^3*(k:ℝ):=size
     _≤ (η^3*(k:ℝ)^75)*(k:ℝ):=by gcongr
     _=η^3*(k:ℝ)^76:=by ring
     _≤ _:=by gcongr
 have mul:η^3≤ η:=by
   have h:=pow_le_one₀ η0.le (show η≤ 1 by linarith) (n:=2)
   calc
     _=η*η^2:=by ring
     _≤ _:=by simpa using mul_le_mul_of_nonneg_left h η0.le
 have room:10≤ η*n:=(by norm_num:(10:ℝ)≤ 18).trans
   (cub.trans (mul_le_mul_of_nonneg_right mul (Nat.cast_nonneg n)))
 have unfolds:tolerance (r^2/5) (β/20)=20*η:=by
   dsimp [η,scale]
   ring
 refine ⟨room,cub,?_,?_⟩
 · rw [unfolds]
   have nonneg:0≤ η^3:=by positivity
   nlinarith only [cub,nonneg]
 · dsimp [b]
   calc
     _≤ (η^3*(k:ℝ)^75)^2/(54^2*576):=by
       rw [show a^6=(a^3)^2 by ring]
       gcongr
     _=_:=by ring
end PathBRegularity
end

section
namespace PathBErrors
open Filter PathBScales
theorem uniform (power:ℕ) (c:ℝ) (c0:0 < c) :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     ∀ a:ℝ,0≤ a→c≤ a*(k:ℝ)^power →
     ∀ P:ℝ,0≤ P→P≤ 100*(n:ℝ)^105 →
     ∀ offset:ℝ,offset≤ 1→P*Real.exp (offset-a*n)≤ 1/100:=by
 filter_upwards [exp_decay power 105 c (1/(10000*Real.exp 1)) c0 (by positivity)] with n decay
 intro k hk near a a0 rate P p0 pUpper offset off
 have exponential:Real.exp offset≤ Real.exp 1:=Real.exp_le_exp.mpr off
 have base:=decay k hk near a a0 rate
 have target:(10000*Real.exp 1)*((n:ℝ)^105*Real.exp (-(a*n))) < 1:=by
   have v:=(lt_div_iff₀ (by positivity:0 < 10000*Real.exp 1)).mp base
   linarith only [v,show (10000*Real.exp 1)*((n:ℝ)^105*Real.exp (-(a*n))) =
     ((n:ℝ)^105*Real.exp (-(a*n)))*(10000*Real.exp 1) by ring]
 calc
   _=P*Real.exp offset*Real.exp (-(a*n)):=by rw [sub_eq_add_neg,Real.exp_add]; ring
   _≤ (100*(n:ℝ)^105)*Real.exp 1*Real.exp (-(a*n)):=by gcongr
   _≤ _:=by nlinarith only [target]
theorem raise {a c:ℝ} {k d D:ℕ} (kpos:0 < k) (a0:0≤ a)
   (degree:d≤ D) (h:c≤ a*(k:ℝ)^d):c≤ a*(k:ℝ)^D:=by
 exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast kpos) degree) a0)
end PathBErrors
end

section
namespace PathBNearConnect
open PathBMinorRates
noncomputable def density (k:ℕ):=xi k/1000
theorem finite {n k m count:ℕ} (kpos:0 < k) (hn:0 < n)
   (mRoom:m*k≤ n)
   (lower:xi k/2≤ (count:ℝ)/n)
   (slackRoom:8≤ count/5)
   (rateRoom:xi k≤ mu k)
   (growth:(14*128*1000^5:ℝ)≤ (k:ℝ)*(xi k)^5) :
   let p:=density k
   let δ:=p/2
   0 < p∧p≤ mu k/3∧(p+2*δ)*n≤ ((count/5)/4:ℕ) ∧
     ((14*m:ℕ):ℝ)≤ p^5*n/128:=by
 let p:=density k
 change 0 < p∧p≤ mu k/3∧(p+2*(p/2))*n≤ ((count/5)/4:ℕ) ∧
   ((14*m:ℕ):ℝ)≤ p^5*n/128
 have np:0 < (n:ℝ):=by exact_mod_cast hn
 have kp:0 < (k:ℝ):=by exact_mod_cast kpos
 have pos:0 < p:=by unfold p density xi PathBDensity.dyadic; positivity
 have m0:0≤ (m:ℝ):=Nat.cast_nonneg _
 have capN:count≤ 80*((count/5)/4):=by omega
 have capR:(count:ℝ)≤ 80*(((count/5)/4:ℕ):ℝ):=by exact_mod_cast capN
 have lower':=(le_div_iff₀ np).mp lower
 have some:(m:ℝ)*(k:ℝ)≤ n:=by exact_mod_cast mRoom
 refine ⟨pos,?_,?_,?_⟩
 · unfold p density
   linarith only [rateRoom,show 0≤ mu k by unfold mu PathBDensity.dyadic; positivity]
 · unfold p density
   nlinarith only [capR,lower']
 · have size:14*128≤ (k:ℝ)*p^5:=by
     unfold p density
     rw [div_pow,← mul_div_assoc]
     apply (le_div_iff₀ (by norm_num:(0:ℝ) < 1000^5)).mpr
     exact growth
   have h:(14*(m:ℝ))*k≤ (p^5*n/128)*k:=by
     have g:=mul_le_mul_of_nonneg_right size m0
     have h:=mul_le_mul_of_nonneg_left some (pow_nonneg pos.le 5)
     nlinarith only [g,h]
   push_cast
   by_contra! bad
   exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right bad kp)
end PathBNearConnect
end

section
namespace PathBErrorBudget
open Filter PathBScales PathBDensity PathBMinorRates
set_option maxHeartbeats 1800000 in
theorem eventually_small (b:ℝ) (b0:0 < b) :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340 →
     ∀ l:ℕ,l≤ k →
     ∀ η δ:ℝ,0≤ η→η≤ 1/8→0≤ δ →
       b≤ ((η^3/54)^2/576)*(k:ℝ)^150→1/(16*1920:ℝ)≤ δ*(k:ℝ)^3 →
       let p:=PathBNearConnect.density k
       let q:=beta k/2
       (2*n*Real.exp (-((1/2000000:ℝ)^4*n)/768)+((l:ℝ)*(l*2) *
         ((2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))) +
         l*Real.exp (-δ^2*(2*n+1:ℕ))+(l*2)*Real.exp (-δ^2*n)))≤ 1/10 ∧
       ((2*(n:ℝ)+1)^2*Real.exp (1-p^5*n/64)+Real.exp (-(p/2)^2*n))≤ 1/10 ∧
       (Real.exp (-(beta k/8)^2*n)+(2*n*Real.exp (-(q^4*n)/768)+
         (2*(n:ℝ)+1)^2*Real.exp (1-q^5*n/64)))≤ 1/10 ∧
       (((2*n+1:ℕ)^2*n^100:ℕ)*Real.exp (1-(alpha k)^2194*n/1200000))≤ 1/10 ∧
       2*Real.exp (-beta k*n/4)≤ 1/10:=by
 let c:ℝ:=min b (1/10^40)
 have c0:0 < c:=lt_min b0 (by positivity)
 have ct:c≤ (1/10^40:ℝ):=min_le_right _ _
 filter_upwards [host_growth 1 1,PathBErrors.uniform 150 c c0,
   inverse_pow 70000 5,inverse_pow 70000 2,inverse_pow 12000 2,
   inverse_pow 12000 4,inverse_pow 12000 5,inverse_pow 12000 1,inverse_pow 2 2194]
   with n host estimates ξ5' ξ2' β2' β4' β5' β1' α'
 intro k hk near l lk η δ η0 η1 δ0 bLower dLower
 obtain ⟨kpos,kBound⟩:=host k hk near
 simp only [pow_one] at kBound
 have n1:(1:ℝ)≤ n:=by exact_mod_cast kpos.trans kBound
 have k0:0 < k:=kpos
 have lBound:(l:ℝ)≤ n:=by exact_mod_cast lk.trans kBound
 have hno:(2*(n:ℝ)+1)≤ 3*n:=by linarith
 have ξ0:0≤ xi k:=by unfold xi dyadic; positivity
 have β0:0≤ beta k:=by unfold beta dyadic; positivity
 have α0:0≤ alpha k:=by unfold alpha dyadic; positivity
 let p:=PathBNearConnect.density k
 let q:=beta k/2
 let T (a P z:ℝ):=P*Real.exp (z-a*n)
 have use (a P z:ℝ) (a0:0≤ a) (rate:c≤ a*(k:ℝ)^150)
     (P0:0≤ P) (D:ℕ) (Dsmall:D≤ 105) (Psmall:P≤ 100*(n:ℝ)^D) (z1:z≤ 1) :
     T a P z≤ 1/100:=estimates k hk near a a0 rate P P0
       (Psmall.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n1 Dsmall) (by norm_num))) z z1
 have fixed (a:ℝ) (a0:0≤ a) (gate:1/10^40≤ a*(k:ℝ)) :
     c≤ a*(k:ℝ)^150 :=
   PathBErrors.raise k0 a0 (show 1≤ 150 by decide)
     (by simpa only [pow_one] using ct.trans gate)
 have mr:T ((1/2000000:ℝ)^4/768) (2*n) 0≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 1 (by decide) (by simp; linarith) (by norm_num)
   apply fixed _ (by positivity)
   have good:(1:ℝ)≤ k:=by exact_mod_cast kpos
   norm_num
   linarith
 have δR:c≤ δ^2*(k:ℝ)^150:=by
   have sq:(1/(16*1920:ℝ))^2≤ (δ*(k:ℝ)^3)^2 :=
     pow_le_pow_left₀ (by positivity) dLower _
   have δpow:c≤ δ^2*(k:ℝ)^6:=by
     apply ct.trans
     calc
       _≤ (1/(16*1920:ℝ))^2:=by norm_num
       _≤ _:=sq.trans_eq (by ring)
   exact PathBErrors.raise k0 (sq_nonneg δ) (by decide) δpow
 have mp:T ((η^3/54)^2/576) ((l:ℝ)*(l*2)*(2*(n:ℝ)+1)*4) 1≤ 1/100:=by
   apply use _ _ _ (by positivity) ( (min_le_left _ _).trans bLower ) (by positivity) 3 (by decide) _ (by norm_num)
   calc
     _≤ (n:ℝ)*(n*2)*(3*n)*4:=by gcongr
     _≤ _:=by nlinarith only [show 0≤ (n:ℝ)^3 by positivity]
 have mc₁:T (δ^2) (l:ℝ) 0≤ 1/100 :=
   use _ _ _ (sq_nonneg _) δR (by positivity) 1 (by decide) (by simp; linarith) (by norm_num)
 have mc₂:T (δ^2) ((l:ℝ)*2) 0≤ 1/100 :=
   use _ _ _ (sq_nonneg _) δR (by positivity) 1 (by decide) (by simp; linarith) (by norm_num)
 have hostSq:(2*(n:ℝ)+1)^2≤ 9*(n:ℝ)^2:=by
   calc
     _≤ (3*(n:ℝ))^2:=pow_le_pow_left₀ (by positivity) hno _
     _=_:=by ring
 have B2:(2*(n:ℝ)+1)^2≤ 100*(n:ℝ)^2 :=
   hostSq.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
 have p0:0≤ p:=by unfold p PathBNearConnect.density; positivity
 have q0:0≤ q:=by dsimp [q]; positivity
 have ξ5:=ξ5' k hk near
 have ξ2:=ξ2' k hk near
 have b2:=β2' k hk near
 have b4:=β4' k hk near
 have b5:=β5' k hk near
 have b1:=β1' k hk near
 have a2194:=α' k hk near
 have nc:T (p^5/64) ((2*(n:ℝ)+1)^2) 1≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 2 (by decide) B2 (by norm_num)
   apply fixed _ (by positivity)
   unfold p PathBNearConnect.density
   rw [div_pow]
   nlinarith only [ξ5]
 have ncap:T ((p/2)^2) 1 0≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 0 (by decide) (by simp) (by norm_num)
   apply fixed _ (by positivity)
   unfold p PathBNearConnect.density
   nlinarith only [ξ2]
 have sc₁:T ((beta k/8)^2) 1 0≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 0 (by decide) (by simp) (by norm_num)
   apply fixed _ (by positivity)
   nlinarith only [b2]
 have sc₂:T (q^4/768) (2*n) 0≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 1 (by decide) (by simp; linarith) (by norm_num)
   apply fixed _ (by positivity)
   dsimp [q]
   nlinarith only [b4]
 have sc₃:T (q^5/64) ((2*(n:ℝ)+1)^2) 1≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 2 (by decide) B2 (by norm_num)
   apply fixed _ (by positivity)
   dsimp [q]
   nlinarith only [b5]
 have ab:T ((alpha k)^2194/1200000) ((2*n+1:ℕ)^2*n^100:ℕ) 1≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 102 (by decide) _ (by norm_num)
   · apply fixed _ (by positivity)
     linarith only [a2194]
   · push_cast
     calc
       _≤ (9*(n:ℝ)^2)*(n:ℝ)^100:=mul_le_mul_of_nonneg_right hostSq (by positivity)
       _≤ _:=by nlinarith only [show 0≤ (n:ℝ)^102 by positivity]
 have counts:T (beta k/4) 2 0≤ 1/100:=by
   apply use _ _ _ (by positivity) _ (by positivity) 0 (by decide) (by norm_num) (by norm_num)
   apply fixed _ (by positivity)
   simp only [pow_one] at b1
   linarith only [b1]
 have rateU:(η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576≤ 1-((η^3/54)^2/576)*n:=by
   have e:(η^3/54)/96≤ 1:=by linarith [pow_le_one₀ η0 (show η≤ 1 by linarith) (n:=3)]
   have g:=mul_le_mul_of_nonneg_left (show (n:ℝ)≤ (2*n+1:ℕ) by push_cast; linarith [n1])
     (show 0≤ (η^3/54)^2/576 by positivity)
   linarith only [e,g,show (η^3/54)^2*(2*n+1:ℕ)/576=(η^3/54)^2/576*(2*n+1:ℕ) by ring]
 have mp':((l:ℝ)*(l*2)*((2*n+1:ℕ)*(4*Real.exp
     ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))))≤ 1/100:=by
   calc
     _≤ T ((η^3/54)^2/576) ((l:ℝ)*(l*2)*(2*(n:ℝ)+1)*4) 1:=by
       dsimp [T]
       push_cast at rateU ⊢
       rw [show (l:ℝ)*(l*2)*(2*n+1)*(4:ℝ)*Real.exp (1-(η^3/54)^2/576*n) =
         (l:ℝ)*(l*2)*((2*n+1)*(4*Real.exp (1-(η^3/54)^2/576*n))) by ring]
       gcongr
     _≤ _:=mp
 have mc':(l:ℝ)*Real.exp (-δ^2*(2*n+1:ℕ))≤ 1/100:=by
   apply le_trans _ mc₁
   dsimp [T]
   rw [zero_sub]
   apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
   push_cast
   have g:=mul_le_mul_of_nonneg_left (show (n:ℝ)≤ 2*n+1 by linarith) (sq_nonneg δ)
   nlinarith only [g]
 dsimp [T] at mr mc₂ nc ncap sc₁ sc₂ sc₃ ab counts
 push_cast at mr mp' mc' mc₂ nc ncap sc₁ sc₂ sc₃ ab counts ⊢
 simp only [zero_sub,div_mul_eq_mul_div,neg_mul,neg_div] at mr mp' mc' mc₂ nc ncap sc₁ sc₂ sc₃ ab counts ⊢
 refine ⟨?_,?_,?_,?_,?_⟩
 · nlinarith only [mr,mp',mc',mc₂]
 · nlinarith only [nc,ncap]
 · nlinarith only [sc₁,sc₂,sc₃]
 · nlinarith only [ab]
 · nlinarith only [counts]
end PathBErrorBudget
end

section
namespace PathBShortRate
theorem compare {n budget:ℕ} (p:ℝ) (p0:0≤ p) (p1:p≤ 1)
   (room:(budget:ℝ)≤ p^5*n/128) :
   (2:ℝ)^budget*(1-p^5/2)^(n/16)≤ Real.exp (1-p^5*n/64):=by
 have ppos:=pow_nonneg p0 5
 have pup:=pow_le_one₀ p0 p1 (n:=5)
 have z:0≤ 1-p^5/2:=by linarith
 have zz:1-p^5/2≤ Real.exp (-(p^5/2)):=by linarith [Real.add_one_le_exp (-(p^5/2))]
 have m:(n:ℝ)≤ 16*(↑(n/16):ℝ)+15:=by exact_mod_cast (show n≤ 16*(n/16)+15 by omega)
 calc
   _≤ (Real.exp 1)^budget*(Real.exp (-(p^5/2)))^(n/16) :=
     mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _)
       (pow_le_pow_left₀ z zz _) (pow_nonneg z _) (by positivity)
   _=Real.exp ((budget:ℝ)+(↑(n/16):ℝ)*(-(p^5/2))):=by
     rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
   _≤ _:=by
     apply Real.exp_le_exp.mpr
     nlinarith [mul_le_mul_of_nonneg_left m ppos,mul_nonneg ppos (Nat.cast_nonneg (α:=ℝ) n)]
end PathBShortRate
end

section
namespace PathMiddleSize
open Finset KzReservoir KzCoupling KzCyclicPrescribed KzFinishingLaw
theorem failure {n:ℕ} (β:ℝ) (β0:0≤ β) (β1:β≤ 1)
   (lo hi:ℕ) (loSize:(lo:ℝ)≤ β*n/4) (hiSize:2*β*n≤ (hi:ℝ))
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ j,0≤ ρ j)
   (X:Ω→Fin n ⊕ Host n→Bool) (law:HasLaw ρ X (fun _ => β)) :
   prob ρ (fun j => ¬(lo≤ (bitSet (X j)).toLeft.card∧(bitSet (X j)).toLeft.card≤ hi)) ≤
     2*Real.exp (-β*n/4):=by
 have sameRate:rates (K:=Fin n) (V:=Host n) β β=fun _ => β:=by funext z; cases z <;> rfl
 have rateLaw:HasLaw ρ X (rates β β):=sameRate.symm ▸ law
 have pool (w:Fin n ⊕ Host n→Bool):rainbowPool w=(bitSet w).toLeft:=by
   ext d
   simp [rainbowPool,bitSet]
 have tails:=size_tails (K:=Fin n) (V:=Host n) β β β0 β0 β1 β1
 simp only [pool,Fintype.card_fin] at tails
 let low (j:Ω):=(bitSet (X j)).toLeft.card < lo
 let high (j:Ω):=hi < (bitSet (X j)).toLeft.card
 have left:prob ρ low≤ Real.exp (-β*n/4):=by
   refine (prob_mono ρ nn (F:=fun j => (((bitSet (X j)).toLeft.card:ℕ):ℝ) < β*n/4) ?_).trans ?_
   · intro j h
     exact (show (((bitSet (X j)).toLeft.card:ℕ):ℝ) < lo by exact_mod_cast h).trans_le loSize
   · exact (rateLaw (fun w => (((bitSet w).toLeft.card:ℕ):ℝ) < β*n/4)).trans_le tails.1
 have right:prob ρ high≤ Real.exp (-β*n/4):=by
   refine (prob_mono ρ nn (F:=fun j => 2*β*n < (((bitSet (X j)).toLeft.card:ℕ):ℝ)) ?_).trans ?_
   · intro j h
     exact hiSize.trans_lt (show (hi:ℝ) < (((bitSet (X j)).toLeft.card:ℕ):ℝ) by exact_mod_cast h)
   · exact (rateLaw (fun w => 2*β*n < (((bitSet w).toLeft.card:ℕ):ℝ))).trans_le tails.2
 calc
   _≤ prob ρ (fun j => low j ∨ high j):=by
     apply prob_mono ρ nn
     intro j h
     by_cases l:lo≤ (bitSet (X j)).toLeft.card
     · exact Or.inr (Nat.lt_of_not_ge (fun u => h ⟨l,u⟩))
     · exact Or.inl (Nat.lt_of_not_ge l)
   _≤ prob ρ low+prob ρ high:=PathNearCatalogue.union_le ρ nn _ _
   _≤ _:=by linarith only [left,right]
end PathMiddleSize
end

section
namespace PathBH2
open Filter Finset KzCyclicPrescribed KzFinishingLaw KzReservoir KzCoupling
 PathTargetLaw PathBScales PathBCounts PathBDensity
universe u
set_option maxHeartbeats 2500000 in
theorem complete :
   ∀ᶠ n:ℕ in atTop,∀ k≤ cap n,cap n < k+8340→k%12=7→695 ∣ k →
     let m:=firstCount n k
     let q:ℝ:=(1-1/(2:ℝ)^((height k)^2))*((m:ℝ)*k/n)
     let μ:=PathBMinorRates.mu k
     ∀ {Ω:Type u} [Fintype Ω] (ρ:Ω→ℝ),(∀ j,0≤ ρ j)→(∑ j,ρ j)=1 →
       ∀ (U V:Ω→Finset (Host n)) (C C₀:Ω→Finset ℕ),
         (∀ j,Disjoint (U j) (V j))→(∀ j,Disjoint (C j) (C₀ j)) →
         HasLaw ρ (fun j => bits (U j)) (fun _ => 1/1000000) →
         HasLaw ρ (fun j => bits (pull n (C j))) (fun _ => q) →
         HasLaw ρ (fun j => bits ((pull n (C₀ j)).disjSum (V j))) (fun _ => μ) →
         ∃ H:Finset Ω,1/2≤ ∑ j∈H,ρ j ∧
           ∀ j∈H,PathTargetWeighted.Uniform k m (U j) (V j) (C j) (C₀ j):=by
 classical
 obtain ⟨b,bp,bReg⟩:=PathBRegularity.eventually_gates (1/4) (1/1920) (by norm_num) (by norm_num)
 filter_upwards [PathBCounts.sizes,PathBMinorRates.gates,bReg,
   PathBErrorBudget.eventually_small b bp,inverse_pow 70000 1,
   faster_inverse 70000 5 (14*128*1000^5),eventually_ge_atTop 40000] with n sizes rates reg errors inv fast nBig
 intro k hk near residue div
 let m:=firstCount n k
 let m₂:=secondCount n k
 let g:=thirdGroups n k
 let m₃:=thirdCount n k
 let m₁:=m-(m₂+m₃)
 let ε:ℝ:=(m:ℝ)*k/n
 let q:ℝ:=(1-1/(2:ℝ)^((height k)^2))*ε
 let μ:=PathBMinorRates.mu k
 let α:=PathBMinorRates.alpha k
 let β:=PathBMinorRates.beta k
 let ξ:=PathBMinorRates.xi k
 change ∀ {Ω:Type u} [Fintype Ω] (ρ:Ω→ℝ),(∀ j,0≤ ρ j)→(∑ j,ρ j)=1 →
   ∀ (U V:Ω→Finset (Host n)) (C C₀:Ω→Finset ℕ),
     (∀ j,Disjoint (U j) (V j))→(∀ j,Disjoint (C j) (C₀ j)) →
     HasLaw ρ (fun j => bits (U j)) (fun _ => 1/1000000) →
     HasLaw ρ (fun j => bits (pull n (C j))) (fun _ => q) →
     HasLaw ρ (fun j => bits ((pull n (C₀ j)).disjSum (V j))) (fun _ => μ)→_
 intro Ω _ ρ nn norm U V C C₀ vApart cApart vLaw cLaw joint
 obtain ⟨l,d,t,nearLength,smallLength,absLength⟩:=length_forms residue div
 obtain ⟨hn,long,hFit,nWidth,eLow,eHigh,qLow,q1,half,gpos,shortLow,shortHigh,absLow,absHigh⟩:=sizes k hk near
 obtain ⟨splitRates,absGate,shortGate,markGate,spareGate,tailGate,_⟩:=rates k hk near
 have Np:0 < (n:ℝ):=by exact_mod_cast hn
 have Kp:0 < (k:ℝ):=by exact_mod_cast (show 0 < k by omega)
 have few:m₂+m₃≤ m:=by omega
 have dLong:3≤ d:=by omega
 let count:=m₂*k
 let slack:=count/5
 let spend:=count-slack
 let extra:=slack/(6*k)
 let w:=m₁+extra
 let loss:=extra/(4*(l+1))
 let cap:=slack/4
 let nearBudget:=14*m₁
 let shortBudget:=7*(m₂*(d+1))
 let h:=g*(t+1)
 let absBudget:=m₃*(t+2)+6586*h
 obtain ⟨rEq,secondSize,slackSmall,wUpper,survive,colorRoom⟩ :=
   PathBBudgets.core few nearLength smallLength dLong
 have source:n≤ 2*k*count:=by
   have f:ξ/2*(n:ℝ)≤ count:=by
     dsimp [count]
     push_cast
     exact (le_div_iff₀ Np).mp shortLow
   have inv':(1:ℝ)≤ (k:ℝ)*ξ:=by simpa using inv k hk near
   have a:=mul_le_mul_of_nonneg_right inv' Np.le
   have c:=mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) k)
   exact_mod_cast (show (n:ℝ)≤ 2*(k:ℝ)*count by nlinarith only [a,c])
 have layersL:l+1≤ k:=by omega
 have hl:3*(l+1)≤ k:=by omega
 obtain ⟨lossLower,lossPos⟩:=PathBNearWidth.loss (l:=l) (by omega) layersL nWidth source
 have lossSmall:loss≤ w:=(Nat.div_le_self _ _).trans (Nat.le_add_left _ _)
 have m2w:m≤ 2*w:=by
   have hh:2*(m₂+m₃)≤ m:=half
   have mm:m≤ 2*m₁:=by dsimp [m₁]; omega
   exact mm.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
 let r:ℝ:=(w:ℝ)/n
 let τ:ℝ:=(loss:ℝ)/n
 let δ:ℝ:=τ/16
 let η:=PathBRegularity.scale r τ
 obtain ⟨r0,rHalf,τ0,τ1,rLower,τLower,lBudget,cBudget,vSize,cSize,markRoom⟩ :=
   PathBNearInputs.finite hn (by omega) wUpper m2w lossSmall lossPos lossLower hl
     (height k) hFit ε rfl eLow eHigh q qLow
 obtain ⟨η0,η1,ητ,ηr⟩:=PathBRegularity.basic r τ r0 rHalf τ0 τ1
 obtain ⟨regRoom,largeReg,bigMatch,rateMid⟩:=reg k hk near r τ r0 rHalf τ0 τ1 rLower τLower
 have δLower:1/(16*1920:ℝ)≤ δ*(k:ℝ)^3:=by dsimp [δ]; linarith only [τLower]
 obtain ⟨em,ec,es,ea,ed⟩:=errors k hk near l (by omega) η δ η0.le η1
   (by dsimp [δ]; positivity) rateMid δLower
 have abs₁:PathBMinorRates.lambda k*n/2≤ ((m₃*k:ℕ):ℝ):=by
   push_cast
   have aux:=(le_div_iff₀ Np).mp absLow
   rwa [div_mul_eq_mul_div] at aux
 have abs₂:((m₃*k:ℕ):ℝ)≤ PathBMinorRates.lambda k*n:=by
   push_cast
   exact (div_le_iff₀ Np).mp absHigh
 have spendCap:spend≤ m₂*k:=Nat.sub_le _ _
 obtain ⟨spent,tailCap,spare,mark₂,shortCap,absCap⟩:=PathBMinorBudgets.finite (n:=n) (g:=g)
   smallLength absLength spendCap (by push_cast; exact (div_le_iff₀ Np).mp shortHigh)
   abs₁ abs₂ absGate shortGate markGate spareGate tailGate
 have stock:m*k≤ n:=by
   exact_mod_cast (show (m:ℝ)*k≤ n from (div_le_one Np).mp
     (eHigh.trans (by norm_num:(1/2^50:ℝ)≤ 1)))
 have n40:2*k*40≤ n:=by
   have t:80*k≤ 1920*k^3 :=
     Nat.mul_le_mul (by decide) (by simpa using Nat.pow_le_pow_right (by omega:0 < k) (show 1≤ 3 by decide))
   linarith only [t,nWidth]
 have enoughCount:40≤ count:=Nat.le_of_mul_le_mul_left
   (n40.trans source) (by positivity)
 have hslack:8≤ slack:=by dsimp [slack]; omega
 have ξμ:ξ≤ μ:=by
   have pp:=splitRates
   have sp:=spareGate
   have z:0≤ α:=by dsimp [α,PathBMinorRates.alpha,dyadic]; positivity
   have z':0≤ μ:=by dsimp [μ,PathBMinorRates.mu,dyadic]; positivity
   linarith only [pp,sp,z,z']
 have nearStock:m₁*k≤ n:=(Nat.mul_le_mul_right k (Nat.sub_le _ _)).trans stock
 obtain ⟨pC0,pC1,capC,budgetC⟩:=PathBNearConnect.finite
   (by omega) hn nearStock (by dsimp [count]; push_cast; exact shortLow)
   hslack ξμ (by exact_mod_cast fast k hk near)
 let pC:=PathBNearConnect.density k
 have μ1:μ≤ 1:=PathBMinorRates.le_one _ _
 have β1:β≤ 1:=PathBMinorRates.le_one _ _
 have α1:α≤ 1:=PathBMinorRates.le_one _ _
 have α0:0 < α:=by dsimp [α,PathBMinorRates.alpha,dyadic]; positivity
 have β0:0 < β:=by dsimp [β,PathBMinorRates.beta,dyadic]; positivity
 have blockCount:Fintype.card (Fin m₃ × Fin (t+1))=3*h:=by
   simp only [Fintype.card_prod,Fintype.card_fin]
   change (3*g)*(t+1)=3*(g*(t+1))
   ring
 let fIdx:Fin (3*h) ≃ Fin m₃ × Fin (t+1):=(Fintype.equivFinOfCardEq blockCount).symm
 have ht:h≤ m₃*k:=by
   have equ:m₃*k=2085*h:=by rw [absLength]; dsimp [m₃,h]; ring
   omega
 have connectorSlots:14*(n/16)+8 < 2*n+1:=by omega
 have μ0:0≤ μ:=by
   dsimp [μ,PathBMinorRates.mu,dyadic]
   positivity
 have hasBlocks:0 < h:=Nat.mul_pos gpos (Nat.succ_pos t)
 have nearRoom:7*(2*m₁)≤ nearBudget:=by change 7*(2*m₁)≤ 14*m₁; omega
 refine PathBWeighted.complete (w:=w) (loss:=loss) (vCap:=w+loss)
   (cCap:=w+loss) (cap:=cap) (nearBudget:=nearBudget) (shortBudget:=shortBudget)
   (absBudget:=absBudget) hn (by omega) hasBlocks
   rEq nearLength smallLength absLength fIdx survive nearRoom
   (le_rfl:_≤ shortBudget) (le_rfl:_≤ absBudget) ht slack spend secondSize slackSmall colorRoom
   ρ nn norm U V C C₀ vApart cApart μ (μ/3) β α (div_nonneg μ0 (by norm_num)) β0.le α0.le splitRates μ1 joint
   (1/10) (1/10) (1/10) (1/10) (1/10) (by norm_num) ?_ ?_ ?_ ?_ ?_
 · have major:=PathNearCatalogue.failure (l:=l) (t:=l*2) hn r τ η (1/1000000) q
     (1/2000000) (1/2000000) r0 (by linarith only [show r≤ 1/2 from rHalf])
     τ0 τ1 η0 η1 (by rfl) ητ ηr regRoom largeReg bigMatch
     (by norm_num) q1
     (by norm_num) (by norm_num) (by norm_num) lBudget (by push_cast; nlinarith only [cBudget])
     δ (div_nonneg τ0.le (by norm_num)) (by dsimp [δ]; linarith only [τ1]) (w+loss) (w+loss) (2*((l+1)*w)*4)
     (by simpa [Host,r,δ,τ,w,extra,slack,count,m₁] using vSize)
     (by simpa [r,δ,τ,w,extra,slack,count,m₁] using cSize) markRoom
     ρ nn (fun j => bits (U j)) (fun j => bits (pull n (C j))) vLaw cLaw
   have fw:⌊r*n⌋₊=w:=by
     rw [show r*n=(w:ℝ) by dsimp [r]; field_simp,Nat.floor_natCast]
   have fl:⌊τ*n⌋₊=loss:=by
     rw [show τ*n=(loss:ℝ) by dsimp [τ]; field_simp,Nat.floor_natCast]
   rw [fw,fl] at major
   simp only [bitSet_bits,Host,Fintype.card_fin] at major
   exact major.trans (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using em)
 · intro S _ θ pos X law
   have e:=PathConnectorReservoir.failure hn pC (μ/3) (pC/2)
     pC0.le pC1 (by linarith) (by positivity) (by linarith) (n/16) nearBudget cap
     connectorSlots capC θ pos X law
   have cp:=PathBShortRate.compare pC pC0.le (show pC≤ 1 by linarith) budgetC
   exact e.trans ((add_le_add (mul_le_mul_of_nonneg_left cp (sq_nonneg _)) le_rfl).trans ec)
 · intro S _ θ pos X law
   have e:=PathSmallEvent.failure hn β (β/2) (β/2) (β/8)
     (by positivity) (by positivity) (by linarith) β1 (by positivity) (by linarith)
     (m₂*d) ((2*m₂+2*(m₂*d))*4) shortBudget (n/16)
     (by linarith only [spare]) mark₂ connectorSlots θ pos X law
   have budget':(shortBudget:ℝ)≤ (β/2)^5*n/128:=by
     dsimp [shortBudget]
     exact shortCap.trans (by nlinarith only [show 0≤ (β/2)^5*n by positivity])
   have cp:=PathBShortRate.compare (β/2) (by positivity) (by linarith) budget'
   exact e.trans ((add_le_add le_rfl (add_le_add le_rfl
     (mul_le_mul_of_nonneg_left cp (sq_nonneg _)))).trans es)
 · intro S _ θ pos X law
   have eq:KzCoupling.rates (K:=Fin n) (V:=Host n) α α=fun _ => α:=by
     funext z
     cases z <;> rfl
   have e:=PathFixedEvent.failure hn nBig α α α0.le α1 α0.le α1 absBudget
     (by rwa [min_self]) θ X (eq.symm ▸ law)
   simpa only [min_self] using e.trans (by simpa only [min_self] using ea)
 · intro S _ θ pos X law
   exact (PathMiddleSize.failure β β0.le β1 spend h spent tailCap θ pos X law).trans ed
end PathBH2
end

section
namespace PathBH2Target
open Filter Finset KzCyclicPrescribed KzFinishingLaw PathTargetLaw
 PathBCounts PathBDensity PathBMinorRates
def H2:Prop :=
 ∀ᶠ n:ℕ in atTop,
   let L:=Nat.sqrt (2^Nat.sqrt (Nat.log 2 n))
   ∀ k:ℕ,k≤ L→L < k+8340→k%12=7→695 ∣ k →
   let B:=n/(6400*k)
   let h:=Nat.sqrt (Nat.sqrt (Nat.log 2 k))
   let m:=min (B/2) (n/(k*2^h))
   let eta:ℝ:=1/2^(h^2)
   let mu:ℝ:=1/2^(h^3)
   let q:ℝ:=(1-eta)*((m:ℝ)*k/n)
   let p:ℝ:=1/1000000
   let col (x y:Fin (2*n+1)):=min (x-y).val (y-x).val
   ∀ (N:ℕ) (w:Fin N→ℝ) (U V₀:Fin N→Finset (Fin (2*n+1)))
       (C C₀:Fin N→Finset ℕ),
     ((∀ i,0≤ w i)∧(∑ i,w i)=1 ∧
     (∀ i,Disjoint (U i) (V₀ i)∧Disjoint (C i) (C₀ i) ∧
        C i ⊆ Icc 1 n∧C₀ i ⊆ Icc 1 n) ∧
     (∀ A B,Disjoint A B →
       (∑ i,if A ⊆ U i∧B ⊆ V₀ i then w i else 0)=p^A.card*mu^B.card) ∧
     (∀ A B,A ∪ B ⊆ Icc 1 n→Disjoint A B →
       (∑ i,if A ⊆ C i∧B ⊆ C₀ i then w i else 0)=q^A.card*mu^B.card) ∧
     (∀ A B,B ⊆ Icc 1 n →
       (∑ i,if A ⊆ V₀ i∧B ⊆ C₀ i then w i else 0)=mu^(A.card+B.card))) →
     ∃ H:Finset (Fin N),1/2≤ ∑ i∈H,w i∧∀ i∈H,
       ∀ D:Finset ℕ,D.card=m*k→D ⊆ Icc 1 n→C i ∪ C₀ i ⊆ D →
       ∀ E:Fin m→Fin (k+1)→Fin (2*n+1),
         (∀ a j b l,(j=0 ∨ j=Fin.last k)→(l=0 ∨ l=Fin.last k) →
           E a j=E b l→a=b∧j=l) →
         (∀ a j,j=0 ∨ j=Fin.last k→E a j ∉ U i ∪ V₀ i) →
         ∃ Y:Fin m→Fin (k+1)→Fin (2*n+1),
           (∀ a j b l,Y a j=Y b l→a=b∧j=l) ∧
           (∀ a j,j=0 ∨ j=Fin.last k→Y a j=E a j) ∧
           (∀ a j,0 < j.val→j.val < k→Y a j∈U i ∪ V₀ i) ∧
           (∀ a (j:Fin k),col (Y a j.castSucc) (Y a j.succ)∈D) ∧
           ∀ a (j:Fin k) b (l:Fin k),col (Y a j.castSucc) (Y a j.succ) =
             col (Y b l.castSucc) (Y b l.succ)→a=b∧j=l
theorem solution:H2:=by
 classical
 unfold H2
 filter_upwards [PathBH2.complete] with n ready
 dsimp
 intro k hk near residue divided N w U V C C₀ all
 obtain ⟨nn,norm,apart,vertices,colours,joint⟩:=all
 have v {A:Finset (Host n)} :
     prob w (fun i => A ⊆ U i)=(1/1000000:ℝ)^A.card:=by
   have h:=vertices A ∅ (by simp)
   simp only [empty_subset,and_true,card_empty,pow_zero,mul_one] at h
   exact (by
     unfold prob
     apply sum_congr rfl
     intro i _
     by_cases hs:A ⊆ U i <;> simp [hs]:prob w (fun i => A ⊆ U i)=_).trans h
 have c (A:Finset ℕ) (sub:A ⊆ Icc 1 n) :
     prob w (fun i => A ⊆ C i) =
       ((1-1/(2:ℝ)^(PathBScales.height k)^2)*((firstCount n k:ℝ)*k/n))^A.card:=by
   have h:=colours A ∅ (by simpa using sub) (by simp)
   simp only [empty_subset,and_true,card_empty,pow_zero,mul_one] at h
   refine Eq.trans ?_ h
   unfold prob
   apply sum_congr rfl
   intro i _
   by_cases hs:A ⊆ C i <;> simp [hs]
 have s (A:Finset (Host n)) (B:Finset ℕ) (sub:B ⊆ Icc 1 n) :
     prob w (fun i => A ⊆ V i∧B ⊆ C₀ i)=(mu k)^(A.card+B.card):=by
   have h:=joint A B sub
   refine (Eq.trans ?_ h).trans ?_
   · unfold prob
     apply sum_congr rfl
     intro i _
     by_cases hs:A ⊆ V i∧B ⊆ C₀ i <;> simp [hs]
   · simp [mu,dyadic]
 obtain ⟨vLaw,cLaw⟩:=major w U C (1/1000000) _ (fun _ => v) c
 have sLaw:=minor w V C₀ (mu k) s
 have rates:KzCoupling.rates (K:=Fin n) (V:=Host n) (mu k) (mu k)=fun _ => mu k:=by
   funext coordinate
   cases coordinate <;> rfl
 rw [rates] at sLaw
 exact ready k hk near residue divided w nn norm U V C C₀
   (fun i => (apart i).1) (fun i => (apart i).2.1) vLaw cLaw sLaw
end PathBH2Target
end

theorem OMA.solution:OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1.H2:=PathBH2Target.solution
