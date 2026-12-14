import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1_H1_R1
import Mathlib

-- Based on the Kotzig research by @nickLayman and collaborators.
-- Adapted for Case A by @XxNekroZxX. Source: Montgomery, Pokrovskiy and Sudakov, arXiv 2001.02665.
private lemma kotzigMidpointInjective {n:ℕ} {a b:Fin (2*n+1)} (h:a+a=b+b):a=b:=by
 have hh:=congrArg Fin.val h
 simp only [Fin.val_add] at hh
 have mod:2*a.val ≡ 2*b.val [MOD 2*n+1]:=by simpa [Nat.ModEq,two_mul] using hh
 have cop:(2*n+1).Coprime 2:=Nat.coprime_two_right.mpr ⟨n,rfl⟩
 exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop mod).eq_of_lt_of_lt a.isLt b.isLt)
section
namespace KzThreshold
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
theorem power_div_n (C:ℕ) :
   Tendsto (fun n => (scale n:ℝ)^C/(n:ℝ)) atTop (𝓝 0):=by
 have inv:Tendsto (fun n => (1:ℝ)/(scale n:ℝ)) atTop (𝓝 0):=by
   exact tendsto_const_nhds.div_atTop scale_real_tendsto
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ inv
 filter_upwards [power_le (C+1),eventually_ge_atTop 1] with n bound hn
 have npos:(0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
 have dpos:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 apply (div_le_div_iff₀ npos dpos).mpr
 have h:(scale n:ℝ)^(C+1)≤ n:=by exact_mod_cast bound
 simpa only [pow_succ,one_mul] using h
theorem n_div_power (C:ℕ) :
   Tendsto (fun n:ℕ => (n:ℝ)/(scale n:ℝ)^C) atTop atTop:=by
 apply tendsto_atTop.2
 intro M
 filter_upwards [scale_real_tendsto.eventually_ge_atTop M,power_le (C+1)] with n hm h
 apply hm.trans
 apply (le_div_iff₀ (by exact pow_pos (by exact_mod_cast scale_pos n) C)).mpr
 have h':(scale n:ℝ)^(C+1)≤ n:=by exact_mod_cast h
 simpa only [pow_succ,mul_comm] using h'
end KzThreshold
end
section
namespace KzThresholdFractions
open Filter Topology KzThreshold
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
theorem quotient (C:ℕ):Tendsto (fun n => n/(scale n)^C) atTop atTop:=by
 apply tendsto_atTop.2
 intro M
 filter_upwards [(n_div_power C).eventually_ge_atTop (M:ℝ)] with n h
 apply (Nat.le_div_iff_mul_le (pow_pos (scale_pos n) C)).mpr
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have h':=(le_div_iff₀ (pow_pos D0 C)).mp h
 exact_mod_cast h'
theorem division_fraction (n d:ℕ) (n0:0 < n) (d0:0 < d) (q0:0 < n/d) :
   1/(2*(d:ℝ))≤ (n/d:ℕ)/(n:ℝ)∧(n/d:ℕ)/(n:ℝ)≤ 1/(d:ℝ):=by
 have nr:(0:ℝ) < n:=by exact_mod_cast n0
 have dr:(0:ℝ) < d:=by exact_mod_cast d0
 have q1:(1:ℝ)≤ (n/d:ℕ):=by exact_mod_cast q0
 have up:(n/d:ℕ)*(d:ℝ)≤ n:=by exact_mod_cast Nat.div_mul_le_self n d
 have natlo:n < (n/d+1)*d:=by
   have h:=Nat.div_add_mod n d
   have rem:=Nat.mod_lt n d0
   nlinarith only [h,rem]
 have lo:(n:ℝ) < ((n/d:ℕ)+1)*(d:ℝ):=by exact_mod_cast natlo
 constructor
 · apply (div_le_div_iff₀ (by positivity:(0:ℝ) < 2*d) nr).mpr
   have h:=mul_le_mul_of_nonneg_right q1 dr.le
   nlinarith only [lo,h]
 · apply (div_le_div_iff₀ nr dr).mpr
   simpa only [one_mul] using up
theorem fraction_bounds (C:ℕ):∀ᶠ n in atTop,
   1/(2*(scale n:ℝ)^C)≤ ((n/(scale n)^C:ℕ):ℝ)/(n:ℝ) ∧
   ((n/(scale n)^C:ℕ):ℝ)/(n:ℝ)≤ 1/(scale n:ℝ)^C:=by
 filter_upwards [(quotient C).eventually_ge_atTop 1,eventually_ge_atTop 1] with n h hn
 simpa only [Nat.cast_pow] using division_fraction n ((scale n)^C) (by omega)
   (pow_pos (scale_pos n) C) (by omega)
theorem fraction_tendsto (C:ℕ) (hC:0 < C) :
   Tendsto (fun n:ℕ => ((n/(scale n)^C:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0):=by
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (inverse_power C hC 1)
 exact (fraction_bounds C).mono (fun _ h => h.2)
end KzThresholdFractions
end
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
end KzNibblePolynomialMargin
end
section
namespace KzCaseANearScales
open Filter Topology KzThreshold KzThresholdFractions
def d (n:ℕ):ℕ:=(scale n)^128
noncomputable def q (n:ℕ):ℝ:=1/(scale n:ℝ)^20
noncomputable def beta (n:ℕ):ℝ:=1/(scale n:ℝ)^8
end KzCaseANearScales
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
structure Link (V K:Type*) where
 shade:K
 left:V
 right:V
def Link.vertices {V K:Type*} [DecidableEq V] (d:Link V K):Finset V:={d.left,d.right}
theorem choose_links {V K:Type*} [DecidableEq V] [DecidableEq K] {t:ℕ}
   (edgeColour:V→V→K) (x:Fin (t+1)→V) (pool banV:Finset V) (banC:Finset K)
   (common:Fin t→Finset K)
   (witness:∀ i,∀ d∈common i,
     (∃ z∈pool,edgeColour (x i.castSucc) z=d)∧(∃ z∈pool,edgeColour (x i.succ) z=d))
   (room:∀ i:Fin t,banC.card+i.val+2*(banV.card+2*i.val) < (common i).card) :
   ∃ L:Fin t→Link V K,
     (∀ i,(L i).shade∈common i∧(L i).shade ∉ banC ∧
       (L i).vertices ⊆ pool∧Disjoint (L i).vertices banV ∧
       edgeColour (x i.castSucc) (L i).left=(L i).shade ∧
       edgeColour (x i.succ) (L i).right=(L i).shade) ∧
     Pairwise (fun i j => Disjoint (L i).vertices (L j).vertices∧(L i).shade ≠ (L j).shade):=by
 classical
 let ok (i:Fin t) (l:Link V K):=l.shade∈common i∧l.shade ∉ banC ∧
   l.vertices ⊆ pool∧Disjoint l.vertices banV ∧
   edgeColour (x i.castSucc) l.left=l.shade∧edgeColour (x i.succ) l.right=l.shade
 obtain ⟨L,hL,sep⟩:=pack Link.vertices (fun l:Link V K => {l.shade}) 2 1 t ok (by
   intro i X D hx hd
   let B:=banV ∪ X
   let bad:=(banC ∪ D) ∪ (B.image (edgeColour (x i.castSucc)) ∪ B.image (edgeColour (x i.succ)))
   have bsize:B.card≤ banV.card+2*i.val :=
     (card_union_le _ _).trans (Nat.add_le_add_left (by omega) _)
   have sz:bad.card≤ banC.card+i.val+2*(banV.card+2*i.val):=by
     have h1:=card_union_le banC D
     have h2:=card_union_le (B.image (edgeColour (x i.castSucc))) (B.image (edgeColour (x i.succ)))
     have h3:=card_union_le (banC ∪ D) (B.image (edgeColour (x i.castSucc)) ∪ B.image (edgeColour (x i.succ)))
     have h4:(B.image (edgeColour (x i.castSucc))).card≤ B.card:=card_image_le
     have h5:(B.image (edgeColour (x i.succ))).card≤ B.card:=card_image_le
     dsimp only [bad]; omega
   obtain ⟨d,di,free⟩:∃ d∈common i,d ∉ bad:=by
     by_contra! h
     exact (Nat.not_le_of_lt (room i)) ((card_le_card h).trans sz)
   obtain ⟨⟨u,up,cu⟩,⟨v,vp,cv⟩⟩:=witness i d di
   have uf:u ∉ B:=fun h => free (mem_union_right _ (mem_union_left _ (cu ▸ mem_image_of_mem _ h)))
   have vf:v ∉ B:=fun h => free (mem_union_right _ (mem_union_right _ (cv ▸ mem_image_of_mem _ h)))
   have dc:d ∉ banC:=fun h => free (mem_union_left _ (mem_union_left _ h))
   have dd:d ∉ D:=fun h => free (mem_union_left _ (mem_union_right _ h))
   let l:Link V K:=⟨d,u,v⟩
   have fresh:Disjoint l.vertices B:=by simpa [l,Link.vertices,Finset.disjoint_insert_left] using And.intro uf vf
   have poolOK:l.vertices ⊆ pool:=by
     intro z hz
     rcases (by simpa [l,Link.vertices] using hz:z=u ∨ z=v) with rfl|rfl
     exacts [up,vp]
   refine ⟨l,⟨di,dc,poolOK,fresh.mono_right Finset.subset_union_left,cu,cv⟩,?_,by simp,?_,?_⟩
   · exact (card_insert_le _ _).trans (by simp)
   · exact fresh.mono_right Finset.subset_union_right
   · simpa [l] using dd)
 exact ⟨L,fun i => (hL i).1,fun _ _ ne => ⟨(sep ne).1,by simpa using (sep ne).2⟩⟩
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
theorem assemble {V K:Type*} [DecidableEq V] [DecidableEq K] {t:ℕ}
   (colour:V→V→K) (a y:Fin (t+1)→V) (c:Fin (t+1)→K) (L:Fin t→Link V K)
   (base:∀ j,colour (a j) (y j)=c j)
   (sides:∀ i,colour (a i.castSucc) (L i).left=(L i).shade ∧
     colour (a i.succ) (L i).right=(L i).shade)
   (clean:∀ j i,y j ∉ (L i).vertices∧c j ≠ (L i).shade)
   (sep:Pairwise (fun i j => Disjoint (L i).vertices (L j).vertices∧(L i).shade ≠ (L j).shade))
   (j:Fin (t+1)) :
   ∃ f:Fin (t+1) ↪ V,
     (∀ i,f i∈univ.image y ∪ univ.biUnion (fun k => (L k).vertices)) ∧
     Function.Injective (fun i => colour (a i) (f i)) ∧
     univ.image (fun i => colour (a i) (f i))=insert (c j) (univ.image (fun k => (L k).shade)):=by
 let tip (k:Fin t):=if k.castSucc < j then (L k).left else (L k).right
 have mem (k:Fin t):tip k∈(L k).vertices:=by
   dsimp [tip,Link.vertices]
   split <;> simp
 have shade (k:Fin t):colour (a (j.succAbove k)) (tip k)=(L k).shade:=by
   by_cases h:k.castSucc < j
   · simpa [tip,h,Fin.succAbove_of_castSucc_lt _ _ h] using (sides k).1
   · simpa [tip,h,Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)] using (sides k).2
 let f:Fin (t+1)→V:=Fin.insertNth j (y j) tip
 have fst:f j=y j:=Fin.insertNth_apply_same ..
 have snd (k:Fin t):f (j.succAbove k)=tip k:=Fin.insertNth_apply_succAbove ..
 have different (k:Fin t):y j ≠ tip k:=fun h => (clean j k).1 (h ▸ mem k)
 have ti:Function.Injective tip:=by
   intro k l eq
   by_contra ne
   exact disjoint_left.mp (sep ne).1 (mem k) (eq ▸ mem l)
 have reflColour:colour (a j) (f j)=c j:=by rw [fst,base]
 have auxColour (k:Fin t):colour (a (j.succAbove k)) (f (j.succAbove k))=(L k).shade:=by
   rw [snd,shade]
 have split (i:Fin (t+1)):i=j ∨ ∃ k,i=j.succAbove k:=by
   by_cases h:i=j
   · exact Or.inl h
   · obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq h
     exact Or.inr ⟨k,hk.symm⟩
 have fi:Function.Injective f:=by
   intro p q eq
   rcases split p with rfl|⟨k,rfl⟩ <;> rcases split q with rfl|⟨l,rfl⟩
   · rfl
   · exact ((different l) (fst.symm.trans (eq.trans (snd l)))).elim
   · exact ((different k) (fst.symm.trans (eq.symm.trans (snd k)))).elim
   · exact congrArg _ (ti ((snd k).symm.trans (eq.trans (snd l))))
 refine ⟨⟨f,fi⟩,?_,?_,?_⟩
 · intro p
   change f p∈_
   rcases split p with rfl|⟨k,rfl⟩
   · rw [fst]
     exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
   · rw [snd]
     exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,mem k⟩)
 · intro p q
   change colour (a p) (f p)=colour (a q) (f q)→_
   rcases split p with rfl|⟨k,rfl⟩ <;> rcases split q with rfl|⟨l,rfl⟩
   · exact fun _ => rfl
   · rw [reflColour,auxColour]; exact fun h => ((clean _ l).2 h).elim
   · rw [reflColour,auxColour]; exact fun h => ((clean _ k).2 h.symm).elim
   · rw [auxColour,auxColour]
     intro eq
     by_cases h:k=l
     · exact congrArg _ h
     · exact ((sep h).2 eq).elim
 · ext u
   change u∈univ.image (fun i => colour (a i) (f i)) ↔ _
   simp only [mem_image,mem_univ,true_and,mem_insert]
   constructor
   · rintro ⟨i,rfl⟩
     rcases split i with rfl|⟨k,rfl⟩
     · exact Or.inl reflColour
     · exact Or.inr ⟨k,(auxColour k).symm⟩
   · rintro (rfl|⟨k,rfl⟩)
     · exact ⟨j,reflColour⟩
     · exact ⟨_,auxColour k⟩
theorem finite_switcher {V K:Type*} [DecidableEq V] [DecidableEq K] {t b:ℕ}
   (colour:V→V→K) (c:Fin (t+1) ↪ K) (X Z pool avoid:Finset V) (D banC:Finset K)
   (edges:Fin (t+1)→Finset (V × V))
   (valid:∀ i,∀ e∈edges i,e.1∈X∧e.2∈Z∧e.1 ≠ e.2∧colour e.1 e.2=c i)
   (load:∀ i w,((edges i).filter (fun e => e.1=w ∨ e.2=w)).card≤ b)
   (replete:∀ i:Fin (t+1),(avoid.card+2*i.val)*b < (edges i).card)
   (common:V→V→Finset K)
   (witness:∀ x∈X,∀ y∈X,x ≠ y→∀ d∈common x y,
     d∈D∧(∃ z∈pool,colour x z=d)∧(∃ z∈pool,colour y z=d))
   (room:∀ x∈X,∀ y∈X,x ≠ y →
     banC.card+(t+1)+t+2*(avoid.card+2*(t+1)+2*t) < (common x y).card) :
   ∃ (x:Fin (t+1) ↪ V) (T:Finset V) (aux:Finset K),
     (∀ i,x i∈X \ avoid∧x i ∉ T)∧T ⊆ (pool ∪ Z) \ avoid ∧
     T.card≤ (t+1)+2*t∧aux.card=t∧aux ⊆ D \ banC ∧
     (∀ i,c i ∉ aux)∧∀ j,∃ f:Fin (t+1) ↪ V,
       (∀ i,f i∈T)∧Function.Injective (fun i => colour (x i) (f i)) ∧
       univ.image (fun i => colour (x i) (f i))=insert (c j) aux:=by
 classical
 obtain ⟨g,hg,apart⟩:=choose_bases edges avoid load replete
 let a (i:Fin (t+1)):=(g i).1
 let y (i:Fin (t+1)):=(g i).2
 let foot (i:Fin (t+1)):Finset V:={a i,y i}
 let B:=avoid ∪ univ.biUnion foot
 let F:=banC ∪ univ.image c
 have ax i:=(valid i _ (hg i).1).1
 have yz i:=(valid i _ (hg i).1).2.1
 have af (i):a i∈foot i:=by simp [foot]
 have yf (i):y i∈foot i:=by simp [foot]
 have ai:Function.Injective a:=by
   intro i j h
   by_contra ne
   exact disjoint_left.mp (apart ne) (af i) (h ▸ af j)
 have a_ne_y (i j):a i ≠ y j:=by
   by_cases h:i=j
   · subst j; exact (valid i _ (hg i).1).2.2.1
   · exact fun e => disjoint_left.mp (apart h) (af i) (e ▸ yf j)
 have base_in {i z} (h:z∈foot i):z∈B :=
   mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
 have bs:B.card≤ avoid.card+(t+1)*2:=by
   apply (card_union_le _ _).trans
   exact Nat.add_le_add_left (footprint_bound id foot (fun i => (card_insert_le _ _).trans (by simp))) _
 have fs:F.card≤ banC.card+(t+1) :=
   (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
 have ne (i:Fin t):a i.castSucc ≠ a i.succ:=by
   intro h
   have e:=congrArg Fin.val (ai h)
   change i.val=i.val+1 at e
   omega
 obtain ⟨L,ok,sep⟩:=choose_links colour a pool B F (fun i => common (a i.castSucc) (a i.succ))
   (fun i d hd => (witness _ (ax _) _ (ax _) (ne i) d hd).2) (by
     intro i
     have hi:=i.isLt
     have bound:=room (a i.castSucc) (ax _) (a i.succ) (ax _) (ne i)
     omega)
 have fresh (i) {z} (h:z∈B):z ∉ (L i).vertices :=
   fun hz => disjoint_left.mp (ok i).2.2.2.1 hz h
 have cold (j i):c j ≠ (L i).shade:=fun h =>
   (ok i).2.1 (mem_union_right _ (h ▸ mem_image_of_mem c (mem_univ j)))
 let T:=univ.image y ∪ univ.biUnion (fun i => (L i).vertices)
 let aux:=univ.image (fun i => (L i).shade)
 refine ⟨⟨a,ai⟩,T,aux,?_,?_,?_,?_,?_,?_,?_⟩
 · intro i
   refine ⟨mem_sdiff.mpr ⟨ax _,(hg i).2.1⟩,?_⟩
   intro hm
   rcases mem_union.mp hm with hy | hl
   · obtain ⟨j,_,e⟩:=mem_image.mp hy
     exact a_ne_y i j e.symm
   · obtain ⟨j,_,hz⟩:=mem_biUnion.mp hl
     exact fresh j (base_in (af i)) hz
 · intro z hz
   rcases mem_union.mp hz with hy | hl
   · obtain ⟨j,_,rfl⟩:=mem_image.mp hy
     exact mem_sdiff.mpr ⟨mem_union_right _ (yz j),(hg j).2.2⟩
   · obtain ⟨i,_,hi⟩:=mem_biUnion.mp hl
     exact mem_sdiff.mpr ⟨mem_union_left _ ((ok i).2.2.1 hi),
       fun h => fresh i (mem_union_left _ h) hi⟩
 · have hy:(univ.image y).card≤ t+1:=card_image_le.trans (by simp)
   have hl:=footprint_bound L Link.vertices (b:=2) (fun i => (card_insert_le _ _).trans (by simp))
   exact (card_union_le _ _).trans (by omega)
 · have inj:Function.Injective (fun i => (L i).shade):=by
     intro i j h
     by_contra ne
     exact (sep ne).2 h
   simp [aux,card_image_of_injective _ inj]
 · intro d hd
   obtain ⟨i,_,rfl⟩:=mem_image.mp hd
   exact mem_sdiff.mpr ⟨(witness _ (ax _) _ (ax _) (ne i) _ (ok i).1).1,
     fun h => (ok i).2.1 (mem_union_left _ h)⟩
 · intro j h
   obtain ⟨i,_,hi⟩:=mem_image.mp h
   exact cold j i hi.symm
 · exact assemble colour a y c L (fun i => (valid i _ (hg i).1).2.2.2)
     (fun i => (ok i).2.2.2.2) (fun j i => ⟨fresh i (base_in (yf j)),cold j i⟩) sep
end KzSwitcher
end
section
namespace KzReservoir
open Finset
private theorem packing {I:Type*} [DecidableEq I] (s:Finset I) (R:I→I→Prop)
   [DecidableRel R] (self:∀ i,R i i) (sym:∀ i j,R i j→R j i) (b:ℕ)
   (load:∀ i∈s,(s.filter (R i)).card≤ b) :
   ∃ u ⊆ s,s.card≤ b*u.card∧∀ i∈u,∀ j∈u,i ≠ j→¬ R i j:=by
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   by_cases hs:s.Nonempty
   · obtain ⟨i,hi⟩:=hs
     let B:=s.filter (R i)
     let D:=s \ B
     have ib:i∈B:=mem_filter.mpr ⟨hi,self i⟩
     have idn:i ∉ D:=fun h => (mem_sdiff.mp h).2 ib
     have ds:D ⊂ s:=Finset.ssubset_iff_subset_ne.mpr
       ⟨sdiff_subset,fun h => idn (h ▸ hi)⟩
     obtain ⟨u,ud,hu,p⟩:=ih D ds (fun j hj => (card_le_card
       (filter_subset_filter _ sdiff_subset)).trans (load j (sdiff_subset hj)))
     have iu:i ∉ u:=fun h => idn (ud h)
     have fresh {j} (hj:j∈u):¬ R i j:=fun h =>
       (mem_sdiff.mp (ud hj)).2 (mem_filter.mpr ⟨sdiff_subset (ud hj),h⟩)
     refine ⟨insert i u,insert_subset hi (ud.trans sdiff_subset),?_,?_⟩
     · rw [card_insert_of_notMem iu,Nat.mul_add,Nat.mul_one]
       have he:=card_sdiff_add_card_eq_card (filter_subset (R i) s)
       change D.card+B.card=s.card at he
       have hb:=load i hi
       change B.card≤ b at hb
       omega
     · intro j hj k hk ne
       by_cases ej:j=i
       · subst j
         exact fresh ((mem_insert.mp hk).resolve_left (Ne.symm ne))
       · have ju:=(mem_insert.mp hj).resolve_left ej
         rcases mem_insert.mp hk with ek|ku
         · subst k; exact fun h => fresh ju (sym _ _ h)
         · exact p _ ju _ ku ne
   · simp_all
theorem disjoint_witnesses {K V:Type*} [DecidableEq K] [DecidableEq V]
   (s:Finset K) (left right:K→V) (hl:Set.InjOn left s) (hr:Set.InjOn right s) :
   ∃ u ⊆ s,s.card≤ 3*u.card∧∀ i∈u,∀ j∈u,i ≠ j →
     Disjoint ({left i,right i}:Finset V) {left j,right j}:=by
 classical
 let R (i j:K):=i=j ∨ left i=right j ∨ right i=left j
 have fibre (f:K→V) (hf:Set.InjOn f s) (w:V) :
     (s.filter (fun j => f j=w)).card≤ 1:=by
   apply card_le_one.mpr
   intro a ha b hb
   obtain ⟨as,ae⟩:=mem_filter.mp ha
   obtain ⟨bs,be⟩:=mem_filter.mp hb
   exact hf as bs (ae.trans be.symm)
 obtain ⟨u,us,hu,sep⟩:=packing s R (fun i => Or.inl rfl) (by
   rintro i j (h|h|h)
   exacts [Or.inl h.symm,Or.inr (Or.inr h.symm),Or.inr (Or.inl h.symm)]) 3 (by
     intro i _
     let A:=s.filter (fun j => right j=left i)
     let B:=s.filter (fun j => left j=right i)
     have cover:s.filter (R i) ⊆ insert i (A ∪ B):=by
       intro j hj
       obtain ⟨hs,h⟩:=mem_filter.mp hj
       rcases h with h|h|h
       · exact mem_insert.mpr (Or.inl h.symm)
       · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hs,h.symm⟩))
       · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hs,h.symm⟩))
     have ha:A.card≤ 1:=fibre _ hr _
     have hb:B.card≤ 1:=fibre _ hl _
     have h1:=card_insert_le i (A ∪ B)
     have h2:=card_union_le A B
     have h3:=card_le_card cover
     omega)
 refine ⟨u,us,hu,?_⟩
 intro i hi j hj ne
 have h:=sep i hi j hj ne
 apply disjoint_left.mpr
 intro w hwi hwj
 simp only [mem_insert,mem_singleton] at hwi hwj
 rcases hwi with hwi|hwi <;> rcases hwj with hwj|hwj
 · exact ne (hl (us hi) (us hj) (hwi.symm.trans hwj))
 · exact h (Or.inr (Or.inl (hwi.symm.trans hwj)))
 · exact h (Or.inr (Or.inr (hwi.symm.trans hwj)))
 · exact ne (hr (us hi) (us hj) (hwi.symm.trans hwj))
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
noncomputable def commonColours {K V:Type*} [DecidableEq K] [DecidableEq V] (s:Finset K) (colour:V→V→K)
   (sample:Finset (K ⊕ V)) (x y:V):Finset K:=by
 classical
 exact s.filter (fun d => Sum.inl d∈sample ∧
   (∃ v,Sum.inr v∈sample∧v ≠ x∧colour x v=d) ∧
   (∃ v,Sum.inr v∈sample∧v ≠ y∧colour y v=d))
theorem mem_commonColours {K V:Type*} [DecidableEq K] [DecidableEq V] (s:Finset K)
   (colour:V→V→K) (sample:Finset (K ⊕ V)) (x y:V) (d:K) :
   d∈commonColours s colour sample x y ↔ d∈s∧Sum.inl d∈sample ∧
     (∃ v,Sum.inr v∈sample∧v ≠ x∧colour x v=d) ∧
     (∃ v,Sum.inr v∈sample∧v ≠ y∧colour y v=d):=by
 classical
 exact mem_filter
theorem common_pair_tail {Ω K V:Type*} [DecidableEq K] [DecidableEq V]
   (space:Finset Ω) (mass:Ω→ℝ) (coins:Ω→Finset (K ⊕ V)) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (s:Finset K) (colour:V→V→K) (x y:V)
   (incident:∀ z∈({x,y}:Finset V),∀ d∈s,∃ v,v ≠ z∧colour z v=d) (k:ℕ) :
   (∑ w∈space,if (commonColours s colour (coins w) x y).card≤ k then mass w else 0) ≤
     2^k*(1-p^3/2)^(s.card/3):=by
 classical
 have pick (z:V) (hz:z∈({x,y}:Finset V)):∃ f:K→V,
     ∀ d∈s,f d ≠ z∧colour z (f d)=d:=by
   exact ⟨fun d => if h:d∈s then (incident z hz d h).choose else z,by
     intro d hd
     simpa [hd] using (incident z hz d hd).choose_spec⟩
 obtain ⟨l,hl⟩:=pick x (by simp)
 obtain ⟨r,hr⟩:=pick y (by simp)
 obtain ⟨u,us,sz,apart⟩:=disjoint_witnesses s l r
   (fun a ha b hb e => (hl a ha).2.symm.trans ((congrArg (colour x) e).trans (hl b hb).2))
   (fun a ha b hb e => (hr a ha).2.symm.trans ((congrArg (colour y) e).trans (hr b hb).2))
 let B (d:K):Finset (K ⊕ V):={Sum.inl d,Sum.inr (l d),Sum.inr (r d)}
 have dis:(u:Set K).PairwiseDisjoint B:=by
   intro i hi j hj ne
   apply disjoint_left.mpr
   intro z h1 h2
   cases z with
   | inl d => simp [B] at h1 h2; exact ne (h1.symm.trans h2)
   | inr v =>
     have h:=apart i hi j hj ne
     have v1:v∈({l i,r i}:Finset V):=by simpa [B] using h1
     exact disjoint_left.mp h v1 (by simpa [B] using h2)
 have small (i) (_hi:i∈u):(B i).card≤ 3:=by
   apply (card_insert_le _ _).trans
   have h:=card_insert_le (Sum.inr (l i):K ⊕ V) {Sum.inr (r i)}
   simp only [card_singleton] at h
   omega
 have sub (w:Ω):u.filter (fun i => B i ⊆ coins w) ⊆ commonColours s colour (coins w) x y:=by
   intro i hi
   obtain ⟨iu,hB⟩:=mem_filter.mp hi
   exact mem_filter.mpr ⟨us iu,hB (by simp [B]),⟨l i,hB (by simp [B]),hl _ (us iu)⟩,
     ⟨r i,hB (by simp [B]),hr _ (us iu)⟩⟩
 calc
   _≤ ∑ w∈space,if (u.filter (fun i => B i ⊆ coins w)).card≤ k then mass w else 0:=by
     apply sum_le_sum
     intro w hw
     by_cases h:(commonColours s colour (coins w) x y).card≤ k
     · rw [if_pos h,if_pos ((card_le_card (sub w)).trans h)]
     · rw [if_neg h]; split <;> simp [hm _ hw]
   _≤ _:=(block_tail space mass coins p hm hp hp' iid u B dis small k).trans (by
     apply mul_le_mul_of_nonneg_left _ (by positivity)
     have lo:=pow_nonneg hp 3
     have up:=pow_le_one₀ hp hp' (n:=3)
     apply pow_le_pow_of_le_one (by linarith) (by linarith)
     omega)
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
theorem all_pairs_tail {Ω K V:Type*} [DecidableEq K] [DecidableEq V]
   (space:Finset Ω) (mass:Ω→ℝ) (coins:Ω→Finset (K ⊕ V)) (p:ℝ)
   (hm:∀ w∈space,0≤ mass w) (hp:0≤ p) (hp':p≤ 1)
   (iid:Cylinders space mass coins p) (s:Finset K) (colour:V→V→K)
   (pairs:Finset (V × V))
   (incident:∀ e∈pairs,∀ z∈({e.1,e.2}:Finset V),∀ d∈s,∃ v,v ≠ z∧colour z v=d)
   (k:ℕ) :
   (∑ w∈space,if ∃ e∈pairs,(commonColours s colour (coins w) e.1 e.2).card≤ k
     then mass w else 0)≤ pairs.card*(2^k*(1-p^3/2)^(s.card/3)) :=
 union_bound space mass hm pairs _ _ (fun e he =>
   common_pair_tail space mass coins p hm hp hp' iid s colour _ _ (incident e he) k)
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
theorem exp_rate {p:ℝ} (hp:0≤ p) (hp':p≤ 1) (k n:ℕ) (hk:(k:ℝ)≤ p^3*n/12) :
   (2:ℝ)^k*(1-p^3/2)^(n/3)≤ Real.exp (1-p^3*n/12):=by
 have p0:=pow_nonneg hp 3
 have p1:=pow_le_one₀ hp hp' (n:=3)
 have two:(2:ℝ)≤ Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
 have mlo:0≤ 1-p^3/2:=by linarith
 have one:1-p^3/2≤ Real.exp (-(p^3/2)):=by linarith [Real.add_one_le_exp (-(p^3/2))]
 have div:n≤ 3*(n/3)+2:=by omega
 have div':(n:ℝ)≤ 3*(↑(n/3):ℝ)+2:=by exact_mod_cast div
 calc
   _≤ (Real.exp 1)^k*(Real.exp (-(p^3/2)))^(n/3) :=
     mul_le_mul (pow_le_pow_left₀ (by norm_num) two _) (pow_le_pow_left₀ mlo one _)
       (pow_nonneg mlo _) (by positivity)
   _=Real.exp ((k:ℝ)+(↑(n/3):ℝ)*(-(p^3/2))):=by
     rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
   _≤ _:=by
     apply Real.exp_le_exp.mpr
     nlinarith [mul_le_mul_of_nonneg_left div' p0]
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
def Supports (colour:V→V→K) (sample:Finset (K ⊕ V)) (h vMax cMax:ℕ):Prop :=
 let D:=(univ:Finset K).filter (fun d => Sum.inl d∈sample)
 let pool:=(univ:Finset V).filter (fun v => Sum.inr v∈sample)
 ∀ t≤ h,∀ (c:Fin (t+1) ↪ K) (X Z avoid:Finset V) (banC:Finset K),
   avoid.card≤ vMax→banC.card≤ cMax →
   (∀ i,(avoid.card+2*t)*4 < (edges colour X Z (c i)).card) →
   ∃ (x:Fin (t+1) ↪ V) (T:Finset V) (aux:Finset K),
     (∀ i,x i∈X \ avoid∧x i ∉ T)∧T ⊆ (pool ∪ Z) \ avoid ∧
     T.card≤ (t+1)+2*t∧aux.card=t∧aux ⊆ D \ banC ∧
     (∀ i,c i ∉ aux)∧∀ j,∃ f:Fin (t+1) ↪ V,
       (∀ i,f i∈T)∧Function.Injective (fun i => colour (x i) (f i)) ∧
       univ.image (fun i => colour (x i) (f i))=insert (c j) aux
theorem supports_of_common (colour:V→V→K) (sym:∀ u v,colour u v=colour v u)
   (two:∀ u d,(neighbours colour u d).card=2) (sample:Finset (K ⊕ V)) (h vMax cMax:ℕ)
   (good:∀ x y,x ≠ y→cMax+2*vMax+10*h+5 <
     (commonColours univ colour sample x y).card):Supports colour sample h vMax cMax:=by
 intro t ht c X Z avoid banC hv hc replete
 apply KzSwitcher.finite_switcher colour c X Z _ avoid _ banC (fun i => edges colour X Z (c i))
   (common:=commonColours univ colour sample)
 · intro i e he
   obtain ⟨xz,ne,co⟩:=mem_filter.mp he
   exact ⟨(mem_product.mp xz).1,(mem_product.mp xz).2,ne,co⟩
 · exact fun i w => edge_load colour sym two X Z (c i) w
 · intro i
   have hi:=i.isLt
   exact lt_of_le_of_lt (by omega) (replete i)
 · intro x _ y _ _ d hd
   rw [mem_commonColours] at hd
   obtain ⟨_,dc,⟨v,vp,_,vc⟩,⟨w,wp,_,wc⟩⟩:=hd
   exact ⟨mem_filter.mpr ⟨mem_univ _,dc⟩,⟨v,mem_filter.mpr ⟨mem_univ _,vp⟩,vc⟩,
     ⟨w,mem_filter.mpr ⟨mem_univ _,wp⟩,wc⟩⟩
 · intro x _ y _ ne
   have bound:=good x y ne
   omega
noncomputable def failure (colour:V→V→K) (p:ℝ) (h vMax cMax:ℕ):ℝ:=by
 classical
 exact ∑ w:(K ⊕ V)→Bool,if ¬ Supports colour (bitSet w) h vMax cMax then bitMass p w else 0
theorem failure_bound (colour:V→V→K) (sym:∀ u v,colour u v=colour v u)
   (two:∀ u d,(neighbours colour u d).card=2) {p:ℝ} (hp:0≤ p) (hp':p≤ 1)
   (h vMax cMax:ℕ) :
   failure colour p h vMax cMax≤ (Fintype.card V:ℝ)^2 *
     (2^(cMax+2*vMax+10*h+5)*(1-p^3/2)^(Fintype.card K/3)):=by
 classical
 let k:=cMax+2*vMax+10*h+5
 let pairs:=(univ:Finset (V × V))
 let bad (w:(K ⊕ V)→Bool):=∃ e∈pairs,(commonColours univ colour (bitSet w) e.1 e.2).card≤ k
 have incl (w) (hn:¬ Supports colour (bitSet w) h vMax cMax):bad w:=by
   by_contra hn'
   apply hn
   apply supports_of_common colour sym two
   intro x y _
   exact Nat.lt_of_not_ge (fun le => hn' ⟨(x,y),mem_univ _,le⟩)
 have domination:failure colour p h vMax cMax ≤
     ∑ w:(K ⊕ V)→Bool,if bad w then bitMass p w else 0:=by
   apply sum_le_sum
   intro w _
   by_cases hn:¬ Supports colour (bitSet w) h vMax cMax
   · rw [if_pos hn,if_pos (incl _ hn)]
   · rw [if_neg hn]; split <;> simp [bitMass_nonneg hp hp']
 have incident (e:V × V) (_:e∈pairs) (z:V) (_:z∈({e.1,e.2}:Finset V))
     (d:K) (_:d∈(univ:Finset K)):∃ v,v ≠ z∧colour z v=d:=by
   obtain ⟨v,hv⟩:=card_pos.mp (show 0 < (neighbours colour z d).card by rw [two]; decide)
   exact ⟨v,(mem_filter.mp hv).2⟩
 apply domination.trans
 simpa [pairs,k,bad,pow_two] using all_pairs_tail univ (bitMass p) bitSet p
   (fun w _ => bitMass_nonneg hp hp' w) hp hp' (bit_cylinders p) univ colour pairs incident k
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
namespace KzPalette
open Finset KzRobustGraph KzTemplate
theorem assign {K:Type*} [DecidableEq K] {h k:ℕ} (hh:0 < h) (D C:Finset K)
   (dis:Disjoint D C) (ds:D.card+k=3*h) (ks:k≤ C.card) (cs:C.card≤ h) :
   ∃ req:Fin (3*h)→Finset K,
     (∀ i,(req i).Nonempty∧req i ⊆ D ∪ C∧(req i).card≤ 100) ∧
     ∀ F ⊆ C,F.card=k→∃ sel:Fin (3*h) ↪ K,(∀ i,sel i∈req i)∧univ.image sel=D ∪ F:=by
 classical
 obtain ⟨Y,yD,ys⟩:=exists_subset_card_eq (show 2*h≤ D.card by omega)
 let reserved:=D ∪ C
 let W:=reserved \ Y
 have yr:Y ⊆ reserved:=yD.trans subset_union_left
 have wsize:W.card≤ 2*h:=by
   have h1:=card_sdiff_add_card_eq_card yr
   have h2:reserved.card=D.card+C.card:=card_union_of_disjoint dis
   change W.card+Y.card=reserved.card at h1
   omega
 let base:Y ≃ Base h:=Fintype.equivOfCardEq (by simp [Base,ys])
 obtain ⟨flex⟩:Nonempty (W ↪ Base h):=Function.Embedding.nonempty_of_card_le (by simpa [Base] using wsize)
 let ix:Fin (3*h) ≃ Left h:=(Fintype.equivFinOfCardEq (by simp [Left])).symm
 let label (d:K):Right h:=if hy:d∈Y then (false,base ⟨d,hy⟩) else
   if hw:d∈W then (true,flex ⟨d,hw⟩) else (false,(0,⟨0,hh⟩))
 have wlab {d} (hd:d∈W):label d=(true,flex ⟨d,hd⟩):=by simp [label,(mem_sdiff.mp hd).2,hd]
 have ylab {d} (hd:d∈Y):label d=(false,base ⟨d,hd⟩):=by simp [label,hd]
 have linj:Set.InjOn label reserved:=by
   intro a ha b hb eq
   by_cases ay:a∈Y <;> by_cases by':b∈Y
   · rw [ylab ay,ylab by'] at eq; exact congrArg Subtype.val (base.injective (congrArg Prod.snd eq))
   · rw [ylab ay,wlab (mem_sdiff.mpr ⟨hb,by'⟩)] at eq; cases eq
   · rw [wlab (mem_sdiff.mpr ⟨ha,ay⟩),ylab by'] at eq; cases eq
   · rw [wlab (mem_sdiff.mpr ⟨ha,ay⟩),wlab (mem_sdiff.mpr ⟨hb,by'⟩)] at eq
     exact congrArg Subtype.val (flex.injective (congrArg Prod.snd eq))
 obtain ⟨E,degs,_,robust⟩:=exists_robust_graph h hh
 let req (i:Fin (3*h)):=reserved.filter (fun d => E (ix i) (label d))
 have size (i):(req i).card≤ 100:=by
   have cover:(req i).image label ⊆ nbr E {ix i} univ:=by
     intro v hv; obtain ⟨d,hd,rfl⟩:=mem_image.mp hv
     exact mem_nbr.mpr ⟨mem_univ _,ix i,mem_singleton_self _,(mem_filter.mp hd).2⟩
   rw [← card_image_of_injOn (linj.mono (show ↑(req i) ⊆ (reserved:Set K) from filter_subset _ _))]
   exact (card_le_card cover).trans (degs _)
 have route (F:Finset K) (fc:F ⊆ C) (fs:F.card=k) :
     ∃ sel:Fin (3*h) ↪ K,(∀ i,sel i∈req i)∧univ.image sel=D ∪ F:=by
   let pal:=D ∪ F
   have pr:pal ⊆ reserved:=union_subset_union_right fc
   have yp:Y ⊆ pal:=yD.trans subset_union_left
   let W':=pal \ Y
   have wsub:W' ⊆ W:=fun _ hm => mem_sdiff.mpr ⟨pr (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
   have ws:W'.card=h:=by
     have u:=card_sdiff_add_card_eq_card yp
     have pc:pal.card=D.card+F.card:=card_union_of_disjoint (dis.mono_right fc)
     change W'.card+Y.card=pal.card at u
     omega
   let select:=W'.image label
   have right:select ⊆ univ.map (KzRobustGraph.target true):=by
     intro v hv; obtain ⟨d,hd,rfl⟩:=mem_image.mp hv
     rw [wlab (wsub hd)]
     exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
   have sc:select.card=h:=(card_image_of_injOn (linj.mono (show (W':Set K) ⊆ reserved from
     wsub.trans sdiff_subset))).trans ws
   have yall:Y.image label=univ.map (KzRobustGraph.target false):=by
     ext v
     constructor
     · intro hv; obtain ⟨d,hd,rfl⟩:=mem_image.mp hv
       rw [ylab hd]; exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
     · intro hv; obtain ⟨i,_,rfl⟩:=mem_map.mp hv
       let d:=base.symm i
       exact mem_image.mpr ⟨d.val,d.property,by rw [ylab d.property]; change (false,base (base.symm i))=(false,i); simp⟩
   have fill:pal.image label=univ.map (KzRobustGraph.target false) ∪ select:=by
     have e:Y ∪ W'=pal:=union_sdiff_of_subset yp
     rw [← yall,← image_union,e]
   obtain ⟨f,ef,full⟩:=robust select right sc
   have pick (i:Fin (3*h)):∃ d∈pal,label d=f (ix i):=by
     apply mem_image.mp
     rw [fill,← full]
     exact mem_image_of_mem _ (mem_univ _)
   choose c cp cv using pick
   have ci:Function.Injective c:=by
     intro i j eq
     exact ix.injective (f.injective ((cv i).symm.trans ((congrArg label eq).trans (cv j))))
   refine ⟨⟨c,ci⟩,fun i => mem_filter.mpr ⟨pr (cp i),cv i ▸ ef (ix i)⟩,?_⟩
   apply eq_of_subset_of_card_le
   · intro d hd; obtain ⟨i,_,rfl⟩:=mem_image.mp hd; exact cp i
   · change (D ∪ F).card≤ (univ.image c).card
     rw [card_union_of_disjoint (dis.mono_right fc),fs,card_image_of_injective _ ci]
     simp [ds]
 obtain ⟨F,hf,fs⟩:=exists_subset_card_eq ks
 obtain ⟨sel,mm,_⟩:=route F hf fs
 exact ⟨req,fun i => ⟨⟨_,mm i⟩,filter_subset _ _,size i⟩,route⟩
end KzPalette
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
   (ok:∀ i,Set.InjOn f (M i)∧(M i).image f ⊆ D i)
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
private theorem by_index {I:Type*} [Fintype I] (colour:V→V→K) (x f:I→V)
   (hx:Function.Injective x) (hf:Function.Injective f) (T:Finset V) (mem:∀ i,f i∈T)
   (hc:Function.Injective (fun i => colour (x i) (f i))) :
   Covers colour (univ.image (fun i => (x i,f i))) (univ.image x) T
     (univ.image (fun i => colour (x i) (f i))):=by
 refine ⟨by simp [image_image,Function.comp_def],?_,by simp [image_image,Function.comp_def],?_,?_,?_⟩
 · intro v hv
   obtain ⟨i,_,rfl⟩:=mem_image.mp (by simpa [image_image,Function.comp_def] using hv:v∈univ.image f)
   exact mem i
 all_goals
   intro a ha b hb eq
   obtain ⟨i,_,rfl⟩:=mem_image.mp ha
   obtain ⟨j,_,rfl⟩:=mem_image.mp hb
   first | rw [hx eq] | rw [hf eq] | rw [hc eq]
structure Gadget (V K:Type*) where
 S:Finset V
 T:Finset V
 aux:Finset K
def Gadget.vertices (g:Gadget V K):Finset V:=g.S ∪ g.T
def Gadget.works (g:Gadget V K) (colour:V→V→K) (request:Finset K):Prop :=
 ∀ d∈request,∃ M,Covers colour M g.S g.T (insert d g.aux)
theorem one_gadget [Fintype V] [Fintype K] (colour:V→V→K) (pool:Finset (K ⊕ V))
   (h vMax cMax:ℕ) (supports:Supports colour pool h vMax cMax)
   (X Z banV:Finset V) (banC request:Finset K) (nonempty:request.Nonempty)
   (size:request.card≤ h+1) (hv:banV.card≤ vMax) (hc:banC.card≤ cMax)
   (replete:∀ d∈request,(banV.card+2*h)*4 < (edges colour X Z d).card) :
   ∃ g:Gadget V K,g.works colour request∧g.S.card=request.card∧g.aux.card+1=request.card ∧
     g.vertices.card≤ 4*(h+1)∧g.S ⊆ X ∧
     g.T ⊆ (univ.filter (fun v => Sum.inr v∈pool)) ∪ Z∧Disjoint g.S g.T ∧
     Disjoint g.vertices banV∧g.aux ⊆ (univ.filter (fun d => Sum.inl d∈pool))∧Disjoint g.aux banC:=by
 classical
 let t:=request.card-1
 have size':t+1=request.card:=by have:=card_pos.mpr nonempty; dsimp [t]; omega
 let e:Fin (t+1) ≃ request:=(Fintype.equivFinOfCardEq (by simp [size'])).symm
 let c:Fin (t+1) ↪ K:=e.toEmbedding.trans (Function.Embedding.subtype _)
 have cm i:c i∈request:=(e i).property
 have ht:t≤ h:=by omega
 obtain ⟨x,T,D,source,target,small,dsize,dsub,_,matchings⟩ :=
   supports t ht c X Z banV banC hv hc (fun i => lt_of_le_of_lt (by omega) (replete _ (cm i)))
 let S:=univ.image x
 let g:Gadget V K:=⟨S,T,D⟩
 have scard:S.card=t+1:=by simp [S,card_image_of_injective _ x.injective]
 have sx (v) (hv:v∈S):v∈X \ banV∧v ∉ T:=by
   obtain ⟨i,_,rfl⟩:=mem_image.mp hv
   exact source i
 refine ⟨g,?_,scard.trans size',by dsimp [g]; omega,?_,fun v h => (mem_sdiff.mp (sx v h).1).1,
   fun v h => (mem_sdiff.mp (target h)).1,disjoint_left.mpr (fun _ hv => (sx _ hv).2),?_,
   fun v h => (mem_sdiff.mp (dsub h)).1,disjoint_left.mpr (fun _ hd => (mem_sdiff.mp (dsub hd)).2)⟩
 · intro d hd
   let i:=e.symm ⟨d,hd⟩
   have ci:c i=d:=congrArg Subtype.val (e.apply_symm_apply ⟨d,hd⟩)
   obtain ⟨f,hf,inj,im⟩:=matchings i
   refine ⟨univ.image (fun j => (x j,f j)),?_⟩
   have result:=by_index colour x f x.injective f.injective T hf inj
   rw [im,ci] at result
   exact result
 · exact (card_union_le S T).trans (by omega)
 · apply disjoint_left.mpr
   intro v h
   rcases mem_union.mp h with s|t
   exacts [(mem_sdiff.mp (sx _ s).1).2,(mem_sdiff.mp (target t)).2]
structure LocalData [Fintype V] [Fintype K] (colour:V→V→K) (pool:Finset (K ⊕ V))
   (X Z:Finset V) (reserved request:Finset K) (g:Gadget V K):Prop where
 works:g.works colour request
 source_size:g.S.card=request.card
 aux_size:g.aux.card+1=request.card
 sx:g.S ⊆ X
 target:g.T ⊆ univ.filter (fun v => Sum.inr v∈pool) ∪ Z
 separate:Disjoint g.S g.T
 aux:g.aux ⊆ univ.filter (fun d => Sum.inl d∈pool)
 fresh:Disjoint g.aux reserved
theorem pack_gadgets [Fintype V] [Fintype K] (colour:V→V→K) (pool:Finset (K ⊕ V))
   (h vMax cMax m:ℕ) (supports:Supports colour pool h vMax cMax)
   (X Z:Finset V) (reserved:Finset K) (req:Fin m→Finset K)
   (nonempty:∀ i,(req i).Nonempty) (size:∀ i,(req i).card≤ h+1)
   (vRoom:m*(4*(h+1))≤ vMax) (cRoom:reserved.card+m*h≤ cMax)
   (replete:∀ i,∀ d∈req i,(vMax+2*h)*4 < (edges colour X Z d).card) :
   ∃ G:Fin m→Gadget V K,
     (∀ i,LocalData colour pool X Z reserved (req i) (G i)∧(G i).vertices.card≤ 4*(h+1)) ∧
     Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices∧Disjoint (G i).aux (G j).aux):=by
 obtain ⟨G,ok,apart⟩:=KzSwitcher.pack Gadget.vertices Gadget.aux (4*(h+1)) h m
   (fun i g => LocalData colour pool X Z reserved (req i) g) (by
     intro i Vdone Cdone hv hc
     have vi:=(hv.trans (Nat.mul_le_mul_right _ i.isLt.le)).trans vRoom
     have ci:=hc.trans (Nat.mul_le_mul_right _ i.isLt.le)
     have cs:=card_union_le reserved Cdone
     obtain ⟨g,w,ss,as,vs,sx,tz,st,vd,aux,cd⟩ :=
       one_gadget colour pool h vMax cMax supports X Z Vdone (reserved ∪ Cdone) (req i)
         (nonempty i) (size i) vi (by omega) (fun d hd => lt_of_le_of_lt (by omega) (replete i d hd))
     exact ⟨g,⟨w,ss,as,sx,tz,st,aux,cd.mono_right subset_union_left⟩,vs,by have:=size i; omega,
       vd,cd.mono_right subset_union_right⟩)
 exact ⟨G,fun i => ⟨(ok i).1,(ok i).2.1⟩,apart⟩
theorem greedy [Fintype V] [Fintype K] (colour:V→V→K)
   (sym:∀ u v,colour u v=colour v u) (two:∀ u d,(neighbours colour u d).card=2)
   (X Z avoid:Finset V) (R:Finset K)
   (replete:∀ d∈R,(avoid.card+2*R.card)*4 < (edges colour X Z d).card) :
   ∃ (S T:Finset V) (M:Finset (V × V)),Covers colour M S T R∧S.card=R.card ∧
     S ⊆ X∧T ⊆ Z∧Disjoint S T∧Disjoint (S ∪ T) avoid:=by
 classical
 let e:Fin R.card ≃ R:=(Fintype.equivFinOfCardEq (by simp)).symm
 let c (i:Fin R.card):K:=e i
 obtain ⟨g,ok,apart⟩:=KzSwitcher.choose_bases (fun i => edges colour X Z (c i)) avoid
   (fun i w => edge_load colour sym two X Z (c i) w)
   (fun i => lt_of_le_of_lt (by have:=i.isLt; omega) (replete (c i) (e i).property))
 let a i:=(g i).1
 let b i:=(g i).2
 have valid i:=mem_filter.mp (ok i).1
 have aa i:a i∈({(g i).1,(g i).2}:Finset V):=by simp [a]
 have bb i:b i∈({(g i).1,(g i).2}:Finset V):=by simp [b]
 have ai:Function.Injective a:=by
   intro i j eq; by_contra ne; exact disjoint_left.mp (apart ne) (aa i) (eq ▸ aa j)
 have bi:Function.Injective b:=by
   intro i j eq; by_contra ne; exact disjoint_left.mp (apart ne) (bb i) (eq ▸ bb j)
 have co:(fun i => colour (a i) (b i))=c:=funext (fun i => (valid i).2.2)
 have ci:Function.Injective c:=Subtype.val_injective.comp e.injective
 have pal:univ.image c=R:=by
   ext d
   constructor
   · intro hd; obtain ⟨i,_,rfl⟩:=mem_image.mp hd; exact (e i).property
   · intro hd; exact mem_image.mpr ⟨e.symm ⟨d,hd⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
 have match':=by_index colour a b ai bi (univ.image b) (fun i => mem_image_of_mem _ (mem_univ _))
   (co ▸ ci)
 rw [co,pal] at match'
 refine ⟨_,_,_,match',by simp [card_image_of_injective _ ai],?_,?_,?_,?_⟩
 · intro x hx; obtain ⟨i,_,rfl⟩:=mem_image.mp hx; exact (mem_product.mp (valid i).1).1
 · intro y hy; obtain ⟨i,_,rfl⟩:=mem_image.mp hy; exact (mem_product.mp (valid i).1).2
 · apply disjoint_left.mpr
   intro v hs ht
   obtain ⟨i,_,rfl⟩:=mem_image.mp hs
   obtain ⟨j,_,eq⟩:=mem_image.mp ht
   by_cases ij:i=j
   · subst j; exact (valid i).2.1 eq.symm
   · exact disjoint_left.mp (apart ij) (aa i) (eq ▸ bb j)
 · apply disjoint_left.mpr
   intro v hv
   rcases mem_union.mp hv with ha|hb
   · obtain ⟨i,_,rfl⟩:=mem_image.mp ha; exact (ok i).2.1
   · obtain ⟨i,_,rfl⟩:=mem_image.mp hb; exact (ok i).2.2
theorem distribute {I:Type*} [Fintype I] (colour:V→V→K)
   (G:I→Gadget V K) (req:I→Finset K) (reserved:Finset K)
   (within:∀ i,req i ⊆ reserved) (work:∀ i,(G i).works colour (req i))
   (clean:∀ i,Disjoint (G i).aux reserved)
   (apart:Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices∧Disjoint (G i).aux (G j).aux))
   (sel:I ↪ K) (choice:∀ i,sel i∈req i) :
   ∃ M,Covers colour M (univ.biUnion (fun i => (G i).S)) (univ.biUnion (fun i => (G i).T))
     ((univ.biUnion (fun i => (G i).aux)) ∪ univ.image sel):=by
 classical
 choose M ok using fun i => work i (sel i) (choice i)
 have dis:Pairwise (fun i j => Disjoint (insert (sel i) (G i).aux) (insert (sel j) (G j).aux)):=by
   intro i j ne
   apply disjoint_left.mpr
   intro d di dj
   rcases mem_insert.mp di with ei|ai <;> rcases mem_insert.mp dj with ej|aj
   · exact ne (sel.injective (ei.symm.trans ej))
   · exact disjoint_left.mp (clean j) aj (ei ▸ within i (choice i))
   · exact disjoint_left.mp (clean i) ai (ej ▸ within j (choice j))
   · exact disjoint_left.mp (apart ne).2 ai aj
 have g:=glue colour M _ _ _ ok (fun _ _ h => (apart h).1.mono subset_union_left subset_union_left)
   (fun _ _ h => (apart h).1.mono subset_union_right subset_union_right) dis
 have eq:univ.biUnion (fun i => insert (sel i) (G i).aux) =
     univ.biUnion (fun i => (G i).aux) ∪ univ.image sel:=by
   ext d
   simp only [mem_biUnion,mem_insert,mem_union,mem_image,mem_univ,true_and]
   grind
 rw [eq] at g
 exact ⟨_,g⟩
private theorem bool_disjoint {A:Type*} [DecidableEq A] (P Q:Finset A) (d:Disjoint P Q) :
     Pairwise (fun i j:Bool => Disjoint (if i then P else Q) (if j then P else Q)):=by
   intro i j ne; cases i <;> cases j <;> simp_all [disjoint_comm]
theorem glue_two (colour:V→V→K) {M₁ M₂:Finset (V × V)} {S₁ S₂ T₁ T₂:Finset V}
   {C₁ C₂:Finset K} (a:Covers colour M₁ S₁ T₁ C₁) (b:Covers colour M₂ S₂ T₂ C₂)
   (ds:Disjoint S₁ S₂) (dt:Disjoint T₁ T₂) (dc:Disjoint C₁ C₂) :
   Covers colour (M₁ ∪ M₂) (S₁ ∪ S₂) (T₁ ∪ T₂) (C₁ ∪ C₂):=by
 have all:=glue colour (fun i:Bool => if i then M₁ else M₂)
   (fun i:Bool => if i then S₁ else S₂) (fun i:Bool => if i then T₁ else T₂)
   (fun i:Bool => if i then C₁ else C₂) (by intro i; cases i <;> assumption)
   (bool_disjoint _ _ ds) (bool_disjoint _ _ dt) (bool_disjoint _ _ dc)
 simpa [Fintype.univ_bool] using all
theorem absorber [Fintype V] [Fintype K] (colour:V→V→K)
   (sym:∀ u v,colour u v=colour v u) (two:∀ u d,(neighbours colour u d).card=2)
   (sample:Finset (K ⊕ V)) (D₀:Finset K) (hD:D₀=univ.filter (fun d => Sum.inl d∈sample))
   (q k vMax cMax:ℕ) (pq:0 < q) (supports:Supports colour sample 99 vMax cMax)
   (X Z:Finset V) (C:Finset K) (dis:Disjoint D₀ C) (ks:k≤ C.card) (cs:C.card≤ q)
   (enough:3*q≤ D₀.card+k) (vRoom:(3*q)*400≤ vMax)
   (cRoom:3*q-k+C.card+(3*q)*99≤ cMax)
   (replete:∀ d∈D₀ ∪ C,(vMax+2*(99+D₀.card))*4 < (edges colour X Z d).card) :
   ∃ (S T:Finset V),S ⊆ X∧T ⊆ univ.filter (fun v => Sum.inr v∈sample) ∪ Z ∧
     Disjoint S T∧S.card=D₀.card+k ∧
     ∀ F ⊆ C,F.card=k→∃ M,Covers colour M S T (D₀ ∪ F):=by
 classical
 obtain ⟨D,dD,dsize⟩:=exists_subset_card_eq (show 3*q-k≤ D₀.card by omega)
 let reserved:=D ∪ C
 have all:reserved ⊆ D₀ ∪ C:=union_subset_union_left dD
 obtain ⟨req,hr,route⟩:=KzPalette.assign pq D C (dis.mono_left dD) (by omega) ks cs
 obtain ⟨G,ok,apart⟩:=pack_gadgets colour sample 99 vMax cMax (3*q) supports X Z reserved req
   (fun i => (hr i).1) (fun i => (hr i).2.2) vRoom
   (by have:=card_union_le D C; change (D ∪ C).card+_≤ _; omega)
   (fun i d hd => lt_of_le_of_lt (by omega) (replete d (all ((hr i).2.1 hd))))
 let A:=univ.biUnion (fun i => (G i).aux)
 let S:=univ.biUnion (fun i => (G i).S)
 let T:=univ.biUnion (fun i => (G i).T)
 let Vused:=univ.biUnion (fun i => (G i).vertices)
 let R:=D₀ \ (D ∪ A)
 have aD:A ⊆ D₀:=by
   intro d hd; obtain ⟨i,_,di⟩:=mem_biUnion.mp hd; rw [hD]; exact (ok i).1.aux di
 have Rsub:R ⊆ D₀:=sdiff_subset
 have vused:Vused.card≤ vMax:=by
   have b:=card_biUnion_le_card_mul univ (fun i => (G i).vertices) 400 (fun i _ => (ok i).2)
   simpa [Vused] using b.trans (by simpa using vRoom)
 obtain ⟨S₀,T₀,M₀,base,_,sX,tZ,st,baseFresh⟩:=greedy colour sym two X Z Vused R (fun d hd => by
   have rc:=card_le_card Rsub
   exact lt_of_le_of_lt (by omega) (replete d (mem_union_left _ (Rsub hd))))
 have src:S ⊆ Vused:=by
   intro x hx; obtain ⟨i,_,hi⟩:=mem_biUnion.mp hx
   exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ hi⟩
 have dst:T ⊆ Vused:=by
   intro x hx; obtain ⟨i,_,hi⟩:=mem_biUnion.mp hx
   exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ hi⟩
 have cut:Disjoint S T:=by
   apply disjoint_left.mpr
   intro v hv hw
   obtain ⟨i,_,vi⟩:=mem_biUnion.mp hv
   obtain ⟨j,_,vj⟩:=mem_biUnion.mp hw
   by_cases eq:i=j
   · subst j; exact disjoint_left.mp (ok i).1.separate vi vj
   · exact disjoint_left.mp (apart eq).1 (mem_union_left _ vi) (mem_union_right _ vj)
 have complete (F:Finset K) (fc:F ⊆ C) (fs:F.card=k) :
     ∃ M,Covers colour M (S₀ ∪ S) (T₀ ∪ T) (D₀ ∪ F):=by
   obtain ⟨sel,choice,image⟩:=route F fc fs
   obtain ⟨M,localM⟩:=distribute colour G req reserved (fun i => (hr i).2.1) (fun i => (ok i).1.works)
     (fun i => (ok i).1.fresh) apart sel choice
   rw [image] at localM
   have dc:Disjoint R (A ∪ (D ∪ F)):=by
     apply disjoint_left.mpr
     intro d hr hd
     obtain ⟨d0,free⟩:=mem_sdiff.mp hr
     rcases mem_union.mp hd with a|h
     · exact free (mem_union_right _ a)
     · rcases mem_union.mp h with dD|f
       exacts [free (mem_union_left _ dD),disjoint_left.mp dis d0 (fc f)]
   have eq:R ∪ (A ∪ (D ∪ F))=D₀ ∪ F:=by
     ext d
     simp only [R,mem_union,mem_sdiff]
     have h1:=@aD d
     have h2:=@dD d
     tauto
   have finish:=glue_two colour base localM (baseFresh.mono subset_union_left src)
     (baseFresh.mono subset_union_right dst) dc
   exact ⟨_,eq ▸ finish⟩
 obtain ⟨F,fc,fs⟩:=exists_subset_card_eq ks
 obtain ⟨M,test⟩:=complete F fc fs
 have card:(S₀ ∪ S).card=D₀.card+k:=by
   calc
     _=M.card:=by rw [← test.sources,card_image_of_injOn test.source_inj]
     _=(D₀ ∪ F).card:=by rw [← test.colours,card_image_of_injOn test.colour_inj]
     _=_:=by rw [card_union_of_disjoint (dis.mono_right fc),fs]
 refine ⟨_,_,union_subset sX ?_,union_subset (tZ.trans subset_union_right) ?_,?_,card,complete⟩
 · intro v hv; obtain ⟨i,_,hi⟩:=mem_biUnion.mp hv; exact (ok i).1.sx hi
 · intro v hv; obtain ⟨i,_,hi⟩:=mem_biUnion.mp hv; exact (ok i).1.target hi
 · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨st,baseFresh.mono subset_union_left dst⟩,
     disjoint_union_right.mpr ⟨(baseFresh.mono subset_union_right src).symm,cut⟩⟩
end KzDistributive
end
section
namespace KzAlmostCover
open Finset KzRandomSwitcher KzDistributive
variable {V K:Type*} [DecidableEq V] [DecidableEq K]
theorem finish_small [Fintype V] (c:V→V→K)
   (two:∀ u d,(neighbours c u d).card≤ 2) (S T:Finset V) (D:Finset K)
   (degree:∀ u∈S,3*S.card≤ (T.filter (fun v => v ≠ u∧c u v∈D)).card) :
   ∃ (M:Finset (V × V)) (G:Finset K),G ⊆ D∧Covers c M S T G:=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨∅,∅,empty_subset _,by constructor <;> simp⟩
 | @insert u S hu ih =>
   have su:=card_insert_of_notMem hu
   obtain ⟨M,G,gd,h⟩:=ih (by
     intro v hv
     exact le_trans (by omega) (degree v (mem_insert_of_mem hv)))
   let used:=M.image Prod.snd
   let bad:=used ∪ G.biUnion (neighbours c u)
   have mc:M.card=S.card:=h.card_source
   have gc:=h.card_balance
   have bound:bad.card≤ 3*S.card:=by
     have h1:=card_union_le used (G.biUnion (neighbours c u))
     have h2:=card_biUnion_le_card_mul G (neighbours c u) 2 (fun d _ => two u d)
     have h3:used.card≤ M.card:=card_image_le
     dsimp [bad]
     omega
   let A:=T.filter (fun v => v ≠ u∧c u v∈D)
   have lt:bad.card < A.card:=by
     have h1:=degree u (mem_insert_self u S)
     change 3*(insert u S).card≤ A.card at h1
     omega
   obtain ⟨v,va,fresh⟩:=exists_mem_notMem_of_card_lt_card lt
   obtain ⟨vt,vu,cd⟩:=mem_filter.mp va
   have fv:v ∉ used:=fun hv => fresh (mem_union_left _ hv)
   have fc:c u v ∉ G:=fun hc => fresh (mem_union_right _ (mem_biUnion.mpr
     ⟨_,hc,mem_filter.mpr ⟨mem_univ _,vu,rfl⟩⟩))
   have old:Covers c M S used G:={ h with targets:=Subset.rfl }
   have one:Covers c {(u,v)} {u} {v} {c u v}:=by constructor <;> simp
   have both:=glue_two c one old (by simpa) (by simpa) (by simpa)
   refine ⟨{(u,v)} ∪ M,{c u v} ∪ G,union_subset (singleton_subset_iff.mpr cd) gd,?_⟩
   exact { both with sources:=by simpa using both.sources
                     targets:=both.targets.trans (union_subset (singleton_subset_iff.mpr vt) h.targets) }
theorem almost_cover [Fintype V] (c:V→V→K)
   (two:∀ u d,(neighbours c u d).card≤ 2)
   (U V₁ V₂ V₀:Finset V) (C D D₂:Finset K)
   (q cap lower b slack:ℕ)
   (dt:Disjoint V₁ V₂) (dt₀:Disjoint (V₁ ∪ V₂) V₀)
   (dc:Disjoint D D₂) (dcC:D ∪ D₂ ⊆ C)
   (large:U.card+slack≤ C.card)
   (room:(D ∪ D₂).card+b≤ q+slack)
   (budget:U.card+b≤ q+cap) (low:lower≤ q+1)
   (K₁:∀ P ⊆ C \ (D ∪ D₂),lower≤ U.card→P.card≤ cap →
     ∃ (S:Finset V) (G:Finset K) (M:Finset (V × V)),
       S ⊆ U∧G ⊆ P∧P.card≤ G.card+b∧Covers c M S V₁ G)
   (K₂:∀ X ⊆ U,X.card≤ q →
     ∃ (S:Finset V) (G:Finset K) (M:Finset (V × V)),
       S ⊆ X∧G ⊆ D∧X.card≤ S.card+b∧Covers c M S V₂ G)
   (K₃:∀ u∈U,3*b≤ (V₀.filter (fun v => v ≠ u∧c u v∈D₂)).card) :
   ∃ (M:Finset (V × V)) (G:Finset K),G ⊆ C∧Covers c M U (V₁ ∪ V₂ ∪ V₀) G:=by
 classical
 obtain ⟨S,G,M,sU,gC,left,h⟩ :
     ∃ (S:Finset V) (G:Finset K) (M:Finset (V × V)),
       S ⊆ U∧G ⊆ C \ (D ∪ D₂)∧(U \ S).card≤ q∧Covers c M S V₁ G:=by
   by_cases small:U.card≤ q
   · exact ⟨∅,∅,∅,empty_subset _,empty_subset _,by simpa,by constructor <;> simp⟩
   · have enough:U.card-q+b≤ (C \ (D ∪ D₂)).card:=by
       have:=card_le_card_sdiff_add_card (s:=C) (t:=D ∪ D₂)
       omega
     obtain ⟨P,pp,ps⟩:=exists_subset_card_eq enough
     obtain ⟨S,G,M,sU,gP,near,h⟩:=K₁ P pp (by omega) (by omega)
     have sc:=h.card_balance
     have diff:=card_sdiff_add_card_eq_card sU
     exact ⟨S,G,M,sU,gP.trans pp,by omega,h⟩
 let X:=U \ S
 have xU:X ⊆ U:=sdiff_subset
 obtain ⟨S',G',M',sx,gD,near,h'⟩:=K₂ X xU left
 let R:=X \ S'
 have rb:R.card≤ b:=by
   have eq:=card_sdiff_add_card_eq_card sx
   change R.card+S'.card=X.card at eq
   omega
 have rU:R ⊆ U:=sdiff_subset.trans xU
 obtain ⟨M₀,G₀,gD₂,h₀⟩:=finish_small c two R V₀ D₂ (fun u hu =>
   (Nat.mul_le_mul_left 3 rb).trans (K₃ u (rU hu)))
 have gSep:Disjoint G (D ∪ D₂):=disjoint_left.mpr (fun _ hg => (mem_sdiff.mp (gC hg)).2)
 have h₁₂:=glue_two c h h'
   (disjoint_left.mpr (fun u hu hu' => (mem_sdiff.mp (sx hu')).2 hu)) dt
   (gSep.mono_right (gD.trans subset_union_left))
 have res:Disjoint (S ∪ S') R:=by
   apply disjoint_left.mpr
   intro u hu hr
   obtain ⟨hx,hs⟩:=mem_sdiff.mp hr
   exact (mem_union.mp hu).elim (mem_sdiff.mp hx).2 hs
 have full:=glue_two c h₁₂ h₀ res dt₀
   (disjoint_union_left.mpr ⟨gSep.mono_right (gD₂.trans subset_union_right),dc.mono gD gD₂⟩)
 have src:S ∪ S' ∪ R=U:=by
   ext u
   simp only [R,X,mem_union,mem_sdiff]
   have a:=@sU u
   have b':=@sx u
   simp only [X,mem_sdiff] at b'
   tauto
 rw [src] at full
 exact ⟨_,_,union_subset (union_subset (gC.trans sdiff_subset)
   (gD.trans (subset_union_left.trans dcC))) (gD₂.trans (subset_union_right.trans dcC)),full⟩
end KzAlmostCover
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
theorem supports_mono {K V:Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
   (colour:V→V→K) {a b:Finset (K ⊕ V)} (sub:a ⊆ b) {h u c:ℕ}
   (good:Supports colour a h u c):Supports colour b h u c:=by
 intro t ht d X Z avoid banC hv hc hrep
 obtain ⟨x,T,aux,src,dst,size,ac,asub,clean,done⟩:=good t ht d X Z avoid banC hv hc hrep
 refine ⟨x,T,aux,src,?_,size,ac,?_,clean,done⟩
 · intro z hz
   obtain ⟨mem,avoid⟩:=mem_sdiff.mp (dst hz)
   apply mem_sdiff.mpr
   refine ⟨?_,avoid⟩
   rcases mem_union.mp mem with p|q
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp p).2⟩)
   · exact mem_union_right _ q
 · intro z hz
   obtain ⟨mem,n⟩:=mem_sdiff.mp (asub hz)
   exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp mem).2⟩,n⟩
theorem unequal_failure {K V:Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
   (colour:V→V→K) (η μ:ℝ) (hη:0≤ η) (hμ:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1)
   (h vMax cMax:ℕ) :
   mass (Sum.elim (fun _:K => η) (fun _:V => μ))
     (fun w => ¬Supports colour (bitSet w) h vMax cMax)≤ failure colour (min η μ) h vMax cMax:=by
 classical
 have dom:=decreasing_mass (fun _:K ⊕ V => min η μ) (Sum.elim (fun _ => η) (fun _ => μ)) (fun _ => le_min hη hμ)
   (fun j => by cases j <;> simp) (fun j => by cases j <;> simp [η1,μ1]) (fun w => ¬Supports colour (bitSet w) h vMax cMax)
   (fun _ _ hsub hbad hu => hbad (supports_mono colour hsub hu))
 apply dom.trans
 unfold mass KzRandomSwitcher.failure
 apply sum_le_sum
 intro w _
 by_cases e:Supports colour (bitSet w) h vMax cMax <;> simp [e,weight,bitMass]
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
namespace KzRandomAbsorber
open Finset KzReservoir KzRandomSwitcher KzDistributive KzCoupling
variable {V K:Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
def Good (colour:V→V→K) (η:ℝ) (Q:ℕ) (w:K ⊕ V→Bool):Prop :=
 let D:=rainbowPool w
 ((D.card:ℝ)≤ 2*η*Fintype.card K) ∧
 ∀ q k:ℕ,0 < q→q≤ Q→∀ (X Z:Finset V) (C:Finset K),
   Disjoint D C→k≤ C.card→C.card≤ q →
   (∀ d∈D ∪ C,((1200:ℝ)*Q+2*(99+2*η*Fintype.card K))*4 < (edges colour X Z d).card) →
   ∃ S T:Finset V,S ⊆ X∧T ⊆ univ.filter (fun v => w (Sum.inr v)) ∪ Z ∧
     Disjoint S T∧S.card=D.card+k ∧
     ∀ F ⊆ C,F.card=k→∃ M,Covers colour M S T (D ∪ F)
private theorem from_reservoir (colour:V→V→K) (sym:∀ u v,colour u v=colour v u)
   (two:∀ u d,(neighbours colour u d).card=2) (η:ℝ) (Q:ℕ) (w:K ⊕ V→Bool)
   (budget:12*(Q:ℝ)≤ η*Fintype.card K)
   (lo:η*Fintype.card K/4≤ ((rainbowPool w).card:ℝ))
   (hi:((rainbowPool w).card:ℝ)≤ 2*η*Fintype.card K)
   (sw:Supports colour (bitSet w) 99 (1200*Q) (301*Q)):Good colour η Q w:=by
 refine ⟨hi,?_⟩
 intro q k pq qQ X Z C dis ks cs rep
 have cap:3*Q≤ (rainbowPool w).card:=by
   exact_mod_cast (show 3*(Q:ℝ)≤ ((rainbowPool w).card:ℝ) by linarith)
 have room (d) (hd:d∈rainbowPool w ∪ C) :
     (1200*Q+2*(99+(rainbowPool w).card))*4 < (edges colour X Z d).card:=by
   have bound:=rep d hd
   exact_mod_cast (show ((1200:ℝ)*Q+2*(99+((rainbowPool w).card:ℝ)))*4 < (edges colour X Z d).card by linarith)
 have a:=absorber colour sym two (bitSet w) (rainbowPool w) (by ext; simp [rainbowPool,bitSet])
   q k (1200*Q) (301*Q) pq sw X Z C dis ks cs (by omega) (by omega) (by omega) room
 simpa [bitSet] using a
private theorem three_events {A:Type*} [Fintype A] [DecidableEq A] (p:A→ℝ)
   (hp:∀ i,0≤ p i) (hp':∀ i,p i≤ 1) (E L R S:(A→Bool)→Prop)
   (cover:∀ w,E w→L w ∨ R w ∨ S w) :
   mass p E≤ mass p L+mass p R+mass p S:=by
 classical
 unfold mass
 rw [← sum_add_distrib,← sum_add_distrib]
 apply sum_le_sum
 intro w _
 have hw:=weight_nonneg p hp hp' w
 by_cases e:E w
 · rcases cover _ e with l|r|s
   all_goals split_ifs <;> first | contradiction | linarith
 · rw [if_neg e]
   split_ifs <;> linarith
theorem failure_estimate (colour:V→V→K) (sym:∀ u v,colour u v=colour v u)
   (two:∀ u d,(neighbours colour u d).card=2) (η μ:ℝ)
   (hη:0≤ η) (hμ:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1) (Q:ℕ)
   (budget:12*(Q:ℝ)≤ η*Fintype.card K) :
   mass (rates η μ) (fun w => ¬ Good colour η Q w) ≤
     failure colour (min η μ) 99 (1200*Q) (301*Q)+2*Real.exp (-η*Fintype.card K/4):=by
 classical
 let n:ℝ:=Fintype.card K
 have h:=three_events (rates (K:=K) (V:=V) η μ) (fun j => by cases j <;> assumption)
   (fun j => by cases j <;> assumption) (fun w => ¬ Good colour η Q w)
   (fun w => ((rainbowPool w).card:ℝ) < η*n/4) (fun w => 2*η*n < ((rainbowPool w).card:ℝ))
   (fun w => ¬ Supports colour (bitSet w) 99 (1200*Q) (301*Q)) (by
     intro w bad
     by_contra! all
     exact bad (from_reservoir colour sym two η Q w budget all.1 all.2.1 all.2.2))
 have s:=size_tails (K:=K) (V:=V) η μ hη hμ η1 μ1
 have c:=unequal_failure colour η μ hη hμ η1 μ1 99 (1200*Q) (301*Q)
 change mass (rates η μ) _≤ _ at c
 dsimp only [n] at h
 linarith [s.1,s.2]
end KzRandomAbsorber
end
section
namespace KzExactAssembly
open Finset KzRandomSwitcher KzDistributive
variable {V K:Type*} [DecidableEq V] [DecidableEq K]
theorem prescribed [Fintype V] [Fintype K] (c:V→V→K)
   (sym:∀ u v,c u v=c v u) (two:∀ u d,(neighbours c u d).card=2)
   (S Z W:Finset V) (R B:Finset K) (targets:Disjoint Z W) (pal:Disjoint R B)
   (rich:∀ d∈R,8*R.card < (edges c S Z d).card)
   (degree:∀ u∈S,3*(S.card-R.card)≤ (W.filter (fun v => v ≠ u∧c u v∈B)).card) :
   ∃ M F,F ⊆ B∧F.card=S.card-R.card∧Covers c M S (Z ∪ W) (R ∪ F):=by
 obtain ⟨A,T,M,h,size,sub,tz,_,_⟩:=greedy c sym two S Z ∅ R (by
   intro d hd
   simpa [Nat.mul_comm,Nat.mul_assoc] using rich d hd)
 have rem:=card_sdiff_of_subset sub
 obtain ⟨N,F,fb,g⟩:=KzAlmostCover.finish_small c (fun u d => (two u d).le) (S \ A) W B
   (fun u hu => by simpa [rem,size] using degree u (mem_sdiff.mp hu).1)
 have all:=glue_two c h g disjoint_sdiff_self_right (targets.mono_left tz) (pal.mono_right fb)
 have eq:A ∪ (S \ A)=S:=by ext; simp; grind
 refine ⟨M ∪ N,F,fb,by rw [← g.card_balance,rem,size],?_⟩
 exact { all with sources:=all.sources.trans eq
                  targets:=all.targets.trans (union_subset_union tz (Subset.rfl)) }
theorem assemble (c:V→V→K) (X₁ X₂ X₃ V₁ V₂ V₃:Finset V) (A B D:Finset K)
   (sources:Disjoint X₁ X₂) (sources₃:Disjoint (X₁ ∪ X₂) X₃)
   (targets:Disjoint V₁ V₂) (targets₃:Disjoint (V₁ ∪ V₂) V₃)
   (pals:Disjoint A B) (pals₃:Disjoint (A ∪ B) D)
   (slack k:ℕ) (first_size:X₁.card+slack=A.card)
   (second_size:X₂.card - slack+k=B.card)
   (first:∃ M G,G ⊆ A∧Covers c M X₁ V₁ G)
   (second:∀ R ⊆ A,R.card=slack→∃ M F,F ⊆ B∧F.card=X₂.card-slack ∧
     Covers c M X₂ V₂ (R ∪ F))
   (third:∀ H ⊆ B,H.card=k→∃ M,Covers c M X₃ V₃ (D ∪ H)) :
   ∃ M,Covers c M (X₁ ∪ X₂ ∪ X₃) (V₁ ∪ V₂ ∪ V₃) (A ∪ B ∪ D):=by
 obtain ⟨M,G,ga,h⟩:=first
 have rsize:(A \ G).card=slack:=by
   rw [card_sdiff_of_subset ga,← h.card_balance]; omega
 obtain ⟨N,F,fb,fs,g⟩:=second (A \ G) sdiff_subset rsize
 have bsize:(B \ F).card=k:=by rw [card_sdiff_of_subset fb,fs]; omega
 obtain ⟨P,j⟩:=third (B \ F) sdiff_subset bsize
 have h12:=glue_two c h g sources targets (disjoint_union_right.mpr
   ⟨disjoint_sdiff_self_right,(pals.mono_left ga).mono_right fb⟩)
 have h123:=glue_two c h12 j sources₃ targets₃ (by
   apply disjoint_left.mpr
   intro d used later
   simp only [mem_union,mem_sdiff] at used later
   rcases later with hd | ⟨hb,hf⟩
   · apply disjoint_left.mp pals₃ _ hd
     rcases used with hg | ⟨ha,_⟩ | hf
     exacts [mem_union_left _ (ga hg),mem_union_left _ ha,mem_union_right _ (fb hf)]
   · rcases used with hg | ⟨ha,_⟩ | hh
     exacts [disjoint_left.mp pals (ga hg) hb,disjoint_left.mp pals ha hb,hf hh])
 refine ⟨_,{ h123 with colours:=h123.colours.trans ?_ }⟩
 ext d
 simp only [mem_union,mem_sdiff]
 grind
end KzExactAssembly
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
def arm (f:K ↪ V) (w:K ⊕ V→Bool):Finset K :=
 univ.filter (fun d => w (Sum.inl d)=true∧w (Sum.inr (f d))=true)
theorem arm_cylinders (f:K ↪ V) (η μ:ℝ) :
   Cylinders univ (weight (rates η μ)) (arm f) (η*μ):=by
 classical
 intro s
 let L:K ↪ K ⊕ V:=Function.Embedding.inl
 let R:K ↪ K ⊕ V:=f.trans Function.Embedding.inr
 let U:=s.map L ∪ s.map R
 have equivalent (w):s ⊆ arm f w ↔ U ⊆ bitSet w:=by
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
 change (∏ i∈s.map L ∪ s.map R,rates η μ i)=_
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
 univ.filter (fun v => v ≠ x∧w (Sum.inr v)=true∧w (Sum.inl (colour x v))=true)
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
 have sub (f:K ↪ V) (ok:∀ d,f d∈neighbours colour x d):(arm f w).map f ⊆ available colour w x:=by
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
end KzDegrees
end
section
namespace KzShiftEnergy
open Finset KzCoupling KzReservoir
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
def corr (f:G→ℝ) (d:G):ℝ:=∑ x,f x*f (x+d)
def energy (f:G→ℝ):ℝ:=∑ d,(corr f d)^2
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
omit [DecidableEq G] in
theorem deficient (f:G→ℝ) (A B:Finset G) (t:ℝ) (t0:0≤ t)
   (low:∀ c∈B,(∑ a∈A,f (a+c))≤ -t) :
   ((B.card:ℝ)*t^2)^2≤ (A.card:ℝ)^2*Fintype.card G*energy f:=by
 have left:(B.card:ℝ)*t^2≤ ∑ c,(∑ a∈A,f (a+c))^2:=by
   calc
     _=∑ _c∈B,t^2:=by simp
     _≤ ∑ c∈B,(∑ a∈A,f (a+c))^2:=by
       apply sum_le_sum
       intro c hc
       have h:=low c hc
       simpa using pow_le_pow_left₀ t0 (show t≤ -(∑ a∈A,f (a+c)) by linarith) 2
     _≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
 have cauchy:(∑ d,|corr f d|)^2≤ Fintype.card G*energy f:=by
   simpa [energy,sq_abs] using sq_sum_le_card_mul_sum_sq (s:=(univ:Finset G)) (f:=fun d => |corr f d|)
 calc
   _≤ ((A.card:ℝ)*∑ d,|corr f d|)^2:=pow_le_pow_left₀ (by positivity) (left.trans (row_bound f A)) _
   _≤ _:=by rw [mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left cauchy (by positivity)
def centred (p:ℝ) (b:Bool):ℝ:=if b then 1-p else -p
private theorem norm_one {G:Type*} [Fintype G] [DecidableEq G] (p:ℝ) :
   (∑ w:G→Bool,weight (fun _ => p) w)=1:=by
 simpa [weight,bitMass] using bit_cylinders (A:=G) p (∅:Finset G)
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
private theorem collision (x d y:G) (nd:d ≠ 0) (notNear:y ∉ ({x,x+d,x-d}:Finset G)) (p:ℝ) :
   (∑ w:G→Bool,weight (fun _ => p) w *
     ((centred p (w x)*centred p (w (x+d)))*(centred p (w y)*centred p (w (y+d)))))=0:=by
 have yx:y ≠ x:=fun h => notNear (h ▸ mem_insert_self _ _)
 have ya:y ≠ x+d:=fun h => notNear (h ▸ mem_insert_of_mem (mem_insert_self _ _))
 have yb:y ≠ x-d:=fun h => notNear (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
 have xa:x ≠ x+d:=by simpa using nd
 have xy:x ≠ y+d:=fun h => yb ((eq_sub_iff_add_eq).mpr h.symm)
 have ay:x+d ≠ y+d:=fun h => yx (add_right_cancel h).symm
 have yy:y ≠ y+d:=by simpa using nd
 let S:=({x,x+d,y,y+d}:Finset G)
 have h:=centred_prod p S (insert_nonempty ..)
 simpa [S,prod_insert,xa,yx.symm,xy,ya.symm,ay,yy,mul_assoc] using h
theorem corr_second (d:G) (nd:d ≠ 0) (p:ℝ) (p0:0≤ p) (p1:p≤ 1) :
   (∑ w:G→Bool,weight (fun _ => p) w*(corr (fun x => centred p (w x)) d)^2) ≤
     3*Fintype.card G:=by
 classical
 let H (w:G→Bool) (x:G):=centred p (w x)*centred p (w (x+d))
 let M (x y:G):=∑ w:G→Bool,weight (fun _ => p) w*(H w x*H w y)
 have bound (x y):M x y≤ 1:=by
   rw [← norm_one (G:=G) p]
   apply sum_le_sum
   intro w _
   have hb (z:G):|H w z|≤ 1:=by
     dsimp only [H]; rw [abs_mul]; exact (mul_le_mul (centre_abs _ p0 p1 _) (centre_abs _ p0 p1 _) (abs_nonneg _) zero_le_one).trans_eq (by ring)
   have e:H w x*H w y≤ 1:=(le_abs_self _).trans (by
     rw [abs_mul]; exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (by ring))
   exact (mul_le_mul_of_nonneg_left e (weight_nonneg _ (fun _ => p0) (fun _ => p1) _)).trans_eq (by ring)
 have row (x):∑ y,M x y≤ 3:=by
   let D:=({x,x+d,x-d}:Finset G)
   calc
     _≤ ∑ y:G,if y∈D then (1:ℝ) else 0:=by
       apply sum_le_sum
       intro y _
       split
       · apply bound
       · rename_i h
         exact (collision x d y nd h p).le
     _=D.card:=by simp
     _≤ _:=by
       exact_mod_cast (show D.card≤ 3 by
         have h:=card_insert_le x ({x+d,x-d}:Finset G)
         have h':=card_insert_le (x+d) ({x-d}:Finset G)
         simp only [card_singleton] at h'; exact h.trans (by omega))
 calc
   _=∑ x:G,∑ y:G,M x y:=by
     simp only [corr,pow_two,sum_mul,mul_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     rw [sum_comm]
     simp only [M,H,mul_comm]
   _≤ ∑ _x:G,(3:ℝ):=sum_le_sum fun x _ => row x
   _=_:=by simp [mul_comm]
theorem expected_energy (p:ℝ) (p0:0≤ p) (p1:p≤ 1) :
   (∑ w:G→Bool,weight (fun _ => p) w*energy (fun x => centred p (w x))) ≤
     4*(Fintype.card G:ℝ)^2:=by
 let N:ℝ:=Fintype.card G
 have diagonal (w:G→Bool):(corr (fun x => centred p (w x)) 0)^2≤ N^2:=by
   have h (x:G):(centred p (w x))^2≤ 1:=by
     simpa using pow_le_pow_left₀ (abs_nonneg _) (centre_abs p p0 p1 (w x)) 2
   have b:corr (fun x => centred p (w x)) 0≤ N:=by
     simpa [corr,N,← sq] using sum_le_sum (s:=univ) (fun x _ => h x)
   apply pow_le_pow_left₀ _ b
   simp only [corr,add_zero,← sq]
   exact sum_nonneg fun _ _ => sq_nonneg _
 have special:(∑ w:G→Bool,weight (fun _ => p) w*(corr (fun x => centred p (w x)) 0)^2)≤ N^2:=by
   calc
     _≤ ∑ w:G→Bool,weight (fun _ => p) w*N^2:=sum_le_sum fun w _ =>
       mul_le_mul_of_nonneg_left (diagonal w) (weight_nonneg _ (fun _ => p0) (fun _ => p1) _)
     _=_:=by rw [← sum_mul,norm_one,one_mul]
 simp_rw [energy,mul_sum]
 rw [sum_comm]
 calc
   _≤ ∑ d:G,((if d=0 then N^2 else 0)+3*N):=by
     apply sum_le_sum
     intro d _
     by_cases hd:d=0
     · subst d; rw [if_pos rfl]; have nn:0≤ N:=Nat.cast_nonneg _; linarith
     · simpa [hd,N] using corr_second d hd p p0 p1
   _=_:=by simp [sum_add_distrib,N]; ring
end KzShiftEnergy
end
section
namespace KzCyclicPrescribed
open Finset KzLeaf KzReservoir KzRandomSwitcher KzCoupling KzDistributive KzShiftEnergy
abbrev Host (n:ℕ):=Fin (2*n+1)
def Good {n:ℕ} (hn:0 < n) (p:ℝ) (a b:ℕ) (w:Host n→Bool):Prop :=
 ∀ (U:Finset (Host n)) (C:Finset (Fin n)),a≤ U.card →
   16*(C.card:ℝ)≤ p*U.card →
   ∃ (S T:Finset (Host n)) (G:Finset (Fin n)) (M:Finset (Host n × Host n)),
     S ⊆ U∧T ⊆ bitSet w∧Disjoint S T∧G ⊆ C∧C.card-G.card < b∧Covers (nd n hn) M S T G
private def offsets {n:ℕ}:Fin n ↪ Host n :=
 ⟨step,fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))⟩
private theorem energy_of_failure {n:ℕ} (hn:0 < n) (p:ℝ) (p0:0≤ p)
   (a b:ℕ) (ha:0 < a) (w:Host n→Bool) (fail:¬Good hn p a b w) :
   ((b:ℝ)*p^2*a)^2≤ 16*(Fintype.card (Host n):ℝ)*energy (fun x => centred p (w x)):=by
 classical
 unfold Good at fail
 push Not at fail
 obtain ⟨U,C,ua,small,hbad⟩:=fail
 let count (d:Host n):=(U.filter (fun x => w (x+d))).card
 let B:=C.filter (fun i => count (step i)≤ 8*C.card)
 let G:=C \ B
 have rich (i:Fin n):count (step i)≤ (edges (nd n hn) U (bitSet w) i).card:=by
   let plus:Host n ↪ (Host n × Host n):=⟨fun x => (x,x+step i),fun _ _ e => congrArg Prod.fst e⟩
   have s0:step i ≠ 0:=by intro e; have:=congrArg Fin.val e; simp [step] at this
   have sub:(U.filter (fun x => w (x+step i))).map plus ⊆ edges (nd n hn) U (bitSet w) i:=by
     intro e he
     obtain ⟨x,hx,rfl⟩:=mem_map.mp he
     obtain ⟨xu,h⟩:=mem_filter.mp hx
     have ne:x ≠ x+step i:=by simpa using s0
     exact mem_filter.mpr ⟨mem_product.mpr ⟨xu,mem_filter.mpr ⟨mem_univ _,h⟩⟩,ne,
       (nd_eq_iff hn ne i).mpr (mem_insert_self _ _)⟩
   simpa [count] using card_le_card sub
 have gc:G.card≤ C.card:=card_le_card sdiff_subset
 obtain ⟨S,T,M,match',_,sx,tz,st,_⟩:=greedy (nd n hn) (nd_symm hn) (nd_two hn) U (bitSet w) ∅ G (by
   intro i hi
   obtain ⟨ic,nb⟩:=mem_sdiff.mp hi
   have h:8*C.card < count (step i):=Nat.lt_of_not_ge (fun e => nb (mem_filter.mpr ⟨ic,e⟩))
   exact lt_of_lt_of_le (by simp; omega) (rich i))
 have bc:b≤ B.card:=by
   have eq:=card_sdiff_add_card_eq_card (show B ⊆ C from filter_subset _ _)
   change G.card+B.card=C.card at eq
   by_contra! h
   exact hbad S T G M sx tz st sdiff_subset (by omega) match'
 let f (v:Host n):=centred p (w v)
 let u:ℝ:=U.card
 have cnt (d:Host n):∑ x∈U,f (x+d)=(count d:ℝ)-p*u:=by
   have id (x):f (x+d)=(if w (x+d) then (1:ℝ) else 0)-p:=by cases h:w (x+d) <;> simp [f,centred,h]
   simp_rw [id]
   rw [sum_sub_distrib,sum_ite]
   simp [count,u,mul_comm]
 have low (d) (hd:d∈B.map offsets):(∑ x∈U,f (x+d))≤ -(p*u/2):=by
   obtain ⟨i,hi,rfl⟩:=mem_map.mp hd
   rw [cnt]
   have bound:(count (step i):ℝ)≤ 8*(C.card:ℝ):=by exact_mod_cast (mem_filter.mp hi).2
   change (count (step i):ℝ)-p*U.card≤ -(p*U.card/2)
   linarith
 have pos:0 < u:=by dsimp [u]; exact_mod_cast ha.trans_le ua
 have E:=deficient f U (B.map offsets) (p*u/2) (by positivity) low
 rw [card_map] at E
 have floor:(b:ℝ)*p^2*a≤ (B.card:ℝ)*p^2*u :=
   mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast bc) (sq_nonneg _))
     (by dsimp [u]; exact_mod_cast ua) (by positivity) (by positivity)
 apply le_of_mul_le_mul_right _ (show 0 < u^2 by positivity)
 calc
   _≤ (((B.card:ℝ)*p^2*u)^2)*u^2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) floor _) (sq_nonneg _)
   _=16*((B.card:ℝ)*(p*u/2)^2)^2:=by ring
   _≤ 16*((U.card:ℝ)^2*Fintype.card (Host n)*energy f):=mul_le_mul_of_nonneg_left E (by norm_num)
   _=_:=by change 16*(u^2*_*_)=_; ring
theorem failure_bound {n:ℕ} (hn:0 < n) (p:ℝ) (p0:0≤ p) (p1:p≤ 1) (a b:ℕ) (ha:0 < a) :
   mass (fun _:Host n => p) (fun w => ¬ Good hn p a b w)*((b:ℝ)*p^2*a)^2 ≤
     64*((2*n+1:ℕ):ℝ)^3:=by
 classical
 let N:ℝ:=Fintype.card (Host n)
 let E (w:Host n→Bool):=energy (fun x => centred p (w x))
 have point (w:Host n→Bool) :
     (if ¬Good hn p a b w then weight (fun _ => p) w else 0)*((b:ℝ)*p^2*a)^2 ≤
     (16*N)*(weight (fun _ => p) w*E w):=by
   have m0:=weight_nonneg (fun _:Host n => p) (fun _ => p0) (fun _ => p1) w
   by_cases fail:¬Good hn p a b w
   · rw [if_pos fail,mul_left_comm]
     exact mul_le_mul_of_nonneg_left (energy_of_failure hn p p0 a b ha w fail) m0
   · rw [if_neg fail,zero_mul]
     have e0:0≤ E w:=sum_nonneg fun _ _ => sq_nonneg _
     positivity
 have h:=sum_le_sum (s:=univ) (fun w _ => point w)
 rw [← sum_mul,← mul_sum] at h
 have combined:=h.trans (mul_le_mul_of_nonneg_left (expected_energy (G:=Host n) p p0 p1) (by dsimp [N]; positivity))
 unfold mass
 calc
   _=(∑ w:Host n→Bool,if ¬Good hn p a b w then weight (fun _ => p) w else 0)*((b:ℝ)*p^2*a)^2:=by
     congr 1
     apply sum_congr rfl
     intro w _
     by_cases e:¬Good hn p a b w <;> simp [e]
   _≤ _:=combined.trans (by dsimp [N,Host]; simp; ring_nf; rfl)
end KzCyclicPrescribed
end
section
namespace KzAmplification
open Finset KzReservoir KzCoupling
variable {A:Type*} [Fintype A] [DecidableEq A]
private def joined (u v:A→Bool) (i:A):=u i || v i
private theorem union_fiber (p q:ℝ) (w:A→Bool) :
   (∑ u:A→Bool,∑ v:A→Bool,if joined u v=w then weight (fun _ => p) u*weight (fun _ => q) v else 0) =
     weight (fun _ => p+q-p*q) w:=by
 classical
 let side (r:ℝ) (b:Bool):ℝ:=if b then r else 1-r
 let F (i:A) (a b:Bool):=if (a || b)=w i then side p a*side q b else 0
 have term (u v:A→Bool):(if joined u v=w then weight (fun _ => p) u*weight (fun _ => q) v else 0) =
     ∏ i,F i (u i) (v i):=by
   by_cases e:joined u v=w
   · rw [if_pos e,weight,weight,← prod_mul_distrib]
     apply prod_congr rfl
     intro i _
     exact (if_pos (congrFun e i)).symm
   · rw [if_neg e]
     obtain ⟨i,hi⟩:=Function.ne_iff.mp e
     exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
 simp_rw [term,← Fintype.prod_sum]
 rw [← Fintype.prod_sum (fun i a => ∑ b,F i a b)]
 apply prod_congr rfl
 intro i _
 cases e:w i <;> simp [F,side,e] <;> ring
theorem union_mass (p q:ℝ) (p0:0≤ p) (p1:p≤ 1) (q0:0≤ q) (q1:q≤ 1)
   (E:(A→Bool)→Prop) (down:∀ u v,bitSet u ⊆ bitSet v→E v→E u) :
   mass (fun _ => p+q-p*q) E≤ mass (fun _ => p) E*mass (fun _ => q) E:=by
 classical
 let W (u v:A→Bool):=weight (fun _ => p) u*weight (fun _ => q) v
 have sup (u v:A→Bool):bitSet u ⊆ bitSet (joined u v)∧bitSet v ⊆ bitSet (joined u v):=by
   constructor <;> intro i hi <;> simpa [bitSet,joined] using
     (show u i=true ∨ v i=true from by first | exact Or.inl (mem_filter.mp hi).2 | exact Or.inr (mem_filter.mp hi).2)
 have law:mass (fun _ => p+q-p*q) E=∑ u,∑ v,if E (joined u v) then W u v else 0:=by
   unfold mass
   calc
     _=∑ w,∑ u,∑ v,if joined u v=w then (if E w then W u v else 0) else 0:=by
       apply sum_congr rfl
       intro w _
       by_cases e:E w
       · simpa [e,W] using (union_fiber p q w).symm
       · simp [e]
     _=_:=by
       rw [sum_comm]
       apply sum_congr rfl
       intro u _
       rw [sum_comm]
       apply sum_congr rfl
       intro v _
       simp
 rw [law]
 unfold mass
 rw [sum_mul]
 apply sum_le_sum
 intro u _
 rw [mul_sum]
 apply sum_le_sum
 intro v _
 have pu:=weight_nonneg (fun _:A => p) (fun _ => p0) (fun _ => p1) u
 have qv:=weight_nonneg (fun _:A => q) (fun _ => q0) (fun _ => q1) v
 by_cases e:E (joined u v)
 · simp [e,down _ _ (sup u v).1 e,down _ _ (sup u v).2 e,W]
 · rw [if_neg e]; split_ifs <;> positivity
open KzCyclicPrescribed
private theorem good_mono {n:ℕ} (hn:0 < n) (p:ℝ) (a b:ℕ) (u v:Host n→Bool)
   (sub:bitSet u ⊆ bitSet v) (ok:Good hn p a b u):Good hn p a b v:=by
 intro U C size bound
 obtain ⟨S,T,G,M,s,t,dis,pal,miss,match'⟩:=ok U C size bound
 exact ⟨S,T,G,M,s,t.trans sub,dis,pal,miss,match'⟩
theorem cyclic_square_bound {n:ℕ} (hn:0 < n) (p:ℝ) (p0:0≤ p) (p1:p≤ 1)
   (a b:ℕ) (ha:0 < a) :
   mass (fun _:Host n => p) (fun w => ¬ Good hn (p/2) a b w) *
     ((b:ℝ)*(p/2)^2*a)^4≤ (64*((2*n+1:ℕ):ℝ)^3)^2:=by
 let s:=p/2
 let E (w:Host n→Bool):=¬ Good hn s a b w
 have down u v (sub:bitSet u ⊆ bitSet v):E v→E u :=
   fun fail ok => fail (good_mono hn s a b u v sub ok)
 have s0:0≤ s:=by dsimp [s]; linarith
 have s1:s≤ 1:=by dsimp [s]; linarith
 have r0:0≤ s+s-s*s:=by nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1)]
 have rp:s+s-s*s≤ p:=by dsimp [s]; nlinarith [sq_nonneg p]
 have dom:=decreasing_mass (fun _ => s+s-s*s) (fun _ => p) (fun _ => r0) (fun _ => rp) (fun _ => p1) E down
 have both:=dom.trans (union_mass s s s0 s1 s0 s1 E down)
 let B:=((b:ℝ)*s^2*a)^2
 have base:mass (fun _ => s) E*B≤ 64*((2*n+1:ℕ):ℝ)^3:=KzCyclicPrescribed.failure_bound hn s s0 s1 a b ha
 have nn:0≤ mass (fun _ => s) E:=by
   classical
   unfold mass
   apply sum_nonneg; intro w _
   split <;> first | exact weight_nonneg _ (fun _ => s0) (fun _ => s1) _ | exact le_rfl
 have b0:0≤ B:=sq_nonneg _
 calc
   _=mass (fun _:Host n => p) E*B^2:=by dsimp [B,s,E]; ring
   _≤ (mass (fun _ => s) E*B)^2:=by
     rw [mul_pow,pow_two (mass _ _)]
     exact mul_le_mul_of_nonneg_right both (sq_nonneg _)
   _≤ _:=pow_le_pow_left₀ (mul_nonneg nn b0) base 2
end KzAmplification
end
section
namespace KzFinishingLaw
open Finset KzReservoir KzCoupling KzDistributive KzRandomSwitcher
open KzAlmostCover KzCyclicPrescribed KzDegrees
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
private theorem projected_palette {K V:Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
   (ρ:Ω→ℝ) (w:Ω→K ⊕ V→Bool) (η μ:ℝ) (law:HasLaw ρ w (rates η μ)) :
   Cylinders univ ρ (fun ω => rainbowPool (w ω)) η:=by
 classical
 intro s
 have h:=law (fun z => s ⊆ rainbowPool z)
 have step:mass (rates (V:=V) η μ) (fun z => s ⊆ rainbowPool z)=η^s.card:=by
   let L:K ↪ K ⊕ V:=Function.Embedding.inl
   have equiv (z:K ⊕ V→Bool):s ⊆ rainbowPool z ↔ s.map L ⊆ bitSet z:=by
     constructor
     · intro a x hx
       obtain ⟨k,hk,rfl⟩:=mem_map.mp hx
       exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (a hk)).2⟩
     · intro a k hk
       exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (a (mem_map.mpr ⟨k,hk,rfl⟩))).2⟩
   unfold mass
   simp_rw [equiv]
   rw [cylinder,prod_map]
   simp [L,rates]
 apply Eq.trans _ (h.trans step)
 unfold prob
 apply sum_congr rfl
 intro ω _
 by_cases incl:s ⊆ rainbowPool (w ω) <;> simp [incl]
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
     S ⊆ X∧G ⊆ D∧X.card≤ S.card+b∧Covers (nd n hn) M S V₂ G
def completes {n:ℕ} (hn:0 < n) (V:Finset (Host n)) (reserve:Finset (Fin n))
   (q cap b slack:ℕ):Prop :=
 ∀ (U:Finset (Host n)) (C:Finset (Fin n)),Disjoint U V→ reserve ⊆ C →
   U.card+slack≤ C.card→U.card+b≤ q+cap →
     ∃ (M:Finset (Host n × Host n)) (G:Finset (Fin n)),G ⊆ C∧Covers (nd n hn) M U V G
theorem cyclic_finishing_bound {n:ℕ} (hn:0 < n) (ρ:Ω→ℝ) (pos:∀ ω,0≤ ρ ω)
   (w₁:Ω→Host n→Bool) (w₀:Ω→Fin n ⊕ Host n→Bool)
   (V₂:Ω→Finset (Host n)) (D:Ω→Finset (Fin n))
   (p r η μ t:ℝ) (p0:0 < p) (p1:p≤ 1) (r0:0≤ r) (r1:r≤ 1)
   (η0:0≤ η) (μ0:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1) (t0:0≤ t) (t1:t≤ 1)
   (first:HasLaw ρ w₁ (fun _ => p)) (last:HasLaw ρ w₀ (rates η μ))
   (palette:Cylinders univ ρ D r)
   (q cap a b slack:ℕ) (a0:0 < a) (b0:0 < b) (low:a≤ q+1)
   (small:32*(cap:ℝ)≤ p*a) (deg:3*(b:ℝ)≤ η*μ*n)
   (budget:(r+η+4*t)*n+b≤ (q:ℝ)+slack)
   (dt:∀ ω,Disjoint (bitSet (w₁ ω)) (V₂ ω))
   (dt₀:∀ ω,Disjoint (bitSet (w₁ ω) ∪ V₂ ω) (bitSet (fun u => w₀ ω (.inr u))))
   (dc:∀ ω,Disjoint (D ω) (rainbowPool (w₀ ω))) :
   prob ρ (fun ω => ¬completes hn
     (bitSet (w₁ ω) ∪ V₂ ω ∪ bitSet (fun u => w₀ ω (.inr u)))
     (D ω ∪ rainbowPool (w₀ ω)) q cap b slack) ≤
     prob ρ (fun ω => ¬middle hn (V₂ ω) (D ω) q b) +
       (64*((2*n+1:ℕ):ℝ)^3)^2/((b:ℝ)*(p/2)^2*a)^4 +
       (2*n+1:ℕ)*(2*Real.exp (-(η*μ*n)/8))+2*Real.exp (-t^2*n):=by
 classical
 let E ω:=¬middle hn (V₂ ω) (D ω) q b
 let F (ω:Ω):=¬Good hn (p/2) a b (w₁ ω)
 let H (ω:Ω):=∃ u,((available (nd n hn) (w₀ ω) u).card:ℝ) < η*μ*n
 let I (ω:Ω):=(r+2*t)*n < ((D ω).card:ℝ)
 let J (ω:Ω):=(η+2*t)*n < ((rainbowPool (w₀ ω)).card:ℝ)
 have ef:=prob_union ρ pos E F
 have efh:=prob_union ρ pos (fun ω => E ω ∨ F ω) H
 have efhi:=prob_union ρ pos (fun ω => (E ω ∨ F ω) ∨ H ω) I
 have all:=prob_union ρ pos (fun ω => ((E ω ∨ F ω) ∨ H ω) ∨ I ω) J
 have hf:prob ρ F≤ (64*((2*n+1:ℕ):ℝ)^3)^2/((b:ℝ)*(p/2)^2*a)^4:=by
   rw [show prob ρ F=_ from first (fun z => ¬Good hn (p/2) a b z)]
   apply (le_div_iff₀ (by positivity)).mpr
   exact KzAmplification.cyclic_square_bound hn p p0.le p1 a b a0
 have hh:prob ρ H≤ (2*n+1:ℕ)*(2*Real.exp (-(η*μ*n)/8)):=by
   rw [show prob ρ H=_ from last (fun z => ∃ u,((available (nd n hn) z u).card:ℝ) < η*μ*n)]
   simpa [Host] using degrees_failure (nd n hn) (nd_two hn) η μ η0 μ0 η1 μ1
 have hi:prob ρ I≤ Real.exp (-t^2*n):=by
   simpa [I] using palette_tail ρ pos D r t r0 r1 t0 t1 palette
 have hj:prob ρ J≤ Real.exp (-t^2*n):=by
   simpa [J] using palette_tail ρ pos _ η t η0 η1 t0 t1 (projected_palette ρ w₀ η μ last)
 apply le_trans (prob_mono ρ pos (F:=fun ω => (((E ω ∨ F ω) ∨ H ω) ∨ I ω) ∨ J ω) ?_)
 · change _≤ prob ρ E+_+_+_
   linarith
 intro ω fail
 by_contra! good
 obtain ⟨⟨⟨⟨e,f⟩,h⟩,i⟩,j⟩:=good
 have k₁:Good hn (p/2) a b (w₁ ω):=not_not.mp f
 have k₂:middle hn (V₂ ω) (D ω) q b:=not_not.mp e
 apply fail
 intro U C dis sub surplus room
 refine almost_cover (nd n hn) (fun u d => (nd_two hn u d).le) U _ _ _ C _ _ q cap a b slack
   (dt ω) (dt₀ ω) (dc ω) sub surplus ?_ room low ?_ ?_ ?_
 · have card:=card_union_le (D ω) (rainbowPool (w₀ ω))
   have ii:=le_of_not_gt i
   have jj:=le_of_not_gt j
   change ((D ω).card:ℝ)≤ _ at ii
   change ((rainbowPool (w₀ ω)).card:ℝ)≤ _ at jj
   exact_mod_cast (show (((D ω ∪ rainbowPool (w₀ ω)).card:ℝ)+b)≤ (q:ℝ)+slack by
     push_cast at *
     linarith [(show ((D ω ∪ rainbowPool (w₀ ω)).card:ℝ)≤ (D ω).card+(rainbowPool (w₀ ω)).card by exact_mod_cast card)])
 · intro P _ lower size
   have req:16*(P.card:ℝ)≤ (p/2)*U.card:=by
     have:=mul_le_mul_of_nonneg_left ((show (a:ℝ)≤ U.card by exact_mod_cast lower)) p0.le
     linarith [(show (P.card:ℝ)≤ cap by exact_mod_cast size)]
   obtain ⟨S,T,G,M,sU,tV,_,gp,miss,cov⟩:=k₁ U P lower req
   exact ⟨S,G,M,sU,gp,by omega,{cov with targets:=cov.targets.trans tV}⟩
 · intro X xU size
   exact k₂ X (dis.mono xU (subset_union_right.trans subset_union_left)) size
 · intro u _
   have hh':η*μ*n≤ ((available (nd n hn) (w₀ ω) u).card:ℝ) :=
     le_of_not_gt (fun h' => h ⟨u,h'⟩)
   have eq:available (nd n hn) (w₀ ω) u =
       (bitSet (fun v => w₀ ω (.inr v))).filter (fun v => v ≠ u∧nd n hn u v∈rainbowPool (w₀ ω)):=by
     ext v
     simp only [available,bitSet,rainbowPool,mem_filter,mem_univ,true_and]; tauto
   rw [eq] at hh'
   exact_mod_cast deg.trans hh'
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
namespace KzRepleteSampling
open Finset Filter KzReservoir KzBoundedDifferences KzFinishingLaw KzCyclicPrescribed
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
end KzRepleteSampling
end
section
namespace KzRepletePartition
open Finset Filter KzRandomSwitcher KzCyclicPrescribed
theorem counts {n:ℕ} (p δ:ℝ)
   (sample:∀ a:Option (Fin n)→Host n→ℕ,(∀ j i,a j i≤ 4) →
     ∃ U:Finset (Host n),∀ j,
       |((∑ i∈U,a j i:ℕ):ℝ)-p*(∑ i,a j i:ℕ)| < δ*n)
   {A:Type*} [DecidableEq A] (E:Fin n→Finset A) (f:A→Host n) (X:Finset (Host n))
   (cap:∀ d u,((E d).filter (fun e => f e=u)).card≤ 4) :
   ∃ U:Finset (Host n),
     |((X ∩ U).card:ℝ)-p*X.card| < δ*n ∧
     ∀ d,|(((E d).filter (fun e => f e∈U)).card:ℝ)-p*(E d).card| < δ*n:=by
 let a:Option (Fin n)→Host n→ℕ
   | none,u => if u∈X then 1 else 0
   | some d,u => ((E d).filter (fun e => f e=u)).card
 obtain ⟨U,ok⟩:=sample a (fun j u => by
   cases j with
   | none => dsimp [a]; split <;> decide
   | some d => exact cap d u)
 refine ⟨U,?_,?_⟩
 · simpa [a,sum_boole,filter_mem_eq_inter,inter_comm] using ok none
 · intro d
   simpa [a,sum_card_fiberwise_eq_card_filter] using ok (some d)
theorem load {n:ℕ} (c:Host n→Host n→Fin n) (sym:∀ u v,c u v=c v u)
   (two:∀ u d,(neighbours c u d).card=2) (X Z:Finset (Host n)) (d:Fin n) (u:Host n)
   (f:Host n × Host n→Host n) (side:∀ e,f e=e.1 ∨ f e=e.2) :
   ((edges c X Z d).filter (fun e => f e=u)).card≤ 4:=by
 apply le_trans (card_le_card ?_) (edge_load c sym two X Z d u)
 intro e he
 obtain ⟨em,h⟩:=mem_filter.mp he
 exact mem_filter.mpr ⟨em,(side e).imp (fun v => v.symm.trans h) (fun v => v.symm.trans h)⟩
theorem left_inter {V K:Type*} [DecidableEq V] [DecidableEq K]
   (c:V→V→K) (X Z U:Finset V) (d:K) :
   (edges c X Z d).filter (fun e => e.1∈U)=edges c (X ∩ U) Z d:=by
 ext e
 simp only [edges,mem_filter,mem_product,mem_inter]
 tauto
theorem right_inter {V K:Type*} [DecidableEq V] [DecidableEq K]
   (c:V→V→K) (X Z U:Finset V) (d:K) :
   (edges c X Z d).filter (fun e => e.2∈U)=edges c X (Z ∩ U) d:=by
 ext e
 simp only [edges,mem_filter,mem_product,mem_inter]
 tauto
theorem deletion {n:ℕ} (c:Host n→Host n→Fin n) (sym:∀ u v,c u v=c v u)
   (two:∀ u d,(neighbours c u d).card=2) (X Z A:Finset (Host n)) (d:Fin n) :
   (edges c X Z d).card≤ (edges c (X \ A) Z d).card+4*A.card:=by
 let E:=edges c X Z d
 have counts:=sum_card_fiberwise_eq_card_filter E A Prod.fst
 have bound:(E.filter (fun e => e.1∈A)).card≤ 4*A.card:=by
   rw [← counts]
   simpa [Nat.mul_comm] using (sum_le_sum (s:=A) (g:=fun _ => 4)
     (fun i _ => load c sym two X Z d i _ (fun _ => .inl rfl)))
 have eq:E.filter (fun e => e.1 ∉ A)=edges c (X \ A) Z d:=by
   ext e; simp only [E,edges,mem_filter,mem_product,Finset.mem_sdiff]; tauto
 have sum:=card_filter_add_card_filter_not (s:=E) (fun e => e.1∈A)
 rw [eq] at sum
 change E.card≤ _
 omega
end KzRepletePartition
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
   exact kotzigMidpointInjective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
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
namespace KzThinning
open Finset KzCoupling KzFinishingLaw
variable {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
noncomputable def extend (ρ:Ω→ℝ) (p:A→ℝ) (w:Ω × (A→Bool)):=ρ w.1*weight p w.2
private theorem norm (p:A→ℝ):(∑ w,weight p w)=1:=by
 simpa using KzDegrees.cylinder p ∅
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
end KzThinning
end
section
namespace KzAlmostCoverWhp
open Finset Filter KzCoupling KzReservoir KzRandomSwitcher KzDistributive KzFinishingLaw KzCyclicPrescribed
def Matchable {n:ℕ} (hn:0 < n) (V:Finset (Host n)) (D:Finset (Fin n)) (r extra σ:ℝ):Prop :=
 ∀ (U:Finset (Host n)) (C:Finset (Fin n)),Disjoint U V→D ⊆ C →
   (U.card:ℝ)≤ (r+extra)*n→(U.card:ℝ)+σ*n≤ C.card →
     ∃ M G,G ⊆ C∧Covers (nd n hn) M U V G
end KzAlmostCoverWhp
end
section
namespace KzExactParameters
open Filter
structure Rates where
 absorber:ℝ
 middle:ℝ
 remainder:ℝ
 sample:ℝ
 error:ℝ
 surplus:ℝ
structure Valid (a:Rates) (μ u ξ:ℝ):Prop where
 apos:0 < a.absorber
 bpos:0 < a.middle
 free:a.absorber+a.middle < μ
 sample0:0 < a.sample
 sample1:a.sample≤ 1
 error0:0 < a.error
 surplus0:0 < a.surplus
 lpos:0 < a.remainder
 lsmall:a.remainder≤ a.middle/4
 degree:3*a.remainder≤ a.middle*u
 switches:240000*a.middle≤ (min a.absorber u)^3
 replete:9600*a.middle+16*a.absorber < ξ/3
 loss:8*(a.absorber+a.middle)≤ ξ/6
 size:a.sample+a.error < a.remainder
 retain:8*a.surplus < a.sample*ξ/6-a.error
end KzExactParameters
end
section
namespace KzExactRequest
open Finset Filter KzCyclicPrescribed KzCoupling KzReservoir KzFinishingLaw
 KzDistributive KzRandomSwitcher KzAlmostCoverWhp KzRandomAbsorber KzExactParameters
def Exact {n:ℕ} (hn:0 < n) (V:Finset (Host n)) (I:Finset (Fin n)) (e ξ:ℝ):Prop :=
 ∀ X Z:Finset (Host n),∀ G:Finset (Fin n),Disjoint X V→Disjoint Z V→Disjoint X Z →
   I ⊆ G→X.card=G.card→e*n/2≤ (X.card:ℝ)→(X.card:ℝ)≤ e*n →
   (∀ d,ξ*n≤ ((edges (nd n hn) X Z d).card:ℝ))→∃ M,Covers (nd n hn) M X (V ∪ Z) G
abbrev Field (n:ℕ):=Fin n ⊕ Host n→Bool
def verts {n:ℕ} (w:Field n):=bitSet (fun u => w (.inr u))
end KzExactRequest
end
section
namespace KzRepleteSamplingFinite
open Finset KzReservoir KzBoundedDifferences KzFinishingLaw KzCyclicPrescribed
theorem sample (n:ℕ) (hn:0 < n) (p δ:ℝ) (p0:0≤ p) (p1:p≤ 1) (δ0:0 < δ)
   (gate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (δ/96))*δ*n/2) < 1)
   (a:Option (Fin n)→Host n→ℕ) (cap:∀ j i,a j i≤ 4) :
   ∃ U:Finset (Host n),∀ j,
     |((∑ i∈U,a j i:ℕ):ℝ)-p*(∑ i,a j i:ℕ)| < δ*n:=by
 classical
 let t:=min (1/4:ℝ) (δ/96)
 have t0:0 < t:=lt_min (by norm_num) (by positivity)
 have t4:t*4≤ 1:=by have:=min_le_left (1/4:ℝ) (δ/96); dsimp [t]; linarith only [this]
 have ts:96*t≤ δ:=by have:=min_le_right (1/4:ℝ) (δ/96); dsimp [t]; linarith only [this]
 have nn:(1:ℝ)≤ n:=by exact_mod_cast hn
 let E:=Real.exp (-t*δ*n/2)
 let bad (j:Option (Fin n)) (w:Host n→Bool) :=
   δ*n≤ |((∑ i∈bitSet w,a j i:ℕ):ℝ)-p*(∑ i,a j i:ℕ)|
 have one (j):prob (bitMass p) (bad j)≤ 2*E:=by
   apply (KzRepleteSampling.weighted_tail (a j) (cap j) p t (δ*n) p0 p1 t0.le t4).trans
   apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
   push_cast
   nlinarith only [mul_nonneg (show 0≤ (n:ℝ)-1 by linarith only [nn]) (sq_nonneg t),
     mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ts)) (Nat.cast_nonneg (α:=ℝ) n)]
 have union:=union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w)
   (univ:Finset (Option (Fin n))) bad (2*E) (fun j _ => one j)
 have good:∃ w,∀ j,¬bad j w:=by
   by_contra! no
   simp [no] at union
   have norm:=bit_cylinders (A:=Host n) p ∅
   simp at norm
   rw [norm] at union
   have en:0≤ E:=(Real.exp_pos _).le
   change 4*(n:ℝ)*E < 1 at gate
   nlinarith only [union,gate,mul_nonneg (sub_nonneg.mpr nn) en]
 obtain ⟨w,ok⟩:=good
 exact ⟨bitSet w,fun j => lt_of_not_ge (ok j)⟩
end KzRepleteSamplingFinite
end
section
namespace KzRepletePartitionFinite
open Finset KzRandomSwitcher KzCyclicPrescribed KzRepletePartition
theorem split_target (n:ℕ) (hn:0 < n) (ξ:ℝ) (ξ0:0 < ξ)
   (gate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1) :
   ∀ c:Host n→Host n→Fin n,(∀ u v,c u v=c v u)→(∀ u d,(neighbours c u d).card=2) →
   ∀ X Z:Finset (Host n),(∀ d,ξ*n≤ ((edges c X Z d).card:ℝ)) →
   ∃ Z₁ Z₂,Disjoint Z₁ Z₂∧Z₁ ∪ Z₂=Z∧∀ d,
     ξ*n/3≤ ((edges c X Z₁ d).card:ℝ)∧ξ*n/3≤ ((edges c X Z₂ d).card:ℝ):=by
 have sample:=KzRepleteSamplingFinite.sample n hn (1/2:ℝ) (ξ/6) (by norm_num) (by norm_num) (by positivity) gate
 intro c sym two X Z rich
 obtain ⟨U,_,ok⟩:=counts _ _ sample (edges c X Z) Prod.snd Z
   (fun d u => load c sym two X Z d u _ (fun _ => .inr rfl))
 refine ⟨Z ∩ U,Z \ U,disjoint_left.mpr (fun _ h k => (Finset.mem_sdiff.mp k).2 (mem_inter.mp h).2),by ext; simp; tauto,fun d => ?_⟩
 have comp:(edges c X Z d).filter (fun e => e.2 ∉ U)=edges c X (Z \ U) d:=by
   ext e; simp only [edges,mem_filter,mem_product,Finset.mem_sdiff]; tauto
 have eq:=card_filter_add_card_filter_not (s:=edges c X Z d) (fun e => e.2∈U)
 rw [right_inter,comp] at eq
 have re:((edges c X (Z ∩ U) d).card:ℝ)+(edges c X (Z \ U) d).card=(edges c X Z d).card:=by exact_mod_cast eq
 have h:=abs_lt.mp (ok d)
 rw [right_inter] at h
 constructor <;> linarith [rich d]
theorem thin_source (n:ℕ) (hn:0 < n) (p δ:ℝ) (p0:0≤ p) (p1:p≤ 1) (δ0:0 < δ)
   (gate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (δ/96))*δ*n/2) < 1):∀ c:Host n→Host n→Fin n,(∀ u v,c u v=c v u) →
     (∀ u d,(neighbours c u d).card=2)→∀ X Z:Finset (Host n),∀ m:ℕ,
     m≤ X.card→p*X.card+δ*n≤ m →
     ∃ Y ⊆ X,Y.card=m∧∀ d,p*(edges c X Z d).card-δ*n≤ ((edges c Y Z d).card:ℝ):=by
 have sample:=KzRepleteSamplingFinite.sample n hn p δ p0 p1 δ0 gate
 intro c sym two X Z m mx budget
 obtain ⟨U,sz,ok⟩:=counts p δ sample (edges c X Z) Prod.fst X
   (fun d u => load c sym two X Z d u _ (fun _ => .inl rfl))
 have bound:(X ∩ U).card≤ m:=by exact_mod_cast (show ((X ∩ U).card:ℝ)≤ m by linarith [(abs_lt.mp sz).2])
 obtain ⟨Y,uy,yx,size⟩:=exists_subsuperset_card_eq inter_subset_left bound mx
 refine ⟨Y,yx,size,fun d => ?_⟩
 have lo:=(abs_lt.mp (ok d)).1
 rw [left_inter] at lo
 have mono:edges c (X ∩ U) Z d ⊆ edges c Y Z d:=by
   intro e he
   obtain ⟨h,rest⟩:=mem_filter.mp he
   exact mem_filter.mpr ⟨mem_product.mpr ⟨uy (mem_product.mp h).1,(mem_product.mp h).2⟩,rest⟩
 linarith [show ((edges c (X ∩ U) Z d).card:ℝ)≤ (edges c Y Z d).card by exact_mod_cast card_le_card mono]
end KzRepletePartitionFinite
end
section
namespace KzExactFinishingFinite
open Finset Filter KzRandomSwitcher KzCyclicPrescribed KzCoupling KzReservoir
 KzRandomAbsorber KzDistributive KzAlmostCoverWhp KzRepletePartition
theorem from_reservoirs (n:ℕ) (hn:0 < n) (ξ p δ:ℝ)
   (ξ0:0 < ξ) (p0:0≤ p) (p1:p≤ 1) (δ0:0 < δ)
   (splitGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
   (thinGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (δ/96))*δ*n/2) < 1) :
   ∀ (V₁ W₂ X Z:Finset (Host n)) (A B I:Finset (Fin n)) (w:Fin n ⊕ Host n→Bool)
     (r extra σ α:ℝ) (Q l s:ℕ),
   let D:=rainbowPool w
   let W₃:=bitSet (fun u => w (.inr u))
   Disjoint V₁ W₂→Disjoint (V₁ ∪ W₂) W₃→Disjoint (V₁ ∪ W₂ ∪ W₃) Z →
   Disjoint X V₁→Disjoint A B→Disjoint (A ∪ B) D→I ⊆ A →
   X.card=A.card+B.card+D.card→s≤ A.card→l≤ B.card→0 < B.card→B.card≤ Q →
   (X.card:ℝ)≤ (r+extra)*n→σ*n≤ s →
   (∀ d,ξ*n≤ ((edges (nd n hn) X Z d).card:ℝ)) →
   (1200*(Q:ℝ)+2*(99+2*α*n))*4 < ξ*n/3 →
   4*((B.card:ℝ)+D.card)≤ ξ*n/6 →
   p*X.card+δ*n≤ (l:ℝ)+s→8*(s:ℝ) < p*(ξ*n/6)-δ*n →
   Matchable hn V₁ I r extra σ →
   (∀ u∈X,3*l≤ (W₂.filter (fun v => v ≠ u∧nd n hn u v∈B)).card) →
   Good (nd n hn) α Q w →
   ∃ M,Covers (nd n hn) M X (V₁ ∪ W₂ ∪ W₃ ∪ Z) (A ∪ B ∪ D):=by
 have split:=KzRepletePartitionFinite.split_target n hn ξ ξ0 splitGate
 have thin:=KzRepletePartitionFinite.thin_source n hn p δ p0 p1 δ0 thinGate
 intro V₁ W₂ X Z A B I w r extra σ α Q l s D W₃ d12 d3 dz xv ab abd ia total sa lb bp bq
   xmax surplus rich room loss small retain matchable degree good
 let c:=nd n hn
 have sym:=nd_symm hn
 have two:=nd_two hn
 obtain ⟨Z₁,Z₂,zdis,zall,rez⟩:=split c sym two X Z rich
 have db:Disjoint D B:=(abd.mono_left (subset_union_right (s₁:=A))).symm
 obtain ⟨X₃,T₃,x3sub,t3sub,_,x3size,flex⟩:=good.2 B.card (B.card-l) bp bq X Z₂ B db
   (Nat.sub_le ..) le_rfl (fun d _ => by simpa only [Fintype.card_fin] using room.trans_le (rez d).2)
 change X₃.card=D.card+(B.card-l) at x3size
 let X':=X \ X₃
 have x'size:X'.card=A.card+l:=by
   have:=card_sdiff_add_card_eq_card x3sub
   dsimp [X']; omega
 have prior (d):ξ*n/6≤ ((edges c X' Z₁ d).card:ℝ):=by
   have del:=deletion c sym two X Z₁ X₃ d
   have del':((edges c X Z₁ d).card:ℝ)≤ (edges c X' Z₁ d).card+4*(X₃.card:ℝ):=by exact_mod_cast del
   have len:(X₃.card:ℝ)≤ (D.card:ℝ)+B.card:=by exact_mod_cast (show X₃.card≤ D.card+B.card by omega)
   linarith [(rez d).1]
 have x'x:X' ⊆ X:=sdiff_subset
 obtain ⟨X₂,x2sub,x2size,re2⟩:=thin c sym two X' Z₁ (l+s) (by omega) (by
   push_cast
   linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card x'x)) p0])
 let X₁:=X' \ X₂
 have x1size:X₁.card+s=A.card:=by
   have:=card_sdiff_add_card_eq_card x2sub
   dsimp [X₁]; omega
 have x1x:X₁ ⊆ X:=sdiff_subset.trans x'x
 have first:=matchable X₁ A (xv.mono_left x1x) ia
   ((Nat.cast_le.mpr (card_le_card x1x)).trans xmax) (by
     have eq:(X₁.card:ℝ)+s=A.card:=by exact_mod_cast x1size
     linarith)
 have z1:Z₁ ⊆ Z:=zall ▸ subset_union_left
 have wz:Disjoint W₂ Z₁:=(dz.mono_left ((subset_union_right (s₁:=V₁)).trans subset_union_left)).mono_right z1
 have second (R:Finset (Fin n)) (ra:R ⊆ A) (rs:R.card=s) :=
   KzExactAssembly.prescribed c sym two X₂ Z₁ W₂ R B wz.symm (ab.mono_left ra)
     (fun d _ => by
       have le:=mul_le_mul_of_nonneg_left (prior d) p0
       exact_mod_cast (show 8*(R.card:ℝ) < (edges c X₂ Z₁ d).card by rw [rs]; linarith [re2 d]))
     (fun u hu => by
       have eq:X₂.card-R.card=l:=by omega
       rw [eq]; exact degree u (x'x (x2sub hu)))
 have third (H:Finset (Fin n)) (hb:H ⊆ B) (hs:H.card=B.card-l) :
     ∃ M,Covers c M X₃ (W₃ ∪ Z₂) (D ∪ H):=by
   obtain ⟨M,ok⟩:=flex H hb hs
   exact ⟨M,{ok with targets:=ok.targets.trans t3sub}⟩
 have eq12:X₁ ∪ X₂=X':=by ext u; simp [X₁]; grind
 have d13:Disjoint (X₁ ∪ X₂) X₃:=by rw [eq12]; exact sdiff_disjoint
 have vs:Disjoint V₁ (Z₁ ∪ W₂):=disjoint_union_right.mpr
   ⟨(dz.mono_left (subset_union_left.trans subset_union_left)).mono_right z1,d12⟩
 have vs3:Disjoint (V₁ ∪ (Z₁ ∪ W₂)) (W₃ ∪ Z₂):=by
   apply disjoint_left.mpr
   intro u h k
   simp only [mem_union] at h k
   have zv:u∈V₁ ∪ W₂ ∪ W₃→u ∉ Z:=fun h => disjoint_left.mp dz h
   have v3:u∈V₁ ∪ W₂→u ∉ W₃:=fun h => disjoint_left.mp d3 h
   have zz:u∈Z₁→u ∉ Z₂:=fun h => disjoint_left.mp zdis h
   simp only [mem_union] at zv v3
   grind
 obtain ⟨M,done⟩:=KzExactAssembly.assemble c X₁ X₂ X₃ V₁ (Z₁ ∪ W₂) (W₃ ∪ Z₂) A B D
   sdiff_disjoint d13 vs vs3 ab abd s (B.card-l) x1size (by omega) first
   (fun R ra rs => by simpa only [rs] using second R ra rs) third
 have eqX:X₁ ∪ X₂ ∪ X₃=X:=by rw [eq12]; ext u; simp [X']; grind
 refine ⟨M,{done with sources:=done.sources.trans eqX,targets:=done.targets.trans ?_}⟩
 intro u mem
 simp only [mem_union] at mem ⊢
 grind
end KzExactFinishingFinite
end
section
namespace KzExactBudgetsFinite
open KzExactParameters
theorem budgets (n:ℕ) (hn:0 < n) (a:Rates) (μ u ξ e:ℝ) (v:Valid a μ u ξ)
   (e1:e≤ 1)
   (gs:1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
   (gr:1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
   (gx:1000 < (a.remainder-(a.sample+a.error))*n)
   (gk:1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n):∀ A B D X:ℕ,
     a.middle*n/4≤ (B:ℝ)→(B:ℝ)≤ 2*a.middle*n→(D:ℝ)≤ 2*a.absorber*n →
     X=A+B+D→e*n/2≤ (X:ℝ)→(X:ℝ)≤ e*n →
     let Q:=⌊2*a.middle*n⌋₊
     let l:=⌊a.remainder*n⌋₊
     let s:=⌈a.surplus*n⌉₊
     s≤ A∧l≤ B∧0 < B∧B≤ Q∧120000*(Q:ℝ)≤ (min a.absorber u)^3*n ∧
     (1200*(Q:ℝ)+2*(99+2*a.absorber*n))*4 < ξ*n/3 ∧
     4*((B:ℝ)+D)≤ ξ*n/6∧a.sample*X+a.error*n≤ (l:ℝ)+s ∧
     8*(s:ℝ) < a.sample*(ξ*n/6)-a.error*n∧3*(l:ℝ)≤ a.middle*u*n:=by
 intro A B D X blo bhi dhi total xlo xhi Q l s
 have nn:=Nat.cast_nonneg (α:=ℝ) n
 have np:(0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
 have b0:=v.bpos
 have l0:=v.lpos
 have s0:=v.surplus0
 have qU:(Q:ℝ)≤ 2*a.middle*n:=Nat.floor_le (by positivity)
 have lU:(l:ℝ)≤ a.remainder*n:=Nat.floor_le (by positivity)
 have lL:a.remainder*n < (l:ℝ)+1:=Nat.lt_floor_add_one _
 have sU:(s:ℝ)≤ a.surplus*n+1:=(Nat.ceil_lt_add_one (by positivity)).le
 have tot:(X:ℝ)=A+B+D:=by exact_mod_cast total
 refine ⟨?_,?_,?_,Nat.le_floor bhi,?_,?_,?_,?_,?_,?_⟩
 · exact_mod_cast (show (s:ℝ)≤ A by linarith)
 · exact_mod_cast (show (l:ℝ)≤ B by linarith [mul_le_mul_of_nonneg_right v.lsmall nn])
 · exact_mod_cast (show (0:ℝ) < B by linarith [mul_pos b0 np])
 · linarith [mul_le_mul_of_nonneg_right v.switches nn]
 · linarith
 · linarith [mul_le_mul_of_nonneg_right v.loss nn]
 · have xn:(X:ℝ)≤ n:=xhi.trans ((mul_le_mul_of_nonneg_right e1 nn).trans_eq (one_mul _))
   linarith [mul_le_mul_of_nonneg_left xn v.sample0.le,Nat.cast_nonneg (α:=ℝ) s]
 · linarith
 · linarith [mul_le_mul_of_nonneg_right v.degree nn]
end KzExactBudgetsFinite
end
section
namespace KzExactRequestFinite
open Finset KzCyclicPrescribed KzCoupling KzReservoir KzFinishingLaw
 KzDistributive KzRandomSwitcher KzAlmostCoverWhp KzRandomAbsorber
 KzExactParameters KzExactRequest
theorem realize (n:ℕ) (hn:0 < n) (a:Rates) (P r e ξ μ u:ℝ) (ξ0:0 < ξ) (e1:e≤ 1)
   (v:Valid a μ u ξ) (cap:e≤ r+(P-r/2)*r/256)
   (gs:1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
   (gr:1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
   (gx:1000 < (a.remainder-(a.sample+a.error))*n)
   (gk:1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n)
   (splitGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
   (thinGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (a.error/96))*a.error*n/2) < 1):∀ (V₁:Finset (Host n)) (I:Finset (Fin n)) (b d:Field n),
     Disjoint V₁ (verts b)→Disjoint (V₁ ∪ verts b) (verts d) →
     Disjoint I (rainbowPool b ∪ rainbowPool d)→Disjoint (rainbowPool b) (rainbowPool d) →
     Matchable hn V₁ I r ((P-r/2)*r/256) a.surplus →
     (∀ x,a.middle*u*n≤ ((KzDegrees.available (nd n hn) b x).card:ℝ)) →
     a.middle*n/4≤ ((rainbowPool b).card:ℝ)→((rainbowPool b).card:ℝ)≤ 2*a.middle*n →
     Good (nd n hn) a.absorber ⌊2*a.middle*n⌋₊ d →
     Exact hn (V₁ ∪ verts b ∪ verts d) (I ∪ rainbowPool b ∪ rainbowPool d) e ξ:=by
 have bounds:=KzExactBudgetsFinite.budgets n hn a μ u ξ e v e1 gs gr gx gk
 have finish:=KzExactFinishingFinite.from_reservoirs n hn ξ a.sample a.error
   ξ0 v.sample0.le v.sample1 v.error0 splitGate thinGate
 intro V₁ I b d vb vd ib bd first degree blo bhi good X Z G xv zv _ included cards xlo xhi rich
 let B:=rainbowPool b
 let D:=rainbowPool d
 let A:=G \ (B ∪ D)
 have bdu:B ∪ D ⊆ G:=by
   intro x hx
   apply included
   rcases mem_union.mp hx with h|h
   exacts [mem_union_left _ (mem_union_right _ h),mem_union_right _ h]
 have ab:Disjoint A B:=(sdiff_disjoint (t:=G) (s:=B ∪ D)).mono_right subset_union_left
 have ad:Disjoint A D:=(sdiff_disjoint (t:=G) (s:=B ∪ D)).mono_right subset_union_right
 have ia:I ⊆ A:=fun x hx => Finset.mem_sdiff.mpr
   ⟨included (mem_union_left _ (mem_union_left _ hx)),disjoint_left.mp ib hx⟩
 have all:A ∪ B ∪ D=G:=by ext x; simp only [A,mem_union,Finset.mem_sdiff]; grind
 have tot:X.card=A.card+B.card+D.card:=by rw [cards,← all,card_union_of_disjoint (disjoint_union_left.mpr ⟨ad,bd⟩),card_union_of_disjoint ab]
 have dd:(D.card:ℝ)≤ 2*a.absorber*n:=by simpa only [Fintype.card_fin] using good.1
 obtain ⟨sa,lb,bp,bq,_,large,loss,sz,ret,deg⟩:=bounds A.card B.card D.card X.card blo bhi dd tot xlo xhi
 have lim:=xhi.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
 have dg (x:Host n):(verts b).filter (fun y => y ≠ x∧nd n hn x y∈B) =
     KzDegrees.available (nd n hn) b x:=by ext y; simp [verts,bitSet,B,rainbowPool,KzDegrees.available]; tauto
 obtain ⟨M,h⟩:=finish V₁ (verts b) X Z A B I d r ((P-r/2)*r/256) a.surplus a.absorber
   ⌊2*a.middle*n⌋₊ ⌊a.remainder*n⌋₊ ⌈a.surplus*n⌉₊ vb vd zv.symm
   (xv.mono_right (subset_union_left.trans subset_union_left)) ab (disjoint_union_left.mpr ⟨ad,bd⟩)
   ia tot sa lb bp bq lim (Nat.le_ceil _) rich large loss sz ret first
   (fun x _ => by rw [dg]; exact_mod_cast deg.trans (degree x)) good
 exact ⟨M,all ▸ h⟩
end KzExactRequestFinite
end
section
namespace KzRandomAbsorberFinite
open Finset KzReservoir KzRandomSwitcher KzRandomAbsorber KzCoupling
theorem failure {n:ℕ} (hn:0 < n) (η μ:ℝ)
   (η0:0≤ η) (μ0:0≤ μ) (η1:η≤ 1) (μ1:μ≤ 1) (Q:ℕ)
   (budget:120000*(Q:ℝ)≤ (min η μ)^3*n)
   (large:24000≤ (min η μ)^3*n) :
   mass (rates η μ) (fun w => ¬Good (nd n hn) η Q w) ≤
     (2*(n:ℝ)+1)^2*Real.exp (1-(min η μ)^3*n/12)+2*Real.exp (-η*n/4):=by
 let p:=min η μ
 have p0:0≤ p:=le_min η0 μ0
 have p1:p≤ 1:=(min_le_left _ _).trans η1
 have pe:p^3≤ η :=
   (by simpa using (pow_le_pow_of_le_one p0 p1 (by decide:1≤ 3)):p^3≤ p).trans (min_le_left _ _)
 have room:12*(Q:ℝ)≤ η*n:=by
   have h:=mul_le_mul_of_nonneg_right pe (Nat.cast_nonneg (α:=ℝ) n)
   change 120000*(Q:ℝ)≤ p^3*n at budget
   linarith only [budget,h,Nat.cast_nonneg (α:=ℝ) Q]
 have f:=failure_estimate (nd n hn) (nd_symm hn) (nd_two hn) η μ η0 μ0 η1 μ1 Q
   (by simpa only [Fintype.card_fin] using room)
 have sw:=failure_bound (nd n hn) (nd_symm hn) (nd_two hn) p0 p1 99 (1200*Q) (301*Q)
 have gate:((301*Q+2*(1200*Q)+10*99+5:ℕ):ℝ)≤ p^3*n/12:=by
   push_cast
   linarith
 have bound:=exp_rate p0 p1 _ _ gate
 simp only [Fintype.card_fin] at f sw
 have sw':=sw.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg ((2*n+1:ℕ):ℝ)))
 push_cast at sw'
 exact f.trans (by linarith only [sw'])
end KzRandomAbsorberFinite
end
section
namespace KzExactProbabilityFinite
open Finset KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
 KzRandomAbsorber KzRandomSwitcher KzAlmostCoverWhp KzExactParameters KzExactRequest
private theorem combine {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (A B C D E F:Ω→Prop) (works:∀ w,A w→B w→C w→D w→E w→F w) :
   prob ρ (fun w => ¬F w)≤ prob ρ (fun w => ¬A w)+prob ρ (fun w => ¬B w)+
     prob ρ (fun w => ¬C w)+prob ρ (fun w => ¬D w)+prob ρ (fun w => ¬E w):=by
 classical
 unfold prob
 simp only [← sum_add_distrib]
 apply sum_le_sum
 intro w _
 by_cases a:A w <;> by_cases b:B w <;> by_cases c:C w <;> by_cases d:D w <;> by_cases e:E w <;>
   by_cases f:F w <;> simp_all <;> linarith [nn w]
theorem partitioned (n:ℕ) (hn:0 < n) (a:Rates) (P r e ξ μ u B:ℝ)
   (ξ0:0 < ξ) (e1:e≤ 1) (μ1:μ≤ 1) (u0:0 < u) (u1:u≤ 1)
   (v:Valid a μ u ξ) (cap:e≤ r+(P-r/2)*r/256)
   (gs:1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
   (gr:1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
   (gx:1000 < (a.remainder-(a.sample+a.error))*n)
   (gk:1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n)
   (splitGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
   (thinGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (a.error/96))*a.error*n/2) < 1)
   (absorberGate:24000≤ (min a.absorber u)^3*n)
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (C:Ω→Fin n→Bool) (f b d:Ω→Field n)
   (bl:HasLaw ρ b (rates a.middle u)) (dl:HasLaw ρ d (rates a.absorber u))
   (db:∀ w,Disjoint (bitSet (V w) ∪ verts (f w)) (verts (b w)))
   (dd:∀ w,Disjoint (bitSet (V w) ∪ verts (f w) ∪ verts (b w)) (verts (d w)))
   (cp:∀ w,Disjoint (bitSet (C w) ∪ rainbowPool (f w)) (rainbowPool (b w) ∪ rainbowPool (d w)))
   (bsep:∀ w,Disjoint (rainbowPool (b w)) (rainbowPool (d w)))
   (matchable:prob ρ (fun w => ¬Matchable hn (bitSet (V w) ∪ verts (f w))
     (bitSet (C w) ∪ rainbowPool (f w)) r ((P-r/2)*r/256) a.surplus)≤ B) :
   prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (f w) ∪ verts (b w) ∪ verts (d w))
     (bitSet (C w) ∪ rainbowPool (f w) ∪ rainbowPool (b w) ∪ rainbowPool (d w)) e ξ) ≤
     B+(2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8))+2*Real.exp (-a.middle*n/4)+
       ((2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4)):=by
 have α1:a.absorber≤ 1:=by linarith [v.free,v.bpos]
 have β1:a.middle≤ 1:=by linarith [v.free,v.apos]
 have ready:=KzExactRequestFinite.realize n hn a P r e ξ μ u ξ0 e1 v cap gs gr gx gk splitGate thinGate
 let M (w:Ω):=Matchable hn (bitSet (V w) ∪ verts (f w)) (bitSet (C w) ∪ rainbowPool (f w))
   r ((P-r/2)*r/256) a.surplus
 let G (w:Field n):=∀ x,a.middle*u*n≤ ((KzDegrees.available (nd n hn) w x).card:ℝ)
 let L (w:Field n):=a.middle*n/4≤ ((rainbowPool w).card:ℝ)
 let H (w:Field n):=((rainbowPool w).card:ℝ)≤ 2*a.middle*n
 let Q:=⌊2*a.middle*n⌋₊
 let A:=Good (nd n hn) a.absorber Q
 have dg:=KzDegrees.degrees_failure (nd n hn) (nd_two hn) a.middle u v.bpos.le u0.le β1 u1
 have dg':prob ρ (fun w => ¬G (b w))≤ (2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8)):=by
   rw [bl (fun z => ¬G z)]
   simpa [G,not_forall,not_le] using dg
 have sz:=size_tails (K:=Fin n) (V:=Host n) a.middle u v.bpos.le u0.le β1 u1
 simp only [Fintype.card_fin] at sz
 have lo:prob ρ (fun w => ¬L (b w))≤ Real.exp (-a.middle*n/4):=by
   rw [bl (fun z => ¬L z)]; simpa [L] using sz.1
 have hi:prob ρ (fun w => ¬H (b w))≤ Real.exp (-a.middle*n/4):=by
   rw [bl (fun z => ¬H z)]; simpa [H] using sz.2
 have qU:(Q:ℝ)≤ 2*a.middle*n:=Nat.floor_le (by have:=v.bpos; positivity)
 have aa:prob ρ (fun w => ¬A (d w)) ≤
     (2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4):=by
   rw [dl (fun z => ¬A z)]
   apply KzRandomAbsorberFinite.failure hn a.absorber u v.apos.le u0.le α1 u1 Q _ absorberGate
   linarith only [qU,mul_le_mul_of_nonneg_right v.switches (Nat.cast_nonneg (α:=ℝ) n)]
 have combined:=combine ρ nn M (fun w => G (b w)) (fun w => L (b w)) (fun w => H (b w))
   (fun w => A (d w)) _ (fun w => ready _ _ _ _ (db w) (dd w) (cp w) (bsep w))
 exact combined.trans (by linarith only [matchable,dg',lo,hi,aa])
end KzExactProbabilityFinite
end
section
namespace KzNibbleFinite
open KzNibbleIteration KzNibbleSchedule KzNibbleScaling Finset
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
namespace KzFinishingEstimateFinite
open Finset KzReservoir KzCoupling KzRandomSwitcher KzCyclicPrescribed KzFinishingLaw
open KzNibblePolynomialMargin
noncomputable def error (n:ℕ) (p η μ β t ζ:ℝ) (a:ℕ):ℝ :=
 (2*(n:ℝ)+1)*(4*Real.exp ((ζ^3/54)/96-(ζ^3/54)^2*(2*n+1)/576))+
 (64*(2*(n:ℝ)+1)^3)^2/((⌊β*n⌋₊:ℝ)*(p/2)^2*a)^4+
 (2*(n:ℝ)+1)*(2*Real.exp (-(η*μ*n)/8))+2*Real.exp (-t^2*n)
theorem finishing {n:ℕ} (hn:0 < n) (p r η μ β t ζ:ℝ)
   (p0:0 < p) (p1:p≤ 1) (r0:0 < r) (r1:r < 1)
   (η0:0≤ η) (η1:η≤ 1) (μ0:0≤ μ) (μ1:μ≤ 1)
   (β0:0 < β) (β1:β≤ 1) (t0:0≤ t) (t1:t≤ 1)
   (ζ0:0 < ζ) (ζ1:ζ≤ 1/8) (ζγ:ζ≤ tolerance (r^2/5) (β/20)/20)
   (ζβ:ζ≤ β/10) (ζr:ζ≤ (1-r)/2)
   (rounding:2≤ β*n) (room:10≤ ζ*n) (cubic:18≤ ζ^3*n)
   (large:72*(6:ℝ)^4≤ (tolerance (r^2/5) (β/20))^3*(5*n+2))
   {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (w₁ w₂:Ω→Host n→Bool) (d:Ω→Fin n→Bool) (w₀:Ω→Fin n ⊕ Host n→Bool)
   (law₁:HasLaw ρ w₁ (fun _ => p)) (law₂:HasLaw ρ w₂ (fun _ => r/2))
   (lawD:HasLaw ρ d (fun _ => r)) (law₀:HasLaw ρ w₀ (rates η μ))
   (dt:∀ w,Disjoint (bitSet (w₁ w)) (bitSet (w₂ w)))
   (dt₀:∀ w,Disjoint (bitSet (w₁ w) ∪ bitSet (w₂ w)) (bitSet (fun u => w₀ w (.inr u))))
   (dc:∀ w,Disjoint (bitSet (d w)) (rainbowPool (w₀ w)))
   (a cap slack:ℕ) (a0:0 < a) (aU:a≤ ⌊r*n⌋₊+1)
   (size:32*(cap:ℝ)≤ p*a) (deg:3*(⌊β*n⌋₊:ℝ)≤ η*μ*n)
   (budget:(r+η+4*t)*n+(⌊β*n⌋₊:ℝ)≤ (⌊r*n⌋₊:ℝ)+slack) :
   prob ρ (fun w => ¬completes hn
     (bitSet (w₁ w) ∪ bitSet (w₂ w) ∪ bitSet (fun u => w₀ w (.inr u)))
     (bitSet (d w) ∪ rainbowPool (w₀ w)) ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack)≤ error n p η μ β t ζ a:=by
 classical
 have palette:Cylinders univ ρ (fun w => bitSet (d w)) r:=by
   intro s
   have eq:=lawD (fun z => s ⊆ bitSet z)
   have right:mass (fun _ => r) (fun z:Fin n→Bool => s ⊆ bitSet z)=r^s.card:=by
     apply Eq.trans _ (bit_cylinders (A:=Fin n) r s)
     unfold mass
     apply sum_congr rfl
     intro z _
     by_cases e:s ⊆ bitSet z <;> simp [e,weight,bitMass]
   apply Eq.trans _ (eq.trans right)
   unfold prob
   apply sum_congr rfl
   intro w _
   by_cases e:s ⊆ bitSet (d w) <;> simp [e]
 have b0:0 < ⌊β*n⌋₊:=Nat.floor_pos.mpr (by linarith only [rounding])
 have bound:=cyclic_finishing_bound hn ρ nn w₁ w₀ (fun w => bitSet (w₂ w)) (fun w => bitSet (d w))
   p r η μ t p0 p1 r0.le r1.le η0 μ0 η1 μ1 t0 t1 law₁ law₀ palette
   ⌊r*n⌋₊ cap a ⌊β*n⌋₊ slack a0 b0 aU size deg budget dt dt₀ dc
 have middle:=KzMiddleReservoirFinite.failure r β ζ r0 r1 β0 β1 ζ0 ζ1 ζγ ζβ ζr
   hn room cubic large ρ nn w₂ d law₂ lawD
 unfold error
 push_cast at bound middle
 exact bound.trans (by linarith only [middle])
end KzFinishingEstimateFinite
end
section
namespace KzFinishingReservoirFinite
open Finset Filter KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed KzThinning
private theorem masked_sub {A:Type*} [Fintype A] [DecidableEq A] (b:Bool) (x y:A→Bool) :
   bitSet (masked b x y) ⊆ bitSet x:=by
 intro i hi
 exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
theorem finishing {n:ℕ} (hn:0 < n) (P r g μ η α β t ζ:ℝ)
   (p1:P≤ 1) (r0:0 < r) (r1:r < 1) (roomP:r/2 < P)
   (η0:0 < η) (ηg:η≤ g) (g1:g≤ 1) (μ0:0 < μ) (μ1:μ≤ 1)
   (α0:0 < α) (β0:0 < β) (β1:β≤ 1) (t0:0 < t) (t1:t≤ 1)
   (ζ0:0 < ζ) (ζ1:ζ≤ 1/8)
   (ζγ:ζ≤ KzNibblePolynomialMargin.tolerance (r^2/5) (β/20)/20)
   (ζβ:ζ≤ β/10) (ζr:ζ≤ (1-r)/2)
   (rounding:2≤ β*n) (room:10≤ ζ*n) (cubic:18≤ ζ^3*n)
   (large:72*(6:ℝ)^4≤ (KzNibblePolynomialMargin.tolerance (r^2/5) (β/20))^3*(5*n+2)):∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),
     (∀ ω,0≤ ρ ω)→∀ (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool)
       (W:Ω→Fin n ⊕ Host n→Bool),
     HasLaw ρ V (fun _ => P)→HasLaw ρ D (fun _ => r)→HasLaw ρ W (rates g μ) →
     (∀ ω,Disjoint (bitSet (V ω)) (bitSet (fun u => W ω (.inr u)))) →
     (∀ ω,Disjoint (bitSet (D ω)) (rainbowPool (W ω))) →
     ∀ a cap slack:ℕ,α*n≤ a→a≤ ⌊r*n⌋₊+1→32*(cap:ℝ)≤ (P-r/2)*a →
       3*(⌊β*n⌋₊:ℝ)≤ η*μ*n→(r+η+4*t)*n+(⌊β*n⌋₊:ℝ)≤ (⌊r*n⌋₊:ℝ)+slack →
       prob ρ (fun ω => ¬completes hn
         (bitSet (V ω) ∪ bitSet (fun u => W ω (.inr u))) (bitSet (D ω) ∪ rainbowPool (W ω))
         ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack)≤ KzFinishingEstimateFinite.error n (P-r/2) η μ β t ζ a:=by
 classical
 have P0:0 < P:=by linarith
 have g0:0 < g:=η0.trans_le ηg
 let x:=(r/2)/P
 let y:=η/g
 have x0:0≤ x:=by dsimp [x]; positivity
 have x1:x≤ 1:=(div_le_iff₀ P0).mpr (by linarith)
 have y0:0≤ y:=by dsimp [y]; positivity
 have y1:y≤ 1:=(div_le_iff₀ g0).mpr (by linarith)
 have px:P*x=r/2:=by dsimp [x]; field_simp
 have gy:g*y=η:=by dsimp [y]; field_simp
 intro Ω _ ρ nn V D W vl dl wl Vdis Ddis a cap slack aL aU small deg budget
 let A:=Host n
 let B:=Fin n ⊕ A
 let Ω₁:=Ω × (A→Bool)
 let p₁ (_:A):=x
 let p₂:B→ℝ:=rates y 1
 let ρ₁:=extend ρ p₁
 let ρ₂:=extend ρ₁ p₂
 let v₁ (w:Ω₁):=masked false (V w.1) w.2
 let v₂ (w:Ω₁):=masked true (V w.1) w.2
 have l₁:HasLaw ρ₁ v₁ (fun _ => P-r/2):=by
   simpa [v₁,ρ₁,p₁,mul_sub,px] using thin_law ρ V (fun _ => P) p₁ vl false
 have l₂:HasLaw ρ₁ v₂ (fun _ => r/2):=by
   simpa [v₂,ρ₁,p₁,px] using thin_law ρ V (fun _ => P) p₁ vl true
 let w₀ (w:Ω₁ × (B→Bool)):=masked true (W w.1.1) w.2
 have l₀:HasLaw ρ₂ w₀ (rates η μ):=by
   have l:=thin_law ρ₁ (fun w:Ω₁ => W w.1) (rates g μ) p₂ (lift_law ρ p₁ W _ wl) true
   have eq:(fun i:B => rates g μ i*(if true then p₂ i else 1-p₂ i))=rates η μ:=by
     funext i; cases i <;> simp [p₂,rates,gy]
   rw [eq] at l
   exact l
 have nn₁ (w:Ω₁):0≤ ρ₁ w:=mul_nonneg (nn _) (weight_nonneg p₁ (fun _ => x0) (fun _ => x1) _)
 have nn₂ (w:Ω₁ × (B→Bool)):0≤ ρ₂ w:=mul_nonneg (nn₁ _)
   (weight_nonneg p₂ (fun i => by cases i <;> first | exact y0 | exact zero_le_one)
     (fun i => by cases i <;> first | exact y1 | exact le_rfl) _)
 have vs (w:Ω₁):bitSet (v₁ w) ∪ bitSet (v₂ w) ⊆ bitSet (V w.1) :=
   union_subset (masked_sub false _ _) (masked_sub true _ _)
 have ws (w:Ω₁ × (B→Bool)):bitSet (fun u:A => w₀ w (.inr u)) ⊆ bitSet (fun u => W w.1.1 (.inr u)) :=
   fun u hu => mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hu).2).1⟩
 have cs (w:Ω₁ × (B→Bool)):rainbowPool (w₀ w) ⊆ rainbowPool (W w.1.1) :=
   fun d hd => mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hd).2).1⟩
 have dis (w:Ω₁ × (B→Bool)):Disjoint (bitSet (v₁ w.1)) (bitSet (v₂ w.1)):=by
   apply disjoint_left.mpr
   intro i hi hj
   have h:=(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).2
   have q:=(Bool.and_eq_true_iff.mp (mem_filter.mp hj).2).2
   cases e:w.1.2 i <;> simp [e] at h q
 have smallWorld:=KzFinishingEstimateFinite.finishing hn (P-r/2) r η μ β t ζ
   (by linarith) (by linarith) r0 r1 η0.le (ηg.trans g1) μ0.le μ1 β0 β1 t0.le t1
   ζ0 ζ1 ζγ ζβ ζr rounding room cubic large ρ₂ nn₂ (fun w => v₁ w.1) (fun w => v₂ w.1) (fun w => D w.1.1) w₀
   (lift_law ρ₁ p₂ v₁ _ l₁) (lift_law ρ₁ p₂ v₂ _ l₂)
   (lift_law ρ₁ p₂ _ _ (lift_law ρ p₁ D _ dl)) l₀ dis
   (fun w => (Vdis _).mono (vs _) (ws w)) (fun w => (Ddis _).mono_right (cs w))
   a cap slack (by exact_mod_cast ((show (0:ℝ) < α*n by positivity).trans_le aL)) aU small deg budget
 let Fail (ω:Ω):=¬completes hn (bitSet (V ω) ∪ bitSet (fun u => W ω (.inr u)))
   (bitSet (D ω) ∪ rainbowPool (W ω)) ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack
 have transfer:prob ρ Fail=prob ρ₂ (fun w => Fail w.1.1) :=
   ((marginal ρ₁ p₂ (fun w => Fail w.1)).trans (marginal ρ p₁ Fail)).symm
 change prob ρ Fail≤ KzFinishingEstimateFinite.error n (P-r/2) η μ β t ζ a
 rw [transfer]
 apply le_trans (prob_mono ρ₂ nn₂ ?_) smallWorld
 intro w fail ok
 apply fail
 intro U C clean reserve surplus sz
 have targets:=union_subset_union (vs w.1) (ws w)
 obtain ⟨M,G,sub,cov⟩:=ok U C (clean.mono_right targets)
   ((union_subset_union (Subset.rfl (s:=bitSet (D w.1.1))) (cs w)).trans reserve) surplus sz
 exact ⟨M,G,sub,{cov with targets:=cov.targets.trans targets}⟩
end KzFinishingReservoirFinite
end
section
namespace KzAlmostCoverFinite
open Finset KzCoupling KzReservoir KzRandomSwitcher KzDistributive
 KzFinishingLaw KzCyclicPrescribed KzAlmostCoverWhp
theorem cyclic_almost_cover {n:ℕ} (hn:0 < n) (P r g μ σ ζ:ℝ)
   (p1:P≤ 1) (r0:0 < r) (r1:r < 1) (room:r/2 < P)
   (g0:0 < g) (g1:g≤ 1) (μ0:0 < μ) (μ1:μ≤ 1) (σ0:0 < σ) :
   let extra:=(P-r/2)*r/256
   let η:=min (g/2) (σ/4)
   let β:=min (η*μ/6) (min (extra/4) (σ/8))
   let t:=min (1/2:ℝ) (σ/16)
   0 < ζ→ζ≤ 1/8→ζ≤ KzNibblePolynomialMargin.tolerance (r^2/5) (β/20)/20 →
   ζ≤ β/10→ζ≤ (1-r)/2→2≤ β*n→10≤ ζ*n→18≤ ζ^3*n →
   72*(6:ℝ)^4≤ (KzNibblePolynomialMargin.tolerance (r^2/5) (β/20))^3*(5*n+2) →
   8≤ extra*n→8≤ σ*n →
   ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w) →
     ∀ (V:Ω→Host n→Bool) (D:Ω→Fin n→Bool) (W:Ω→Fin n ⊕ Host n→Bool),
     HasLaw ρ V (fun _ => P)→HasLaw ρ D (fun _ => r)→HasLaw ρ W (rates g μ) →
     (∀ w,Disjoint (bitSet (V w)) (bitSet (fun u => W w (.inr u)))) →
     (∀ w,Disjoint (bitSet (D w)) (rainbowPool (W w))) →
     prob ρ (fun w => ¬Matchable hn (bitSet (V w) ∪ bitSet (fun u => W w (.inr u)))
       (bitSet (D w) ∪ rainbowPool (W w)) r extra σ) ≤
     KzFinishingEstimateFinite.error n (P-r/2) η μ β t ζ ⌈(r/2)*n⌉₊:=by
 intro extra η β t ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large extran σn
 have η0:0 < η:=lt_min (by positivity) (by positivity)
 have β0:0 < β:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
 have t0:0 < t:=lt_min (by norm_num) (by positivity)
 have ηg:η≤ g/2:=min_le_left ..
 have ησ:η≤ σ/4:=min_le_right ..
 have βη:β≤ η*μ/6:=min_le_left ..
 have βextra:β≤ extra/4:=(min_le_right ..).trans (min_le_left ..)
 have βσ:β≤ σ/8:=(min_le_right ..).trans (min_le_right ..)
 have tσ:t≤ σ/16:=min_le_right ..
 have t1:t≤ 1:=(min_le_left ..).trans (by norm_num:(1/2:ℝ)≤ 1)
 have β1:β≤ 1:=by
   have η1:η≤ 1:=ηg.trans (by linarith only [g1])
   have prod:=mul_le_mul η1 μ1 μ0.le (by norm_num:(0:ℝ)≤ 1)
   linarith only [βη,prod]
 intro Ω _ ρ nn V D W vlaw dlaw wlaw vd dd
 let a:=⌈(r/2)*n⌉₊
 let cap:=⌈2*extra*n⌉₊
 let slack:=⌊σ*n⌋₊
 let q:=⌊r*n⌋₊
 let b:=⌊β*n⌋₊
 have nr:0≤ (n:ℝ):=Nat.cast_nonneg _
 have aL:r/2*n≤ a:=Nat.le_ceil _
 have qL:r*n < (q:ℝ)+1:=Nat.lt_floor_add_one _
 have enough:a≤ q+1:=Nat.ceil_le.mpr (by push_cast; linarith [mul_nonneg r0.le nr])
 have bU:(b:ℝ)≤ β*n:=Nat.floor_le (by positivity)
 have cL:2*extra*n≤ cap:=Nat.le_ceil _
 have cU:(cap:ℝ)≤ 2*extra*n+1:=(Nat.ceil_lt_add_one (by positivity)).le
 have sL:σ*n < (slack:ℝ)+1:=Nat.lt_floor_add_one _
 have sU:(slack:ℝ)≤ σ*n:=Nat.floor_le (by positivity)
 have size:32*(cap:ℝ)≤ (P-r/2)*a:=by
   have lower:=mul_le_mul_of_nonneg_left aL (sub_nonneg.mpr room.le)
   have eq:(P-r/2)*(r/2*n)=128*extra*n:=by dsimp [extra]; ring
   linarith
 have deg:3*(b:ℝ)≤ η*μ*n:=by linarith [mul_le_mul_of_nonneg_right βη nr]
 have budget:(r+η+4*t)*n+b≤ (q:ℝ)+slack:=by
   linarith [mul_le_mul_of_nonneg_right ησ nr,mul_le_mul_of_nonneg_right tσ nr,mul_le_mul_of_nonneg_right βσ nr]
 have cover:=KzFinishingReservoirFinite.finishing hn P r g μ η (r/2) β t ζ
   p1 r0 r1 room η0 (by linarith only [ηg,g0]) g1 μ0 μ1 (by positivity) β0 β1 t0 t1
   ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large ρ nn V D W vlaw dlaw wlaw vd dd a cap slack aL enough size deg budget
 apply le_trans (prob_mono ρ nn ?_) cover
 intro ω fail ok
 apply fail
 intro U C dis reserve us cs
 apply ok U C dis reserve
 · exact_mod_cast (show (U.card:ℝ)+slack≤ C.card by linarith)
 · change U.card+b≤ q+cap
   exact_mod_cast (show (U.card:ℝ)+b≤ q+cap by linarith [mul_le_mul_of_nonneg_right βextra nr])
end KzAlmostCoverFinite
end
section
namespace KzTripleSplit
open Finset KzCoupling KzFinishingLaw KzThinning KzReservoir
abbrev World (Ω A:Type*):=(Ω × (A→Bool)) × (A→Bool)
structure Partition {A:Type*} (x f b d:A→Bool):Prop where
 union:∀ i,x i=(f i || b i || d i)
 fb:∀ i,f i=true→b i=false
 fd:∀ i,f i=true→d i=false
 bd:∀ i,b i=true→d i=false
theorem project {A J:Type*} [Fintype J] [DecidableEq J] {x f b d:A→Bool}
   (h:Partition x f b d) (j:J→A) :
   let X:=bitSet (x ∘ j)
   let F:=bitSet (f ∘ j)
   let B:=bitSet (b ∘ j)
   let D:=bitSet (d ∘ j)
   F ∪ B ∪ D=X∧Disjoint F B∧Disjoint (F ∪ B) D:=by
 dsimp only
 constructor
 · ext i
   simp [bitSet,h.union,or_assoc]
 constructor
 · apply disjoint_left.mpr
   intro i hi hj
   have hf:=(mem_filter.mp hi).2
   have hb:=(mem_filter.mp hj).2
   exact Bool.noConfusion ((h.fb (j i) hf).symm.trans hb)
 · apply disjoint_left.mpr
   intro i hi hj
   have hd:=(mem_filter.mp hj).2
   rcases mem_union.mp hi with hf|hb
   · exact Bool.noConfusion ((h.fd (j i) (mem_filter.mp hf).2).symm.trans hd)
   · exact Bool.noConfusion ((h.bd (j i) (mem_filter.mp hb).2).symm.trans hd)
theorem split {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
   (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w) (x:Ω→A→Bool)
   (q F B D:A→ℝ) (f0:∀ i,0 < F i) (b0:∀ i,0≤ B i) (d0:∀ i,0≤ D i)
   (sum:∀ i,F i+B i+D i=q i) (law:HasLaw ρ x q) :
   ∃ (ρ':World Ω A→ℝ) (f b d:World Ω A→A→Bool),
     (∀ w,0≤ ρ' w)∧(∀ E,prob ρ' (fun w => E w.1.1)=prob ρ E) ∧
     HasLaw ρ' f F∧HasLaw ρ' b B∧HasLaw ρ' d D ∧
     ∀ w,Partition (x w.1.1) (f w) (b w) (d w):=by
 let s i:=D i/q i
 let t i:=B i/(F i+B i)
 have q0 i:0 < q i:=by linarith [sum i,f0 i,b0 i,d0 i]
 have fb0 i:0 < F i+B i:=add_pos_of_pos_of_nonneg (f0 i) (b0 i)
 have s0 i:0≤ s i:=div_nonneg (d0 i) (q0 i).le
 have s1 i:s i≤ 1:=(div_le_one (q0 i)).mpr (by linarith [sum i,fb0 i])
 have t0 i:0≤ t i:=div_nonneg (b0 i) (fb0 i).le
 have t1 i:t i≤ 1:=(div_le_one (fb0 i)).mpr (by linarith [f0 i])
 have ds i:q i*s i=D i:=by dsimp [s]; field_simp [(q0 i).ne']
 have rem i:q i*(1-s i)=F i+B i:=by rw [mul_sub,ds,mul_one]; linarith [sum i]
 have bt i:(F i+B i)*t i=B i:=by dsimp [t]; field_simp [(fb0 i).ne']
 have ft i:(F i+B i)*(1-t i)=F i:=by rw [mul_sub,bt,mul_one]; ring
 let ρ₁:=extend ρ s
 let ρ₂:=extend ρ₁ t
 let left (w:Ω × (A→Bool)):=masked false (x w.1) w.2
 let right (w:Ω × (A→Bool)):=masked true (x w.1) w.2
 have l:HasLaw ρ₁ left (fun i => F i+B i):=by
   simpa only [Bool.false_eq_true,↓reduceIte,rem] using thin_law ρ x q s law false
 have r:HasLaw ρ₁ right D:=by
   simpa only [↓reduceIte,ds] using thin_law ρ x q s law true
 refine ⟨ρ₂,(fun w => masked false (left w.1) w.2),(fun w => masked true (left w.1) w.2),
   (fun w => right w.1),?_,?_,?_,?_,lift_law ρ₁ t right D r,?_⟩
 · exact fun w => mul_nonneg (mul_nonneg (nn _) (weight_nonneg s s0 s1 _)) (weight_nonneg t t0 t1 _)
 · exact fun E => (marginal ρ₁ t (fun w => E w.1)).trans (marginal ρ s E)
 · simpa only [Bool.false_eq_true,↓reduceIte,ft] using thin_law ρ₁ left (fun i => F i+B i) t l false
 · simpa only [↓reduceIte,bt] using thin_law ρ₁ left (fun i => F i+B i) t l true
 · intro w
   constructor <;> intro i <;> dsimp [left,right,masked] <;>
     cases x w.1.1 i <;> cases w.1.2 i <;> cases w.2 i <;> decide
end KzTripleSplit
end
section
namespace KzCaseAFinishingFinite
open Finset KzCoupling KzFinishingLaw KzReservoir KzCyclicPrescribed
 KzExactParameters KzExactRequest KzTripleSplit
private theorem parts {J:Type*} [DecidableEq J] (M R F B D:Finset J)
   (apart:Disjoint M R) (all:F ∪ B ∪ D=R) (fb:Disjoint F B) (fd:Disjoint (F ∪ B) D) :
   Disjoint M F∧Disjoint (M ∪ F) B∧Disjoint (M ∪ F ∪ B) D ∧
     Disjoint (M ∪ F) (B ∪ D)∧Disjoint B D∧M ∪ F ∪ B ∪ D=M ∪ R:=by
 rw [← all] at apart ⊢
 simp only [disjoint_union_left,disjoint_union_right] at apart fd ⊢
 simp only [union_assoc]
 tauto
theorem cyclic_finishing {n:ℕ} (hn:0 < n) (a:Rates) (P r e μ ξ ζ:ℝ)
   (p1:P≤ 1) (r0:0 < r) (r1:r < 1) (capacity:r/2 < P)
   (cap:e≤ r+(P-r/2)*r/256) (e1:e≤ 1) (μ0:0 < μ) (μ1:μ≤ 1) (ξ0:0 < ξ)
   (v:Valid a μ (μ/3) ξ)
   (gs:1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
   (gr:1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
   (gx:1000 < (a.remainder-(a.sample+a.error))*n)
   (gk:1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n)
   (splitGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
   (thinGate:4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (a.error/96))*a.error*n/2) < 1)
   (absorberGate:24000≤ (min a.absorber (μ/3))^3*n) :
   let u:=μ/3
   let g:=μ-a.absorber-a.middle
   let η:=min (g/2) (a.surplus/4)
   let β:=min (η*u/6) (min (((P-r/2)*r/256)/4) (a.surplus/8))
   let t:=min (1/2:ℝ) (a.surplus/16)
   0 < ζ→ζ≤ 1/8→ζ≤ KzNibblePolynomialMargin.tolerance (r^2/5) (β/20)/20 →
   ζ≤ β/10→ζ≤ (1-r)/2→2≤ β*n→10≤ ζ*n→18≤ ζ^3*n →
   72*(6:ℝ)^4≤ (KzNibblePolynomialMargin.tolerance (r^2/5) (β/20))^3*(5*n+2) →
   8≤ ((P-r/2)*r/256)*n→8≤ a.surplus*n →
   ∀ {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w) →
     ∀ (V:Ω→Host n→Bool) (C:Ω→Fin n→Bool) (W:Ω→Field n),
     HasLaw ρ V (fun _ => P)→HasLaw ρ C (fun _ => r)→HasLaw ρ W (rates μ μ) →
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) →
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) →
     prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ) ≤
     KzFinishingEstimateFinite.error n (P-r/2) η u β t ζ ⌈(r/2)*n⌉₊+
       (2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8))+2*Real.exp (-a.middle*n/4)+
       ((2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4)):=by
 intro u g η β t ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large extran σn Ω _ ρ nn V C W vl cl wl vd cd
 have u0:0 < u:=by dsimp [u]; positivity
 have u1:u≤ 1:=by dsimp [u]; linarith only [μ1]
 have g0:0 < g:=by dsimp [g]; linarith only [v.free]
 have g1:g≤ 1:=by dsimp [g]; linarith only [μ1,v.apos,v.bpos]
 let J:=Fin n ⊕ Host n
 let Ω':=World Ω J
 obtain ⟨ρ',f,b,d,nn',marg,fl,bl,dl,ps⟩ :=
   KzTripleSplit.split ρ nn W (rates μ μ) (rates g u) (rates a.middle u) (rates a.absorber u)
   (fun i => by cases i <;> first | exact g0 | exact u0)
   (fun i => by cases i <;> first | exact v.bpos.le | exact u0.le)
   (fun i => by cases i <;> first | exact v.apos.le | exact u0.le)
   (fun i => by
     cases i with
     | inl _ => change (μ-a.absorber-a.middle)+a.middle+a.absorber=μ; ring
     | inr _ => change μ/3+μ/3+μ/3=μ; ring) wl
 let V' (w:Ω'):=V w.1.1
 let C' (w:Ω'):=C w.1.1
 have v':HasLaw ρ' V' (fun _ => P):=fun E => (marg (fun w => E (V w))).trans (vl E)
 have c':HasLaw ρ' C' (fun _ => r):=fun E => (marg (fun w => E (C w))).trans (cl E)
 have pv (w:Ω'):=project (ps w) (Sum.inr:Host n→J)
 have pc (w:Ω'):=project (ps w) (Sum.inl:Fin n→J)
 have vv (w:Ω'):=parts (bitSet (V' w)) (verts (W w.1.1)) (verts (f w)) (verts (b w)) (verts (d w))
   (vd _) (pv w).1 (pv w).2.1 (pv w).2.2
 have cc (w:Ω'):=parts (bitSet (C' w)) (rainbowPool (W w.1.1))
   (rainbowPool (f w)) (rainbowPool (b w)) (rainbowPool (d w))
   (cd _) (pc w).1 (pc w).2.1 (pc w).2.2
 have mm:=KzAlmostCoverFinite.cyclic_almost_cover hn P r g u a.surplus ζ
   p1 r0 r1 capacity g0 g1 u0 u1 v.surplus0 ζ0 ζ1 ζγ ζβ ζr rounding regRoom cubic large extran σn
   ρ' nn' V' C' f v' c' fl (fun w => (vv w).1) (fun w => (cc w).1)
 have h:=KzExactProbabilityFinite.partitioned n hn a P r e ξ μ u
   (KzFinishingEstimateFinite.error n (P-r/2) η u β t ζ ⌈(r/2)*n⌉₊)
   ξ0 e1 μ1 u0 u1 v cap gs gr gx gk splitGate thinGate absorberGate
   ρ' nn' V' C' f b d bl dl (fun w => (vv w).2.1) (fun w => (vv w).2.2.1)
   (fun w => (cc w).2.2.2.1) (fun w => (cc w).2.2.2.2.1) mm
 let fail (w:Ω):=¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ
 change prob ρ fail≤ KzFinishingEstimateFinite.error n (P-r/2) η u β t ζ ⌈(r/2)*n⌉₊+
   (2*(n:ℝ)+1)*(2*Real.exp (-(a.middle*u*n)/8))+2*Real.exp (-a.middle*n/4)+
   ((2*(n:ℝ)+1)^2*Real.exp (1-(min a.absorber u)^3*n/12)+2*Real.exp (-a.absorber*n/4))
 rw [← marg fail]
 apply le_trans (prob_mono ρ' nn' ?_) h
 intro w bad good
 apply bad
 rw [(vv w).2.2.2.2.2,(cc w).2.2.2.2.2] at good
 exact good
end KzCaseAFinishingFinite
end
section
namespace KzCaseACapacity
theorem capacity (P e η r:ℝ) (p1:P≤ 1) (e0:0 < e) (ep:e≤ P/2)
   (η0:0≤ η) (ηp:η≤ P/4096) (lo:(1-η)*e≤ r) (hi:r≤ e) :
   0 < r∧r < 1∧r/2 < P∧e≤ r+(P-r/2)*r/256:=by
 have pos:0 < P:=by linarith only [e0,ep]
 have half:e/2≤ r:=by
   have h:=mul_nonneg (show 0≤ 1/2-η by linarith only [ηp,p1]) e0.le
   nlinarith only [lo,h]
 have gap:P/2≤ P-r/2:=by linarith only [hi,ep,pos]
 have prod:=mul_le_mul gap half (show 0≤ e/2 by positivity) (by linarith only [gap,pos]:0≤ P-r/2)
 refine ⟨by linarith only [half,e0],by linarith only [hi,ep,p1],by linarith only [hi,ep,pos],?_⟩
 have h:=mul_le_mul_of_nonneg_right ηp e0.le
 nlinarith only [lo,prod,h,mul_nonneg pos.le e0.le]
theorem corrected_density (n m η:ℝ) (n0:0 < n) (m1:1≤ m)
   (η0:0≤ η) (η1:η≤ 1) (rounding:1≤ η*m/2) :
   (1-η)*(m/n)≤ (1-η/2)*((m-1)/n) ∧
   (1-η/2)*((m-1)/n)≤ m/n:=by
 simp only [← mul_div_assoc]
 constructor
 · apply (div_le_div_iff_of_pos_right n0).mpr
   nlinarith only [rounding,η0]
 · apply (div_le_div_iff_of_pos_right n0).mpr
   have h:=mul_nonneg η0 (sub_nonneg.mpr m1)
   nlinarith only [h]
end KzCaseACapacity
end
section
namespace KzCaseACoreScales
open Filter Topology KzThreshold KzThresholdFractions KzCaseANearScales
def leaves (n:ℕ):ℕ:=n/(scale n)^6
def core (n:ℕ):ℕ:=n+1-leaves n
noncomputable def density (n:ℕ):ℝ:=leaves n/(n:ℝ)
noncomputable def missing (n:ℕ):ℝ:=((leaves n:ℝ)-1)/(n:ℝ)
theorem sizes:∀ᶠ n in atTop,
   2≤ leaves n∧core n+leaves n=n+1 ∧
   (n:ℝ)/2≤ core n∧core n≤ n ∧
   4*(d n)^2≤ core n∧core n≤ (d n)^3*leaves n:=by
 filter_upwards [(quotient 6).eventually_ge_atTop 2,eventually_ge_atTop 1,
   (fraction_tendsto 6 (by decide)).eventually_le_const (by norm_num:(0:ℝ) < 1/2),
   (n_div_power 256).eventually_ge_atTop 8,scale_tendsto.eventually_ge_atTop 2] with n hm hn hf hg hD
 have n0:(0:ℝ) < n:=by exact_mod_cast hn
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have m2:2≤ leaves n:=hm
 have mn:leaves n≤ n:=Nat.div_le_self _ _
 have sum:core n+leaves n=n+1:=Nat.sub_add_cancel (by omega)
 have sumr:(core n:ℝ)+(leaves n:ℝ)=(n:ℝ)+1:=by exact_mod_cast sum
 have half:(leaves n:ℝ)≤ (n:ℝ)/2:=by
   have h:=(div_le_iff₀ n0).mp hf
   change (leaves n:ℝ)≤ (1/2:ℝ)*n at h
   linarith only [h]
 have corehalf:(n:ℝ)/2≤ core n:=by linarith only [half,sumr]
 have order:4*(d n)^2≤ core n:=by
   have h:=(le_div_iff₀ (pow_pos D0 256)).mp hg
   have eq:(d n:ℝ)^2=(scale n:ℝ)^256:=by simp only [d,Nat.cast_pow,← pow_mul]
   have bound:4*(d n:ℝ)^2≤ core n:=by rw [eq]; linarith only [h,corehalf]
   exact_mod_cast bound
 have natlo:n < (leaves n+1)*(scale n)^6:=by
   have h:=Nat.div_add_mod n ((scale n)^6)
   have rem:=Nat.mod_lt n (pow_pos (scale_pos n) 6)
   dsimp [leaves]
   nlinarith only [h,rem]
 have power:2*(scale n)^6≤ (d n)^3:=by
   have h:2≤ (scale n)^378:=hD.trans (by
     simpa only [pow_one] using Nat.pow_le_pow_right (scale_pos n) (by decide:1≤ 378))
   have prod:=Nat.mul_le_mul_right ((scale n)^6) h
   simpa only [d,← pow_mul,← pow_add] using prod
 have marked:core n≤ (d n)^3*leaves n:=by
   have m1:leaves n+1≤ 2*leaves n:=by omega
   have a:=Nat.mul_le_mul_right ((scale n)^6) m1
   have b:=Nat.mul_le_mul_right (leaves n) power
   nlinarith only [natlo,a,b,sum]
 exact ⟨m2,sum,corehalf,by omega,order,marked⟩
theorem density_bounds:∀ᶠ n in atTop,
   1/(2*(scale n:ℝ)^6)≤ density n∧density n≤ 1/(scale n:ℝ)^6 ∧
   density n/2≤ missing n∧missing n≤ density n ∧
   (core n:ℝ)=(1-missing n)*n:=by
 filter_upwards [fraction_bounds 6,sizes,eventually_ge_atTop 1] with n bounds size hn
 have nr:(0:ℝ) < n:=by exact_mod_cast hn
 have mr:(2:ℝ)≤ leaves n:=by exact_mod_cast size.1
 have sr:(core n:ℝ)+(leaves n:ℝ)=(n:ℝ)+1:=by exact_mod_cast size.2.1
 refine ⟨bounds.1,bounds.2,?_,?_,?_⟩
 · dsimp [density,missing]
   rw [div_right_comm]
   exact (div_le_div_iff_of_pos_right nr).mpr (by linarith only [mr])
 · exact div_le_div_of_nonneg_right (by linarith:(leaves n:ℝ)-1≤ leaves n) nr.le
 · dsimp [missing]
   field_simp
   nlinarith only [sr]
theorem density_tendsto:Tendsto density atTop (𝓝 0):=fraction_tendsto 6 (by decide)
theorem density_gates (η:ℝ) (η0:0 < η):∀ᶠ n in atTop,
   0 < missing n∧beta n≤ missing n/2∧beta n≤ η*missing n ∧
   1≤ η*(leaves n:ℝ)∧density n≤ 1/9600:=by
 have mgrow:Tendsto (fun n:ℕ => η*(leaves n:ℝ)) atTop atTop :=
   ((tendsto_natCast_atTop_atTop.comp (quotient 6))).const_mul_atTop η0
 filter_upwards [density_bounds,separated 6 8 (by decide) 1 (1/8) (by norm_num),
   separated 6 8 (by decide) 1 (η/4) (by positivity),
   mgrow.eventually_ge_atTop 1,density_tendsto.eventually_le_const (by norm_num:(0:ℝ) < 1/9600)]
   with n bounds bhalf betaη rounding small
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have lower:1/(4*(scale n:ℝ)^6)≤ missing n:=by
   calc
     _=(1/(2*(scale n:ℝ)^6))/2:=by ring
     _≤ density n/2:=div_le_div_of_nonneg_right bounds.1 (by norm_num)
     _≤ missing n:=bounds.2.2.1
 have e0:0 < missing n:=lt_of_lt_of_le (by positivity) lower
 have bh:beta n≤ missing n/2:=by
   change 1/(scale n:ℝ)^8≤ missing n/2
   have eq:(1/8:ℝ)/(scale n:ℝ)^6=(1/(4*(scale n:ℝ)^6))/2:=by ring
   rw [eq] at bhalf
   linarith only [bhalf,lower]
 have be:beta n≤ η*missing n:=by
   have h:=mul_le_mul_of_nonneg_left lower η0.le
   have eq:(η/4)/(scale n:ℝ)^6=η*(1/(4*(scale n:ℝ)^6)):=by ring
   rw [eq] at betaη
   exact betaη.le.trans h
 exact ⟨e0,bh,be,rounding,small⟩
end KzCaseACoreScales
end
section
namespace KzThresholdDecay
open Filter Topology KzThreshold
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
end KzThresholdDecay
end
section
namespace KzThresholdTails
open Filter Topology KzThreshold KzThresholdDecay
theorem concentration (C k L:ℕ) (c:ℝ) (c0:0 < c) :
   Tendsto (fun n:ℕ => (scale n:ℝ)^L*(n:ℝ)^k*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0):=by
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
   (KzThresholdDecay.concentration C (k+1) c c0)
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
end KzThresholdTails
end
section
namespace KzConditionalRepletion
open Finset Filter KzReservoir KzRandomSwitcher KzCyclicPrescribed KzCoupling
 KzFinishingLaw KzThinning
def Replete {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (s:ℝ):Prop :=
 ∀ d,s≤ ((edges (nd n hn) X Z d).card:ℝ)
theorem loss {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (s p t x:ℝ)
   (p0:0≤ p) (p1:p≤ 1) (t0:0≤ t) (t4:t*4≤ 1) (rich:Replete hn X Z s) :
   prob (bitMass p) (fun w => ¬Replete hn X (Z ∩ bitSet w) (p*s-x)) ≤
     n*(2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x)):=by
 classical
 let E:=edges (nd n hn) X Z
 let a (d:Fin n) (i:Host n):=((E d).filter (fun e => e.2=i)).card
 have cap d i:a d i≤ 4:=by
   apply le_trans (card_le_card ?_) (edge_load _ (nd_symm hn) (nd_two hn) X Z d i)
   exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,.inr (mem_filter.mp he).2⟩
 have sum (d) (U:Finset (Host n)):∑ i∈U,a d i=(edges (nd n hn) X (Z ∩ U) d).card:=by
   dsimp only [a]; rw [sum_card_fiberwise_eq_card_filter]
   congr 1
   ext e; simp only [E,edges,mem_filter,mem_product,mem_inter]; tauto
 let bad (d:Fin n) (w:Host n→Bool):=((edges (nd n hn) X (Z ∩ bitSet w) d).card:ℝ) < p*s-x
 have one (d):prob (bitMass p) (bad d)≤ 2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x):=by
   have h:=KzRepleteSampling.weighted_tail (a d) (cap d) p t x p0 p1 t0 t4
   push_cast at h
   apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_) h
   intro w small
   rw [← Nat.cast_sum,← Nat.cast_sum,sum,sum,inter_univ]
   change ((edges (nd n hn) X (Z ∩ bitSet w) d).card:ℝ) < p*s-x at small
   have:=mul_le_mul_of_nonneg_left (rich d) p0
   exact le_abs.mpr (.inr (by linarith))
 have uni:=union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w) univ bad _
   (fun d _ => one d)
 simpa [prob,Replete,bad,lt_sub_iff_add_lt] using uni
theorem project_mask {K V:Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V] (p:ℝ) (E:(V→Bool)→Prop) :
   prob (bitMass (A:=K ⊕ V) p) (fun w => E (fun v => w (.inr v)))=prob (bitMass p) E:=by
 classical
 let e:=(Equiv.sumArrowEquivProdArrow K V Bool).symm
 unfold prob
 rw [← e.sum_comp,Fintype.sum_prod_type]
 have fac (k:K→Bool) (v:V→Bool):bitMass p (e (k,v))=bitMass p k*bitMass p v:=by
   unfold bitMass
   rw [Fintype.prod_sum_type]
   rfl
 have atV (k:K→Bool) (v:V→Bool):(fun i => e (k,v) (.inr i))=v:=rfl
 simp_rw [atV,fac,← mul_ite_zero,← mul_sum]
 rw [← sum_mul]
 have norm:=bit_cylinders (A:=K) p ∅
 simp at norm
 rw [norm,one_mul]
theorem average {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (norm:∑ w,ρ w=1) (p:ℝ) (E:Ω→(A→Bool)→Prop) (b:ℝ)
   (cond:∀ w,prob (bitMass p) (E w)≤ b) :
   prob (extend ρ (fun _ => p)) (fun w => E w.1 w.2)≤ b:=by
 classical
 unfold prob
 rw [Fintype.sum_prod_type]
 calc
   _=∑ w,ρ w*prob (bitMass p) (E w):=by
     apply sum_congr rfl
     intro w _
     unfold prob extend
     rw [mul_sum]
     apply sum_congr rfl
     intro z _
     by_cases h:E w z <;> simp [h,weight,bitMass]
   _≤ ∑ w,ρ w*b:=sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (cond w) (nn w))
   _=b:=by rw [← sum_mul,norm,one_mul]
end KzConditionalRepletion
end
section
namespace KzCoreCompletion
open Finset Filter KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
 KzExactRequest KzThinning KzConditionalRepletion KzDistributive KzRandomSwitcher
structure Ready {n:ℕ} (hn:0 < n) (V X:Finset (Host n)) (C G:Finset (Fin n))
   (W:Field n) (e ξ:ℝ):Prop where
 clean:Disjoint X (V ∪ verts W)
 reserve:C ∪ rainbowPool W ⊆ G
 size:X.card=G.card
 low:e*n/2≤ (X.card:ℝ)
 high:(X.card:ℝ)≤ e*n
 rich:Replete hn X (verts W) (ξ*n)
end KzCoreCompletion
end
section
namespace KzCoreLeaves
open Finset KzCyclicPrescribed KzRandomSwitcher KzDistributive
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
   (freshV:Disjoint (univ.image f) T) (freshC:∀ i j,R i j→c (f i) (f j) ∉ G)
   (l:L ↪ V) (position:∀ j,l j∈T) (col:∀ j,c (f (parent j)) (l j)∈G)
   (inj:Function.Injective (fun j => c (f (parent j)) (l j))) :
   ∃ g:I ⊕ L ↪ V,(∀ i,g (.inl i)=f i)∧Rainbow c g (Attached R parent) ∧
     (∀ j,g (.inr j)∈T)∧(∀ j,c (g (.inl (parent j))) (g (.inr j))∈G):=by
 have sep (i:I) (j:L):f i ≠ l j:=fun e =>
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
 have mixed {i j:I} (r:R i j) (k:L):c (f i) (f j) ≠ c (f (parent k)) (l k) :=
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
   (freshV:Disjoint (univ.image f) T) (freshC:∀ i j,R i j→c (f i) (f j) ∉ G)
   {M:Finset (V × V)} (h:Covers c M (univ.image (parent.trans f)) T G) :
   ∃ g:I ⊕ L ↪ V,(∀ i,g (.inl i)=f i)∧Rainbow c g (Attached R parent) ∧
     (∀ l,g (.inr l)∈T)∧(∀ l,c (g (.inl (parent l))) (g (.inr l))∈G):=by
 obtain ⟨l,position,col,inj⟩:=assign c (parent.trans f) T G h
 exact from_leaves c sym f parent R old T G freshV freshC l position col inj
theorem extend (c:V→V→K) (sym:∀ u v,c u v=c v u) (f:I ↪ V) (parent:L ↪ I)
   (R:I→I→Prop) (old:Rainbow c f R) (T:Finset V) (G:Finset K)
   (freshV:Disjoint (univ.image f) T) (freshC:∀ i j,R i j→c (f i) (f j) ∉ G)
   {M:Finset (V × V)} (h:Covers c M (univ.image (parent.trans f)) T G) :
   ∃ g:I ⊕ L ↪ V,(∀ i,g (.inl i)=f i)∧Rainbow c g (Attached R parent):=by
 obtain ⟨g,fixed,rainbow,_,_⟩:=extend_with_resources c sym f parent R old T G freshV freshC h
 exact ⟨g,fixed,rainbow⟩
theorem colour_of_difference {n:ℕ} (hn:0 < n) {u v x y:Host n} (uv:u ≠ v) (xy:x ≠ y)
   (eq:u-v=x-y ∨ u-v=y-x):nd n hn u v=nd n hn x y:=by
 let d:=nd n hn u v
 have endpoint:=(nd_eq_iff hn uv d).mp rfl
 apply Eq.symm
 apply (nd_eq_iff hn xy d).mpr
 simp only [KzLeaf.endpoints,mem_insert,mem_singleton] at endpoint ⊢
 rcases endpoint with e|e <;> rcases eq with h|h
 · left; calc y=x-(x-y):=by abel
              _=_:=by rw [← h,e]; abel
 · right; calc y=x+(y-x):=by abel
               _=_:=by rw [← h,e]; abel
 · right; calc y=x-(x-y):=by abel
               _=_:=by rw [← h,e]; abel
 · left; calc y=x+(y-x):=by abel
              _=_:=by rw [← h,e]; abel
theorem signed {n:ℕ} (hn:0 < n) {A:Type*} (g:A ↪ Host n) (R:A→A→Prop)
   (loopless:∀ x,¬R x x) (rainbow:Rainbow (nd n hn) g R) {u v x y:A}
   (uv:R u v) (xy:R x y) (eq:g u-g v=g x-g y ∨ g u-g v=g y-g x) :
   (u=x∧v=y) ∨ (u=y∧v=x):=by
 apply rainbow uv xy (colour_of_difference hn _ _ eq)
 · exact fun e => loopless u (g.injective e ▸ uv)
 · exact fun e => loopless x (g.injective e ▸ xy)
end KzCoreLeaves
end
section
namespace KzLeafPeeling
open Finset SimpleGraph KzCoreLeaves
variable {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A)
def At (S:Finset A) (x y:A):=x∈S∧y∈S∧G.Adj x y∧∀ z∈S,G.Adj x z→z=y
end KzLeafPeeling
end
section
namespace KzPeelingGraph
open Finset SimpleGraph KzLeafPeeling KzCoreLeaves
variable {A:Type*} [DecidableEq A] {G:SimpleGraph A} {S Q:Finset A}
theorem attach_any (sub:Q ⊆ S) (parent:Q→(S \ Q:Finset A)) (leaf:∀ x:Q,At G S x.val (parent x).val) :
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
end KzPeelingGraph
end
section
namespace KzInducedEmbedding
open Finset SimpleGraph KzLeafPeeling KzCoreLeaves
open KzCyclicPrescribed KzExactRequest KzFinishingLaw KzRandomSwitcher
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
end KzInducedEmbedding
end
section
namespace KzReservoirEnlargement
open Finset KzReservoir KzCoupling KzFinishingLaw KzThinning
variable {Ω A:Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
theorem norm (ρ:Ω→ℝ) (W:Ω→A→Bool) (q:A→ℝ) (law:HasLaw ρ W q) :
   ∑ w,ρ w=1:=by
 classical
 have sum:=KzDegrees.cylinder q ∅
 have eq:=law (fun _ => True)
 simpa [prob,mass,show (∑ w,weight q w)=1 by simpa using sum] using eq
end KzReservoirEnlargement
end
section
namespace KzStarCore
open Finset KzReservoir KzCoupling KzCyclicPrescribed KzRandomSwitcher KzCoreLeaves
  KzReservoirEnlargement KzThinning KzFinishingLaw
variable {n:ℕ} {I J:Type*} [Fintype I]
def Core (hn:0 < n) (f:I ↪ Host n) (R:I→I→Prop) (V:Finset (Host n)) (C:Finset (Fin n)):Prop :=
 Rainbow (nd n hn) f R∧(∀ a,f a∈V)∧∀ a b,R a b→nd n hn (f a) (f b)∈C
end KzStarCore
end
section
namespace KzRepletionFinite
open Finset KzReservoir KzCyclicPrescribed KzFinishingLaw KzConditionalRepletion
theorem fraction (p ξ:ℝ) (p0:0 < p) (p1:p≤ 1) (ξ0:0 < ξ) (ξ1:ξ≤ 1)
   {n:ℕ} (hn:0 < n) (X Z:Finset (Host n)) (rich:Replete hn X Z (ξ*n)) :
   prob (bitMass p) (fun w => ¬Replete hn X (Z ∩ bitSet w) ((p*ξ/2)*n)) ≤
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
end KzRepletionFinite
end
section
namespace KzAnchoredStarsFinite
open Finset SimpleGraph KzReservoir KzCoupling KzFinishingLaw
open KzCyclicPrescribed KzStarCore KzConditionalRepletion KzRandomSwitcher
noncomputable def anchors {A:Type*} [DecidableEq A] {n:ℕ} (U R:Finset A)
   (f:R ↪ Host n):=(univ.filter (fun a:R => a.val∈U)).image f
def Anchored {A:Type*} [DecidableEq A] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph A) (R U:Finset A) (f:R ↪ Host n)
   (V:Finset (Host n)) (C:Finset (Fin n)) (W:Finset (Host n)) (s:ℝ):Prop :=
 Core hn f (fun a b => G.Adj a.val b.val) V C∧Replete hn (anchors U R f) W s
end KzAnchoredStarsFinite
end
section
namespace KzExactRates
open KzExactParameters
noncomputable def chosen (μ u ξ e:ℝ):Rates :=
 let α:=min (μ/4) (min (ξ/512) (e/32))
 let β:=min α (min (ξ/1000000) ((min α u)^3/480000))
 let l:=β*u/12
 let p:=l/8
 let δ:=min (l/8) (p*ξ/48)
 let σ:=min (p*ξ/384) (e/16)
 ⟨α,β,l,p,δ,σ⟩
theorem valid (μ u ξ e:ℝ) (μ0:0 < μ) (u0:0 < u) (u1:u≤ 1)
   (ξ0:0 < ξ) (e0:0 < e) :
   Valid (chosen μ u ξ e) μ u ξ ∧
     (chosen μ u ξ e).surplus+2*((chosen μ u ξ e).absorber+(chosen μ u ξ e).middle) < e/2:=by
 let α:=min (μ/4) (min (ξ/512) (e/32))
 let β:=min α (min (ξ/1000000) ((min α u)^3/480000))
 let l:=β*u/12
 let p:=l/8
 let δ:=min (l/8) (p*ξ/48)
 let σ:=min (p*ξ/384) (e/16)
 have α0:0 < α:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
 have β0:0 < β:=lt_min α0 (lt_min (by positivity) (by exact div_pos (pow_pos (lt_min α0 u0) _) (by norm_num)))
 have l0:0 < l:=by dsimp [l]; positivity
 have p0:0 < p:=by dsimp [p]; positivity
 have δ0:0 < δ:=lt_min (by positivity) (by positivity)
 have σ0:0 < σ:=lt_min (by positivity) (by positivity)
 have αμ:α≤ μ/4:=min_le_left ..
 have αξ:α≤ ξ/512:=(min_le_right ..).trans (min_le_left ..)
 have αe:α≤ e/32:=(min_le_right ..).trans (min_le_right ..)
 have βα:β≤ α:=min_le_left ..
 have βξ:β≤ ξ/1000000:=(min_le_right ..).trans (min_le_left ..)
 have βsw:β≤ (min α u)^3/480000:=(min_le_right ..).trans (min_le_right ..)
 have lβ:l≤ β/12:=by dsimp [l]; linarith [mul_le_mul_of_nonneg_left u1 β0.le]
 have βone:β≤ 1:=by
   have m1:min α u≤ 1:=(min_le_right ..).trans u1
   have m0:0≤ min α u:=le_min α0.le u0.le
   linarith [pow_le_one₀ m0 m1 (n:=3)]
 have δl:δ≤ l/8:=min_le_left ..
 have δξ:δ≤ p*ξ/48:=min_le_right ..
 have σξ:σ≤ p*ξ/384:=min_le_left ..
 have σe:σ≤ e/16:=min_le_right ..
 change Valid ⟨α,β,l,p,δ,σ⟩ μ u ξ∧σ+2*(α+β) < e/2
 refine ⟨⟨α0,β0,by linarith,p0,?_,δ0,σ0,l0,by linarith,?_,by linarith,by linarith,
   by linarith,?_,by linarith [mul_pos p0 ξ0]⟩,by linarith⟩
 · dsimp [p]; linarith
 · dsimp [l]; linarith [mul_pos β0 u0]
 · dsimp [p]; linarith
theorem margins (μ u ξ e:ℝ) (μ0:0≤ μ) (u0:0≤ u) (ξ0:0≤ ξ) (e0:0≤ e) :
   let a:=chosen μ u ξ e
   μ/2≤ μ-a.absorber-a.middle ∧
   e/4≤ e/2-(a.surplus+2*(a.absorber+a.middle)) ∧
   ξ/4≤ ξ/3-(9600*a.middle+16*a.absorber) ∧
   a.remainder/2≤ a.remainder-(a.sample+a.error) ∧
   a.sample*ξ/8≤ a.sample*ξ/6-a.error-8*a.surplus:=by
 intro a
 have αμ:a.absorber≤ μ/4:=min_le_left ..
 have αξ:a.absorber≤ ξ/512:=(min_le_right ..).trans (min_le_left ..)
 have αe:a.absorber≤ e/32:=(min_le_right ..).trans (min_le_right ..)
 have βα:a.middle≤ a.absorber:=min_le_left ..
 have βξ:a.middle≤ ξ/1000000:=(min_le_right ..).trans (min_le_left ..)
 have δl:a.error≤ a.remainder/8:=min_le_left ..
 have δξ:a.error≤ a.sample*ξ/48:=min_le_right ..
 have σξ:a.surplus≤ a.sample*ξ/384:=min_le_left ..
 have σe:a.surplus≤ e/16:=min_le_right ..
 have sample:a.sample=a.remainder/8:=rfl
 have l0:0≤ a.remainder:=by dsimp [a,chosen]; positivity
 refine ⟨?_,?_,?_,?_,?_⟩
 · linarith only [αμ,βα]
 · linarith only [αe,βα,σe,e0]
 · linarith only [αξ,βξ,ξ0]
 · linarith only [sample,δl,l0]
 · linarith only [δξ,σξ]
theorem lower_bounds (μ u ξ e s:ℝ) (s0:0 < s) (s1:s≤ 1)
   (sμ:s≤ μ) (su:s≤ u) (sξ:s≤ ξ) (se:s≤ e) :
   let a:=chosen μ u ξ e
   s/512≤ a.absorber ∧
   s^3/(512^3*480000)≤ a.middle ∧
   s^4/(512^3*480000*12)≤ a.remainder ∧
   s^4/(512^3*480000*96)≤ a.sample ∧
   s^5/(512^3*480000*96*48)≤ a.error ∧
   s^5/(512^3*480000*96*384)≤ a.surplus:=by
 intro a
 have s3:s^3≤ s:=by simpa using pow_le_pow_of_le_one s0.le s1 (by decide:1≤ 3)
 have s5:s^5≤ s:=by simpa using pow_le_pow_of_le_one s0.le s1 (by decide:1≤ 5)
 have s54:s^5≤ s^4:=pow_le_pow_of_le_one s0.le s1 (by decide:4≤ 5)
 have α:s/512≤ a.absorber:=by
   apply le_min
   · linarith only [sμ,s0]
   · apply le_min <;> linarith only [sξ,se,s0]
 have m:s/512≤ min a.absorber u:=le_min α (by linarith only [su,s0])
 have β:s^3/(512^3*480000)≤ a.middle:=by
   apply le_min
   · change _≤ a.absorber
     linarith only [α,s3,s0]
   · apply le_min
     · linarith only [sξ,s3,s0]
     · change _≤ (min a.absorber u)^3/480000
       have h:=pow_le_pow_left₀ (by positivity:0≤ s/512) m 3
       simp only [div_pow] at h
       linarith only [h]
 have l:s^4/(512^3*480000*12)≤ a.remainder:=by
   have h:=mul_le_mul β su s0.le (by have:=(by positivity:0≤ s^3/(512^3*480000)); linarith only [β,this])
   change _≤ a.middle*u/12
   nlinarith only [h]
 have p:s^4/(512^3*480000*96)≤ a.sample:=by
   change _≤ a.remainder/8
   linarith only [l]
 have p0:0≤ a.sample:=(by positivity:0≤ s^4/(512^3*480000*96)).trans p
 have px:s^5/(512^3*480000*96)≤ a.sample*ξ:=by
   have h:=mul_le_mul p sξ s0.le p0
   nlinarith only [h]
 refine ⟨α,β,l,p,?_,?_⟩
 · apply le_min
   · change _≤ a.sample
     linarith only [p,s54,pow_nonneg s0.le 4]
   · change _≤ a.sample*ξ/48
     linarith only [px]
 · apply le_min
   · change _≤ a.sample*ξ/384
     linarith only [px]
   · linarith only [se,s5,s0]
end KzExactRates
end
section
namespace KzThresholdVariable
open Filter Topology KzThreshold
theorem grow (C:ℕ) (c:ℝ) (c0:0 < c) (f:ℕ→ℝ)
   (lower:∀ᶠ n in atTop,c/(scale n:ℝ)^C≤ f n) :
   Tendsto (fun n:ℕ => f n*n) atTop atTop:=by
 have h:Tendsto (fun n:ℕ => c*((n:ℝ)/(scale n:ℝ)^C)) atTop atTop :=
   (n_div_power C).const_mul_atTop c0
 apply tendsto_atTop_mono' atTop _ h
 filter_upwards [lower] with n hn
 have bound:=mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)
 exact (by ring:c*((n:ℝ)/(scale n:ℝ)^C)=(c/(scale n:ℝ)^C)*n).trans_le bound
theorem concentration (C k:ℕ) (c:ℝ) (c0:0 < c) (f:ℕ→ℝ)
   (lower:∀ᶠ n in atTop,c/(scale n:ℝ)^C≤ f n) :
   Tendsto (fun n:ℕ => (n:ℝ)^k*Real.exp (-f n*n)) atTop (𝓝 0):=by
 apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
   (KzThresholdDecay.concentration C k c c0)
 filter_upwards [lower] with n hn
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg n) k)
 apply Real.exp_le_exp.mpr
 have bound:=mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)
 calc
   -f n*n=-(f n*n):=by ring
   _≤ -((c/(scale n:ℝ)^C)*n):=neg_le_neg bound
   _=-c*n/(scale n:ℝ)^C:=by ring
end KzThresholdVariable
end
section
namespace KzCaseAFinishScales
open Filter Topology KzThreshold KzThresholdFractions KzCaseANearScales
open KzCaseACoreScales KzExactParameters
noncomputable def mu (n:ℕ):ℝ:=q n/4
noncomputable def u (n:ℕ):ℝ:=mu n/3
noncomputable def xi (n:ℕ):ℝ:=q n/(64*(d n:ℝ)^6)
noncomputable def auxiliary (n:ℕ):Rates:=KzExactRates.chosen (mu n) (u n) (xi n) (density n)
theorem identities (n:ℕ) :
   mu n=(1/4:ℝ)/(scale n:ℝ)^20∧u n=(1/12:ℝ)/(scale n:ℝ)^20 ∧
   xi n=(1/64:ℝ)/(scale n:ℝ)^788:=by
 dsimp [mu,u,xi,q,d]
 push_cast
 refine ⟨?_,?_,?_⟩ <;> ring
theorem inputs:∀ᶠ n in atTop,
   1/(scale n:ℝ)^800≤ mu n∧1/(scale n:ℝ)^800≤ u n ∧
   1/(scale n:ℝ)^800≤ xi n∧1/(scale n:ℝ)^800≤ density n ∧
   mu n≤ 1∧u n≤ 1∧xi n≤ 1∧0 < density n∧density n≤ 1:=by
 filter_upwards [separated 20 800 (by decide) 1 (1/4) (by norm_num),
   separated 20 800 (by decide) 1 (1/12) (by norm_num),
   separated 788 800 (by decide) 1 (1/64) (by norm_num),
   separated 6 800 (by decide) 1 (1/2) (by norm_num),density_bounds,
   (inverse_power 20 (by decide) (1/4)).eventually_le_const (by norm_num:(0:ℝ) < 1),
   (inverse_power 788 (by decide) (1/64)).eventually_le_const (by norm_num:(0:ℝ) < 1),
   density_tendsto.eventually_le_const (by norm_num:(0:ℝ) < 1)] with n hm hu hx he bounds m1 x1 e1
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have mlo:1/(scale n:ℝ)^800≤ mu n:=by rw [(identities n).1]; exact hm.le
 have ulo:1/(scale n:ℝ)^800≤ u n:=by rw [(identities n).2.1]; exact hu.le
 have xlo:1/(scale n:ℝ)^800≤ xi n:=by rw [(identities n).2.2]; exact hx.le
 have elo:1/(scale n:ℝ)^800≤ density n:=by
   have eq:(1/2:ℝ)/(scale n:ℝ)^6=1/(2*(scale n:ℝ)^6):=by ring
   rw [eq] at he
   exact he.le.trans bounds.1
 have mhi:mu n≤ 1:=by rw [(identities n).1]; exact m1
 have uhi:u n≤ 1:=by dsimp [u]; linarith only [mhi]
 have xhi:xi n≤ 1:=by rw [(identities n).2.2]; exact x1
 exact ⟨mlo,ulo,xlo,elo,mhi,uhi,xhi,lt_of_lt_of_le (by positivity) elo,e1⟩
theorem valid:∀ᶠ n in atTop,Valid (auxiliary n) (mu n) (u n) (xi n):=by
 filter_upwards [inputs] with n h
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have pos:(0:ℝ) < 1/(scale n:ℝ)^800:=by positivity
 exact (KzExactRates.valid _ _ _ _ (pos.trans_le h.1) (pos.trans_le h.2.1)
   h.2.2.2.2.2.1 (pos.trans_le h.2.2.1) h.2.2.2.2.2.2.2.1).1
theorem lower_bounds:∀ᶠ n in atTop,
   1/(scale n:ℝ)^5000≤ (auxiliary n).absorber ∧
   1/(scale n:ℝ)^5000≤ (auxiliary n).middle ∧
   1/(scale n:ℝ)^5000≤ (auxiliary n).remainder ∧
   1/(scale n:ℝ)^5000≤ (auxiliary n).sample ∧
   1/(scale n:ℝ)^5000≤ (auxiliary n).error ∧
   1/(scale n:ℝ)^5000≤ (auxiliary n).surplus:=by
 filter_upwards [inputs,
   separated 800 5000 (by decide) 1 (1/512) (by norm_num),
   separated 2400 5000 (by decide) 1 (1/(512^3*480000)) (by norm_num),
   separated 3200 5000 (by decide) 1 (1/(512^3*480000*12)) (by norm_num),
   separated 3200 5000 (by decide) 1 (1/(512^3*480000*96)) (by norm_num),
   separated 4000 5000 (by decide) 1 (1/(512^3*480000*96*48)) (by norm_num),
   separated 4000 5000 (by decide) 1 (1/(512^3*480000*96*384)) (by norm_num)]
   with n inputs ha hb hl hp he hs
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have D1:(1:ℝ)≤ scale n:=by exact_mod_cast scale_pos n
 have s1:(1:ℝ)/(scale n:ℝ)^800≤ 1:=by
   exact (div_le_one (pow_pos D0 800)).mpr (one_le_pow₀ D1)
 have bounds:=KzExactRates.lower_bounds (mu n) (u n) (xi n) (density n)
   (1/(scale n:ℝ)^800) (by positivity) s1 inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
 have a:1/(scale n:ℝ)^5000≤ (1/(scale n:ℝ)^800)/512:=by
   calc _≤ (1/512:ℝ)/(scale n:ℝ)^800:=ha.le
        _=_:=by ring
 have b:1/(scale n:ℝ)^5000≤ (1/(scale n:ℝ)^800)^3/(512^3*480000):=by
   calc _≤ (1/(512^3*480000):ℝ)/(scale n:ℝ)^2400:=hb.le
        _=_:=by simp only [div_pow,one_pow,← pow_mul]; ring
 have l:1/(scale n:ℝ)^5000≤ (1/(scale n:ℝ)^800)^4/(512^3*480000*12):=by
   calc _≤ (1/(512^3*480000*12):ℝ)/(scale n:ℝ)^3200:=hl.le
        _=_:=by simp only [div_pow,one_pow,← pow_mul]; ring
 have p:1/(scale n:ℝ)^5000≤ (1/(scale n:ℝ)^800)^4/(512^3*480000*96):=by
   calc _≤ (1/(512^3*480000*96):ℝ)/(scale n:ℝ)^3200:=hp.le
        _=_:=by simp only [div_pow,one_pow,← pow_mul]; ring
 have e:1/(scale n:ℝ)^5000≤ (1/(scale n:ℝ)^800)^5/(512^3*480000*96*48):=by
   calc _≤ (1/(512^3*480000*96*48):ℝ)/(scale n:ℝ)^4000:=he.le
        _=_:=by simp only [div_pow,one_pow,← pow_mul]; ring
 have s:1/(scale n:ℝ)^5000≤ (1/(scale n:ℝ)^800)^5/(512^3*480000*96*384):=by
   calc _≤ (1/(512^3*480000*96*384):ℝ)/(scale n:ℝ)^4000:=hs.le
        _=_:=by simp only [div_pow,one_pow,← pow_mul]; ring
 exact ⟨a.trans bounds.1,b.trans bounds.2.1,l.trans bounds.2.2.1,
   p.trans bounds.2.2.2.1,e.trans bounds.2.2.2.2.1,s.trans bounds.2.2.2.2.2⟩
theorem margins:∀ᶠ n in atTop,
   1/(scale n:ℝ)^900≤ mu n-(auxiliary n).absorber-(auxiliary n).middle ∧
   1/(scale n:ℝ)^6000≤ density n/2-((auxiliary n).surplus+2*((auxiliary n).absorber+(auxiliary n).middle)) ∧
   1/(scale n:ℝ)^6000≤ xi n/3-(9600*(auxiliary n).middle+16*(auxiliary n).absorber) ∧
   1/(scale n:ℝ)^6000≤ (auxiliary n).remainder-((auxiliary n).sample+(auxiliary n).error) ∧
   1/(scale n:ℝ)^6000≤ (auxiliary n).sample*xi n/6-(auxiliary n).error-8*(auxiliary n).surplus:=by
 filter_upwards [inputs,lower_bounds,
   separated 800 900 (by decide) 1 (1/2) (by norm_num),
   separated 800 6000 (by decide) 1 (1/4) (by norm_num),
   separated 5000 6000 (by decide) 1 (1/2) (by norm_num),
   separated 5800 6000 (by decide) 1 (1/8) (by norm_num)] with n inp lower free quarter half product
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have pos:(0:ℝ) < 1/(scale n:ℝ)^800:=by positivity
 have μ0:=pos.trans_le inp.1
 have u0:=pos.trans_le inp.2.1
 have ξ0:=pos.trans_le inp.2.2.1
 have e0:=pos.trans_le inp.2.2.2.1
 have slack:=KzExactRates.margins (mu n) (u n) (xi n) (density n) μ0.le u0.le ξ0.le e0.le
 have free':1/(scale n:ℝ)^900≤ mu n/2:=by
   have eq:(1/2:ℝ)/(scale n:ℝ)^800=(1/(scale n:ℝ)^800)/2:=by ring
   rw [eq] at free
   linarith only [free,inp.1]
 have quarter':1/(scale n:ℝ)^6000≤ (1/(scale n:ℝ)^800)/4:=by
   simpa only [div_div,mul_comm] using quarter.le
 have half':1/(scale n:ℝ)^6000≤ (auxiliary n).remainder/2:=by
   have eq:(1/2:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/2:=by ring
   rw [eq] at half
   linarith only [half,lower.2.2.1]
 have prod:1/(scale n:ℝ)^5800≤ (auxiliary n).sample*xi n:=by
   have h:=mul_le_mul lower.2.2.2.1 inp.2.2.1 pos.le
     ((by positivity:0≤ (1:ℝ)/(scale n:ℝ)^5000).trans lower.2.2.2.1)
   have eq:(1/(scale n:ℝ)^5000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^5800:=by ring
   rwa [eq] at h
 have prod':1/(scale n:ℝ)^6000≤ (auxiliary n).sample*xi n/8:=by
   have eq:(1/8:ℝ)/(scale n:ℝ)^5800=(1/(scale n:ℝ)^5800)/8:=by ring
   rw [eq] at product
   linarith only [product,prod]
 exact ⟨free'.trans slack.1,
   (show 1/(scale n:ℝ)^6000≤ density n/4 by linarith only [quarter',inp.2.2.2.1]).trans slack.2.1,
   (show 1/(scale n:ℝ)^6000≤ xi n/4 by linarith only [quarter',inp.2.2.1]).trans slack.2.2.1,
   half'.trans slack.2.2.2.1,prod'.trans slack.2.2.2.2⟩
theorem rounding_gates:∀ᶠ n in atTop,
   1000 < (density n/2-((auxiliary n).surplus+2*((auxiliary n).absorber+(auxiliary n).middle)))*n ∧
   1000 < (xi n/3-(9600*(auxiliary n).middle+16*(auxiliary n).absorber))*n ∧
   1000 < ((auxiliary n).remainder-((auxiliary n).sample+(auxiliary n).error))*n ∧
   1000 < ((auxiliary n).sample*xi n/6-(auxiliary n).error-8*(auxiliary n).surplus)*n:=by
 filter_upwards [margins,(n_div_power 6000).eventually_gt_atTop 1000] with n slack large
 have h:1000 < (1/(scale n:ℝ)^6000)*n:=by
   calc
     _ < (n:ℝ)/(scale n:ℝ)^6000:=large
     _=_:=by ring
 have mul {x:ℝ} (bound:1/(scale n:ℝ)^6000≤ x):1000 < x*n :=
   h.trans_le (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg n))
 exact ⟨mul slack.2.1,mul slack.2.2.1,mul slack.2.2.2.1,mul slack.2.2.2.2⟩
theorem sampling_coefficients:∀ᶠ n in atTop,
   1/(scale n:ℝ)^11000≤ (min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)/2 ∧
   1/(scale n:ℝ)^11000≤ (min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error/2 ∧
   1/(scale n:ℝ)^15000≤ (min (auxiliary n).absorber (u n))^3:=by
 filter_upwards [inputs,lower_bounds,separated 800 5000 (by decide) 1 1 (by norm_num),
   separated 10000 11000 (by decide) 1 (1/6912) (by norm_num)] with n inp lower gap absorb
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have D1:(1:ℝ)≤ scale n:=by exact_mod_cast scale_pos n
 let z:ℝ:=1/(scale n:ℝ)^5000
 have z0:0≤ z:=by dsimp [z]; positivity
 have z1:z≤ 1:=(div_le_one (pow_pos D0 5000)).mpr (one_le_pow₀ D1)
 have xlo:z≤ xi n:=gap.le.trans inp.2.2.1
 have ulo:z≤ u n:=gap.le.trans inp.2.1
 have elo:z≤ (auxiliary n).error:=lower.2.2.2.2.1
 have minx:z/576≤ min (1/4:ℝ) ((xi n/6)/96) :=
   le_min (by linarith only [z1]) (by linarith only [xlo])
 have mine:z/96≤ min (1/4:ℝ) ((auxiliary n).error/96) :=
   le_min (by linarith only [z1]) (by linarith only [elo])
 have prodx:=mul_le_mul minx xlo z0 ((by positivity:0≤ z/576).trans minx)
 have prode:=mul_le_mul mine elo z0 ((by positivity:0≤ z/96).trans mine)
 have eq:z^2/6912=(1/6912:ℝ)/(scale n:ℝ)^10000:=by
   dsimp [z]
   simp only [div_pow,one_pow,← pow_mul]
   ring
 have small:1/(scale n:ℝ)^11000≤ z^2/6912:=by rw [eq]; exact absorb.le
 have minlo:z≤ min (auxiliary n).absorber (u n):=le_min lower.1 ulo
 have cube:=pow_le_pow_left₀ z0 minlo 3
 have eq3:z^3=1/(scale n:ℝ)^15000:=by dsimp [z]; simp only [div_pow,one_pow,← pow_mul]
 rw [eq3] at cube
 refine ⟨?_,?_,cube⟩
 · nlinarith only [small,prodx]
 · nlinarith only [small,prode,sq_nonneg z]
theorem sampling_gates:∀ᶠ n:ℕ in atTop,
   4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)*n/2) < 1 ∧
   4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error*n/2) < 1 ∧
   24000≤ (min (auxiliary n).absorber (u n))^3*n:=by
 have split:=(KzThresholdVariable.concentration 11000 1 1 (by norm_num)
   (fun n => (min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)/2)
   (sampling_coefficients.mono (fun _ h => h.1))).const_mul 4
 have thin:=(KzThresholdVariable.concentration 11000 1 1 (by norm_num)
   (fun n => (min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error/2)
   (sampling_coefficients.mono (fun _ h => h.2.1))).const_mul 4
 have grow:=KzThresholdVariable.grow 15000 1 (by norm_num)
   (fun n => (min (auxiliary n).absorber (u n))^3)
   (sampling_coefficients.mono (fun _ h => h.2.2))
 simp only [mul_zero] at split thin
 filter_upwards [split.eventually_lt_const (by norm_num:(0:ℝ) < 1),
   thin.eventually_lt_const (by norm_num:(0:ℝ) < 1),grow.eventually_ge_atTop 24000] with n hs ht hg
 refine ⟨?_,?_,hg⟩
 · have eq:4*((n:ℝ)^1*Real.exp (-((min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)/2)*n)) =
       4*n*Real.exp (-(min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)*n/2):=by
     ring
   rwa [eq] at hs
 · have eq:4*((n:ℝ)^1*Real.exp (-((min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error/2)*n)) =
       4*n*Real.exp (-(min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error*n/2):=by
     ring
   rwa [eq] at ht
end KzCaseAFinishScales
end
section
namespace KzCaseAFinishGeometry
open Filter Topology KzThreshold KzThresholdFractions KzCaseACoreScales
open KzCaseAFinishScales
noncomputable def loss:ℝ:=1/(4800*16384)
noncomputable def palette (n:ℕ):ℝ:=(1-loss)*missing n
noncomputable def p (n:ℕ):ℝ:=1/4800-palette n/2
noncomputable def extra (n:ℕ):ℝ:=p n*palette n/256
noncomputable def eta (n:ℕ):ℝ:=min ((mu n-(auxiliary n).absorber-(auxiliary n).middle)/2) ((auxiliary n).surplus/4)
noncomputable def beta (n:ℕ):ℝ:=min (eta n*u n/6) (min (extra n/4) ((auxiliary n).surplus/8))
noncomputable def t (n:ℕ):ℝ:=min (1/2:ℝ) ((auxiliary n).surplus/16)
noncomputable def zeta (n:ℕ):ℝ:=1/(scale n:ℝ)^60000
theorem capacity:∀ᶠ n:ℕ in atTop,
   0 < palette n∧palette n < 1∧palette n/2 < 1/4800 ∧
   density n≤ palette n+extra n∧density n≤ 1 ∧
   1/(scale n:ℝ)^7≤ palette n∧(1/9600:ℝ)≤ p n ∧
   1/(scale n:ℝ)^8≤ extra n∧palette n≤ 1/9600:=by
 filter_upwards [density_gates loss (by norm_num [loss]),density_bounds,sizes,
   separated 6 7 (by decide) 1 (1/8) (by norm_num),
   separated 7 8 (by decide) 1 (1/2457600) (by norm_num),eventually_ge_atTop 1]
   with n gates bounds size rlo xlo hn
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have nr:(0:ℝ) < n:=by exact_mod_cast hn
 have mr:(1:ℝ)≤ leaves n:=by exact_mod_cast (show 1≤ leaves n by omega)
 have e0:0 < density n:=lt_of_lt_of_le (by positivity) bounds.1
 have corrected:=KzCaseACapacity.corrected_density (n:ℝ) (leaves n:ℝ) (2*loss) nr mr
   (by norm_num [loss]) (by norm_num [loss]) (by nlinarith only [gates.2.2.2.1])
 have corrected':(1-2*loss)*density n≤ palette n∧palette n≤ density n:=by
   rw [show 2*loss/2=loss by ring] at corrected
   exact corrected
 have cap:=KzCaseACapacity.capacity (1/4800) (density n) (2*loss) (palette n)
   (by norm_num) e0 (by linarith only [gates.2.2.2.2])
   (by norm_num [loss]) (by norm_num [loss]) corrected'.1 corrected'.2
 have lower:(1/(8*(scale n:ℝ)^6))≤ palette n:=by
   calc
     _=(1/(2*(scale n:ℝ)^6))/4:=by ring
     _≤ density n/4:=div_le_div_of_nonneg_right bounds.1 (by norm_num)
     _≤ missing n/2:=by linarith only [bounds.2.2.1]
     _≤ (1-loss)*missing n:=by
       have h:=mul_nonneg (show 0≤ 1/2-loss by norm_num [loss]) gates.1.le
       nlinarith only [h]
 have rpow:1/(scale n:ℝ)^7≤ palette n:=by
   have eq:(1/8:ℝ)/(scale n:ℝ)^6=1/(8*(scale n:ℝ)^6):=by ring
   rw [eq] at rlo
   exact rlo.le.trans lower
 have phi:(1/9600:ℝ)≤ p n:=by dsimp [p]; linarith only [corrected'.2,gates.2.2.2.2]
 have prod:=mul_le_mul phi rpow (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^7)
   ((by norm_num:(0:ℝ)≤ 1/9600).trans phi)
 have xpow:1/(scale n:ℝ)^8≤ extra n:=by
   have eq:(1/2457600:ℝ)/(scale n:ℝ)^7=((1/9600:ℝ)*(1/(scale n:ℝ)^7))/256:=by ring
   rw [eq] at xlo
   dsimp [extra]
   linarith only [xlo,prod]
 exact ⟨cap.1,cap.2.1,cap.2.2.1,cap.2.2.2,
   by linarith only [gates.2.2.2.2],rpow,phi,xpow,corrected'.2.trans gates.2.2.2.2⟩
theorem lower_bounds:∀ᶠ n in atTop,
   1/(scale n:ℝ)^6000≤ eta n∧1/(scale n:ℝ)^7000≤ beta n ∧
   1/(scale n:ℝ)^6000≤ t n:=by
 filter_upwards [capacity,KzCaseAFinishScales.inputs,KzCaseAFinishScales.lower_bounds,
   KzCaseAFinishScales.margins,
   separated 900 6000 (by decide) 1 (1/2) (by norm_num),
   separated 5000 6000 (by decide) 1 (1/4) (by norm_num),
   separated 6800 7000 (by decide) 1 (1/6) (by norm_num),
   separated 8 7000 (by decide) 1 (1/4) (by norm_num),
   separated 5000 7000 (by decide) 1 (1/8) (by norm_num),
   separated 5000 6000 (by decide) 1 (1/16) (by norm_num),
   (inverse_power 6000 (by decide) 1).eventually_le_const (by norm_num:(0:ℝ) < 1/2)]
   with n cap inp aux margin aη bη product extra surplus time half
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have ηlo:1/(scale n:ℝ)^6000≤ eta n:=by
   apply le_min
   · have eq:(1/2:ℝ)/(scale n:ℝ)^900=(1/(scale n:ℝ)^900)/2:=by ring
     rw [eq] at aη
     linarith only [aη,margin.1]
   · have eq:(1/4:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/4:=by ring
     rw [eq] at bη
     linarith only [bη,aux.2.2.2.2.2]
 have prod:1/(scale n:ℝ)^6800≤ eta n*u n:=by
   have h:=mul_le_mul ηlo inp.2.1 (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^800)
     ((by positivity:0≤ (1:ℝ)/(scale n:ℝ)^6000).trans ηlo)
   have eq:(1/(scale n:ℝ)^6000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^6800:=by ring
   rwa [eq] at h
 have βlo:1/(scale n:ℝ)^7000≤ beta n:=by
   apply le_min
   · have eq:(1/6:ℝ)/(scale n:ℝ)^6800=(1/(scale n:ℝ)^6800)/6:=by ring
     rw [eq] at product
     linarith only [product,prod]
   · apply le_min
     · have eq:(1/4:ℝ)/(scale n:ℝ)^8=(1/(scale n:ℝ)^8)/4:=by ring
       rw [eq] at extra
       linarith only [extra,cap.2.2.2.2.2.2.2.1]
     · have eq:(1/8:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/8:=by ring
       rw [eq] at surplus
       linarith only [surplus,aux.2.2.2.2.2]
 have tlo:1/(scale n:ℝ)^6000≤ t n:=by
   apply le_min half
   have eq:(1/16:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/16:=by ring
   rw [eq] at time
   linarith only [time,aux.2.2.2.2.2]
 exact ⟨ηlo,βlo,tlo⟩
noncomputable def tolerance (n:ℕ):ℝ :=
 KzNibblePolynomialMargin.tolerance ((palette n)^2/5) (beta n/20)
theorem tolerance_lower:∀ᶠ n in atTop,
   1/(scale n:ℝ)^50000≤ tolerance n:=by
 let c:ℝ:=Real.exp (-2)/(5*20^7*1073741824)
 have c0:0 < c:=by dsimp [c]; positivity
 filter_upwards [capacity,lower_bounds,separated 49014 50000 (by decide) 1 c c0]
   with n cap lower gap
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have r2:=pow_le_pow_left₀ (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^7) cap.2.2.2.2.2.1 2
 have b7:=pow_le_pow_left₀ (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^7000) lower.2.1 7
 have prod:=mul_le_mul r2 b7 (by positivity:0≤ ((1:ℝ)/(scale n:ℝ)^7000)^7)
   (sq_nonneg (palette n))
 have bound:=mul_le_mul_of_nonneg_left prod c0.le
 have eq:c*((1/(scale n:ℝ)^7)^2*(1/(scale n:ℝ)^7000)^7)=c/(scale n:ℝ)^49014:=by
   simp only [div_pow,one_pow,← pow_mul]
   ring
 have eq':c*((palette n)^2*(beta n)^7)=tolerance n:=by
   dsimp [c,tolerance,KzNibblePolynomialMargin.tolerance]
   ring
 rw [eq,eq'] at bound
 exact gap.le.trans bound
theorem gates:∀ᶠ n:ℕ in atTop,
   0 < zeta n∧zeta n≤ 1/8∧zeta n≤ tolerance n/20 ∧
   zeta n≤ beta n/10∧zeta n≤ (1-palette n)/2 ∧
   2≤ beta n*n∧10≤ zeta n*n∧18≤ (zeta n)^3*n ∧
   72*(6:ℝ)^4≤ (tolerance n)^3*(5*n+2) ∧
   8≤ extra n*n∧8≤ (auxiliary n).surplus*n:=by
 have growBeta:=KzThresholdVariable.grow 7000 1 (by norm_num) beta
   (lower_bounds.mono (fun _ h => h.2.1))
 have growZeta:Tendsto (fun n:ℕ => zeta n*n) atTop atTop :=
   KzThresholdVariable.grow 60000 1 (by norm_num) zeta (Eventually.of_forall (fun _ => le_rfl))
 have growExtra:=KzThresholdVariable.grow 8 1 (by norm_num) extra
   (capacity.mono (fun _ h => h.2.2.2.2.2.2.2.1))
 have growSurplus:=KzThresholdVariable.grow 5000 1 (by norm_num)
   (fun n => (auxiliary n).surplus) (KzCaseAFinishScales.lower_bounds.mono (fun _ h => h.2.2.2.2.2))
 filter_upwards [capacity,lower_bounds,tolerance_lower,
   (inverse_power 60000 (by decide) 1).eventually_le_const (by norm_num:(0:ℝ) < 1/8),
   separated 50000 60000 (by decide) 1 (1/20) (by norm_num),
   separated 7000 60000 (by decide) 1 (1/10) (by norm_num),
   growBeta.eventually_ge_atTop 2,growZeta.eventually_ge_atTop 10,
   (n_div_power 180000).eventually_ge_atTop 18,
   (n_div_power 150000).eventually_ge_atTop (72*(6:ℝ)^4),
   growExtra.eventually_ge_atTop 8,growSurplus.eventually_ge_atTop 8]
   with n cap lower tol small reg betaGate betaLarge zetaLarge cubic large extraLarge surplusLarge
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have z0:0 < zeta n:=by dsimp [zeta]; positivity
 have ztol:zeta n≤ tolerance n/20:=by
   have eq:(1/20:ℝ)/(scale n:ℝ)^50000=(1/(scale n:ℝ)^50000)/20:=by ring
   rw [eq] at reg
   change 1/(scale n:ℝ)^60000≤ _
   linarith only [reg,tol]
 have zb:zeta n≤ beta n/10:=by
   have eq:(1/10:ℝ)/(scale n:ℝ)^7000=(1/(scale n:ℝ)^7000)/10:=by ring
   rw [eq] at betaGate
   change 1/(scale n:ℝ)^60000≤ _
   linarith only [betaGate,lower.2.1]
 have zr:zeta n≤ (1-palette n)/2:=by
   change zeta n≤ 1/8 at small
   linarith only [small,cap.2.2.2.2.2.2.2.2]
 have zcube:18≤ (zeta n)^3*n:=by
   have eq:(zeta n)^3*n=(n:ℝ)/(scale n:ℝ)^180000:=by
     dsimp [zeta]
     simp only [div_pow,one_pow,← pow_mul]
     ring
   rwa [eq]
 have regularity:72*(6:ℝ)^4≤ (tolerance n)^3*(5*n+2):=by
   have c:=pow_le_pow_left₀ (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^50000) tol 3
   have h:=mul_le_mul c (show (n:ℝ)≤ 5*n+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
     (Nat.cast_nonneg n) (pow_nonneg ((by positivity:0≤ (1:ℝ)/(scale n:ℝ)^50000).trans tol) 3)
   have eq:(1/(scale n:ℝ)^50000)^3*n=(n:ℝ)/(scale n:ℝ)^150000:=by
     simp only [div_pow,one_pow,← pow_mul]
     ring
   rw [eq] at h
   exact large.trans h
 exact ⟨z0,small,ztol,zb,zr,betaLarge,zetaLarge,zcube,regularity,extraLarge,surplusLarge⟩
end KzCaseAFinishGeometry
end
section
namespace KzCaseAFinishCatalogue
open Filter Topology Finset KzCoupling KzFinishingLaw KzReservoir KzCyclicPrescribed
open KzExactRequest KzCaseACoreScales KzCaseAFinishScales KzCaseAFinishGeometry
noncomputable def error (n:ℕ):ℝ :=
 KzFinishingEstimateFinite.error n (p n) (eta n) (u n) (beta n) (t n) (zeta n)
   ⌈(palette n/2)*n⌉₊+
 (2*(n:ℝ)+1)*(2*Real.exp (-((auxiliary n).middle*u n*n)/8))+
 2*Real.exp (-(auxiliary n).middle*n/4)+
 ((2*(n:ℝ)+1)^2*Real.exp (1-(min (auxiliary n).absorber (u n))^3*n/12)+
   2*Real.exp (-(auxiliary n).absorber*n/4))
theorem finishing:∀ᶠ n:ℕ in atTop,
   ∀ (hn:0 < n) {Ω:Type*} [Fintype Ω] (ρ:Ω→ℝ),(∀ w,0≤ ρ w) →
     ∀ (V:Ω→Host n→Bool) (C:Ω→Fin n→Bool) (W:Ω→Field n),
     HasLaw ρ V (fun _ => 1/4800)→HasLaw ρ C (fun _ => palette n) →
     HasLaw ρ W (rates (mu n) (mu n)) →
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) →
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) →
     prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w))
       (bitSet (C w) ∪ rainbowPool (W w)) (density n) (xi n))≤ error n:=by
 filter_upwards [KzCaseAFinishScales.inputs,KzCaseAFinishScales.valid,
   rounding_gates,sampling_gates,capacity,KzCaseAFinishGeometry.gates]
   with n inp valid rounding sampling cap gates
 intro hn Ω _ ρ nn V C W vl cl wl vd cd
 have μ0:0 < mu n:=by
   have D0:(0:ℝ) < KzThreshold.scale n:=by exact_mod_cast KzThreshold.scale_pos n
   exact lt_of_lt_of_le (by positivity) inp.1
 have ξ0:0 < xi n:=by
   have D0:(0:ℝ) < KzThreshold.scale n:=by exact_mod_cast KzThreshold.scale_pos n
   exact lt_of_lt_of_le (by positivity) inp.2.2.1
 exact KzCaseAFinishingFinite.cyclic_finishing hn (auxiliary n) (1/4800) (palette n)
   (density n) (mu n) (xi n) (zeta n)
   (by norm_num) cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1 cap.2.2.2.2.1
   μ0 inp.2.2.2.2.1 ξ0 valid
   rounding.1 rounding.2.1 rounding.2.2.1 rounding.2.2.2
   sampling.1 sampling.2.1 sampling.2.2
   gates.1 gates.2.1 gates.2.2.1 gates.2.2.2.1 gates.2.2.2.2.1
   gates.2.2.2.2.2.1 gates.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.1
   gates.2.2.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.2.2.2
   ρ nn V C W vl cl wl vd cd
end KzCaseAFinishCatalogue
end
section
namespace KzCaseAFinishAmplification
open Filter Topology KzThreshold KzCaseAFinishGeometry
noncomputable def error (n:ℕ):ℝ :=
 (64*(2*(n:ℝ)+1)^3)^2/
   ((⌊beta n*n⌋₊:ℝ)*(p n/2)^2*(⌈(palette n/2)*n⌉₊:ℝ))^4
theorem bound:∀ᶠ n:ℕ in atTop,
   error n≤ ((64*3^3)^2*(4*19200^2)^4:ℝ)*(scale n:ℝ)^28028/(n:ℝ)^2:=by
 filter_upwards [capacity,lower_bounds,gates,eventually_ge_atTop 1] with n cap lower gates hn
 have n0:(0:ℝ) < n:=by exact_mod_cast hn
 have n1:(1:ℝ)≤ n:=by exact_mod_cast hn
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 let b:ℝ:=⌊beta n*n⌋₊
 let a:ℝ:=⌈(palette n/2)*n⌉₊
 have bn:beta n*n/2≤ b:=by
   have h:=Nat.lt_floor_add_one (beta n*n)
   change beta n*n < b+1 at h
   linarith only [h,gates.2.2.2.2.2.1]
 have blo:(n:ℝ)/(2*(scale n:ℝ)^7000)≤ b:=by
   have h:=mul_le_mul_of_nonneg_right lower.2.1 n0.le
   have eq:(n:ℝ)/(2*(scale n:ℝ)^7000)=((1/(scale n:ℝ)^7000)*n)/2:=by ring
   rw [eq]
   linarith only [h,bn]
 have alo:(n:ℝ)/(2*(scale n:ℝ)^7)≤ a:=by
   have h:=mul_le_mul_of_nonneg_right cap.2.2.2.2.2.1 n0.le
   have ac:=Nat.le_ceil ((palette n/2)*n)
   change (palette n/2)*n≤ a at ac
   have eq:(n:ℝ)/(2*(scale n:ℝ)^7)=((1/(scale n:ℝ)^7)*n)/2:=by ring
   rw [eq]
   linarith only [h,ac]
 have plo:(1/19200:ℝ)≤ p n/2:=by linarith only [cap.2.2.2.2.2.2.1]
 have p2:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤ 1/19200) plo 2
 have b0:0≤ b:=(by positivity:(0:ℝ)≤ (n:ℝ)/(2*(scale n:ℝ)^7000)).trans blo
 have first:=mul_le_mul blo p2 (by norm_num:(0:ℝ)≤ (1/19200:ℝ)^2) b0
 have both:=mul_le_mul first alo (by positivity:(0:ℝ)≤ (n:ℝ)/(2*(scale n:ℝ)^7))
   (mul_nonneg b0 (sq_nonneg (p n/2)))
 let base:ℝ:=(n:ℝ)^2/(4*19200^2*(scale n:ℝ)^7007)
 have base0:0 < base:=by dsimp [base]; positivity
 have baseEq:((n:ℝ)/(2*(scale n:ℝ)^7000))*(1/19200:ℝ)^2*((n:ℝ)/(2*(scale n:ℝ)^7))=base:=by
   dsimp [base]
   field_simp
   <;> ring
 rw [baseEq] at both
 have denominator:=pow_le_pow_left₀ base0.le both 4
 have host:2*(n:ℝ)+1≤ 3*n:=by linarith only [n1]
 have host3:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤ 2*n+1) host 3
 have numerator:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤ 64*(2*n+1)^3)
   (mul_le_mul_of_nonneg_left host3 (by norm_num:(0:ℝ)≤ 64)) 2
 change (64*(2*(n:ℝ)+1)^3)^2/(b*(p n/2)^2*a)^4≤ _
 calc
   _≤ (64*(2*(n:ℝ)+1)^3)^2/base^4 :=
     div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos base0 4) denominator
   _≤ (64*(3*(n:ℝ))^3)^2/base^4:=div_le_div_of_nonneg_right numerator (pow_pos base0 4).le
   _=_:=by
     dsimp [base]
     field_simp
     <;> ring
theorem tendsto_error:Tendsto error atTop (𝓝 0):=by
 have invn:Tendsto (fun n:ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have limit:=((power_div_n 28028).mul invn).const_mul ((64*3^3)^2*(4*19200^2)^4:ℝ)
 simp only [mul_zero] at limit
 apply squeeze_zero' (Eventually.of_forall (fun n => by unfold error; positivity)) _ limit
 filter_upwards [bound] with n h
 exact h.trans_eq (by ring)
end KzCaseAFinishAmplification
end
section
namespace KzCaseAFinishError
open Filter Topology KzThreshold KzCaseAFinishScales KzCaseAFinishGeometry
theorem coefficients:∀ᶠ n in atTop,
   (1/8:ℝ)/(scale n:ℝ)^6800≤ eta n*u n/8 ∧
   (1/8:ℝ)/(scale n:ℝ)^5800≤ (auxiliary n).middle*u n/8 ∧
   (1/4:ℝ)/(scale n:ℝ)^5000≤ (auxiliary n).middle/4 ∧
   (1/12:ℝ)/(scale n:ℝ)^15000≤ (min (auxiliary n).absorber (u n))^3/12 ∧
   (1/4:ℝ)/(scale n:ℝ)^5000≤ (auxiliary n).absorber/4 ∧
   1/(scale n:ℝ)^12000≤ (t n)^2:=by
 filter_upwards [KzCaseAFinishScales.inputs,KzCaseAFinishScales.lower_bounds,
   KzCaseAFinishGeometry.lower_bounds,sampling_coefficients] with n inp aux geometry sample
 have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
 have first:=mul_le_mul geometry.1 inp.2.1 (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^800)
   ((by positivity:0≤ (1:ℝ)/(scale n:ℝ)^6000).trans geometry.1)
 have second:=mul_le_mul aux.2.1 inp.2.1 (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^800)
   ((by positivity:0≤ (1:ℝ)/(scale n:ℝ)^5000).trans aux.2.1)
 have eq1:(1/(scale n:ℝ)^6000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^6800:=by ring
 have eq2:(1/(scale n:ℝ)^5000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^5800:=by ring
 rw [eq1] at first
 rw [eq2] at second
 have square:=pow_le_pow_left₀ (by positivity:0≤ (1:ℝ)/(scale n:ℝ)^6000) geometry.2.2 2
 have eq3:(1/(scale n:ℝ)^6000)^2=1/(scale n:ℝ)^12000:=by
   simp only [div_pow,one_pow,← pow_mul]
 rw [eq3] at square
 refine ⟨?_,?_,?_,?_,?_,square⟩
 · have eq:(1/8:ℝ)/(scale n:ℝ)^6800=(1/(scale n:ℝ)^6800)/8:=by ring
   rw [eq]; linarith only [first]
 · have eq:(1/8:ℝ)/(scale n:ℝ)^5800=(1/(scale n:ℝ)^5800)/8:=by ring
   rw [eq]; linarith only [second]
 · have eq:(1/4:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/4:=by ring
   rw [eq]; linarith only [aux.2.1]
 · have eq:(1/12:ℝ)/(scale n:ℝ)^15000=(1/(scale n:ℝ)^15000)/12:=by ring
   rw [eq]; linarith only [sample.2.2]
 · have eq:(1/4:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/4:=by ring
   rw [eq]; linarith only [aux.1]
theorem tendsto_error:Tendsto KzCaseAFinishCatalogue.error atTop (𝓝 0):=by
 have regularity:=(KzThresholdTails.regularity 180000 0 (1/54) (by norm_num)).const_mul 4
 have a1:=KzThresholdVariable.concentration 6800 1 (1/8) (by norm_num)
   (fun n => eta n*u n/8) (coefficients.mono (fun _ h => h.1))
 have a0:=KzThresholdVariable.concentration 6800 0 (1/8) (by norm_num)
   (fun n => eta n*u n/8) (coefficients.mono (fun _ h => h.1))
 have t0:=KzThresholdVariable.concentration 12000 0 1 (by norm_num)
   (fun n => (t n)^2) (coefficients.mono (fun _ h => h.2.2.2.2.2))
 have b1:=KzThresholdVariable.concentration 5800 1 (1/8) (by norm_num)
   (fun n => (auxiliary n).middle*u n/8) (coefficients.mono (fun _ h => h.2.1))
 have b0:=KzThresholdVariable.concentration 5800 0 (1/8) (by norm_num)
   (fun n => (auxiliary n).middle*u n/8) (coefficients.mono (fun _ h => h.2.1))
 have middle:=KzThresholdVariable.concentration 5000 0 (1/4) (by norm_num)
   (fun n => (auxiliary n).middle/4) (coefficients.mono (fun _ h => h.2.2.1))
 have c2:=KzThresholdVariable.concentration 15000 2 (1/12) (by norm_num)
   (fun n => (min (auxiliary n).absorber (u n))^3/12) (coefficients.mono (fun _ h => h.2.2.2.1))
 have c1:=KzThresholdVariable.concentration 15000 1 (1/12) (by norm_num)
   (fun n => (min (auxiliary n).absorber (u n))^3/12) (coefficients.mono (fun _ h => h.2.2.2.1))
 have c0:=KzThresholdVariable.concentration 15000 0 (1/12) (by norm_num)
   (fun n => (min (auxiliary n).absorber (u n))^3/12) (coefficients.mono (fun _ h => h.2.2.2.1))
 have absorber:=KzThresholdVariable.concentration 5000 0 (1/4) (by norm_num)
   (fun n => (auxiliary n).absorber/4) (coefficients.mono (fun _ h => h.2.2.2.2.1))
 have almost:=((regularity.add KzCaseAFinishAmplification.tendsto_error).add
   ((a1.const_mul 4).add (a0.const_mul 2))).add (t0.const_mul 2)
 have path:=(((c2.const_mul 4).add (c1.const_mul 4)).add c0).const_mul (Real.exp 1)
 have total:=((almost.add ((b1.const_mul 4).add (b0.const_mul 2))).add
   (middle.const_mul 2)).add (path.add (absorber.const_mul 2))
 simp only [mul_zero,add_zero] at total
 apply total.congr
 intro n
 have κ:(zeta n)^3/54=(1/54:ℝ)/(scale n:ℝ)^180000:=by
   dsimp [zeta]
   simp only [div_pow,one_pow,← pow_mul]
   ring
 have pathid:Real.exp (1-(min (auxiliary n).absorber (u n))^3*n/12)=
     Real.exp 1*Real.exp (-((min (auxiliary n).absorber (u n))^3/12)*n):=by
   rw [← Real.exp_add]
   congr 1
   ring
 unfold KzCaseAFinishCatalogue.error KzFinishingEstimateFinite.error
 rw [κ,pathid]
 unfold KzCaseAFinishAmplification.error
 simp only [pow_zero,pow_one,one_mul]
 ring
end KzCaseAFinishError
end
section
namespace KzCoreCompletionFinite
universe u
open Finset KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
 KzExactRequest KzThinning KzConditionalRepletion KzDistributive KzRandomSwitcher
 KzCoreCompletion
private theorem union {Ω:Type u} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (A B C:Ω→Prop) (imp:∀ w,A w→B w ∨ C w):prob ρ A≤ prob ρ B+prob ρ C:=KzFinishingLaw.prob_le_union ρ nn imp
theorem completion {n:ℕ} (hn:0 < n) (P r e μ ξ B:ℝ) (ξ0:0 < ξ) (ξ1:ξ≤ 1)
   (finish:∀ {Θ:Type u} [Fintype Θ] (ρ:Θ→ℝ),(∀ w,0≤ ρ w) →
     ∀ (V:Θ→Host n→Bool) (C:Θ→Fin n→Bool) (W:Θ→Field n),
     HasLaw ρ V (fun _ => P)→HasLaw ρ C (fun _ => r)→HasLaw ρ W (rates (μ/2) (μ/2)) →
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) →
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) →
     prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w))
       (bitSet (C w) ∪ rainbowPool (W w)) e (ξ/4))≤ B)
   {Ω:Type u} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (C:Ω→Fin n→Bool) (W:Ω→Field n)
   (vl:HasLaw ρ V (fun _ => P)) (cl:HasLaw ρ C (fun _ => r)) (wl:HasLaw ρ W (rates μ μ))
   (vd:∀ w,Disjoint (bitSet (V w)) (verts (W w)))
   (cd:∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w)))
   (X:Ω→Finset (Host n)) (G:Ω→Finset (Fin n)) :
   prob ρ (fun w => Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (G w) (W w) e ξ ∧
     ¬∃ M,Covers (nd n hn) M (X w) (bitSet (V w) ∪ verts (W w)) (G w)) ≤
     B+2*n*Real.exp (-ξ^2*n/3072):=by
 classical
 let rate (_:Fin n ⊕ Host n):=(1/2:ℝ)
 let ρ':=extend ρ rate
 let S (w:Ω × Field n):=masked false (W w.1) w.2
 let Z (w:Ω × Field n):=verts (W w.1) ∩ bitSet (fun i => w.2 (.inr i))
 have nn' (w):0≤ ρ' w:=mul_nonneg (nn _) (weight_nonneg rate (by intro; norm_num [rate]) (by intro; norm_num [rate]) _)
 have law:HasLaw ρ' S (rates (μ/2) (μ/2)):=by
   have h:=thin_law ρ W (rates μ μ) rate wl false
   have eq:(fun i:Fin n ⊕ Host n => rates μ μ i*(1-rate i))=rates (μ/2) (μ/2):=by
     funext i; cases i <;> simp [rates,rate] <;> ring
   simpa only [Bool.false_eq_true,↓reduceIte,eq] using h
 have sv (w:Ω × Field n):verts (S w) ⊆ verts (W w.1):=by
   intro i hi; exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
 have sc (w:Ω × Field n):rainbowPool (S w) ⊆ rainbowPool (W w.1):=by
   intro i hi; exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
 have sep (w:Ω × Field n):Disjoint (Z w) (verts (S w)):=by
   apply disjoint_left.mpr
   intro i z s
   have m:=(mem_filter.mp (mem_inter.mp z).2).2
   have neg:=(Bool.and_eq_true_iff.mp (mem_filter.mp s).2).2
   change w.2 (.inr i)=true at m
   simp [m] at neg
 let Bad (w:Ω × Field n):=¬Exact hn (bitSet (V w.1) ∪ verts (S w)) (bitSet (C w.1) ∪ rainbowPool (S w)) e (ξ/4)
 have bf:prob ρ' Bad≤ B:=finish ρ' nn' _ _ S (lift_law ρ rate V _ vl) (lift_law ρ rate C _ cl)
   law (fun w => (vd _).mono_right (sv w)) (fun w => (cd _).mono_right (sc w))
 let R (w:Ω):=Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (G w) (W w) e ξ
 let Lost (w:Ω × Field n):=R w.1∧¬Replete hn (X w.1) (Z w) ((ξ/4)*n)
 have norm:∑ w,ρ w=1:=by
   have eq:=vl (fun _ => True)
   have norm':(∑ z:Host n→Bool,bitMass P z)=1:=by
     simpa using bit_cylinders (A:=Host n) P ∅
   exact (by simpa [prob,mass,weight,bitMass] using eq:(∑ w,ρ w)=∑ z:Host n→Bool,bitMass P z).trans norm'
 have badLoss:prob ρ' Lost≤ 2*n*Real.exp (-ξ^2*n/3072):=by
   apply average ρ nn norm (1/2) (fun w m => Lost (w,m)) (2*n*Real.exp (-ξ^2*n/3072))
   intro w
   by_cases ok:R w
   · change prob (bitMass (1/2)) (fun m:Field n => R w ∧
       ¬Replete hn (X w) (verts (W w) ∩ bitSet (fun i => m (.inr i))) ((ξ/4)*n))≤ _
     simp only [ok,true_and]
     exact (project_mask (K:=Fin n) (1/2) (fun z => ¬Replete hn (X w) (verts (W w) ∩ bitSet z) ((ξ/4)*n))).le.trans
       (by
         have h:=KzRepletionFinite.fraction (1/2:ℝ) ξ (by norm_num) (by norm_num) ξ0 ξ1 hn _ _ ok.rich
         convert h using 1 <;> congr 1 <;> ring)
   · simpa [prob,Lost,ok] using (show (0:ℝ)≤ 2*n*Real.exp (-ξ^2*n/3072) by positivity)
 let Fail (w:Ω):=R w∧¬∃ M,Covers (nd n hn) M (X w) (bitSet (V w) ∪ verts (W w)) (G w)
 change prob ρ Fail≤ B+2*n*Real.exp (-ξ^2*n/3072)
 rw [← marginal ρ rate Fail]
 have inclusion (w:Ω × Field n) (bad:Fail w.1):Bad w ∨ Lost w:=by
   by_contra! no
   have good:Exact hn _ _ e (ξ/4):=not_not.mp no.1
   have rich:Replete hn (X w.1) (Z w) ((ξ/4)*n):=by
     by_contra h; exact no.2 ⟨bad.1,h⟩
   have zsub:Z w ⊆ verts (W w.1):=inter_subset_left
   have small:bitSet (V w.1) ∪ verts (S w) ⊆ bitSet (V w.1) ∪ verts (W w.1):=union_subset_union Subset.rfl (sv w)
   obtain ⟨M,h⟩:=good (X w.1) (Z w) (G w.1) (bad.1.clean.mono_right small)
     (disjoint_union_right.mpr ⟨(vd _).symm.mono_left zsub,sep w⟩)
     (bad.1.clean.mono_right (zsub.trans subset_union_right))
     ((union_subset_union Subset.rfl (sc w)).trans bad.1.reserve) bad.1.size bad.1.low bad.1.high rich
   exact bad.2 ⟨M,{h with targets:=h.targets.trans (union_subset small (zsub.trans subset_union_right))}⟩
 exact (union ρ' nn' _ Bad Lost inclusion).trans (by linarith only [bf,badLoss])
end KzCoreCompletionFinite
end
section
namespace KzCorePalette
open Finset SimpleGraph KzCoreLeaves KzCyclicPrescribed KzRandomSwitcher
noncomputable def used {I:Type*} [Fintype I] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph I) (f:I ↪ Host n):Finset (Fin n):=by
 classical
 exact G.edgeFinset.image (Sym2.lift ⟨fun a b => nd n hn (f a) (f b),fun a b => nd_symm hn _ _⟩)
theorem mem_used {I:Type*} [Fintype I] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph I) (f:I ↪ Host n) (c:Fin n) :
   c∈used hn G f ↔ ∃ a b,G.Adj a b∧nd n hn (f a) (f b)=c:=by
 classical
 unfold used
 constructor
 · intro h
   obtain ⟨z,hz,eq⟩:=mem_image.mp h
   induction z using Sym2.ind with
   | _ a b => exact ⟨a,b,by simpa using hz,eq⟩
 · rintro ⟨a,b,ab,eq⟩
   exact mem_image.mpr ⟨s(a,b),by simpa using ab,eq⟩
open Classical in
theorem card_used {I:Type*} [Fintype I] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph I) (f:I ↪ Host n) (rain:Rainbow (nd n hn) f G.Adj) :
   (used hn G f).card=G.edgeFinset.card:=by
 classical
 unfold used
 apply card_image_of_injOn
 intro z hz w hw eq
 induction z using Sym2.ind with
 | _ a b =>
   induction w using Sym2.ind with
   | _ x y =>
     apply Sym2.eq_iff.mpr
     exact rain (by simpa using hz) (by simpa using hw) eq
theorem unused_card {I:Type*} [Fintype I] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph I) (tree:G.IsTree) (f:I ↪ Host n)
   (rain:Rainbow (nd n hn) f G.Adj) (m:ℕ) (size:Fintype.card I+m=n+1) :
   (univ \ used hn G f).card=m:=by
 classical
 have edges:=tree.card_edgeFinset
 have count:=card_used hn G f rain
 have comp:=card_sdiff_add_card_eq_card (subset_univ (used hn G f))
 simp only [card_univ,Fintype.card_fin] at comp
 omega
theorem avoided {I:Type*} [Fintype I] {n:ℕ} (hn:0 < n)
   (G:SimpleGraph I) (f:I ↪ Host n) (C:Finset (Fin n))
   (avoid:∀ a b,G.Adj a b→nd n hn (f a) (f b) ∉ C) :
   C ⊆ univ \ used hn G f:=by
 intro c hc
 refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
 rintro used
 obtain ⟨a,b,ab,eq⟩:=(mem_used hn G f c).mp used
 exact avoid a b ab (eq ▸ hc)
end KzCorePalette
end
section
namespace KzLeafAttachment
open Finset SimpleGraph KzLeafPeeling KzCoreLeaves KzCyclicPrescribed
open KzRandomSwitcher KzDistributive KzAnchoredStarsFinite
theorem anchors_eq {A:Type*} [DecidableEq A] {n:ℕ} (K Q:Finset A)
   (parent:Q ↪ K) (f:K ↪ Host n) :
   anchors (univ.image (fun x:Q => (parent x).val)) K f=univ.image (parent.trans f):=by
 classical
 ext v
 constructor
 · intro h
   obtain ⟨a,ha,rfl⟩:=mem_image.mp h
   obtain ⟨x,_,eq⟩:=mem_image.mp (mem_filter.mp ha).2
   exact mem_image.mpr ⟨x,mem_univ _,congrArg f (Subtype.ext eq)⟩
 · intro h
   obtain ⟨x,_,rfl⟩:=mem_image.mp h
   exact mem_image.mpr ⟨parent x,mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ x)⟩,rfl⟩
theorem restore {A:Type*} [Fintype A] [DecidableEq A] (G:SimpleGraph A) (Q:Finset A)
   (parent:Q ↪ (univ \ Q:Finset A))
   (leaf:∀ x:Q,At G univ x.val (parent x).val) {n:ℕ} (hn:0 < n)
   (f:(univ \ Q:Finset A) ↪ Host n)
   (old:Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
   (V:Finset (Host n)) (C:Finset (Fin n))
   (freshV:Disjoint (univ.image f) V)
   (freshC:∀ a b,G.Adj a.val b.val→nd n hn (f a) (f b) ∉ C)
   {M:Finset (Host n × Host n)} (matching:Covers (nd n hn) M (univ.image (parent.trans f)) V C) :
   ∃ g:A ↪ Host n,Rainbow (nd n hn) g G.Adj:=by
 obtain ⟨e,left,right,adj⟩:=KzPeelingGraph.attach_any (subset_univ Q) parent leaf
 obtain ⟨h,fixed,rain⟩:=KzCoreLeaves.extend (nd n hn) (nd_symm hn) f parent
   (fun a b => G.Adj a.val b.val) old V C freshV freshC matching
 have transferred:Rainbow (nd n hn) (e.symm.toEmbedding.trans h)
     (fun a b:(univ:Finset A) => G.Adj a.val b.val) :=
   KzInducedEmbedding.transport e h (nd n hn)
   (Attached (fun a b => G.Adj a.val b.val) parent)
   (fun a b:(univ:Finset A) => G.Adj a.val b.val) adj rain
 let inc:A ↪ (univ:Finset A):=⟨fun a => ⟨a,mem_univ _⟩,fun _ _ eq => congrArg Subtype.val eq⟩
 refine ⟨inc.trans (e.symm.toEmbedding.trans h),?_⟩
 intro a b x y ab xy eq
 rcases transferred ab xy eq with ⟨ax,by'⟩|⟨ay,bx⟩
 · exact .inl ⟨congrArg Subtype.val ax,congrArg Subtype.val by'⟩
 · exact .inr ⟨congrArg Subtype.val ay,congrArg Subtype.val bx⟩
end KzLeafAttachment
end
section
namespace KzLeafCompletionFinite
universe u v
open Finset SimpleGraph KzReservoir KzCoupling KzFinishingLaw KzCyclicPrescribed
open KzExactRequest KzCoreCompletion KzConditionalRepletion KzDistributive
open KzRandomSwitcher KzLeafPeeling KzCoreLeaves KzAnchoredStarsFinite
theorem finish {A:Type v} [Fintype A] [DecidableEq A] (G:SimpleGraph A) (Q:Finset A)
   (parent:Q ↪ (univ \ Q:Finset A)) (leaf:∀ x:Q,At G univ x.val (parent x).val)
   (tree:(G.induce ((univ \ Q:Finset A):Set A)).IsTree)
   {n:ℕ} (hn:0 < n) (order:Fintype.card A=n+1) (P r e μ ξ Bnear Bfinish:ℝ)
   (ξ0:0 < ξ) (ξ1:ξ≤ 1) (low:e*n/2≤ (Q.card:ℝ)) (high:(Q.card:ℝ)≤ e*n)
   (total:Bnear+Bfinish+2*n*Real.exp (-ξ^2*n/3072) < 1)
   (exactFinish:∀ {Θ:Type u} [Fintype Θ] (ρ:Θ→ℝ),(∀ w,0≤ ρ w) →
     ∀ (V:Θ→Host n→Bool) (C:Θ→Fin n→Bool) (W:Θ→Field n),
     HasLaw ρ V (fun _ => P)→HasLaw ρ C (fun _ => r)→HasLaw ρ W (rates (μ/2) (μ/2)) →
     (∀ w,Disjoint (bitSet (V w)) (verts (W w))) →
     (∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w))) →
     prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w))
       (bitSet (C w) ∪ rainbowPool (W w)) e (ξ/4))≤ Bfinish)
   {Ω:Type u} [Fintype Ω] (ρ:Ω→ℝ) (nn:∀ w,0≤ ρ w)
   (V:Ω→Host n→Bool) (C:Ω→Fin n→Bool) (W:Ω→Field n)
   (f:Ω→(univ \ Q:Finset A) ↪ Host n)
   (vl:HasLaw ρ V (fun _ => P)) (cl:HasLaw ρ C (fun _ => r)) (wl:HasLaw ρ W (rates μ μ))
   (vd:∀ w,Disjoint (bitSet (V w)) (verts (W w)))
   (cd:∀ w,Disjoint (bitSet (C w)) (rainbowPool (W w)))
   (embedding:prob ρ (fun w => ¬Anchored hn G (univ \ Q)
     (univ.image (fun x:Q => (parent x).val)) (f w)
     (univ \ (bitSet (V w) ∪ verts (W w)))
     (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) (ξ*n))≤ Bnear) :
   ∃ g:A ↪ Host n,Rainbow (nd n hn) g G.Adj:=by
 classical
 let K:=univ \ Q
 let U:=univ.image (fun x:Q => (parent x).val)
 let H:=G.induce (K:Set A)
 let X (w:Ω):=anchors U K (f w)
 let D (w:Ω):=univ \ KzCorePalette.used hn H (f w)
 let Good (w:Ω):=Anchored hn G K U (f w)
   (univ \ (bitSet (V w) ∪ verts (W w)))
   (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w)) (ξ*n)
 have sources (w):X w=univ.image (parent.trans (f w)):=KzLeafAttachment.anchors_eq K Q parent (f w)
 have xcard (w):(X w).card=Q.card:=by
   rw [sources]
   simp only [card_image_of_injective _ (parent.trans (f w)).injective,card_univ,Fintype.card_coe]
 have size:Fintype.card K+Q.card=n+1:=by
   have h:=card_sdiff_add_card_eq_card (subset_univ Q)
   rw [Fintype.card_coe]
   simpa only [K,card_univ,order] using h
 have fresh (w) (ok:Good w):Disjoint (univ.image (f w)) (bitSet (V w) ∪ verts (W w)):=by
   apply Finset.disjoint_left.mpr
   intro x hx mem
   obtain ⟨a,_,rfl⟩:=mem_image.mp hx
   exact (mem_sdiff.mp (ok.1.2.1 a)).2 mem
 have ready (w) (ok:Good w):Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (D w) (W w) e ξ:=by
   have dc:(D w).card=Q.card:=KzCorePalette.unused_card hn H tree (f w) ok.1.1 Q.card size
   refine ⟨?_,?_,(xcard w).trans dc.symm,?_,?_,ok.2⟩
   · rw [sources]
     apply (fresh w ok).mono_left
     intro x hx
     obtain ⟨a,_,rfl⟩:=mem_image.mp hx
     exact mem_image_of_mem _ (mem_univ (parent a))
   · exact KzCorePalette.avoided hn H (f w) _
       (fun a b edge => (mem_sdiff.mp (ok.1.2.2 a b edge)).2)
   · simpa only [xcard] using low
   · simpa only [xcard] using high
 have complete:=KzCoreCompletionFinite.completion hn P r e μ ξ Bfinish ξ0 ξ1 exactFinish
   ρ nn V C W vl cl wl vd cd X D
 by_contra no
 let Bad (w:Ω):=Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (D w) (W w) e ξ ∧
   ¬∃ M,Covers (nd n hn) M (X w) (bitSet (V w) ∪ verts (W w)) (D w)
 have all (w):¬Good w ∨ Bad w:=by
   by_cases ok:Good w
   · right
     refine ⟨ready w ok,?_⟩
     rintro ⟨M,covers⟩
     apply no
     rw [sources] at covers
     apply KzLeafAttachment.restore G Q parent leaf hn (f w) ok.1.1 _ _ (fresh w ok) _ covers
     intro a b edge mem
     exact (mem_sdiff.mp mem).2 ((KzCorePalette.mem_used hn H (f w) _).mpr ⟨a,b,edge,rfl⟩)
   · exact .inl ok
 have norm:=KzReservoirEnlargement.norm ρ V (fun _ => P) vl
 have bound:1≤ prob ρ (fun w => ¬Good w)+prob ρ Bad:=by
   simpa [prob,norm] using KzFinishingLaw.prob_le_union ρ nn
     (E:=fun _ => True) (fun w _ => all w)
 change prob ρ (fun w => ¬Good w)≤ Bnear at embedding
 change prob ρ Bad≤ Bfinish+2*n*Real.exp (-ξ^2*n/3072) at complete
 linarith only [bound,embedding,complete,total]
end KzLeafCompletionFinite
end
section
namespace KzCaseACatalogue
open Filter Topology Finset SimpleGraph KzReservoir KzCoupling KzFinishingLaw
open KzCyclicPrescribed KzExactRequest KzThreshold KzCaseACoreScales
open KzCaseANearScales KzCaseAFinishScales KzCaseAFinishGeometry
open KzDistributive KzRandomSwitcher
noncomputable def richness (n:ℕ):ℝ:=q n/(16*(d n:ℝ)^6)
noncomputable def maskError (n:ℕ):ℝ:=2*n*Real.exp (-(richness n)^2*n/3072)
theorem richness_eq (n:ℕ):richness n=(1/16:ℝ)/(scale n:ℝ)^788:=by
 dsimp [richness,q,d]
 push_cast
 ring
theorem mask_tendsto:Tendsto maskError atTop (𝓝 0):=by
 have h:=(KzThresholdDecay.concentration 1576 1 (1/(256*3072)) (by norm_num)).const_mul 2
 simp only [mul_zero] at h
 apply h.congr
 intro n
 unfold maskError
 rw [richness_eq]
 ring
end KzCaseACatalogue
end

open Filter Topology Finset SimpleGraph KzThreshold KzCaseACoreScales KzCyclicPrescribed KzRandomSwitcher
open KzCaseACatalogue KzCaseANearScales KzCaseAFinishScales KzCaseAFinishGeometry
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R1_H1_R1.H2
  have total := KzCaseAFinishError.tendsto_error.add mask_tendsto
  filter_upwards [KzCaseAFinishCatalogue.finishing,
    total.eventually_lt_const (by norm_num : (0:ℝ)+0 < 2/3),
    (KzThresholdFractions.inverse_power 788 (by decide) (1/16)).eventually_le_const
      (by norm_num : (0:ℝ) < 1)] with n finish total rich1
  dsimp only
  intro G _ info
  obtain ⟨hn,c,diag,colour,Q,parent,qcard,leaf,ktree,Ω,inst,θ,V,C,W,g,pos,vl,cl,wl,apart,bound⟩ := info
  letI := inst
  have ceq : c = nd n hn := by
    funext x y
    by_cases h : x=y
    · subst y; simp [diag,nd]
    exact (colour x y _ h).mpr ((nd_eq_iff hn h _).mp rfl)
  subst c
  have D0:(0:ℝ) < scale n:=by exact_mod_cast scale_pos n
  have ξ0:0 < richness n:=by rw [richness_eq]; positivity
  have ξ1:richness n≤ 1:=by rwa [richness_eq]
  have count:density n*n=(Q.card:ℝ):=by
    change Q.card=leaves n at qcard
    rw [qcard]
    dsimp [density]
    field_simp
  have μeq:(q n/2)/2=mu n:=by dsimp [mu]; ring
  have ξeq:richness n/4=xi n:=by dsimp [richness,xi]; ring
  have same : KzCoupling.rates (K:=Fin n) (V:=Host n) (q n/2) (q n/2) =
      fun _ => q n/2 := by funext j; cases j <;> rfl
  have total' : 1/3+KzCaseAFinishCatalogue.error n+maskError n < 1 := by linarith
  obtain ⟨f,rainbow⟩ := KzLeafCompletionFinite.finish G Q parent
    (fun x => ⟨mem_univ _,mem_univ _,(leaf x).1,fun z _ => (leaf x).2 z⟩) ktree hn
    (by simp) (1/4800) (palette n) (density n) (q n/2) (richness n)
    (1/3) (KzCaseAFinishCatalogue.error n) ξ0 ξ1
    (by rw [count]; exact half_le_self (Nat.cast_nonneg Q.card)) count.ge total'
    (by
      intro Θ _ ρ nn V' C' W' vl' cl' wl' vd' cd'
      rw [μeq] at wl'
      rw [ξeq]
      exact finish hn ρ nn V' C' W' vl' cl' wl' vd' cd')
    θ pos V C W g vl cl (by rw [same]; exact wl) (fun i => (apart i).1) (fun i => (apart i).2) (by
      refine le_trans (le_of_eq ?_) bound
      unfold KzFinishingLaw.prob
      apply sum_congr rfl
      intro i _
      split <;> split <;> first | rfl | (rename_i h k; exact (k h).elim) | (rename_i h k; exact (h k).elim))
  exact ⟨f,fun _ _ _ _ => KzCoreLeaves.signed hn f G.Adj (fun _ h => h.ne rfl) rainbow⟩
