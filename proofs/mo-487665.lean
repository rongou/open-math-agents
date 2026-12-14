import OMAStatements.S_mo_487665
open scoped Real Topology
open Filter (Tendsto)
open Finset (Icc range prod_mul_distrib prod_const prod_const_one prod_empty prod_singleton prod_union prod_div_distrib sum_empty sum_singleton Icc_eq_empty disjoint_left single_le_sum mem_union prod_insert range_one sum_range_succ sum_Icc_succ_top sum_const)
open Metric (ball mem_ball isOpen_ball ball_mem_nhds mem_ball_self)
open Nat (factorial choose cast_add cast_one cast_ofNat cast_zero factorial_ne_zero factorial_pos succ_ne_zero cast_ne_zero cast_nonneg cast_sub cast_pos)
open Matrix (cons_val_zero cons_val_one cons_val)
open Fin (sum_univ_two sum_univ_four sum_univ_eight)
open Function (comp_def)
noncomputable section
abbrev J:=ℂ
abbrev D:=ℝ
abbrev E:=Complex.continuous_re
abbrev O:=Complex.sq_norm
abbrev T:=Complex.norm_real
abbrev Z:=Real.norm_eq_abs
abbrev o:=Complex.norm_natCast
abbrev Z0:=Complex.abs_re_le_norm
abbrev Z1:=Complex.abs_im_le_norm
abbrev Z2:=Complex.re_le_norm
abbrev Z3:=Complex.norm_le_abs_re_add_abs_im
abbrev Z4:=Complex.I_sq
abbrev Z6:=Complex.norm_I
abbrev Z7:=Complex.norm_exp
abbrev Z8:=Complex.ofReal_mul
abbrev Z9:=Complex.ofReal_add
abbrev Za:=Complex.ofReal_div
abbrev Zb:=Complex.ofReal_natCast
abbrev Zc:=Complex.ofReal_ofNat
abbrev Zd:=Complex.ofReal_one
abbrev Ze:=Complex.add_re
abbrev Zf:=Complex.add_im
abbrev Zg:=Complex.sub_re
abbrev Zh:=Complex.sub_im
abbrev Zi:=Complex.mul_re
abbrev Zj:=Complex.mul_im
abbrev Zk:=Complex.one_re
abbrev Zl:=Complex.one_im
abbrev Zm:=Complex.I_re
abbrev Zn:=Complex.I_im
abbrev Zo:=Complex.ofReal_re
abbrev Zp:=Complex.ofReal_im
abbrev Zq:=Complex.natCast_re
abbrev Zr:=Complex.natCast_im
abbrev Zs:=Complex.div_ofNat_re
abbrev Zt:=Complex.div_ofNat_im
abbrev Zu:=Real.pi_pos
abbrev Zv:=Real.pi_ne_zero
abbrev Zw:=Real.exp_add
abbrev Zx:=Real.exp_pos
lemma Zy {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b<->a<=x∧x<=b:=Finset.mem_Icc
lemma Zz {n m:ℕ}:m∈Finset.range n<->m<n:=Finset.mem_range
lemma ZA {s:Set J} (c:J):DifferentiableOn J (fun _=>c) s:=differentiableOn_const c
lemma ZB {s:Set J}:DifferentiableOn J id s:=differentiableOn_id
lemma ZC (c:J):Differentiable J (fun _:J=>c):=differentiable_const c
lemma ZD {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {y:β}:Continuous (fun _:α=>y):=continuous_const
lemma ZE {𝕜:Type*} [NontriviallyNormedField 𝕜] (x:𝕜):HasDerivAt id 1 x:=hasDerivAt_id x
lemma ZF {𝕜:Type*} [NontriviallyNormedField 𝕜] (n:ℕ) (x:𝕜):HasDerivAt (fun x=>x^n) ((n:𝕜)*x^(n-1)) x:=hasDerivAt_pow n x
lemma ZG {α:Type*} {a b:α} (h:a∈({b}:Set α)ᶜ):a≠b:=Set.mem_compl_singleton_iff.mp h
lemma ZH {α:Type*} {p:α->Prop} {a:α}:(a∈{x | p x})=p a:=Set.mem_ofPred_eq
lemma ZI {α:Type*} [TopologicalSpace α] {a:α} {s:Set α}:s∈𝓝[s] a:=self_mem_nhdsWithin
lemma ZJ {α:Type*} [TopologicalSpace α] {a:α} {s:Set α}:𝓝[s] a<=𝓝 a:=nhdsWithin_le_nhds
lemma ZK {a:D} (h:a≠0):(a:J)≠0:=Complex.ofReal_ne_zero.mpr h
lemma ZL {α:Type*} [AddMonoidWithOne α] [CharZero α] {n:ℕ} (h:n≠0):(n:α)≠0:=Nat.cast_ne_zero.mpr h
lemma ZM {x:D} (h:0<=x):Real.sqrt x^2=x:=Real.sq_sqrt h
lemma ZN {ι:Type*} {f:ι->J} {g:ι->D} (hg:Summable g) (h:∀ i,‖f i‖<=g i):Summable f:=Summable.of_norm_bounded hg h
lemma ZO {ι:Type*} {f g:ι->D} (h:∀ i,f i<=g i) (hf:Summable f) (hg:Summable g):∑' i,f i<=∑' i,g i:=Summable.tsum_le_tsum h hf hg
lemma ZP {α β:Type*} {a b:α} (f:α->β) (h:a=b):f a=f b:=congrArg f h
lemma ZQ {α:Type*} [Preorder α] {a b c:α} (h1:a<=b) (h2:b<=c):a<=c:=le_trans h1 h2
lemma ZR {α:Type*} [Preorder α] {a b:α} (h:a<b):a<=b:=le_of_lt h
lemma ZS {α:Type*} [Preorder α] {a b c:α} (h1:a<b) (h2:b<=c):a<c:=lt_of_lt_of_le h1 h2
lemma ZT {a b c d:D} (h1:a<=b) (h2:c<=d):a+c<=b+d:=add_le_add h1 h2
lemma ZU {α:Type*} [LinearOrder α] (a b:α):a<=max a b:=le_max_left a b
lemma ZV {α:Type*} [LinearOrder α] (a b:α):b<=max a b:=le_max_right a b
lemma ZW {α:Type*} [SeminormedAddCommGroup α] (a:α):0<=‖a‖:=norm_nonneg a
lemma ZX {a b c:D} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma ZY {a b c:D} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma ZZ {a b c d:D} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):a*c<=b*d:=mul_le_mul h1 h2 hc hb
lemma X0 {a b:D} (ha:0<=a) (h:a<=b) (n:ℕ):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma X1 {a b c:D} (ha:0<=a) (hc:0<c) (h:c<=b):a/b<=a/c:=div_le_div_of_nonneg_left ha hc h
lemma X2 {a b c:D} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma X3 {a b c d:D} (hb:0<=b) (h1:a<=b) (hd:0<d) (h2:d<=c):a/c<=b/d:=div_le_div₀ hb h1 hd h2
lemma X4 {a:D} (ha:1<=a) {m n:ℕ} (h:m<=n):a^m<=a^n:=pow_le_pow_right₀ ha h
lemma X5 {α:Type*} [NormedField α] (a b:α):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
lemma X6 {α:Type*} [NormedField α] (a:α) (n:ℕ):‖a^n‖=‖a‖^n:=norm_pow a n
lemma X7 {α:Type*} [NormedField α] (a b:α):‖a/b‖=‖a‖/‖b‖:=norm_div a b
lemma X8 {α:Type*} [SeminormedAddCommGroup α] (a b:α):‖a+b‖<=‖a‖+‖b‖:=norm_add_le a b
lemma X9 {α:Type*} [SeminormedAddCommGroup α] (a b:α):‖a-b‖<=‖a‖+‖b‖:=norm_sub_le a b
lemma Xa {α:Type*} [SeminormedAddCommGroup α] (a b:α):‖a‖-‖b‖<=‖a-b‖:=norm_sub_norm_le a b
lemma Xb {α:Type*} [SeminormedAddCommGroup α] (a:α):‖-a‖=‖a‖:=norm_neg a
lemma Xc {α:Type*} [NormedField α]:‖(1:α)‖=1:=norm_one
lemma Xd {ι:Type*} (s:Finset ι) (f:ι->J):‖∏ i ∈ s,f i‖=∏ i ∈ s,‖f i‖:=Complex.norm_prod s f
lemma Xe {a:D} (ha:1<=a) {n:ℕ}:1<=a^n:=one_le_pow₀ ha
lemma Xf {a b:D} (ha:0<=a) (hb:1<=b):a/b<=a:=div_le_self ha hb
lemma Xg {a b c:D} (hb:0<=b) (hc:0<=c) (h:a<=c*b):a/b<=c:=div_le_of_le_mul₀ hb hc h
lemma Xh (a:D):0<=|a|:=abs_nonneg a
lemma Xi {a:D} (h:0<a):|a|=a:=abs_of_pos h
lemma Xj {a:D} (h:0<=a):|a|=a:=abs_of_nonneg h
lemma Xk (a b:D):|a*b|=|a| * |b|:=abs_mul a b
lemma Xl (a:D):|-a|=|a|:=abs_neg a
lemma Xm {a b:D} (ha:0<=a) (hb:0<=b):0<=a*b:=mul_nonneg ha hb
lemma Xn (a:D):0<=a^2:=sq_nonneg a
lemma Xo {a:D} (ha:0<=a) (n:ℕ):0<=a^n:=pow_nonneg ha n
lemma Xp {α:Type*} [Semiring α] [NoZeroDivisors α] {a b:α} (ha:a≠0) (hb:b≠0):a*b≠0:=mul_ne_zero ha hb
lemma Xq {α:Type*} [MonoidWithZero α] [NoZeroDivisors α] (n:ℕ) {a:α} (ha:a≠0):a^n≠0:=pow_ne_zero n ha
lemma Xr {ι β:Type*} [AddCommMonoid β] {s t:Finset ι} {f g:ι->β} (h1:s=t) (h2:∀ x ∈ t,f x=g x):∑ x ∈ s,f x=∑ x ∈ t,g x:=Finset.sum_congr h1 h2
lemma Xs {ι β:Type*} [CommMonoid β] {s t:Finset ι} {f g:ι->β} (h1:s=t) (h2:∀ x ∈ t,f x=g x):∏ x ∈ s,f x=∏ x ∈ t,g x:=Finset.prod_congr h1 h2
lemma Xt {ι:Type*} {s:Finset ι} {f g:ι->D} (h0:∀ i ∈ s,0<=f i) (h1:∀ i ∈ s,f i<=g i):∏ i ∈ s,f i<=∏ i ∈ s,g i:=Finset.prod_le_prod h0 h1
lemma Xu {ι:Type*} {s:Finset ι} {f:ι->D} (h:∀ i ∈ s,0<=f i):0<=∏ i ∈ s,f i:=Finset.prod_nonneg h
lemma Xv {ι:Type*} {f:ι->J} (h:Summable fun i=>‖f i‖):‖∑' i,f i‖<=∑' i,‖f i‖:=norm_tsum_le_tsum_norm h
lemma Xw {ι:Type*} {f:ι->D} (h:∀ i,0<=f i):0<=∑' i,f i:=tsum_nonneg h
lemma Xx {α:Type*} [GroupWithZero α] (a:α) {b:α} (hb:b≠0):a/b*b=a:=div_mul_cancel₀ a hb
lemma Xy {α:Type*} [DivInvMonoid α] (a b:α):a/b=a*b⁻¹:=div_eq_mul_inv a b
lemma Xz {α β:Type*} [TopologicalSpace β] [T2Space β] {f:α->β} {l:Filter α} {a b:β} [l.NeBot] (ha:Tendsto f l (𝓝 a)) (hb:Tendsto f l (𝓝 b)):a=b:=tendsto_nhds_unique ha hb
lemma XA {α:Type*} [MulZeroClass α] (a:α):a*0=0:=mul_zero a
lemma XB {α:Type*} [AddZeroClass α] (a:α):0+a=a:=zero_add a
lemma XC {α:Type*} [AddZeroClass α] (a:α):a+0=a:=add_zero a
lemma XD {α:Type*} [SubNegZeroMonoid α] (a:α):a-0=a:=sub_zero a
lemma XE {α:Type*} [MulOneClass α] (a:α):a*1=a:=mul_one a
lemma XF {α:Type*} [MulOneClass α] (a:α):1*a=a:=one_mul a
lemma XG {α:Type*} [CommMonoid α] (a b:α) (n:ℕ):(a*b)^n=a^n*b^n:=mul_pow a b n
lemma XH {α:Type*} [DivisionCommMonoid α] (a b:α) (n:ℕ):(a/b)^n=a^n/b^n:=div_pow a b n
lemma XI {α:Type*} [Monoid α] (a:α) (m n:ℕ):a^(m+n)=a^m*a^n:=pow_add a m n
lemma XJ {α:Type*} [Monoid α] (a:α) (m n:ℕ):a^(m*n)=(a^m)^n:=pow_mul a m n
lemma XK {α:Type*} [SeminormedAddCommGroup α] (a:α):dist a 0=‖a‖:=dist_zero_right a
lemma XL:(0:D)<1:=zero_lt_one
lemma XM:(0:D)<=1:=zero_le_one
lemma XN {α:Type*} {n:ℕ} (a:α) (u:Fin n->α):Matrix.vecCons a u 0=a:=Matrix.cons_val_zero a u
lemma XO {α:Type*} {n:ℕ} (a b:α) (u:Fin n->α):Matrix.vecCons a (Matrix.vecCons b u) 1=b:=Matrix.cons_val_one a (Matrix.vecCons b u)
lemma XP:‖(2:J)‖=2:=by norm_num
lemma XQ:‖(4:J)‖=4:=by norm_num
lemma XR:‖(8:J)‖=8:=by norm_num
lemma XS:‖(16:J)‖=16:=by norm_num
lemma XT:‖(256:J)‖=256:=by norm_num
lemma XU:‖(262144:J)‖=262144:=by norm_num
lemma XV:‖(1/4:J)‖=1/4:=by norm_num
lemma XW:‖(14:J)‖=14:=by norm_num
lemma XX:‖(7:J)‖=7:=by norm_num
lemma XY:‖(5:J)‖=5:=by norm_num
lemma XZ:‖(6:J)‖=6:=by norm_num
end
namespace OMA.S_mo_487665
open Complex Real Filter Topology Finset
section Helpers
lemma Rf:zeta 4=π^4/90:=by
 unfold zeta;have h:=hasSum_zeta_four;have a:(1:D)/((0:ℕ):D)^4=0:=by simp
 have d:HasSum (fun n:ℕ=>1/((n+1:ℕ):D)^4) (π^4/90):=by rw [← hasSum_nat_add_iff' 1] at h;simpa [a] using h
 convert d.tsum_eq using 1;congr 1;ext n;simp [cast_add,cast_one]
lemma qv {s:ℕ} (e:2<=s) :Summable (fun n:ℕ=>(1:D)/((n:D)+1)^s):=by
 have h:Summable (fun n:ℕ=>(1:D)/(n:D)^s):=by have a:(1:D) < (s:D):=(by exact_mod_cast (show 1 < s by omega));simpa [one_div] using Real.summable_nat_rpow_inv.mpr a
 have d:=(summable_nat_add_iff 1).mpr h;simpa [cast_add,cast_one] using d
lemma qT {U:Set J} (a:IsOpen U)
  (f:ℕ->J->J) (u:ℕ->D) (d:Summable u)
  (e:∀ n,DifferentiableOn J (f n) U)
  (hb:∀ n,∀ z∈U,‖f n z‖<=u n) :
  DifferentiableOn J (fun z=>∑' n,f n z) U:=by
 have g:TendstoUniformlyOn (fun s:Finset ℕ=>fun z=>∑ n∈s,f n z)
   (fun z=>∑' n,f n z) atTop U:=
  tendstoUniformlyOn_tsum d (fun n z h=>hb n z h)
 refine g.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun s=>?_) a;exact DifferentiableOn.fun_sum fun n _=>e n
end Helpers
section FourierEngine
lemma uq {B:J->J} (n:Differentiable J B)
  (f:∀ z:J,B (z+2)=B z) (k:ℤ) (t:D) :
  (∫ s in (0:D)..2,Complex.exp (-((k:J)*π*I*(s:J)))*B (s:J))=
  (∫ s in (0:D)..2,Complex.exp (-((k:J)*π*I*((s:J)+(t:J)*I)))*B ((s:J)+(t:J)*I)):=by
 let g:J->J:=fun z=>Complex.exp (-((k:J)*π*I*z))*B z
 have p:Differentiable J g:=
  (Complex.differentiable_exp.comp
   (((ZC _).mul differentiable_id).neg)).mul n
 have a:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (0:J)
  ((2:J)+(t:J)*I) p.differentiableOn
 have d:∀ z:J,g (z+2)=g z:=by
  intro z;simp only [g,f z];congr 1;rw [mul_add,neg_add,Complex.exp_add];have q:-((k:J)*↑π*I*2)=((-k:ℤ):J)*(2*↑π*I):=by push_cast;ring
  rw [q,Complex.exp_int_mul_two_pi_mul_I,XE]
 have h:((0:J)).re=0:=by simp
 have i:((0:J)).im=0:=by simp
 have j:((2:J)+(t:J)*I).re=2:=by simp
 have l:((2:J)+(t:J)*I).im=t:=by simp
 rw [h,i,j,l] at a
 have e:(∫ y in (0:D)..t,g ((2:D)+(y:J)*I))=(∫ y in (0:D)..t,g ((0:D)+(y:J)*I)):=by
  congr 1;ext y
  have:((2:D):J)+(y:J)*I=((0:D):J)+(y:J)*I+2:=by push_cast;ring
  rw [this,d]
 rw [e] at a;have m:(∫ x in (0:D)..2,g ((x:J)+((0:D):J)*I)) - (∫ x in (0:D)..2,g ((x:J)+(t:J)*I))=0:=by linear_combination a
 simpa [g] using sub_eq_zero.mp m
lemma uz {B:J->J} (hB:Differentiable J B)
  (n:∀ z:J,B (z+2)=B z) (K:ℕ)
  (i:∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖B ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(K:D)* |t|))
  (k:ℤ) (hk:(K:ℤ) < |k|) :
  (∫ s in (0:D)..2,Complex.exp (-((k:J)*π*I*(s:J)))*B (s:J))=0:=by
 obtain ⟨C,d,hC,U⟩:=i
 have W:(K:D)+1<= |(k:D)|:=by
  have:(K:ℤ)+1<= |k|:=by omega
  exact_mod_cast this
 set p:=∫ s in (0:D)..2,Complex.exp (-((k:J)*π*I*(s:J)))*B (s:J)
 have f:∀ r:D,1<=r->‖p‖<=2*C*r^d*rexp (-π*r):=by
  intro r hr;set t:D:=if (0:ℤ) < k then -r else r
  have e : |t| =r:=by
   by_cases hpos:(0:ℤ) < k
   · simp [t,hpos,abs_of_pos (by linarith:0 < r)]
   · simp [t,hpos,abs_of_pos (by linarith:0 < r)]
  have y:(k:D)*t=-|(k:D)| *r:=by
   by_cases hpos:(0:ℤ) < k
   · have j:(0:D) < (k:D):=(by exact_mod_cast hpos);simp [t,hpos,abs_of_pos j]
   · have l:(k:D) < 0:=by
      have A:k≠0:=fun h0=>by subst h0;simp at hk;omega
      exact_mod_cast lt_of_le_of_ne (not_lt.mp hpos) A
     simp [t,hpos,abs_of_neg l]
  have h:=uq hB n k t;rw [show p=∫ s in (0:D)..2,Complex.exp (-((k:J)*π*I*((s:J)+(t:J)*I)))*B ((s:J)+(t:J)*I) from h]
  have a:∀ s∈Set.uIoc (0:D) 2,‖Complex.exp (-((k:J)*π*I*((s:J)+(t:J)*I)))*B ((s:J)+(t:J)*I)‖<=C*r^d*rexp (-π*r):=by
   intro s x;have F:s∈Set.Icc (0:D) 2:=by rw [Set.uIoc_of_le (by norm_num:(0:D)<=2)] at x;exact ⟨ZR x.1,x.2⟩
   rw [norm_mul,Complex.norm_exp];have G:(-((k:J)*↑π*I*((s:J)+(t:J)*I))).re=(k:D)*π*t:=by simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
   rw [G];have g:=U s F t (by rw [e];exact hr)
   rw [e] at g
   calc rexp ((k:D)*π*t)*‖B ((s:J)+(t:J)*I)‖
      <=rexp ((k:D)*π*t)*(C*r^d*rexp (π*(K:D)*r)):=
          ZX g (Zx _).le
     _=C*r^d*rexp ((k:D)*π*t+π*(K:D)*r):=by rw [Zw];ring
     _<=C*r^d*rexp (-π*r):=by
          apply ZX _ (Xm hC (Xo (by linarith) _));apply Real.exp_le_exp.mpr
          have q:(k:D)*π*t=-|(k:D)| *π*r:=by
           calc (k:D)*π*t=π*((k:D)*t):=by ring
            _=π*(-|(k:D)| *r):=by rw [y]
            _=-|(k:D)| *π*r:=by ring
          rw [q];have M:0 < π*r:=mul_pos Zu (by linarith)
          have Y:((K:D) - |(k:D)|)*(π*r)<=(-1:D)*(π*r):=
           ZY (by linarith) M.le
          linarith
  have N:=intervalIntegral.norm_integral_le_of_norm_le_const a
  calc ‖∫ s in (0:D)..2,Complex.exp (-((k:J)*π*I*((s:J)+(t:J)*I)))*B ((s:J)+(t:J)*I)‖
     <=C*r^d*rexp (-π*r)* |(2:D)-0|:=N
   _=2*C*r^d*rexp (-π*r):=by rw [XD,Xj (by norm_num:(0:D)<=2)];ring
 have m:Tendsto (fun r:D=>2*C*r^d*rexp (-π*r)) atTop (nhds 0):=by
  have q:Tendsto (fun u:D=>u^d*rexp (-u)) atTop (nhds 0):=by
   simpa [Real.exp_neg,Xy] using
     Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have h2:Tendsto (fun r:D=>π*r) atTop atTop:=
   Tendsto.const_mul_atTop Zu tendsto_id
  have Q:=(q.comp h2).const_mul (2*C/π^d);simp only [XA] at Q;refine Q.congr (fun r=>?_);have R:π^d≠0:=Xq d Zv;simp only [Function.comp_apply,XG];field_simp [R]
 have v:‖p‖<=0:=ge_of_tendsto m (eventually_atTop.mpr ⟨1,f⟩);exact norm_le_zero_iff.mp v
lemma KU {B:J->J} (N:Differentiable J B)
  (l:∀ z:J,B (z+2)=B z) (K:ℕ)
  (q:∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖B ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(K:D)* |t|)) :
  ∃ c:ℤ->J,∀ z:J,B z=∑ m∈Icc (-(K:ℤ)) (K:ℤ),c m*Complex.exp ((m:J)*π*I*z):=by
 have:Fact ((0:D) < 2):=⟨by norm_num⟩
 have a:Function.Periodic (fun s:D=>B (s:J)) 2:=by intro s;simpa [Z9,Zc] using l (s:J)
 have n:Continuous (fun s:D=>B (s:J)):=
  N.continuous.comp Complex.continuous_ofReal
 let i:C(AddCircle (2:D),J):=
  ⟨a.lift,Continuous.quotient_lift n _⟩
 let c:ℤ->J:=fun m=>fourierCoeff (i:AddCircle (2:D)->J) m
 have v:∀ m:ℤ,c m=((1/(2:D)):D) •
     ∫ s in (0:D)..2,Complex.exp (-((m:J)*π*I*(s:J)))*B (s:J):=by
  intro m;dsimp only [c];rw [fourierCoeff_eq_intervalIntegral (f:=(i:AddCircle (2:D)->J)) m 0];simp only [XB];congr 1;congr 1;ext s;rw [fourier_coe_apply];change Complex.exp (2*↑π*I*↑(-m)*↑s/↑(2:D))*a.lift (s:AddCircle (2:D))=_;rw [a.lift_coe];congr 1;push_cast;ring
 have j:∀ m:ℤ,(K:ℤ) < |m| ->c m=0:=by intro m e;rw [v m,uz N l K q m e,smul_zero]
 have h:Function.support c ⊆ (Icc (-(K:ℤ)) (K:ℤ):Set ℤ):=by intro m e;simp only [Function.mem_support] at e;simp only [Finset.coe_Icc,Set.mem_Icc];exact abs_le.mp (not_lt.mp fun v4=>e (j m v4))
 have x:Summable c:=summable_of_ne_finset_zero (s:=Icc (-(K:ℤ)) (K:ℤ)) fun m e=>by
  by_contra hne;exact e (h hne)
 have v2:=hasSum_fourier_series_of_summable (f:=i) x;refine ⟨c,?_⟩
 let G:J->J:=fun z=>
  ∑ m∈Icc (-(K:ℤ)) (K:ℤ),c m*Complex.exp ((m:J)*π*I*z)
 have k:Differentiable J G:=by
  refine Differentiable.fun_sum fun m _=>?_
  exact (ZC _).mul
    (Complex.differentiable_exp.comp ((ZC _).mul differentiable_id))
 have Q:∀ s:D,B (s:J)=G (s:J):=by
  intro s;have y:(∑' m:ℤ,c m • fourier m)=i:=v2.tsum_eq;have hev:((∑' m:ℤ,c m • fourier m):C(AddCircle (2:D),J)) (s:AddCircle (2:D))=i (s:AddCircle (2:D)):=ZP (fun g=>g (s:AddCircle (2:D))) y
  have R:(∑' m:ℤ,c m • (fourier m:C(AddCircle (2:D),J)))=∑ m∈Icc (-(K:ℤ)) (K:ℤ),c m • (fourier m:C(AddCircle (2:D),J)):=by
    refine tsum_eq_sum fun m e=>?_
    have h0:c m=0:=by by_contra hne;exact e (h hne)
    simp [h0]
  rw [R] at hev
  have W:(∑ m∈Icc (-(K:ℤ)) (K:ℤ),c m • (fourier m:C(AddCircle (2:D),J))) (s:AddCircle (2:D))=G (s:J):=by
    rw [ContinuousMap.coe_sum,Finset.sum_apply]
    refine Xr rfl fun m _=>?_
    change c m*(fourier m:AddCircle (2:D)->J) (s:AddCircle (2:D))=_;rw [fourier_coe_apply];congr 2;push_cast;ring
  have Y:i (s:AddCircle (2:D))=B (s:J):=a.lift_coe s;rw [W,Y] at hev;exact hev.symm
 have v0:AnalyticOnNhd J B Set.univ:=N.differentiableOn.analyticOnNhd isOpen_univ;have v1:AnalyticOnNhd J G Set.univ:=k.differentiableOn.analyticOnNhd isOpen_univ
 have A:∃ᶠ z in nhdsWithin (0:J) {(0:J)}ᶜ,B z=G z:=by
  rw [Filter.frequently_iff];intro U hU;rw [mem_nhdsWithin] at hU;obtain ⟨V,p,h0V,v5⟩:=hU;obtain ⟨r,hr,M⟩:=Metric.isOpen_iff.mp p 0 h0V;refine ⟨((r/2:D):J),v5 ⟨M ?_,?_⟩,Q (r/2)⟩
  · simp only [mem_ball,XK,T,Z,Xi (half_pos hr)];linarith
  · simp [Set.mem_compl_iff,Set.mem_singleton_iff,Complex.ofReal_eq_zero];linarith
 have F:Set.EqOn B G Set.univ:=
  v0.eqOn_of_preconnected_of_frequently_eq v1 isPreconnected_univ (Set.mem_univ 0) A
 exact fun z=>F (Set.mem_univ z)
lemma Kv {B:J->J} (A:Differentiable J B)
  (l:∀ z:J,B (z+2)=B z) (K:ℕ)
  (i:∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖B ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(K:D)* |t|))
  (f:Fin (2*K+1)->J)
  (n:Function.Injective (fun j=>Complex.exp (π*I*f j)))
  (k:∀ j,B (f j)=0) :
  ∀ z:J,B z=0:=by
 obtain ⟨c,G⟩:=KU A l K i
 let p:Polynomial J:=
  ∑ r∈range (2*K+1),Polynomial.C (c ((r:ℤ)-(K:ℤ)))*Polynomial.X^r
 have g:p.natDegree < Fintype.card (Fin (2*K+1)):=by
  rw [Fintype.card_fin]
  have M:p.natDegree<=2*K:=by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r v=>?_
    rw [Zz] at v
    calc (Polynomial.C (c ((r:ℤ)-(K:ℤ)))*Polynomial.X^r).natDegree
      <=(Polynomial.C (c ((r:ℤ)-(K:ℤ)))).natDegree+(Polynomial.X^r).natDegree:=
           Polynomial.natDegree_mul_le
     _<=0+r:=by simp [Polynomial.natDegree_C]
     _<=2*K:=by omega
  omega
 have a:∀ z:J,Polynomial.eval (Complex.exp (π*I*z)) p=Complex.exp ((K:J)*π*I*z)*B z:=by
  intro z;rw [G z,Finset.mul_sum];simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  refine Finset.sum_bij (fun r _=>(r:ℤ)-(K:ℤ)) ?_ ?_ ?_ ?_
  · intro r v;rw [Zz] at v;rw [Zy];omega
  · intro N _ Q _ h;omega
  · intro m F;rw [Zy] at F;exact ⟨(m+(K:ℤ)).toNat,by rw [Zz];omega,by omega⟩
  · intro r _;have q:Complex.exp (π*I*z)^r=Complex.exp ((K:J)*π*I*z)*Complex.exp ((((r:ℤ)-(K:ℤ):ℤ):J)*π*I*z):=by rw [← Complex.exp_nat_mul,← Complex.exp_add];congr 1;push_cast;ring
    rw [q];ring
 have e:∀ j:Fin (2*K+1),Polynomial.eval (Complex.exp (π*I*f j)) p=0:=fun j=>by
  rw [a (f j),k j,XA]
 have x:p=0:=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p n e g
 intro z;have y:=a z;rw [x,Polynomial.eval_zero] at y;exact (mul_eq_zero.mp y.symm).resolve_left (Complex.exp_ne_zero _)
lemma uH (a:J) :Tendsto (fun z:J=>(Complex.cos (a*z)-1)/z^2)
   (nhdsWithin 0 {(0:J)}ᶜ) (nhds (-a^2/2)):=by
 have j:HasDerivAt (fun z:J=>a/2*z) (a/2) 0:=by simpa using (ZE (0:J)).const_mul (a/2)
 have e:HasDerivAt Complex.sin (Complex.cos (a/2*(0:J))) (a/2*(0:J)):=
  Complex.hasDerivAt_sin _
 have k:HasDerivAt (fun z:J=>Complex.sin (a/2*z)) (a/2) 0:=by
  have h:HasDerivAt (fun z:J=>Complex.sin (a/2*z))
    (Complex.cos (a/2*(0:J))*(a/2)) 0:=e.comp (0:J) j
  simpa using h
 have d:Tendsto (fun z:J=>Complex.sin (a/2*z)/z)
   (nhdsWithin 0 {(0:J)}ᶜ) (nhds (a/2)):=by
  have m:=hasDerivAt_iff_tendsto_slope_zero.mp k
  refine m.congr fun z=>?_
  simp [div_eq_inv_mul]
 have i:=(d.pow 2).const_mul (-2:J);rw [show (-2:J)*(a/2)^2=-a^2/2 by ring] at i
 refine i.congr' ?_
 filter_upwards [ZI] with z n
 have f:Complex.cos (a*z)-1=-2*Complex.sin (a/2*z)^2:=by have l:=Complex.cos_two_mul' (a/2*z);rw [show 2*(a/2*z)=a*z by ring] at l;have g:=Complex.sin_sq_add_cos_sq (a/2*z);linear_combination l+g
 rw [f,XH];ring
lemma z6 {B:J->J} (v:Differentiable J B)
  (p:∀ z:J,B (z+2)=B z)
  (l:∀ z:J,B (-z)=B z)
  (m:∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖B ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(2:D)* |t|))
  (x:Tendsto (fun z:J=>B z/z^2) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0))
  (h1:B 1=0) :
  ∀ z:J,B z=0:=by
 obtain ⟨c,hc⟩:=KU v p 2 (by simpa using m)
 have a:∀ z:J,B z=c 0+(c 1+c (-1))*Complex.cos (π*z)+(c 2+c (-2))*Complex.cos (2*π*z):=by
  intro z;have q:Icc (-(2:ℕ):ℤ) (2:ℕ)={-2,-1,0,1,2}:=by decide
  have g:=hc z;have f:=hc (-z);rw [l z] at f;rw [q] at g f;simp only [Finset.sum_insert,sum_singleton,Finset.mem_insert,Finset.mem_singleton,Int.reduceNeg,or_self,not_false_eq_true,Int.reduceEq] at g f;have y:Complex.exp (π*I*z)+Complex.exp (-(π*I*z))=2*Complex.cos (π*z):=by rw [Complex.cos];rw [show (π:J)*z*I=π*I*z by ring,show -((π:J)*z)*I=-(π*I*z) by ring];ring
  have i:Complex.exp (2*π*I*z)+Complex.exp (-(2*π*I*z))=2*Complex.cos (2*π*z):=by rw [Complex.cos];rw [show 2*(π:J)*z*I=2*π*I*z by ring,show -(2*(π:J)*z)*I=-(2*π*I*z) by ring];ring
  have A:((-1:ℤ):J)*π*I*z=-(π*I*z):=by push_cast;ring
  have F:((1:ℤ):J)*π*I*z=π*I*z:=by push_cast;ring
  have G:((-2:ℤ):J)*π*I*z=-(2*π*I*z):=by push_cast;ring
  have M:((2:ℤ):J)*π*I*z=2*π*I*z:=by push_cast;ring
  have N:((-1:ℤ):J)*π*I*-z=π*I*z:=by push_cast;ring
  have Q:((1:ℤ):J)*π*I*-z=-(π*I*z):=by push_cast;ring
  have R:((-2:ℤ):J)*π*I*-z=2*π*I*z:=by push_cast;ring
  have U:((2:ℤ):J)*π*I*-z=-(2*π*I*z):=by push_cast;ring
  simp only [A,F,G,M,N,Q,R,U,Int.cast_zero,zero_mul,Complex.exp_zero,XE] at g f;linear_combination (g+f+(c 1+c (-1))*y+(c 2+c (-2))*i)/2
 have W:B 0=0:=by
  have Y:Tendsto (fun z:J=>B z) (nhdsWithin 0 {(0:J)}ᶜ) (nhds (B 0)):=
   v.continuous.continuousAt.tendsto.mono_left ZJ
  have v0:Tendsto (fun z:J=>(B z/z^2)*z^2)
    (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by
   simpa using x.mul ((continuous_pow 2).continuousAt.tendsto.mono_left ZJ)
  exact Xz Y (v0.congr' (by
   filter_upwards [ZI] with z hz
   exact Xx _ (Xq 2 hz)))
 have j:c 0+(c 1+c (-1))+(c 2+c (-2))=0:=by have:=a 0;simp [W] at this;linear_combination -this
 have r:c 0-(c 1+c (-1))+(c 2+c (-2))=0:=by
  have:=a 1
  rw [h1,XE,XE,Complex.cos_pi,Complex.cos_two_pi] at this;linear_combination -this
 have n:c 1+c (-1)=0:=by linear_combination (j-r)/2
 have v1:c 0=-(c 2+c (-2)):=by linear_combination j-n
 have h:∀ z:J,B z=(c 2+c (-2))*(Complex.cos (2*π*z)-1):=by intro z;rw [a z,n,v1];ring
 have k:Tendsto (fun z:J=>B z/z^2) (nhdsWithin 0 {(0:J)}ᶜ)
   (nhds ((c 2+c (-2))*(-(2*(π:J))^2/2))):=by
  refine ((uH (2*(π:J))).const_mul (c 2+c (-2))).congr fun z=>?_
  rw [h z,mul_div_assoc]
 have e:(c 2+c (-2))*(-(2*(π:J))^2/2)=0:=
  Xz k x
 have i:c 2+c (-2)=0:=
  (mul_eq_zero.mp e).resolve_right (by simp [Real.pi_ne_zero])
 intro z;rw [h z,i,zero_mul]
end FourierEngine
section PsiSeries
noncomputable def q0 (a:D) (u:J):J:=
 ∑' n:ℕ,2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))
noncomputable def qe (u:J):J:=q0 1 u
noncomputable def qf (u:J):J:=q0 (1/2) u
lemma ST:qe 0=0:=by simp [qe,q0]
lemma Rg:qf 0=0:=by simp [qf,q0]
lemma GP (u:J):qe (-u)=qe u:=by simp [qe,q0]
lemma G9 (u:J):qf (-u)=qf u:=by simp [qf,q0]
lemma Kw {a:D} (e:0 < a) (n:ℕ) :‖((n:J)+(a:J))‖=(n:D)+a:=by
 have d:(0:D) < (n:D)+a:=by positivity
 rw [show ((n:J)+(a:J))=(((n:D)+a:D):J) by push_cast;ring,T,Z,Xi d]
lemma KA {a:D} (e:0 < a) (n:ℕ) :((n:J)+(a:J))≠0:=by
 intro d
 have:=ZP Complex.re d
 simp at this;linarith [cast_nonneg (α:=D) n]
lemma ua {a R:D} (j:0 < a) (m:0 < R) (n:ℕ)
  (p:2*R<=(n:D)+a) {u:J} (q:‖u‖<=R) :
  ‖2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))‖<=(8/3*R^2)/((n:D)+a)^3:=by
 have e:(0:D) < (n:D)+a:=by positivity
 have d:=Kw j n
 have g:3/4*((n:D)+a)^2<=‖((n:J)+(a:J))^2-u^2‖:=by
  have h:=Xa (((n:J)+(a:J))^2) (u^2);rw [X6,X6,d] at h;have k:‖u‖^2<=R^2:=by nlinarith [ZW u]
  have l:R^2<=1/4*((n:D)+a)^2:=(by nlinarith);linarith
 rw [X7,X5,X5,X6,d,XP]
 have f:2*‖u‖^2/(((n:D)+a)*‖((n:J)+(a:J))^2-u^2‖)<=2*R^2/(((n:D)+a)*(3/4*((n:D)+a)^2)):=by
  apply X3 (by positivity)
  · nlinarith [ZW u]
  · positivity
  · exact ZX g e.le
 refine f.trans_eq ?_
 have i:((n:D)+a)≠0:=e.ne';field_simp [i];ring
lemma yx {a:D} (g:0 < a) {s:ℕ} (h:2<=s) :Summable (fun n:ℕ=>(1:D)/((n:D)+a)^s):=by
 set c:D:=min a 1;have l:0 < c:=lt_min g XL;have j:c<=1:=min_le_right _ _;have k:c<=a:=min_le_left _ _
 refine Summable.of_nonneg_of_le (fun _=>by positivity) (f:=fun n:ℕ=>(1/c^s)*(1/((n:D)+1)^s))
  ?_ ((qv h).mul_left (1/c^s))
 intro n;have i:c*((n:D)+1)<=(n:D)+a:=by nlinarith [cast_nonneg (α:=D) n]
 have d:c^s*((n:D)+1)^s<=((n:D)+a)^s:=by rw [← XG];exact X0 (by positivity) i s
 have e:1/((n:D)+a)^s<=1/(c^s*((n:D)+1)^s):=
  one_div_le_one_div_of_le (by positivity) d
 refine e.trans_eq ?_
 rw [one_div_mul_one_div]
lemma yl {a:D} (d:0 < a) {u:J}
  (_hu:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0) :
  Summable (fun n:ℕ=>2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))):=by
 set R:D:=max ‖u‖ 1;have e:0 < R:=ZS XL (ZV _ _);set N:ℕ:=⌈2*R⌉₊+1;rw [← summable_nat_add_iff N]
 have hdom:Summable (fun n:ℕ=>(8/3*R^2)/(((n+N:ℕ):D)+a)^3):=by
  have f:=(summable_nat_add_iff N).mpr (yx d (s:=3) (by omega))
  refine (f.mul_left (8/3*R^2)).congr fun n=>?_
  simp [div_eq_mul_inv]
 refine ZN hdom fun n=>?_
 have g:2*R<=((n+N:ℕ):D)+a:=by
  have h:2*R<=(N:D):=by dsimp only [N];push_cast;linarith [Nat.le_ceil (2*R)]
  push_cast;linarith
 exact ua d e (n+N) g (ZU _ _)
lemma yc {a:D} (k:0 < a) {u:J}
  (y:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0) :
  DifferentiableAt J (q0 a) u:=by
 set R:D:=‖u‖+1;have A:0 < R:=by positivity
 set N:ℕ:=⌈2*R⌉₊+1;have l:∀ v:J,(∀ n:ℕ,((n:J)+(a:J))^2-v^2≠0)->q0 a v=(∑ n∈range N,2*v^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-v^2)))+∑' n:ℕ,2*v^2/((((n+N:ℕ):J)+(a:J))*((((n+N:ℕ):J)+(a:J))^2-v^2)):=by intro v e;unfold q0;exact (yl k e).sum_add_tsum_nat_add N |>.symm
 let U:Set J:=ball u 1 ∩ ⋂ n∈range N,{v:J | ((n:J)+(a:J))^2-v^2≠0}
 have f:IsOpen U:=
  isOpen_ball.inter (isOpen_biInter_finset fun n _=>
    isOpen_ne_fun (ZD.sub (continuous_pow 2)) ZD)
 have r:u∈U:=by refine ⟨mem_ball_self XL,?_⟩;simp only [Set.mem_iInter,ZH];intro n _;exact y n
 have d:∀ v∈U,∀ n:ℕ,((n:J)+(a:J))^2-v^2≠0:=by
  intro v e n
  by_cases hlt:n < N
  · have t:=e.2;simp only [Set.mem_iInter,ZH,Zz] at t;exact t n hlt
  · have j:‖v‖<=R:=by
      have F:‖v-u‖ < 1:=(by simpa [dist_eq_norm] using mem_ball.mp e.1);linarith [Xa v u]
    have x:2*R<=(n:D)+a:=by
      have G:2*R<=(N:D):=by dsimp only [N];push_cast;linarith [Nat.le_ceil (2*R)]
      have Q:(N:D)<=(n:D):=(by exact_mod_cast (not_lt.mp hlt));linarith
    have p:3/4*((n:D)+a)^2<=‖((n:J)+(a:J))^2-v^2‖:=by
      have q:=Xa (((n:J)+(a:J))^2) (v^2);rw [X6,X6,Kw k n] at q;have W:‖v‖^2<=R^2:=by nlinarith [ZW v]
      have Y:R^2<=1/4*((n:D)+a)^2:=(by nlinarith);linarith
    intro m;rw [m,norm_zero] at p
    have:(0:D) < 3/4*((n:D)+a)^2:=by positivity
    linarith
 have h:DifferentiableOn J
    (fun v=>∑ n∈range N,2*v^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-v^2))) U:=by
  refine DifferentiableOn.fun_sum fun n _=>?_
  refine ((ZA 2).mul (ZB.pow 2)).div ?_ ?_
  · exact (ZA _).mul ((ZA _).sub (ZB.pow 2))
  · intro v e;exact Xp (KA k n) (d v e n)
 have hdom:Summable (fun n:ℕ=>(8/3*R^2)/(((n+N:ℕ):D)+a)^3):=by
  have M:=(summable_nat_add_iff N).mpr (yx k (s:=3) (by omega))
  refine (M.mul_left (8/3*R^2)).congr fun n=>?_
  simp [div_eq_mul_inv]
 have g:DifferentiableOn J
    (fun v=>∑' n:ℕ,2*v^2/((((n+N:ℕ):J)+(a:J))*((((n+N:ℕ):J)+(a:J))^2-v^2))) U:=by
  refine qT f _ _ hdom ?_ ?_
  · intro n
    refine ((ZA 2).mul (ZB.pow 2)).div ?_ ?_
    · exact (ZA _).mul ((ZA _).sub (ZB.pow 2))
    · intro v e;exact Xp (KA k (n+N)) (d v e (n+N))
  · intro n v e;have j:‖v‖<=R:=by have F:‖v-u‖ < 1:=(by simpa [dist_eq_norm] using mem_ball.mp e.1);linarith [Xa v u]
    have x:2*R<=((n+N:ℕ):D)+a:=by
      have G:2*R<=(N:D):=by dsimp only [N];push_cast;linarith [Nat.le_ceil (2*R)]
      push_cast;linarith
    exact ua k A (n+N) x j
 have i:DifferentiableOn J (q0 a) U:=
  (h.add g).congr fun v e=>l v (d v e)
 exact i.differentiableAt (f.mem_nhds r)
lemma us (c:J) :Tendsto (fun m:ℕ=>(1:J)/((m:J)+c)) atTop (nhds 0):=by
 refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
 refine squeeze_zero_norm' (a:=fun m:ℕ=>((m:D)-‖c‖)⁻¹) ?_ ?_
 · filter_upwards [eventually_ge_atTop (⌈‖c‖⌉₊+1)] with m g
   have e:(0:D) < (m:D)-‖c‖:=by
    have:‖c‖<=(⌈‖c‖⌉₊:D):=Nat.le_ceil _
    have:(⌈‖c‖⌉₊+1:D)<=(m:D):=by exact_mod_cast g
    linarith
   rw [Z,Xj (ZW _),X7,Xc,one_div]
   refine inv_anti₀ e ?_
   have d:=Xa (m:J) (-c);rw [Xb,o,sub_neg_eq_add] at d;exact d
 · have f:Tendsto (fun m:ℕ=>(m:D)-‖c‖) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
   exact tendsto_inv_atTop_zero.comp f
lemma yT {a:D} (q:0 < a) {u:J}
  (t:u+(a:J)≠0) (i:u+1-(a:J)≠0)
  (r:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0)
  (v:∀ n:ℕ,((n:J)+(a:J))^2-(u+1)^2≠0) :
  q0 a (u+1)-q0 a u=-(1/(u+(a:J))+1/(u+1-(a:J))):=by
 have x:=yl q v;have y:=yl q r
 have k:HasSum (fun n:ℕ=>
   2*(u+1)^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-(u+1)^2)) -
   2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2)))
   (q0 a (u+1)-q0 a u):=x.hasSum.sub y.hasSum
 let g:ℕ->J:=fun m=>1/((m:J)+(u+(a:J)))-1/((m:J)+((a:J)-u-1))
 have l:∀ n:ℕ,2*(u+1)^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-(u+1)^2)) - 2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))=g (n+1)-g n:=by
  intro n;have A:=KA q n;have j:=r n;have p:=v n;have F:((n:J)+1)+((a:J)-u-1)≠0:=by intro d;exact j (by linear_combination ((n:J)+(a:J)+u)*d)
  have G:(n:J)+(u+(a:J))≠0:=by intro d;exact j (by linear_combination ((n:J)+(a:J)-u)*d)
  have M:(n:J)+((a:J)-u-1)≠0:=by
   cases n with
   | zero=>
     intro d;exact i (by simp at d;linear_combination -d)
   | succ m=>
     have R:=r m;intro d;push_cast at d;exact R (by linear_combination ((m:J)+(a:J)+u)*d)
  have Q:((n:J)+1)+(u+(a:J))≠0:=by intro d;exact p (by linear_combination ((n:J)+(a:J)-(u+1))*d)
  simp only [g,cast_add,cast_one];field_simp [A,j,p,F,G,M,Q];ring
 have h:Tendsto g atTop (nhds 0):=by
  simpa [g,XD] using
   (us (u+(a:J))).sub (us ((a:J)-u-1))
 have f:Tendsto (fun N:ℕ=>∑ n∈range N,(g (n+1)-g n))
   atTop (nhds (0-g 0)):=by
  simp only [Finset.sum_range_sub];exact h.sub tendsto_const_nhds
 have e:Tendsto (fun N:ℕ=>∑ n∈range N,(g (n+1)-g n))
   atTop (nhds (q0 a (u+1)-q0 a u)):=
  k.tendsto_sum_nat.congr fun N=>Xr rfl fun n _=>l n
 rw [Xz e f];simp only [g,cast_zero,XB,zero_sub];have s:(a:J)-u-1≠0:=fun d=>i (by linear_combination -d);field_simp [t,i,s];ring
lemma Ga {u:J} (d:u≠0) (e:u+1≠0)
  (f:∀ n:ℕ,((n:J)+1)^2-u^2≠0)
  (g:∀ n:ℕ,((n:J)+1)^2-(u+1)^2≠0) :
  qe (u+1)-qe u=-(1/u+1/(u+1)):=by
 have h:=yT (a:=1) XL (by simpa using e) (by simpa using d)
  (by simpa using f) (by simpa using g)
 simpa [qe,add_comm] using h
lemma zp {u:J} (d:u+1/2≠0)
  (g:∀ n:ℕ,((n:J)+1/2)^2-u^2≠0)
  (i:∀ n:ℕ,((n:J)+1/2)^2-(u+1)^2≠0) :
  qf (u+1)-qf u=-(2/(u+1/2)):=by
 have h:=yT (a:=1/2) (by norm_num) (by simpa using d)
  (by intro f;exact d (by push_cast at f;linear_combination f))
  (by simpa using g) (by simpa using i)
 simp only [qf,Za,Zd,Zc] at h ⊢;rw [h];have e:u+1-1/2=u+1/2:=by ring
 rw [e];field_simp [d];ring
lemma Kf {a:D} (t:0 < a) {e:D} (m:0 < e)
  {u:J} (him:e<= |u.im|) :
  ‖q0 a u‖<=(2 / e)*‖u‖^2*(∑' n:ℕ,(1:D)/((n:D)+a)^2):=by
 have j:∀ n:ℕ,‖2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))‖<=(2 / e)*‖u‖^2*(1/((n:D)+a)^2):=by
  intro n;have f:(0:D) < (n:D)+a:=by positivity
  have i:=Kw t n;have p:((n:J)+(a:J))^2-u^2=(((n:J)+(a:J))-u)*(((n:J)+(a:J))+u):=by ring
  have q:e<=‖((n:J)+(a:J))-u‖:=by
   have:=Z1 (((n:J)+(a:J))-u)
   simp only [Zh,Zf,Zr,Zp,XC,zero_sub,Xl] at this;linarith
  have r:e<=‖((n:J)+(a:J))+u‖:=by
   have:=Z1 (((n:J)+(a:J))+u)
   simp only [Zf,Zr,Zp,XC,XB] at this;linarith
  have d:((n:D)+a)<=max ‖((n:J)+(a:J))-u‖ ‖((n:J)+(a:J))+u‖:=by
   by_cases hsign:0<=u.re
   · refine ZQ ?_ (ZV _ _)
     have:=Z0 (((n:J)+(a:J))+u)
     simp only [Ze,Zq,Zo] at this;rw [Xj (by linarith)] at this;linarith
   · refine ZQ ?_ (ZU _ _)
     have:=Z0 (((n:J)+(a:J))-u)
     simp only [Zg,Ze,Zq,Zo] at this;rw [Xj (by linarith)] at this;linarith
  have h:e*((n:D)+a)<=‖((n:J)+(a:J))^2-u^2‖:=by
   rw [p,X5];rcases le_total ‖((n:J)+(a:J))-u‖ ‖((n:J)+(a:J))+u‖ with g | g
   · rw [max_eq_right g] at d;exact ZZ q d f.le (by linarith)
   · rw [max_eq_left g] at d
     calc e*((n:D)+a)=((n:D)+a)*e:=mul_comm _ _
      _<=‖((n:J)+(a:J))-u‖*‖((n:J)+(a:J))+u‖:=
       ZZ d r m.le (by linarith)
  rw [X7,X5,X5,X6,i,XP]
  have l:2*‖u‖^2/(((n:D)+a)*‖((n:J)+(a:J))^2-u^2‖)<=2*‖u‖^2/(((n:D)+a)*(e*((n:D)+a))):=
   X1 (by positivity) (by positivity)
     (ZX h f.le)
  refine l.trans_eq ?_
  have v:((n:D)+a)≠0:=f.ne';field_simp [v,m.ne']
 have k:=(yx t (s:=2) (by omega)).mul_left ((2 / e)*‖u‖^2);have g:=Xv (k.of_norm_bounded j).norm
 calc ‖q0 a u‖
   <=∑' n:ℕ,‖2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))‖:=g
  _<=∑' n:ℕ,(2 / e)*‖u‖^2*(1/((n:D)+a)^2):=
        ZO j (k.of_norm_bounded j).norm k
  _=(2 / e)*‖u‖^2*(∑' n:ℕ,(1:D)/((n:D)+a)^2):=tsum_mul_left
lemma Gb (s:ℕ) (q:2<=s) :(∑' n:ℕ,(1:D)/((n:D)+1/2)^s)=((2:D)^s-1)*zeta s:=by
 let f:ℕ->D:=fun n=>(1:D)/((n:D)+1)^s;have d:Summable f:=qv q;have j:(∑' n:ℕ,f n)=zeta s:=rfl;have e:HasSum f (zeta s):=j ▸ d.hasSum
 have m:HasSum (fun n:ℕ=>f (2*n+1)) (zeta s/2^s):=by
  have r:=e.div_const ((2:D)^s)
  refine r.congr_fun fun n=>?_
  dsimp only [f];push_cast;rw [div_div,← XG];congr 2;ring
 have g:Summable (fun n:ℕ=>f (2*n)):=
  d.comp_injective (fun a b (h:2*a=2*b)=>by omega)
 have k:HasSum f ((∑' n:ℕ,f (2*n))+zeta s/2^s):=
  HasSum.even_add_odd (f:=f) g.hasSum m
 have t:(∑' n:ℕ,f (2*n))+zeta s/2^s=zeta s:=k.unique e;have i:(∑' n:ℕ,f (2*n))=(1-1/(2:D)^s)*zeta s:=by linarith [show zeta s-zeta s/2^s=(1-1/(2:D)^s)*zeta s by ring]
 have l:(fun n:ℕ=>(1:D)/((n:D)+1/2)^s)=fun n:ℕ=>(2:D)^s*f (2*n):=by
  ext n;dsimp only [f];push_cast;have p:(2:D)^s≠0:=by positivity
  rw [mul_one_div,show ((2:D)*(n:D)+1)=2*((n:D)+1/2) by ring,XG];field_simp [p]
 rw [l,tsum_mul_left,i];have p:(2:D)^s≠0:=by positivity
 field_simp [p]
lemma Mr {a:D} (e:0 < a) {u:J} (k:‖u‖ < a) :Summable (fun p:ℕ × ℕ=>
   2*u^(2*p.2+2)/((p.1:J)+(a:J))^(2*p.2+3)):=by
 have h:∀ n:ℕ,a<=(n:D)+a:=fun n=>by linarith [cast_nonneg (α:=D) n]
 refine Summable.of_norm ?_
 have i:∀ p:ℕ × ℕ,‖2*u^(2*p.2+2)/((p.1:J)+(a:J))^(2*p.2+3)‖<=(2*‖u‖^2/((p.1:D)+a)^3)*(‖u‖/a)^(2*p.2):=by
  intro ⟨n,m⟩;have f:(0:D) < (n:D)+a:=by positivity
  have d:=Kw e n;simp only [X7,X5,X6,d,XP];rw [XI,XI];have g:2*(‖u‖^(2*m)*‖u‖^2)/(((n:D)+a)^(2*m)*((n:D)+a)^3)=(2*‖u‖^2/((n:D)+a)^3)*(‖u‖/((n:D)+a))^(2*m):=by rw [XH];field_simp [f.ne']
  rw [g];refine ZX (X0 (by positivity) ?_ _) (by positivity);exact X1 (ZW u) e (h n)
 have l:Summable (fun n:ℕ=>2*‖u‖^2/((n:D)+a)^3):=by simpa [Xy] using (yx e (s:=3) (by omega)).mul_left (2*‖u‖^2)
 have q:Summable (fun m:ℕ=>(‖u‖/a)^(2*m)):=by
  have j:(‖u‖/a)^2 < 1:=by have r:‖u‖/a < 1:=(div_lt_one e).mpr k;nlinarith [div_nonneg (ZW u) e.le]
  simpa [XJ] using summable_geometric_of_lt_one (Xn _) j
 exact Summable.of_nonneg_of_le (fun _=>ZW _) i
  (l.mul_of_nonneg q (fun _=>by positivity) (fun _=>by positivity))
lemma RB {a:D} (i:0 < a) {u:J} (r:‖u‖ < a) (n:ℕ) :(∑' m:ℕ,2*u^(2*m+2)/((n:J)+(a:J))^(2*m+3))=2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2)):=by
 have q:a<=(n:D)+a:=by linarith [cast_nonneg (α:=D) n]
 have j:(0:D) < (n:D)+a:=by positivity
 have g:=KA i n;have d:=Kw i n;have l:‖u^2/((n:J)+(a:J))^2‖ < 1:=by rw [X7,X6,X6,d,div_lt_one (by positivity)];nlinarith [ZW u]
 have e:=tsum_geometric_of_norm_lt_one l
 have k:(fun m:ℕ=>2*u^(2*m+2)/((n:J)+(a:J))^(2*m+3))=fun m:ℕ=>(2*u^2/((n:J)+(a:J))^3)*(u^2/((n:J)+(a:J))^2)^m:=by
  ext m;rw [XH,← XJ,← XJ,← mul_div_mul_comm,mul_assoc (2:J),← XI,← XI];congr 1
  · congr 2;omega
  · congr 1;omega
 rw [k,tsum_mul_left,e]
 have h:((n:J)+(a:J))^2-u^2≠0:=by
  intro p
  have:=ZP norm (sub_eq_zero.mp p)
  rw [X6,X6,d] at this;nlinarith [ZW u]
 have f:1-u^2/((n:J)+(a:J))^2=(((n:J)+(a:J))^2-u^2)/((n:J)+(a:J))^2:=by rw [sub_div,div_self (Xq 2 g)]
 rw [f,inv_div];field_simp [g,h]
lemma RC {a:D} (d:0 < a) (u:J) (m:ℕ) :(∑' n:ℕ,2*u^(2*m+2)/((n:J)+(a:J))^(2*m+3))=2*Complex.ofReal (∑' n:ℕ,(1:D)/((n:D)+a)^(2*m+3))*u^(2*m+2):=by
 have e:Summable (fun n:ℕ=>(1:D)/((n:D)+a)^(2*m+3)):=
  yx d (by omega)
 have f:HasSum (fun n:ℕ=>Complex.ofReal ((1:D)/((n:D)+a)^(2*m+3)))
   (Complex.ofReal (∑' n:ℕ,(1:D)/((n:D)+a)^(2*m+3))):=
  Complex.hasSum_ofReal.mpr e.hasSum
 have g:HasSum (fun n:ℕ=>2*u^(2*m+2)/((n:J)+(a:J))^(2*m+3))
   ((2*u^(2*m+2))*Complex.ofReal (∑' n:ℕ,(1:D)/((n:D)+a)^(2*m+3))):=by
  refine (f.mul_left (2*u^(2*m+2))).congr_fun fun n=>?_
  rw [Za,Zd,Complex.ofReal_pow,Z9,Zb,mul_one_div]
 rw [g.tsum_eq];ring
lemma RV {a:D} (g:0 < a) {u:J} (h:‖u‖ < a) :q0 a u=∑' m:ℕ,2*Complex.ofReal (∑' n:ℕ,(1:D)/((n:D)+a)^(2*m+3))*u^(2*m+2):=by
 let f:ℕ->ℕ->J:=fun n m=>2*u^(2*m+2)/((n:J)+(a:J))^(2*m+3);have d:Summable (Function.uncurry f):=Mr g h
 have e:(∑' n:ℕ,∑' m:ℕ,f n m)=∑' m:ℕ,∑' n:ℕ,f n m:=
  d.tsum_comm.symm
 unfold q0
 calc ∑' n:ℕ,2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))
   =∑' n:ℕ,∑' m:ℕ,f n m:=by congr 1;ext n;exact (RB g h n).symm
  _=∑' m:ℕ,∑' n:ℕ,f n m:=e
  _=∑' m:ℕ,2*Complex.ofReal (∑' n:ℕ,(1:D)/((n:D)+a)^(2*m+3))*u^(2*m+2):=by congr 1;ext m;exact RC g u m
lemma MI {u:J} (d:‖u‖ < 1/2) :qf u=∑' m:ℕ,2*((2:J)^(2*m+3)-1)*(zeta (2*m+3):J)*u^(2*m+2):=by have h:=RV (a:=1/2) (by norm_num) d;rw [qf,h];congr 1;ext m;rw [Gb (2*m+3) (by omega)];push_cast;ring
lemma K1 {a:D} (e:0 < a) {u:J}
   (f:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0) :
   q0 a u=2*u^2/((a:J)*((a:J)^2-u^2))+q0 (a+1) u:=by
 have h:=(yl e f).tsum_eq_zero_add;unfold q0 at h ⊢;rw [h];congr 1
 · simp
 · congr 1;ext n;have d:((n+1:ℕ):J)+(a:J)=(n:J)+((a+1:D):J):=by push_cast;ring
   rw [d]
end PsiSeries
end OMA.S_mo_487665
open Complex Real Filter Topology
namespace OMA.S_mo_487665
section GrowthEngine
lemma yU (c:J) :Tendsto (fun m:ℕ=>(1:J)/((m:J)+c)) atTop (nhds 0):=by
 refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
 refine squeeze_zero_norm' (a:=fun m:ℕ=>((m:D)-‖c‖)⁻¹) ?_ ?_
 · filter_upwards [eventually_ge_atTop (⌈‖c‖⌉₊+1)] with m f
   have e:(0:D) < (m:D)-‖c‖:=by
    have:‖c‖<=(⌈‖c‖⌉₊:D):=Nat.le_ceil _
    have:(⌈‖c‖⌉₊+1:D)<=(m:D):=by exact_mod_cast f
    linarith
   rw [Z,Xj (ZW _),X7,Xc,one_div]
   refine inv_anti₀ e ?_
   have d:=Xa (m:J) (-c);rw [Xb,o,sub_neg_eq_add] at d;exact d
 · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
lemma RW:q0 2 1=1/2:=by
 have i:∀ n:ℕ,((n:J)+(2:D))^2-(1:J)^2≠0:=by intro n d;have j:=ZP Complex.re d;simp only [pow_two,Zg,Zi,Ze,Zq,Zo,Zp,Zr,Zf,Zk,Zl,XC,XA,XD,Complex.zero_re] at j;have x:(0:D)<=(n:D):=cast_nonneg n;nlinarith
 have q:=(yl (a:=2) (by norm_num) i).hasSum;let g:ℕ->J:=fun m=>1/((m:J)+1)-1/((m:J)+2)
 have e:∀ n:ℕ,2*(1:J)^2/(((n:J)+(2:D))*(((n:J)+(2:D))^2-(1:J)^2))=g n-g (n+1):=by
  intro n;have r:(n:J)+1≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have s:(n:J)+2≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have t:(n:J)+3≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have v:((n:J)+2)^2-1≠0:=by intro d;exact i n (by simpa using d)
  simp only [g,cast_add,cast_one,Zc];have k:(n:J)+1+2=(n:J)+3:=by ring
  have l:(n:J)+1+1=(n:J)+2:=(by ring);rw [k,l];field_simp [r,s,t,v];ring
 have p:Tendsto g atTop (nhds 0):=by simpa [g,XD] using (yU 1).sub (yU 2)
 have h:Tendsto (fun N:ℕ=>∑ n∈range N,(g n-g (n+1)))
   atTop (nhds (g 0-0)):=by
  simp only [Finset.sum_range_sub'];exact tendsto_const_nhds.sub p
 have f:Tendsto (fun N:ℕ=>∑ n∈range N,(g n-g (n+1)))
   atTop (nhds (q0 2 1)):=
  q.tendsto_sum_nat.congr fun N=>Xr rfl fun n _=>e n
 rw [Xz f h];simp only [g,cast_zero,XB,XD];norm_num
lemma uS:q0 (3/2) 1=4/3:=by
 have k:∀ n:ℕ,((n:J)+((3/2:D):J))^2-(1:J)^2≠0:=by intro n d;have l:=ZP Complex.re d;simp only [pow_two,Zg,Zi,Ze,Zq,Zo,Zp,Zr,Zf,Zk,Zl,XC,XA,XD,Complex.zero_re] at l;have A:(0:D)<=(n:D):=cast_nonneg n;nlinarith
 have q:=(yl (a:=3/2) (by norm_num) k).hasSum;let g:ℕ->J:=fun m=>1/((m:J)+1/2)-1/((m:J)+3/2)
 have e:∀ n:ℕ,2*(1:J)^2/(((n:J)+((3/2:D):J))*(((n:J)+((3/2:D):J))^2-(1:J)^2))=g n-g (n+1):=by
  intro n;have r:2*(n:J)+1≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have s:2*(n:J)+3≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have t:2*(n:J)+5≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have v:(n:J)+1/2≠0:=fun d=>r (by linear_combination 2*d);have x:(n:J)+3/2≠0:=fun d=>s (by linear_combination 2*d);have y:(n:J)+5/2≠0:=fun d=>t (by linear_combination 2*d);have F:((n:J)+3/2)^2-1≠0:=by intro d;exact k n (by push_cast;simpa using d)
  simp only [g,cast_add,cast_one,Za,Zc,one_pow,XE];have h:(n:J)+1+3/2=(n:J)+5/2:=by ring
  have i:(n:J)+1+1/2=(n:J)+3/2:=(by ring);rw [h,i]
  grind
 have p:Tendsto g atTop (nhds 0):=by simpa [g,XD] using (yU (1/2)).sub (yU (3/2))
 have j:Tendsto (fun N:ℕ=>∑ n∈range N,(g n-g (n+1)))
   atTop (nhds (g 0-0)):=by
  simp only [Finset.sum_range_sub'];exact tendsto_const_nhds.sub p
 have f:Tendsto (fun N:ℕ=>∑ n∈range N,(g n-g (n+1)))
   atTop (nhds (q0 (3/2) 1)):=
  q.tendsto_sum_nat.congr fun N=>Xr rfl fun n _=>e n
 rw [Xz f j];simp only [g,cast_zero,XB,XD];norm_num
lemma M0 :Tendsto (fun N:ℕ=>∑ n∈range N,((1:D)/(2*(n:D)+2)-1/(2*(n:D)+3)))
    atTop (nhds (1-Real.log 2)):=by
 have e:∀ n:ℕ,(1:D)/(2*(n:D)+2)-1/(2*(n:D)+3)=∫ x in (0:D)..1,(x^(2*n+1)-x^(2*n+2)):=by
  intro n
  rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
    ((continuous_pow _).intervalIntegrable 0 1),integral_pow,integral_pow]
  simp [cast_add,Nat.cast_mul];ring
 have i:∀ N:ℕ,(∑ n∈range N,((1:D)/(2*(n:D)+2)-1/(2*(n:D)+3)))=(∫ x in (0:D)..1,x/(1+x)) - ∫ x in (0:D)..1,x^(2*N+1)/(1+x):=by
  intro N
  have j:ContinuousOn (fun x:D=>x/(1+x)) (Set.uIcc 0 1):=by
    refine continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x a=>?_
    rw [Set.uIcc_of_le XM] at a;dsimp;linarith [a.1]
  have k:ContinuousOn (fun x:D=>x^(2*N+1)/(1+x)) (Set.uIcc 0 1):=by
    refine (continuousOn_pow _).div (continuousOn_const.add continuousOn_id) fun x a=>?_
    rw [Set.uIcc_of_le XM] at a;dsimp;linarith [a.1]
  rw [← intervalIntegral.integral_sub (j.intervalIntegrable) (k.intervalIntegrable)];simp_rw [e]
  rw [← intervalIntegral.integral_finsetSum (f:=fun n x=>x^(2*n+1)-x^(2*n+2))
    fun n _=>((continuous_pow _).sub (continuous_pow _)).intervalIntegrable 0 1]
  refine intervalIntegral.integral_congr fun x a=>?_
  rw [Set.uIcc_of_le XM] at a;have l:1+x≠0:=by linarith [a.1]
  have q:(∑ n∈range N,(x^(2*n+1)-x^(2*n+2)))*(1+x)=x-x^(2*N+1):=by
    rw [Finset.sum_mul]
    have p:∀ n:ℕ,(x^(2*n+1)-x^(2*n+2))*(1+x)=x^(2*n+1)-x^(2*(n+1)+1):=fun n=>by
     rw [show 2*(n+1)+1=(2*n+1)+2 by omega,show 2*n+2=(2*n+1)+1 by omega,XI,XI];ring
    simp_rw [p];rw [Finset.sum_range_sub' (f:=fun n=>x^(2*n+1)) N];simp
  field_simp [l];linarith [q]
 have h:(∫ x in (0:D)..1,x/(1+x))=1-Real.log 2:=by
  have y:Set.EqOn (fun x:D=>x/(1+x)) (fun x:D=>1-(1+x)⁻¹) (Set.uIcc 0 1):=by
    intro x a;rw [Set.uIcc_of_le XM] at a;have l:1+x≠0:=by linarith [a.1]
    field_simp [l];ring
  rw [intervalIntegral.integral_congr y]
  have d:ContinuousOn (fun x:D=>(1+x)⁻¹) (Set.uIcc 0 1):=
    (continuousOn_const.add continuousOn_id).inv₀ fun x a=>by
     rw [Set.uIcc_of_le XM] at a;dsimp;linarith [a.1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const d.intervalIntegrable];have F:(∫ _ in (0:D)..1,(1:D))=1:=by simp
  have G:(∫ x in (0:D)..1,(1+x)⁻¹)=Real.log 2:=by
    have m:∀ x∈Set.uIcc (0:D) 1,HasDerivAt (fun t:D=>Real.log (1+t)) (1+x)⁻¹ x:=by
     intro x a;rw [Set.uIcc_of_le XM] at a;have r:(0:D) < 1+x:=by linarith [a.1]
     have M:=(ZE x).const_add (1:D);simpa [one_div] using M.log r.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt m d.intervalIntegrable];norm_num
  rw [F,G]
 have s:Tendsto (fun N:ℕ=>∫ x in (0:D)..1,x^(2*N+1)/(1+x))
    atTop (nhds 0):=by
  refine squeeze_zero (g:=fun N:ℕ=>(1:D)/(2*(N:D)+2)) (fun N=>?_) (fun N=>?_) ?_
  · refine intervalIntegral.integral_nonneg XM fun x a=>?_
    exact div_nonneg (Xo a.1 _) (by linarith [a.1])
  · have A:∫ x in (0:D)..1,x^(2*N+1)/(1+x)<=∫ x in (0:D)..1,x^(2*N+1):=by
     refine intervalIntegral.integral_mono_on XM ?_ ((continuous_pow _).intervalIntegrable 0 1) ?_
     · exact ((continuousOn_pow _).div (continuousOn_const.add continuousOn_id) fun x a=>by
        rw [Set.uIcc_of_le XM] at a;dsimp;linarith [a.1]).intervalIntegrable
     · intro x a;exact Xf (Xo a.1 _) (by linarith [a.1])
    refine A.trans_eq ?_
    rw [integral_pow];simp [cast_add,Nat.cast_mul];ring
  · have v:Tendsto (fun N:ℕ=>(2:D)*(N:D)+2) atTop atTop:=
     (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp v).congr fun N=>by simp [one_div]
 simp_rw [i,h];simpa [XD] using tendsto_const_nhds.sub s
lemma uI:q0 (3/2) (1/2)=3-4*(Real.log 2:J):=by
 have l:∀ n:ℕ,((n:J)+((3/2:D):J))^2-((1/2:J))^2≠0:=by intro n d;have p:=ZP Complex.re d;simp only [pow_two,Zg,Zi,Ze,Zq,Zo,Zp,Zr,Zf,Zk,Zl,Zs,Zt,XC,zero_div,XA,XD,Complex.zero_re] at p;have R:(0:D)<=(n:D):=cast_nonneg n;nlinarith
 have x:=(yl (a:=3/2) (by norm_num) l).hasSum;let g:ℕ->J:=fun m=>1/((m:J)+1)
 have e:∀ n:ℕ,2*((1/2:J))^2/(((n:J)+((3/2:D):J))*(((n:J)+((3/2:D):J))^2-((1/2:J))^2))=(g (n+1)-g n)+4*Complex.ofReal ((1:D)/(2*(n:D)+2)-1/(2*(n:D)+3)):=by
  intro n;have y:(n:J)+1≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have A:(n:J)+2≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have F:(n:J)+3/2≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have G:2*(n:J)+2≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have M:2*(n:J)+3≠0:=by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) n]
  have Q:((n:J)+3/2)^2-(1/2:J)^2≠0:=by intro d;exact l n (by push_cast;simpa using d)
  simp only [g,cast_add,cast_one,Complex.ofReal_sub,Za,Zd,Z9,Z8,Zc,Zb];have q:(n:J)+1+1=(n:J)+2:=by ring
  rw [q];have f:((n:J)+3/2)*(((n:J)+3/2)^2-(1/2:J)^2)≠0:=Xp F Q;rw [div_eq_iff f];have r:1/((n:J)+2)*(((n:J)+3/2)*(((n:J)+3/2)^2-(1/2:J)^2))=((n:J)+3/2)*((n:J)+1):=by rw [one_div_mul_eq_div,div_eq_iff A];ring
  have s:1/((n:J)+1)*(((n:J)+3/2)*(((n:J)+3/2)^2-(1/2:J)^2))=((n:J)+3/2)*((n:J)+2):=by rw [one_div_mul_eq_div,div_eq_iff y];ring
  have t:4*(1/(2*(n:J)+2))*(((n:J)+3/2)*(((n:J)+3/2)^2-(1/2:J)^2))=2*((n:J)+3/2)*((n:J)+2):=by rw [mul_one_div,div_mul_eq_mul_div,div_eq_iff G];ring
  have v:4*(1/(2*(n:J)+3))*(((n:J)+3/2)*(((n:J)+3/2)^2-(1/2:J)^2))=2*(((n:J)+3/2)^2-(1/2:J)^2):=by rw [mul_one_div,div_mul_eq_mul_div,div_eq_iff M];ring
  linear_combination -r+s-t+v
 have i:Tendsto (fun N:ℕ=>∑ n∈range N,(g (n+1)-g n))
   atTop (nhds (0-g 0)):=by
  simp only [Finset.sum_range_sub];exact (yU 1).sub tendsto_const_nhds
 have j:Tendsto (fun N:ℕ=>
   4*Complex.ofReal (∑ n∈range N,((1:D)/(2*(n:D)+2)-1/(2*(n:D)+3))))
   atTop (nhds (4*Complex.ofReal (1-Real.log 2))):=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp M0).const_mul 4
 have k:Tendsto (fun N:ℕ=>
   (∑ n∈range N,(g (n+1)-g n))+
   4*Complex.ofReal (∑ n∈range N,((1:D)/(2*(n:D)+2)-1/(2*(n:D)+3))))
   atTop (nhds ((0-g 0)+4*Complex.ofReal (1-Real.log 2))):=i.add j
 have h:Tendsto (fun N:ℕ=>
   (∑ n∈range N,(g (n+1)-g n))+
   4*Complex.ofReal (∑ n∈range N,((1:D)/(2*(n:D)+2)-1/(2*(n:D)+3))))
   atTop (nhds (q0 (3/2) (1/2))):=by
  refine x.tendsto_sum_nat.congr fun N=>?_
  rw [Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib];exact Xr rfl fun n _=>e n
 rw [Xz h k];simp only [g,cast_zero,XB,div_one,zero_sub,Complex.ofReal_sub,Zd];ring
lemma S8 (n k:ℕ) :(n+1)*choose n k=(k+1)*choose (n+1) (k+1):=by
 induction n generalizing k with
 | zero=>
   cases k with
   | zero=>simp
   | succ j=>simp [Nat.choose_eq_zero_of_lt (show 1 < j+2 by omega)]
 | succ m ih=>
   cases k with
   | zero=>simp
   | succ j=>
     rw [Nat.choose_succ_succ (m+1) (j+1),mul_add];have d:=ih (j+1);have e:=ih j;rw [Nat.choose_succ_succ m j]
     simp only [Nat.succ_eq_add_one] at*
     have a:m.choose j+m.choose (j+1)=(m+1).choose (j+1):=(Nat.choose_succ_succ m j).symm
     calc (m+1+1)*(m.choose j+m.choose (j+1))
       =(m+1)*m.choose j+(m+1)*m.choose (j+1)+(m.choose j+m.choose (j+1)):=by ring
      _=(j+1)*(m+1).choose (j+1)+(j+1+1)*(m+1).choose (j+1+1)+(m+1).choose (j+1):=by rw [d,e,a]
      _=(j+1+1)*(m+1).choose (j+1)+(j+1+1)*(m+1).choose (j+1+1):=by ring
      _=(j+1+1)*(m.choose j+m.choose (j+1))+(j+1+1)*(m+1).choose (j+1+1):=by rw [a]
lemma zR (k:ℕ) :((k+1:D))*(choose (2*(k+1)) (k+1):D)=2*(2*(k:D)+1)*(choose (2*k) k:D):=by
 have d:(k+1)*choose (2*(k+1)) (k+1)=2*(2*k+1)*choose (2*k) k:=by
  have e:choose (2*k+1) (k+1)=choose (2*k+1) k:=by have h:=Nat.choose_symm_add (a:=k) (b:=k+1);rw [show k+(k+1)=2*k+1 by omega] at h;exact h.symm
  have f:choose (2*(k+1)) (k+1)=2*choose (2*k+1) (k+1):=by rw [show 2*(k+1)=(2*k+1)+1 by omega,Nat.choose_succ_succ,e];ring
  have g:=S8 (2*k) k;rw [f];linarith
 exact_mod_cast d
lemma uA {k:ℕ} (p:1<=k) :(16:D)^k/(4*(k:D))<=(choose (2*k) k:D)^2:=by
 induction k,p using Nat.le_induction with
 | base=>norm_num
 | succ m hm ih=>
   have a:(0:D) < (m:D):=(by exact_mod_cast hm);have d:(0:D) < (m:D)+1:=by positivity
   have e:=zR m
   have j:((m:D)+1)^2*(choose (2*(m+1)) (m+1):D)^2=4*(2*(m:D)+1)^2*(choose (2*m) m:D)^2:=by
    have:=ZP (fun x=>x^2) e
    linarith
   have q:4*(2*(m:D)+1)^2*((16:D)^m/(4*(m:D)))<=((m:D)+1)^2*(choose (2*(m+1)) (m+1):D)^2:=by rw [j];exact ZX ih (by positivity)
   have n:(16:D)^(m+1)/(4*((m:D)+1))*((m:D)+1)^2<=4*(2*(m:D)+1)^2*((16:D)^m/(4*(m:D))):=by
    rw [pow_succ];have l:(0:D)<=(16:D)^m:=by positivity
    have r:4*(m:D)*((m:D)+1)<=(2*(m:D)+1)^2:=(by nlinarith);have h:(16:D)^m*16/(4*((m:D)+1))*((m:D)+1)^2=(16:D)^m*(4*((m:D)+1)):=by field_simp [d.ne'];ring
    have f:4*(2*(m:D)+1)^2*((16:D)^m/(4*(m:D)))=(16:D)^m*((2*(m:D)+1)^2/(m:D)):=(by field_simp [a.ne']);rw [h,f];refine ZX ?_ l;rw [le_div_iff₀ a];nlinarith
   have i:(16:D)^(m+1)/(4*((m:D)+1))*((m:D)+1)^2<=(choose (2*(m+1)) (m+1):D)^2*((m:D)+1)^2:=(by linarith);have g:((m+1:ℕ):D)=(m:D)+1:=by push_cast;ring
   rw [g];exact le_of_mul_le_mul_right i (by positivity)
lemma zq {r:D} (Y:0 < r) (k:ℕ) :(∏ j∈Icc 1 k,(1+r^2/(j:D)^2)^3/64)<=rexp (π*r):=by
 let f:D->D:=fun x=>3*Real.log (1+r^2/x^2)-6*Real.log 2
 let F:D->D:=fun x=>
   3*x*Real.log (1+r^2/x^2)+6*r*Real.arctan (x/r)-6*x*Real.log 2
 have a:∀ x:D,0 < x->HasDerivAt F (f x) x:=by
   intro x Q;have R:x≠0:=Q.ne';have vf:0 < 1+r^2/x^2:=by positivity
   have v2:HasDerivAt (fun t:D=>1+r^2/t^2) (-(2*r^2/x^3)) x:=by
     have h1:HasDerivAt (fun t:D=>t^2) (2*x) x:=(by simpa using ZF 2 x);have h3:=(hasDerivAt_const x (1:D)).fun_add ((hasDerivAt_const x (r^2)).fun_div h1 (Xq 2 R))
     rwa [show 0+(0*x^2-r^2*(2*x))/(x^2)^2=-(2*r^2/x^3) by field_simp [R];ring] at h3
   have M:HasDerivAt (fun t:D=>3*t*Real.log (1+r^2/t^2))
       (3*Real.log (1+r^2/x^2)+3*x*(-(2*r^2/x^3)/(1+r^2/x^2))) x:=by
     have vk:HasDerivAt (fun t:D=>3*t) 3 x:=(by simpa using (ZE x).const_mul (3:D));exact vk.fun_mul (v2.log vf.ne')
   have v0:HasDerivAt (fun t:D=>6*r*Real.arctan (t/r))
       (6*r*((1+(x/r)^2)⁻¹*(1/r))) x:=by
     have v3:HasDerivAt (fun t:D=>t/r) (1/r) x:=(by simpa using (ZE x).div_const r);have q:=(Real.hasDerivAt_arctan (x/r)).comp x v3;rw [one_div] at q;exact (q.congr_of_eventuallyEq (Eventually.of_forall fun _=>rfl)).const_mul (6*r)
   have v4:HasDerivAt (fun t:D=>6*t*Real.log 2) (6*Real.log 2) x:=by have vl:HasDerivAt (fun t:D=>6*t) 6 x:=(by simpa using (ZE x).const_mul (6:D));simpa using vl.mul_const (Real.log 2)
   have vg:=(M.fun_add v0).fun_sub v4
   have vh:3*Real.log (1+r^2/x^2)+3*x*(-(2*r^2/x^3)/(1+r^2/x^2))+6*r*((1+(x/r)^2)⁻¹*(1/r))-6*Real.log 2=f x:=by
     dsimp only [f];have v7:x^2+r^2≠0:=by positivity
     have v8:1+r^2/x^2=(x^2+r^2)/x^2:=(by field_simp [R]);have v9:1+(x/r)^2=(x^2+r^2)/r^2:=by field_simp [Y.ne'];ring
     rw [v8,v9,inv_div];field_simp [R,Y.ne',v7];ring
   rwa [vh] at vg
 have e:∀ {x y:D},0 < x->x<=y->f y<=f x:=fun {x y} Q hxy=>by
   dsimp only [f];have v3:=X1 (Xn r) (by positivity) (X0 Q.le hxy 2);linarith [Real.log_le_log (by positivity) (by linarith:1+r^2/y^2<=1+r^2/x^2)]
 have va:∀ x:D,0 < x->F x<=π*r:=by
   intro x Q;set g:D:=r/Real.sqrt 3;have h:0 < g:=div_pos Y (Real.sqrt_pos.mpr (by norm_num));have U:Real.log 4=2*Real.log 2:=by rw [show (4:D)=2^2 by norm_num,Real.log_pow];norm_num
   have vb:g^2=r^2/3:=by dsimp only [g];rw [XH,ZM (by norm_num)]
   have v5:f g=0:=by dsimp only [f];rw [vb,show 1+r^2/(r^2/3)=4 by field_simp [Y.ne'];ring,U];ring
   have vi:F g=π*r:=by
     dsimp only [F,g];have h1:r^2/(r/Real.sqrt 3)^2=3:=by rw [XH,ZM (by norm_num)];field_simp [Y.ne']
     have h2:(r/Real.sqrt 3)/r=1/Real.sqrt 3:=(by field_simp [Y.ne']);have vc:Real.arctan (1/Real.sqrt 3)=π/6:=by rw [← Real.tan_pi_div_six];exact Real.arctan_tan (by linarith [Zu]) (by linarith [Zu])
     rw [h1,h2,show (1+3:D)=4 by norm_num,U,vc];ring
   rw [← vi];rcases le_total x g with A | A
   · rcases eq_or_lt_of_le A with rfl | s
     · exact le_rfl
     · obtain ⟨c,q,d⟩:=exists_hasDerivAt_eq_slope F f s
        (fun t p=>(a t (ZS Q p.1)).continuousAt.continuousWithinAt)
        (fun t p=>a t (lt_trans Q p.1))
       have W:0<=f c:=by rw [← v5];exact e (lt_trans Q q.1) q.2.le
       have N:0<=(F g-F x)/(g-x):=by rw [← d];exact W
       have:=Xm N (show 0<=g-x by linarith);rw [Xx _ (by linarith)] at this;linarith
   · rcases eq_or_lt_of_le A with rfl | s
     · exact le_rfl
     · obtain ⟨c,q,d⟩:=exists_hasDerivAt_eq_slope F f s
        (fun t p=>(a t (ZS h p.1)).continuousAt.continuousWithinAt)
        (fun t p=>a t (lt_trans h p.1))
       have W:f c<=0:=by rw [← v5];exact e h q.1.le
       have N:(F x-F g)/(x-g)<=0:=by rw [← d];exact W
       have:=mul_nonpos_of_nonpos_of_nonneg N (show 0<=x-g by linarith);rw [Xx _ (by linarith)] at this;linarith
 have v1:∀ m:ℕ,1<=m->(∑ j∈Icc 1 m,f (j:D))<=F (m:D):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>
     simp only [Finset.Icc_self,sum_singleton,cast_one];dsimp only [f,F]
     have ve:0<=6*r*Real.arctan (1/r):=by
       have h1:0<=Real.arctan (1/r):=by rw [← Real.arctan_zero];exact Real.arctan_mono (by positivity)
       positivity
     linarith
   | succ n hn ih=>
     rw [sum_Icc_succ_top (by omega)];have i:(0:D) < (n:D):=by exact_mod_cast hn
     have s:(n:D) < ((n+1:ℕ):D):=by push_cast;linarith
     have vd:ContinuousOn F (Set.Icc (n:D) ((n+1:ℕ):D)):=fun t p=>
       (a t (ZS i p.1)).continuousAt.continuousWithinAt
     obtain ⟨c,q,d⟩:=exists_hasDerivAt_eq_slope F f s vd
       (fun t p=>a t (lt_trans i p.1))
     have W:f ((n+1:ℕ):D)<=f c:=e (lt_trans i q.1) q.2.le
     have vn:f ((n+1:ℕ):D)<=F ((n+1:ℕ):D)-F (n:D):=by
       have vj:((n+1:ℕ):D)-(n:D)=1:=by push_cast;ring
       rw [vj,div_one] at d;linarith
     linarith
 rcases Nat.eq_zero_or_pos k with rfl | hk
 · simp only [Icc_eq_empty (by omega:¬ 1<=0),prod_empty];exact Real.one_le_exp (by positivity)
 · have l:∀ j∈Icc 1 k,(0:D) < (1+r^2/(j:D)^2)^3/64:=
     fun j _=>by positivity
   have v:(∑ j∈Icc 1 k,f (j:D))=Real.log (∏ j∈Icc 1 k,(1+r^2/(j:D)^2)^3/64):=by
     rw [Real.log_prod fun j hj=>(l j hj).ne']
     refine Xr rfl fun j hj=>?_
     dsimp only [f];rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,show (64:D)=2^6 by norm_num,Real.log_pow];norm_num
   have A:Real.log (∏ j∈Icc 1 k,(1+r^2/(j:D)^2)^3/64)<=π*r:=by rw [← v];exact (v1 k hk).trans (va (k:D) (by exact_mod_cast hk))
   have G:0 < ∏ j∈Icc 1 k,(1+r^2/(j:D)^2)^3/64:=
     Finset.prod_pos l
   rw [← Real.exp_log G];exact Real.exp_le_exp.mpr A
lemma uJ {r:D} (h:0 < r) (k:ℕ) :(∏ j∈Icc 1 k,(1+r^2/(j:D)^2)^3/64)<=rexp (π*r)*(1/2:D)^(k - ⌈2*r⌉₊):=by
 set M:ℕ:=⌈2*r⌉₊
 by_cases hkM:k<=M
 · rw [Nat.sub_eq_zero_of_le hkM,pow_zero,XE];exact zq h k
 · push Not at hkM
   have a:Icc 1 k=Icc 1 M ∪ Icc (M+1) k:=by ext j;simp only [Zy,mem_union];omega
   have d:Disjoint (Icc 1 M) (Icc (M+1) k):=by rw [disjoint_left];intro j e f;rw [Zy] at e f;omega
   rw [a,prod_union d];have e:=zq h M
   have f:(∏ j∈Icc (M+1) k,(1+r^2/(j:D)^2)^3/64)<=(1/2:D)^(k-M):=by
    have g:∀ j∈Icc (M+1) k,(1+r^2/(j:D)^2)^3/64<=(1/2:D):=by
     intro j p;rw [Zy] at p;have q:2*r<=(M:D):=Nat.le_ceil (2*r)
     have l:2*r<=(j:D):=by
      have:(M:D)<=(j:D):=by exact_mod_cast (show M<=j by omega)
      linarith
     have m:r^2/(j:D)^2<=1/4:=by have i:(0:D) < (j:D):=(by linarith);rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
     have n:(1+r^2/(j:D)^2)^3<=(5/4:D)^3:=
      X0 (by positivity) (by linarith) 3
     linarith [show (5/4:D)^3/64<=1/2 by norm_num]
    calc (∏ j∈Icc (M+1) k,(1+r^2/(j:D)^2)^3/64)
      <=∏ _j∈Icc (M+1) k,(1/2:D):=
           Xt (fun j _=>by positivity) g
     _=(1/2:D)^(Icc (M+1) k).card:=prod_const _
     _=(1/2:D)^(k-M):=by rw [Nat.card_Icc];congr 1;omega
   exact ZZ e f (Xu fun _ _=>by positivity) (Real.exp_nonneg _)
lemma uT {s t:D} (i:0<=s) (k:s<=1) {j:ℕ} (f:1<=j) :‖(j:J)^2-((s:J)+(t:J)*I)^2‖<=‖((j:J)+1/2)^2-((s:J)+(t:J)*I)^2‖:=by
 set b:J:=(s:J)+(t:J)*I;have g:(j:J)^2-b^2=((j:J)-b)*((j:J)+b):=by ring
 have h:((j:J)+1/2)^2-b^2=(((j:J)+1/2)-b)*(((j:J)+1/2)+b):=by ring
 rw [g,h,X5,X5];have e:(1:D)<=(j:D):=by exact_mod_cast f
 have a:‖(j:J)-b‖<=‖((j:J)+1/2)-b‖:=by rw [← sq_le_sq₀ (ZW _) (ZW _),O,O];simp only [Complex.normSq_apply,b,Zg,Zh,Ze,Zf,Zq,Zr,Zo,Zp,Zi,Zj,Zm,Zn,Zs,Zt,Zk,Zl];nlinarith
 have d:‖(j:J)+b‖<=‖((j:J)+1/2)+b‖:=by rw [← sq_le_sq₀ (ZW _) (ZW _),O,O];simp only [Complex.normSq_apply,b,Ze,Zf,Zq,Zr,Zo,Zp,Zi,Zj,Zm,Zn,Zs,Zt,Zk,Zl];nlinarith
 exact ZZ a d (ZW _) (ZW _)
end GrowthEngine
section MasterII_Algebra
noncomputable def qU (k:ℕ) (b:J):J:=
 (21*(k:J)^3-22*(k:J)^2+8*(k:J)-1) - b^2*(6*(k:J)-2)+b^4/(k:J)
noncomputable def qR (k:ℕ) (b:J):J:=
 63*(k:J)^2-44*(k:J)+8-6*b^2-b^4/(k:J)^2
noncomputable def qz (k:ℕ) (b:J):J:=
 (256:J)^k/((k:J)^7*(choose (2*k) k:J)^7)*(∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2)^4) / (∏ j∈range k,(1-4*b^2/(2*(j:J)+1)^2))
noncomputable def M6 (k:ℕ) (b:J):J:=qz k b*qU k b
noncomputable def qw (k:ℕ) (b:J):J:=
 8*(Real.log 2:J)-14*((H (2*k) 1:J)-(H k 1:J))-7/(k:J)+4*(-qe b+∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2))) - (-qf b+∑ j∈range k,2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)))
noncomputable def qt (k:ℕ) (b:J):J:=
 qz k b*(qU k b*qw k b+qR k b)
noncomputable def G6 (k:ℕ) (b:J):J:=
 b^4*qz k b*(1024*((k:J)-1/2)^5*((k:J)-1/2-b)*(2*b+1) / (2*(k:J)-2-2*b)^4)
noncomputable def K2 (k:ℕ) (b:J):J:=
 G6 k b*(qw k b+5/((k:J)-1/2)+1/((k:J)-1/2-b) - 8/(2*(k:J)-2-2*b))
lemma Gc (k:ℕ) (b:J):qz k (-b)=qz k b:=by simp [qz]
lemma Ba (k:ℕ) (b:J):M6 k (-b)=M6 k b:=by simp only [M6,Gc,qU];ring
lemma B7 (k:ℕ) (b:J):qw k (-b)=qw k b:=by simp [qw,GP,G9]
lemma Mf {k:ℕ} (v:1<=k) {b:J}
   (hb:∀ j∈Icc 1 (k-1),(j:J)^2-b^2≠0)
   (i:b≠0) (q:b+1≠0) (s:(k:J)-1-b≠0) :
   (∏ j∈Icc 1 (k-1),(1-(b+1)^2/(j:J)^2))=(-b*((k:J)+b)/(((k:J)-1-b)*(b+1)))*(∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2)):=by
 induction k,v using Nat.le_induction with
 | base=>
   simp only [Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,XE,cast_one];field_simp [i,q,s];ring
 | succ m hm ih=>
   have r:m+1-1=m:=(by omega);have e:m-1+1=m:=by omega
   rw [r]
   have f:∀ j∈Icc 1 (m-1),(j:J)^2-b^2≠0:=
    fun j A=>hb j (by rw [Zy] at A ⊢;omega)
   have l:(m:J)^2-b^2≠0:=hb m (by rw [Zy];omega)
   have a:(m:J)-b≠0:=fun n=>l (by linear_combination ((m:J)+b)*n);have g:(m:J)+b≠0:=fun n=>l (by linear_combination ((m:J)-b)*n);have t:(m:J)≠0:=ZL (by omega)
   have d:(m:J)-1-b≠0:=by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simpa using neg_ne_zero.mpr i
    · have h:=hb (m-1) (by rw [Zy];omega);have x:((m-1:ℕ):J)=(m:J)-1:=by rw [cast_sub (by omega),cast_one]
      rw [x] at h;exact fun n=>h (by linear_combination ((m:J)-1+b)*n)
   rw [← e,Finset.prod_Icc_succ_top (by omega),Finset.prod_Icc_succ_top (by omega),e];rw [ih f d];have p:((m+1:ℕ):J)=(m:J)+1:=by push_cast;ring
   have y:(m:J)-b≠0:=a;rw [p];field_simp [i,q,t,d,a,g,l];ring
lemma ur {k:ℕ} (l:1<=k) {b:J}
   (hb:∀ j∈range k,(2*(j:J)+1)^2-4*b^2≠0)
   (e:2*(k:J)-1-2*b≠0) :
   (∏ j∈range k,(1-4*(b+1)^2/(2*(j:J)+1)^2))=(-(2*(k:J)+1+2*b)/(2*(k:J)-1-2*b))*(∏ j∈range k,(1-4*b^2/(2*(j:J)+1)^2)):=by
 induction k,l using Nat.le_induction with
 | base=>
   simp only [range_one,prod_singleton,cast_zero,XA,XB,one_pow,div_one,cast_one] at e ⊢
   grind
 | succ m hm ih=>
   have d:∀ j∈range m,(2*(j:J)+1)^2-4*b^2≠0:=
    fun j p=>hb j (by rw [Zz] at p ⊢;omega)
   have q:=hb m (Zz.mpr (by omega));have g:2*(m:J)+1≠0:=by intro i;have:=ZP Complex.re i;simp at this;linarith [cast_nonneg (α:=D) m]
   have a:2*(m:J)-1-2*b≠0:=by
    have h:=hb (m-1) (Zz.mpr (by omega));have n:((m-1:ℕ):J)=(m:J)-1:=by rw [cast_sub (by omega),cast_one]
    rw [n] at h;exact fun i=>h (by linear_combination (2*(m:J)-1+2*b)*i)
   rw [Finset.prod_range_succ,Finset.prod_range_succ,ih d a];have f:((m+1:ℕ):J)=(m:J)+1:=by push_cast;ring
   rw [f] at e ⊢
   suffices hfac :-(2*(m:J)+1+2*b)/(2*(m:J)-1-2*b)*(1-4*(b+1)^2/(2*(m:J)+1)^2)=-(2*((m:J)+1)+1+2*b)/(2*((m:J)+1)-1-2*b)*(1-4*b^2/(2*(m:J)+1)^2) by
    linear_combination hfac*(∏ j∈range m,(1-4*b^2/(2*(j:J)+1)^2))
   field_simp [g,a,e];ring
lemma Mk {k:ℕ} (i:1<=k) {b:J}
  (a:∀ j∈Icc 1 (k-1),(j:J)^2-b^2≠0)
  (d:∀ j∈range k,(2*(j:J)+1)^2-4*b^2≠0)
  (f:b≠0) (g:b+1≠0) (h:(k:J)-1-b≠0)
  (e:2*(k:J)-1-2*b≠0) (_hbk3:2*(k:J)+1+2*b≠0) :
  (b+1)^4*qz k (b+1)=-((k:J)+b)^4*(2*(k:J)-1-2*b) / (((k:J)-1-b)^4*(2*(k:J)+1+2*b))*(b^4*qz k b):=by
 unfold qz;rw [Finset.prod_pow,Finset.prod_pow];rw [Mf i a f g h,ur i d e];field_simp [f,g,h,e]
lemma Rh {k:ℕ} (G:1<=k) {b:J}
  (n:(2*(k:J)+1)^2-4*b^2≠0) :
  qz (k+1) b=(2*((k:J)^2-b^2)^4 / ((k:J)*(2*(k:J)+1)^5*((2*(k:J)+1)^2-4*b^2)))*qz k b:=by
 unfold qz;have h:(k:J)≠0:=ZL (by omega);have t:(k:J)+1≠0:=by intro x;have:=ZP Complex.re x;simp at this;linarith [cast_nonneg (α:=D) k]
 have f:2*(k:J)+1≠0:=by intro x;have:=ZP Complex.re x;simp at this;linarith [cast_nonneg (α:=D) k]
 have a:(choose (2*k) k:J)≠0:=
  ZL (Nat.choose_pos (by omega)).ne'
 have g:((k:J)+1)*(choose (2*(k+1)) (k+1):J)=2*(2*(k:J)+1)*(choose (2*k) k:J):=by
  have:=ZP Complex.ofReal (zR k)
  push_cast at this ⊢;exact this
 have p:(choose (2*(k+1)) (k+1):J)=2*(2*(k:J)+1)*(choose (2*k) k:J)/((k:J)+1):=by rw [eq_div_iff t];linear_combination g
 have v:k+1-1=k:=by omega
 have i:k-1+1=k:=by omega
 rw [v,← i,Finset.prod_Icc_succ_top (by omega),i,Finset.prod_range_succ,pow_succ,p];have q:((k+1:ℕ):J)=(k:J)+1:=by push_cast;ring
 rw [q];set d:J:=∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2)^4;set e:J:=∏ j∈range k,(1-4*b^2/(2*(j:J)+1)^2)
 have r:(1-b^2/(k:J)^2)^4=((k:J)^2-b^2)^4/(k:J)^8:=by
  have F:1-b^2/(k:J)^2=((k:J)^2-b^2)/(k:J)^2:=(by rw [sub_div,div_self (Xq 2 h)]);rw [F,XH,← XJ]
 have s:1-4*b^2/(2*(k:J)+1)^2=((2*(k:J)+1)^2-4*b^2)/(2*(k:J)+1)^2:=by rw [sub_div,div_self (Xq 2 f)]
 rw [r,s];have l:((k:J)+1)^7*(2*(2*(k:J)+1)*(choose (2*k) k:J)/((k:J)+1))^7=(2*(2*(k:J)+1)*(choose (2*k) k:J))^7:=by rw [XH,mul_div_cancel₀ _ (Xq 7 t)]
 rw [l]
 have m :(256:J)^k*256/(2*(2*(k:J)+1)*(choose (2*k) k:J))^7*(((k:J)^2-b^2)^4/(k:J)^8) / (((2*(k:J)+1)^2-4*b^2)/(2*(k:J)+1)^2)=(2*((k:J)^2-b^2)^4 / ((k:J)*(2*(k:J)+1)^5*((2*(k:J)+1)^2-4*b^2)))*((256:J)^k/((k:J)^7*(choose (2*k) k:J)^7)):=by
  have y:(2*(2*(k:J)+1)*↑((2*k).choose k))^7*(k:J)^8*((2*(k:J)+1)^2-4*b^2)≠0:=by refine Xp (Xp (Xq 7 ?_) (Xq 8 h)) n;exact Xp (Xp (by norm_num) f) a
  have A:((k:J)*(2*(k:J)+1)^5*((2*(k:J)+1)^2-4*b^2))*((k:J)^7*↑((2*k).choose k)^7)≠0:=
   Xp (Xp (Xp h (Xq 5 f)) n)
    (Xp (Xq 7 h) (Xq 7 a))
  rw [div_div_eq_mul_div,← mul_div_mul_comm,← mul_div_mul_comm,div_mul_eq_mul_div,div_div,div_eq_div_iff y A];ring
 calc (256:J)^k*256/(2*(2*(k:J)+1)*↑((2*k).choose k))^7*(d*(((k:J)^2-b^2)^4/(k:J)^8)) / (e*(((2*(k:J)+1)^2-4*b^2)/(2*(k:J)+1)^2))
   =((256:J)^k*256/(2*(2*(k:J)+1)*↑((2*k).choose k))^7*(((k:J)^2-b^2)^4/(k:J)^8) / (((2*(k:J)+1)^2-4*b^2)/(2*(k:J)+1)^2))*(d/e):=by simp only [Xy,mul_inv];ring
  _=((2*((k:J)^2-b^2)^4 / ((k:J)*(2*(k:J)+1)^5*((2*(k:J)+1)^2-4*b^2)))*((256:J)^k/((k:J)^7*↑((2*k).choose k)^7)))*(d/e):=by rw [m]
  _=2*((k:J)^2-b^2)^4 / ((k:J)*(2*(k:J)+1)^5*((2*(k:J)+1)^2-4*b^2))*((256:J)^k/((k:J)^7*↑((2*k).choose k)^7)*d/e):=by simp only [Xy,mul_inv];ring
lemma SG (x b:J) (i:x≠0) (e:2*x+1≠0) (d:x-1-b≠0)
  (a:x-b≠0) (f:2*x+1+2*b≠0) (g:(2*x+1)^2-4*b^2≠0) :
  -(x+b)^4*(2*x-1-2*b)/((x-1-b)^4*(2*x+1+2*b))*((21*x^3-22*x^2+8*x-1)-(b+1)^2*(6*x-2)+(b+1)^4/x)+
  ((21*x^3-22*x^2+8*x-1)-b^2*(6*x-2)+b^4/x)=
  (2*(x^2-b^2)^4/(x*(2*x+1)^5*((2*x+1)^2-4*b^2)))*(1024*(x+1-1/2)^5*(x+1-1/2-b)*(2*b+1)/(2*(x+1)-2-2*b)^4) -
  (1024*(x-1/2)^5*(x-1/2-b)*(2*b+1)/(2*x-2-2*b)^4):=by
 have j:2*(x+1)-2-2*b≠0:=fun h=>a (by linear_combination h/2);have k:2*x-2-2*b≠0:=fun h=>d (by linear_combination h/2);set l:=x-1-b;set m:=2*x+1+2*b;set n:=2*x+1;set p:=(2*x+1)^2-4*b^2;set q:=2*(x+1)-2-2*b;set r:=2*x-2-2*b;field_simp [i,e,d,f,g,j,k];dsimp only [l,m,n,p,q,r];ring
lemma ut {k:ℕ} (q:1<=k) {b:J}
  (g:∀ j∈Icc 1 (k-1),(j:J)^2-b^2≠0)
  (a:∀ j∈range (k+1),(2*(j:J)+1)^2-4*b^2≠0)
  (r:b≠0) (s:b+1≠0) (m:(k:J)-1-b≠0)
  (e:(k:J)-b≠0)
  (n:2*(k:J)-1-2*b≠0) (h:2*(k:J)+1+2*b≠0) :
  (b+1)^4*M6 k (b+1)+b^4*M6 k b=G6 (k+1) b-G6 k b:=by
 have f:∀ j∈range k,(2*(j:J)+1)^2-4*b^2≠0:=
  fun j x=>a j (by rw [Zz] at x ⊢;omega)
 have d:=a k (Zz.mpr (by omega));unfold M6 G6;rw [← mul_assoc ((b+1)^4),Mk q g f r s m n h];rw [Rh q d];unfold qU;have t:(k:J)≠0:=ZL (by omega);have p:2*(k:J)+1≠0:=by intro v;have:=ZP Complex.re v;simp at this;linarith [cast_nonneg (α:=D) k]
 have i:((k+1:ℕ):J)=(k:J)+1:=by push_cast;ring
 rw [i];have l:=SG (k:J) b t p m e h d;linear_combination l*(b^4*qz k b)
lemma RD {k:ℕ} (M:1<=k) {b:J}
   (hb:∀ j∈Icc 1 (k-1),(j:J)^2-b^2≠0)
   (p:∀ j∈Icc 1 (k-1),(j:J)^2-(b+1)^2≠0)
   (q:b≠0) (A:b+1≠0) (f:(k:J)-1-b≠0) (a:(k:J)+b≠0) :
   (∑ j∈Icc 1 (k-1),2*(b+1)^2/((j:J)*((j:J)^2-(b+1)^2))) -
   (∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2)))=-(1/b+1/(b+1))+(1/((k:J)+b)-1/((k:J)-1-b)):=by
 induction k,M using Nat.le_induction with
 | base=>
   simp only [Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),sum_empty,sub_self,cast_one] at f a ⊢;field_simp [q,A,f,a];ring
 | succ m hm ih=>
   have s:m+1-1=m:=(by omega);have g:m-1+1=m:=by omega
   rw [s]
   have t:∀ j∈Icc 1 (m-1),(j:J)^2-b^2≠0:=
    fun j x=>hb j (by rw [Zy] at x ⊢;omega)
   have i:∀ j∈Icc 1 (m-1),(j:J)^2-(b+1)^2≠0:=
    fun j x=>p j (by rw [Zy] at x ⊢;omega)
   have r:=hb m (by rw [Zy];omega)
   have v:=p m (by rw [Zy];omega)
   have F:(m:J)≠0:=ZL (by omega)
   have d:(m:J)-1-b≠0:=by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simpa using neg_ne_zero.mpr q
    · have h:=hb (m-1) (by rw [Zy];omega);rw [cast_sub (by omega),cast_one] at h;exact fun y=>h (by linear_combination ((m:J)-1+b)*y)
   have e:(m:J)+b≠0:=fun y=>r (by linear_combination ((m:J)-b)*y);rw [← g,sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),g];have G:=ih t i d e;have l:((m+1:ℕ):J)=(m:J)+1:=by push_cast;ring
   rw [l] at f a ⊢;have n :2*(b+1)^2/((m:J)*((m:J)^2-(b+1)^2)) - 2*b^2/((m:J)*((m:J)^2-b^2))=(1/((m:J)+1+b)-1/((m:J)+1-1-b)) - (1/((m:J)+b)-1/((m:J)-1-b)):=by field_simp [F,r,v,d,e,f,a];ring
   linear_combination G+n
lemma Mg {k:ℕ} (U:1<=k) {b:J}
   (hb:∀ j∈range k,((j:J)+1/2)^2-b^2≠0)
   (i:∀ j∈range k,((j:J)+1/2)^2-(b+1)^2≠0)
   (g:b+1/2≠0)
   (a:(k:J)-1/2-b≠0) (d:(k:J)+1/2+b≠0) :
   (∑ j∈range k,2*(b+1)^2/(((j:J)+1/2)*(((j:J)+1/2)^2-(b+1)^2))) -
   (∑ j∈range k,2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)))=-(2/(b+1/2))+(1/((k:J)+1/2+b)-1/((k:J)-1/2-b)):=by
 induction k,U using Nat.le_induction with
 | base=>
   simp only [range_one,sum_singleton,cast_zero,XB,cast_one]
    at a d ⊢
   have Q:=hb 0 (Zz.mpr (by omega));have r:=i 0 (Zz.mpr (by omega));simp only [cast_zero,XB] at Q r;set t:=(1/2:J)^2-b^2;set v:=(1/2:J)^2-(b+1)^2;set x:=b+1/2;set y:=(1:J)+1/2+b;set A:=(1:J)-1/2-b;field_simp [Q,r,g,d,a];dsimp only [t,v,x,y,A];ring
 | succ m hm ih=>
   have F:∀ j∈range m,((j:J)+1/2)^2-b^2≠0:=
    fun j N=>hb j (by rw [Zz] at N ⊢;omega)
   have n:∀ j∈range m,((j:J)+1/2)^2-(b+1)^2≠0:=
    fun j N=>i j (by rw [Zz] at N ⊢;omega)
   have s:=hb m (Zz.mpr (by omega));have G:=i m (Zz.mpr (by omega));have M:(m:J)+1/2≠0:=by intro l;have:=ZP Complex.re l;simp at this;linarith [cast_nonneg (α:=D) m]
   have e:(m:J)-1/2-b≠0:=by have h:=hb (m-1) (Zz.mpr (by omega));rw [cast_sub (by omega),cast_one] at h;exact fun l=>h (by linear_combination ((m:J)-1/2+b)*l)
   have f:(m:J)+1/2+b≠0:=
    fun l=>s (by linear_combination ((m:J)+1/2-b)*l)
   rw [sum_range_succ,sum_range_succ];have R:=ih F n e f;have p:((m+1:ℕ):J)=(m:J)+1:=by push_cast;ring
   rw [p] at a d ⊢;have q :2*(b+1)^2/(((m:J)+1/2)*(((m:J)+1/2)^2-(b+1)^2)) - 2*b^2/(((m:J)+1/2)*(((m:J)+1/2)^2-b^2))=(1/((m:J)+1+1/2+b)-1/((m:J)+1-1/2-b)) - (1/((m:J)+1/2+b)-1/((m:J)-1/2-b)):=by set t:=(m:J)+1/2;set v:=((m:J)+1/2)^2-b^2;set x:=((m:J)+1/2)^2-(b+1)^2;set y:=(m:J)+1+1/2+b;set A:=(m:J)+1-1/2-b;set W:=(m:J)+1/2+b;set Y:=(m:J)-1/2-b;field_simp [M,s,G,e,f,a,d];dsimp only [t,v,x,y,A,W,Y];ring
   linear_combination R+q
lemma Ml {k:ℕ} (s:1<=k) {b:J}
  (d:∀ n:ℕ,((n:J)+1)^2-b^2≠0)
  (m:∀ n:ℕ,((n:J)+1)^2-(b+1)^2≠0)
  (a:∀ n:ℕ,((n:J)+1/2)^2-b^2≠0)
  (f:∀ n:ℕ,((n:J)+1/2)^2-(b+1)^2≠0)
  (t:b≠0) (y:b+1≠0) (e:b+1/2≠0) :
  qw k (b+1)-qw k b=4*(1/((k:J)+b)-1/((k:J)-1-b))+(1/((k:J)-1/2-b)-1/((k:J)+1/2+b)):=by
 have v:∀ j∈Icc 1 (k-1),(j:J)^2-b^2≠0:=by intro j x;rw [Zy] at x;have h:=d (j-1);rw [cast_sub x.1,cast_one,sub_add_cancel] at h;exact h
 have p:∀ j∈Icc 1 (k-1),(j:J)^2-(b+1)^2≠0:=by intro j x;rw [Zy] at x;have h:=m (j-1);rw [cast_sub x.1,cast_one,sub_add_cancel] at h;exact h
 have q:(k:J)-1-b≠0:=by
  rcases eq_or_lt_of_le s with rfl | hlt
  · simpa using neg_ne_zero.mpr t
  · have h:=d (k-2);rw [cast_sub (by omega),show (2:ℕ)=(1:ℕ)+1 by rfl] at h;push_cast at h;exact fun l=>h (by linear_combination ((k:J)-1+b)*l)
 have r:(k:J)+b≠0:=by have h:=d (k-1);rw [cast_sub s,cast_one,sub_add_cancel] at h;exact fun l=>h (by linear_combination ((k:J)-b)*l)
 have g:(k:J)-1/2-b≠0:=by have h:=a (k-1);rw [cast_sub s,cast_one] at h;exact fun l=>h (by linear_combination ((k:J)-1/2+b)*l)
 have i:(k:J)+1/2+b≠0:=by have h:=a k;exact fun l=>h (by linear_combination ((k:J)+1/2-b)*l)
 have A:=Ga t y d m;have F:=zp e a f;have G:=RD s v p t y q r
 have M:=Mg s (fun j _=>a j) (fun j _=>f j)
  e g i
 unfold qw;linear_combination -4*A+4*G+F-M
lemma SV {k:ℕ} (g:1<=k) (b:J) :qw (k+1) b-qw k b=-14*(1/(2*(k:J)+1)+1/(2*(k:J)+2)-1/((k:J)+1)) - 7/((k:J)+1)+7/(k:J)+4*(2*b^2/((k:J)*((k:J)^2-b^2))) - 2*b^2/(((k:J)+1/2)*(((k:J)+1/2)^2-b^2)):=by
 have e:H (k+1) 1=H k 1+1/((k:D)+1):=by unfold H;rw [sum_Icc_succ_top (by omega)];push_cast;simp
 have f:H (2*(k+1)) 1=H (2*k) 1+1/(2*(k:D)+1)+1/(2*(k:D)+2):=by unfold H;rw [show 2*(k+1)=(2*k+1)+1 by omega,sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)];push_cast;simp;ring
 have d:k+1-1=k:=by omega
 have a:k-1+1=k:=by omega
 unfold qw;rw [e,f,d,← a,sum_Icc_succ_top (by omega),a,sum_range_succ];push_cast;ring
lemma RE (x b:J) (h:x≠0) (e:x-1-b≠0)
  (f:x+b≠0) (g:2*x+1+2*b≠0)
  (a:x-1/2-b≠0) (d:x+1/2+b≠0) :
  -(x+b)^4*(2*x-1-2*b)/((x-1-b)^4*(2*x+1+2*b))*(((21*x^3-22*x^2+8*x-1)-(b+1)^2*(6*x-2)+(b+1)^4/x)*(4*(1/(x+b)-1/(x-1-b))+(1/(x-1/2-b)-1/(x+1/2+b)))+(63*x^2-44*x+8-6*(b+1)^2-(b+1)^4/x^2))+
  (63*x^2-44*x+8-6*b^2-b^4/x^2)=
  (2*(x+b)^4*(2*b+1)/(x*(2*x+1+2*b)))*((3*x-b)/(x*(x+b))-2/(2*x+1+2*b)) -
  (2*x-1)^4*(2*b+1)*(10*(2*x-1-2*b)*(x-1-b)+2*(2*x-1)*(x-1-b)-4*(2*x-1)*(2*x-1-2*b))/(x-1-b)^5:=by
 set u:=x+b;set v:=x-1-b;set w:=2*x+1+2*b;set s:=x-1/2-b;set t:=x+1/2+b;field_simp [h,e,f,g,a,d];dsimp only [u,v,w,s,t];ring
lemma uU {k:ℕ} (i:1<=k) {b:J}
  (f:∀ n:ℕ,((n:J)+1)^2-b^2≠0)
  (vb:∀ n:ℕ,((n:J)+1)^2-(b+1)^2≠0)
  (e:∀ n:ℕ,((n:J)+1/2)^2-b^2≠0)
  (v3:∀ n:ℕ,((n:J)+1/2)^2-(b+1)^2≠0)
  (W:b≠0) (v4:b+1≠0) (v2:b+1/2≠0) :
  (b+1)^4*qt k (b+1)+b^4*qt k b=K2 (k+1) b-K2 k b:=by
 have r:∀ j∈Icc 1 (k-1),(j:J)^2-b^2≠0:=by intro j hj;rw [Zy] at hj;have h:=f (j-1);rw [cast_sub hj.1,cast_one,sub_add_cancel] at h;exact h
 have l:∀ j∈range (k+1),(2*(j:J)+1)^2-4*b^2≠0:=by intro j _;have h:=e j;exact fun a=>h (by linear_combination a/4)
 have y:∀ j∈range k,(2*(j:J)+1)^2-4*b^2≠0:=
  fun j hj=>l j (by rw [Zz] at hj ⊢;omega)
 have s:=l k (Zz.mpr (by omega))
 have d:(k:J)-1-b≠0:=by
  rcases eq_or_lt_of_le i with rfl | hlt
  · simpa using neg_ne_zero.mpr W
  · have h:=f (k-2);rw [cast_sub (by omega)] at h;push_cast at h;exact fun a=>h (by linear_combination ((k:J)-1+b)*a)
 have m:(k:J)-b≠0:=by have h:=f (k-1);rw [cast_sub i,cast_one,sub_add_cancel] at h;exact fun a=>h (by linear_combination ((k:J)+b)*a)
 have q:(k:J)+b≠0:=by have h:=f (k-1);rw [cast_sub i,cast_one,sub_add_cancel] at h;exact fun a=>h (by linear_combination ((k:J)-b)*a)
 have v5:(k:J)^2-b^2≠0:=by have h:=f (k-1);rw [cast_sub i,cast_one,sub_add_cancel] at h;exact h
 have A:2*(k:J)-1-2*b≠0:=by have h:=e (k-1);rw [cast_sub i,cast_one] at h;exact fun a=>h (by linear_combination ((k:J)-1/2+b)*(a/2))
 have g:2*(k:J)+1+2*b≠0:=by have h:=e k;exact fun a=>h (by linear_combination ((k:J)+1/2-b)*(a/2))
 have p:(k:J)-1/2-b≠0:=fun a=>A (by linear_combination 2*a);have F:(k:J)+1/2+b≠0:=fun a=>g (by linear_combination 2*a);have t:(k:J)+1/2-b≠0:=by have h:=e k;exact fun a=>h (by linear_combination ((k:J)+1/2+b)*a)
 have Y:=ut i r l W v4 d m A g;have vc:=Ml i f vb e v3 W v4 v2;have vd:=SV i b;have G:qw k (b+1)=qw k b+(4*(1/((k:J)+b)-1/((k:J)-1-b))+(1/((k:J)-1/2-b)-1/((k:J)+1/2+b))):=by linear_combination vc
 have M:qw (k+1) b=qw k b+(-14*(1/(2*(k:J)+1)+1/(2*(k:J)+2)-1/((k:J)+1)) - 7/((k:J)+1)+7/(k:J)+4*(2*b^2/((k:J)*((k:J)^2-b^2))) - 2*b^2/(((k:J)+1/2)*(((k:J)+1/2)^2-b^2))):=by linear_combination vd
 unfold qt K2;rw [G,M];have v :(b+1)^4*qz k (b+1)*qU k (b+1)*qw k b+b^4*qz k b*qU k b*qw k b=G6 (k+1) b*qw k b-G6 k b*qw k b:=by unfold M6 at Y;linear_combination Y*qw k b
 suffices hrem :(b+1)^4*qz k (b+1)*(qU k (b+1)*(4*(1/((k:J)+b)-1/((k:J)-1-b))+(1/((k:J)-1/2-b)-1/((k:J)+1/2+b)))+qR k (b+1))+b^4*qz k b*qR k b=G6 (k+1) b*((-14*(1/(2*(k:J)+1)+1/(2*(k:J)+2)-1/((k:J)+1)) - 7/((k:J)+1)+7/(k:J)+4*(2*b^2/((k:J)*((k:J)^2-b^2))) - 2*b^2/(((k:J)+1/2)*(((k:J)+1/2)^2-b^2)))+5/(((k+1:ℕ):J)-1/2)+1/(((k+1:ℕ):J)-1/2-b) - 8/(2*((k+1:ℕ):J)-2-2*b)) - G6 k b*(5/((k:J)-1/2)+1/((k:J)-1/2-b) - 8/(2*(k:J)-2-2*b)) by
  linear_combination v+hrem
 unfold G6;rw [Mk i r y W v4 d A g,Rh i s];unfold qU qR;have v6:(k:J)≠0:=ZL (by omega);have vl:(k:J)+1≠0:=by intro a;have:=ZP Complex.re a;simp at this;linarith [cast_nonneg (α:=D) k]
 have v7:2*(k:J)+1≠0:=by intro a;have:=ZP Complex.re a;simp at this;linarith [cast_nonneg (α:=D) k]
 have vk:2*(k:J)+2≠0:=by intro a;have:=ZP Complex.re a;simp at this;linarith [cast_nonneg (α:=D) k]
 have ve:(k:J)-1/2≠0:=by
  intro a;have:=ZP Complex.re a;simp at this
  have:(1:D)<=(k:D):=by exact_mod_cast i
  linarith
 have vf:(k:J)+1/2≠0:=by intro a;have:=ZP Complex.re a;simp at this;linarith [cast_nonneg (α:=D) k]
 have v8:((k:J)+1/2)^2-b^2≠0:=e k;have v0:2*(k:J)-2-2*b≠0:=fun a=>d (by linear_combination a/2);have v1:2*(k:J)-2*b≠0:=fun a=>m (by linear_combination a/2);have vg:((k+1:ℕ):J)=(k:J)+1:=by push_cast;ring
 rw [vg];have vh:(k:J)+1-1/2=(k:J)+1/2:=by ring
 have vi:2*((k:J)+1)-2-2*b=2*(k:J)-2*b:=by ring
 rw [vh,vi];set x:J:=(k:J);have h1:(2*(x^2-b^2)^4/(x*(2*x+1)^5*((2*x+1)^2-4*b^2)))*(1024*(x+1/2)^5*(x+1/2-b)*(2*b+1)/(2*x-2*b)^4)=2*(x+b)^4*(2*b+1)/(x*(2*x+1+2*b)):=by set N:=2*x+1;set Q:=(2*x+1)^2-4*b^2;set d3:=2*x-2*b;set d4:=2*x+1+2*b;field_simp [v6,v7,s,v1,g];dsimp only [N,Q,d3,d4];ring
 have h2:1024*(x-1/2)^5*(x-1/2-b)*(2*b+1)/(2*x-2-2*b)^4=(2*x-1)^5*(2*x-1-2*b)*(2*b+1)/(x-1-b)^4:=by set N:=2*x-2-2*b;set Q:=x-1-b;field_simp [v0,d];dsimp only [N,Q];ring
 have R :-14*(1/(2*x+1)+1/(2*x+2)-1/(x+1))-7/(x+1)+7/x+4*(2*b^2/(x*(x^2-b^2))) - 2*b^2/((x+1/2)*((x+1/2)^2-b^2))+5/(x+1/2)+1/(x+1/2-b)-8/(2*x-2*b)=(3*x-b)/(x*(x+b))-2/(2*x+1+2*b):=by set N:=2*x+1;set Q:=2*x+2;set d3:=x+1;set d4:=x^2-b^2;set d5:=x+1/2;set d6:=(x+1/2)^2-b^2;set d7:=x+1/2-b;set d8:=2*x-2*b;set d9:=x+b;set vm:=2*x+1+2*b;field_simp [v6,vl,v7,vk,v5,vf,v8,t,v1,q,g];dsimp only [N,Q,d3,d4,d5,d6,d7,d8,d9,vm];ring
 have U :((2*x-1)^5*(2*x-1-2*b)*(2*b+1)/(x-1-b)^4)*(5/(x-1/2)+1/(x-1/2-b)-8/(2*x-2-2*b))=(2*x-1)^4*(2*b+1)*(10*(2*x-1-2*b)*(x-1-b)+2*(2*x-1)*(x-1-b)-4*(2*x-1)*(2*x-1-2*b))/(x-1-b)^5:=by set N:=x-1-b;set Q:=x-1/2;set d3:=x-1/2-b;set d4:=2*x-2-2*b;field_simp [d,ve,p,v0];dsimp only [N,Q,d3,d4];ring
 rw [R];have vn:b^4*(2*(x^2-b^2)^4/(x*(2*x+1)^5*((2*x+1)^2-4*b^2))*qz k b)*(1024*(x+1/2)^5*(x+1/2-b)*(2*b+1)/(2*x-2*b)^4)=(2*(x+b)^4*(2*b+1)/(x*(2*x+1+2*b)))*(b^4*qz k b):=by linear_combination h1*(b^4*qz k b)
 rw [vn,h2];linear_combination (RE x b v6 d q g p F)*(b^4*qz k b)+U*(b^4*qz k b)
lemma S9 {b:J} (d:b≠0) (a:1-4*b^2≠0):G6 1 b=2:=by
 unfold G6 qz;simp only [cast_one,pow_one,Nat.mul_one,Nat.choose_succ_self_right,Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,range_one,prod_singleton,cast_zero,XA,XB,one_pow,div_one];norm_num [choose]
 grind
lemma RF {b:J}
  (j:∀ n:ℕ,((n:J)+1)^2-b^2≠0)
  (l:∀ n:ℕ,((n:J)+1)^2-(b+1)^2≠0)
  (a:∀ n:ℕ,((n:J)+1/2)^2-b^2≠0)
  (f:∀ n:ℕ,((n:J)+1/2)^2-(b+1)^2≠0)
  (q:b≠0) (r:b+1≠0) (e:b+1/2≠0) :
  2*(K2 1 (b+1)-K2 1 b)=32/(b+1)-4/(b+3/2)-4/(b+1/2):=by
 have s:=a 0;have t:=f 0;simp only [cast_zero,XB] at s t;have g:1-4*b^2≠0:=fun d=>s (by linear_combination d/4);have i:1-4*(b+1)^2≠0:=fun d=>t (by linear_combination d/4);have v:=S9 q g;have x:=S9 r i;have y:=Ml (k:=1) le_rfl j l a f q r e;unfold K2;rw [v,x];simp only [cast_one] at y ⊢;have A:(1:J)-1/2-b≠0:=fun d=>s (by linear_combination (1/2+b)*d);have F:(1:J)-1/2-(b+1)≠0:=fun d=>e (by linear_combination -d);have m:(1:J)+1/2+b≠0:=by have h:=a 1;push_cast at h;exact fun d=>h (by linear_combination (3/2-b)*d)
 have G:b+3/2≠0:=fun d=>m (by linear_combination d);have p :2*(2*(qw 1 (b+1)+5/((1:J)-1/2)+1/((1:J)-1/2-(b+1)) - 8/(2*(1:J)-2-2*(b+1))) - 2*(qw 1 b+5/((1:J)-1/2)+1/((1:J)-1/2-b) - 8/(2*(1:J)-2-2*b)))=4*(qw 1 (b+1)-qw 1 b)+4*(1/((1:J)-1/2-(b+1))-1/((1:J)-1/2-b) - 8/(2*(1:J)-2-2*(b+1))+8/(2*(1:J)-2-2*b)):=by ring
 rw [p,y]
 grind
end MasterII_Algebra
end OMA.S_mo_487665
open Complex Real Filter Topology
namespace OMA.S_mo_487665
section PeriodicExt
noncomputable def qV (F:J->J) (z:J):J:=
 F (z-2*((round (z.re/2):ℤ):J))
lemma yC (F:J->J) (z:J) :qV F (z+2)=qV F z:=by
 unfold qV;have a:(z+2).re/2=z.re/2+1:=by simp;ring
 rw [a,show (1:D)=((1:ℤ):D) by norm_num,round_add_intCast];congr 1;push_cast;ring
lemma qr {F:J->J}
   (f:∀ z:J,-11/10 < z.re->z.re < -9/10->F (z+2)=F z)
   {z:J} (g : |z.re| < 11/10) :
   qV F z=F z:=by
 unfold qV;set m:ℤ:=round (z.re/2);have d : |z.re/2-(m:D)| <=1/2:=abs_sub_round (z.re/2)
 have a : |(z.re)-2*(m:D)| <=1:=by
   have:=abs_sub_round (z.re/2)
   rw [show z.re-2*(m:D)=2*(z.re/2-(m:D)) by ring,Xk,Xi (by norm_num:(0:D) < 2)];linarith
 have n:-1<=m∧m<=1:=by
   have k : |z.re| < 11/10:=g;rw [abs_lt] at k;rw [abs_le] at a;have l:(-21/10:D) < 2*(m:D):=by linarith
   have p:2*(m:D) < (21/10:D):=(by linarith);constructor
   · by_contra hlt;push Not at hlt
     have:(m:D)<=-2:=by exact_mod_cast (show m<=-2 by omega)
     linarith
   · by_contra hlt;push Not at hlt
     have:(2:D)<=(m:D):=by exact_mod_cast (show 2<=m by omega)
     linarith
 have h:m=-1∨m=0∨m=1:=by omega
 rcases h with hm | hm | hm
 · rw [abs_lt] at g;rw [abs_le] at a;have k:-11/10 < z.re:=by linarith [g.1]
   have l:z.re < -9/10:=by
     have:z.re/2-(m:D)<=1/2:=(abs_le.mp d).2
     rw [hm] at this;push_cast at this;linarith
   have i:z-2*(m:J)=z+2:=by rw [hm];push_cast;ring
   rw [i];exact f z k l
 · rw [hm];simp
 · rw [abs_lt] at g;rw [abs_le] at a
   have k:9/10 < z.re:=by
     have:-(1/2:D)<=z.re/2-(m:D):=(abs_le.mp d).1
     rw [hm] at this;push_cast at this;linarith
   have l:z.re < 11/10:=g.2;have j:(z-2*(m:J)).re=z.re-2:=by rw [hm];simp
   have e:=f (z-2*(m:J)) (by rw [j];linarith) (by rw [j];linarith)
   have i:z-2*(m:J)+2=z:=by rw [hm];push_cast;ring
   rw [i] at e;exact e.symm
lemma Kh (F:J->J) (k:ℤ) (w:J) :qV F (w+2*(k:J))=qV F w:=by
 induction k using Int.induction_on generalizing w with
 | zero=>simp
 | succ n ih=>
   have a:w+2*(((n:ℤ)+1:ℤ):J)=(w+2*((n:ℤ):J))+2:=by push_cast;ring
   rw [a,yC,ih]
 | pred n ih=>
   have d:=yC F (w+2*(((-(n:ℤ)-1:ℤ):J)));have a:w+2*(((-(n:ℤ)-1:ℤ):J))+2=w+2*(((-(n:ℤ):ℤ):J)):=by push_cast;ring
   rw [a] at d;rw [← d,ih]
lemma yQ {F:J->J}
  (g:DifferentiableOn J F {z:J | |z.re| < 11/10})
  (j:∀ z:J,-11/10 < z.re->z.re < -9/10->F (z+2)=F z) :
  Differentiable J (qV F):=by
 intro z;set m:ℤ:=round (z.re/2)
 have l : |z.re-2*(m:D)| <=1:=by
  have:=abs_sub_round (z.re/2)
  rw [show z.re-2*(m:D)=2*(z.re/2-(m:D)) by ring,Xk,Xi (by norm_num:(0:D) < 2)];linarith
 have hev:(fun w=>qV F w)=ᶠ[nhds z] (fun w=>F (w-2*(m:J))):=by
  filter_upwards [ball_mem_nhds z (by norm_num:(0:D) < 1/20)] with w n
  rw [mem_ball,dist_eq_norm] at n;have k : |(w-z).re| < 1/20:=(Z0 (w-z)).trans_lt n
  have a : |(w-2*(m:J)).re| < 11/10:=by
   have p:(w-2*(m:J)).re=(w-z).re+(z.re-2*(m:D)):=(by simp);rw [p]
   calc |(w-z).re+(z.re-2*(m:D))|
     <= |(w-z).re| + |z.re-2*(m:D)|:=abs_add_le _ _
    _ < 1/20+1:=by linarith
    _ < 11/10:=by norm_num
  have e:qV F w=qV F (w-2*(m:J)):=by
   have:=Kh F m (w-2*(m:J))
   rw [sub_add_cancel] at this;exact this
  rw [e,qr j a]
 have h:IsOpen {w:J | |w.re| < 11/10}:=
  isOpen_lt (continuous_abs.comp E) ZD
 have f:z-2*(m:J)∈{w:J | |w.re| < 11/10}:=by simp only [ZH,Zg,Zi,Complex.re_ofNat,Complex.im_ofNat,Complex.intCast_re,Complex.intCast_im,XA,XD];linarith
 have d:DifferentiableAt J F (z-2*(m:J)):=
  g.differentiableAt (h.mem_nhds f)
 have i:DifferentiableAt J (fun w:J=>F (w-2*(m:J))) z:=
  d.comp z ((differentiableAt_id).sub (differentiableAt_const _))
 exact i.congr_of_eventuallyEq hev
lemma u5 {F:J->J}
  (e:∀ z:J,-11/10 < z.re->z.re < -9/10->F (z+2)=F z)
  (f:∀ z:J,|z.re| < 11/10->F (-z)=F z) (z:J) :
  qV F (-z)=qV F z:=by
 set m:ℤ:=round (z.re/2);set w:J:=z-2*(m:J)
 have a : |w.re| < 11/10:=by
  have g:w.re=2*(z.re/2-(m:D)):=by simp [w];ring
  rw [g,Xk,Xi (by norm_num:(0:D) < 2)];linarith [abs_sub_round (z.re/2)]
 have d : |(-w).re| < 11/10:=by simpa using a
 have g:qV F z=F w:=by
  have:=Kh F m w
  rw [show w+2*(m:J)=z by simp [w]] at this;rw [this,qr e a]
 have h:qV F (-z)=F (-w):=by
  have:=Kh F (-m) (-w)
  rw [show -w+2*((-m:ℤ):J)=-z by simp [w];ring] at this
  rw [this,qr e d]
 rw [g,h,f w a]
end PeriodicExt
section SincosHalf
noncomputable def q8 (b:J):J:=
 if b=1/2∨b=-(1/2) then (π:J)/4 else Complex.cos (π*b)/(1-4*b^2)
lemma zr (b:J):q8 (-b)=q8 b:=by
 unfold q8
 have a:(-b=1/2∨-b=-(1/2))↔(b=1/2∨b=-(1/2)):=by
   constructor <;> rintro (h | h)
   · right;linear_combination -h
   · left;linear_combination -h
   · right;linear_combination -h
   · left;linear_combination -h
 by_cases h:b=1/2∨b=-(1/2)
 · rw [if_pos (a.mpr h),if_pos h]
 · rw [if_neg (mt a.mp h),if_neg h];rw [show (π:J)*-b=-((π:J)*b) by ring,Complex.cos_neg,neg_sq]
lemma uB {b:J} (d:b≠1/2) (e:b≠-(1/2)) :q8 b*(1-4*b^2)=Complex.cos (π*b):=by
 unfold q8;rw [if_neg (not_or.mpr ⟨d,e⟩)]
 have f:1-4*b^2≠0:=by
  intro g;have a:(1-2*b)*(1+2*b)=0:=by linear_combination g
  rcases mul_eq_zero.mp a with ha | hb
  · exact d (by linear_combination -ha/2)
  · exact e (by linear_combination hb/2)
 exact Xx _ f
lemma GC:q8 0=1:=by unfold q8;rw [if_neg (by norm_num)];simp
lemma Mm:q8 1=1/3:=by unfold q8;rw [if_neg (by norm_num)];simp [Complex.cos_pi];norm_num
lemma Mh :Tendsto q8 (nhdsWithin (1/2:J) {(1/2:J)}ᶜ) (nhds ((π:J)/4)):=by
 have i:HasDerivAt (fun z:J=>Complex.cos (π*z)) (-(π:J)) (1/2:J):=by
  have m:HasDerivAt (fun z:J=>(π:J)*z) (π:J) (1/2:J):=(by simpa using (ZE (1/2:J)).const_mul (π:J));have n:=Complex.hasDerivAt_cos ((π:J)*(1/2:J));have e:=n.comp (1/2:J) m;have d:-Complex.sin ((π:J)*(1/2:J))*(π:J)=-(π:J):=by rw [show (π:J)*(1/2:J)=(π:J)/2 by ring,Complex.sin_pi_div_two];ring
  rw [d] at e;exact e.congr_of_eventuallyEq (Eventually.of_forall fun _=>rfl)
 have j:=hasDerivAt_iff_tendsto_slope.mp i;have a:Complex.cos ((π:J)*(1/2:J))=0:=by rw [show (π:J)*(1/2:J)=(π:J)/2 by ring,Complex.cos_pi_div_two]
 have p:Tendsto (fun z:J=>(-1:J)/(4*(z+1/2)))
   (nhdsWithin (1/2:J) {(1/2:J)}ᶜ) (nhds (-(1/4:J))):=by
  have q:ContinuousAt (fun z:J=>(-1:J)/(4*(z+1/2))) (1/2:J):=by
   refine continuousAt_const.div (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) ?_
   norm_num
  have d:(-1:J)/(4*((1/2:J)+1/2))=-(1/4:J):=(by norm_num);rw [← d];exact q.tendsto.mono_left ZJ
 have f:=j.mul p;rw [show -(π:J)*-(1/4:J)=(π:J)/4 by ring] at f
 refine f.congr' ?_
 have g:({-(1/2:J)}ᶜ:Set J)∈nhds (1/2:J):=
  isOpen_compl_singleton.mem_nhds (by norm_num)
 filter_upwards [ZI,ZJ g] with z s t
 have k:z≠1/2:=s;have l:z≠-(1/2):=t;unfold q8;rw [if_neg (not_or.mpr ⟨k,l⟩),slope_def_field,a,XD];have r:z-1/2≠0:=sub_ne_zero.mpr k;have hb:z+1/2≠0:=fun h=>l (by linear_combination h)
 have q:1-4*z^2≠0:=fun h=>
  Xp r hb (by linear_combination -h/4)
 rw [← mul_div_mul_comm,div_eq_div_iff (Xp r (Xp (by norm_num) hb)) q];ring
lemma qO :DifferentiableOn J q8 {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have e:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD
 have d:DifferentiableOn J q8 (S \ {1/2,-(1/2)}):=by
  have r:Set.EqOn q8 (fun b=>Complex.cos (π*b)/(1-4*b^2))
     (S \ {1/2,-(1/2)}):=by
    intro b hb;have m:b≠1/2:=fun h=>hb.2 (by simp [h]);have n:b≠-(1/2):=fun h=>hb.2 (by simp [h]);unfold q8;rw [if_neg (not_or.mpr ⟨m,n⟩)]
  refine DifferentiableOn.congr ?_ r
  refine (Complex.differentiable_cos.comp ((ZC _).mul differentiable_id)).differentiableOn.div
    ((ZA 1).sub ((ZA 4).mul (ZB.pow 2))) ?_
  intro b hb l;have p:(1-2*b)*(1+2*b)=0:=by linear_combination l
  rcases mul_eq_zero.mp p with ha | hbn
  · exact hb.2 (by left;linear_combination -ha/2)
  · exact hb.2 (by right;exact show b=-(1/2) by linear_combination hbn/2)
 have a:ContinuousAt q8 (1/2:J):=by
  refine continuousWithinAt_compl_self.mp ?_
  rw [ContinuousWithinAt,show q8 (1/2:J)=(π:J)/4 by simp [q8]];exact Mh
 have f:ContinuousAt q8 (-(1/2:J)):=by
  have m:ContinuousAt q8 (-(-(1/2:J))):=by simpa using a
  have n:ContinuousAt (fun b:J=>q8 (-b)) (-(1/2:J)):=
    m.comp continuous_neg.continuousAt
  exact n.congr (Eventually.of_forall fun b=>zr b)
 have g:IsOpen (S \ {-(1/2:J)}):=e.sdiff isClosed_singleton;have i:(1/2:J)∈S \ {-(1/2:J)}:=by refine ⟨?_,by norm_num⟩;simp only [S,ZH,Zs,Zk];norm_num
 have j:DifferentiableOn J q8 (S \ {-(1/2:J)}):=by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (g.mem_nhds i)];refine ⟨?_,a⟩
  refine d.mono fun z l=>?_
  refine ⟨l.1.1,?_⟩;intro q;rcases q with rfl | rfl
  · exact l.2 rfl
  · exact l.1.2 rfl
 have k:(-(1/2:J))∈S:=by simp only [S,ZH,Complex.neg_re,Zs,Zk];norm_num
 rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (e.mem_nhds k)];exact ⟨j,f⟩
end SincosHalf
section MasterII_Analytic
noncomputable def qk (k:ℕ) (b:J):J:=
 (256:J)^k/((k:J)^7*(choose (2*k) k:J)^7)*(∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2)^4) / (∏ j∈Icc 1 (k-1),(1-4*b^2/(2*(j:J)+1)^2))
lemma Ri (k:ℕ) (b:J):qk k (-b)=qk k b:=by simp [qk]
lemma KI {k:ℕ} (q:1<=k) {b:J} (i:b≠1/2) (l:b≠-(1/2)) :Complex.cos (π*b)*qz k b=q8 b*qk k b:=by
 have e:(∏ j∈range k,(1-4*b^2/(2*(j:J)+1)^2))=(1-4*b^2)*(∏ j∈Icc 1 (k-1),(1-4*b^2/(2*(j:J)+1)^2)):=by
  have m:k=(k-1)+1:=(by omega);rw [m,Finset.prod_range_succ'];simp only [cast_zero,XA,XB,one_pow,div_one];rw [mul_comm];congr 1
  refine Finset.prod_bij (fun j _=>j+1) ?_ ?_ ?_ ?_
  · intro j g;rw [Zz] at g;rw [Zy];omega
  · intro a _ b _ h;omega
  · intro j g;rw [Zy] at g;exact ⟨j-1,Zz.mpr (by omega),by omega⟩
  · intro j _;rfl
 have n:1-4*b^2≠0:=by
  intro p;have f:(1-2*b)*(1+2*b)=0:=by linear_combination p
  rcases mul_eq_zero.mp f with ha | hb
  · exact i (by linear_combination -ha/2)
  · exact l (by linear_combination hb/2)
 unfold qz qk;rw [e,← uB i l];have d:(1-4*b^2)*(1-4*b^2)⁻¹=1:=mul_inv_cancel₀ n;simp only [Xy,mul_inv];set A:J:=(256:J)^k*(((k:J)^7)⁻¹*((choose (2*k) k:J)^7)⁻¹)*(∏ j∈Icc 1 (k-1),(1-b^2*((j:J)^2)⁻¹)^4);set B:J:=(∏ j∈Icc 1 (k-1),(1-4*b^2*((2*(j:J)+1)^2)⁻¹))⁻¹
 calc q8 b*(1-4*b^2)*(A*((1-4*b^2)⁻¹*B))
    =q8 b*((1-4*b^2)*(1-4*b^2)⁻¹)*(A*B):=by ring
  _=q8 b*(A*B):=by rw [d,XE]
noncomputable def yg (k:ℕ) (b:J):J:=
 (256:J)^k/((k:J)^7*(choose (2*k) k:J)^7)*((1-b^2)^3*∏ j∈Icc 2 (k-1),(1-b^2/(j:J)^2)^4) / (∏ j∈Icc 1 (k-1),(1-4*b^2/(2*(j:J)+1)^2))
lemma uV {k:ℕ} (e:2<=k) (b:J) :qk k b=(1-b^2)*yg k b:=by
 unfold qk yg;have d:Icc 1 (k-1)=insert 1 (Icc 2 (k-1)):=by ext j;simp only [Zy,Finset.mem_insert];omega
 have a:(1:ℕ) ∉ Icc 2 (k-1):=by simp
 rw [d,prod_insert a];simp only [cast_one,one_pow,div_one];ring
noncomputable def qA (k:ℕ) (b:J):J:=
 q8 b*yg k b*(qU k b*((1-b^2)*(8*(Real.log 2:J)-14*((H (2*k) 1:J)-(H k 1:J))-7/(k:J) - 4*q0 2 b+q0 (3/2) b - ∑ j∈Icc 1 (k-1),2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2))+4*∑ j∈Icc 2 (k-1),2*b^2/((j:J)*((j:J)^2-b^2)))+0)+(1-b^2)*qR k b)
lemma zM {k:ℕ} (s:2<=k) {b:J}
  (t:b≠1/2) (v:b≠-(1/2))
  (m:∀ n:ℕ,((n:J)+1)^2-b^2≠0)
  (l:∀ n:ℕ,((n:J)+1/2)^2-b^2≠0) :
  Complex.cos (π*b)*qt k b=qA k b:=by
 unfold qt qA;rw [← mul_assoc,KI (by omega) t v,uV s b];have e:qe b=2*b^2/(1-b^2)+q0 2 b:=by have h:=K1 (a:=1) XL (by simpa using m);unfold qe;rw [h];norm_num
 have d:qf b=2*b^2/((1/2:J)*((1/2:J)^2-b^2))+q0 (3/2) b:=by
  have h:=K1 (a:=1/2) (by norm_num) (by simpa using l);unfold qf;rw [h];have q:(1/2:D)+1=3/2:=by norm_num
  rw [q];push_cast;ring
 have g:(∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2)))=2*b^2/(1-b^2)+∑ j∈Icc 2 (k-1),2*b^2/((j:J)*((j:J)^2-b^2)):=by
  have i:Icc 1 (k-1)=insert 1 (Icc 2 (k-1)):=by ext j;simp only [Zy,Finset.mem_insert];omega
  rw [i,Finset.sum_insert (by simp)];simp only [cast_one,one_pow,XF]
 have f:(∑ j∈range k,2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)))=2*b^2/((1/2:J)*((1/2:J)^2-b^2))+∑ j∈Icc 1 (k-1),2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)):=by
  have r:k=(k-1)+1:=(by omega);rw [r,Finset.sum_range_succ'];simp only [cast_zero,XB];rw [add_comm];congr 1
  refine Finset.sum_bij (fun j _=>j+1) ?_ ?_ ?_ ?_
  · intro j p;rw [Zz] at p;rw [Zy];omega
  · intro a _ b _ h;omega
  · intro j p;rw [Zy] at p;exact ⟨j-1,Zz.mpr (by omega),by omega⟩
  · intro j _;push_cast;ring
 unfold qw;rw [e,d,g,f];ring
lemma Mi (k:ℕ) (b:J) :qA k (-b)=qA k b:=by
 unfold qA yg qU qR;have a:q0 2 (-b)=q0 2 b:=by simp [q0]
 have d:q0 (3/2) (-b)=q0 (3/2) b:=by simp [q0]
 simp only [zr,a,d,neg_sq];have e:(-b)^4=b^4:=by ring
 rw [e]
noncomputable def Ki (b:J):J:=
 -2*b^4*q8 b*qk 1 b*(qU 1 b*(8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)+qR 1 b) -
 32*b^2*(b^2-1)^3*q8 b+
 8*Complex.cos (π*b)*q0 (3/2) (b/2) -
 32*b^2*q8 b -
 2*Complex.cos (π*b)*q0 (3/2) b
lemma SH (b:J):Ki (-b)=Ki b:=by
 unfold Ki qk qU qR;have d:q0 2 (-b)=q0 2 b:=by simp [q0]
 have e:q0 (3/2) (-b)=q0 (3/2) b:=by simp [q0]
 have a:q0 (3/2) (-b/2)=q0 (3/2) (b/2):=by rw [neg_div];simp [q0]
 have f:Complex.cos ((π:J)*-b)=Complex.cos ((π:J)*b):=by rw [show (π:J)*-b=-((π:J)*b) by ring,Complex.cos_neg]
 simp only [zr,d,e,a,f,neg_sq];have g:(-b)^4=b^4:=by ring
 rw [g]
lemma Rj {b:J} (F:b≠1/2) (G:b≠-(1/2))
  (s:∀ n:ℕ,((n:J)+1)^2-b^2≠0)
  (i:∀ n:ℕ,((n:J)+1/2)^2-b^2≠0)
  (f:∀ n:ℕ,((n:J)+1/2)^2-(b/2)^2≠0) :
  Complex.cos (π*b)*(-2*b^4*qt 1 b-(-8*qf (b/2)+2*qf b))=Ki b:=by
 have q:1-b^2≠0:=by simpa using s 0
 have t:1-4*b^2≠0:=by have h:=i 0;simp only [cast_zero,XB] at h;exact fun Y=>h (by linear_combination Y/4)
 have k:qe b=2*b^2/(1-b^2)+q0 2 b:=by have h:=K1 (a:=1) XL (by simpa using s);unfold qe;rw [h];norm_num
 have d:qf b=16*b^2/(1-4*b^2)+q0 (3/2) b:=by
  have h:=K1 (a:=1/2) (by norm_num) (by simpa using i);unfold qf;rw [h];have v:(1/2:D)+1=3/2:=by norm_num
  rw [v];congr 1;have l:((1/2:D):J)*(((1/2:D):J)^2-b^2)≠0:=by push_cast;exact Xp (by norm_num) (by simpa using i 0)
  rw [div_eq_div_iff l t];push_cast;ring
 have e:qf (b/2)=4*b^2/(1-b^2)+q0 (3/2) (b/2):=by
  have h:=K1 (a:=1/2) (by norm_num) (by simpa using f);unfold qf;rw [h];have v:(1/2:D)+1=3/2:=by norm_num
  rw [v];congr 1;have l:((1/2:D):J)*(((1/2:D):J)^2-(b/2)^2)≠0:=by push_cast;exact Xp (by norm_num) (by simpa using f 0)
  rw [div_eq_div_iff l q];push_cast;ring
 have M:qk 1 b=2:=by unfold qk;simp only [cast_one,pow_one,Nat.mul_one,Nat.choose_succ_self_right,Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,div_one];norm_num [choose]
 have N:qw 1 b=(8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)-8*b^2/(1-b^2):=by
  unfold qw;simp only [Nat.mul_one,cast_one,div_one,Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),sum_empty,XC,range_one,sum_singleton,cast_zero,XB];rw [k,d]
  have m:2*b^2/((1/2:J)*((1/2:J)^2-b^2))=16*b^2/(1-4*b^2):=by
   have l:(1/2:J)*((1/2:J)^2-b^2)≠0:=
    Xp (by norm_num) (by simpa using i 0)
   rw [div_eq_div_iff l t];ring
  rw [m];ring
 have j:=(uB F G).symm
 have r:Complex.cos (π*b)*qz 1 b=q8 b*qk 1 b:=
  KI le_rfl F G
 have p :q8 b*(qk 1 b*(-2*b^4*qU 1 b*(-8*b^2/(1-b^2))))+Complex.cos (π*b)*(8*(4*b^2/(1-b^2)))=-32*b^2*(b^2-1)^3*q8 b:=by
  rw [M,j];unfold qU;simp only [cast_one,one_pow,XE,div_one];apply mul_right_cancel₀ q;have Q:(8*b^2/(1-b^2))*(1-b^2)=8*b^2:=Xx _ q;have R:(4*b^2/(1-b^2))*(1-b^2)=4*b^2:=Xx _ q;have U:q8 b*(2*(-2*b^4*(21-22+8-1-b^2*(6-2)+b^4)*(-(8*b^2/(1-b^2)))))*(1-b^2)=q8 b*(2*(2*b^4*(6-4*b^2+b^4)))*((8*b^2/(1-b^2))*(1-b^2)):=by ring
  have W:q8 b*(1-4*b^2)*(8*(4*b^2/(1-b^2)))*(1-b^2)=q8 b*(1-4*b^2)*8*((4*b^2/(1-b^2))*(1-b^2)):=(by ring);have x:(-8*b^2/(1-b^2))=-(8*b^2/(1-b^2)):=by ring
  rw [x,add_mul,U,W,Q,R];ring
 have g:Complex.cos (π*b)*(2*(16*b^2/(1-4*b^2)))=32*b^2*q8 b:=by
  rw [j];have A:q8 b*(1-4*b^2)*(2*(16*b^2/(1-4*b^2)))=32*b^2*q8 b*((1-4*b^2)/(1-4*b^2)):=by ring
  rw [A,div_self t,XE]
 unfold qt Ki;rw [N,d,e]
 have y:Complex.cos (π*b)*(-2*b^4*(qz 1 b*(qU 1 b*((8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)-8*b^2/(1-b^2))+qR 1 b)))=(-2*b^4*q8 b*qk 1 b*(qU 1 b*(8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)+qR 1 b))+q8 b*(qk 1 b*(-2*b^4*qU 1 b*(-8*b^2/(1-b^2)))):=by
  calc Complex.cos (π*b)*(-2*b^4*(qz 1 b*(qU 1 b*((8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)-8*b^2/(1-b^2))+qR 1 b)))
    =(Complex.cos (π*b)*qz 1 b)*(-2*b^4*(qU 1 b*((8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)-8*b^2/(1-b^2))+qR 1 b)):=by ring
   _=(q8 b*qk 1 b)*(-2*b^4*(qU 1 b*((8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)-8*b^2/(1-b^2))+qR 1 b)):=by rw [r]
   _=_:=by ring
 linear_combination y+p-g
lemma RX:Ki 1=0:=by
 unfold Ki qk qU qR;simp only [cast_one,one_pow,XE,div_one,Nat.choose_succ_self_right,Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,sub_self,zero_pow (by norm_num:3≠0),XA,Mm,Complex.cos_pi,RW,uS,uI];have a:H 1 1=1:=by unfold H;simp
 have d:H 2 1=3/2:=by unfold H;rw [show Icc 1 2={1,2} by decide];simp;norm_num
 rw [a,d];norm_num [choose];ring
lemma MJ {k:ℕ} (n:1<=k) :(∏ j∈range k,((j:D)+1/2)^2)/(∏ j∈Icc 1 (k-1),(j:D)^2)=(k:D)^2*(choose (2*k) k:D)^2/(16:D)^k:=by
 induction k,n using Nat.le_induction with
 | base=>
   simp only [range_one,prod_singleton,cast_zero,XB,Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,div_one,cast_one,one_pow,Nat.mul_one,pow_one];norm_num [choose]
 | succ m hm ih=>
   have h:m+1-1=m:=(by omega);have a:m-1+1=m:=by omega
   rw [h,← a,Finset.prod_Icc_succ_top (by omega),a,Finset.prod_range_succ];rw [mul_div_mul_comm,ih];have f:=zR m;have d:(0:D) < (m:D):=by exact_mod_cast hm
   have i:(0:D) < (m:D)+1:=(by positivity);have e:((m:D)+1)^2*(choose (2*(m+1)) (m+1):D)^2=4*(2*(m:D)+1)^2*(choose (2*m) m:D)^2:=by have:=ZP (fun x=>x^2) f;linarith
   have g:((m+1:ℕ):D)=(m:D)+1:=by push_cast;ring
   rw [g,e,pow_succ];have l:(16:D)^m≠0:=by positivity
   field_simp [d.ne',l];ring
lemma ub {s t:D} (R:0<=s) (v5:s<=1) (ht:1<= |t|) {k:ℕ} (M:1<=k) :‖qz k ((s:J)+(t:J)*I)‖<=(1/2:D)*rexp π*rexp (π* |t|)*(1/2:D)^(k-1 - ⌈2*‖(s:J)+(t:J)*I‖⌉₊):=by
 set b:J:=(s:J)+(t:J)*I;have g:b.im=t:=by simp [b]
 have x:0 < ‖b‖:=by have:=Z1 b;rw [g] at this;linarith
 have a:(0:D) < (k:D):=by exact_mod_cast M
 have n:(0:D) < (choose (2*k) k:D):=by exact_mod_cast Nat.choose_pos (by omega)
 have p:∀ j∈range k,((j:J)+1/2)^2-b^2≠0:=fun j _ G=>by
  rcases mul_eq_zero.mp (show (((j:J)+1/2)-b)*(((j:J)+1/2)+b)=0 by linear_combination G) with ha | hb'
  · have him:=congrArg Complex.im ha;simp [g] at him;rw [him,abs_zero] at ht;linarith
  · have him:=congrArg Complex.im hb';simp [g] at him;rw [him,abs_zero] at ht;linarith
 have e:∀ j∈Icc 1 (k-1),‖1-b^2/(j:J)^2‖=‖(j:J)^2-b^2‖/(j:D)^2:=fun j i=>by
  have v7:(j:J)≠0:=ZL (by have:=(Zy.mp i).1;omega)
  rw [show 1-b^2/(j:J)^2=((j:J)^2-b^2)/(j:J)^2 by rw [sub_div,div_self (Xq 2 v7)],X7,X6,o]
 have f:∀ j∈range k,‖1-4*b^2/(2*(j:J)+1)^2‖=‖((j:J)+1/2)^2-b^2‖/((j:D)+1/2)^2:=fun j _=>by
  have U:2*(j:J)+1≠0:=fun G=>by have:=ZP Complex.re G;simp at this;linarith [cast_nonneg (α:=D) j]
  have W:(j:J)+1/2≠0:=fun G=>U (by linear_combination 2*G)
  rw [show 1-4*b^2/(2*(j:J)+1)^2=(((j:J)+1/2)^2-b^2)/((j:J)+1/2)^2 by
     rw [sub_div,div_self (Xq 2 W)];congr 1;rw [div_eq_div_iff (Xq 2 U) (Xq 2 W)];ring,
    X7,X6,show ‖(j:J)+1/2‖=(j:D)+1/2 by
     rw [show (j:J)+1/2=(((j:D)+1/2:D):J) by push_cast;ring,T,Z,Xi (by positivity)]]
 have l :(∏ j∈Icc 1 (k-1),‖(j:J)^2-b^2‖) / (∏ j∈range k,‖((j:J)+1/2)^2-b^2‖)<=1:=by
  have y:(∏ j∈range k,‖((j:J)+1/2)^2-b^2‖)=‖((1/2:J))^2-b^2‖*(∏ j∈Icc 1 (k-1),‖((j:J)+1/2)^2-b^2‖):=by
    rw [show k=(k-1)+1 by omega,Finset.prod_range_succ'];simp only [cast_zero,XB];rw [mul_comm];congr 1
    refine Finset.prod_bij (fun j _=>j+1) (fun j i=>by rw [Zz] at i;rw [Zy];omega)
     (fun _ _ _ _ h=>by omega) (fun j i=>⟨j-1,Zz.mpr (by rw [Zy] at i;omega),by rw [Zy] at i;omega⟩) (fun _ _=>rfl)
  have va:1<=‖((1/2:J))^2-b^2‖:=by
    rw [show ((1/2:J))^2-b^2=((1/2:J)-b)*((1/2:J)+b) by ring,X5];have h1 : |t| <=‖(1/2:J)-b‖:=by simpa [g,Xl] using Z1 ((1/2:J)-b)
    have h2 : |t| <=‖(1/2:J)+b‖:=(by simpa [g] using Z1 ((1/2:J)+b));nlinarith
  have v0:(∏ j∈Icc 1 (k-1),‖(j:J)^2-b^2‖)<=∏ j∈Icc 1 (k-1),‖((j:J)+1/2)^2-b^2‖:=
    Xt (fun _ _=>ZW _) fun j i=>uT R v5 (Zy.mp i).1
  rw [div_le_one (Finset.prod_pos fun j i=>norm_pos_iff.mpr (p j i)),y];have Y:0<=∏ j∈Icc 1 (k-1),‖((j:J)+1/2)^2-b^2‖:=Xu fun _ _=>ZW _;nlinarith
 set P1:=∏ j∈Icc 1 (k-1),‖1-b^2/(j:J)^2‖;set P3:=∏ j∈Icc 1 (k-1),‖1-b^2/(j:J)^2‖^3;set d:=∏ j∈range k,‖1-4*b^2/(2*(j:J)+1)^2‖
 have m:P1/d<=(k:D)^2*(choose (2*k) k:D)^2/(16:D)^k:=by
  dsimp only [P1,d];rw [Xs rfl e,Xs rfl f,prod_div_distrib,prod_div_distrib]
  rw [show ((∏ j∈Icc 1 (k-1),‖(j:J)^2-b^2‖)/(∏ j∈Icc 1 (k-1),(j:D)^2)) / ((∏ j∈range k,‖((j:J)+1/2)^2-b^2‖)/(∏ j∈range k,((j:D)+1/2)^2))=((∏ j∈Icc 1 (k-1),‖(j:J)^2-b^2‖)/(∏ j∈range k,‖((j:J)+1/2)^2-b^2‖))*((∏ j∈range k,((j:D)+1/2)^2)/(∏ j∈Icc 1 (k-1),(j:D)^2)) by
      simp only [Xy,mul_inv,inv_inv];ring,MJ M]
  exact mul_le_of_le_one_left (by positivity) l
 have q:P3/(64:D)^(k-1)<=rexp (π*‖b‖)*(1/2:D)^(k-1 - ⌈2*‖b‖⌉₊):=by
  dsimp only [P3];rw [show (64:D)^(k-1)=∏ _j∈Icc 1 (k-1),(64:D) by rw [prod_const,Nat.card_Icc];simp,← prod_div_distrib]
  exact (Xt (fun _ _=>by positivity) fun j _=>
    X2 (X0 (ZW _)
     ((norm_sub_le _ _).trans_eq (by simp [norm_pow])) 3) (by norm_num)).trans
    (uJ x (k-1))
 have v1:(256:D)^k/((k:D)^7*(choose (2*k) k:D)^7)*((k:D)^2*(choose (2*k) k:D)^2/(16:D)^k)<=(1/2:D)/(64:D)^(k-1):=by
  have v2:(4:D)^k/(2*Real.sqrt (k:D))<=(choose (2*k) k:D):=by
    have v8:((4:D)^k/(2*Real.sqrt (k:D)))^2=(16:D)^k/(4*(k:D)):=by rw [XH,XG,ZM a.le,← XJ,show (4:D)^(k*2)=((4:D)^2)^k by rw [← XJ,mul_comm]];norm_num
    nlinarith [Real.sqrt_nonneg (k:D),v8,uA M]
  rw [show (256:D)^k/((k:D)^7*(choose (2*k) k:D)^7)*((k:D)^2*(choose (2*k) k:D)^2/(16:D)^k)=(16:D)^k/((k:D)^5*(choose (2*k) k:D)^5) by
     rw [show (256:D)^k=(16:D)^k*(16:D)^k by rw [← XG];norm_num];field_simp [a.ne',n.ne']]
  have A:=X1 (show (0:D)<=(16:D)^k by positivity) (by positivity)
    (ZX (X0 (by positivity) v2 5) (by positivity:(0:D)<=(k:D)^5))
  have v9:(2*Real.sqrt (k:D))^5<=32*(k:D)^5:=by have vb:(1:D)<=(k:D):=(by exact_mod_cast M);have v3:Real.sqrt (k:D)<=(k:D):=(Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq a.le);rw [XG];linarith [X0 (Real.sqrt_nonneg _) v3 5,show (2:D)^5=32 by norm_num]
  have F:(16:D)^k/((k:D)^5*((4:D)^k/(2*Real.sqrt (k:D)))^5)<=32/(64:D)^k:=by
    rw [XH,show ((4:D)^k)^5=(16:D)^k*(64:D)^k by
      rw [← XJ,← XG,show (16:D)*64=4^5 by norm_num,← XJ,mul_comm],
     show (16:D)^k/((k:D)^5*((16:D)^k*(64:D)^k/(2*Real.sqrt (k:D))^5))=(2*Real.sqrt (k:D))^5/((k:D)^5*(64:D)^k) by
      field_simp [a.ne',(show (16:D)^k≠0 by positivity),(show (64:D)^k≠0 by positivity)],
     div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0:D) < (64:D)^k by positivity]
  have v4:(64:D)^k=64*(64:D)^(k-1):=by rw [show (64:D)^k=(64:D)^((k-1)+1) by congr 1;omega,pow_succ];ring
  exact (A.trans F).trans_eq (by rw [v4];field_simp;norm_num)
 have r:rexp (π*‖b‖)<=rexp π*rexp (π* |t|):=by
  have N:‖b‖<= |t| +1:=by have:=norm_add_le (s:J) ((t:J)*I);simp [Complex.norm_real,abs_of_nonneg R] at this;linarith
  rw [← Zw];exact Real.exp_le_exp.mpr (by nlinarith [Zu])
 unfold qz;rw [X7,X5,X7,X5,X6,X6,X6,o,o,XT,Xd,Xd];simp_rw [X6]
 have Q:(∏ j∈Icc 1 (k-1),‖1-b^2/(j:J)^2‖^4)=P1*P3:=by
  dsimp only [P1,P3];rw [← prod_mul_distrib];exact Xs rfl fun j _=>by ring
 rw [Q];change 256^k/((k:D)^7*↑((2*k).choose k)^7)*(P1*P3)/d<=_
 have v:256^k/((k:D)^7*↑((2*k).choose k)^7)*(P1/d)<=(1/2:D)/(64:D)^(k-1):=
  (ZX m (by positivity)).trans v1
 calc 256^k/((k:D)^7*↑((2*k).choose k)^7)*(P1*P3)/d
    =(256^k/((k:D)^7*↑((2*k).choose k)^7)*(P1/d))*P3:=by ring
  _<=((1/2:D)/(64:D)^(k-1))*P3:=ZY v (Xu fun _ _=>by positivity)
  _=(1/2:D)*(P3/(64:D)^(k-1)):=by ring
  _<=(1/2:D)*(rexp (π*‖b‖)*(1/2:D)^(k-1 - ⌈2*‖b‖⌉₊)):=ZX q (by norm_num)
  _<=(1/2:D)*((rexp π*rexp (π* |t|))*(1/2:D)^(k-1 - ⌈2*‖b‖⌉₊)):=
        ZX (ZY r (by positivity)) (by norm_num)
  _=(1/2:D)*rexp π*rexp (π* |t|)*(1/2:D)^(k-1 - ⌈2*‖b‖⌉₊):=by ring
end MasterII_Analytic
end OMA.S_mo_487665
open Complex Real Filter Topology
namespace OMA.S_mo_487665
section MasterII_Final
lemma yK {k:ℕ} (e:1<=k) :(256:D)^k/((k:D)^7*(choose (2*k) k:D)^7)<=128/(64:D)^k:=by
 have a:(0:D) < (k:D):=by exact_mod_cast e
 have i:(0:D) < (choose (2*k) k:D):=by exact_mod_cast Nat.choose_pos (by omega)
 have m:=uA e
 have f:(4:D)^k/(2*(k:D))<=(choose (2*k) k:D):=by
  have p:(1:D)<=(k:D):=(by exact_mod_cast e);have q:((4:D)^k/(2*(k:D)))^2<=(16:D)^k/(4*(k:D)):=by rw [XH,XG,← XJ,show (4:D)^(k*2)=((4:D)^2)^k by rw [← XJ,mul_comm]];norm_num;rw [div_le_div_iff₀ (by positivity) (by positivity)];exact ZX (by nlinarith) (by positivity)
  nlinarith [show (0:D)<=(4:D)^k/(2*(k:D)) by positivity]
 have g:((4:D)^k/(2*(k:D)))^7<=(choose (2*k) k:D)^7:=
  X0 (by positivity) f 7
 have d:(256:D)^k/((k:D)^7*(choose (2*k) k:D)^7)<=(256:D)^k/((k:D)^7*((4:D)^k/(2*(k:D)))^7):=
  X1 (by positivity) (by positivity)
   (ZX g (by positivity))
 refine d.trans ?_
 have j:((4:D)^k)^7=(256:D)^k*(64:D)^k:=by rw [← XJ,← XG,show (256:D)*64=4^7 by norm_num,← XJ,mul_comm]
 rw [XH,XG,j]
 have n:(256:D)^k/((k:D)^7*((256:D)^k*(64:D)^k/((2:D)^7*(k:D)^7)))=128/(64:D)^k:=by
  have h:(256:D)^k≠0:=(by positivity);have l:(64:D)^k≠0:=by positivity
  field_simp [a.ne',h,l];norm_num
 rw [n]
lemma K3 {b:J} (hb : |b.re| < 11/10) {j:ℕ} (i:1<=j) :(4/5:D)^2/(2*(j:D)+1)^2<=‖1-4*b^2/(2*(j:J)+1)^2‖:=by
 have h:(1:D)<=(j:D):=by exact_mod_cast i
 have f:(0:D) < 2*(j:D)+1:=by linarith
 have a:(2*(j:J)+1)≠0:=by intro m;have:=ZP Complex.re m;simp at this;linarith
 have g:1-4*b^2/(2*(j:J)+1)^2=(((2*(j:J)+1)-2*b)*((2*(j:J)+1)+2*b))/(2*(j:J)+1)^2:=by rw [eq_div_iff (Xq 2 a),sub_mul,XF,Xx _ (Xq 2 a)];ring
 have d:‖2*(j:J)+1‖=2*(j:D)+1:=by rw [show 2*(j:J)+1=((2*(j:D)+1:D):J) by push_cast;ring,T,Z,Xi f]
 rw [g,X7,X5,X6,d];refine X2 ?_ (by positivity);rw [abs_lt] at hb;have k:(4/5:D)<=‖(2*(j:J)+1)-2*b‖:=by have e:=Z0 ((2*(j:J)+1)-2*b);simp only [Zg,Ze,Zi,Complex.re_ofNat,Complex.im_ofNat,Zq,Zr,Zk,XA,XD] at e;rw [Xi (by linarith)] at e;linarith
 have l:(4/5:D)<=‖(2*(j:J)+1)+2*b‖:=by have e:=Z0 ((2*(j:J)+1)+2*b);simp only [Ze,Zi,Complex.re_ofNat,Complex.im_ofNat,Zq,Zr,Zk,XA,XD] at e;rw [Xi (by linarith)] at e;linarith
 rw [sq];exact ZZ k l (by norm_num) (ZW _)
lemma zw {b:J} (hb : |b.re| < 11/10) {j:ℕ} (e:2<=j) :(9/10:D)^2<=‖(j:J)^2-b^2‖:=by
 have d:(2:D)<=(j:D):=by exact_mod_cast e
 rw [abs_lt] at hb;rw [show (j:J)^2-b^2=((j:J)-b)*((j:J)+b) by ring,X5];have f:(9/10:D)<=‖(j:J)-b‖:=by have a:=Z0 ((j:J)-b);simp only [Zg,Zq] at a;rw [Xi (by linarith)] at a;linarith
 have g:(9/10:D)<=‖(j:J)+b‖:=by have a:=Z0 ((j:J)+b);simp only [Ze,Zq] at a;rw [Xi (by linarith)] at a;linarith
 rw [sq];exact ZZ f g (by norm_num) (ZW _)
lemma zs {b:J} (hb : |b.re| < 11/10) {j:ℕ} (e:1<=j) :(2/5:D)^2<=‖((j:J)+1/2)^2-b^2‖:=by
 have d:(1:D)<=(j:D):=by exact_mod_cast e
 rw [abs_lt] at hb;rw [show ((j:J)+1/2)^2-b^2=(((j:J)+1/2)-b)*(((j:J)+1/2)+b) by ring,X5];have f:(2/5:D)<=‖((j:J)+1/2)-b‖:=by have a:=Z0 (((j:J)+1/2)-b);simp only [Zg,Ze,Zq,Zs,Zk] at a;rw [Xi (by linarith)] at a;linarith
 have g:(2/5:D)<=‖((j:J)+1/2)+b‖:=by have a:=Z0 (((j:J)+1/2)+b);simp only [Ze,Zq,Zs,Zk] at a;rw [Xi (by linarith)] at a;linarith
 rw [sq];exact ZZ f g (by norm_num) (ZW _)
lemma zx {R:D} (hR:1<=R) (a:ℕ) (ha:1<=a) :∃ C:D,0<=C∧∀ {b:J},|b.re| < 11/10->‖b‖ < R->∀ k:ℕ,1<=k->(∏ j∈Icc a (k-1),‖1-b^2/(j:J)^2‖^4) / (∏ j∈Icc a (k-1),‖1-4*b^2/(2*(j:J)+1)^2‖)<=C*(4:D)^k:=by
 set N:ℕ:=⌈2*R⌉₊+2;have W:2*R+1<=(N:D):=by dsimp only [N];push_cast;linarith [Nat.le_ceil (2*R)]
 let d:D:=((1+R^2)^4)/((4/5:D)^2/(2*(N:D)+1)^2);have A:0 < d:=by dsimp only [d];positivity
 refine ⟨max d 4^N,by positivity,fun {b} hre hnorm k hk=>?_⟩
 have g:∀ j∈Icc a (k-1),‖1-b^2/(j:J)^2‖^4/‖1-4*b^2/(2*(j:J)+1)^2‖<=if j < N then max d 4 else 4:=by
  intro j m;rw [Zy] at m;have s:1<=j:=ZQ ha m.1;have Y:(1:D)<=(j:D):=by exact_mod_cast s
  split_ifs with U
  · have f:‖1-b^2/(j:J)^2‖^4<=(1+R^2)^4:=by
     refine X0 (ZW _) ?_ 4
     calc ‖1-b^2/(j:J)^2‖
       <=‖(1:J)‖+‖b^2/(j:J)^2‖:=X9 _ _
      _=1+‖b‖^2/(j:D)^2:=by simp [norm_pow]
      _<=1+R^2/1^2:=by
            have M:‖b‖^2<=R^2:=by nlinarith [ZW b]
            have t:‖b‖^2/(j:D)^2<=R^2/1^2:=
             X3 (Xn R) M (by norm_num) (by nlinarith)
            linarith
      _=1+R^2:=by ring
    have h:(4/5:D)^2/(2*(N:D)+1)^2<=‖1-4*b^2/(2*(j:J)+1)^2‖:=by
     have h1:=K3 hre s;have v3:(j:D)<=(N:D):=by exact_mod_cast (show j<=N by omega)
     have h2:(4/5:D)^2/(2*(N:D)+1)^2<=(4/5:D)^2/(2*(j:D)+1)^2:=
      X1 (by positivity) (by positivity) (by nlinarith)
     exact h2.trans h1
    exact (X3 (by positivity) f (by positivity) h).trans (ZU _ _)
  · have F:2*R<=(j:D):=by
     have:(N:D)<=(j:D):=by exact_mod_cast (not_lt.mp U)
     linarith
    have f:‖1-b^2/(j:J)^2‖^4<=(5/4:D)^4:=by
     refine X0 (ZW _) ?_ 4;have t:‖b‖^2/(j:D)^2<=1/4:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [ZW b]
     calc ‖1-b^2/(j:J)^2‖
       <=‖(1:J)‖+‖b^2/(j:J)^2‖:=X9 _ _
      _=1+‖b‖^2/(j:D)^2:=by simp [norm_pow]
      _<=5/4:=by linarith
    have v:(3/4:D)<=‖1-4*b^2/(2*(j:J)+1)^2‖:=by
     have x:=Xa (1:J) (4*b^2/(2*(j:J)+1)^2);have e:‖2*(j:J)+1‖=2*(j:D)+1:=by rw [show 2*(j:J)+1=((2*(j:D)+1:D):J) by push_cast;ring,T,Z,Xi (by linarith)]
     have Q:‖4*b^2/(2*(j:J)+1)^2‖<=1/4:=by rw [X7,X5,X6,X6,e,XQ];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [ZW b]
     simp only [Xc] at x;linarith
    have G:‖1-b^2/(j:J)^2‖^4/‖1-4*b^2/(2*(j:J)+1)^2‖<=(5/4:D)^4/(3/4:D):=
     X3 (by positivity) f (by norm_num) v
    linarith [show (5/4:D)^4/(3/4:D)<=4 by norm_num]
 rw [← prod_div_distrib];have i:=Xt (fun _ _=>by positivity) g
 refine i.trans ?_
 have n:∀ j∈Icc a (k-1),(if j < N then max d 4 else (4:D))<=(if j < N then max d 4 else (1:D))*4:=by
  intro j _;split_ifs
  · nlinarith [ZV d 4]
  · norm_num
 have l:(∏ j∈Icc a (k-1),(if j < N then max d 4 else (4:D)))<=(∏ j∈Icc a (k-1),(if j < N then max d 4 else (1:D)))*(4:D)^(Icc a (k-1)).card:=by
  calc (∏ j∈Icc a (k-1),(if j < N then max d 4 else (4:D)))
     <=∏ j∈Icc a (k-1),((if j < N then max d 4 else (1:D))*4):=
         Xt (fun _ _=>by split_ifs <;> positivity) n
    _=(∏ j∈Icc a (k-1),(if j < N then max d 4 else (1:D)))*∏ _j∈Icc a (k-1),(4:D):=prod_mul_distrib
    _=_:=by rw [prod_const]
 have p:(∏ j∈Icc a (k-1),(if j < N then max d 4 else (1:D)))<=max d 4^N:=by
  have y:(1:D)<=max d 4:=ZQ (by norm_num) (ZV d 4)
  calc (∏ j∈Icc a (k-1),(if j < N then max d 4 else (1:D)))
     =∏ j∈(Icc a (k-1)).filter (· < N),max d 4:=by rw [Finset.prod_ite,prod_const_one,XE]
    _=max d 4^((Icc a (k-1)).filter (· < N)).card:=prod_const _
    _<=max d 4^N:=by
         refine X4 y ?_
         calc ((Icc a (k-1)).filter (· < N)).card
           <=(range N).card:=Finset.card_le_card fun j m=>by
                   rw [Finset.mem_filter] at m;exact Zz.mpr m.2
          _=N:=Finset.card_range N
 have q:(Icc a (k-1)).card<=k:=by rw [Nat.card_Icc];omega
 have r:(4:D)^(Icc a (k-1)).card<=(4:D)^k:=
  X4 (by norm_num) q
 exact l.trans (ZZ p r (by positivity) (by positivity))
lemma KJ {R:D} (d:1<=R) :∃ C:D,0<=C∧∀ {b:J},|b.re| < 11/10->‖b‖ < R->∀ k:ℕ,1<=k->‖qk k b‖<=C*(1/16:D)^k:=by
 obtain ⟨C,e,a⟩:=zx d 1 le_rfl;refine ⟨128*C,by positivity,fun {b} hre hnorm k hk=>?_⟩;unfold qk;rw [X7,X5,X7,X5,X6,X6,X6,o,o,XT,Xd,Xd];simp_rw [X6];rw [mul_div_assoc]
 calc 256^k/((k:D)^7*↑((2*k).choose k)^7)*((∏ j∈Icc 1 (k-1),‖1-b^2/(j:J)^2‖^4) / (∏ j∈Icc 1 (k-1),‖1-4*b^2/(2*(j:J)+1)^2‖))
   <=(128/(64:D)^k)*(C*(4:D)^k):=
        ZZ (yK hk) (a hre hnorm k hk) (by positivity) (by positivity)
  _=128*C*((4:D)/64)^k:=by rw [XH];ring
  _=128*C*(1/16:D)^k:=by norm_num
lemma zS {R:D} (p:1<=R) :∃ C:D,0<=C∧∀ {b:J},|b.re| < 11/10->‖b‖ < R->∀ k:ℕ,2<=k->‖yg k b‖<=C*(1/16:D)^k:=by
 obtain ⟨C,r,n⟩:=zx p 2 (by omega);refine ⟨128*((1+R^2)^3/((4/5:D)^2/9))*C,by positivity,fun {b} hre hnorm k hk=>?_⟩;have d:Icc 1 (k-1)=insert 1 (Icc 2 (k-1)):=by ext j;simp only [Zy,Finset.mem_insert];omega
 unfold yg;rw [d,prod_insert (by simp)];simp only [cast_one];rw [X7,X5,X7,X5,X5,X5,X6,X6,X6,X6,o,o,XT,Xd,Xd];simp_rw [X6]
 have i:‖1-b^2‖^3<=(1+R^2)^3:=by
  refine X0 (ZW _) ?_ 3
  calc ‖1-b^2‖<=‖(1:J)‖+‖b^2‖:=X9 _ _
   _=1+‖b‖^2:=by simp
   _<=1+R^2:=by nlinarith [ZW b]
 have l:(4/5:D)^2/9<=‖1-4*b^2/(2*(1:J)+1)^2‖:=by
  have h:=K3 hre (j:=1) le_rfl;have q:(2*((1:ℕ):D)+1)^2=9:=by norm_num
  rw [q] at h;simpa only [cast_one] using h
 have m:‖1-b^2‖^3/‖1-4*b^2/(2*(1:J)+1)^2‖<=(1+R^2)^3/((4/5:D)^2/9):=
  X3 (by positivity) i (by positivity) l
 have e :256^k/((k:D)^7*↑((2*k).choose k)^7)*(‖1-b^2‖^3*∏ j∈Icc 2 (k-1),‖1-b^2/(j:J)^2‖^4) / (‖1-4*b^2/(2*(1:J)+1)^2‖*∏ j∈Icc 2 (k-1),‖1-4*b^2/(2*(j:J)+1)^2‖)=(256^k/((k:D)^7*↑((2*k).choose k)^7))*(‖1-b^2‖^3/‖1-4*b^2/(2*(1:J)+1)^2‖)*((∏ j∈Icc 2 (k-1),‖1-b^2/(j:J)^2‖^4) / (∏ j∈Icc 2 (k-1),‖1-4*b^2/(2*(j:J)+1)^2‖)):=by simp only [Xy,mul_inv];ring
 rw [e];have f:=ZZ (yK (k:=k) (by omega)) m (by positivity) (by positivity)
 have a:0<=(∏ j∈Icc 2 (k-1),‖1-b^2/(j:J)^2‖^4) / (∏ j∈Icc 2 (k-1),‖1-4*b^2/(2*(j:J)+1)^2‖):=
  div_nonneg (Xu fun _ _=>Xo (ZW _) 4)
   (Xu fun _ _=>ZW _)
 have g:=ZZ f (n hre hnorm k (by omega)) a (by positivity)
 refine g.trans_eq ?_
 rw [show (1/16:D)^k=(4:D)^k/(64:D)^k by rw [← XH];norm_num]
 ring
lemma summable_pow_mul_geom {r:D} (f:0<=r) (j:r < 1) (d:ℕ) :Summable (fun k:ℕ=>((k+1:ℕ):D)^d*r^k):=by
 have h:=summable_pow_mul_geometric_of_norm_lt_one d (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg f]);have a:=(summable_nat_add_iff 1).mpr h
 have e:Summable (fun k:ℕ=>((k+1:ℕ):D)^d*r^k):=by
  by_cases hr0':r=0
  · subst hr0'
    exact summable_of_ne_finset_zero (s:={0}) fun k g=>by
     simp only [Finset.mem_singleton] at g;rw [zero_pow g,XA]
  · have i:=a.mul_right r⁻¹
    refine i.congr fun k=>?_
    rw [pow_succ];field_simp [hr0']
 exact e
lemma KV {k:ℕ} (d:1<=k) (b:J) :‖qU k b‖<=52*(k:D)^3+8*(k:D)*‖b‖^2+‖b‖^4:=by
 have a:(1:D)<=(k:D):=by exact_mod_cast d
 unfold qU
 calc ‖(21*(k:J)^3-22*(k:J)^2+8*(k:J)-1)-b^2*(6*(k:J)-2)+b^4/(k:J)‖
   <=‖21*(k:J)^3-22*(k:J)^2+8*(k:J)-1‖+‖b^2*(6*(k:J)-2)‖+‖b^4/(k:J)‖:=by have i:=X8 ((21*(k:J)^3-22*(k:J)^2+8*(k:J)-1)-b^2*(6*(k:J)-2)) (b^4/(k:J));have j:=X9 (21*(k:J)^3-22*(k:J)^2+8*(k:J)-1) (b^2*(6*(k:J)-2));linarith
  _<=(21*(k:D)^3+22*(k:D)^2+8*(k:D)+1)+‖b‖^2*(6*(k:D)+2)+‖b‖^4/(k:D):=by
        have l:‖21*(k:J)^3-22*(k:J)^2+8*(k:J)-1‖<=21*(k:D)^3+22*(k:D)^2+8*(k:D)+1:=by
         calc ‖21*(k:J)^3-22*(k:J)^2+8*(k:J)-1‖
           <=‖21*(k:J)^3-22*(k:J)^2+8*(k:J)‖+‖(1:J)‖:=X9 _ _
          _<=‖21*(k:J)^3-22*(k:J)^2‖+‖8*(k:J)‖+1:=by
                    have:=X8 (21*(k:J)^3-22*(k:J)^2) (8*(k:J))
                    rw [Xc];linarith
          _<=‖21*(k:J)^3‖+‖22*(k:J)^2‖+‖8*(k:J)‖+1:=by have:=X9 (21*(k:J)^3) (22*(k:J)^2);linarith
          _=21*(k:D)^3+22*(k:D)^2+8*(k:D)+1:=by simp [norm_pow]
        have m:‖b^2*(6*(k:J)-2)‖<=‖b‖^2*(6*(k:D)+2):=by
         rw [X5,X6];refine ZX ?_ (Xn _)
         calc ‖6*(k:J)-2‖<=‖6*(k:J)‖+‖(2:J)‖:=X9 _ _
          _=6*(k:D)+2:=by simp
        have n:‖b^4/(k:J)‖=‖b‖^4/(k:D):=(by simp [norm_pow]);linarith
  _<=52*(k:D)^3+8*(k:D)*‖b‖^2+‖b‖^4:=by
        have e:‖b‖^4/(k:D)<=‖b‖^4:=Xf (by positivity) a;have g:(k:D)^2<=(k:D)^3:=by nlinarith
        have f:(k:D)<=(k:D)^3:=(by nlinarith);have h:(1:D)<=(k:D)^3:=by nlinarith
        nlinarith [Xn ‖b‖]
lemma zt {k:ℕ} (a:1<=k) (b:J) :‖qR k b‖<=115*(k:D)^2+6*‖b‖^2+‖b‖^4:=by
 have f:(1:D)<=(k:D):=by exact_mod_cast a
 unfold qR
 calc ‖63*(k:J)^2-44*(k:J)+8-6*b^2-b^4/(k:J)^2‖
   <=‖63*(k:J)^2-44*(k:J)+8-6*b^2‖+‖b^4/(k:J)^2‖:=X9 _ _
  _<=‖63*(k:J)^2-44*(k:J)+8‖+‖6*b^2‖+‖b‖^4/(k:D)^2:=by
        have d:=norm_sub_le (63*(k:J)^2-44*(k:J)+8) (6*b^2);have e:‖b^4/(k:J)^2‖=‖b‖^4/(k:D)^2:=by simp [norm_pow]
        linarith
  _<=(63*(k:D)^2+44*(k:D)+8)+6*‖b‖^2+‖b‖^4:=by
        have d:‖63*(k:J)^2-44*(k:J)+8‖<=63*(k:D)^2+44*(k:D)+8:=by
         calc ‖63*(k:J)^2-44*(k:J)+8‖
           <=‖63*(k:J)^2-44*(k:J)‖+‖(8:J)‖:=X8 _ _
          _<=‖63*(k:J)^2‖+‖44*(k:J)‖+8:=by have:=X9 (63*(k:J)^2) (44*(k:J));norm_num at*;linarith
          _=63*(k:D)^2+44*(k:D)+8:=by simp [norm_pow]
        have e:‖6*b^2‖=6*‖b‖^2:=(by simp [norm_pow]);have g:‖b‖^4/(k:D)^2<=‖b‖^4:=div_le_self (by positivity) (by nlinarith);linarith
  _<=115*(k:D)^2+6*‖b‖^2+‖b‖^4:=by nlinarith
noncomputable def qu (b:J):J:=
 (∑' k:ℕ,b^4*q8 b*qk (k+1) b*qU (k+1) b) - (1-Complex.cos (π*b))^2/2
noncomputable def qC (b:J):J:=
 Ki b+∑' k:ℕ,-2*b^4*qA (k+2) b
lemma uN (b:J):qu (-b)=qu b:=by
 unfold qu;have a:Complex.cos ((π:J)*-b)=Complex.cos ((π:J)*b):=by rw [show (π:J)*-b=-((π:J)*b) by ring,Complex.cos_neg]
 rw [a];congr 1;congr 1;ext k;have d:qU (k+1) (-b)=qU (k+1) b:=by unfold qU;ring
 rw [zr,Ri,d];ring
lemma M3 (b:J):qC (-b)=qC b:=by unfold qC;rw [SH];congr 1;congr 1;ext k;rw [Mi];ring
lemma MK:qu 1=0:=by
 unfold qu
 have d:∀ k:ℕ,1<=k->(1:J)^4*q8 1*qk (k+1) 1*qU (k+1) 1=0:=by
  intro k g
  have f:qk (k+1) 1=0:=by
   unfold qk;have e:(1:ℕ)∈Icc 1 (k+1-1):=by rw [Zy];omega
   have a:(∏ j∈Icc 1 (k+1-1),(1-(1:J)^2/(j:J)^2)^4)=0:=
    Finset.prod_eq_zero e (by simp)
   rw [a,XA,zero_div]
  rw [f,XA,zero_mul]
 rw [tsum_eq_single 0 fun k g=>d k (Nat.pos_of_ne_zero g)];unfold qk qU;simp only [XB,one_pow,XE,Mm,cast_one,Nat.choose_succ_self_right,Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,div_one,Complex.cos_pi];norm_num [choose]
lemma R7:qC 1=0:=by
 unfold qC
 have a:∀ k:ℕ,-2*(1:J)^4*qA (k+2) 1=0:=by
  intro k;have d:yg (k+2) 1=0:=by unfold yg;simp
  unfold qA;rw [d,XA,zero_mul,XA]
 simp only [RX,a,tsum_zero,XC]
lemma yZ (k:ℕ) (_hk:1<=k) :DifferentiableOn J (qk k) {b:J | |b.re| < 11/10}:=by
 unfold qk
 refine ((ZA _).mul (DifferentiableOn.fun_finsetProd fun j _=>
  ((ZA 1).sub ((ZB.pow 2).div_const _)).pow 4)).div
  (DifferentiableOn.fun_finsetProd fun j _=>
   (ZA 1).sub (((ZA 4).mul (ZB.pow 2)).div_const _)) ?_
 intro b hb;rw [Finset.prod_ne_zero_iff];intro j d;have a:=K3 hb (Zy.mp d).1;intro e;rw [e,norm_zero] at a
 have:(0:D) < (4/5:D)^2/(2*(j:D)+1)^2:=by positivity
 linarith
lemma zI (k:ℕ) (_hk:2<=k) :DifferentiableOn J (yg k) {b:J | |b.re| < 11/10}:=by
 unfold yg
 refine ((ZA _).mul (((ZA 1).sub (ZB.pow 2)).pow 3 |>.mul
  (DifferentiableOn.fun_finsetProd fun j _=>
   ((ZA 1).sub ((ZB.pow 2).div_const _)).pow 4))).div
  (DifferentiableOn.fun_finsetProd fun j _=>
   (ZA 1).sub (((ZA 4).mul (ZB.pow 2)).div_const _)) ?_
 intro b hb;rw [Finset.prod_ne_zero_iff];intro j d;have a:=K3 hb (Zy.mp d).1;intro e;rw [e,norm_zero] at a
 have:(0:D) < (4/5:D)^2/(2*(j:D)+1)^2:=by positivity
 linarith
lemma y2 {a:D} (f:11/10 < a) :DifferentiableOn J (q0 a) {b:J | |b.re| < 11/10}:=by
 intro b hb;refine (yc (by linarith) fun n e=>?_).differentiableWithinAt;have d:(((n:J)+(a:J))-b)*(((n:J)+(a:J))+b)=0:=by linear_combination e
 rw [ZH,abs_lt] at hb;have g:(0:D)<=(n:D):=cast_nonneg n;rcases mul_eq_zero.mp d with h1 | h2
 · have:=ZP Complex.re h1;simp at this;linarith
 · have:=ZP Complex.re h2;simp at this;linarith
lemma K4 :DifferentiableOn J qu {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have a:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD
 suffices hsum:DifferentiableOn J
    (fun b=>∑' k:ℕ,b^4*q8 b*qk (k+1) b*qU (k+1) b) S by
  refine hsum.sub ?_
  exact (((ZA 1).sub
    (Complex.differentiable_cos.comp ((ZC _).mul differentiable_id)).differentiableOn).pow 2).div_const 2
 intro g s;set R:D:=max (‖g‖+1) 1;have Y:1<=R:=ZV _ _;set U:Set J:=S ∩ ball 0 R;have j:IsOpen U:=a.inter isOpen_ball;have t:g∈U:=⟨s,by rw [mem_ball,XK];linarith [ZU (‖g‖+1) 1]⟩
 obtain ⟨C,hC,W⟩:=KJ Y
 have i:ContinuousAt q8 g:=
  (qO.differentiableAt (a.mem_nhds s)).continuousAt
 obtain ⟨δ,m,p⟩:=Metric.continuousAt_iff.mp i 1 XL;set V:Set J:=U ∩ ball g δ;have d:IsOpen V:=j.inter isOpen_ball;have v:g∈V:=⟨t,mem_ball_self m⟩;let f:D:=‖q8 g‖+1;have n:∀ b∈V,‖q8 b‖<=f:=by intro b hb;have x:=p (mem_ball.mp hb.2);rw [dist_eq_norm] at x;linarith [Xa (q8 b) (q8 g)]
 let u:ℕ->D:=fun k=>(R^4*f*C*(52+8*R^2+R^4)*(1/16:D))*((k+1:ℕ):D)^3*(1/16:D)^k
 have hu_summ:Summable u:=by
  have h:=(summable_pow_mul_geom (r:=1/16) (by norm_num) (by norm_num) 3).mul_left
    (R^4*f*C*(52+8*R^2+R^4)*(1/16:D))
  refine h.congr fun k=>?_;dsimp only [u];ring
 have l:DifferentiableOn J
    (fun b=>∑' k:ℕ,b^4*q8 b*qk (k+1) b*qU (k+1) b) V:=by
  refine qT d _ u hu_summ ?_ ?_
  · intro k
    have y:DifferentiableOn J (qU (k+1)) V:=by
     unfold qU
     exact (((ZA _).sub ((ZB.pow 2).mul (ZA _))).add
      ((ZB.pow 4).div_const _))
    exact ((((ZB.pow 4).mul (qO.mono (fun _ h=>h.1.1))).mul
     ((yZ (k+1) (by omega)).mono (fun _ h=>h.1.1))).mul y)
  · intro k b hb;have e:‖b‖ < R:=by simpa [mem_ball,XK] using hb.1.2
    have fF : |b.re| < 11/10:=hb.1.1;have hM:=W fF e (k+1) (by omega);have y:=KV (k:=k+1) (by omega) b
    have A:‖qU (k+1) b‖<=(52+8*R^2+R^4)*((k+1:ℕ):D)^3:=by
     have F:(1:D)<=((k+1:ℕ):D):=(by exact_mod_cast (show 1<=k+1 by omega));have v4:(1:D)<=((k+1:ℕ):D)^3:=Xe F;have v5:((k+1:ℕ):D)<=((k+1:ℕ):D)^2:=by nlinarith
     have v6:((k+1:ℕ):D)<=((k+1:ℕ):D)^3:=(by nlinarith);have G:‖b‖^2<=R^2:=by nlinarith [ZW b]
     have q:‖b‖^4<=R^4:=by nlinarith [Xn ‖b‖,Xn R]
     have M:8*((k+1:ℕ):D)*‖b‖^2<=8*R^2*((k+1:ℕ):D)^3:=by
      calc 8*((k+1:ℕ):D)*‖b‖^2<=8*((k+1:ℕ):D)^3*R^2:=
             ZZ (by linarith) G (Xn _) (by positivity)
       _=8*R^2*((k+1:ℕ):D)^3:=by ring
     have N:‖b‖^4<=R^4*((k+1:ℕ):D)^3:=(by nlinarith [Xo (show 0<=R by linarith) 4]);linarith
    rw [X5,X5,X5,X6];have q:‖b‖^4<=R^4:=X0 (ZW _) e.le 4;have Q:=n b hb
    have x:‖b‖^4*‖q8 b‖<=R^4*f:=
     ZZ q Q (ZW _) (by positivity)
    have h2:‖b‖^4*‖q8 b‖*‖qk (k+1) b‖<=(R^4*f)*(C*(1/16:D)^(k+1)):=
     ZZ x hM (ZW _) (by positivity)
    have h3:=ZZ h2 A (ZW _) (by positivity)
    refine h3.trans_eq ?_
    dsimp only [u];rw [pow_succ];ring
 exact (l.differentiableAt (d.mem_nhds v)).differentiableWithinAt
lemma uK :DifferentiableOn J Ki {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have f:DifferentiableOn J (q0 2) S:=y2 (by norm_num);have a:DifferentiableOn J (q0 (3/2)) S:=y2 (by norm_num)
 have d:DifferentiableOn J (fun b=>q0 (3/2) (b/2)) S:=by
  refine a.comp (ZB.div_const 2) fun b hb=>?_
  simp only [S,ZH,Zs] at hb ⊢;rw [abs_div,Xi (by norm_num:(0:D) < 2)];linarith
 unfold Ki
 have e:DifferentiableOn J (fun b=>Complex.cos (π*b)) S:=
  (Complex.differentiable_cos.comp ((ZC _).mul differentiable_id)).differentiableOn
 have h:DifferentiableOn J (qU 1) S:=by
  unfold qU;exact (((ZA _).sub ((ZB.pow 2).mul (ZA _))).add
   ((ZB.pow 4).div_const _))
 have g:DifferentiableOn J (qR 1) S:=by
  unfold qR;exact ((ZA _).sub ((ZA _).mul (ZB.pow 2))).sub
   ((ZB.pow 4).div_const _)
 have n:DifferentiableOn J (fun b=>8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b) S:=
  (((ZA _).sub ((ZA 4).mul f)).add a)
 have i:DifferentiableOn J (fun b=>-2*b^4*q8 b*qk 1 b*(qU 1 b*(8*(Real.log 2:J)-14*((H 2 1:J)-(H 1 1:J))-7 - 4*q0 2 b+q0 (3/2) b)+qR 1 b)) S:=
  (((((ZA _).mul (ZB.pow 4)).mul qO).mul
   (yZ 1 le_rfl)).mul ((h.mul n).add g))
 have j:DifferentiableOn J (fun b=>32*b^2*(b^2-1)^3*q8 b) S:=
  ((((ZA 32).mul (ZB.pow 2)).mul
   (((ZB.pow 2).sub (ZA 1)).pow 3)).mul qO)
 have k:DifferentiableOn J (fun b=>8*Complex.cos (π*b)*q0 (3/2) (b/2)) S:=
  ((ZA 8).mul e).mul d
 have l:DifferentiableOn J (fun b=>32*b^2*q8 b) S:=
  ((ZA 32).mul (ZB.pow 2)).mul qO
 have m:DifferentiableOn J (fun b=>2*Complex.cos (π*b)*q0 (3/2) b) S:=
  ((ZA 2).mul e).mul a
 exact (((i.sub j).add k).sub l).sub m
lemma zy (k:ℕ) :DifferentiableOn J (fun b=>-2*qA (k+2) b) {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have e:DifferentiableOn J (q0 2) S:=y2 (by norm_num);have f:DifferentiableOn J (q0 (3/2)) S:=y2 (by norm_num);unfold qA
 have p:DifferentiableOn J (qU (k+2)) S:=by
  unfold qU
  exact (((ZA _).sub ((ZB.pow 2).mul (ZA _))).add
   ((ZB.pow 4).div_const _))
 have i:DifferentiableOn J (qR (k+2)) S:=by
  unfold qR
  exact ((ZA _).sub ((ZA _).mul (ZB.pow 2))).sub
   ((ZB.pow 4).div_const _)
 have l:DifferentiableOn J (fun b=>∑ j∈Icc 1 (k+2-1),2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2))) S:=by
  refine DifferentiableOn.fun_sum fun j h=>?_
  refine ((ZA 2).mul (ZB.pow 2)).div
   ((ZA _).mul ((ZA _).sub (ZB.pow 2))) ?_
  intro b hb
  refine Xp (by intro d;have:=ZP Complex.re d;simp at this;linarith [cast_nonneg (α:=D) j]) ?_
  have a:=zs hb (Zy.mp h).1;intro d;rw [d,norm_zero] at a;norm_num at a
 have m:DifferentiableOn J (fun b=>∑ j∈Icc 2 (k+2-1),2*b^2/((j:J)*((j:J)^2-b^2))) S:=by
  refine DifferentiableOn.fun_sum fun j h=>?_
  refine ((ZA 2).mul (ZB.pow 2)).div
   ((ZA _).mul ((ZA _).sub (ZB.pow 2))) ?_
  intro b hb;have n:=(Zy.mp h).1
  refine Xp (ZL (by omega)) ?_
  have a:=zw hb n;intro d;rw [d,norm_zero] at a;norm_num at a
 have q:DifferentiableOn J (fun b=>8*(Real.log 2:J) - 14*((H (2*(k+2)) 1:J)-(H (k+2) 1:J))-7/((k+2:ℕ):J) - 4*q0 2 b+q0 (3/2) b - (∑ j∈Icc 1 (k+2-1),2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)))+4*∑ j∈Icc 2 (k+2-1),2*b^2/((j:J)*((j:J)^2-b^2))) S:=
  (((((ZA _).sub ((ZA 4).mul e)).add f).sub l).add
   ((ZA 4).mul m))
 have g:DifferentiableOn J (fun b:J=>1-b^2) S:=
  (ZA 1).sub (ZB.pow 2)
 exact ((ZA (-2:J)).mul
  ((qO.mul (zI (k+2) (by omega))).mul
   (((p.mul ((g.mul q).add (ZA 0))).add (g.mul i)))))
lemma z9 (n:ℕ) (i:1<=n) : |H (2*n) 1-H n 1| <=2:=by
 have h:0<=H (2*n) 1-H n 1:=by
  unfold H
  have p:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j:ℕ=>(1:D)/(j:D)^1)
   (Finset.Icc_subset_Icc_right (a:=1) (by omega:n<=2*n)) fun j _ _=>by positivity
  linarith
 rw [Xj h];unfold H;have e:Icc 1 (2*n)=Icc 1 n ∪ Icc (n+1) (2*n):=by ext j;simp only [Zy,mem_union];omega
 have g:Disjoint (Icc 1 n) (Icc (n+1) (2*n)):=by rw [disjoint_left];intro j k l;rw [Zy] at k l;omega
 rw [e,Finset.sum_union g,add_sub_cancel_left];have d:(0:D) < (n:D):=by exact_mod_cast i
 calc ∑ j∈Icc (n+1) (2*n),(1:D)/(j:D)^1
   <=∑ _j∈Icc (n+1) (2*n),(1:D)/(n:D):=by
        refine Finset.sum_le_sum fun j m=>?_
        rw [Zy] at m;rw [pow_one];exact one_div_le_one_div_of_le d (by exact_mod_cast (show n<=j by omega))
  _=((Icc (n+1) (2*n)).card:D)*(1/(n:D)):=by rw [sum_const,nsmul_eq_mul]
  _=1:=by rw [Nat.card_Icc,show 2*n+1-(n+1)=n by omega];field_simp [d.ne']
  _<=2:=by norm_num
lemma Mu {k:ℕ} (a:1<=k) {R:D} (f:0<=R) {b:J} (hb:‖b‖ < R) :‖qU k b‖<=(52+8*R^2+R^4)*(k:D)^3:=by
 have d:(1:D)<=(k:D):=by exact_mod_cast a
 have n:=KV a b;have g:(1:D)<=(k:D)^3:=Xe d;have h:(k:D)<=(k:D)^2:=by nlinarith
 have i:(k:D)<=(k:D)^3:=by nlinarith
 have e:‖b‖^2<=R^2:=by nlinarith [ZW b]
 have j:‖b‖^4<=R^4:=by nlinarith [Xn ‖b‖,Xn R]
 have l:8*(k:D)*‖b‖^2<=8*R^2*(k:D)^3:=by
  calc 8*(k:D)*‖b‖^2<=8*(k:D)^3*R^2:=
         ZZ (by linarith) e (Xn _) (by positivity)
   _=8*R^2*(k:D)^3:=by ring
 have m:‖b‖^4<=R^4*(k:D)^3:=by nlinarith [Xo f 4]
 linarith
lemma RG {k:ℕ} (d:1<=k) {R:D} (e:0<=R) {b:J} (hb:‖b‖ < R) :‖qR k b‖<=(115+6*R^2+R^4)*(k:D)^4:=by
 have a:(1:D)<=(k:D):=by exact_mod_cast d
 have g:=zt d b;have h:(1:D)<=(k:D)^4:=Xe a;have i:(1:D)<=(k:D)^2:=Xe a;have f:(k:D)^2<=(k:D)^4:=by nlinarith
 have j:‖b‖^2<=R^2:=by nlinarith [ZW b]
 have l:‖b‖^4<=R^4:=by nlinarith [Xn ‖b‖,Xn R]
 have m:6*‖b‖^2<=6*R^2*(k:D)^4:=by nlinarith [Xn R]
 have n:‖b‖^4<=R^4*(k:D)^4:=by nlinarith [Xo e 4]
 linarith
lemma K5 :DifferentiableOn J (fun b=>∑' k:ℕ,-2*qA (k+2) b) {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have a:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD;have v7:DifferentiableOn J (q0 2) S:=y2 (by norm_num);have v8:DifferentiableOn J (q0 (3/2)) S:=y2 (by norm_num);intro d Q;set R:D:=max (‖d‖+1) 1;have hR:1<=R:=ZV _ _;set U:Set J:=S ∩ ball 0 R;have W:IsOpen U:=a.inter isOpen_ball;have vi:d∈U:=⟨Q,by rw [mem_ball,XK];linarith [ZU (‖d‖+1) 1]⟩
 obtain ⟨C,hC,vA⟩:=zS hR
 have n:ContinuousAt q8 d:=
  (qO.differentiableAt (a.mem_nhds Q)).continuousAt
 have p:ContinuousAt (q0 2) d:=
  (v7.differentiableAt (a.mem_nhds Q)).continuousAt
 have q:ContinuousAt (q0 (3/2)) d:=
  (v8.differentiableAt (a.mem_nhds Q)).continuousAt
 obtain ⟨vB,v,vo⟩:=Metric.continuousAt_iff.mp n 1 XL;obtain ⟨vC,F,vp⟩:=Metric.continuousAt_iff.mp p 1 XL;obtain ⟨vD,G,vq⟩:=Metric.continuousAt_iff.mp q 1 XL;set δ:D:=min vB (min vC vD);have Y:0 < δ:=lt_min v (lt_min F G);set V:Set J:=U ∩ ball d δ;have l:IsOpen V:=W.inter isOpen_ball;have vj:d∈V:=⟨vi,mem_ball_self Y⟩;let g:D:=‖q8 d‖+1;let M:D:=‖q0 2 d‖+1;let N:D:=‖q0 (3/2) d‖+1
 have v1:∀ b∈V,‖q8 b‖<=g:=fun b hb=>by
  have m:=vo (ZS (mem_ball.mp hb.2) (min_le_left _ _));rw [dist_eq_norm] at m;linarith [Xa (q8 b) (q8 d)]
 have v2:∀ b∈V,‖q0 2 b‖<=M:=fun b hb=>by
  have m:=vp (ZS (mem_ball.mp hb.2) ((min_le_right _ _).trans (min_le_left _ _)));rw [dist_eq_norm] at m;linarith [Xa (q0 2 b) (q0 2 d)]
 have v3:∀ b∈V,‖q0 (3/2) b‖<=N:=fun b hb=>by
  have m:=vq (ZS (mem_ball.mp hb.2) ((min_le_right _ _).trans (min_le_right _ _)));rw [dist_eq_norm] at m;linarith [Xa (q0 (3/2) b) (q0 (3/2) d)]
 let CL:D:=8* |Real.log 2| +28+7+4*M+N+100*R^2;let i:D:=(52+8*R^2+R^4)*(1+R^2)*CL+(1+R^2)*(115+6*R^2+R^4);let u:ℕ->D:=fun k=>(2*g*C*i*(1/16:D)^2*16)*((k+1:ℕ):D)^4*(1/16:D)^k
 have hu_summ:Summable u:=by
  have h:=(summable_pow_mul_geom (r:=1/16) (by norm_num) (by norm_num) 4).mul_left
    (2*g*C*i*(1/16:D)^2*16)
  refine h.congr fun k=>?_;dsimp only [u];ring
 have v0:DifferentiableOn J (fun b=>∑' k:ℕ,-2*qA (k+2) b) V:=by
  refine qT l _ u hu_summ
    (fun k=>(zy k).mono fun _ h=>h.1.1) ?_
  · intro k b hb;have e:‖b‖ < R:=by simpa [mem_ball,XK] using hb.1.2
    have fF : |b.re| < 11/10:=hb.1.1;have hM:=vA fF e (k+2) (by omega)
    have vf:‖1-b^2‖<=1+R^2:=by
     calc ‖1-b^2‖<=‖(1:J)‖+‖b^2‖:=X9 _ _
      _=1+‖b‖^2:=by simp
      _<=1+R^2:=by nlinarith [ZW b]
    have vs:=z9 (k+2) (by omega);set S1:=∑ j∈Icc 1 (k+2-1),2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2));set S2:=∑ j∈Icc 2 (k+2-1),2*b^2/((j:J)*((j:J)^2-b^2))
    have vt:‖S1‖<=20*R^2*((k+2:ℕ):D):=by
     calc ‖S1‖<=∑ j∈Icc 1 (k+2-1),‖2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2))‖:=norm_sum_le _ _
      _<=∑ _j∈Icc 1 (k+2-1),(20*R^2):=Finset.sum_le_sum fun j hj=>by
            have vg:=(Zy.mp hj).1
            have vb:(1:D)<=‖(j:J)+1/2‖:=by
             have:=Z0 ((j:J)+1/2)
             simp only [Ze,Zq,Zs,Zk] at this;have vE:(1:D)<=(j:D):=by exact_mod_cast vg
             rw [Xi (by linarith)] at this;linarith
            have vc:=zs fF vg;rw [X7,X5,X5,X6,XP]
            exact (X3 (by positivity) (by nlinarith [ZW b]:2*‖b‖^2<=2*R^2) (by norm_num)
             (by
              nlinarith:(4/25:D)<=‖(j:J)+1/2‖*‖((j:J)+1/2)^2-b^2‖)).trans (by nlinarith)
      _=((Icc 1 (k+2-1)).card:D)*(20*R^2):=by rw [sum_const,nsmul_eq_mul]
      _<=((k+2:ℕ):D)*(20*R^2):=ZY (by exact_mod_cast (by rw [Nat.card_Icc];omega:(Icc 1 (k+2-1)).card<=k+2)) (by positivity)
      _=20*R^2*((k+2:ℕ):D):=by ring
    have vM:‖S2‖<=5*R^2*((k+2:ℕ):D):=by
     calc ‖S2‖<=∑ j∈Icc 2 (k+2-1),‖2*b^2/((j:J)*((j:J)^2-b^2))‖:=norm_sum_le _ _
      _<=∑ _j∈Icc 2 (k+2-1),(5*R^2):=Finset.sum_le_sum fun j hj=>by
            have vh:=(Zy.mp hj).1;have vb:(2:D)<=‖(j:J)‖:=by rw [o];exact_mod_cast vh
            have vc:=zw fF vh;rw [X7,X5,X5,X6,XP]
            exact (X3 (by positivity) (by nlinarith [ZW b]:2*‖b‖^2<=2*R^2) (by norm_num)
             (by
              nlinarith:(1:D)<=‖(j:J)‖*‖(j:J)^2-b^2‖)).trans (by nlinarith)
      _=((Icc 2 (k+2-1)).card:D)*(5*R^2):=by rw [sum_const,nsmul_eq_mul]
      _<=((k+2:ℕ):D)*(5*R^2):=ZY (by exact_mod_cast (by rw [Nat.card_Icc];omega:(Icc 2 (k+2-1)).card<=k+2)) (by positivity)
      _=5*R^2*((k+2:ℕ):D):=by ring
    set s:=8*(Real.log 2:J)-14*((H (2*(k+2)) 1:J)-(H (k+2) 1:J)) - 7/((k+2:ℕ):J)-4*q0 2 b+q0 (3/2) b-S1+4*S2
    have vd:‖s‖<=CL*((k+2:ℕ):D):=by
     have vu:(1:D)<=((k+2:ℕ):D):=(by exact_mod_cast (show 1<=k+2 by omega));have m:‖8*(Real.log 2:J)‖=8* |Real.log 2|:=by rw [X5,T,Z,XR]
     have h2:‖14*((H (2*(k+2)) 1:J)-(H (k+2) 1:J))‖<=28:=by rw [show (H (2*(k+2)) 1:J)-(H (k+2) 1:J)=((H (2*(k+2)) 1-H (k+2) 1:D):J) by push_cast;ring,X5,XW,T,Z];linarith
     have h3:‖(7:J)/((k+2:ℕ):J)‖<=7:=by rw [X7,XX,o];exact Xf (by norm_num) vu
     have h4:‖4*q0 2 b‖<=4*M:=by rw [X5,XQ];linarith [v2 b hb]
     have h5:‖q0 (3/2) b‖<=N:=v3 b hb
     have f:∀ (x y:J) (A B:D),‖x‖<=A->‖y‖<=B->‖x+y‖<=A+B∧‖x-y‖<=A+B:=
      fun x y A B hx hy=>⟨(X8 x y).trans (ZT hx hy),(X9 x y).trans (ZT hx hy)⟩
     have vl:‖(4:J)*S2‖<=20*R^2*((k+2:ℕ):D):=by rw [X5,XQ];linarith
     have vL:=(f _ _ _ _ (f _ _ _ _ (f _ _ _ _ (f _ _ _ _ (f _ _ _ _ (f _ _ _ _ m.le h2).2 h3).2 h4).2 h5).1 vt).2 vl).1;have vv:0<=8* |Real.log 2| +28+7+4*M+N:=by positivity
     dsimp only [CL];nlinarith
    have vw:‖qU (k+2) b‖<=(52+8*R^2+R^4)*((k+2:ℕ):D)^3:=
     Mu (by omega) (by linarith) e
    have vm:‖qR (k+2) b‖<=(115+6*R^2+R^4)*((k+2:ℕ):D)^4:=
     RG (by omega) (by linarith) e
    unfold qA;simp only [XC];rw [X5,X5,X5,show ‖(-2:J)‖=2 by norm_num]
    have t:‖qU (k+2) b*((1-b^2)*s)+(1-b^2)*qR (k+2) b‖<=i*((k+2:ℕ):D)^4:=by
     calc _<=‖qU (k+2) b‖*(‖1-b^2‖*‖s‖)+‖1-b^2‖*‖qR (k+2) b‖:=by
            refine (X8 _ _).trans ?_;rw [X5,X5,X5]
      _<=((52+8*R^2+R^4)*((k+2:ℕ):D)^3)*((1+R^2)*(CL*((k+2:ℕ):D)))+(1+R^2)*((115+6*R^2+R^4)*((k+2:ℕ):D)^4):=
            ZT (ZZ vw (ZZ vf vd (ZW _) (by positivity)) (by positivity) (by positivity))
             (ZZ vf vm (ZW _) (by positivity))
      _=i*((k+2:ℕ):D)^4:=by dsimp only [i];ring
    have vx:=v1 b hb
    have v4:((k+2:ℕ):D)^4<=16*((k+1:ℕ):D)^4:=by
     have m:((k+2:ℕ):D)<=2*((k+1:ℕ):D):=by push_cast;linarith
     calc ((k+2:ℕ):D)^4<=(2*((k+1:ℕ):D))^4:=X0 (by positivity) m 4
      _=16*((k+1:ℕ):D)^4:=by ring
    have v5:=ZX (ZZ vx hM (ZW _) (by positivity)) (by norm_num:(0:D)<=2);have v6:=ZZ v5 t (ZW _) (by positivity);rw [← mul_assoc]
    refine v6.trans ?_
    dsimp only [u];rw [XI (1/16:D) k 2];have ve:0<=2*g*C*i*(1/16:D)^2*(1/16:D)^k:=by positivity
    calc 2*(g*(C*((1/16:D)^k*(1/16:D)^2)))*(i*((k+2:ℕ):D)^4)
      =(2*g*C*i*(1/16:D)^2*(1/16:D)^k)*((k+2:ℕ):D)^4:=by ring
     _<=(2*g*C*i*(1/16:D)^2*(1/16:D)^k)*(16*((k+1:ℕ):D)^4):=
           ZX v4 ve
     _=2*g*C*i*(1/16:D)^2*16*((k+1:ℕ):D)^4*(1/16:D)^k:=by ring
 exact (v0.differentiableAt (l.mem_nhds vj)).differentiableWithinAt
lemma K9 :DifferentiableOn J qC {b:J | |b.re| < 11/10}:=by
 refine uK.add (((ZB.pow 4).mul
  K5).congr fun b _=>?_)
 dsimp only [Pi.mul_apply,Pi.pow_apply,id_eq];rw [← tsum_mul_left];congr 1;ext k;ring
end MasterII_Final
end OMA.S_mo_487665
open Complex Real Filter Topology
namespace OMA.S_mo_487665
section MasterII_Close
lemma yN {b:J} (hb:b.im≠0) (n:ℕ) :((n:J)+1)^2-b^2≠0:=by
 intro d;have a:(((n:J)+1)-b)*(((n:J)+1)+b)=0:=by linear_combination d
 rcases mul_eq_zero.mp a with h | h
 · have:=ZP Complex.im h;simp at this;exact hb this
 · have:=ZP Complex.im h;simp at this;exact hb this
lemma qB {b:J} (hb:b.im≠0) (n:ℕ) :((n:J)+1/2)^2-b^2≠0:=by
 intro d;have a:(((n:J)+1/2)-b)*(((n:J)+1/2)+b)=0:=by linear_combination d
 rcases mul_eq_zero.mp a with h | h
 · have:=ZP Complex.im h;simp at this;exact hb this
 · have:=ZP Complex.im h;simp at this;exact hb this
lemma zk {b:J} (hb:b.im≠0) (k:ℕ) (g:1<=k) :‖qw k b‖<=(8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖+16*‖b‖^2 / |b.im| ^2)*(k:D):=by
 have f:0 < |b.im|:=abs_pos.mpr hb;have h:(1:D)<=(k:D):=by exact_mod_cast g
 have a:∀ r:D,|b.im| ^2<=‖(r:J)^2-b^2‖:=fun r=>by
  rw [show (r:J)^2-b^2=((r:J)-b)*((r:J)+b) by ring,X5,sq];have i : |b.im| <=‖(r:J)-b‖:=by have:=Z1 ((r:J)-b);simp at this;exact this
  have l : |b.im| <=‖(r:J)+b‖:=by have:=Z1 ((r:J)+b);simp at this;exact this
  exact ZZ i l (Xh _) (ZW _)
 have A:‖∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2))‖<=(2*‖b‖^2 / |b.im| ^2)*(k:D):=by
  calc _<=∑ j∈Icc 1 (k-1),‖2*b^2/((j:J)*((j:J)^2-b^2))‖:=norm_sum_le _ _
   _<=∑ _j∈Icc 1 (k-1),(2*‖b‖^2 / |b.im| ^2):=Finset.sum_le_sum fun j y=>by
         have F:(1:D)<=(j:D):=(by exact_mod_cast (Zy.mp y).1);have d:=a (j:D);simp only [Zb] at d;rw [X7,X5,X5,X6,o,XP];exact X1 (by positivity) (by positivity) (by nlinarith)
   _=((Icc 1 (k-1)).card:D)*(2*‖b‖^2 / |b.im| ^2):=by rw [sum_const,nsmul_eq_mul]
   _<=(k:D)*(2*‖b‖^2 / |b.im| ^2):=
         ZY (by exact_mod_cast (show (Icc 1 (k-1)).card<=k by rw [Nat.card_Icc];omega)) (by positivity)
   _=(2*‖b‖^2 / |b.im| ^2)*(k:D):=by ring
 have G:‖∑ j∈range k,2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2))‖<=(4*‖b‖^2 / |b.im| ^2)*(k:D):=by
  calc _<=∑ j∈range k,‖2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2))‖:=norm_sum_le _ _
   _<=∑ _j∈range k,(4*‖b‖^2 / |b.im| ^2):=Finset.sum_le_sum fun j _=>by
         have m:(1/2:D)<=‖(j:J)+1/2‖:=by
          rw [show (j:J)+1/2=(((j:D)+1/2:D):J) by push_cast;ring,T,Z,Xi (by linarith [cast_nonneg (α:=D) j])]
          linarith [cast_nonneg (α:=D) j]
         have d:=a ((j:D)+1/2);push_cast at d;rw [X7,X5,X5,X6,XP]
         exact (X1 (by positivity) (by positivity)
          (ZZ m d (Xn _) (ZW _))).trans_eq (by field_simp;ring)
   _=(k:D)*(4*‖b‖^2 / |b.im| ^2):=by rw [sum_const,Finset.card_range,nsmul_eq_mul]
   _=(4*‖b‖^2 / |b.im| ^2)*(k:D):=by ring
 unfold qw;have i:‖8*(Real.log 2:J)‖=8* |Real.log 2|:=by rw [X5,T,Z,XR]
 have l:‖14*((H (2*k) 1:J)-(H k 1:J))‖<=28:=by
  rw [show (H (2*k) 1:J)-(H k 1:J)=((H (2*k) 1-H k 1:D):J) by push_cast;ring,X5,XW,T,Z]
  linarith [z9 k g]
 have N:‖(7:J)/(k:J)‖<=7:=by rw [X7,XX,o];exact Xf (by norm_num) h
 have Q:=X9 (8*(Real.log 2:J)-14*((H (2*k) 1:J)-(H k 1:J))-7/(k:J)+4*(-qe b+∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2))))
  (-qf b+∑ j∈range k,2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)))
 have q:=X8 (8*(Real.log 2:J)-14*((H (2*k) 1:J)-(H k 1:J))-7/(k:J))
  (4*(-qe b+∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2))))
 have R:=X9 (8*(Real.log 2:J)-14*((H (2*k) 1:J)-(H k 1:J))) (7/(k:J));have U:=X9 (8*(Real.log 2:J)) (14*((H (2*k) 1:J)-(H k 1:J)));have s:=X8 (-qe b) (∑ j∈Icc 1 (k-1),2*b^2/((j:J)*((j:J)^2-b^2)));have t:=X8 (-qf b) (∑ j∈range k,2*b^2/(((j:J)+1/2)*(((j:J)+1/2)^2-b^2)));rw [X5,XQ] at q;rw [Xb] at s t;have e:0<=8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖:=by positivity
 have n:8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖<=(8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖)*(k:D):=by nlinarith
 have p:0<=‖b‖^2 / |b.im| ^2*(k:D):=by positivity
 have M:(8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖+16*‖b‖^2 / |b.im| ^2)*(k:D)=(8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖)*(k:D)+16*(‖b‖^2 / |b.im| ^2*(k:D)):=by ring
 have v:2*‖b‖^2 / |b.im| ^2*(k:D)=2*(‖b‖^2 / |b.im| ^2*(k:D)):=by ring
 have x:4*‖b‖^2 / |b.im| ^2*(k:D)=4*(‖b‖^2 / |b.im| ^2*(k:D)):=by ring
 linarith
lemma ym {b:J} (hb:b.im≠0) (r:D):b≠(r:J):=by intro h;apply hb;rw [h];simp
lemma yd {b:J} (hb:b.im≠0) :Summable (fun k:ℕ=>M6 (k+1) b)∧Summable (fun k:ℕ=>qt (k+1) b)∧Tendsto (fun N:ℕ=>G6 (N+1) b) atTop (nhds 0)∧Tendsto (fun N:ℕ=>K2 (N+1) b) atTop (nhds 0):=by
 set R:D:=max ‖b‖ 1;set a:ℕ:=⌈2*R⌉₊+2;have vg:0 < R:=ZS XL (ZV _ _);have vh:2*R+1<=(a:D):=by dsimp only [a];push_cast;linarith [Nat.le_ceil (2*R)]
 set m:ℕ->D:=fun j=>‖1-b^2/(j:J)^2‖^4;set i:ℕ->D:=fun j=>‖1-4*b^2/(2*(j:J)+1)^2‖
 have n:∀ j:ℕ,a<=j->m j/i j<=4:=fun j hj=>by
  have vm:2*R<=(j:D):=by have:(a:D)<=(j:D):=(by exact_mod_cast hj);linarith
  have vr:‖b‖<=R:=ZU _ _
  have s:m j<=(5/4:D)^4:=X0 (ZW _) ((X9 _ _).trans (by
    simp [norm_pow];have:‖b‖^2/(j:D)^2<=1/4:=by rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)];nlinarith [norm_nonneg b]
    linarith)) 4
  have v7:(3/4:D)<=i j:=by
    have v8:=Xa (1:J) (4*b^2/(2*(j:J)+1)^2);have p:‖2*(j:J)+1‖=2*(j:D)+1:=by rw [show 2*(j:J)+1=((2*(j:D)+1:D):J) by push_cast;ring,T,Z,Xi (by linarith)]
    have vi:‖4*b^2/(2*(j:J)+1)^2‖<=1/4:=by rw [X7,X5,X6,X6,p,XQ,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [ZW b]
    simp only [Xc] at v8;dsimp only [i];linarith
  exact (X3 (by positivity) s (by norm_num) v7).trans (by norm_num)
 have t:∃ U:D,0<=U∧∀ k:ℕ,1<=k->‖qz k b‖<=U*(1/16:D)^k:=by
  let e:D:=(∏ j∈Icc 1 (a-1),m j)/(∏ j∈range a,i j);let W:D:=max (128*e) (∑ k∈range (a+1),‖qz k b‖*(16:D)^k);refine ⟨W,by positivity,fun k Q=>?_⟩
  by_cases hkN:k<=a
  · have v9:‖qz k b‖*(16:D)^k<=W:=
     (single_le_sum (f:=fun j=>‖qz j b‖*(16:D)^j) (fun _ _=>by positivity)
      (Zz.mpr (by omega))).trans (ZV _ _)
    exact (X2 v9 (by positivity:(0:D)<=(16:D)^k)).trans_eq
     (by rw [one_div,inv_pow,Xy]) |> fun h=>
     (show ‖qz k b‖=‖qz k b‖*(16:D)^k/(16:D)^k by field_simp [(by positivity:(16:D)^k≠0)]).trans_le h
  · push Not at hkN;unfold qz
    rw [X7,X5,X7,X5,X6,X6,X6,o,o,XT,Xd,Xd];simp_rw [X6];change _*(∏ j∈Icc 1 (k-1),m j)/(∏ j∈range k,i j)<=_;rw [show Icc 1 (k-1)=Icc 1 (a-1) ∪ Icc a (k-1) by ext j;simp only [Zy,mem_union];omega,prod_union (disjoint_left.mpr fun j M F=>by rw [Zy] at M F;omega),show range k=range a ∪ Icc a (k-1) by ext j;simp only [Zz,Zy,mem_union];omega,prod_union (disjoint_left.mpr fun j M F=>by rw [Zz] at M;rw [Zy] at F;omega)]
    rw [show 256^k/((k:D)^7*↑((2*k).choose k)^7)*((∏ j∈Icc 1 (a-1),m j)*∏ j∈Icc a (k-1),m j) / ((∏ j∈range a,i j)*∏ j∈Icc a (k-1),i j)=(256^k/((k:D)^7*↑((2*k).choose k)^7))*e*(∏ j∈Icc a (k-1),m j/i j) by
      dsimp only [e];rw [prod_div_distrib];simp only [Xy,mul_inv];ring]
    have v2:(∏ j∈Icc a (k-1),m j/i j)<=(4:D)^k:=
     (Xt (fun _ _=>by positivity) fun j hj=>n j (Zy.mp hj).1).trans
      (by rw [prod_const];exact X4 (by norm_num) (by rw [Nat.card_Icc];omega))
    have F:=ZZ (ZY (yK Q) (show 0<=e by dsimp only [e];positivity))
     v2 (Xu fun _ _=>by positivity) (by positivity)
    exact (F.trans_eq (by rw [show (1/16:D)^k=(4:D)^k/(64:D)^k by rw [← XH];norm_num];ring)).trans
     (ZY (ZU _ _) (by positivity))
 obtain ⟨U,vx,l⟩:=t;set Y:D:=8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖+16*‖b‖^2 / |b.im| ^2;have vs:0<=Y:=by positivity
 have v:∀ k:ℕ,1<=k->‖qw k b‖<=Y*(k:D):=fun k Q=>zk hb k Q;have G:0 < |b.im|:=abs_pos.mpr hb
 have x:∀ k:ℕ,2* |b.im| <=‖2*(k:J)-2-2*b‖:=fun k=>by
  have:=Z1 (2*(k:J)-2-2*b)
  simp only [Zh,Zj,Complex.re_ofNat,Complex.im_ofNat,Zq,Zr,zero_mul,XA,XC,XD,zero_sub,Xl,Xk,Xi (by norm_num:(0:D) < 2)] at this;exact this
 set CG:D:=‖b‖^4*U*1024*(1+‖b‖)*(2*‖b‖+1)/(2* |b.im|)^4
 have y:∀ k:ℕ,1<=k->‖G6 k b‖<=CG*(k:D)^6*(1/16:D)^k:=fun k Q=>by
  have q:(1:D)<=(k:D):=(by exact_mod_cast Q);unfold G6;rw [X5,X5,X6,X7,X5,X5,X5,X6,X6,show ‖(1024:J)‖=1024 by norm_num];have vj:‖(k:J)-1/2‖<=(k:D):=by rw [show (k:J)-1/2=(((k:D)-1/2:D):J) by push_cast;ring,T,Z,Xi (by linarith)];linarith
  have va:‖(k:J)-1/2-b‖<=(1+‖b‖)*(k:D):=
    (X9 _ _).trans (by nlinarith [ZW b])
  have vb:‖2*b+1‖<=2*‖b‖+1:=(X8 _ _).trans (by simp)
  have s:=ZZ (ZZ (ZX (X0 (ZW _) vj 5) (by norm_num:(0:D)<=1024))
    va (ZW _) (by positivity)) vb (ZW _) (by positivity)
  have v4:1024*‖(k:J)-1/2‖^5*‖(k:J)-1/2-b‖*‖2*b+1‖/‖2*(k:J)-2-2*b‖^4<=(1024*(1+‖b‖)*(2*‖b‖+1)/(2* |b.im|)^4)*(k:D)^6:=
    (X3 (by positivity) s (by positivity) (X0 (by positivity) (x k) 4)).trans_eq (by ring)
  exact (ZZ (ZX (l k Q) (by positivity:(0:D)<=‖b‖^4)) v4 (by positivity) (by positivity)).trans_eq
    (by dsimp only [CG];ring)
 have g:∀ (d:ℕ) (C:D) (f:ℕ->J),(∀ k,‖f k‖<=C*((k+1:ℕ):D)^d*(1/16:D)^(k+1))->Summable f:=
  fun d C f hf=>ZN ((summable_pow_mul_geom (r:=1/16) (by norm_num) (by norm_num) d).mul_left (C*(1/16:D)))
    fun k=>(hf k).trans_eq (by rw [pow_succ];ring)
 have A:∀ k:ℕ,‖qU (k+1) b‖<=(52+8*‖b‖^2+‖b‖^4)*((k+1:ℕ):D)^3:=fun k=>by
  have:=KV (k:=k+1) (by omega) b
  have q:(1:D)<=((k+1:ℕ):D):=(by exact_mod_cast (show 1<=k+1 by omega));have vn:((k+1:ℕ):D)<=((k+1:ℕ):D)^2:=by nlinarith
  have vo:((k+1:ℕ):D)<=((k+1:ℕ):D)^3:=(by nlinarith);have vt:(1:D)<=((k+1:ℕ):D)^3:=Xe q;nlinarith [Xn ‖b‖,Xo (ZW b) 4]
 have v5:Summable (fun k:ℕ=>M6 (k+1) b):=g 3 (U*(52+8*‖b‖^2+‖b‖^4)) _ fun k=>by
  unfold M6;rw [X5];exact (ZZ (l (k+1) (by omega)) (A k) (ZW _) (by positivity)).trans_eq (by ring)
 have v0:Summable (fun k:ℕ=>qt (k+1) b):=
  g 4 (U*((52+8*‖b‖^2+‖b‖^4)*Y+(115+6*‖b‖^2+‖b‖^4))) _ fun k=>by
    unfold qt;rw [X5];have q:(1:D)<=((k+1:ℕ):D):=by exact_mod_cast (show 1<=k+1 by omega)
    have vk:‖qR (k+1) b‖<=(115+6*‖b‖^2+‖b‖^4)*((k+1:ℕ):D)^4:=by
     have:=zt (k:=k+1) (by omega) b
     have vu:(1:D)<=((k+1:ℕ):D)^2:=Xe q;have vp:((k+1:ℕ):D)^2<=((k+1:ℕ):D)^4:=by nlinarith
     have vv:(1:D)<=((k+1:ℕ):D)^4:=Xe q;nlinarith [Xn ‖b‖,Xo (ZW b) 4]
    have vl:‖qU (k+1) b*qw (k+1) b+qR (k+1) b‖<=((52+8*‖b‖^2+‖b‖^4)*Y+(115+6*‖b‖^2+‖b‖^4))*((k+1:ℕ):D)^4:=by
     have M:‖qU (k+1) b*qw (k+1) b+qR (k+1) b‖<=‖qU (k+1) b‖*‖qw (k+1) b‖+‖qR (k+1) b‖:=by refine (X8 _ _).trans ?_;rw [X5]
     exact M.trans ((ZT (ZZ (A k) (v (k+1) (by omega)) (ZW _) (by positivity)) vk).trans_eq (by ring))
    exact (ZZ (l (k+1) (by omega)) vl (ZW _) (by positivity)).trans_eq (by ring)
 have vc:Tendsto (fun N:ℕ=>G6 (N+1) b) atTop (nhds 0):=
  (g 6 CG _ fun N=>y (N+1) (by omega)).tendsto_atTop_zero
 have v6:Tendsto (fun N:ℕ=>K2 (N+1) b) atTop (nhds 0):=by
  let Cf:D:=Y+10+1 / |b.im| +4 / |b.im|
  refine (g 7 (CG*Cf) _ fun N=>?_).tendsto_atTop_zero;have vw:(1:D)<=((N+1:ℕ):D):=by exact_mod_cast (show 1<=N+1 by omega)
  unfold K2;rw [X5]
  have M:‖(5:J)/(((N+1:ℕ):J)-1/2)‖<=10:=by
    have v1:(1/2:D)<=‖((N+1:ℕ):J)-1/2‖:=by rw [show ((N+1:ℕ):J)-1/2=((((N+1:ℕ):D)-1/2:D):J) by push_cast;ring,T,Z,Xi (by linarith)];linarith
    rw [X7,XY];exact (X1 (by norm_num) (by norm_num) v1).trans (by norm_num)
  have F:‖(1:J)/(((N+1:ℕ):J)-1/2-b)‖<=1 / |b.im|:=by
    have v1 : |b.im| <=‖((N+1:ℕ):J)-1/2-b‖:=by
     have:=Z1 (((N+1:ℕ):J)-1/2-b)
     simp only [Zh,Zr,Zt,Zl,zero_div,XD,zero_sub,Xl] at this;exact this
    rw [X7,Xc];exact X1 XM G v1
  have h3:‖(8:J)/(2*((N+1:ℕ):J)-2-2*b)‖<=4 / |b.im|:=by rw [X7,XR];exact (X1 (by norm_num) (by positivity) (x (N+1))).trans_eq (by field_simp;ring)
  have ve:‖qw (N+1) b+5/(((N+1:ℕ):J)-1/2)+1/(((N+1:ℕ):J)-1/2-b)-8/(2*((N+1:ℕ):J)-2-2*b)‖<=Cf*((N+1:ℕ):D):=by have t1:=X9 (qw (N+1) b+5/(((N+1:ℕ):J)-1/2)+1/(((N+1:ℕ):J)-1/2-b)) (8/(2*((N+1:ℕ):J)-2-2*b));have t2:=X8 (qw (N+1) b+5/(((N+1:ℕ):J)-1/2)) (1/(((N+1:ℕ):J)-1/2-b));have t3:=X8 (qw (N+1) b) (5/(((N+1:ℕ):J)-1/2));have hL:=v (N+1) (by omega);dsimp only [Cf];nlinarith [show (0:D)<=10+1 / |b.im| +4 / |b.im| by positivity]
  exact (ZZ (y (N+1) (by omega)) ve (ZW _) (by positivity)).trans_eq (by ring)
 exact ⟨v5,v0,vc,v6⟩
lemma KW {b:J} (hb:b.im≠0) :qu b=Complex.cos (π*b)*(∑' k:ℕ,b^4*M6 (k+1) b) - (1-Complex.cos (π*b))^2/2:=by
 have a:b≠1/2:=by simpa using ym hb (1/2)
 have d:b≠-(1/2):=by have:=ym hb (-(1/2));simpa using this
 unfold qu;rw [← tsum_mul_left];congr 1;congr 1;ext k;unfold M6;have e:=KI (k:=k+1) (by omega) a d;linear_combination -(b^4*qU (k+1) b)*e
lemma za {b:J} (hb:b.im≠0) :qC b=Complex.cos (π*b)*((∑' k:ℕ,-2*b^4*qt (k+1) b)-(-8*qf (b/2)+2*qf b)):=by
 have h:b≠1/2:=by simpa using ym hb (1/2)
 have i:b≠-(1/2):=by have:=ym hb (-(1/2));simpa using this
 have e:=yN hb;have d:=qB hb;have j:(b/2).im≠0:=by simp [hb]
 have a:=qB j;have l:=(yd hb).2.1.mul_left (-2*b^4);have f:=l.tsum_eq_zero_add;rw [f];have g:(∑' k:ℕ,-2*b^4*qA (k+2) b)=Complex.cos (π*b)*(∑' k:ℕ,-2*b^4*qt (k+1+1) b):=by rw [← tsum_mul_left];congr 1;ext k;rw [show k+1+1=k+2 by omega,← zM (by omega) h i e d];ring
 unfold qC;rw [g,← Rj h i e d a];ring
lemma uh {f g:ℕ->J->J} {b:J}
  (j:Summable (fun k:ℕ=>f (k+1) b))
  (_hs1:Summable (fun k:ℕ=>f (k+1) (b+1)))
  (l:Summable (fun k:ℕ=>f (k+1) (b+2)))
  (a:∀ k:ℕ,1<=k->f k (b+1)+f k b=g (k+1) b-g k b)
  (d:∀ k:ℕ,1<=k->f k (b+2)+f k (b+1)=g (k+1) (b+1)-g k (b+1))
  (m:Tendsto (fun N:ℕ=>g (N+1) b) atTop (nhds 0))
  (n:Tendsto (fun N:ℕ=>g (N+1) (b+1)) atTop (nhds 0)) :
  (∑' k:ℕ,f (k+1) (b+2))-(∑' k:ℕ,f (k+1) b)=g 1 b-g 1 (b+1):=by
 have e:HasSum (fun k:ℕ=>f (k+1) (b+2)-f (k+1) b)
   ((∑' k:ℕ,f (k+1) (b+2))-(∑' k:ℕ,f (k+1) b)):=l.hasSum.sub j.hasSum
 have h:∀ k:ℕ,f (k+1) (b+2)-f (k+1) b=(g (k+2) (b+1)-g (k+2) b)-(g (k+1) (b+1)-g (k+1) b):=fun k=>by
  have p:=d (k+1) (by omega);have hb:=a (k+1) (by omega);linear_combination p-hb
 have q:=e.tendsto_sum_nat.congr fun N=>Xr rfl fun k _=>h k
 have r:Tendsto (fun N:ℕ=>∑ k∈range N,((g (k+2) (b+1)-g (k+2) b)-(g (k+1) (b+1)-g (k+1) b)))
   atTop (nhds ((0-0)-(g 1 (b+1)-g 1 b))):=by
  have i:∀ N:ℕ,(∑ k∈range N,((g (k+2) (b+1)-g (k+2) b)-(g (k+1) (b+1)-g (k+1) b)))=(g (N+1) (b+1)-g (N+1) b)-(g 1 (b+1)-g 1 b):=fun N=>by
   simpa using Finset.sum_range_sub (fun k=>g (k+1) (b+1)-g (k+1) b) N
  simp_rw [i];exact (n.sub m).sub tendsto_const_nhds
 rw [Xz q r];ring
lemma eq_of_eq_on_im_ne_zero {f g:J->J} {b:J}
  (l:ContinuousAt f b) (m:ContinuousAt g b)
  (j:∀ w:J,w.im≠0->f w=g w):f b=g b:=by
 let a:D:=if 0<=b.im then 1 else -1;let d:ℕ->J:=fun n=>b+((a/((n:D)+1):D):J)*I
 have h:Tendsto d atTop (nhds b):=by
  have i:Tendsto (fun n:ℕ=>((a/((n:D)+1):D):J)) atTop (nhds 0):=by
    have k:Tendsto (fun n:ℕ=>a*((n:D)+1)⁻¹) atTop (nhds (a*0)):=
     tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [XA] at k
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp k).congr fun n=>?_
    simp only [Function.comp_apply,Z8,Complex.ofReal_inv,Z9,Zb,Zd,Xy]
  simpa [d] using tendsto_const_nhds.add (i.mul tendsto_const_nhds)
 have e:∀ n:ℕ,f (d n)=g (d n):=fun n=>by
  apply j;simp only [d,Zf,Zj,Zo,Zp,Zm,Zn,XE,XA,XC];have p:(0:D) < 1/((n:D)+1):=by positivity
  by_cases i:0<=b.im
  · simp only [a,if_pos i];linarith
  · simp only [a,if_neg i];push Not at i;have q:(-1:D)/((n:D)+1) < 0:=by rw [neg_div];linarith
    linarith
 exact Xz (l.tendsto.comp h) ((m.tendsto.comp h).congr fun n=>(e n).symm)
lemma Mv {b:J} (R:-11/10 < b.re) (U:b.re < -9/10) :qu (b+2)=qu b:=by
 have q:∀ w:J,w.im≠0->qu (w+2)=qu w:=by
  intro w i;have l:(w+1).im≠0:=by simpa using i
  have t:(w+2).im≠0:=(by simpa using i);have m:=yd i;have n:=yd l;have s:=yd t
  have p:∀ (u:J),u.im≠0->∀ k:ℕ,1<=k->(u+1)^4*M6 k (u+1)+u^4*M6 k u=G6 (k+1) u-G6 k u:=by
   intro u e k F
   refine ut F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   · intro j Q;have h:=yN e (j-1);rw [cast_sub (Zy.mp Q).1,cast_one,sub_add_cancel] at h;exact h
   · intro j _;have h:=qB e j;exact fun a=>h (by linear_combination a/4)
   · exact ym e 0
   · exact fun a=>e (by have:=ZP Complex.im a;simp at this;exact this)
   · exact fun a=>e (by have:=ZP Complex.im a;simp at this;exact this)
   · exact fun a=>e (by have:=ZP Complex.im a;simp at this;exact this)
   · exact fun a=>e (by have:=ZP Complex.im a;simp at this;exact this)
   · exact fun a=>e (by have:=ZP Complex.im a;simp at this;exact this)
  have r:=uh (f:=fun k u=>u^4*M6 k u) (g:=G6) (b:=w)
   (m.1.mul_left (w^4)) (n.1.mul_left ((w+1)^4)) (s.1.mul_left ((w+2)^4))
   (p w i) (fun k F=>by
     have h:=p (w+1) l k F
     rwa [show w+1+1=w+2 by ring] at h)
   m.2.2.1 n.2.2.1
  have v:G6 1 w=2:=S9 (ym i 0) (by
   have h:=qB i 0;simp at h;exact fun a=>h (by linear_combination a/4))
  have x:G6 1 (w+1)=2:=S9 (ym l 0) (by
   have h:=qB l 0;simp at h;exact fun a=>h (by linear_combination a/4))
  rw [v,x,sub_self] at r;have y:Complex.cos ((π:J)*(w+2))=Complex.cos ((π:J)*w):=by rw [show (π:J)*(w+2)=(π:J)*w+2*(π:J) by ring,Complex.cos_add_two_pi]
  rw [KW t,KW i,y,sub_eq_zero.mp r]
 set S:Set J:={z:J | |z.re| < 11/10};have d:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD;have G:b∈S:=by simp only [S,ZH,abs_lt];constructor <;> linarith
 have A:b+2∈S:=by simp only [S,ZH,Ze,Complex.re_ofNat,abs_lt];constructor <;> linarith
 have M:ContinuousAt (fun z=>qu (z+2)) b:=
  ContinuousAt.comp (g:=qu) (f:=fun z:J=>z+2)
   (K4.differentiableAt (d.mem_nhds A)).continuousAt
   (continuous_id.add ZD).continuousAt
 have N:ContinuousAt qu b:=
  (K4.differentiableAt (d.mem_nhds G)).continuousAt
 exact eq_of_eq_on_im_ne_zero M N q
lemma ML {b:J} (Y:-11/10 < b.re) (h2:b.re < -9/10) :qC (b+2)=qC b:=by
 have q:∀ w:J,w.im≠0->qC (w+2)=qC w:=by
  intro w d;have e:(w+1).im≠0:=by simpa using d
  have t:(w+2).im≠0:=(by simpa using d);have y:(w/2).im≠0:=by simp [d]
  have F:(w/2+1).im≠0:=(by simpa using y);have l:=yd d;have m:=yd e;have v:=yd t
  have n:∀ (u:J),u.im≠0->∀ k:ℕ,1<=k->(u+1)^4*qt k (u+1)+u^4*qt k u=K2 (k+1) u-K2 k u:=by
   intro u s k W;have A:(u+1).im≠0:=by simpa using s
   exact uU W (yN s) (yN A)
    (qB s) (qB A) (ym s 0)
    (fun a=>s (by have:=ZP Complex.im a;simp at this;exact this))
    (fun a=>s (by have:=ZP Complex.im a;simp at this;exact this))
  have G:=uh (f:=fun k u=>u^4*qt k u) (g:=K2) (b:=w)
   (l.2.1.mul_left (w^4)) (m.2.1.mul_left ((w+1)^4)) (v.2.1.mul_left ((w+2)^4))
   (n w d) (fun k W=>by
    have h:=n (w+1) e k W
    rwa [show w+1+1=w+2 by ring] at h)
   l.2.2.2 m.2.2.2
  have v1:2*(K2 1 (w+1)-K2 1 w)=32/(w+1)-4/(w+3/2)-4/(w+1/2):=
   RF (yN d) (yN e)
    (qB d) (qB e) (ym d 0)
    (fun a=>d (by have:=ZP Complex.im a;simp at this;exact this))
    (fun a=>d (by have:=ZP Complex.im a;simp at this;exact this))
  have j:qf ((w+2)/2)-qf (w/2)=-(4/(w+1)):=by
   have M:(w+2)/2=w/2+1:=by ring
   rw [M,zp (fun a=>d (by have:=ZP Complex.im a;simp at this;exact this))
    (qB y) (qB F)]
   have p:w+1≠0:=fun a=>d (by have:=ZP Complex.im a;simp at this;exact this)
   have x:w/2+1/2≠0:=fun a=>p (by linear_combination 2*a);rw [neg_inj,div_eq_div_iff x p];ring
  have N:qf (w+1)-qf w=-(2/(w+1/2)):=
   zp (fun a=>d (by have:=ZP Complex.im a;simp at this;exact this))
    (qB d) (qB e)
  have Q:qf (w+2)-qf (w+1)=-(2/(w+3/2)):=by
   have h:=zp (u:=w+1)
    (fun a=>d (by have:=ZP Complex.im a;simp at this;exact this))
    (qB e) (by simpa [add_assoc,one_add_one_eq_two] using qB t)
   have Y:w+1+1=w+2:=(by ring);have h2:w+1+1/2=w+3/2:=by ring
   rw [Y,h2] at h;exact h
  have r:(∑' k:ℕ,-2*(w+2)^4*qt (k+1) (w+2)) - (∑' k:ℕ,-2*w^4*qt (k+1) w)=(-8*qf ((w+2)/2)+2*qf (w+2))-(-8*qf (w/2)+2*qf w):=by
   have v2:(∑' k:ℕ,-2*(w+2)^4*qt (k+1) (w+2))=(-2:J)*(∑' k:ℕ,(w+2)^4*qt (k+1) (w+2)):=by rw [← tsum_mul_left];congr 1;ext k;ring
   have v3:(∑' k:ℕ,-2*w^4*qt (k+1) w)=(-2:J)*(∑' k:ℕ,w^4*qt (k+1) w):=by rw [← tsum_mul_left];congr 1;ext k;ring
   rw [v2,v3];linear_combination -2*G+v1+8*j-2*N-2*Q
  have R:Complex.cos ((π:J)*(w+2))=Complex.cos ((π:J)*w):=(by rw [show (π:J)*(w+2)=(π:J)*w+2*(π:J) by ring,Complex.cos_add_two_pi]);rw [za t,za d,R];congr 1;linear_combination r
 set S:Set J:={z:J | |z.re| < 11/10};have i:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD;have v4:b∈S:=by simp only [S,ZH,abs_lt];constructor <;> linarith
 have U:b+2∈S:=by simp only [S,ZH,Ze,Complex.re_ofNat,abs_lt];constructor <;> linarith
 have v5:ContinuousAt (fun z=>qC (z+2)) b:=
  ContinuousAt.comp (g:=qC) (f:=fun z:J=>z+2)
   (K9.differentiableAt (i.mem_nhds U)).continuousAt
   (continuous_id.add ZD).continuousAt
 have v6:ContinuousAt qC b:=
  (K9.differentiableAt (i.mem_nhds v4)).continuousAt
 exact eq_of_eq_on_im_ne_zero v5 v6 q
lemma Mw (b:J) :‖Complex.cos ((π:J)*b)‖<=rexp (π* |b.im|):=by
 rw [Complex.cos]
 have a:‖Complex.exp ((π:J)*b*I)‖<=rexp (π* |b.im|):=by
  rw [Z7];apply Real.exp_le_exp.mpr;simp only [Zi,Zj,Zo,Zp,Zm,Zn,XA,XD,XE,zero_mul,XC,zero_sub]
  have:=neg_le_abs b.im
  nlinarith [Zu]
 have d:‖Complex.exp (-((π:J)*b)*I)‖<=rexp (π* |b.im|):=by
  rw [Z7];apply Real.exp_le_exp.mpr;simp only [Zi,Zj,Complex.neg_re,Complex.neg_im,Zo,Zp,Zm,Zn,XA,XD,XE,zero_mul,XC,zero_sub,neg_neg]
  have:=le_abs_self b.im
  nlinarith [Zu]
 calc ‖(Complex.exp ((π:J)*b*I)+Complex.exp (-((π:J)*b)*I))/2‖
   =‖Complex.exp ((π:J)*b*I)+Complex.exp (-((π:J)*b)*I)‖/2:=by rw [X7,XP]
  _<=(‖Complex.exp ((π:J)*b*I)‖+‖Complex.exp (-((π:J)*b)*I)‖)/2:=
        X2 (X8 _ _) (by norm_num)
  _<=(rexp (π* |b.im|)+rexp (π* |b.im|))/2:=by linarith
  _=rexp (π* |b.im|):=by ring
lemma zu (d:ℕ) :∃ C:D,0<=C∧∀ M:ℕ,Summable (fun k:ℕ=>((k+1:ℕ):D)^d*(1/2:D)^(k-M))∧(∑' k:ℕ,((k+1:ℕ):D)^d*(1/2:D)^(k-M))<=C*((M:D)+1)^(d+1):=by
 have n:Summable (fun m:ℕ=>((m+1:ℕ):D)^d*(1/2:D)^m):=
  summable_pow_mul_geom (r:=1/2) (by norm_num) (by norm_num) d
 have p:Summable (fun m:ℕ=>(1/2:D)^m):=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)
 have j:(∑' m:ℕ,(1/2:D)^m)=2:=by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num
 set l:D:=∑' m:ℕ,((m+1:ℕ):D)^d*(1/2:D)^m;have q:0<=l:=Xw fun _=>by positivity
 refine ⟨1+(2:D)^d*(2+l),by positivity,fun M=>?_⟩;have s:(1:D)<=(M:D)+1:=by linarith [cast_nonneg (α:=D) M]
 have f:∀ m:ℕ,((m+M+1:ℕ):D)^d<=(2:D)^d*(((M:D)+1)^d+((m+1:ℕ):D)^d):=fun m=>by
  have g:((m+M+1:ℕ):D)<=2*max ((M:D)+1) ((m+1:ℕ):D):=by push_cast;linarith [ZU ((M:D)+1) ((m:D)+1),ZV ((M:D)+1) ((m:D)+1)]
  calc ((m+M+1:ℕ):D)^d
    <=(2*max ((M:D)+1) ((m+1:ℕ):D))^d:=X0 (by positivity) g d
   _=(2:D)^d*(max ((M:D)+1) ((m+1:ℕ):D))^d:=XG _ _ _
   _<=(2:D)^d*(((M:D)+1)^d+((m+1:ℕ):D)^d):=by
         refine ZX ?_ (by positivity);rcases le_total ((M:D)+1) ((m+1:ℕ):D) with h | h
         · rw [max_eq_right h];linarith [Xo (show (0:D)<=(M:D)+1 by positivity) d]
         · rw [max_eq_left h];linarith [Xo (show (0:D)<=((m+1:ℕ):D) by positivity) d]
 have e:Summable (fun m:ℕ=>
   (2:D)^d*(((M:D)+1)^d*(1/2:D)^m+((m+1:ℕ):D)^d*(1/2:D)^m)):=
  ((p.mul_left (((M:D)+1)^d)).add n).mul_left ((2:D)^d)
 have a:Summable (fun m:ℕ=>((m+M+1:ℕ):D)^d*(1/2:D)^(m+M-M)):=by
  refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun m=>?_) e;rw [Nat.add_sub_cancel]
  have:=ZY (f m) (by positivity:(0:D)<=(1/2:D)^m)
  linarith
 have i:Summable (fun k:ℕ=>((k+1:ℕ):D)^d*(1/2:D)^(k-M)):=
  (summable_nat_add_iff M).mp a
 refine ⟨i,?_⟩;rw [← i.sum_add_tsum_nat_add M]
 have v:(∑ k∈range M,((k+1:ℕ):D)^d*(1/2:D)^(k-M))<=((M:D)+1)^(d+1):=by
  calc _<=∑ _k∈range M,((M:D)+1)^d:=by
         refine Finset.sum_le_sum fun k y=>?_
         have t:k < M:=Zz.mp y;rw [Nat.sub_eq_zero_of_le t.le,pow_zero,XE];exact X0 (by positivity) (by exact_mod_cast (show k+1<=M+1 by omega)) d
   _=(M:D)*((M:D)+1)^d:=by rw [sum_const,Finset.card_range,nsmul_eq_mul]
   _<=((M:D)+1)*((M:D)+1)^d:=ZY (by linarith) (by positivity)
   _=((M:D)+1)^(d+1):=by rw [pow_succ']
 have x:(∑' m:ℕ,((m+M+1:ℕ):D)^d*(1/2:D)^(m+M-M))<=(2:D)^d*(2+l)*((M:D)+1)^(d+1):=by
  have g:=ZO (fun m=>by
   rw [Nat.add_sub_cancel]
   have:=ZY (f m) (by positivity:(0:D)<=(1/2:D)^m)
   linarith) a e
  rw [tsum_mul_left,Summable.tsum_add (p.mul_left _) n,tsum_mul_left,j] at g;have A:(1:D)<=((M:D)+1)^(d+1):=Xe s;have F:((M:D)+1)^d<=((M:D)+1)^(d+1):=by rw [pow_succ];nlinarith [Xo (show (0:D)<=(M:D)+1 by positivity) d]
  calc _<=(2:D)^d*(((M:D)+1)^d*2+l):=g
   _<=(2:D)^d*(((M:D)+1)^(d+1)*2+l*((M:D)+1)^(d+1)):=by refine ZX ?_ (by positivity);nlinarith
   _=(2:D)^d*(2+l)*((M:D)+1)^(d+1):=by ring
 linarith
lemma Mx {k:ℕ} (a:1<=k) {t:D} (h:1<= |t|) {b:J} (hb:‖b‖<=2* |t|) :‖qU k b‖<=100* |t| ^4*(k:D)^3:=by
 have j:=KV a b;have d:(1:D)<=(k:D):=by exact_mod_cast a
 have l:(1:D)<=(k:D)^3:=Xe d;have m:(k:D)<=(k:D)^2:=by nlinarith
 have n:(k:D)<=(k:D)^3:=by nlinarith
 have p:(1:D)<= |t| ^4:=Xe h;have i : |t| ^2<= |t| ^4:=by nlinarith [Xn |t|]
 have q:‖b‖^2<=4* |t| ^2:=by nlinarith [ZW b]
 have r:‖b‖^4<=16* |t| ^4:=by
  calc ‖b‖^4<=(2* |t|)^4:=X0 (ZW _) hb 4
   _=16* |t| ^4:=by ring
 have e:52*(k:D)^3<=52* |t| ^4*(k:D)^3:=by nlinarith [Xo (show (0:D)<=(k:D) by positivity) 3]
 have f:8*(k:D)*‖b‖^2<=32* |t| ^4*(k:D)^3:=by
  calc 8*(k:D)*‖b‖^2<=8*(k:D)^3*(4* |t| ^4):=
         ZZ (by linarith) (by linarith) (Xn _) (by positivity)
   _=32* |t| ^4*(k:D)^3:=by ring
 have g:‖b‖^4<=16* |t| ^4*(k:D)^3:=by nlinarith [Xo (Xh t) 4]
 linarith
lemma RH {k:ℕ} (e:1<=k) {t:D} (d:1<= |t|) {b:J} (hb:‖b‖<=2* |t|) :‖qR k b‖<=160* |t| ^6*(k:D)^4:=by
 have i:=zt e b;have a:(1:D)<=(k:D):=by exact_mod_cast e
 have p:(1:D)<=(k:D)^4:=Xe a;have q:(1:D)<=(k:D)^2:=Xe a;have j:(k:D)^2<=(k:D)^4:=by nlinarith
 have l:(1:D)<= |t| ^6:=Xe d
 have m : |t| ^2<= |t| ^6:=by
  have:(1:D)<= |t| ^4:=Xe d
  calc |t| ^2= |t| ^2*1:=(XE _).symm
   _<= |t| ^2* |t| ^4:=ZX this (Xn _)
   _= |t| ^6:=by ring
 have n : |t| ^4<= |t| ^6:=by
  have:(1:D)<= |t| ^2:=Xe d
  calc |t| ^4= |t| ^4*1:=(XE _).symm
   _<= |t| ^4* |t| ^2:=ZX this (by positivity)
   _= |t| ^6:=by ring
 have r:‖b‖^2<=4* |t| ^2:=by nlinarith [ZW b]
 have s:‖b‖^4<=16* |t| ^4:=by
  calc ‖b‖^4<=(2* |t|)^4:=X0 (ZW _) hb 4
   _=16* |t| ^4:=by ring
 have f:115*(k:D)^2<=115* |t| ^6*(k:D)^4:=by
  calc 115*(k:D)^2<=115*(k:D)^4:=by linarith
   _<=115* |t| ^6*(k:D)^4:=by nlinarith [Xo (show (0:D)<=(k:D) by positivity) 4]
 have g:6*‖b‖^2<=24* |t| ^6*(k:D)^4:=by nlinarith [Xo (Xh t) 6]
 have h:‖b‖^4<=16* |t| ^6*(k:D)^4:=by nlinarith [Xo (Xh t) 6]
 nlinarith [Xo (Xh t) 6,Xo (show (0:D)<=(k:D) by positivity) 4]
lemma MM :∃ C:D,∀ s t:D,0<=s->s<=1->1<= |t| ->‖qu ((s:J)+(t:J)*I)‖<=C* |t| ^12*rexp (2*π* |t|):=by
 obtain ⟨i,W,n⟩:=zu 3;set a:D:=1/2*rexp π;have A:0<=a:=by positivity
 refine ⟨16*a*100*i*6^4+2,fun s t r U q=>?_⟩;set b:J:=(s:J)+(t:J)*I;have j:b.im=t:=by simp [b]
 have g:b.im≠0:=by rw [j];intro h;rw [h,abs_zero] at q;linarith
 have d:‖b‖<=2* |t|:=by
  calc ‖b‖<=‖(s:J)‖+‖(t:J)*I‖:=X8 _ _
   _= |s| + |t|:=by simp [Complex.norm_real]
   _<=1+ |t|:=by rw [Xj r];linarith
   _<=2* |t|:=by linarith
 have v:‖Complex.cos ((π:J)*b)‖<=rexp (π* |t|):=by simpa [j] using Mw b
 set M:ℕ:=⌈2*‖b‖⌉₊;have F:(M:D)+1<=6* |t|:=by have v0:(M:D) < 2*‖b‖+1:=Nat.ceil_lt_add_one (by positivity);linarith
 obtain ⟨Y,y⟩:=n M
 have l:‖∑' k:ℕ,b^4*M6 (k+1) b‖<=(16*a*100*i*6^4)* |t| ^12*rexp (π* |t|):=by
  have e:∀ k:ℕ,‖b^4*M6 (k+1) b‖<=(16*a*100* |t| ^8*rexp (π* |t|))*(((k+1:ℕ):D)^3*(1/2:D)^(k-M)):=fun k=>by
   unfold M6;rw [X5,X5,X6]
   have G:‖b‖^4<=16* |t| ^4:=by
    calc ‖b‖^4<=(2* |t|)^4:=X0 (ZW _) d 4
     _=16* |t| ^4:=by ring
   have hM:‖qz (k+1) b‖<=a*rexp (π* |t|)*(1/2:D)^(k-M):=by have h:=ub r U q (k:=k+1) (by omega);simpa only [Nat.add_sub_cancel] using h
   have hP:‖qU (k+1) b‖<=100* |t| ^4*((k+1:ℕ):D)^3:=
    Mx (by omega) q d
   have h1:=ZZ G hM (ZW _) (by positivity);have h2:=ZZ h1 hP (ZW _) (by positivity);rw [← mul_assoc];refine h2.trans_eq ?_;ring
  have hdom:=Y.mul_left (16*a*100* |t| ^8*rexp (π* |t|));have N:=Xv (hdom.of_norm_bounded e).norm;have m:=ZO e (hdom.of_norm_bounded e).norm hdom;rw [tsum_mul_left] at m
  have Q:((M:D)+1)^4<=6^4* |t| ^4:=by
   calc ((M:D)+1)^4<=(6* |t|)^4:=X0 (by positivity) F 4
    _=6^4* |t| ^4:=by ring
  calc ‖∑' k:ℕ,b^4*M6 (k+1) b‖
    <=(16*a*100* |t| ^8*rexp (π* |t|))*(∑' k:ℕ,((k+1:ℕ):D)^3*(1/2:D)^(k-M)):=N.trans m
   _<=(16*a*100* |t| ^8*rexp (π* |t|))*(i*(6^4* |t| ^4)):=by refine ZX (y.trans ?_) (by positivity);exact ZX Q W
   _=(16*a*100*i*6^4)* |t| ^12*rexp (π* |t|):=by ring
 have f:‖(1-Complex.cos ((π:J)*b))^2/2‖<=2* |t| ^12*rexp (2*π* |t|):=by
  have x:(1:D)<=rexp (π* |t|):=Real.one_le_exp (by positivity)
  have R:‖1-Complex.cos ((π:J)*b)‖<=2*rexp (π* |t|):=by
   calc ‖1-Complex.cos ((π:J)*b)‖<=‖(1:J)‖+‖Complex.cos ((π:J)*b)‖:=X9 _ _
    _<=1+rexp (π* |t|):=by rw [Xc];linarith
    _<=2*rexp (π* |t|):=by linarith
  have v5:(1:D)<= |t| ^12:=Xe q;rw [X7,X6,XP]
  calc ‖1-Complex.cos ((π:J)*b)‖^2/2
    <=(2*rexp (π* |t|))^2/2:=
         X2 (X0 (ZW _) R 2) (by norm_num)
   _=2*rexp (2*π* |t|):=by rw [XG,← Real.exp_nat_mul];push_cast;ring_nf
   _<=2* |t| ^12*rexp (2*π* |t|):=by nlinarith [Zx (2*π* |t|)]
 rw [KW g]
 calc ‖Complex.cos ((π:J)*b)*(∑' k:ℕ,b^4*M6 (k+1) b) - (1-Complex.cos ((π:J)*b))^2/2‖
   <=‖Complex.cos ((π:J)*b)‖*‖∑' k:ℕ,b^4*M6 (k+1) b‖+‖(1-Complex.cos ((π:J)*b))^2/2‖:=by refine (X9 _ _).trans ?_;rw [X5]
  _<=rexp (π* |t|)*((16*a*100*i*6^4)* |t| ^12*rexp (π* |t|))+2* |t| ^12*rexp (2*π* |t|):=
        ZT (ZZ v l (ZW _) (by positivity)) f
  _=(16*a*100*i*6^4+2)* |t| ^12*rexp (2*π* |t|):=by
        have p:rexp (π* |t|)*rexp (π* |t|)=rexp (2*π* |t|):=by rw [← Zw];ring_nf
        linear_combination (16*a*100*i*6^4* |t| ^12)*p
lemma Rk {s t:D} (p:0<=s) (y:s<=1) (e:1<= |t|) (k:ℕ) (v:1<=k) :‖qw k ((s:J)+(t:J)*I)‖<=(8* |Real.log 2| +35+32*(∑' n:ℕ,(1:D)/((n:D)+1)^2)+8*(∑' n:ℕ,(1:D)/((n:D)+1/2)^2)+64)* |t| ^2*(k:D):=by
 set b:J:=(s:J)+(t:J)*I;have d:b.im=t:=by simp [b]
 have f:b.im≠0:=by rw [d];intro h;rw [h,abs_zero] at e;linarith
 have m:‖b‖<=2* |t|:=by
  calc ‖b‖<=‖(s:J)‖+‖(t:J)*I‖:=X8 _ _
   _= |s| + |t|:=by simp [Complex.norm_real]
   _<=2* |t|:=by rw [Xj p];linarith
 have A:(1:D)<= |t| ^2:=Xe e;have F:‖b‖^2<=4* |t| ^2:=by nlinarith [ZW b]
 have r:‖qe b‖<=8*(∑' n:ℕ,(1:D)/((n:D)+1)^2)* |t| ^2:=by
  have h:=Kf (a:=1) XL XL (u:=b) (by simpa [d] using e);have l:0<=∑' n:ℕ,(1:D)/((n:D)+1)^2:=Xw fun _=>by positivity
  rw [qe];nlinarith
 have q:‖qf b‖<=8*(∑' n:ℕ,(1:D)/((n:D)+1/2)^2)* |t| ^2:=by
  have h:=Kf (a:=1/2) (by norm_num) XL (u:=b) (by simpa [d] using e);have l:0<=∑' n:ℕ,(1:D)/((n:D)+1/2)^2:=Xw fun _=>by positivity
  rw [qf];nlinarith
 have x:‖b‖^2 / |b.im| ^2<=4:=by rw [d,div_le_iff₀ (by positivity)];linarith
 have g:=zk f k v;have i:(0:D)<=(k:D):=cast_nonneg k
 refine g.trans ?_
 have j:8* |Real.log 2| +35+4*‖qe b‖+‖qf b‖+16*‖b‖^2 / |b.im| ^2<=(8* |Real.log 2| +35+32*(∑' n:ℕ,(1:D)/((n:D)+1)^2)+8*(∑' n:ℕ,(1:D)/((n:D)+1/2)^2)+64)* |t| ^2:=by
  have G:8* |Real.log 2| +35+64<=(8* |Real.log 2| +35+64)* |t| ^2:=(by nlinarith [Xh (Real.log 2)]);have M:16*‖b‖^2 / |b.im| ^2=16*(‖b‖^2 / |b.im| ^2):=(by ring);linarith
 exact ZY j i
lemma R8 :∃ C:D,∀ s t:D,0<=s->s<=1->1<= |t| ->‖qC ((s:J)+(t:J)*I)‖<=C* |t| ^15*rexp (2*π* |t|):=by
 obtain ⟨C4,v9,A⟩:=zu 4;set l:D:=1/2*rexp π;have W:0<=l:=by positivity
 set Y:D:=∑' n:ℕ,(1:D)/((n:D)+1)^2;set d:D:=∑' n:ℕ,(1:D)/((n:D)+1/2)^2;have v0:0<=Y:=Xw fun _=>by positivity
 have v1:0<=d:=Xw fun _=>by positivity
 set i:D:=8* |Real.log 2| +35+32*Y+8*d+64;have v2:0<=i:=by positivity
 set e:D:=32*l*(100*i+160)*C4*6^5;refine ⟨e+48*d,fun s t y G q=>?_⟩;set b:J:=(s:J)+(t:J)*I;have g:b.im=t:=by simp [b]
 have p:b.im≠0:=by rw [g];intro h;rw [h,abs_zero] at q;linarith
 have f:‖b‖<=2* |t|:=by
  calc ‖b‖<=‖(s:J)‖+‖(t:J)*I‖:=X8 _ _
   _= |s| + |t|:=by simp [Complex.norm_real]
   _<=1+ |t|:=by rw [Xj y];linarith
   _<=2* |t|:=by linarith
 have N:‖Complex.cos ((π:J)*b)‖<=rexp (π* |t|):=by simpa [g] using Mw b
 set M:ℕ:=⌈2*‖b‖⌉₊;have v3:(M:D)+1<=6* |t|:=by have vb:(M:D) < 2*‖b‖+1:=Nat.ceil_lt_add_one (by positivity);linarith
 obtain ⟨va,U⟩:=A M
 have r:‖∑' k:ℕ,-2*b^4*qt (k+1) b‖<=e* |t| ^15*rexp (π* |t|):=by
  have j:∀ k:ℕ,‖-2*b^4*qt (k+1) b‖<=(32*l*(100*i+160)* |t| ^10*rexp (π* |t|))*(((k+1:ℕ):D)^4*(1/2:D)^(k-M)):=fun k=>by
   unfold qt;rw [X5,X5,X5,X6,show ‖(-2:J)‖=2 by norm_num]
   have vk:‖b‖^4<=16* |t| ^4:=by
    calc ‖b‖^4<=(2* |t|)^4:=X0 (ZW _) f 4
     _=16* |t| ^4:=by ring
   have hM:‖qz (k+1) b‖<=l*rexp (π* |t|)*(1/2:D)^(k-M):=by have h:=ub y G q (k:=k+1) (by omega);simpa only [Nat.add_sub_cancel] using h
   have hP:‖qU (k+1) b‖<=100* |t| ^4*((k+1:ℕ):D)^3:=
    Mx (by omega) q f
   have v4:‖qR (k+1) b‖<=160* |t| ^6*((k+1:ℕ):D)^4:=
    RH (by omega) q f
   have hL:=Rk y G q (k+1) (by omega)
   have v5:‖qU (k+1) b*qw (k+1) b+qR (k+1) b‖<=(100*i+160)* |t| ^6*((k+1:ℕ):D)^4:=by
    calc _<=‖qU (k+1) b‖*‖qw (k+1) b‖+‖qR (k+1) b‖:=by
           refine (X8 _ _).trans ?_;rw [X5]
     _<=(100* |t| ^4*((k+1:ℕ):D)^3)*(i* |t| ^2*((k+1:ℕ):D))+160* |t| ^6*((k+1:ℕ):D)^4:=
           ZT (ZZ hP hL (ZW _) (by positivity)) v4
     _=(100*i+160)* |t| ^6*((k+1:ℕ):D)^4:=by ring
   have h1:2*‖b‖^4*‖qz (k+1) b‖<=(32* |t| ^4)*(l*rexp (π* |t|)*(1/2:D)^(k-M)):=
    ZZ (by linarith) hM (ZW _) (by positivity)
   have h2:=ZZ h1 v5 (ZW _) (by positivity);rw [← mul_assoc];refine h2.trans_eq ?_;ring
  have hdom:=va.mul_left (32*l*(100*i+160)* |t| ^10*rexp (π* |t|));have v6:=Xv (hdom.of_norm_bounded j).norm;have v:=ZO j (hdom.of_norm_bounded j).norm hdom;rw [tsum_mul_left] at v
  have v7:((M:D)+1)^5<=6^5* |t| ^5:=by
   calc ((M:D)+1)^5<=(6* |t|)^5:=X0 (by positivity) v3 5
    _=6^5* |t| ^5:=by ring
  calc ‖∑' k:ℕ,-2*b^4*qt (k+1) b‖
    <=(32*l*(100*i+160)* |t| ^10*rexp (π* |t|))*(∑' k:ℕ,((k+1:ℕ):D)^4*(1/2:D)^(k-M)):=v6.trans v
   _<=(32*l*(100*i+160)* |t| ^10*rexp (π* |t|))*(C4*(6^5* |t| ^5)):=by refine ZX (U.trans ?_) (by positivity);exact ZX v7 v9
   _=e* |t| ^15*rexp (π* |t|):=by dsimp only [e];ring
 have m:‖-8*qf (b/2)+2*qf b‖<=48*d* |t| ^15*rexp (π* |t|):=by
  have vl:‖qf (b/2)‖<=4*d* |t| ^2:=by
   have Q:(1/2:D)<= |(b/2).im|:=by simp only [Zt,g];rw [abs_div,Xi (by norm_num:(0:D) < 2)];linarith
   have h:=Kf (a:=1/2) (by norm_num) (by norm_num:(0:D) < 1/2) Q;have vj:‖b/2‖^2<= |t| ^2:=by rw [X7,XP];nlinarith [ZW b]
   rw [qf]
   calc ‖q0 (1/2) (b/2)‖<=(2/(1/2))*‖b/2‖^2*d:=h
    _<=4* |t| ^2*d:=by nlinarith
    _=4*d* |t| ^2:=by ring
  have vm:‖qf b‖<=8*d* |t| ^2:=by
   have h:=Kf (a:=1/2) (by norm_num) XL (u:=b) (by simpa [g] using q);have vn:‖b‖^2<=4* |t| ^2:=by nlinarith [ZW b]
   rw [qf]
   calc ‖q0 (1/2) b‖<=(2/1)*‖b‖^2*d:=h
    _<=2*(4* |t| ^2)*d:=by nlinarith
    _=8*d* |t| ^2:=by ring
  have vc : |t| ^2<= |t| ^15:=by
   have:(1:D)<= |t| ^13:=Xe q
   calc |t| ^2= |t| ^2*1:=(XE _).symm
    _<= |t| ^2* |t| ^13:=ZX this (Xn _)
    _= |t| ^15:=by ring
  have vd:(1:D)<=rexp (π* |t|):=Real.one_le_exp (by positivity)
  calc ‖-8*qf (b/2)+2*qf b‖
    <=‖-8*qf (b/2)‖+‖2*qf b‖:=X8 _ _
   _=8*‖qf (b/2)‖+2*‖qf b‖:=by rw [X5,X5,show ‖(-8:J)‖=8 by norm_num,XP]
   _<=8*(4*d* |t| ^2)+2*(8*d* |t| ^2):=by linarith
   _=48*d* |t| ^2:=by ring
   _<=48*d* |t| ^15:=by nlinarith
   _<=48*d* |t| ^15*rexp (π* |t|):=by
         have:0<=48*d* |t| ^15:=by positivity
         nlinarith
 rw [za p,X5]
 have x:‖(∑' k:ℕ,-2*b^4*qt (k+1) b)-(-8*qf (b/2)+2*qf b)‖<=(e+48*d)* |t| ^15*rexp (π* |t|):=by
  calc _<=‖∑' k:ℕ,-2*b^4*qt (k+1) b‖+‖-8*qf (b/2)+2*qf b‖:=X9 _ _
   _<=e* |t| ^15*rexp (π* |t|)+48*d* |t| ^15*rexp (π* |t|):=ZT r m
   _=(e+48*d)* |t| ^15*rexp (π* |t|):=by ring
 have R:=ZZ N x (ZW _) (by positivity)
 refine R.trans_eq ?_
 have F:rexp (π* |t|)*rexp (π* |t|)=rexp (2*π* |t|):=by rw [← Zw];ring_nf
 linear_combination ((e+48*d)* |t| ^15)*F
lemma zN {f:J->J} {d:ℕ} {C:D}
   (a:∀ z:J,-11/10 < z.re->z.re < -9/10->f (z+2)=f z)
   (h:∀ z:J,f (-z)=f z)
   (i:∀ s t:D,0<=s->s<=1->1<= |t| ->‖f ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (2*π* |t|)) :
   ∀ s t:D,0<=s->s<=2->1<= |t| ->‖qV f ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (2*π* |t|):=by
 intro s t j m k
 by_cases hs1:s<=1
 · have e : |((s:J)+(t:J)*I).re| < 11/10:=by
    simp only [Ze,Zo,Zi,Zm,Zn,XA,Zp,XE,XD,XC];rw [Xj j];linarith
   rw [qr a e];exact i s t j hs1 k
 · push Not at hs1
   have g:qV f ((s:J)+(t:J)*I)=qV f (((2-s:D):J)+((-t:D):J)*I):=by
    have l:((s:J)+(t:J)*I)=((((s-2:D):J)+(t:J)*I)+2):=by push_cast;ring
    rw [l,yC];rw [← u5 a (fun z _=>h z)];congr 1;push_cast;ring
   rw [g];have e : |(((2-s:D):J)+((-t:D):J)*I).re| < 11/10:=by simp only [Ze,Zo,Zi,Zm,Zn,XA,Zp,XE,XD,XC];rw [Xj (by linarith)];linarith
   rw [qr a e];simpa [Xl] using i (2-s) (-t) (by linarith) (by linarith) (by simpa [Xl] using k)
lemma RY:Summable (fun k:ℕ=>M6 (k+1) 0):=by
 have hdom:=(summable_pow_mul_geom (r:=1/16) (by norm_num) (by norm_num) 3).mul_left (128*52*(1/16:D))
 refine ZN hdom fun k=>?_
 unfold M6 qz;simp only [zero_pow (by norm_num:2≠0),zero_div,XD,one_pow,XA,prod_const_one,XE,div_one];rw [X5,X7,X5,X6,X6,X6,o,o,XT];have d:=yK (k:=k+1) (by omega);have e:=KV (k:=k+1) (by omega) 0;simp only [norm_zero,zero_pow (by norm_num:2≠0),zero_pow (by norm_num:4≠0),XA,XC] at e;have g:=ZZ d e (ZW _) (by positivity)
 have f:(1/64:D)^(k+1)<=(1/16:D)^(k+1):=
  X0 (by norm_num) (by norm_num) (k+1)
 have a:128/(64:D)^(k+1)*(52*((k+1:ℕ):D)^3)<=128*52*(1/16:D)*(((k+1:ℕ):D)^3*(1/16:D)^k):=by
  rw [show 128/(64:D)^(k+1)=128*(1/64:D)^(k+1) by rw [one_div,inv_pow,Xy]]
  have:128*(1/64:D)^(k+1)*(52*((k+1:ℕ):D)^3)<=128*(1/16:D)^(k+1)*(52*((k+1:ℕ):D)^3):=by refine ZY (ZX f (by norm_num)) (by positivity)
  refine this.trans_eq ?_;rw [pow_succ];ring
 exact g.trans a
lemma zz :Tendsto (fun b:J=>qu b/b^4) (nhdsWithin 0 {(0:J)}ᶜ)
   (nhds ((∑' k:ℕ,M6 (k+1) 0)-(π:J)^4/8)):=by
 let a:J->J:=fun b=>∑' k:ℕ,q8 b*qk (k+1) b*qU (k+1) b
 have j:ContinuousAt a 0:=by
  obtain ⟨C,hC,W⟩:=KJ (R:=1) le_rfl;set U:Set J:=ball 0 (1/4);have l:IsOpen U:=isOpen_ball;have G:(0:J)∈U:=mem_ball_self (by norm_num)
  have e:U ⊆ {b:J | |b.re| < 11/10}:=fun b hb=>by
   have p:‖b‖ < 1/4:=(by simpa [U,mem_ball,XK] using hb);have v:=Z0 b;simp only [ZH];linarith
  have f:ContinuousAt q8 0:=
   (qO.differentiableAt ((isOpen_lt (continuous_abs.comp E) ZD).mem_nhds
     (by
       simp : |(0:J).re| < 11/10))).continuousAt
  obtain ⟨δ,n,Y⟩:=Metric.continuousAt_iff.mp f 1 XL;set V:Set J:=U ∩ ball 0 δ;have m:IsOpen V:=l.inter isOpen_ball;have h0V:(0:J)∈V:=⟨G,mem_ball_self n⟩;let q:D:=‖q8 0‖+1;let u:ℕ->D:=fun k=>(q*C*61*(1/16:D))*((k+1:ℕ):D)^3*(1/16:D)^k;have hu_summ:Summable u:=by have h:=(summable_pow_mul_geom (r:=1/16) (by norm_num) (by norm_num) 3).mul_left (q*C*61*(1/16:D));refine h.congr fun k=>?_;dsimp only [u];ring
  have s:ContinuousOn a V:=by
   refine continuousOn_tsum (u:=u) (fun k=>?_) hu_summ fun k b hb=>?_
   · have A:DifferentiableOn J (qU (k+1)) {b:J | |b.re| < 11/10}:=by
      unfold qU
      exact (((ZA _).sub ((ZB.pow 2).mul (ZA _))).add
       ((ZB.pow 4).div_const _))
     exact ((qO.mul (yZ (k+1) (by omega))).mul A).continuousOn.mono
      fun _ h=>e h.1
   · have d:‖b‖ < 1:=by
      have p:‖b‖ < 1/4:=(by simpa [U,mem_ball,XK] using hb.1);linarith
     have M:‖q8 b‖<=q:=by have p:=Y (mem_ball.mp hb.2);rw [dist_eq_norm] at p;linarith [Xa (q8 b) (q8 0)]
     have hM:=W (e hb.1) d (k+1) (by omega)
     have A:‖qU (k+1) b‖<=61*((k+1:ℕ):D)^3:=by
      have:=Mu (k:=k+1) (by omega) XM d
      linarith [show (52+8*(1:D)^2+(1:D)^4)*((k+1:ℕ):D)^3=61*((k+1:ℕ):D)^3 by ring]
     rw [X5,X5];have p:=ZZ M hM (ZW _) (by positivity);have v:=ZZ p A (ZW _) (by positivity);refine v.trans_eq ?_;dsimp only [u];rw [pow_succ];ring
  exact s.continuousAt (m.mem_nhds h0V)
 have N:a 0=∑' k:ℕ,M6 (k+1) 0:=by dsimp only [a];congr 1;ext k;have Q:=KI (k:=k+1) (b:=0) (by omega) (by norm_num) (by norm_num);simp only [XA,Complex.cos_zero,XF] at Q;unfold M6;rw [Q]
 have g:Tendsto (fun b:J=>((1-Complex.cos ((π:J)*b))^2/2)/b^4)
   (nhdsWithin 0 {(0:J)}ᶜ) (nhds ((π:J)^4/8)):=by
  have F:HasDerivAt (fun z:J=>Complex.sin ((π:J)/2*z)) ((π:J)/2) 0:=by have h:=(Complex.hasDerivAt_sin _).comp (0:J) (by simpa using (ZE (0:J)).const_mul ((π:J)/2));simpa [comp_def] using h
  have t:Tendsto (fun z:J=>Complex.sin ((π:J)/2*z)/z) (nhdsWithin 0 {(0:J)}ᶜ) (nhds ((π:J)/2)):=
   (hasDerivAt_iff_tendsto_slope_zero.mp F).congr fun z=>by simp [div_eq_inv_mul]
  have v:Tendsto (fun b:J=>(2*(Complex.sin ((π:J)/2*b)/b)^2)^2/2)
     (nhdsWithin 0 {(0:J)}ᶜ) (nhds ((π:J)^4/8)):=by
   simpa [show (2*((π:J)/2)^2)^2/2=(π:J)^4/8 by ring] using (((t.pow 2).const_mul 2).pow 2).div_const 2
  refine v.congr' ?_
  filter_upwards [ZI] with b hb
  have x:1-Complex.cos ((π:J)*b)=2*Complex.sin ((π:J)/2*b)^2:=by have h:=Complex.cos_two_mul' ((π:J)/2*b);rw [show 2*((π:J)/2*b)=(π:J)*b by ring] at h;linear_combination -h-Complex.sin_sq_add_cos_sq ((π:J)/2*b)
  rw [x];field_simp [Xq 4 hb,hb]
 have i:=(j.tendsto.mono_left ZJ).sub g;rw [N] at i
 refine i.congr' ?_
 filter_upwards [ZI] with b hb
 unfold qu;have y:(∑' k:ℕ,b^4*q8 b*qk (k+1) b*qU (k+1) b)=b^4*a b:=by dsimp only [a];rw [← tsum_mul_left];congr 1;ext k;ring
 rw [y,sub_div,mul_div_cancel_left₀ _ (Xq 4 hb)]
lemma ui :Tendsto (fun b:J=>(-8*qf (b/2)+2*qf b)/b^4)
   (nhdsWithin 0 {(0:J)}ᶜ) (nhds (93*(zeta 5:J))):=by
 have j:∀ s:ℕ,2<=s->zeta s<=zeta 2:=fun s R=>
  ZO (fun n=>one_div_le_one_div_of_le (by positivity)
   (X4 (by linarith [cast_nonneg (α:=D) n]) R))
   (qv R) (qv le_rfl)
 have d:∀ s:ℕ,0<=zeta s:=fun s=>Xw fun _=>by positivity
 have l:∀ {u:J},‖u‖ < 1/4->‖qf u-(14*(zeta 3:J)*u^2+62*(zeta 5:J)*u^4)‖<=512*zeta 2*‖u‖^6:=fun {u} hu=>by
  rw [MI (by linarith)];let f:ℕ->J:=fun m=>2*((2:J)^(2*m+3)-1)*(zeta (2*m+3):J)*u^(2*m+2)
  have i:∀ m:ℕ,‖f m‖<=(16*zeta 2*‖u‖^2)*(4*‖u‖^2)^m:=fun m=>by
   dsimp only [f];rw [X5,X5,X5,X6,XP,T,Z,Xj (d _)];have F:‖(2:J)^(2*m+3)-1‖<=(2:D)^(2*m+3):=by have Y:(1:D)<=(2:D)^(2*m+3):=Xe (by norm_num);rw [show (2:J)^(2*m+3)-1=(((2:D)^(2*m+3)-1:D):J) by push_cast;ring,T,Z,Xj (by linarith)];linarith
   have G:=ZY (ZZ (ZX F (show (0:D)<=2 by norm_num))
    (j (2*m+3) (by omega)) (d _) (by positivity)) (by positivity:(0:D)<=‖u‖^(2*m+2))
   exact G.trans_eq (by rw [XI,XI,XJ,XJ,XG];norm_num;ring)
  have hr:4*‖u‖^2 < 1/4:=(by nlinarith [ZW u]);have x:Summable (fun m:ℕ=>(4*‖u‖^2)^m):=summable_geometric_of_lt_one (by positivity) (by linarith);have h:Summable f:=ZN (x.mul_left (16*zeta 2*‖u‖^2)) i;have p:(∑' m:ℕ,f m)=f 0+f 1+∑' m:ℕ,f (m+2):=by rw [h.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr h).tsum_eq_zero_add];ring_nf
  rw [p,show f 0=14*(zeta 3:J)*u^2 by dsimp only [f];norm_num,show f 1=62*(zeta 5:J)*u^4 by dsimp only [f];norm_num,add_sub_cancel_left]
  have k:∀ m:ℕ,‖f (m+2)‖<=(256*zeta 2*‖u‖^6)*(4*‖u‖^2)^m:=fun m=>
   (i (m+2)).trans_eq (by rw [XI,show (4*‖u‖^2)^2=16*‖u‖^4 by ring];ring)
  have e:Summable (fun m:ℕ=>f (m+2)):=(summable_nat_add_iff 2).mpr h;have q:=ZO k e.norm (x.mul_left (256*zeta 2*‖u‖^6));rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (by linarith)] at q;have y:(1-4*‖u‖^2)⁻¹<=2:=by rw [inv_eq_one_div];exact (one_div_le_one_div_of_le (a:=1/2) (by norm_num) (by linarith)).trans (by norm_num)
  have M:0<=zeta 2:=d 2
  exact ((Xv e.norm).trans q).trans
   ((ZX y (by positivity)).trans_eq (by ring))
 refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g:=fun b:J=>5120*zeta 2*‖b‖^2)
  (Eventually.of_forall fun _=>ZW _) ?_
  (by
    simpa using (((continuous_norm.pow 2).const_mul (5120*zeta 2)).tendsto (0:J)).mono_left (ZJ (s:={(0:J)}ᶜ))))
 filter_upwards [ZI,ZJ (ball_mem_nhds (0:J) (by norm_num:(0:D) < 1/4))] with b U W
 have r:b≠0:=ZG U;have N:‖b‖ < 1/4:=by simpa using W
 have Q:‖b/2‖ < 1/4:=by rw [X7,XP];linarith
 have v:(-8*qf (b/2)+2*qf b)/b^4-93*(zeta 5:J)=(-8*(qf (b/2)-(14*(zeta 3:J)*(b/2)^2+62*(zeta 5:J)*(b/2)^4))+2*(qf b-(14*(zeta 3:J)*b^2+62*(zeta 5:J)*b^4)))/b^4:=by field_simp [r];ring
 rw [v,X7,X6];have G:‖b/2‖^6<=‖b‖^6:=X0 (ZW _) (by rw [X7,XP];linarith [ZW b]) 6
 have A:‖-8*(qf (b/2)-(14*(zeta 3:J)*(b/2)^2+62*(zeta 5:J)*(b/2)^4))+2*(qf b-(14*(zeta 3:J)*b^2+62*(zeta 5:J)*b^4))‖<=(5120*zeta 2)*‖b‖^6:=by
  refine (X8 _ _).trans ?_
  rw [X5,X5,show ‖(-8:J)‖=8 by norm_num,XP]
  have:=l Q;have:=l N;have:=d 2;nlinarith
 have t:0 < ‖b‖:=norm_pos_iff.mpr r;exact (X2 A (by positivity)).trans_eq (by field_simp [t.ne'])
lemma zV:Summable (fun k:ℕ=>qt (k+1) 0):=by
 have hdom:=(summable_pow_mul_geom (r:=1/16) (by norm_num) (by norm_num) 4).mul_left
  (128*(52*(8* |Real.log 2| +35)+115)*(1/16:D))
 refine ZN hdom fun k=>?_
 unfold qt qz;simp only [zero_pow (by norm_num:2≠0),zero_div,XD,one_pow,XA,prod_const_one,XE,div_one];rw [X5,X7,X5,X6,X6,X6,o,o,XT];have e:=yK (k:=k+1) (by omega);have a:(1:D)<=((k+1:ℕ):D):=by exact_mod_cast (show 1<=k+1 by omega)
 have f:=KV (k:=k+1) (by omega) 0;have d:=zt (k:=k+1) (by omega) 0;simp only [norm_zero,zero_pow (by norm_num:2≠0),zero_pow (by norm_num:4≠0),XA,XC] at f d
 have l:‖qw (k+1) 0‖<=8* |Real.log 2| +35:=by
  unfold qw;simp only [ST,Rg,zero_pow (by norm_num:2≠0),XA,zero_div,Finset.sum_const_zero,neg_zero,XC,XD];have g:‖8*(Real.log 2:J)‖=8* |Real.log 2|:=by rw [X5,T,Z,XR]
  have h:‖14*((H (2*(k+1)) 1:J)-(H (k+1) 1:J))‖<=28:=by
   rw [show (H (2*(k+1)) 1:J)-(H (k+1) 1:J)=((H (2*(k+1)) 1-H (k+1) 1:D):J) by push_cast;ring,X5,XW,T,Z]
   linarith [z9 (k+1) (by omega)]
  have p:‖(7:J)/((k+1:ℕ):J)‖<=7:=by rw [X7,XX,o];exact Xf (by norm_num) a
  have q:=X9 (8*(Real.log 2:J)-14*((H (2*(k+1)) 1:J)-(H (k+1) 1:J))) (7/((k+1:ℕ):J));have s:=X9 (8*(Real.log 2:J)) (14*((H (2*(k+1)) 1:J)-(H (k+1) 1:J)));linarith
 have i:‖qU (k+1) 0*qw (k+1) 0+qR (k+1) 0‖<=(52*(8* |Real.log 2| +35)+115)*((k+1:ℕ):D)^4:=by
  have m:((k+1:ℕ):D)^3<=((k+1:ℕ):D)^4:=by rw [pow_succ];nlinarith [Xo (show (0:D)<=((k+1:ℕ):D) by positivity) 3]
  have n:((k+1:ℕ):D)^2<=((k+1:ℕ):D)^4:=by
   have:(1:D)<=((k+1:ℕ):D)^2:=Xe a
   nlinarith
  calc _<=‖qU (k+1) 0‖*‖qw (k+1) 0‖+‖qR (k+1) 0‖:=by
         refine (X8 _ _).trans ?_;rw [X5]
   _<=(52*((k+1:ℕ):D)^3)*(8* |Real.log 2| +35)+115*((k+1:ℕ):D)^2:=
         ZT (ZZ f l (ZW _) (by positivity)) d
   _<=(52*(8* |Real.log 2| +35)+115)*((k+1:ℕ):D)^4:=by nlinarith [Xh (Real.log 2)]
 have g:=ZZ e i (ZW _) (by positivity)
 have j:(1/64:D)^(k+1)<=(1/16:D)^(k+1):=
  X0 (by norm_num) (by norm_num) (k+1)
 refine g.trans ?_
 rw [show 128/(64:D)^(k+1)=128*(1/64:D)^(k+1) by rw [one_div,inv_pow,Xy]]
 have h:=ZY (ZX j (by norm_num:(0:D)<=128))
  (by positivity:0<=(52*(8* |Real.log 2| +35)+115)*((k+1:ℕ):D)^4)
 refine h.trans_eq ?_;rw [pow_succ];ring
lemma zO :Tendsto (fun b:J=>qC b/b^4) (nhdsWithin 0 {(0:J)}ᶜ)
   (nhds ((∑' k:ℕ,-2*qt (k+1) 0)-93*(zeta 5:J))):=by
 let a:J->J:=fun b=>∑' k:ℕ,-2*qA (k+2) b
 have f:ContinuousAt a 0:=
  (K5.differentiableAt
   ((isOpen_lt (continuous_abs.comp E) ZD).mem_nhds (by simp))).continuousAt
 have l:a 0=∑' k:ℕ,-2*qt (k+2) 0:=by
  dsimp only [a];congr 1;ext k
  have Q:=zM (k:=k+2) (b:=0) (by omega) (by norm_num) (by norm_num)
   (fun n=>by simp;intro h;have:=ZP Complex.re h;simp at this;linarith [cast_nonneg (α:=D) n])
   (fun n=>by simp;intro h;have:=ZP Complex.re h;simp at this;linarith [cast_nonneg (α:=D) n])
  simp only [XA,Complex.cos_zero,XF] at Q;rw [Q]
 have i:ContinuousAt (fun b:J=>qt 1 b) 0:=by
  have v:DifferentiableAt J qe 0:=yc XL fun n=>by
   simp;intro h;have:=ZP Complex.re h;simp at this;linarith [cast_nonneg (α:=D) n]
  have q:DifferentiableAt J qf 0:=yc (by norm_num) fun n=>by
   simp;intro h;have:=ZP Complex.re h;simp at this;linarith [cast_nonneg (α:=D) n]
  have x:ContinuousAt (qz 1) 0:=by unfold qz;simp only [Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),prod_empty,range_one,prod_singleton,cast_zero,XA,XB,one_pow,div_one,XE];exact continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) (by norm_num)
  have R:ContinuousAt (qU 1) 0:=by unfold qU;exact ((continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)).add ((continuousAt_id.pow 4).div_const _))
  have G:ContinuousAt (qR 1) 0:=by unfold qR;exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).sub ((continuousAt_id.pow 4).div_const _)
  have U:ContinuousAt (qw 1) 0:=by
   unfold qw;simp only [Nat.sub_self,Icc_eq_empty (by omega:¬ 1<=0),sum_empty,range_one,sum_singleton,cast_zero,XB,XC];refine ((continuousAt_const.add (continuousAt_const.mul v.continuousAt.neg)).sub ?_)
   exact q.continuousAt.neg.add
    ((continuousAt_const.mul (continuousAt_id.pow 2)).div
     (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))) (by norm_num))
  exact x.mul ((R.mul U).add G)
 have g:ContinuousAt (fun b:J=>Complex.cos ((π:J)*b)) 0:=
  (Complex.continuous_cos.comp (ZD.mul continuous_id)).continuousAt
 have m:Tendsto (fun b:J=>Ki b/b^4) (nhdsWithin 0 {(0:J)}ᶜ)
   (nhds (-2*qt 1 0-93*(zeta 5:J))):=by
  have W:Tendsto (fun b:J=>Complex.cos ((π:J)*b)*(-2*qt 1 b-(-8*qf (b/2)+2*qf b)/b^4))
    (nhdsWithin 0 {(0:J)}ᶜ)
    (nhds (Complex.cos ((π:J)*0)*(-2*qt 1 0-93*(zeta 5:J)))):=
   (g.tendsto.mono_left ZJ).mul
    (((i.tendsto.mono_left ZJ).const_mul (-2:J)).sub ui)
  simp only [XA,Complex.cos_zero,XF] at W
  refine W.congr' ?_
  filter_upwards [ZI,ZJ (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:D) < 1/4)))] with b t F
  have d:‖b‖ < 1/4:=(by simpa [mem_ball,XK] using F);have Y:b≠1/2:=fun h=>by rw [h] at d;norm_num at d
  have M:b≠-(1/2):=fun h=>by rw [h] at d;norm_num at d
  have N:∀ n:ℕ,((n:J)+1)^2-b^2≠0:=fun n s=>by
   have:=ZP norm (sub_eq_zero.mp s);rw [X6,X6] at this;have hn:(1:D)<=‖(n:J)+1‖:=by have:=Z0 ((n:J)+1);simp at this;rw [Xi (by linarith [cast_nonneg (α:=D) n])] at this;linarith [cast_nonneg (α:=D) n]
   nlinarith [ZW b]
  have y:∀ n:ℕ,((n:J)+1/2)^2-b^2≠0:=fun n s=>by
   have:=ZP norm (sub_eq_zero.mp s);rw [X6,X6] at this
   have hn:(1/2:D)<=‖(n:J)+1/2‖:=by
    have:=Z0 ((n:J)+1/2)
    simp only [Ze,Zq,Zs,Zk] at this;rw [Xi (by linarith [cast_nonneg (α:=D) n])] at this;linarith [cast_nonneg (α:=D) n]
   nlinarith [ZW b]
  have r:∀ n:ℕ,((n:J)+1/2)^2-(b/2)^2≠0:=fun n s=>by
   have:=ZP norm (sub_eq_zero.mp s);rw [X6,X6,X7,XP] at this
   have hn:(1/2:D)<=‖(n:J)+1/2‖:=by
    have:=Z0 ((n:J)+1/2)
    simp only [Ze,Zq,Zs,Zk] at this;rw [Xi (by linarith [cast_nonneg (α:=D) n])] at this;linarith [cast_nonneg (α:=D) n]
   nlinarith [ZW b]
  rw [← Rj Y M N y r];have e:b^4≠0:=Xq 4 t;rw [eq_div_iff e,mul_assoc,sub_mul,Xx _ e];ring
 have j:=m.add (f.tendsto.mono_left ZJ);have p:(-2*qt 1 0-93*(zeta 5:J))+a 0=(∑' k:ℕ,-2*qt (k+1) 0)-93*(zeta 5:J):=by rw [l,(zV.mul_left (-2:J)).tsum_eq_zero_add];simp only [XB];have v1:(∑' k:ℕ,-2*qt (k+2) 0)=∑' k:ℕ,-2*qt (k+1+1) 0:=rfl;rw [v1];ring
 rw [p] at j
 refine j.congr' ?_
 filter_upwards [ZI] with b t
 have e:b^4≠0:=Xq 4 t;unfold qC;have A:(∑' k:ℕ,-2*b^4*qA (k+2) b)=b^4*a b:=by dsimp only [a];rw [← tsum_mul_left];congr 1;ext k;ring
 rw [A,add_div,mul_div_cancel_left₀ _ e]
lemma My {b:J} (hb : |b.re| < 11/10):qu b=0:=by
 have a:∀ z:J,-11/10 < z.re->z.re < -9/10->qu (z+2)=qu z:=
  fun _ i n=>Mv i n
 set F:J->J:=qV qu;have f:Differentiable J F:=yQ K4 a;have h:∀ z:J,F (z+2)=F z:=yC qu;have g:∀ z:J,F (-z)=F z:=u5 a (fun z _=>uN z)
 have e:∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖F ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(2:D)* |t|):=by
  obtain ⟨C,G⟩:=MM;refine ⟨max C 0,12,ZV _ _,fun s y t A=>?_⟩;have i:=zN a uN G s t y.1 y.2 A;have n:C* |t| ^12*rexp (2*π* |t|)<=max C 0* |t| ^12*rexp (π*(2:D)* |t|):=by rw [show π*(2:D)* |t| =2*π* |t| by ring];exact ZY (ZY (ZU C 0) (by positivity)) (by positivity)
  exact i.trans n
 have q:F 1=0:=by dsimp only [F];rw [qr a (by simp;norm_num),MK]
 have r:Tendsto (fun z:J=>F z/z^2) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by
  have p:Tendsto (fun z:J=>(qu z/z^4)*z^2) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by simpa using zz.mul ((continuous_pow 2).continuousAt.tendsto.mono_left ZJ)
  refine p.congr' ?_
  filter_upwards [ZI,ZJ (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:D) < 1/2)))] with z m l
  have j : |z.re| < 11/10:=by have i:‖z‖ < 1/2:=(by simpa [mem_ball,XK] using l);linarith [Z0 z]
  dsimp only [F];rw [qr a j];have v:z^2≠0:=Xq 2 m;have x:z^4≠0:=Xq 4 m;field_simp [v,x]
 have k:=z6 (B:=F) f h g e r q
 have:=k b
 dsimp only [F] at this
 rwa [qr a hb] at this
lemma MN {b:J} (hb : |b.re| < 11/10):qC b=0:=by
 have a:∀ z:J,-11/10 < z.re->z.re < -9/10->qC (z+2)=qC z:=
  fun _ i n=>ML i n
 set F:J->J:=qV qC;have f:Differentiable J F:=yQ K9 a;have h:∀ z:J,F (z+2)=F z:=yC qC;have g:∀ z:J,F (-z)=F z:=u5 a (fun z _=>M3 z)
 have e:∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖F ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(2:D)* |t|):=by
  obtain ⟨C,G⟩:=R8;refine ⟨max C 0,15,ZV _ _,fun s y t A=>?_⟩;have i:=zN a M3 G s t y.1 y.2 A;have n:C* |t| ^15*rexp (2*π* |t|)<=max C 0* |t| ^15*rexp (π*(2:D)* |t|):=by rw [show π*(2:D)* |t| =2*π* |t| by ring];exact ZY (ZY (ZU C 0) (by positivity)) (by positivity)
  exact i.trans n
 have q:F 1=0:=by dsimp only [F];rw [qr a (by simp;norm_num),R7]
 have r:Tendsto (fun z:J=>F z/z^2) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by
  have p:Tendsto (fun z:J=>(qC z/z^4)*z^2) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by simpa using zO.mul ((continuous_pow 2).continuousAt.tendsto.mono_left ZJ)
  refine p.congr' ?_
  filter_upwards [ZI,ZJ (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:D) < 1/2)))] with z m l
  have j : |z.re| < 11/10:=by have i:‖z‖ < 1/2:=(by simpa [mem_ball,XK] using l);linarith [Z0 z]
  dsimp only [F];rw [qr a j];have v:z^2≠0:=Xq 2 m;have x:z^4≠0:=Xq 4 m;field_simp [v,x]
 have k:=z6 (B:=F) f h g e r q
 have:=k b
 dsimp only [F] at this
 rwa [qr a hb] at this
lemma Gd:(∑' k:ℕ,M6 (k+1) 0)=(45/4:J)*(zeta 4:J):=by
 have a:Tendsto (fun b:J=>qu b/b^4) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ZJ (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:D) < 1/2)))] with b d
  have fF : |b.re| < 11/10:=by have g:‖b‖ < 1/2:=(by simpa [mem_ball,XK] using d);linarith [Z0 b]
  rw [My fF,zero_div]
 have e:=Xz zz a;have f:(zeta 4:J)=(π:J)^4/90:=by have:=ZP Complex.ofReal Rf;push_cast at this;exact this
 rw [f];linear_combination e
lemma RI:(∑' k:ℕ,-2*qt (k+1) 0)=93*(zeta 5:J):=by
 have a:Tendsto (fun b:J=>qC b/b^4) (nhdsWithin 0 {(0:J)}ᶜ) (nhds 0):=by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ZJ (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:D) < 1/2)))] with b d
  have fF : |b.re| < 11/10:=by have f:‖b‖ < 1/2:=(by simpa [mem_ball,XK] using d);linarith [Z0 b]
  rw [MN fF,zero_div]
 have e:=Xz zO a;linear_combination e
lemma Sn {k:ℕ} (e:1<=k) :((g6 k:D):J)=-2*qt k 0+16*(Real.log 2:J)*M6 k 0:=by
 have d:(k:J)≠0:=ZL (by omega);unfold g6 qt M6 qz qU qR qw;simp only [zero_pow (by norm_num:2≠0),zero_pow (by norm_num:4≠0),zero_div,XD,one_pow,XA,prod_const_one,XE,div_one,ST,Rg,Finset.sum_const_zero,neg_zero,XC,zero_mul];push_cast;have a :28*(21*(k:J)^3-22*(k:J)^2+8*(k:J)-1)*((H (2*k) 1:J)-(H k 1:J))+2*(2*(k:J)-1)*(42*(k:J)^2-34*(k:J)+7)/(k:J)=-2*((21*(k:J)^3-22*(k:J)^2+8*(k:J)-1)*(8*(Real.log 2:J)-14*((H (2*k) 1:J)-(H k 1:J))-7/(k:J))+(63*(k:J)^2-44*(k:J)+8))+16*(Real.log 2:J)*(21*(k:J)^3-22*(k:J)^2+8*(k:J)-1):=by field_simp [d];ring
 linear_combination ((256:J)^k/((k:J)^7*(choose (2*k) k:J)^7))*a
theorem identity6 :HasSum (fun k:ℕ=>g6 (k+1)) (93*zeta 5+180*zeta 4*Real.log 2):=by
 have f:HasSum (fun k:ℕ=>-2*qt (k+1) 0) (93*(zeta 5:J)):=by rw [← RI];exact (zV.mul_left (-2:J)).hasSum
 have g:HasSum (fun k:ℕ=>16*(Real.log 2:J)*M6 (k+1) 0)
   (16*(Real.log 2:J)*((45/4:J)*(zeta 4:J))):=by
  rw [← Gd];exact RY.hasSum.mul_left (16*(Real.log 2:J))
 have d:HasSum (fun k:ℕ=>((g6 (k+1):D):J))
   (((93*zeta 5+180*zeta 4*Real.log 2:D):J)):=by
  have a:=f.add g;have e:93*(zeta 5:J)+16*(Real.log 2:J)*((45/4:J)*(zeta 4:J))=((93*zeta 5+180*zeta 4*Real.log 2:D):J):=by push_cast;ring
  rw [e] at a;exact a.congr_fun fun k=>Sn (k:=k+1) (by omega)
 exact Complex.hasSum_ofReal.mp d
end MasterII_Close
end OMA.S_mo_487665
namespace MO487665.PolyCert
def qi (X b s1 v k3:J):J:=
 (2*X-b)^4-2*s1*(2*X-b)^2+8*k3*(2*X-b)+v
def qK (X b s1 k3:J):J:=
 2*(4*(2*X-b)^3-4*s1*(2*X-b)+8*k3)
def qX (X b s1 v k3:J):J:=
 (2*X-b)^4-2*s1*(2*X-b)^2-8*k3*(2*X-b)+v
def y8 (X b s1 k3:J):J:=
 2*(4*(2*X-b)^3-4*s1*(2*X-b)-8*k3)
def yF (m b s1 v k3:J):J:=
 let a:=2+12*b+27*b^2+29*b^3+15*b^4+3*b^5 - s1*(1+5*b+6*b^2+2*b^3)-(1+b)*v-2*k3;let d:=8*((1+b)^3-(1+b)*s1+2*k3);let e:=20*(1+b)*s1-24*k3-24-64*b-60*b^2-20*b^3;let f:=32*(1+b);let g:=-64*(1+b)
 16*a+8*m*d+4*m^2*e+2*m^3*f+m^4*g
def yV (m b s1 k3:J):J:=
 let a:=8*((1+b)^3-(1+b)*s1+2*k3);let d:=20*(1+b)*s1-24*k3-24-64*b-60*b^2-20*b^3;let e:=32*(1+b);let f:=-64*(1+b)
 8*a+8*m*d+6*m^2*e+4*m^3*f
def y6 (m B0 s1 v k3:J):J:=
 let d:=m+1;let f:=B0^4-2*s1*B0^2-8*k3*B0+v;let A:=3*B0^2-s1;let B:=B0^3-B0*s1-2*k3;let a:=B0^2+s1;let e:=2*A^2+f-16*B0*B;let W:=2*a^2-e;let g:=4*B^2-A*f;let h:=f^2;let i:=43680*m^4+41264*m^3+17360*m^2+3728*m+336;let j:=29088*m^4+38832*m^3+23888*m^2+6672*m+720;let k:=7328*m^4-1232*m^3-8752*m^2-4976*m-688;let l:=1344*m^4+2960*m^3+3248*m^2+1712*m+336;let n:=1728*m^4+4304*m^3+4976*m^2+2672*m+528
 4*d^9*i-8*(d^7*j)*a+2*(d^5*k)*e - 16*(d^3*l)*g+(d*n)*h+16*(d^7*(4792*m^2+3348*m+604))*a^2 - 256*(d^6*(94*m+31))*(a*a^2)+32*(d^5*(136*m^2+364*m+100))*(a*e)+(64*51)*(d^4*(2*m+1))*(a^2*a^2) - 64*(d^4*(58*m+37))*(a^2*e)+128*(d^3*(48*m^2+44*m+12))*(a*g)+16*(d^4*(14*m+23))*(e*e) - 160*(d^2*(2*m+1))*(a*W^2) - 128*(d^2*(4*m+1))*(W*g) - 8*(d*(80*m^2+92*m+28))*(a*h)+8*(2*m+1)*(W*W^2) - 8*(4*m+3)*(W*h)
def u6 (x s1 v k3:J):J:=
 4*x^6-4*s1*x^4+(s1^2-v)*x^2-4*k3^2
def Kc (x b s1 v k3:J):J:=
 (x+b)*(x+1+b)*qX (-x) b s1 v k3*qi (2*x) b s1 v k3
def y7 (x b s1 v k3:J):J:=
 (x-1-b)*(x-2-b)*qX (x-1) b s1 v k3*qi (-2*x-1) b s1 v k3
def Ks (x b s1 v k3:J):J:=
 512*(4*x-1)*(4*x+1)*(x+b)*(x-2-b)*u6 x s1 v k3*qX (-x) b s1 v k3*qX (x-1) b s1 v k3
def Kt (x b s1 v k3:J):J:=
 4*x*(2*x-1)*qi (2*x-1) b s1 v k3*qi (2*x) b s1 v k3*qi (-2*x) b s1 v k3*qi (-2*x-1) b s1 v k3
section FastPoly
abbrev P1:=List Int
abbrev P2:=List P1
abbrev P3:=List P2
abbrev P4:=List P3
abbrev P5:=List P4
def Ms {α:Type} (add:α->α->α):List α->List α->List α
 | [],q=>q
 | p,[]=>p
 | a :: p',b :: q'=>add a b :: Ms add p' q'
def MO {α:Type} (neg:α->α):List α->List α
 | []=>[]
 | a :: p'=>neg a :: MO neg p'
def zA {α:Type} (sc:Int->α->α) (c:Int):List α->List α
 | []=>[]
 | a :: p'=>sc c a :: zA sc c p'
def yR {α:Type} (mul:α->α->α) (a:α):List α->List α
 | []=>[]
 | b :: q'=>mul a b :: yR mul a q'
def uc {α:Type} (iz:α->Bool):List α->Bool
 | []=>true
 | a :: p'=>iz a && uc iz p'
def uW {α:Type} (iz:α->Bool):List α->List α
 | []=>[]
 | a :: p'=>
   match uW iz p' with
   | []=>if iz a then [] else [a]
   | r=>a :: r
def qn {α:Type} (ev:α->J) (t:J):List α->J
 | []=>0
 | a :: p'=>ev a+t*qn ev t p'
lemma zJ {α:Type} (ev:α->J) (add:α->α->α)
   (hadd:∀ a b,ev (add a b)=ev a+ev b) (t:J) :
   ∀ p q:List α,qn ev t (Ms add p q)=qn ev t p+qn ev t q
 | [],q=>by simp [Ms,qn]
 | a :: p',[]=>by simp [Ms,qn]
 | a :: p',b :: q'=>by
   simp only [Ms,qn,hadd,zJ ev add hadd t p' q'];ring
lemma zK {α:Type} (ev:α->J) (neg:α->α)
   (hneg:∀ a,ev (neg a)=-ev a) (t:J) :
   ∀ p:List α,qn ev t (MO neg p)=-qn ev t p
 | []=>by simp [MO,qn]
 | a :: p'=>by
   simp only [MO,qn,hneg,zK ev neg hneg t p'];ring
lemma Kx {α:Type} (ev:α->J) (sc:Int->α->α)
   (hsc:∀ c a,ev (sc c a)=(c:J)*ev a) (c:Int) (t:J) :
   ∀ p:List α,qn ev t (zA sc c p)=(c:J)*qn ev t p
 | []=>by simp [zA,qn]
 | a :: p'=>by
   simp only [zA,qn,hsc,Kx ev sc hsc c t p'];ring
lemma Ky {α:Type} (ev:α->J) (mul:α->α->α)
   (hmul:∀ a b,ev (mul a b)=ev a*ev b) (a:α) (t:J) :
   ∀ q:List α,qn ev t (yR mul a q)=ev a*qn ev t q
 | []=>by simp [yR,qn]
 | b :: q'=>by
   simp only [yR,qn,hmul,Ky ev mul hmul a t q'];ring
lemma KF {α:Type} (ev:α->J) (iz:α->Bool)
   (hiz:∀ a,iz a=true->ev a=0) (t:J) :
   ∀ p:List α,uc iz p=true->qn ev t p=0
 | [],_=>rfl
 | a :: p',h=>by
   simp only [uc,Bool.and_eq_true] at h;simp [qn,hiz a h.1,KF ev iz hiz t p' h.2]
lemma zo {α:Type} (ev:α->J) (iz:α->Bool)
   (hiz:∀ a,iz a=true->ev a=0) (t:J) :
   ∀ p:List α,qn ev t (uW iz p)=qn ev t p
 | []=>rfl
 | a :: p'=>by
   have d:=zo ev iz hiz t p';unfold uW
   cases h:uW iz p' with
   | nil=>
     rw [h] at d;simp only [qn] at d
     by_cases ha:iz a=true
     · simp [ha,qn,hiz a ha,← d]
     · simp [ha,qn,← d]
   | cons b r=>
     rw [h] at d;change ev a+t*qn ev t (b :: r)=ev a+t*qn ev t p';rw [d]
def GD:P1->P1->P1:=Ms Int.add
def GS:P1->P1:=MO Int.neg
def GT (c:Int):P1->P1:=if c == 0 then fun _=>[] else zA Int.mul c
def MP:P1->P1->P1
 | [],_=>[]
 | _,[]=>[]
 | a :: p',q=>
   let d:=MP p' q
   if a == 0 then match d with | []=>[] | r=>0 :: r
   else
    let e:=zA Int.mul a q
    match d with | []=>e | r=>GD e (0 :: r)
def GU:P1->Bool:=uc (fun c=>c == 0)
def GO:P1->P1:=uW (fun c=>c == 0)
def GE:P2->P2->P2:=Ms GD
def GV:P2->P2:=MO GS
def GW (c:Int):P2->P2:=if c == 0 then fun _=>[] else zA GT c
def MQ:P2->P2->P2
 | [],_=>[]
 | _,[]=>[]
 | a :: p',q=>
   let d:=MQ p' q
   match a with
   | []=>match d with | []=>[] | r=>[] :: r
   | _=>
     let e:=yR MP a q
     match d with | []=>e | r=>GE e ([] :: r)
def GX:P2->Bool:=uc GU
def Gg:P2->P2:=fun p=>uW GU (p.map GO)
def GF:P3->P3->P3:=Ms GE
def GY:P3->P3:=MO GV
def GZ (c:Int):P3->P3:=if c == 0 then fun _=>[] else zA GW c
def MR:P3->P3->P3
 | [],_=>[]
 | _,[]=>[]
 | a :: p',q=>
   let d:=MR p' q
   match a with
   | []=>match d with | []=>[] | r=>[] :: r
   | _=>
     let e:=yR MQ a q
     match d with | []=>e | r=>GF e ([] :: r)
def B3:P3->Bool:=uc GX
def Gh:P3->P3:=fun p=>uW GX (p.map Gg)
def GG:P4->P4->P4:=Ms GF
def B4:P4->P4:=MO GY
def B5 (c:Int):P4->P4:=if c == 0 then fun _=>[] else zA GZ c
def MS:P4->P4->P4
 | [],_=>[]
 | _,[]=>[]
 | a :: p',q=>
   let d:=MS p' q
   match a with
   | []=>match d with | []=>[] | r=>[] :: r
   | _=>
     let e:=yR MR a q
     match d with | []=>e | r=>GG e ([] :: r)
def B6:P4->Bool:=uc B3
def Gi:P4->P4:=fun p=>uW B3 (p.map Gh)
def qM:P5->P5->P5:=Ms GG
def Gj:P5->P5:=MO B4
def yJ (p q:P5):P5:=qM p (Gj q)
def qE (c:Int):P5->P5:=if c == 0 then fun _=>[] else zA B5 c
def qg:P5->P5->P5
 | [],_=>[]
 | _,[]=>[]
 | a :: p',q=>
   let d:=qg p' q
   match a with
   | []=>match d with | []=>[] | r=>[] :: r
   | _=>
     let e:=yR MS a q
     match d with | []=>e | r=>qM e ([] :: r)
def B9:P5->Bool:=uc B6
def MT:P5->P5:=fun p=>uW B6 (p.map Gi)
def SW (p:P5):Nat->P5
 | 0=>[[[[[1]]]]]
 | n+1=>qg p (SW p n)
def yt (x:J):P1->J:=qn (fun c:Int=>(c:J)) x
def yn (x b:J):P2->J:=qn (yt x) b
def yo (x b s:J):P3->J:=qn (yn x b) s
def yp (x b s v:J):P4->J:=qn (yo x b s) v
def qL (x b s v k:J):P5->J:=qn (yp x b s v) k
lemma St (x:J) (p q:P1):yt x (GD p q)=yt x p+yt x q:=
 zJ _ _ (fun a b=>by change ((a+b:ℤ):J)=_;push_cast;rfl) x p q
lemma Gp (x:J) (p:P1):yt x (GS p)=-yt x p:=
 zK _ _ (fun a=>by change ((-a:ℤ):J)=_;push_cast;rfl) x p
lemma GH (x:J) (c:Int) (p:P1):yt x (GT c p)=(c:J)*yt x p:=by
 unfold GT
 by_cases hc:c == 0
 · rw [if_pos hc,beq_iff_eq.mp hc];simp [yt,qn]
 · rw [if_neg hc];exact Kx _ _ (fun a b=>by change ((a*b:ℤ):J)=_;push_cast;rfl) c x p
lemma SX (x:J) (p:P1) (h:GU p=true):yt x p=0:=
 KF _ _ (fun a d=>by simp [beq_iff_eq.mp d]) x p h
lemma Gk (x:J) (p:P1):yt x (GO p)=yt x p:=
 zo _ _ (fun a d=>by simp [beq_iff_eq.mp d]) x p
lemma Su (x:J):∀ p q:P1,yt x (MP p q)=yt x p*yt x q
 | [],_=>by simp [MP,yt,qn]
 | _ :: _,[]=>by simp [MP,yt,qn]
 | a :: p',b :: q'=>by
   have d:=Su x p' (b :: q');unfold MP
   by_cases ha:a == 0
   · have f:a=0:=beq_iff_eq.mp ha;rw [if_pos ha]
     cases h:MP p' (b :: q') with
     | nil=>
       rw [h] at d;simp only [yt,qn,f,Int.cast_zero,XB] at d ⊢;linear_combination x*d
     | cons c r=>
       rw [h] at d;simp only [yt,qn,f,Int.cast_zero,XB] at d ⊢;linear_combination x*d
   · rw [if_neg ha]
     have e:yt x (zA Int.mul a (b :: q'))=(a:J)*yt x (b :: q'):=
       Kx _ _ (fun u w=>by change ((u*w:ℤ):J)=_;push_cast;rfl) a x (b :: q')
     cases h:MP p' (b :: q') with
     | nil=>
       rw [h] at d;simp only [yt,qn] at d e ⊢;linear_combination e+x*d
     | cons c r=>
       rw [h] at d;rw [St,e];simp only [yt,qn,Int.cast_zero,XB] at d ⊢;linear_combination x*d
lemma uC {α:Type} (ev:α->J) (f:α->α) (hf:∀ a,ev (f a)=ev a) (t:J) :∀ p:List α,qn ev t (p.map f)=qn ev t p
 | []=>rfl
 | a :: p'=>by simp [qn,hf,uC ev f hf t p']
lemma Sv (x b:J) (p q:P2):yn x b (GE p q)=yn x b p+yn x b q:=
 zJ _ _ (St x) b p q
lemma Gq (x b:J) (p:P2):yn x b (GV p)=-yn x b p:=
 zK _ _ (Gp x) b p
lemma GI (x b:J) (c:Int) (p:P2):yn x b (GW c p)=(c:J)*yn x b p:=by
 unfold GW;by_cases hc:c == 0
 · rw [if_pos hc,beq_iff_eq.mp hc];simp [yn,qn]
 · rw [if_neg hc];exact Kx _ _ (GH x) c b p
lemma SY (x b:J) (p:P2) (h:GX p=true):yn x b p=0:=
 KF _ _ (SX x) b p h
lemma Gl (x b:J) (p:P2):yn x b (Gg p)=yn x b p:=by unfold Gg;rw [yn,zo _ _ (SX x),uC _ _ (Gk x)]
lemma Sw (x b:J):∀ p q:P2,yn x b (MQ p q)=yn x b p*yn x b q
 | [],_=>by simp [MQ,yn,qn]
 | _ :: _,[]=>by simp [MQ,yn,qn]
 | a :: p',c :: q'=>by
   have e:=Sw x b p' (c :: q');unfold MQ
   cases a with
   | nil=>
     cases h:MQ p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [yn,qn,yt,XB] at e ⊢;linear_combination b*e
     | cons d r=>
       rw [h] at e;simp only [yn,qn,yt,XB] at e ⊢;linear_combination b*e
   | cons a0 a'=>
     have f:yn x b (yR MP (a0 :: a') (c :: q'))=yt x (a0 :: a')*yn x b (c :: q'):=Ky _ _ (Su x) _ b _
     cases h:MQ p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [yn,qn] at e f ⊢;linear_combination f+b*e
     | cons d r=>
       rw [h] at e;rw [Sv,f];simp only [yn,qn,yt,XB] at e ⊢;linear_combination b*e
lemma Sx (x b s:J) (p q:P3):yo x b s (GF p q)=yo x b s p+yo x b s q:=
 zJ _ _ (Sv x b) s p q
lemma Gr (x b s:J) (p:P3):yo x b s (GY p)=-yo x b s p:=
 zK _ _ (Gq x b) s p
lemma GJ (x b s:J) (c:Int) (p:P3):yo x b s (GZ c p)=(c:J)*yo x b s p:=by
 unfold GZ;by_cases hc:c == 0
 · rw [if_pos hc,beq_iff_eq.mp hc];simp [yo,qn]
 · rw [if_neg hc];exact Kx _ _ (GI x b) c s p
lemma SZ (x b s:J) (p:P3) (h:B3 p=true):yo x b s p=0:=
 KF _ _ (SY x b) s p h
lemma Gm (x b s:J) (p:P3):yo x b s (Gh p)=yo x b s p:=by unfold Gh;rw [yo,zo _ _ (SY x b),uC _ _ (Gl x b)]
lemma Sy (x b s:J):∀ p q:P3,yo x b s (MR p q)=yo x b s p*yo x b s q
 | [],_=>by simp [MR,yo,qn]
 | _ :: _,[]=>by simp [MR,yo,qn]
 | a :: p',c :: q'=>by
   have e:=Sy x b s p' (c :: q');unfold MR
   cases a with
   | nil=>
     cases h:MR p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [yo,qn,yn,XB] at e ⊢;linear_combination s*e
     | cons d r=>
       rw [h] at e;simp only [yo,qn,yn,XB] at e ⊢;linear_combination s*e
   | cons a0 a'=>
     have f:yo x b s (yR MQ (a0 :: a') (c :: q'))=yn x b (a0 :: a')*yo x b s (c :: q'):=Ky _ _ (Sw x b) _ s _
     cases h:MR p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [yo,qn] at e f ⊢;linear_combination f+s*e
     | cons d r=>
       rw [h] at e;rw [Sx,f];simp only [yo,qn,yn,XB] at e ⊢;linear_combination s*e
lemma Sz (x b s v:J) (p q:P4):yp x b s v (GG p q)=yp x b s v p+yp x b s v q:=
 zJ _ _ (Sx x b s) v p q
lemma Gs (x b s v:J) (p:P4):yp x b s v (B4 p)=-yp x b s v p:=
 zK _ _ (Gr x b s) v p
lemma GK (x b s v:J) (c:Int) (p:P4):yp x b s v (B5 c p)=(c:J)*yp x b s v p:=by
 unfold B5;by_cases hc:c == 0
 · rw [if_pos hc,beq_iff_eq.mp hc];simp [yp,qn]
 · rw [if_neg hc];exact Kx _ _ (GJ x b s) c v p
lemma G0 (x b s v:J) (p:P4) (h:B6 p=true):yp x b s v p=0:=
 KF _ _ (SZ x b s) v p h
lemma Gn (x b s v:J) (p:P4):yp x b s v (Gi p)=yp x b s v p:=by unfold Gi;rw [yp,zo _ _ (SZ x b s),uC _ _ (Gm x b s)]
lemma SA (x b s v:J):∀ p q:P4,yp x b s v (MS p q)=yp x b s v p*yp x b s v q
 | [],_=>by simp [MS,yp,qn]
 | _ :: _,[]=>by simp [MS,yp,qn]
 | a :: p',c :: q'=>by
   have e:=SA x b s v p' (c :: q');unfold MS
   cases a with
   | nil=>
     cases h:MS p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [yp,qn,yo,XB] at e ⊢;linear_combination v*e
     | cons d r=>
       rw [h] at e;simp only [yp,qn,yo,XB] at e ⊢;linear_combination v*e
   | cons a0 a'=>
     have f:yp x b s v (yR MR (a0 :: a') (c :: q'))=yo x b s (a0 :: a')*yp x b s v (c :: q'):=Ky _ _ (Sy x b s) _ v _
     cases h:MS p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [yp,qn] at e f ⊢;linear_combination f+v*e
     | cons d r=>
       rw [h] at e;rw [Sz,f];simp only [yp,qn,yo,XB] at e ⊢;linear_combination v*e
lemma z7 (x b s v k:J) (p q:P5) :qL x b s v k (qM p q)=qL x b s v k p+qL x b s v k q:=
 zJ _ _ (Sz x b s v) k p q
lemma SB (x b s v k:J) (p:P5) :qL x b s v k (Gj p)=-qL x b s v k p:=
 zK _ _ (Gs x b s v) k p
lemma uD (x b s v k:J) (p q:P5) :qL x b s v k (yJ p q)=qL x b s v k p-qL x b s v k q:=by rw [yJ,z7,SB,sub_eq_add_neg]
lemma M4 (x b s v k:J) (c:Int) (p:P5) :qL x b s v k (qE c p)=(c:J)*qL x b s v k p:=by
 unfold qE;by_cases hc:c == 0
 · rw [if_pos hc,beq_iff_eq.mp hc];simp [qL,qn]
 · rw [if_neg hc];exact Kx _ _ (GK x b s v) c k p
lemma GM (x b s v k:J) (p:P5) (h:B9 p=true):qL x b s v k p=0:=
 KF _ _ (G0 x b s v) k p h
lemma Go (x b s v k:J) (p:P5):qL x b s v k (MT p)=qL x b s v k p:=by unfold MT;rw [qL,zo _ _ (G0 x b s v),uC _ _ (Gn x b s v)]
lemma zB (x b s v k:J):∀ p q:P5,qL x b s v k (qg p q)=qL x b s v k p*qL x b s v k q
 | [],_=>by simp [qg,qL,qn]
 | _ :: _,[]=>by simp [qg,qL,qn]
 | a :: p',c :: q'=>by
   have e:=zB x b s v k p' (c :: q');unfold qg
   cases a with
   | nil=>
     cases h:qg p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [qL,qn,yp,XB] at e ⊢;linear_combination k*e
     | cons d r=>
       rw [h] at e;simp only [qL,qn,yp,XB] at e ⊢;linear_combination k*e
   | cons a0 a'=>
     have f:qL x b s v k (yR MS (a0 :: a') (c :: q'))=yp x b s v (a0 :: a')*qL x b s v k (c :: q'):=Ky _ _ (SA x b s v) _ k _
     cases h:qg p' (c :: q') with
     | nil=>
       rw [h] at e;simp only [qL,qn] at e f ⊢;linear_combination f+k*e
     | cons d r=>
       rw [h] at e;rw [z7,f];simp only [qL,qn,yp,XB] at e ⊢;linear_combination k*e
lemma SC (x b s v k:J) (p:P5):∀ n:Nat,qL x b s v k (SW p n)=qL x b s v k p^n
 | 0=>by simp [SW,qL,yp,yo,yn,yt,qn]
 | n+1=>by simp [SW,zB,SC x b s v k p n,pow_succ']
lemma Mn (x b s v k:J):∀ (l:List P5) (acc:P5),qL x b s v k (l.foldl qM acc)=qL x b s v k acc+(l.map (qL x b s v k)).sum
 | [],acc=>by simp
 | a :: l',acc=>by
   simp only [List.foldl_cons,List.map_cons,List.sum_cons,Mn x b s v k l',z7];ring
def C (c:Int):P5:=if c == 0 then [] else [[[[[c]]]]]
def X:P5:=[[[[[0,1]]]]]
def B:P5:=[[[[[],[1]]]]]
def S:P5:=[[[[],[[1]]]]]
def V:P5:=[[[],[[[1]]]]]
def K:P5:=[[],[[[[1]]]]]
lemma So (x b s v k:J) (c:Int):qL x b s v k (C c)=(c:J):=by
 unfold C;by_cases hc:c == 0
 · rw [if_pos hc,beq_iff_eq.mp hc];simp [qL,qn]
 · rw [if_neg hc];simp [qL,yp,yo,yn,yt,qn]
lemma GQ (x b s v k:J):qL x b s v k X=x:=by simp [X,qL,yp,yo,yn,yt,qn]
lemma Rx (x b s v k:J):qL x b s v k B=b:=by simp [B,qL,yp,yo,yn,yt,qn]
lemma Mz (x b s v k:J):qL x b s v k S=s:=by simp [S,qL,yp,yo,yn,yt,qn]
lemma MA (x b s v k:J):qL x b s v k V=v:=by simp [V,qL,yp,yo,yn,yt,qn]
lemma MB (x b s v k:J):qL x b s v k K=k:=by simp [K,qL,yp,yo,yn,yt,qn]
def uZ (Y:P5):P5:=
 let u:=yJ (qE 2 Y) B;let a:=qg u u
 qM (qM (yJ (qg a a) (qE 2 (qg S a))) (qE 8 (qg K u))) V
def Ry (Y:P5):P5:=
 let u:=yJ (qE 2 Y) B;let a:=qg u u
 qM (qM (yJ (qg a a) (qE 2 (qg S a))) (qE (-8) (qg K u))) V
def Sa (m:P5):P5:=
 let a:=qM (C 1) B;let d:=qg B B;let e:=qg B d;let f:=qg B e;let j:=qg B f
 let k:=qM (C 2) (qM (qE 12 B)
   (qM (qE 27 d) (qM (qE 29 e) (qM (qE 15 f) (qE 3 j)))))
 let g:=yJ (yJ (yJ k
    (qg S (qM (C 1) (qM (qE 5 B) (qM (qE 6 d) (qE 2 e))))))
    (qg a V)) (qE 2 K)
 let l:=qE 8 (qM (yJ (SW a 3) (qg a S)) (qE 2 K))
 let n:=yJ (yJ (yJ (yJ (yJ (qE 20 (qg a S))
    (qE 24 K)) (C 24)) (qE 64 B)) (qE 60 d)) (qE 20 e)
 let p:=qE 32 a;let q:=qE (-64) a;let h:=qg m m;let i:=qg m h;let r:=qg m i
 qM (qE 16 g) (qM (qE 8 (qg m l))
  (qM (qE 4 (qg h n)) (qM (qE 2 (qg i p)) (qg r q))))
def Sb (m:P5) (B0:P5):P5:=
 let d:=qM m (C 1);let g:=qg B0 B0;let v0:=qg B0 g;let v1:=qg g g;let t:=qM (yJ (yJ v1 (qE 2 (qg S g))) (qE 8 (qg K B0))) V;let A:=yJ (qE 3 g) S;let v:=yJ (yJ v0 (qg B0 S)) (qE 2 K);let e:=qM g S;let j:=MT <| yJ (qM (qE 2 (qg A A)) t) (qE 16 (qg B0 v));let W:=MT (yJ (qE 2 (qg e e)) j);let x:=MT <| yJ (qE 4 (qg v v)) (qg A t);let y:=MT <| qg t t;let f:=qg m m;let k:=qg m f;let n:=qg m k;let p0:=qM (qE 43680 n) (qM (qE 41264 k) (qM (qE 17360 f) (qM (qE 3728 m) (C 336))));let p1:=qM (qE 29088 n) (qM (qE 38832 k) (qM (qE 23888 f) (qM (qE 6672 m) (C 720))));let p2:=qM (qE 7328 n) (qM (qE (-1232) k) (qM (qE (-8752) f) (qM (qE (-4976) m) (C (-688)))));let p3:=qM (qE 1344 n) (qM (qE 2960 k) (qM (qE 3248 f) (qM (qE 1712 m) (C 336))));let p4:=qM (qE 1728 n) (qM (qE 4304 k) (qM (qE 4976 f) (qM (qE 2672 m) (C 528))));let h:=qM (qE 2 m) (C 1);let F:=qM (qE 4 m) (C 3);let G:=qM (qE 4 m) (C 1);let l:=qg d d;let M:=qg d l;let i:=qg l l;let N:=qg d i;let d6:=qg l i;let d7:=qg M i;let d9:=qg i N;let a:=qg e e;let W2:=qg W W;let Q:=qM (qE 4792 f) (qM (qE 3348 m) (C 604));let R:=qM (qE 136 f) (qM (qE 364 m) (C 100));let U:=qM (qE 48 f) (qM (qE 44 m) (C 12));let Y:=qM (qE 80 f) (qM (qE 92 m) (C 28))
 let t1:=qE 4 (qg d9 p0);let t2:=qE (-8) (qg (qg d7 p1) e);let t3:=qE 2 (qg (qg N p2) j);let t4:=qE (-16) (qg (qg M p3) x);let t5:=qg (qg d p4) y;let t6:=qE 16 (qg (qg d7 Q) a);let t7:=qE (-256) (qg (qg d6 (qM (qE 94 m) (C 31))) (qg e a));let t8:=qE 32 (qg (qg N R) (qg e j));let t9:=qE (64*51) (qg (qg i h) (qg a a));let v4:=qE (-64) (qg (qg i (qM (qE 58 m) (C 37))) (qg a j));let v5:=qE 128 (qg (qg M U) (qg e x));let v6:=qE 16 (qg (qg i (qM (qE 14 m) (C 23))) (qg j j));let p:=qE (-160) (qg (qg l h) (qg e W2));let q:=qE (-128) (qg (qg l G) (qg W x));let v7:=qE (-8) (qg (qg d Y) (qg e y));let r:=qE 8 (qg h (qg W W2));let s:=qE (-8) (qg F (qg W y))
 MT ([t1,t2,t3,t4,t5,t6,t7,t8,t9,v4,v5,v6,p,q,v7,r,s].foldl qM [])
def uX:P5:=
 let g:=yJ (qE 2 X) (C 1);let n:=qM (qE 2 X) (C 1);let j:=qM X B;let l:=qM j (C 1);let k:=yJ (yJ X (C 1)) B;let h:=yJ (yJ X (C 2)) B;let e:=Ry (Gj X);let d:=Ry (yJ X (C 1));let f:=uZ (qE 2 X);let a:=uZ (yJ (qE (-2) X) (C 1));let p:=qg j (qg l (qg e (qg f (Sb g (qM B (C 2))))));let q:=Gj (qg k (qg h (qg d (qg a (Sb g B)))));let i:=qg X X;let m:=qg i i;let r:=qg i m
 let u6:=yJ (qM (yJ (qE 4 r) (qE 4 (qg S m)))
   (qg (yJ (qg S S) V) i)) (qE 4 (qg K K))
 let s:=qE (-512) (qg (yJ (qE 4 X) (C 1))
  (qg (qM (qE 4 X) (C 1))
  (qg j (qg h (qg u6 (qg (Sa n) (qg e d)))))))
 let t:=qE 4 (qg X (qg g (qg (Sa g)
  (qg (uZ g) (qg f (qg (uZ (qE (-2) X)) a))))))
 qM (qM p q) (qM s t)
set_option maxHeartbeats 1000000 in
theorem Sc:B9 uX=true:=by rfl
lemma SI (x b s v k:J) (Y:P5) :qL x b s v k (uZ Y)=qi (qL x b s v k Y) b s v k:=by simp only [uZ,qi,z7,uD,zB,M4,Rx,Mz,MA,MB];push_cast;ring
lemma SJ (x b s v k:J) (Y:P5) :qL x b s v k (Ry Y)=qX (qL x b s v k Y) b s v k:=by simp only [Ry,qX,z7,uD,zB,M4,Rx,Mz,MA,MB];push_cast;ring
lemma G2 (x b s v k:J) (m:P5) :qL x b s v k (Sa m)=yF (qL x b s v k m) b s v k:=by simp only [Sa,yF,z7,uD,zB,M4,SC,So,Rx,Mz,MA,MB];push_cast;ring
lemma G3 (x b s v k:J) (m a:P5) :qL x b s v k (Sb m a)=y6 (qL x b s v k m) (qL x b s v k a) s v k:=by simp only [Sb,y6,Go,Mn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z7,uD,zB,M4,So,Mz,MA,MB];simp only [qL,qn];push_cast;ring
end FastPoly
theorem u7 (x b a v d:J) :Kc x b a v d*y6 (2*x-1) (b+2) a v d - y7 x b a v d*y6 (2*x-1) b a v d - Ks x b a v d*yF (2*x+1) b a v d+Kt x b a v d*yF (2*x-1) b a v d=0:=by
 have e:qL x b a v d uX=0:=GM x b a v d uX Sc;rw [← e];simp only [uX,z7,uD,SB,zB,M4,SI,SJ,G2,G3,So,GQ,Rx,Mz,MA,MB,Kc,y7,Ks,Kt,u6];push_cast;have f:(x+b)+1=x+1+b:=by ring
 rw [f];ring
theorem M5 (b a v d:J) :8*(1+b)*((b+2)*qi 0 b a v d-b*qi (-1) b a v d)+yF 1 b a v d=0:=by simp only [qi,yF];ring
theorem RJ (b a v d:J) :16*(1+b)^2*qi (-1) b a v d+32*(b+2)*(1+b)*qi 0 b a v d+16*(1+b)^2*qi 0 b a v d+32*(1+b)^2*(qi (-1) b a v d+qi 0 b a v d)+32*(b+2)*(1+b)^2*qK 0 b a d+32*b*(1+b)^2*qK (-1) b a d+2*(1+b)*yF 1 b a v d*4+2*yF 1 b a v d+4*(1+b)*yV 1 b a d=0:=by simp only [qi,qK,yF,yV];ring
end MO487665.PolyCert
namespace MO487665.MasterI
open Complex OMA.S_mo_487665 MO487665.PolyCert
noncomputable section
def qF (b t2 t3 t4:J):J:=(b+t2+t3-t4)/2
def qG (b t2 t3 t4:J):J:=(b+t2-t3+t4)/2
def qH (b t2 t3 t4:J):J:=(b-t2+t3+t4)/2
def ql (b t2 t3 t4:J):J:=(-b+t2+t3+t4)/2
def qY (b t2 t3 t4:J):J:=(b+t2+t3+t4)/2
def qZ (b t2 t3 t4:J):J:=(b+t2-t3-t4)/2
def y0 (b t2 t3 t4:J):J:=(b-t2+t3-t4)/2
def y1 (b t2 t3 t4:J):J:=(b-t2-t3+t4)/2
def qc (b t2 t3 t4:J):J:=b*t2*t3*t4
def qq (b t2 t3 t4:J):J:=qF b t2 t3 t4*qG b t2 t3 t4*qH b t2 t3 t4*ql b t2 t3 t4
def qa (b t2 t3 t4:J):J:=qY b t2 t3 t4*qZ b t2 t3 t4*y0 b t2 t3 t4*y1 b t2 t3 t4
def q1 (t2 t3 t4:J):J:=t2^2+t3^2+t4^2
def KX (t2 t3 t4:J):J:=t2^2*t3^2+t2^2*t4^2+t3^2*t4^2
def q9 (t2 t3 t4:J):J:=(q1 t2 t3 t4)^2-4*KX t2 t3 t4
def q6 (t2 t3 t4:J):J:=t2*t3*t4
lemma Rl (b a d e:J) :qc b a d e-qa b a d e=qq b a d e:=by simp only [qc,qa,qq,qF,qG,qH,ql,qY,qZ,y0,y1];ring
lemma KL (b a d e:J):qF (b+2) a d e=qF b a d e+1:=by simp only [qF];ring
lemma KM (b a d e:J):qG (b+2) a d e=qG b a d e+1:=by simp only [qG];ring
lemma KN (b a d e:J):qH (b+2) a d e=qH b a d e+1:=by simp only [qH];ring
lemma KO (b a d e:J):ql (b+2) a d e=ql b a d e-1:=by simp only [ql];ring
lemma zW (b a d e:J):qY (b+2) a d e=qY b a d e+1:=by simp only [qY];ring
lemma zX (b a d e:J):qZ (b+2) a d e=qZ b a d e+1:=by simp only [qZ];ring
lemma zY (b a d e:J):y0 (b+2) a d e=y0 b a d e+1:=by simp only [y0];ring
lemma zZ (b a d e:J):y1 (b+2) a d e=y1 b a d e+1:=by simp only [y1];ring
lemma yb (X b a d e:J) :qi X b (q1 a d e) (q9 a d e) (q6 a d e)=16*(X-qF b a d e)*(X-qG b a d e)*(X-qH b a d e)*(X+ql b a d e):=by simp only [qi,q1,KX,q9,q6,qF,qG,qH,ql];ring
lemma yS (X b a d e:J) :qX X b (q1 a d e) (q9 a d e) (q6 a d e)=16*(X-qY b a d e)*(X-qZ b a d e)*(X-y0 b a d e)*(X-y1 b a d e):=by simp only [qX,q1,KX,q9,q6,qY,qZ,y0,y1];ring
lemma M7 (X a d e:J) :u6 X (q1 a d e) (q9 a d e) (q6 a d e)=4*(X^2-a^2)*(X^2-d^2)*(X^2-e^2):=by simp only [u6,q1,KX,q9,q6];ring
lemma R0 (b a d e:J) :qi 0 b (q1 a d e) (q9 a d e) (q6 a d e)=-16*qq b a d e:=by rw [yb];simp only [qq];ring
lemma M8 (b a d e:J) :qi (-1) b (q1 a d e) (q9 a d e) (q6 a d e)=-16*qq (b+2) a d e:=by rw [yb];simp only [qq,KL,KM,KN,KO];ring
lemma SK (b a d e:J) :qX 0 b (q1 a d e) (q9 a d e) (q6 a d e)=16*qa b a d e:=by rw [yS];simp only [qa];ring
lemma Sd (X b a d e:J)
  (f:X-qF b a d e≠0) (g:X-qG b a d e≠0)
  (h:X-qH b a d e≠0) (i:X+ql b a d e≠0) :
  qK X b (q1 a d e) (q6 a d e) / qi X b (q1 a d e) (q9 a d e) (q6 a d e)=1/(X-qF b a d e)+1/(X-qG b a d e)+1/(X-qH b a d e)+1/(X+ql b a d e):=by
 rw [yb];field_simp [f,g,h,i];simp only [qK,q1,q6,qF,qG,qH,ql];ring
lemma Se (X b a d e:J)
  (f:X-qY b a d e≠0) (g:X-qZ b a d e≠0)
  (h:X-y0 b a d e≠0) (i:X-y1 b a d e≠0) :
  y8 X b (q1 a d e) (q6 a d e) / qX X b (q1 a d e) (q9 a d e) (q6 a d e)=1/(X-qY b a d e)+1/(X-qZ b a d e)+1/(X-y0 b a d e)+1/(X-y1 b a d e):=by
 rw [yS];field_simp [f,g,h,i];simp only [y8,q1,q6,qY,qZ,y0,y1];ring
def y3 (m B0 s1 v k3:J):J:=
 let d:=m+1;let f:=B0^4-2*s1*B0^2-8*k3*B0+v;let A:=3*B0^2-s1;let B:=B0^3-B0*s1-2*k3;let a:=B0^2+s1;let e:=2*A^2+f-16*B0*B;let W:=2*a^2-e;let g:=4*B^2-A*f;let h:=f^2;let t:=43680*m^4+41264*m^3+17360*m^2+3728*m+336;let i:=4*43680*m^3+3*41264*m^2+2*17360*m+3728;let x:=29088*m^4+38832*m^3+23888*m^2+6672*m+720;let j:=4*29088*m^3+3*38832*m^2+2*23888*m+6672;let y:=7328*m^4-1232*m^3-8752*m^2-4976*m-688;let k:=4*7328*m^3-3*1232*m^2-2*8752*m-4976;let F:=1344*m^4+2960*m^3+3248*m^2+1712*m+336;let l:=4*1344*m^3+3*2960*m^2+2*3248*m+1712;let G:=1728*m^4+4304*m^3+4976*m^2+2672*m+528;let n:=4*1728*m^3+3*4304*m^2+2*4976*m+2672;let M:=4792*m^2+3348*m+604;let p:=2*4792*m+3348;let N:=136*m^2+364*m+100;let q:=2*136*m+364;let Q:=48*m^2+44*m+12;let r:=2*48*m+44;let R:=80*m^2+92*m+28;let s:=2*80*m+92
 4*(9*d^8*t+d^9*i) - 8*(7*d^6*x+d^7*j)*a+2*(5*d^4*y+d^5*k)*e - 16*(3*d^2*F+d^3*l)*g+(G+d*n)*h+16*(7*d^6*M+d^7*p)*a^2 - 256*(6*d^5*(94*m+31)+d^6*94)*(a*a^2)+32*(5*d^4*N+d^5*q)*(a*e)+(64*51)*(4*d^3*(2*m+1)+d^4*2)*(a^2*a^2) - 64*(4*d^3*(58*m+37)+d^4*58)*(a^2*e)+128*(3*d^2*Q+d^3*r)*(a*g)+16*(4*d^3*(14*m+23)+d^4*14)*(e*e) - 160*(2*d*(2*m+1)+d^2*2)*(a*W^2) - 128*(2*d*(4*m+1)+d^2*4)*(W*g) - 8*(R+d*s)*(a*h)+16*(W*W^2) - 32*(W*h)
lemma yy (a b x:J) :HasDerivAt (fun t:J=>a*t+b) a x:=by simpa [XE] using ((ZE x).const_mul a).add_const b
lemma Kj (a b x:J) :HasDerivAt (fun t:J=>a*t-b) a x:=by simpa [XE] using ((ZE x).const_mul a).sub_const b
lemma R9 {f:J->J} {d a b x:J}
  (e:HasDerivAt f d (a*x+b)) :
  HasDerivAt (fun t=>f (a*t+b)) (d*a) x:=by
 simpa [comp_def] using e.comp x (yy a b x)
lemma yL {f:J->J} {d a b x:J}
  (e:HasDerivAt f d (a*x-b)) :
  HasDerivAt (fun t=>f (a*t-b)) (d*a) x:=by
 simpa [comp_def] using e.comp x (Kj a b x)
lemma zb (b a v d X:J) :HasDerivAt (fun t=>qi t b a v d) (qK X b a d) X:=by
 unfold qi qK;have e:=Kj 2 b X
 have h:=(((e.fun_pow 4).fun_sub ((e.fun_pow 2).const_mul (2*a))).fun_add
  (e.const_mul (8*d))).add_const v
 exact h.congr_deriv (by norm_num;ring)
lemma M9 (b a v d X:J) :HasDerivAt (fun t=>qX t b a v d) (y8 X b a d) X:=by
 unfold qX y8;have e:=Kj 2 b X
 have h:=(((e.fun_pow 4).fun_sub ((e.fun_pow 2).const_mul (2*a))).fun_sub
  (e.const_mul (8*d))).add_const v
 exact h.congr_deriv (by norm_num;ring)
lemma Mo (b a v d m:J) :HasDerivAt (fun t=>yF t b a v d) (yV m b a d) m:=by
 unfold yF yV;dsimp only;set j:=2+12*b+27*b^2+29*b^3+15*b^4+3*b^5 - a*(1+5*b+6*b^2+2*b^3)-(1+b)*v-2*d;set e:=8*((1+b)^3-(1+b)*a+2*d);set f:=20*(1+b)*a-24*d-24-64*b-60*b^2-20*b^3;set g:=32*(1+b);set h:=-64*(1+b)
 have k:HasDerivAt (fun t:J=>8*t*e) (8*e) m:=
  (((ZE m).const_mul (8:J)).mul_const e).congr_deriv (by ring)
 have l:HasDerivAt (fun t:J=>4*t^2*f) (8*m*f) m:=
  (((ZF 2 m).const_mul (4:J)).mul_const f).congr_deriv (by simp only [cast_ofNat];ring)
 have n:HasDerivAt (fun t:J=>2*t^3*g) (6*m^2*g) m:=
  (((ZF 3 m).const_mul (2:J)).mul_const g).congr_deriv (by simp only [cast_ofNat];ring)
 have p:HasDerivAt (fun t:J=>t^4*h) (4*m^3*h) m:=
  ((ZF 4 m).mul_const h).congr_deriv (by norm_num)
 have i:=((((hasDerivAt_const m (16*j)).fun_add k).fun_add l).fun_add n).fun_add p;exact i.congr_deriv (by ring)
lemma zc (a d e a1 f m:J) :HasDerivAt (fun t:J=>a*t^4+d*t^3+e*t^2+a1*t+f)
   (4*a*m^3+3*d*m^2+2*e*m+a1) m:=by
 have h:=(((((ZF 4 m).const_mul a).fun_add ((ZF 3 m).const_mul d)).fun_add
  ((ZF 2 m).const_mul e)).fun_add ((ZE m).const_mul a1)).add_const f
 exact h.congr_deriv (by norm_num;ring)
lemma MU (a d e a1 f m:J) :HasDerivAt (fun t:J=>a*t^4-d*t^3-e*t^2-a1*t-f)
   (4*a*m^3-3*d*m^2-2*e*m-a1) m:=by
 have h:=(((((ZF 4 m).const_mul a).fun_sub ((ZF 3 m).const_mul d)).fun_sub
  ((ZF 2 m).const_mul e)).fun_sub ((ZE m).const_mul a1)).sub_const f
 exact h.congr_deriv (by norm_num;ring)
lemma zd (a a1 d m:J) :HasDerivAt (fun t:J=>a*t^2+a1*t+d) (2*a*m+a1) m:=by have h:=(((ZF 2 m).const_mul a).fun_add ((ZE m).const_mul a1)).add_const d;exact h.congr_deriv (by norm_num;ring)
lemma zv (e f v h m:J) :HasDerivAt (fun t=>y6 t e f v h) (y3 m e f v h) m:=by
 unfold y6 y3;dsimp only;set i:=e^4-2*f*e^2-8*h*e+v;set A:=3*e^2-f;set B:=e^3-e*f-2*h;set d:=e^2+f;set g:=2*A^2+i-16*e*B;set W:=2*d^2-g;set j:=4*B^2-A*i;set k:=i^2;have l:HasDerivAt (fun t:J=>t+1) 1 m:=(ZE m).add_const 1;have a:∀ n:ℕ,HasDerivAt (fun t:J=>(t+1)^n) ((n:J)*(m+1)^(n-1)) m:=by intro n;exact (l.fun_pow n).congr_deriv (by ring)
 have q:=zc 43680 41264 17360 3728 336 m;have r:=zc 29088 38832 23888 6672 720 m;have s:=MU 7328 1232 8752 4976 688 m;have x:=zc 1344 2960 3248 1712 336 m;have y:=zc 1728 4304 4976 2672 528 m;have F:=zd 4792 3348 604 m;have G:=zd 136 364 100 m;have M:=zd 48 44 12 m;have N:=zd 80 92 28 m;have h1:=(((a 9).const_mul 4).fun_mul q);have h2:=(((a 7).fun_mul r).const_mul (8:J)).mul_const d;have h3:=(((a 5).fun_mul s).const_mul (2:J)).mul_const g;have h4:=(((a 3).fun_mul x).const_mul (16:J)).mul_const j;have h5:=(l.fun_mul y).mul_const k;have h6:=(((a 7).fun_mul F).const_mul (16:J)).mul_const (d^2);have h7:=(((a 6).fun_mul (yy 94 31 m)).const_mul (256:J)).mul_const (d*d^2);have h8:=(((a 5).fun_mul G).const_mul (32:J)).mul_const (d*g);have h9:=(((a 4).fun_mul (yy 2 1 m)).const_mul (64*51:J)).mul_const (d^2*d^2);have Q:=(((a 4).fun_mul (yy 58 37 m)).const_mul (64:J)).mul_const (d^2*g);have R:=(((a 3).fun_mul M).const_mul (128:J)).mul_const (d*j);have U:=(((a 4).fun_mul (yy 14 23 m)).const_mul (16:J)).mul_const (g*g);have Y:=(((a 2).fun_mul (yy 2 1 m)).const_mul (160:J)).mul_const (d*W^2);have v0:=(((a 2).fun_mul (yy 4 1 m)).const_mul (128:J)).mul_const (W*j)
 have v1:=((l.fun_mul N).const_mul (8:J)).mul_const (d*k);have v2:=((yy 2 1 m).const_mul (8:J)).mul_const (W*W^2);have v3:=((yy 4 3 m).const_mul (8:J)).mul_const (W*k);have p:=(((((((((((((((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5).fun_add h6).fun_sub h7).fun_add h8).fun_add h9).fun_sub Q).fun_add R).fun_add U).fun_sub Y).fun_sub v0).fun_sub v1).fun_add v2).fun_sub v3;exact p.congr_deriv (by norm_num;ring)
lemma Sf (a v d x:J) :HasDerivAt (fun t=>u6 t a v d)
   (24*x^5-16*a*x^3+2*(a^2-v)*x) x:=by
 unfold u6
 have h:=((((ZF 6 x).const_mul (4:J)).fun_sub
  ((ZF 4 x).const_mul (4*a))).fun_add
  ((ZF 2 x).const_mul (a^2-v))).sub_const (4*d^2)
 exact h.congr_deriv (by norm_num;ring)
lemma Ge (x a d e:J)
  (f:x^2-a^2≠0) (g:x^2-d^2≠0) (h:x^2-e^2≠0) :
  (24*x^5-16*q1 a d e*x^3+2*((q1 a d e)^2-q9 a d e)*x) / u6 x (q1 a d e) (q9 a d e) (q6 a d e)=2*x/(x^2-a^2)+2*x/(x^2-d^2)+2*x/(x^2-e^2):=by
 rw [M7];field_simp [f,g,h];simp only [q1,KX,q9];ring
lemma qW {a:D} (u:J):q0 a (-u)=q0 a u:=by unfold q0;congr 1;ext n;ring
lemma KG {a:D} (f:0 < a) {u:J}
  (g:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0) :
  q0 (a+1) u-q0 a u=-(2*u^2/((a:J)*((a:J)^2-u^2))):=by
 have h:=yl f g;have d:=h.tsum_eq_zero_add;have e:q0 (a+1) u=∑' n:ℕ,2*u^2/(((((n+1:ℕ):J)+(a:J))*((((n+1:ℕ):J)+(a:J))^2-u^2))):=by unfold q0;congr 1;ext n;push_cast;ring_nf
 have i:(2*u^2/((((0:ℕ):J)+(a:J))*((((0:ℕ):J)+(a:J))^2-u^2)))=2*u^2/((a:J)*((a:J)^2-u^2)):=by simp
 change q0 (a+1) u-(∑' n:ℕ,2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2)))=_;rw [e,d,i];ring
lemma Ma {a:D} (g:0 < a) {u:J}
  (h:u+(a:J)≠0) (i:u+1-(a:J)≠0)
  (j:u+1+(a:J)≠0) (k:u+2-(a:J)≠0)
  (p:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0)
  (l:∀ n:ℕ,((n:J)+(a:J))^2-(u+1)^2≠0)
  (q:∀ n:ℕ,((n:J)+(a:J))^2-(u+2)^2≠0) :
  q0 a (u+2)-q0 a u=-(1/(u+(a:J))+1/(u+1-(a:J))+1/(u+1+(a:J))+1/(u+2-(a:J))):=by
 have m:=yT g h i p l
 have e:=yT g j (by convert k using 1;ring) l
  (by intro n;convert q n using 1;ring)
 have f:u+1+1=u+2:=by ring
 have d:u+1+1-(a:J)=u+2-(a:J):=by ring
 rw [d,f] at e;linear_combination m+e
def yj (n m:ℕ):J:=∑ j∈Icc 1 n,1/(j:J)^m
def KC (k:ℕ):J:=5*yj (2*k) 1-4*yj k 1-yj (4*k) 1
def yz (k:ℕ):J:=
 (choose (4*k) (2*k):J) / ((4*(k:J)-1)*(k:J)^7*(choose (2*k) k:J)^8)
def qh (k:ℕ) (b t2 t3 t4:J):J:=
 yz k*(∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2)*(1-t2^2/(j:J)^2)*(1-t3^2/(j:J)^2)*(1-t4^2/(j:J)^2)*(1-(qY b t2 t3 t4)^2/(j:J)^2)*(1-(qZ b t2 t3 t4)^2/(j:J)^2)*(1-(y0 b t2 t3 t4)^2/(j:J)^2)*(1-(y1 b t2 t3 t4)^2/(j:J)^2)) / (∏ m∈Icc 1 (2*k),(1-(qF b t2 t3 t4)^2/(m:J)^2)*(1-(qG b t2 t3 t4)^2/(m:J)^2)*(1-(qH b t2 t3 t4)^2/(m:J)^2)*(1-(ql b t2 t3 t4)^2/(m:J)^2))
def M1 (k:ℕ) (b t2 t3 t4:J):J:=
 qh k b t2 t3 t4*y6 (2*(k:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4) / (262144*(k:J)^9)
def qm (k:ℕ) (b t2 t3 t4:J):J:=
 -4*KC k-4/(4*(k:J)-1)-16/(k:J) - q0 (k:D) b-q0 (k:D) t2-q0 (k:D) t3-q0 (k:D) t4 - q0 (k:D) (qY b t2 t3 t4)-q0 (k:D) (qZ b t2 t3 t4) - q0 (k:D) (y0 b t2 t3 t4)-q0 (k:D) (y1 b t2 t3 t4)+2*(q0 ((2*k+1:ℕ):D) (qF b t2 t3 t4)+q0 ((2*k+1:ℕ):D) (qG b t2 t3 t4)+q0 ((2*k+1:ℕ):D) (qH b t2 t3 t4)+q0 ((2*k+1:ℕ):D) (ql b t2 t3 t4))
def qd (k:ℕ) (b t2 t3 t4:J):J:=
 (-(1/4:J))*(qh k b t2 t3 t4/(262144*(k:J)^9))*(y6 (2*(k:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)*qm k b t2 t3 t4+2*y3 (2*(k:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4))
def a1 (k:ℕ) (b t2 t3 t4:J):J:=
 (qc b t2 t3 t4*qa b t2 t3 t4/qq b t2 t3 t4)*M1 k b t2 t3 t4
def ze (k:ℕ) (b t2 t3 t4:J):J:=
 (qc b t2 t3 t4*qa b t2 t3 t4/qq b t2 t3 t4)*qd k b t2 t3 t4
def yA (x b s1 v k3:J):J:=
 4*x*(2*x-1)*qi (2*x-1) b s1 v k3*qi (2*x) b s1 v k3*qi (-2*x) b s1 v k3 / ((x-1-b)*(x-2-b)*qX (x-1) b s1 v k3)
def ya (x b s1 v k3:J):J:=
 1/x+2/(2*x-1)+2*qK (2*x-1) b s1 k3/qi (2*x-1) b s1 v k3+2*qK (2*x) b s1 k3/qi (2*x) b s1 v k3 - 2*qK (-2*x) b s1 k3/qi (-2*x) b s1 v k3 - 1/(x-1-b)-1/(x-2-b) - y8 (x-1) b s1 k3/qX (x-1) b s1 v k3
def G1 (k:ℕ) (b t2 t3 t4:J):J:=
 (qc b t2 t3 t4*qa b t2 t3 t4/qq b t2 t3 t4)*(qh k b t2 t3 t4/(262144*(k:J)^9))*yA (k:J) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)*yF (2*(k:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)
def zf (k:ℕ) (b t2 t3 t4:J):J:=
 (-(1/4:J))*(qc b t2 t3 t4*qa b t2 t3 t4/qq b t2 t3 t4)*(qh k b t2 t3 t4/(262144*(k:J)^9))*yA (k:J) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)*(yF (2*(k:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)*(qm k b t2 t3 t4+ya (k:J) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4))+2*yV (2*(k:J)-1) b (q1 t2 t3 t4) (q6 t2 t3 t4))
def uj (b t2 t3 t4:J):J:=
 -(qc b t2 t3 t4/qq b t2 t3 t4)
def qN (z1 z2 z3 z4:J):J:=qe z1+qe z2+qe z3+qe z4
def ud (b t2 t3 t4:J):J:=
 (1/4:J)*(qc b t2 t3 t4/qq b t2 t3 t4)*(qN b t2 t3 t4-qN (qF b t2 t3 t4) (qG b t2 t3 t4) (qH b t2 t3 t4) (ql b t2 t3 t4))+
 (1/4:J)*(qa b t2 t3 t4/qq b t2 t3 t4)*(qN (qY b t2 t3 t4) (qZ b t2 t3 t4) (y0 b t2 t3 t4) (y1 b t2 t3 t4) - qN (qF b t2 t3 t4) (qG b t2 t3 t4) (qH b t2 t3 t4) (ql b t2 t3 t4))
lemma zC (N:ℕ) (u:J)
   (n:∀ j∈Icc 1 N,(j:J)^2-u^2≠0)
   (l:u≠0) (k:u+1≠0) (p:(N:J)-u≠0) :
   (∏ j∈Icc 1 N,(1-(u+1)^2/(j:J)^2)) / (∏ j∈Icc 1 N,(1-u^2/(j:J)^2))=(-u)*((N:J)+1+u)/((u+1)*((N:J)-u)):=by
 induction N with
 | zero=>
   simp only [Icc_eq_empty (by omega:¬(1<=0)),prod_empty,div_one,cast_zero,XB,zero_sub];field_simp [l,k];ring
 | succ N ih=>
   have e:∀ j∈Icc 1 N,(j:J)^2-u^2≠0:=
    fun j s=>n j (Finset.Icc_subset_Icc_right (Nat.le_succ N) s)
   have q:((N+1:ℕ):J)^2-u^2≠0:=
    n (N+1) (Zy.mpr ⟨Nat.succ_pos N,le_rfl⟩)
   have i:((N+1:ℕ):J)≠0:=ZL (succ_ne_zero N)
   have a:(N:J)-u≠0:=by
    cases N with
    | zero=>simpa using neg_ne_zero.mpr l
    | succ M=>
      have r:=e (M+1) (Zy.mpr ⟨Nat.succ_pos M,le_rfl⟩);intro h;apply r;linear_combination (((M+1:ℕ):J)+u)*h
   have d:∀ f:ℕ->J,∏ j∈Icc 1 (N+1),f j=(∏ j∈Icc 1 N,f j)*f (N+1):=by
    intro f;have m:Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by ext j;simp only [Zy,Finset.mem_insert];omega
    rw [m,prod_insert (by simp),mul_comm]
   rw [d,d,mul_div_mul_comm,ih e a]
   have g:(1-u^2/((N+1:ℕ):J)^2)≠0:=by
    intro h;apply q
    have:((N+1:ℕ):J)^2-u^2=((N+1:ℕ):J)^2*(1-u^2/((N+1:ℕ):J)^2):=by field_simp [i]
    rw [this,h,XA]
   field_simp [l,k,p,a,i,g];push_cast;ring
lemma Rm (N:ℕ) (u:J)
  (t:∀ j∈Icc 1 N,(j:J)^2-u^2≠0)
  (n:∀ j∈Icc 1 N,(j:J)^2-(u+1)^2≠0)
  (p:u≠0) (d:u+1≠0) (i:u+2≠0)
  (k:(N:J)-u≠0) (a:(N:J)-1-u≠0) :
  (∏ j∈Icc 1 N,(1-(u+2)^2/(j:J)^2)) / (∏ j∈Icc 1 N,(1-u^2/(j:J)^2))=u*((N:J)+1+u)*((N:J)+2+u) / ((u+2)*((N:J)-u)*((N:J)-1-u)):=by
 have e:(∏ j∈Icc 1 N,(1-(u+1)^2/(j:J)^2))≠0:=by
  refine Finset.prod_ne_zero_iff.mpr fun j s=>?_
  have q:(j:J)≠0:=ZL (by have:=(Zy.mp s).1;omega)
  intro h;apply n j s
  have:(j:J)^2-(u+1)^2=(j:J)^2*(1-(u+1)^2/(j:J)^2):=by field_simp [q]
  rw [this,h,XA]
 have r:=zC N u t p d k
 have l:=zC N (u+1) n d (by convert i using 1;ring)
  (by convert a using 1;ring)
 have m:u+1+1=u+2:=by ring
 rw [m] at l;have f:(∏ j∈Icc 1 N,(1-(u+2)^2/(j:J)^2)) / (∏ j∈Icc 1 N,(1-u^2/(j:J)^2))=((∏ j∈Icc 1 N,(1-(u+2)^2/(j:J)^2)) / (∏ j∈Icc 1 N,(1-(u+1)^2/(j:J)^2)))*((∏ j∈Icc 1 N,(1-(u+1)^2/(j:J)^2)) / (∏ j∈Icc 1 N,(1-u^2/(j:J)^2))):=by field_simp [e]
 rw [f,l,r];have g:(N:J)-(u+1)≠0:=by convert a using 1;ring
 field_simp [p,d,i,k,a,g];ring
lemma uk (k:ℕ) :(choose (2*(k+1)) (k+1):J)=(choose (2*k) k:J)*(2*(2*(k:J)+1)/((k:J)+1)):=by
 have h:(k+1)*choose (2*(k+1)) (k+1)=2*(2*k+1)*choose (2*k) k:=by
  have j:=Nat.choose_mul_factorial_mul_factorial (by omega:k+1<=2*(k+1));have l:=Nat.choose_mul_factorial_mul_factorial (by omega:k<=2*k);have a:2*(k+1)-(k+1)=k+1:=by omega
  have d:2*k-k=k:=(by omega);rw [a] at j;rw [d] at l;have e:factorial (2*(k+1))=(2*k+2)*(2*k+1)*factorial (2*k):=by have m:2*(k+1)=(2*k+1)+1:=(by omega);rw [m,Nat.factorial_succ,Nat.factorial_succ];ring
  have f:factorial (k+1)=(k+1)*factorial k:=Nat.factorial_succ k
  have g:((k+1)*choose (2*(k+1)) (k+1))*((k+1)*factorial k*factorial k)=(2*(2*k+1)*choose (2*k) k)*((k+1)*factorial k*factorial k):=by
   calc ((k+1)*choose (2*(k+1)) (k+1))*((k+1)*factorial k*factorial k)
     =choose (2*(k+1)) (k+1)*((k+1)*factorial k)*((k+1)*factorial k):=by ring
    _=factorial (2*(k+1)):=by rw [← f];exact j
    _=(2*k+2)*(2*k+1)*factorial (2*k):=e
    _=(2*k+2)*(2*k+1)*(choose (2*k) k*factorial k*factorial k):=by rw [← l]
    _=(2*(2*k+1)*choose (2*k) k)*((k+1)*factorial k*factorial k):=by ring
  have i:0 < (k+1)*factorial k*factorial k:=
   Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (factorial_pos k)) (factorial_pos k)
  exact Nat.eq_of_mul_eq_mul_right i g
 have n:(((k+1:ℕ):J))*(choose (2*(k+1)) (k+1):J)=(2*(2*(k:J)+1))*(choose (2*k) k:J):=by exact_mod_cast h
 have p:((k:J)+1)≠0:=by exact_mod_cast succ_ne_zero k
 rw [cast_add,cast_one] at n;field_simp [p];linear_combination n
lemma RZ (k:ℕ) :(choose (4*(k+1)) (2*(k+1)):J)=(choose (4*k) (2*k):J)*(2*(4*(k:J)+1)*(4*(k:J)+3)/(((k:J)+1)*(2*(k:J)+1))):=by
 have l:=uk (2*k);have g:=uk (2*k+1);have a:2*(2*k+1+1)=4*(k+1):=by omega
 have d:2*k+1+1=2*(k+1):=by omega
 rw [a,d] at g;rw [g,l];have i:2*(2*k)=4*k:=by omega
 rw [i];have j:((k:J)+1)≠0:=by exact_mod_cast succ_ne_zero k
 have e:(2*(k:J)+1)≠0:=by exact_mod_cast (by omega:2*k+1≠0)
 have f:2*(k:J)+1+1≠0:=by
  have:((2*k+2:ℕ):J)≠0:=ZL (by omega)
  push_cast at this;intro h;apply this;linear_combination h
 push_cast;field_simp [j,e,f];ring
lemma Gt (k:ℕ) (m:1<=k) :yz (k+1)/yz k=((4*(k:J)-1)*(4*(k:J)+1)*(k:J)^7) / (128*(2*(k:J)+1)^9):=by
 unfold yz;rw [RZ,uk]
 have f:(choose (4*k) (2*k):J)≠0:=
  ZL (Nat.ne_of_gt (Nat.choose_pos (by omega)))
 have g:(choose (2*k) k:J)≠0:=
  ZL (Nat.ne_of_gt (Nat.choose_pos (by omega)))
 have j:(k:J)≠0:=ZL (by omega);have l:(k:J)+1≠0:=by exact_mod_cast (by omega:k+1≠0)
 have i:2*(k:J)+1≠0:=by exact_mod_cast (by omega:2*k+1≠0)
 have a:4*(k:J)-1≠0:=by
  have:(4*k-1:ℕ)≠0:=by omega
  have d:((4*k-1:ℕ):J)=4*(k:J)-1:=by rw [cast_sub (by omega)];push_cast;ring
  rw [← d];exact ZL this
 have e:4*((k:J)+1)-1≠0:=by
  have:((4*k+3:ℕ):J)≠0:=ZL (by omega)
  push_cast at this;intro h;apply this;linear_combination h
 push_cast;field_simp [f,g,j,l,i,a,e];ring
structure f0 (b t2 t3 t4:J):Prop where
 fc:∀ n:ℤ,b+(n:J)≠0
 fd:∀ n:ℤ,t2+(n:J)≠0
 fe:∀ n:ℤ,t3+(n:J)≠0
 ff:∀ n:ℤ,t4+(n:J)≠0
 fg:∀ n:ℤ,qY b t2 t3 t4+(n:J)≠0
 fh:∀ n:ℤ,qZ b t2 t3 t4+(n:J)≠0
 fi:∀ n:ℤ,y0 b t2 t3 t4+(n:J)≠0
 fj:∀ n:ℤ,y1 b t2 t3 t4+(n:J)≠0
 fk:∀ n:ℤ,qF b t2 t3 t4+(n:J)≠0
 fl:∀ n:ℤ,qG b t2 t3 t4+(n:J)≠0
 fm:∀ n:ℤ,qH b t2 t3 t4+(n:J)≠0
 fn:∀ n:ℤ,ql b t2 t3 t4+(n:J)≠0
lemma f0.ne_zero {u:J} (a:∀ n:ℤ,u+(n:J)≠0):u≠0:=by simpa using a 0
lemma f0.fo {u:J} (a:∀ n:ℤ,u+(n:J)≠0) (m:ℤ) :(m:J)+u≠0:=by rw [add_comm];exact a m
lemma f0.fq {u:J} (hu:∀ n:ℤ,u+(n:J)≠0) (m:ℤ) :(m:J)-u≠0:=
 fun h=>hu (-m) (by push_cast;linear_combination -h)
lemma f0.ft {u:J} (d:∀ n:ℤ,u+(n:J)≠0) (m:ℕ) :(m:J)^2-u^2≠0:=by
 have e:(m:J)+u≠0:=by simpa using f0.fo d (m:ℤ)
 have f:(m:J)-u≠0:=by simpa using f0.fq d (m:ℤ)
 have a:(m:J)^2-u^2=((m:J)+u)*((m:J)-u):=by ring
 rw [a];exact Xp e f
lemma f0.fv {u:J} (a:∀ n:ℤ,u+(n:J)≠0) (c:ℤ) (m:ℕ) :(m:J)^2-(u+(c:J))^2≠0:=by apply f0.ft;intro n h;apply a (c+n);push_cast;linear_combination h
lemma f0.fr {u:J} (d:∀ n:ℤ,u+(n:J)≠0) (a n:ℕ) :((n:J)+(a:J))^2-u^2≠0:=by have h:=f0.ft d (n+a);push_cast at h;exact h
lemma f0.fs {u:J} (d:∀ n:ℤ,u+(n:J)≠0) (c:ℤ) (a n:ℕ) :((n:J)+(a:J))^2-(u+(c:J))^2≠0:=by have h:=f0.fv d c (n+a);push_cast at h;exact h
lemma f0.fw {b d e f:J} (a:f0 b d e f) :f0 (b+2) d e f where
 fc n h:=a.fc (n+2) (by push_cast;linear_combination h)
 fd:=a.fd
 fe:=a.fe
 ff:=a.ff
 fg n h:=by rw [zW] at h;exact a.fg (n+1) (by push_cast;linear_combination h)
 fh n h:=by rw [zX] at h;exact a.fh (n+1) (by push_cast;linear_combination h)
 fi n h:=by rw [zY] at h;exact a.fi (n+1) (by push_cast;linear_combination h)
 fj n h:=by rw [zZ] at h;exact a.fj (n+1) (by push_cast;linear_combination h)
 fk n h:=by rw [KL] at h;exact a.fk (n+1) (by push_cast;linear_combination h)
 fl n h:=by rw [KM] at h;exact a.fl (n+1) (by push_cast;linear_combination h)
 fm n h:=by rw [KN] at h;exact a.fm (n+1) (by push_cast;linear_combination h)
 fn n h:=by rw [KO] at h;exact a.fn (n-1) (by push_cast;linear_combination h)
lemma f0.fx {b a d e:J} (f:f0 b a d e) (m:ℤ) :qi (m:J) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by
 rw [yb]
 refine Xp (Xp (Xp (Xp (by norm_num) ?_) ?_) ?_) ?_
 · exact f0.fq f.fk m
 · exact f0.fq f.fl m
 · exact f0.fq f.fm m
 · exact f0.fo f.fn m
lemma f0.fy {b a d e:J} (f:f0 b a d e) (m:ℤ) :qX (m:J) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by
 rw [yS]
 exact Xp (Xp (Xp (Xp (by norm_num)
  (f0.fq f.fg m)) (f0.fq f.fh m))
  (f0.fq f.fi m)) (f0.fq f.fj m)
lemma f0.fz {b t2 t3 t4:J} (hv:f0 b t2 t3 t4) (m:ℤ) :qK (m:J) b (q1 t2 t3 t4) (q6 t2 t3 t4) / qi (m:J) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)=1/((m:J)-qF b t2 t3 t4)+1/((m:J)-qG b t2 t3 t4)+1/((m:J)-qH b t2 t3 t4)+1/((m:J)+ql b t2 t3 t4):=
 Sd (m:J) b t2 t3 t4 (f0.fq hv.fk m)
  (f0.fq hv.fl m) (f0.fq hv.fm m)
  (fun h=>hv.fn m (by linear_combination h))
lemma f0.fA {b t2 t3 t4:J} (hv:f0 b t2 t3 t4) (m:ℤ) :y8 (m:J) b (q1 t2 t3 t4) (q6 t2 t3 t4) / qX (m:J) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)=1/((m:J)-qY b t2 t3 t4)+1/((m:J)-qZ b t2 t3 t4)+1/((m:J)-y0 b t2 t3 t4)+1/((m:J)-y1 b t2 t3 t4):=
 Se (m:J) b t2 t3 t4 (f0.fq hv.fg m)
  (f0.fq hv.fh m) (f0.fq hv.fi m)
  (f0.fq hv.fj m)
lemma f0.fB {b d e f:J} (a:f0 b d e f) :qq b d e f≠0:=by
 unfold qq
 exact Xp (Xp (Xp
  (f0.ne_zero a.fk) (f0.ne_zero a.fl))
  (f0.ne_zero a.fm)) (f0.ne_zero a.fn)
lemma f0.fD {b d e f:J} (a:f0 b d e f) :qa b d e f≠0:=by
 unfold qa
 exact Xp (Xp (Xp
  (f0.ne_zero a.fg) (f0.ne_zero a.fh))
  (f0.ne_zero a.fi)) (f0.ne_zero a.fj)
lemma f0.fE {b d e f:J} (a:f0 b d e f) :qc b d e f≠0:=by
 unfold qc
 exact Xp (Xp (Xp
  (f0.ne_zero a.fc) (f0.ne_zero a.fd))
  (f0.ne_zero a.fe)) (f0.ne_zero a.ff)
lemma S3 (w a1 a d e f g h i j k l m n p q r s t v x y:J) :w*((a1*n)*a*d*e*(f*p)*(g*q)*(h*r)*(i*s)) / ((j*t)*(k*v)*(l*x)*(m*y))=w*(a1*a*d*e*f*g*h*i)/(j*k*l*m)*((n*p*q*r*s)/(t*v*x*y)):=by simp only [Xy,mul_inv];ring
lemma Sg (a b l m n p q r s t v d e f g h i j k:J) :(b*a*(l*m*n*p)/(q*r*s*t))*((v*d*e*f*g)/(h*i*j*k))=a*(b*v)*(l*d)*(m*e)*(n*f)*(p*g)*((q*h)⁻¹*(r*i)⁻¹*(s*j)⁻¹*(t*k)⁻¹):=by simp only [Xy,mul_inv];ring
lemma Ra (a b d e f g h i j k a1 l m n p q r s t v x y A F G M N Q:J) :(b*a*(d*e*f*g)/(h*i*j*k))*((a1*(16*l*m*n*p)*(16*x*y*A*F)) / (q*(16*r*s*t*v)*(16*G*M*N*Q)))=a*(b*(a1/q))*(d*(l/r))*(e*(m/s))*(f*(n/t))*(g*(p/v))*((h⁻¹*(x/G))*(i⁻¹*(y/M))*(j⁻¹*(A/N))*(k⁻¹*(F/Q))):=by simp only [Xy,mul_inv];ring
lemma yW (N:ℕ) {u:J} (a:∀ n:ℤ,u+(n:J)≠0) :(∏ j∈Icc 1 N,(1-(u+1)^2/(j:J)^2))=(∏ j∈Icc 1 N,(1-u^2/(j:J)^2))*((-u)*((N:J)+1+u)/((u+1)*((N:J)-u))):=by
 have d:(∏ j∈Icc 1 N,(1-u^2/(j:J)^2))≠0:=
  Finset.prod_ne_zero_iff.mpr fun j f h=>f0.ft a j (by
   have e:(j:J)≠0:=ZL (by have:=(Zy.mp f).1;omega)
   rw [show (j:J)^2-u^2=(j:J)^2*(1-u^2/(j:J)^2) by field_simp [e],h,XA])
 have h:=zC N u (fun j _=>f0.ft a j) (f0.ne_zero a)
  (by simpa using a 1) (by simpa using f0.fq a (N:ℤ))
 rw [← h,mul_div_cancel₀ _ d]
lemma uu (k:ℕ) (hk:1<=k) {b a d e:J} (g:f0 b a d e) :(qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e)*qh k (b+2) a d e=(qc b a d e*qa b a d e/qq b a d e)*qh k b a d e*(Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)):=by
 set q:=qY b a d e;set r:=qZ b a d e;set s:=y0 b a d e;set t:=y1 b a d e;set v:=qF b a d e;set x:=qG b a d e;set y:=qH b a d e;set f:=ql b a d e;set l:J:=((k-1:ℕ):J);set i:J:=((2*k:ℕ):J);have F:l=(k:J)-1:=by dsimp only [l];rw [cast_sub hk];simp
 have v8:i=2*(k:J):=by dsimp only [i];push_cast;ring
 have v9:l-b≠0:=by rw [F];exact fun h=>f0.fq g.fc ((k:ℤ)-1) (by push_cast;linear_combination h)
 have v2:l-1-b≠0:=by rw [F];exact fun h=>f0.fq g.fc ((k:ℤ)-2) (by push_cast;linear_combination h)
 have v4:(∏ j∈Icc 1 (k-1),(1-(b+2)^2/(j:J)^2))=(∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2))*(b*(l+1+b)*(l+2+b)/((b+2)*(l-b)*(l-1-b))):=by
  have vg:(∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2))≠0:=
   Finset.prod_ne_zero_iff.mpr fun j hj h=>f0.ft g.fc j (by
     have vh:(j:J)≠0:=ZL (by have:=(Zy.mp hj).1;omega)
     rw [show (j:J)^2-b^2=(j:J)^2*(1-b^2/(j:J)^2) by field_simp [vh],h,XA])
  have h:=Rm (k-1) b (fun j _=>f0.ft g.fc j)
   (fun j _=>by simpa using f0.fv g.fc 1 j)
   (f0.ne_zero g.fc) (by simpa using g.fc 1) (by simpa using g.fc 2) v9 v2
  rw [← h,mul_div_cancel₀ _ vg]
 have va:∀ n:ℤ,-f+(n:J)≠0:=fun n h=>g.fn (-n) (by push_cast;linear_combination -h)
 have Y:(∏ m∈Icc 1 (2*k),(1-(ql (b+2) a d e)^2/(m:J)^2))=∏ m∈Icc 1 (2*k),(1-(-f+1)^2/(m:J)^2):=
  Xs rfl fun m _=>by rw [KO];congr 1;congr 1;ring
 have v0:(∏ m∈Icc 1 (2*k),(1-f^2/(m:J)^2))=∏ m∈Icc 1 (2*k),(1-(-f)^2/(m:J)^2):=
  Xs rfl fun m _=>by simp
 set rb:=b*(l+1+b)*(l+2+b)/((b+2)*(l-b)*(l-1-b));set G:=(-q)*(l+1+q)/((q+1)*(l-q));set M:=(-r)*(l+1+r)/((r+1)*(l-r));set N:=(-s)*(l+1+s)/((s+1)*(l-s));set Q:=(-t)*(l+1+t)/((t+1)*(l-t));set R:=(-v)*(i+1+v)/((v+1)*(i-v));set U:=(-x)*(i+1+x)/((x+1)*(i-x));set W:=(-y)*(i+1+y)/((y+1)*(i-y));set A:=(- -f)*(i+1+-f)/((-f+1)*(i - -f));have v3:qh k (b+2) a d e=qh k b a d e*((rb*G*M*N*Q)/(R*U*W*A)):=by unfold qh;simp only [prod_mul_distrib,zW,zX,zY,zZ,KL,KM,KN];rw [Y,v4,yW (k-1) g.fg,yW (k-1) g.fh,yW (k-1) g.fi,yW (k-1) g.fj,yW (2*k) g.fk,yW (2*k) g.fl,yW (2*k) g.fm,yW (2*k) va,← v0];exact S3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 rw [v3]
 have fb:(b+2)*rb=b*(((k:J)+b)*((k:J)+1+b)/(((k:J)-1-b)*((k:J)-2-b))):=by
  dsimp only [rb];rw [F];have vo:b+2≠0:=by simpa using g.fc 2
  have h1:(k:J)-1-b≠0:=(by rwa [← F]);have h2:(k:J)-2-b≠0:=by convert v2 using 1;rw [F];ring
  rw [show (k:J)-1-1-b=(k:J)-2-b by ring];field_simp;ring
 have fu:∀ {u:J},(∀ n:ℤ,u+(n:J)≠0)->(u+1)*((-u)*(l+1+u)/((u+1)*(l-u)))=u*((-(k:J)-u)/((k:J)-1-u)):=by
  intro u hu;rw [F];have h1:u+1≠0:=by simpa using hu 1
  have h2:(k:J)-1-u≠0:=fun h=>f0.fq hu ((k:ℤ)-1) (by push_cast;linear_combination h)
  field_simp;ring
 have fp:∀ {p:J},(∀ n:ℤ,p+(n:J)≠0)->((p+1)*((-p)*(i+1+p)/((p+1)*(i-p))))⁻¹=p⁻¹*((2*(k:J)-p)/(-2*(k:J)-1-p)):=by
  intro p hp;rw [v8];have h0:=f0.ne_zero hp;have h1:p+1≠0:=by simpa using hp 1
  have h2:2*(k:J)-p≠0:=fun h=>f0.fq hp (2*(k:ℤ)) (by push_cast;linear_combination h)
  have h3:2*(k:J)+1+p≠0:=fun h=>hp (2*(k:ℤ)+1) (by push_cast;linear_combination h)
  rw [show -2*(k:J)-1-p=-(2*(k:J)+1+p) by ring];field_simp
 have vj:((f-1)*A)⁻¹=f⁻¹*((2*(k:J)+f)/(-2*(k:J)-1+f)):=by
  dsimp only [A];rw [v8];have vp:=f0.ne_zero g.fn;have h1:2*(k:J)+f≠0:=fun h=>g.fn (2*(k:ℤ)) (by push_cast;linear_combination h)
  have h2:2*(k:J)+1-f≠0:=fun h=>f0.fq g.fn (2*(k:ℤ)+1) (by push_cast;linear_combination h)
  have h3:f-1≠0:=fun h=>g.fn (-1) (by push_cast;linear_combination h)
  have h4:1-f≠0:=fun h=>h3 (by linear_combination -h);rw [show -2*(k:J)-1+f=-(2*(k:J)+1-f) by ring,show 2*(k:J)+1+-f=2*(k:J)+1-f by ring,show 2*(k:J) - -f=2*(k:J)+f by ring,show -f+1=1-f by ring];field_simp;ring
 have ve:(qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e)*((rb*G*M*N*Q)/(R*U*W*A))=(a*d*e)*((b+2)*rb)*((q+1)*G)*((r+1)*M)*((s+1)*N)*((t+1)*Q)*(((v+1)*R)⁻¹*((x+1)*U)⁻¹*((y+1)*W)⁻¹*((f-1)*A)⁻¹):=by
  rw [show qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e=(b+2)*(a*d*e)*((q+1)*(r+1)*(s+1)*(t+1)) / ((v+1)*(x+1)*(y+1)*(f-1)) by
     simp only [qc,qa,qq,zW,zX,zY,zZ,KL,KM,KN,KO];ring]
  exact Sg _ _ _ _ _ _ _ _ _ _ rb G M N Q R U W A
 have vf:(qc b a d e*qa b a d e/qq b a d e)*(Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))=(a*d*e)*(b*(((k:J)+b)*((k:J)+1+b)/(((k:J)-1-b)*((k:J)-2-b))))*(q*((-(k:J)-q)/((k:J)-1-q)))*(r*((-(k:J)-r)/((k:J)-1-r)))*(s*((-(k:J)-s)/((k:J)-1-s)))*(t*((-(k:J)-t)/((k:J)-1-t)))*((v⁻¹*((2*(k:J)-v)/(-2*(k:J)-1-v)))*(x⁻¹*((2*(k:J)-x)/(-2*(k:J)-1-x)))*(y⁻¹*((2*(k:J)-y)/(-2*(k:J)-1-y)))*(f⁻¹*((2*(k:J)+f)/(-2*(k:J)-1+f)))):=by
  rw [show qc b a d e*qa b a d e/qq b a d e=b*(a*d*e)*(q*r*s*t)/(v*x*y*f) by simp only [qc,qa,qq];ring,show Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)=((k:J)+b)*((k:J)+1+b)*(16*(-(k:J)-q)*(-(k:J)-r)*(-(k:J)-s)*(-(k:J)-t))*(16*(2*(k:J)-v)*(2*(k:J)-x)*(2*(k:J)-y)*(2*(k:J)+f)) by unfold Kc;rw [yS,yb],show y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)=((k:J)-1-b)*((k:J)-2-b)*(16*((k:J)-1-q)*((k:J)-1-r)*((k:J)-1-s)*((k:J)-1-t))*(16*(-2*(k:J)-1-v)*(-2*(k:J)-1-x)*(-2*(k:J)-1-y)*(-2*(k:J)-1+f)) by unfold y7;rw [yS,yb]]
  exact Ra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 have v6:(qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e)*((rb*G*M*N*Q)/(R*U*W*A))=(qc b a d e*qa b a d e/qq b a d e)*(Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)):=by rw [ve,vf,fb,fu g.fg,fu g.fh,fu g.fi,fu g.fj,fp g.fk,fp g.fl,fp g.fm,vj]
 linear_combination qh k b a d e*v6
lemma uE (k:ℕ) (hk:1<=k) {b a d e:J} (l:f0 b a d e) :(qh (k+1) b a d e/(262144*((k+1:ℕ):J)^9))*yA ((k+1:ℕ):J) b (q1 a d e) (q9 a d e) (q6 a d e)=(qh k b a d e/(262144*(k:J)^9))*(Ks (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)):=by
 set x:J:=(k:J);set u1:=qY b a d e;set u2:=qZ b a d e;set u3:=y0 b a d e;set u4:=y1 b a d e;set p1:=qF b a d e;set p2:=qG b a d e;set p3:=qH b a d e;set p4:=ql b a d e;have hx:x≠0:=ZL (by omega);have vn:x+1≠0:=by dsimp only [x];exact_mod_cast (by omega:k+1≠0)
 have y:2*x+1≠0:=by dsimp only [x];exact_mod_cast (by omega:2*k+1≠0)
 have vv:2*x+2≠0:=by dsimp only [x];exact_mod_cast (by omega:2*k+2≠0)
 have hw:=Gt k hk
 have N:yz k≠0:=by
  unfold yz
  have vb:(choose (4*k) (2*k):J)≠0:=
   ZL (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have vc:(choose (2*k) k:J)≠0:=
   ZL (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have Q:4*x-1≠0:=by
   have:(4*k-1:ℕ)≠0:=by omega
   have U:((4*k-1:ℕ):J)=4*x-1:=by rw [cast_sub (by omega)];push_cast;ring
   rw [← U];exact ZL this
  exact div_ne_zero vb (Xp (Xp Q (Xq 7 hx)) (Xq 8 vc))
 have W:yz (k+1)=yz k*(((4*x-1)*(4*x+1)*x^7)/(128*(2*x+1)^9)):=by rw [← hw,mul_div_cancel₀ _ N]
 have A:Icc 1 ((k+1)-1)=insert k (Icc 1 (k-1)):=by ext j;simp only [Zy,Finset.mem_insert];omega
 have r:Icc 1 (2*(k+1))=insert (2*k+2) (insert (2*k+1) (Icc 1 (2*k))):=by ext m;simp only [Zy,Finset.mem_insert];omega
 set i:=(1-b^2/x^2)*(1-a^2/x^2)*(1-d^2/x^2)*(1-e^2/x^2)*(1-u1^2/x^2)*(1-u2^2/x^2)*(1-u3^2/x^2)*(1-u4^2/x^2);set f:=(1-p1^2/(2*x+2)^2)*(1-p2^2/(2*x+2)^2)*(1-p3^2/(2*x+2)^2)*(1-p4^2/(2*x+2)^2);set g:=(1-p1^2/(2*x+1)^2)*(1-p2^2/(2*x+1)^2)*(1-p3^2/(2*x+1)^2)*(1-p4^2/(2*x+1)^2)
 have p:qh (k+1) b a d e=qh k b a d e*((((4*x-1)*(4*x+1)*x^7)/(128*(2*x+1)^9))*i/(f*g)):=by
  unfold qh;rw [W,A,prod_insert (by simp;omega),r,prod_insert (by simp),prod_insert (by simp)]
  have vo:((2*k+2:ℕ):J)=2*x+2:=by push_cast;ring
  have vp:((2*k+1:ℕ):J)=2*x+1:=by push_cast;ring
  rw [vo,vp];change (yz k*_)*(i*_)/(f*(g*_))=_
  generalize yz k=wk;generalize i=nk;generalize f=d2;generalize g=d1
  simp only [Xy,mul_inv];ring
 rw [p]
 have Y :(1/(x+1)^9)*((((4*x-1)*(4*x+1)*x^7)/(128*(2*x+1)^9))*i/(f*g))*yA ((k+1:ℕ):J) b (q1 a d e) (q9 a d e) (q6 a d e)=(1/x^9)*(Ks x b (q1 a d e) (q9 a d e) (q6 a d e) / y7 x b (q1 a d e) (q9 a d e) (q6 a d e)):=by
  have v0:i=((x^2-b^2)*(x^2-a^2)*(x^2-d^2)*(x^2-e^2)*(x^2-u1^2)*(x^2-u2^2)*(x^2-u3^2)*(x^2-u4^2))/x^16:=by dsimp only [i];field_simp
  have s:f=(qi (2*x+2) b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-2*x-2) b (q1 a d e) (q9 a d e) (q6 a d e)) / (256*(2*x+2)^8):=by dsimp only [f];rw [yb,yb];field_simp;ring
  have t:g=(qi (2*x+1) b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-2*x-1) b (q1 a d e) (q9 a d e) (q6 a d e)) / (256*(2*x+1)^8):=by dsimp only [g];rw [yb,yb];field_simp;ring
  have v:(x^2-u1^2)*(x^2-u2^2)*(x^2-u3^2)*(x^2-u4^2)=qX (-x) b (q1 a d e) (q9 a d e) (q6 a d e)*qX x b (q1 a d e) (q9 a d e) (q6 a d e)/256:=by rw [yS,yS];ring
  have vd:(x^2-a^2)*(x^2-d^2)*(x^2-e^2)=u6 x (q1 a d e) (q9 a d e) (q6 a d e)/4:=by rw [M7];ring
  have G:i=(x-b)*(x+b)*(u6 x (q1 a d e) (q9 a d e) (q6 a d e)/4)*(qX (-x) b (q1 a d e) (q9 a d e) (q6 a d e)*qX x b (q1 a d e) (q9 a d e) (q6 a d e)/256)/x^16:=by rw [v0,← vd,← v];ring
  rw [G,s,t];unfold yA Ks y7;have n:((k+1:ℕ):J)=x+1:=by push_cast;rfl
  rw [n];rw [show 2*(x+1)-1=2*x+1 by ring,show 2*(x+1)=2*x+2 by ring,show -2*(x+1)=-2*x-2 by ring,show x+1-1=x by ring,show x+1-2-b=x-1-b by ring];have ve:qi (2*x+1) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=l.fx (2*(k:ℤ)+1);push_cast at this;exact this
  have vf:qi (2*x+2) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=l.fx (2*(k:ℤ)+2);push_cast at this;exact this
  have v1:qi (-2*x-1) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=l.fx (-2*(k:ℤ)-1);push_cast at this;exact this
  have v2:qi (-2*x-2) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=l.fx (-2*(k:ℤ)-2);push_cast at this;exact this
  have vg:qX x b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=l.fy (k:ℤ);push_cast at this;exact this
  have vh:qX (x-1) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=l.fy ((k:ℤ)-1);push_cast at this;exact this
  have vx:x-b≠0:=fun h=>f0.fq l.fc (k:ℤ) (by push_cast;linear_combination h)
  have vy:x-1-b≠0:=fun h=>f0.fq l.fc ((k:ℤ)-1) (by push_cast;linear_combination h)
  have vz:x-2-b≠0:=fun h=>f0.fq l.fc ((k:ℤ)-2) (by push_cast;linear_combination h)
  generalize qi (2*x+1) b (q1 a d e) (q9 a d e) (q6 a d e)=c1 at ve ⊢
  generalize qi (2*x+2) b (q1 a d e) (q9 a d e) (q6 a d e)=c2 at vf ⊢
  generalize qi (-2*x-1) b (q1 a d e) (q9 a d e) (q6 a d e)=cm1 at v1 ⊢
  generalize qi (-2*x-2) b (q1 a d e) (q9 a d e) (q6 a d e)=cm2 at v2 ⊢
  generalize qX x b (q1 a d e) (q9 a d e) (q6 a d e)=pt0 at vg ⊢
  generalize qX (x-1) b (q1 a d e) (q9 a d e) (q6 a d e)=ptm at vh ⊢
  generalize qX (-x) b (q1 a d e) (q9 a d e) (q6 a d e)=ptn
  generalize u6 x (q1 a d e) (q9 a d e) (q6 a d e)=q34
  have q:2*x+2=2*(x+1):=(by ring);have v3:(2*x+1)^9=(2*x+1)^8*(2*x+1):=by ring
  have v4:(2*x+2)^8=256*(x+1)^8:=by rw [q];ring
  have v5:(x+1)^9=(x+1)^8*(x+1):=(by ring);rw [v3,v4,v5];have vq:(2*x+1)^8≠0:=Xq 8 y;have vs:(x+1)^8≠0:=Xq 8 vn;have vA:x^9≠0:=Xq 9 hx;have vt:x^16≠0:=Xq 16 hx;apply mul_right_cancel₀ y;field_simp;ring
 have n:((k+1:ℕ):J)=x+1:=by push_cast;rfl
 have vr:∀ (M S F:J),M*S/(262144*(x+1)^9)*F=(M/262144)*((1/(x+1)^9)*S*F):=by intro M S F;simp only [Xy,mul_inv];ring
 have vi:∀ (M R:J),(M/262144)*((1/x^9)*R)=M/(262144*x^9)*R:=by intro M R;simp only [Xy,mul_inv];ring
 rw [show (262144*((k+1:ℕ):J)^9)=262144*(x+1)^9 by rw [n]];rw [vr,Y,vi]
theorem Sp (k:ℕ) (s:1<=k) {b a d e:J} (g:f0 b a d e) :a1 k (b+2) a d e-a1 k b a d e=G1 (k+1) b a d e-G1 k b a d e:=by
 have t:=uu k s g;have v:=uE k s g;have l:=u7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e);have m:(k:J)-1-b≠0:=fun h=>f0.fq g.fc ((k:ℤ)-1) (by push_cast;linear_combination h)
 have n:(k:J)-2-b≠0:=fun h=>f0.fq g.fc ((k:ℤ)-2) (by push_cast;linear_combination h)
 have p:qX ((k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=g.fy ((k:ℤ)-1);push_cast at this;exact this
 have i:qi (-2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by have:=g.fx (-2*(k:ℤ)-1);push_cast at this;exact this
 have j:y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by unfold y7;exact Xp (Xp (Xp m n) p) i
 have q:yA (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)=Kt (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e):=by unfold yA Kt y7;exact (mul_div_mul_right _ _ i).symm
 have r:(2*((k+1:ℕ):J)-1)=2*(k:J)+1:=by push_cast;ring
 unfold a1 M1 G1;set C:=(qc b a d e*qa b a d e/qq b a d e)*(qh k b a d e/(262144*(k:J)^9));have x:(qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e)*(qh k (b+2) a d e*y6 (2*(k:J)-1) (b+2) (q1 a d e) (q9 a d e) (q6 a d e) / (262144*(k:J)^9))=C*(Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))*y6 (2*(k:J)-1) (b+2) (q1 a d e) (q9 a d e) (q6 a d e):=by have F:(qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e)*(qh k (b+2) a d e*y6 (2*(k:J)-1) (b+2) (q1 a d e) (q9 a d e) (q6 a d e) / (262144*(k:J)^9))=((qc (b+2) a d e*qa (b+2) a d e/qq (b+2) a d e)*qh k (b+2) a d e)*y6 (2*(k:J)-1) (b+2) (q1 a d e) (q9 a d e) (q6 a d e) / (262144*(k:J)^9):=(by ring);rw [F,t];dsimp only [C];ring
 have y:(qc b a d e*qa b a d e/qq b a d e)*(qh (k+1) b a d e/(262144*((k+1:ℕ):J)^9))*yA ((k+1:ℕ):J) b (q1 a d e) (q9 a d e) (q6 a d e)*yF (2*((k+1:ℕ):J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)=C*(Ks (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))*yF (2*(k:J)+1) b (q1 a d e) (q9 a d e) (q6 a d e):=by rw [r,mul_assoc (qc b a d e*qa b a d e/qq b a d e),v];dsimp only [C];ring
 rw [x,y,q];have A:(qc b a d e*qa b a d e/qq b a d e)*(qh k b a d e*y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e) / (262144*(k:J)^9))=C*y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e):=by dsimp only [C];ring
 rw [A];have f:C*(Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))*y6 (2*(k:J)-1) (b+2) (q1 a d e) (q9 a d e) (q6 a d e) - C*y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e) - (C*(Ks (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))*yF (2*(k:J)+1) b (q1 a d e) (q9 a d e) (q6 a d e) - C*(Kt (k:J) b (q1 a d e) (q9 a d e) (q6 a d e) / y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))*yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e))=(C/y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))*(Kc (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)*y6 (2*(k:J)-1) (b+2) (q1 a d e) (q9 a d e) (q6 a d e) - y7 (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)*y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e) - Ks (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)*yF (2*(k:J)+1) b (q1 a d e) (q9 a d e) (q6 a d e)+Kt (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)*yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)):=by field_simp [j];ring
 rw [l,XA] at f;linear_combination f
lemma Mb {b a d e:J} (f:f0 b a d e) :(qc b a d e*qa b a d e/qq b a d e)*(qh 1 b a d e/(262144*(1:J)^9))*yA 1 b (q1 a d e) (q9 a d e) (q6 a d e)=-2*q6 a d e / ((1+b)*qi 0 b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-1) b (q1 a d e) (q9 a d e) (q6 a d e)):=by
 set k:=qF b a d e;set l:=qG b a d e;set m:=qH b a d e;set n:=ql b a d e;have p:Icc 1 (1-1)=∅:=by decide
 have q:Icc 1 (2*1)={1,2}:=by decide
 have t:choose 4 2=6:=by decide
 have v:choose 2 1=2:=by decide
 have g:(1-k^2/1)*(1-l^2/1)*(1-m^2/1)*(1-n^2/1)=qi 1 b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-1) b (q1 a d e) (q9 a d e) (q6 a d e)/256:=by rw [yb,yb];ring
 have i:(1-k^2/2^2)*(1-l^2/2^2)*(1-m^2/2^2)*(1-n^2/2^2)=qi 2 b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-2) b (q1 a d e) (q9 a d e) (q6 a d e)/(256*256):=by rw [yb,yb];ring
 unfold qh yz yA;rw [p,prod_empty,q,Finset.prod_pair (by decide:(1:ℕ)≠2)];simp only [cast_one,XE,t,v,cast_ofNat,one_pow,sub_self,zero_sub];change (qc b a d e*qa b a d e/qq b a d e)*((6/((4-1)*2^8) / (((1-k^2/1)*(1-l^2/1)*(1-m^2/1)*(1-n^2/1))*((1-k^2/2^2)*(1-l^2/2^2)*(1-m^2/2^2)*(1-n^2/2^2))))/262144)*_=_;rw [g,i,show (2:J)-1=1 by ring,show (1:J)-2-b=-(1+b) by ring,SK,R0];have A:=f.fB;have F:=f.fD;have G:=f0.ne_zero f.fc;have M:1+b≠0:=fun h=>f.fc 1 (by push_cast;linear_combination h)
 have x:=f.fx 1;have r:=f.fx (-1);have y:=f.fx 2;have s:=f.fx (-2);push_cast at x r y s;have j:qc b a d e=b*q6 a d e:=by simp only [qc,q6];ring
 rw [j];field_simp;ring
lemma zT {b a d e:J} (f:f0 b a d e) :G1 1 b a d e=-2*q6 a d e*yF 1 b (q1 a d e) (q9 a d e) (q6 a d e) / ((1+b)*qi 0 b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-1) b (q1 a d e) (q9 a d e) (q6 a d e)):=by unfold G1;simp only [cast_one,XE];rw [show (2:J)-1=1 by ring,Mb f];ring
theorem MC {b a d e:J} (f:f0 b a d e) :uj (b+2) a d e-uj b a d e=G1 1 b a d e:=by
 rw [zT f];unfold uj;have n:=R0 b a d e;have i:=M8 b a d e;have m:qi 0 b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by simpa using f.fx 0
 have j:qi (-1) b (q1 a d e) (q9 a d e) (q6 a d e)≠0:=by simpa using f.fx (-1)
 have r:1+b≠0:=fun h=>f.fc 1 (by push_cast;linear_combination h)
 have g:=M5 b (q1 a d e) (q9 a d e) (q6 a d e);have p:qq b a d e=-qi 0 b (q1 a d e) (q9 a d e) (q6 a d e)/16:=by rw [n];ring
 have q:qq (b+2) a d e=-qi (-1) b (q1 a d e) (q9 a d e) (q6 a d e)/16:=by rw [i];ring
 rw [p,q];have k:qc b a d e=b*q6 a d e:=by simp only [qc,q6];ring
 have l:qc (b+2) a d e=(b+2)*q6 a d e:=by simp only [qc,q6];ring
 rw [k,l];field_simp;linear_combination 2*q6 a d e*g
lemma Rn (k:ℕ) (R:1<=k) {b a d e:J} (f:f0 b a d e) :qm k (b+2) a d e-qm k b a d e=(1/((k:J)+b)+1/((k:J)+1+b) - 1/((k:J)-1-b)-1/((k:J)-2-b))+(-y8 (-(k:J)) b (q1 a d e) (q6 a d e) / qX (-(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e) - y8 ((k:J)-1) b (q1 a d e) (q6 a d e) / qX ((k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e))+(2*qK (2*(k:J)) b (q1 a d e) (q6 a d e) / qi (2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)+2*qK (-2*(k:J)-1) b (q1 a d e) (q6 a d e) / qi (-2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)):=by
 have p:(0:D) < (k:D):=cast_pos.mpr (by omega);have r:(0:D) < ((2*k+1:ℕ):D):=cast_pos.mpr (by omega)
 have q:=Ma p
  (by push_cast;exact f.fc (k:ℤ))
  (fun h=>f.fc (1-(k:ℤ)) (by push_cast at h ⊢;linear_combination h))
  (fun h=>f.fc (1+(k:ℤ)) (by push_cast at h ⊢;linear_combination h))
  (fun h=>f.fc (2-(k:ℤ)) (by push_cast at h ⊢;linear_combination h))
  (fun n=>by simpa using f0.fr f.fc k n)
  (fun n=>by simpa using f0.fs f.fc 1 k n)
  (fun n=>by simpa using f0.fs f.fc 2 k n)
 have g:∀ (u:J),(∀ n:ℤ,u+(n:J)≠0)->q0 (k:D) (u+1)-q0 (k:D) u=-(1/(u+(k:J))+1/(u+1-(k:J))):=by
  intro u m
  have:=yT p
    (by push_cast;exact m (k:ℤ))
    (fun h=>m (1-(k:ℤ)) (by push_cast at h ⊢;linear_combination h))
    (fun n=>by simpa using f0.fr m k n)
    (fun n=>by simpa using f0.fs m 1 k n)
  simpa using this
 have i:∀ (u:J),(∀ n:ℤ,u+(n:J)≠0)->q0 ((2*k+1:ℕ):D) (u+1)-q0 ((2*k+1:ℕ):D) u=-(1/(u+(2*(k:J)+1))+1/(u-2*(k:J))):=by
  intro u m
  have h:=yT r
    (fun h=>m (2*(k:ℤ)+1) (by push_cast at h ⊢;linear_combination h))
    (fun h=>m (-2*(k:ℤ)) (by push_cast at h ⊢;linear_combination h))
    (fun n=>by simpa using f0.fr m (2*k+1) n)
    (fun n=>by simpa using f0.fs m 1 (2*k+1) n)
  rw [h];push_cast;congr 1;congr 1
  · congr 1;ring
 have s:q0 ((2*k+1:ℕ):D) (ql b a d e-1) - q0 ((2*k+1:ℕ):D) (ql b a d e)=-(1/(-ql b a d e+(2*(k:J)+1))+1/(-ql b a d e-2*(k:J))):=by
  have x:q0 ((2*k+1:ℕ):D) (ql b a d e-1)=q0 ((2*k+1:ℕ):D) (-ql b a d e+1):=by rw [← qW];congr 1;ring
  rw [x,← qW (ql b a d e)];exact i (-ql b a d e) (fun n h=>f.fn (-n) (by push_cast;linear_combination -h))
 simp only [neg_div,mul_div_assoc];rw [show -(k:J)=((-(k:ℤ):ℤ):J) by push_cast;ring,show (k:J)-1=(((k:ℤ)-1:ℤ):J) by push_cast;ring,show 2*(k:J)=((2*(k:ℤ):ℤ):J) by push_cast;ring,show -2*(k:J)-1=((-2*(k:ℤ)-1:ℤ):J) by push_cast;ring,f.fA (-(k:ℤ)),f.fA ((k:ℤ)-1),f.fz (2*(k:ℤ)),f.fz (-2*(k:ℤ)-1)]
 push_cast;have G:=g _ f.fg;have M:=g _ f.fh;have N:=g _ f.fi;have Q:=g _ f.fj;have y:=i _ f.fk;have A:=i _ f.fl;have F:=i _ f.fm;have fF:(b+((k:D):J))=(k:J)+b∧(b+1+((k:D):J))=(k:J)+1+b∧(b+1-((k:D):J))=-((k:J)-1-b)∧(b+2-((k:D):J))=-((k:J)-2-b):=by push_cast;exact ⟨by ring,by ring,by ring,by ring⟩
 rw [fF.1,fF.2.1,fF.2.2.1,fF.2.2.2,div_neg,div_neg] at q;have t:qm k (b+2) a d e-qm k b a d e=-(q0 (k:D) (b+2)-q0 (k:D) b) - (q0 (k:D) (qY b a d e+1)-q0 (k:D) (qY b a d e)) - (q0 (k:D) (qZ b a d e+1)-q0 (k:D) (qZ b a d e)) - (q0 (k:D) (y0 b a d e+1)-q0 (k:D) (y0 b a d e)) - (q0 (k:D) (y1 b a d e+1)-q0 (k:D) (y1 b a d e))+2*((q0 ((2*k+1:ℕ):D) (qF b a d e+1) - q0 ((2*k+1:ℕ):D) (qF b a d e))+(q0 ((2*k+1:ℕ):D) (qG b a d e+1) - q0 ((2*k+1:ℕ):D) (qG b a d e))+(q0 ((2*k+1:ℕ):D) (qH b a d e+1) - q0 ((2*k+1:ℕ):D) (qH b a d e))+(q0 ((2*k+1:ℕ):D) (ql b a d e-1) - q0 ((2*k+1:ℕ):D) (ql b a d e))):=by unfold qm;simp only [zW,zX,zY,zZ,KL,KM,KN,KO];ring
 have j:∀ u:J,1/(u+(k:J))+1/(u+1-(k:J))=-(1/(-(k:J)-u))-1/((k:J)-1-u):=fun u=>by
  rw [show -(k:J)-u=-(u+(k:J)) by ring,show (k:J)-1-u=-(u+1-(k:J)) by ring,div_neg,div_neg];ring
 have l:∀ u:J,-(2*(1/(u+(2*(k:J)+1))+1/(u-2*(k:J))))=2*(1/(2*(k:J)-u))+2*(1/(-2*(k:J)-1-u)):=fun u=>by
  rw [show -2*(k:J)-1-u=-(u+(2*(k:J)+1)) by ring,show 2*(k:J)-u=-(u-2*(k:J)) by ring,div_neg,div_neg];ring
 have v:-(2*(1/(-ql b a d e+(2*(k:J)+1))+1/(-ql b a d e-2*(k:J))))=2*(1/(2*(k:J)+ql b a d e))+2*(1/(-2*(k:J)-1+ql b a d e)):=by rw [show -2*(k:J)-1+ql b a d e=-(-ql b a d e+(2*(k:J)+1)) by ring,show 2*(k:J)+ql b a d e=-(-ql b a d e-2*(k:J)) by ring,div_neg,div_neg];ring
 linear_combination t-q-G-M-N-Q+2*y+2*A+2*F+2*s+j (qY b a d e)+j (qZ b a d e)+j (y0 b a d e)+j (y1 b a d e)+l (qF b a d e)+l (qG b a d e)+l (qH b a d e)+v
lemma H_C_succ (n:ℕ):yj (n+1) 1-yj n 1=1/((n:J)+1):=by
 unfold yj;have a:Icc 1 (n+1)=insert (n+1) (Icc 1 n):=by ext j;simp only [Zy,Finset.mem_insert];omega
 rw [a,Finset.sum_insert (by simp)];push_cast;simp
lemma GN (k:ℕ) :KC (k+1)-KC k=5*(1/(2*(k:J)+1)+1/(2*(k:J)+2))-4/((k:J)+1) - (1/(4*(k:J)+1)+1/(4*(k:J)+2)+1/(4*(k:J)+3)+1/(4*(k:J)+4)):=by
 unfold KC;have a:=H_C_succ (2*k);have d:=H_C_succ (2*k+1);have l:=H_C_succ k;have e:=H_C_succ (4*k);have f:=H_C_succ (4*k+1);have g:=H_C_succ (4*k+2);have h:=H_C_succ (4*k+3);have i:2*(k+1)=2*k+1+1:=by omega
 have j:4*(k+1)=4*k+3+1:=by omega
 rw [i,j];push_cast at a d l e f g h;linear_combination 5*a+5*d-4*l-e-f-g-h
lemma RK (k:ℕ) (hk:1<=k) {b d e f:J} (i:f0 b d e f) :qm (k+1) b d e f-qm k b d e f+ya ((k+1:ℕ):J) b (q1 d e f) (q9 d e f) (q6 d e f)=(4/(4*(k:J)-1)+4/(4*(k:J)+1)+1/((k:J)+b)+(24*(k:J)^5-16*q1 d e f*(k:J)^3+2*((q1 d e f)^2-q9 d e f)*(k:J)) / u6 (k:J) (q1 d e f) (q9 d e f) (q6 d e f) - y8 (-(k:J)) b (q1 d e f) (q6 d e f) / qX (-(k:J)) b (q1 d e f) (q9 d e f) (q6 d e f) - 1/((k:J)-1-b)+2*qK (-2*(k:J)-1) b (q1 d e f) (q6 d e f) / qi (-2*(k:J)-1) b (q1 d e f) (q9 d e f) (q6 d e f)):=by
 have Y:(0:D) < (k:D):=cast_pos.mpr (by omega);have A:(0:D) < ((2*k+1:ℕ):D):=cast_pos.mpr (by omega);have F:(0:D) < ((2*k+2:ℕ):D):=cast_pos.mpr (by omega)
 have g:∀ (u:J),(∀ n:ℤ,u+(n:J)≠0)->-(q0 ((k+1:ℕ):D) u-q0 (k:D) u)=1/((k:J)-u)+1/((k:J)+u)-2/(k:J):=by
  intro u l;have h:=KG Y (fun n=>by simpa using f0.fr l k n);rw [cast_add,cast_one];have vj:(k:J)≠0:=ZL (by omega);have vg:(k:J)-u≠0:=by simpa using f0.fq l (k:ℤ)
  have vh:(k:J)+u≠0:=fun h=>l (k:ℤ) (by push_cast;linear_combination h)
  have vk:(k:J)^2-u^2≠0:=f0.ft l k;rw [h,Zb];field_simp;ring
 have j:∀ (u:J),(∀ n:ℤ,u+(n:J)≠0)->2*(q0 ((2*(k+1)+1:ℕ):D) u-q0 ((2*k+1:ℕ):D) u)=4/(2*(k:J)+1)-2/(2*(k:J)+1-u)-2/(2*(k:J)+1+u)+4/(2*(k:J)+2)-2/(2*(k:J)+2-u)-2/(2*(k:J)+2+u):=by
  intro u l;have N:=KG A (fun n=>by simpa using f0.fr l (2*k+1) n);have Q:=KG F (fun n=>by simpa using f0.fr l (2*k+2) n);have v1:((2*k+1:ℕ):D)+1=((2*k+2:ℕ):D):=by push_cast;ring
  have v2:((2*k+2:ℕ):D)+1=((2*(k+1)+1:ℕ):D):=by push_cast;ring
  rw [v1] at N;rw [v2] at Q;simp only [Zb] at N Q;have v3:q0 ((2*(k+1)+1:ℕ):D) u-q0 ((2*k+1:ℕ):D) u=-(2*u^2/(((2*k+1:ℕ):J)*(((2*k+1:ℕ):J)^2-u^2))) - 2*u^2/(((2*k+2:ℕ):J)*(((2*k+2:ℕ):J)^2-u^2)):=by linear_combination N+Q
  rw [v3];have r:2*(k:J)+1≠0:=by exact_mod_cast (by omega:2*k+1≠0)
  have s:2*(k:J)+2≠0:=(by exact_mod_cast (by omega:2*k+2≠0));have v9:2*(k:J)+1-u≠0:=by simpa using f0.fq l (2*(k:ℤ)+1)
  have va:2*(k:J)+1+u≠0:=fun h=>l (2*(k:ℤ)+1) (by push_cast;linear_combination h)
  have vb:2*(k:J)+2-u≠0:=(by simpa using f0.fq l (2*(k:ℤ)+2));have vc:2*(k:J)+2+u≠0:=fun h=>l (2*(k:ℤ)+2) (by push_cast;linear_combination h)
  have y:∀ (a:J),a≠0->a-u≠0->a+u≠0->-(2*(2*u^2/(a*(a^2-u^2))))=4/a-2/(a-u)-2/(a+u):=by intro a ha hm hp;rw [show a^2-u^2=(a-u)*(a+u) by ring];field_simp;ring
  have vd:=y (2*(k:J)+1) r v9 va;have ve:=y (2*(k:J)+2) s vb vc;push_cast;linear_combination vd+ve
 rw [Ge (k:J) d e f
   (f0.ft i.fd k) (f0.ft i.fe k) (f0.ft i.ff k)]
 unfold ya;have G:2*((k+1:ℕ):J)-1=2*(k:J)+1:=by push_cast;ring
 have M:2*((k+1:ℕ):J)=2*(k:J)+2:=by push_cast;ring
 have t:-2*((k+1:ℕ):J)=-2*(k:J)-2:=by push_cast;ring
 have v4:((k+1:ℕ):J)-1=(k:J):=by push_cast;ring
 have v0:((k+1:ℕ):J)-1-b=(k:J)-b:=by push_cast;ring
 have R:((k+1:ℕ):J)-2-b=(k:J)-1-b:=by push_cast;ring
 rw [G,M,t,v0,R,v4];simp only [mul_div_assoc];rw [show 2*(k:J)+1=((2*(k:ℤ)+1:ℤ):J) by push_cast;ring,show 2*(k:J)+2=((2*(k:ℤ)+2:ℤ):J) by push_cast;ring,show -2*(k:J)-2=((-2*(k:ℤ)-2:ℤ):J) by push_cast;ring,show -2*(k:J)-1=((-2*(k:ℤ)-1:ℤ):J) by push_cast;ring,show -(k:J)=((-(k:ℤ):ℤ):J) by push_cast;ring,show (k:J)=(((k:ℤ):ℤ):J) by push_cast;ring,i.fz (2*(k:ℤ)+1),i.fz (2*(k:ℤ)+2),i.fz (-2*(k:ℤ)-2),i.fz (-2*(k:ℤ)-1),i.fA (-(k:ℤ)),i.fA (k:ℤ)]
 push_cast;have U:=GN k;have W:qm (k+1) b d e f-qm k b d e f=-4*(KC (k+1)-KC k)-4/(4*((k+1:ℕ):J)-1)+4/(4*(k:J)-1) - 16/((k+1:ℕ):J)+16/(k:J)+(-(q0 ((k+1:ℕ):D) b-q0 (k:D) b))+(-(q0 ((k+1:ℕ):D) d-q0 (k:D) d))+(-(q0 ((k+1:ℕ):D) e-q0 (k:D) e))+(-(q0 ((k+1:ℕ):D) f-q0 (k:D) f))+(-(q0 ((k+1:ℕ):D) (qY b d e f)-q0 (k:D) (qY b d e f)))+(-(q0 ((k+1:ℕ):D) (qZ b d e f)-q0 (k:D) (qZ b d e f)))+(-(q0 ((k+1:ℕ):D) (y0 b d e f)-q0 (k:D) (y0 b d e f)))+(-(q0 ((k+1:ℕ):D) (y1 b d e f)-q0 (k:D) (y1 b d e f)))+2*(q0 ((2*(k+1)+1:ℕ):D) (qF b d e f) - q0 ((2*k+1:ℕ):D) (qF b d e f))+2*(q0 ((2*(k+1)+1:ℕ):D) (qG b d e f) - q0 ((2*k+1:ℕ):D) (qG b d e f))+2*(q0 ((2*(k+1)+1:ℕ):D) (qH b d e f) - q0 ((2*k+1:ℕ):D) (qH b d e f))+2*(q0 ((2*(k+1)+1:ℕ):D) (ql b d e f) - q0 ((2*k+1:ℕ):D) (ql b d e f)):=by unfold qm;ring
 rw [W,U,g _ i.fc,g _ i.fd,g _ i.fe,g _ i.ff,g _ i.fg,g _ i.fh,g _ i.fi,g _ i.fj,j _ i.fk,j _ i.fl,j _ i.fm,j _ i.fn]
 have m:∀ u:J,(∀ n:ℤ,u+(n:J)≠0)->1/((k:J)-u)+1/((k:J)+u)=2*(k:J)/((k:J)^2-u^2):=by
  intro u l;have N:(k:J)-u≠0:=by simpa using f0.fq l (k:ℤ)
  have Q:(k:J)+u≠0:=fun h=>l (k:ℤ) (by push_cast;linear_combination h)
  have h3:(k:J)^2-u^2≠0:=f0.ft l k;field_simp [N,Q,h3];ring
 have v:∀ u:J,1/(-(k:J)-u)=-(1/((k:J)+u)):=fun u=>by
  rw [show -(k:J)-u=-((k:J)+u) by ring,div_neg]
 have x:∀ (a u:J),1/(-2*(k:J)-a-u)=-(1/(2*(k:J)+a+u)):=fun a u=>by
  rw [show -2*(k:J)-a-u=-(2*(k:J)+a+u) by ring,div_neg]
 have p:∀ (a u:J),1/(-2*(k:J)-a+u)=-(1/(2*(k:J)+a-u)):=fun a u=>by
  rw [show -2*(k:J)-a+u=-(2*(k:J)+a-u) by ring,div_neg]
 have q :-4*(5*(1/(2*(k:J)+1)+1/(2*(k:J)+2))-4/((k:J)+1) - (1/(4*(k:J)+1)+1/(4*(k:J)+2)+1/(4*(k:J)+3)+1/(4*(k:J)+4))) - 4/(4*((k+1:ℕ):J)-1)-16/((k+1:ℕ):J)+4*(4/(2*(k:J)+1)+4/(2*(k:J)+2))+1/((k+1:ℕ):J)+2/(2*(k:J)+1)=4/(4*(k:J)+1):=by
  have vf:(k:J)+1≠0:=(by exact_mod_cast (by omega:k+1≠0));have r:2*(k:J)+1≠0:=by exact_mod_cast (by omega:2*k+1≠0)
  have s:2*(k:J)+2≠0:=(by exact_mod_cast (by omega:2*k+2≠0));have v5:4*(k:J)+1≠0:=by exact_mod_cast (by omega:4*k+1≠0)
  have v6:4*(k:J)+2≠0:=(by exact_mod_cast (by omega:4*k+2≠0));have v7:4*(k:J)+3≠0:=by exact_mod_cast (by omega:4*k+3≠0)
  have v8:4*(k:J)+4≠0:=(by exact_mod_cast (by omega:4*k+4≠0));push_cast;rw [show 4*((k:J)+1)-1=4*(k:J)+3 by ring];field_simp [vf,r,s,v5,v6,v7,v8];ring
 rw [m _ i.fd,m _ i.fe,m _ i.ff];simp only [v,x,p];push_cast at q ⊢;linear_combination q
theorem MV (k:ℕ) (hk:1<=k) {b l m n:J} (A:f0 b l m n) :ze k (b+2) l m n-ze k b l m n=zf (k+1) b l m n-zf k b l m n:=by
 set g:=q1 l m n;set v:=q9 l m n;set i:=q6 l m n;set x:J:=(k:J);have vl:x+b≠0:=fun h=>A.fc (k:ℤ) (by push_cast;linear_combination h)
 have vi:x+1+b≠0:=fun h=>A.fc ((k:ℤ)+1) (by push_cast;linear_combination h)
 have Q:x-1-b≠0:=fun h=>f0.fq A.fc ((k:ℤ)-1) (by push_cast;linear_combination h)
 have R:x-2-b≠0:=fun h=>f0.fq A.fc ((k:ℤ)-2) (by push_cast;linear_combination h)
 have v8:qX (-x) b g v i≠0:=by have:=A.fy (-(k:ℤ));push_cast at this;exact this
 have G:qX (x-1) b g v i≠0:=by have:=A.fy ((k:ℤ)-1);push_cast at this;exact this
 have v0:qi (2*x-1) b g v i≠0:=by have:=A.fx (2*(k:ℤ)-1);push_cast at this;exact this
 have M:qi (2*x) b g v i≠0:=by have:=A.fx (2*(k:ℤ));push_cast at this;exact this
 have v4:qi (-2*x) b g v i≠0:=by have:=A.fx (-2*(k:ℤ));push_cast at this;exact this
 have p:qi (-2*x-1) b g v i≠0:=by have:=A.fx (-2*(k:ℤ)-1);push_cast at this;exact this
 have N:HasDerivAt (fun t=>qX (-t) b g v i) (-y8 (-x) b g i) x:=by have h:=(M9 b g v i (-x)).comp x (hasDerivAt_neg x);simpa [comp_def] using h
 have U:HasDerivAt (fun t=>qX (t-1) b g v i) (y8 (x-1) b g i) x:=by have h:=(M9 b g v i (x-1)).comp x ((ZE x).sub_const 1);simpa [comp_def,XE] using h
 have W:HasDerivAt (fun t=>qi (2*t) b g v i) (2*qK (2*x) b g i) x:=by have h:=(zb b g v i (2*x)).comp x (by simpa [XE] using (ZE x).const_mul (2:J));exact h.congr_deriv (by ring)
 have v9:HasDerivAt (fun t=>qi (-2*t) b g v i) (-2*qK (-2*x) b g i) x:=by
  have vF:HasDerivAt (fun t:J=>-2*t) (-2) x:=(by simpa using (yy (-2) 0 x));have h:=(zb b g v i (-2*x)).comp x vF;exact h.congr_deriv (by ring)
 have v5:HasDerivAt (fun t=>qi (2*t-1) b g v i) (2*qK (2*x-1) b g i) x:=
  (yL (a:=2) (b:=1) (zb b g v i (2*x-1))).congr_deriv (by ring)
 have F:HasDerivAt (fun t=>qi (-2*t-1) b g v i) (-2*qK (-2*x-1) b g i) x:=
  (yL (a:=-2) (b:=1) (zb b g v i (-2*x-1))).congr_deriv (by ring)
 set q:=1/(x+b)+1/(x+1+b) - y8 (-x) b g i/qX (-x) b g v i+2*qK (2*x) b g i/qi (2*x) b g v i;set j:=1/(x-1-b)+1/(x-2-b)+y8 (x-1) b g i/qX (x-1) b g v i - 2*qK (-2*x-1) b g i/qi (-2*x-1) b g v i;set r:=4/(4*x-1)+4/(4*x+1)+1/(x+b)+1/(x-2-b)+(24*x^5-16*g*x^3+2*(g^2-v)*x)/u6 x g v i - y8 (-x) b g i/qX (-x) b g v i+y8 (x-1) b g i/qX (x-1) b g v i;set s:=1/x+2/(2*x-1)+2*qK (2*x-1) b g i/qi (2*x-1) b g v i+2*qK (2*x) b g i/qi (2*x) b g v i - 2*qK (-2*x) b g i/qi (-2*x) b g v i - 2*qK (-2*x-1) b g i/qi (-2*x-1) b g v i;have vh:∀ {a b c d a' b' c' d':J},a≠0->b≠0->c≠0->d≠0->((a'*b+a*b')*c+a*b*c')*d+a*b*c*d'=(a*b*c*d)*(a'/a+b'/b+c'/c+d'/d):=by intro a b c d a' b' c' d' ha hb hc hd;field_simp
 have vu:∀ {a b c d e f a' b' c' d' e' f':J},a≠0->b≠0->c≠0->d≠0->e≠0->f≠0->((((a'*b+a*b')*c+a*b*c')*d+a*b*c*d')*e+a*b*c*d*e')*f+a*b*c*d*e*f'=(a*b*c*d*e*f)*(a'/a+b'/b+c'/c+d'/d+e'/e+f'/f):=by intro a b c d e f a' b' c' d' e' f' ha hb hc hd he hf;field_simp
 have vR:HasDerivAt (fun t=>Kc t b g v i) (Kc x b g v i*q) x:=by
  unfold Kc;dsimp only [q];have h1:=(ZE x).add_const b;have h2:=((ZE x).add_const (1:J)).add_const b
  refine (((h1.fun_mul h2).fun_mul N).fun_mul W).congr_deriv ?_
  simp only [id_eq];rw [vh vl vi v8 M];ring
 have vS:HasDerivAt (fun t=>y7 t b g v i) (y7 x b g v i*j) x:=by
  unfold y7;dsimp only [j];have h1:=((ZE x).sub_const (1:J)).sub_const b;have h2:=((ZE x).sub_const (2:J)).sub_const b
  refine (((h1.fun_mul h2).fun_mul U).fun_mul F).congr_deriv ?_
  simp only [id_eq];rw [vh Q R G p];ring
 have vT:HasDerivAt (fun t=>Ks t b g v i) (Ks x b g v i*r) x:=by
  unfold Ks;dsimp only [r];have vU:=Kj 4 1 x;have vV:=yy 4 1 x;have vW:=(ZE x).add_const b;have vX:=((ZE x).sub_const (2:J)).sub_const b;have hQ:=Sf g v i x
  have vY:4*x-1≠0:=by
   have:(4*k-1:ℕ)≠0:=by omega
   have v7:((4*k-1:ℕ):J)=4*x-1:=by rw [cast_sub (by omega)];push_cast;ring
   rw [← v7];exact ZL this
  have vZ:4*x+1≠0:=by
   have:((4*k+1:ℕ):J)≠0:=ZL (by omega)
   push_cast at this;exact this
  have w3:u6 x g v i≠0:=by
   rw [M7]
   exact Xp (Xp (Xp (by norm_num)
     (f0.ft A.fd k)) (f0.ft A.fe k)) (f0.ft A.ff k)
  exact (((((((vU.const_mul 512).fun_mul vV).fun_mul vW).fun_mul vX).fun_mul hQ).fun_mul N).fun_mul U).congr_deriv
   (by simp only [id_eq];field_simp;ring)
 have w0:HasDerivAt (fun t=>Kt t b g v i) (Kt x b g v i*s) x:=by
  unfold Kt;dsimp only [s];have h1:HasDerivAt (fun t:J=>4*t) 4 x:=by simpa [XE] using (ZE x).const_mul (4:J)
  have h2:=Kj 2 1 x;have vv:x≠0:=ZL (by omega)
  have vb:2*x-1≠0:=by
   have:(2*k-1:ℕ)≠0:=by omega
   have v7:((2*k-1:ℕ):J)=2*x-1:=by rw [cast_sub (by omega)];push_cast;ring
   rw [← v7];exact ZL this
  have vn:4*x≠0:=Xp (by norm_num) vv
  refine (((((h1.fun_mul h2).fun_mul v5).fun_mul W).fun_mul v9).fun_mul F).congr_deriv ?_
  rw [vu vn vb v0 M v4 p];have vw:(4:J)/(4*x)=1/x:=by field_simp
  rw [vw];ring
 have vG:HasDerivAt (fun t=>y6 (2*t-1) (b+2) g v i) (2*y3 (2*x-1) (b+2) g v i) x:=
  (yL (a:=2) (b:=1) (zv (b+2) g v i (2*x-1))).congr_deriv (by ring)
 have vH:HasDerivAt (fun t=>y6 (2*t-1) b g v i) (2*y3 (2*x-1) b g v i) x:=
  (yL (a:=2) (b:=1) (zv b g v i (2*x-1))).congr_deriv (by ring)
 have vI:HasDerivAt (fun t=>yF (2*t+1) b g v i) (2*yV (2*x+1) b g i) x:=
  (R9 (a:=2) (b:=1) (Mo b g v i (2*x+1))).congr_deriv (by ring)
 have vJ:HasDerivAt (fun t=>yF (2*t-1) b g v i) (2*yV (2*x-1) b g i) x:=
  (yL (a:=2) (b:=1) (Mo b g v i (2*x-1))).congr_deriv (by ring)
 have vA:=(((vR.fun_mul vG).fun_sub (vS.fun_mul vH)).fun_sub (vT.fun_mul vI)).fun_add (w0.fun_mul vJ);have vc:(fun t=>Kc t b g v i*y6 (2*t-1) (b+2) g v i - y7 t b g v i*y6 (2*t-1) b g v i - Ks t b g v i*yF (2*t+1) b g v i+Kt t b g v i*yF (2*t-1) b g v i)=fun _=>0:=by ext t;exact u7 t b g v i
 rw [vc] at vA;have vj:=vA.unique (hasDerivAt_const x (0:J));have vo:y7 x b g v i≠0:=by unfold y7;exact Xp (Xp (Xp Q R) G) p
 have vx:=u7 x b g v i;have vK:qm k (b+2) l m n=qm k b l m n+(q-j):=by have h:=Rn k hk A;dsimp only [q,j,g,v,i,x];linear_combination h
 have vL:qm (k+1) b l m n+ya ((k+1:ℕ):J) b g v i=qm k b l m n+(r-j):=by have h:=RK k hk A;dsimp only [r,j,g,v,i,x];linear_combination h
 have vM:ya x b g v i=s-j:=by unfold ya;dsimp only [s,j];ring
 have w1:=uu k hk A;have w2:=uE k hk A;have vN:yA x b g v i=Kt x b g v i/y7 x b g v i:=by unfold yA Kt y7;exact (mul_div_mul_right _ _ p).symm
 have vO:(2*((k+1:ℕ):J)-1)=2*x+1:=by push_cast;ring
 unfold ze qd zf;set C:=(-(1/4:J))*(qc b l m n*qa b l m n/qq b l m n)*(qh k b l m n/(262144*x^9));set R1:=Kc x b g v i;set Y:=y7 x b g v i;set R3:=Ks x b g v i;set R4:=Kt x b g v i;set P1:=y6 (2*x-1) (b+2) g v i;set P2:=y6 (2*x-1) b g v i;set N3:=yF (2*x+1) b g v i;set N4:=yF (2*x-1) b g v i;set v1:=y3 (2*x-1) (b+2) g v i;set v2:=y3 (2*x-1) b g v i;set va:=yV (2*x+1) b g i;set v3:=yV (2*x-1) b g i;set y:=qm k b l m n
 have vB:(qc (b+2) l m n*qa (b+2) l m n/qq (b+2) l m n)*((-(1/4:J))*(qh k (b+2) l m n/(262144*x^9))*(P1*qm k (b+2) l m n+2*v1))=C*(R1/Y)*(P1*(y+(q-j))+2*v1):=by
  rw [vK];have h1:(qc (b+2) l m n*qa (b+2) l m n/qq (b+2) l m n)*((-(1/4:J))*(qh k (b+2) l m n/(262144*x^9)))=(-(1/4:J))*((qc (b+2) l m n*qa (b+2) l m n/qq (b+2) l m n)*qh k (b+2) l m n)/(262144*x^9):=by ring
  rw [← mul_assoc,h1,w1];dsimp only [C,R1,Y,g,v,i,x];ring
 have vC:(qc b l m n*qa b l m n/qq b l m n)*((-(1/4:J))*(qh k b l m n/(262144*x^9))*(P2*y+2*v2))=C*(P2*y+2*v2):=by dsimp only [C];ring
 have vD:(-(1/4:J))*(qc b l m n*qa b l m n/qq b l m n)*(qh (k+1) b l m n/(262144*((k+1:ℕ):J)^9))*yA ((k+1:ℕ):J) b g v i*(yF (2*((k+1:ℕ):J)-1) b g v i*(qm (k+1) b l m n+ya ((k+1:ℕ):J) b g v i)+2*yV (2*((k+1:ℕ):J)-1) b g i)=C*(R3/Y)*(N3*(y+(r-j))+2*va):=by
  rw [vO,vL];have h1:(-(1/4:J))*(qc b l m n*qa b l m n/qq b l m n)*(qh (k+1) b l m n/(262144*((k+1:ℕ):J)^9))*yA ((k+1:ℕ):J) b g v i=(-(1/4:J))*(qc b l m n*qa b l m n/qq b l m n)*((qh (k+1) b l m n/(262144*((k+1:ℕ):J)^9))*yA ((k+1:ℕ):J) b g v i):=by ring
  rw [h1,w2];dsimp only [C,R3,Y,N3,va,y,g,v,i,x];ring
 have vE:(-(1/4:J))*(qc b l m n*qa b l m n/qq b l m n)*(qh k b l m n/(262144*x^9))*yA x b g v i*(N4*(y+ya x b g v i)+2*v3)=C*(R4/Y)*(N4*(y+(s-j))+2*v3):=by rw [vN,vM]
 change _-_=_-_;dsimp only [g,v,i,x,P1,P2,N4,v1,v2,v3,y] at vB vC vD vE ⊢;rw [vB,vC,vD,vE];have vz:R1*(P1*(y+(q-j))+2*v1)-Y*(P2*y+2*v2) - R3*(N3*(y+(r-j))+2*va)+R4*(N4*(y+(s-j))+2*v3)=0:=by linear_combination vj+(y-j)*vx
 have vs:C*(R1/Y)*(P1*(y+(q-j))+2*v1)-C*(P2*y+2*v2) - (C*(R3/Y)*(N3*(y+(r-j))+2*va) - C*(R4/Y)*(N4*(y+(s-j))+2*v3))=(C/Y)*(R1*(P1*(y+(q-j))+2*v1)-Y*(P2*y+2*v2) - R3*(N3*(y+(r-j))+2*va)+R4*(N4*(y+(s-j))+2*v3)):=by field_simp [vo];ring
 rw [vz,XA] at vs;linear_combination vs
theorem Sh {b a d e:J} (i:f0 b a d e) :ud (b+2) a d e-ud b a d e+zf 1 b a d e=0:=by
 set l:=q1 a d e;set v:=q9 a d e;set g:=q6 a d e;set M:=qN b a d e;set r:=qN (qY b a d e) (qZ b a d e) (y0 b a d e) (y1 b a d e);set s:=qN (qF b a d e) (qG b a d e) (qH b a d e) (ql b a d e);set v3:=qN (b+2) a d e
 set A:=qN (qY (b+2) a d e) (qZ (b+2) a d e)
   (y0 (b+2) a d e) (y1 (b+2) a d e)
 set F:=qN (qF (b+2) a d e) (qG (b+2) a d e)
   (qH (b+2) a d e) (ql (b+2) a d e)
 have v1:∀ q:J,f0 q a d e->ud q a d e=(-(1/4:J))*uj q a d e*(qN q a d e+qN (qY q a d e) (qZ q a d e) (y0 q a d e) (y1 q a d e) - 2*qN (qF q a d e) (qG q a d e) (qH q a d e) (ql q a d e)) - (1/4:J)*(qN (qY q a d e) (qZ q a d e) (y0 q a d e) (y1 q a d e) - qN (qF q a d e) (qG q a d e) (qH q a d e) (ql q a d e)):=by
  intro q vK;unfold ud uj;have vF:qa q a d e=qc q a d e-qq q a d e:=by linear_combination -Rl q a d e
  have vu:=vK.fB;rw [vF];field_simp [vu];ring
 have v4:v3-M=-(1/b+2/(b+1)+1/(b+2)):=by
  dsimp only [v3,M,qN]
  have h:=Ma (by norm_num:(0:D) < 1)
   (by simpa using i.fc 1)
   (by simpa using i.fc 0)
   (fun h=>i.fc 2 (by push_cast at h ⊢;linear_combination h))
   (fun h=>i.fc 1 (by push_cast at h ⊢;linear_combination h))
   (fun n=>by simpa using f0.fr i.fc 1 n)
   (fun n=>by simpa using f0.fs i.fc 1 1 n)
   (fun n=>by simpa using f0.fs i.fc 2 1 n)
  change (q0 1 (b+2)+qe a+qe d+qe e)-(q0 1 b+qe a+qe d+qe e)=_;have h1:b+((1:D):J)=b+1:=by simp
  have h2:b+1-((1:D):J)=b:=(by simp);have h3:b+1+((1:D):J)=b+2:=by push_cast;ring
  have h4:b+2-((1:D):J)=b+1:=by push_cast;ring
  rw [h1,h2,h3,h4] at h;linear_combination h
 have k:∀ (u:J),(∀ n:ℤ,u+(n:J)≠0)->qe (u+1)-qe u=-(1/u+1/(u+1)):=by
  intro u R
  have h:=yT (by norm_num:(0:D) < 1)
   (by simpa using R 1) (by simpa using R 0)
   (fun n=>by simpa using f0.fr R 1 n)
   (fun n=>by simpa using f0.fs R 1 1 n)
  change q0 1 (u+1)-q0 1 u=_;rw [h];push_cast;ring
 have U:A-r=y8 0 b l g/qX 0 b l v g+y8 (-1) b l g/qX (-1) b l v g:=by
  dsimp only [A,r,qN];simp only [zW,zX,zY,zZ];rw [show (0:J)=((0:ℤ):J) by norm_num,show (-1:J)=((-1:ℤ):J) by norm_num,i.fA 0,i.fA (-1)];push_cast
  have hf:∀ u:J,-(1/u+1/(u+1))=1/(0-u)+1/(-1-u):=fun u=>by
   rw [show (0:J)-u=-u by ring,show (-1:J)-u=-(u+1) by ring,div_neg,div_neg];ring
  linear_combination k _ i.fg+k _ i.fh+k _ i.fi+k _ i.fj+hf (qY b a d e)+hf (qZ b a d e)+hf (y0 b a d e)+hf (y1 b a d e)
 have W:F-s=qK 0 b l g/qi 0 b l v g+qK (-1) b l g/qi (-1) b l v g:=by
  dsimp only [F,s,qN];simp only [KL,KM,KN,KO];rw [show (0:J)=((0:ℤ):J) by norm_num,show (-1:J)=((-1:ℤ):J) by norm_num,i.fz 0,i.fz (-1)];push_cast
  have h4:qe (ql b a d e-1)-qe (ql b a d e)=-(1/(-ql b a d e)+1/(-ql b a d e+1)):=by
   have hn:qe (ql b a d e-1)=qe (-ql b a d e+1):=by change q0 1 _=q0 1 _;rw [← qW];congr 1;ring
   have vG:qe (ql b a d e)=qe (-ql b a d e):=(qW _).symm;rw [hn,vG];exact k (-ql b a d e) (fun n h=>i.fn (-n) (by push_cast;linear_combination -h))
  have hf:∀ u:J,-(1/u+1/(u+1))=1/(0-u)+1/(-1-u):=fun u=>by
   rw [show (0:J)-u=-u by ring,show (-1:J)-u=-(u+1) by ring,div_neg,div_neg];ring
  have vH:-(1/(-ql b a d e)+1/(-ql b a d e+1))=1/(0+ql b a d e)+1/(-1+ql b a d e):=by rw [show (0:J)+ql b a d e=ql b a d e by ring,show (-1:J)+ql b a d e=-(-ql b a d e+1) by ring,div_neg,div_neg];ring
  linear_combination k _ i.fk+k _ i.fl+k _ i.fm+h4+hf (qF b a d e)+hf (qG b a d e)+hf (qH b a d e)+vH
 have va:qm 1 b a d e+ya 1 b l v g=-(M+r-2*s)+4+2*qK (-1) b l g/qi (-1) b l v g+1/b+1/(1+b)-y8 0 b l g/qX 0 b l v g:=by
  have vw:KC 1=(17:J)/12:=by unfold KC yj;rw [show Icc 1 1={1} by decide,show Icc 1 (2*1)={1,2} by decide,show Icc 1 (4*1)={1,2,3,4} by decide];simp [Finset.sum_insert,sum_singleton];norm_num
  have Q:∀ (u:J),(∀ n:ℤ,u+(n:J)≠0)->2*q0 ((2*1+1:ℕ):D) u=2*qe u+6-2/(1-u)-2/(1+u)-2/(2-u)-2/(2+u):=fun u R=>by
   have h1:=KG (by norm_num:(0:D) < 1) (fun n=>by simpa using f0.fr R 1 n);have h2:=KG (by norm_num:(0:D) < 2) (fun n=>by simpa using f0.fr R 2 n);have vx:q0 3 u-qe u=-(2*u^2/(1*(1^2-u^2)))-2*u^2/(2*(2^2-u^2)):=by change q0 3 u-q0 1 u=_;rw [show (1:D)+1=2 by norm_num] at h1;rw [show (2:D)+1=3 by norm_num] at h2;simp only [Zd,Zc] at h1 h2;linear_combination h1+h2
   have vN:1-u≠0:=(by simpa using f0.fq R 1);have vO:1+u≠0:=fun h=>R 1 (by push_cast;linear_combination h)
   have vP:2-u≠0:=(by simpa using f0.fq R 2);have vQ:2+u≠0:=fun h=>R 2 (by push_cast;linear_combination h)
   rw [show ((2*1+1:ℕ):D)=3 by norm_num];have vy:-2*(2*u^2/(1*(1^2-u^2))+2*u^2/(2*(2^2-u^2)))=6-2/(1-u)-2/(1+u)-2/(2-u)-2/(2+u):=by rw [show (1:J)^2-u^2=(1-u)*(1+u) by ring,show (2:J)^2-u^2=(2-u)*(2+u) by ring];field_simp;ring
   linear_combination 2*vx+vy
  unfold qm ya;simp only [cast_one,XE,sub_self,zero_sub];rw [vw,show (2:J)-1=1 by ring,show (1:J)-2-b=-(1+b) by ring];simp only [mul_div_assoc];rw [show (-2:J)=((-2:ℤ):J) by norm_num,show (-1:J)=((-1:ℤ):J) by norm_num,show (1:J)=((1:ℤ):J) by norm_num,show (2:J)=((2:ℤ):J) by norm_num,i.fz (-2),i.fz (-1),i.fz 1,i.fz 2];push_cast;have vo:∀ u:J,1/(-1-u)=-(1/(1+u)):=fun u=>by rw [show (-1:J)-u=-(1+u) by ring,div_neg]
  have vp:∀ u:J,1/(-2-u)=-(1/(2+u)):=fun u=>by rw [show (-2:J)-u=-(2+u) by ring,div_neg]
  have ve:1/(-1+ql b a d e)=-(1/(1-ql b a d e)):=(by rw [show (-1:J)+ql b a d e=-(1-ql b a d e) by ring,div_neg]);have vf:1/(-2+ql b a d e)=-(1/(2-ql b a d e)):=by rw [show (-2:J)+ql b a d e=-(2-ql b a d e) by ring,div_neg]
  simp only [vo,vp,ve,vf,div_neg];rw [show (3:D)=((2*1+1:ℕ):D) by norm_num];dsimp only [M,r,s,qN];have vr:∀ z:J,q0 1 z=qe z:=fun _=>rfl;simp only [vr];linear_combination Q _ i.fk+Q _ i.fl+Q _ i.fm+Q _ i.fn
 rw [v1 (b+2) i.fw,v1 b i];set j:=qi 0 b l v g;set f:=qi (-1) b l v g;set x:=qK 0 b l g;set m:=qK (-1) b l g;set t:=qX 0 b l v g;set N:=qX (-1) b l v g;set p:=y8 0 b l g;set y:=y8 (-1) b l g;set N0:=yF 1 b l v g;set Nd:=yV 1 b l g
 have vg:zf 1 b a d e=(-(1/4:J))*(G1 1 b a d e*(qm 1 b a d e+ya 1 b l v g)+(-2*g/((1+b)*j*f))*(2*Nd)):=by
  have vs:=zT i;have vq:=Mb i;unfold zf;rw [show (2*((1:ℕ):J)-1)=1 by norm_num];dsimp only [l,v,g,j,f,Nd] at vs vq ⊢;have vz:(-(1/4:J))*(qc b a d e*qa b a d e/qq b a d e)*(qh 1 b a d e/(262144*((1:ℕ):J)^9))*yA ((1:ℕ):J) b l v g=(-(1/4:J))*((qc b a d e*qa b a d e/qq b a d e)*(qh 1 b a d e/(262144*(1:J)^9))*yA 1 b l v g):=by simp only [cast_one];ring
  rw [vz,vq,vs];ring
 rw [vg,va]
 have vb:uj (b+2) a d e=16*(b+2)*g/f:=by
  unfold uj;have vA:=M8 b a d e;have vB:f≠0:=by simpa [f] using i.fx (-1)
  have vE:=i.fw.fB;rw [show qc (b+2) a d e=(b+2)*g by simp only [qc,g,q6];ring]
  field_simp;dsimp only [f,l,v,g];rw [vA];ring
 have vh:t=j+16*b*g:=by simp only [t,j,qX,qi];ring
 have vi:N=f+16*(b+2)*g:=by simp only [N,f,qX,qi];ring
 have vj:p=x-32*g:=by simp only [p,x,y8,qK];ring
 have vc:y=m-32*g:=by simp only [y,m,y8,qK];ring
 have v8:N0=8*(1+b)*(b*f-(b+2)*j):=by linear_combination M5 b l v g
 have vI:=f0.ne_zero i.fc;have vt:1+b≠0:=fun h=>i.fc 1 (by push_cast;linear_combination h)
 have vC:b+1≠0:=fun h=>i.fc 1 (by push_cast;linear_combination h)
 have vJ:b+2≠0:=by simpa using i.fc 2
 have v2:j≠0:=by simpa [j] using i.fx 0
 have G:f≠0:=by simpa [f] using i.fx (-1)
 have vk:t≠0:=by simpa [t] using i.fy 0
 have vl:N≠0:=by simpa [N] using i.fy (-1)
 have vd :(-(1/4:J))*uj (b+2) a d e*(v3+A-2*F)-(1/4:J)*(A-F) - ((-(1/4:J))*uj b a d e*(M+r-2*s)-(1/4:J)*(r-s))+(-(1/4:J))*(G1 1 b a d e*(-(M+r-2*s)+4+2*m/f+1/b+1/(1+b)-p/t)+(-2*g/((1+b)*j*f))*(2*Nd))=(-(1/4:J))*uj (b+2) a d e*((v3-M)+(A-r)-2*(F-s)) - (1/4:J)*((A-r)-(F-s))+(-(1/4:J))*(G1 1 b a d e*(4+2*m/f+1/b+1/(1+b)-p/t)+(-2*g/((1+b)*j*f))*(2*Nd)):=by linear_combination -(1/4:J)*(M+r-2*s)*MC i
 change _-_+_=0;dsimp only [j,f,m,t,p,Nd] at vd ⊢;rw [vd,v4,U,W,vb,zT i];change (-(1/4:J))*(16*(b+2)*g/f)*(-(1/b+2/(b+1)+1/(b+2))+(p/t+y/N)-2*(x/j+m/f)) - (1/4:J)*((p/t+y/N)-(x/j+m/f))+(-(1/4:J))*((-2*g*N0/((1+b)*j*f))*(4+2*m/f+1/b+1/(1+b)-p/t)+(-2*g/((1+b)*j*f))*(2*Nd))=0;have Y:(-(1/4:J))*(16*(b+2)*g/f)*(p/t)-(1/4:J)*(p/t)+(-(1/4:J))*((-2*g*N0/((1+b)*j*f))*(-p/t))=(-(1/4:J))*(p/j):=by rw [v8];field_simp [vt,v2,G,vk];rw [vh];ring
 have v0:(-(1/4:J))*(16*(b+2)*g/f)*(y/N)-(1/4:J)*(y/N)=(-(1/4:J))*(y/f):=by field_simp [G,vl];rw [vi];ring
 have v9:(-(1/4:J))*(16*(b+2)*g/f)*(-(1/b+2/(b+1)+1/(b+2))-2*(x/j+m/f))+(1/4:J)*(x/j+m/f)+(-(1/4:J))*(p/j)+(-(1/4:J))*(y/f)+(-(1/4:J))*((-2*g*N0/((1+b)*j*f))*(4+2*m/f+1/b+1/(1+b))+(-2*g/((1+b)*j*f))*(2*Nd))=(1/4:J)*(g/((1+b)^2*j*f))*(16*(1+b)^2*f+32*(b+2)*(1+b)*j+16*(1+b)^2*j+32*(1+b)^2*(f+j)+32*(b+2)*(1+b)^2*x+32*b*(1+b)^2*m+2*(1+b)*N0*4+2*N0+4*(1+b)*Nd):=by rw [vj,vc];field_simp [vI,vt,vC,vJ,v2,G];rw [v8];ring
 have vD:16*(1+b)^2*f+32*(b+2)*(1+b)*j+16*(1+b)^2*j+32*(1+b)^2*(f+j)+32*(b+2)*(1+b)^2*x+32*b*(1+b)^2*m+2*(1+b)*N0*4+2*N0+4*(1+b)*Nd=0:=
  RJ b l v g
 rw [vD,XA] at v9;linear_combination Y+v0+v9
end
end MO487665.MasterI
namespace MO487665.MasterI
open Complex Real Filter Topology Finset OMA.S_mo_487665 MO487665.PolyCert
noncomputable section
lemma norm_PsiShift_le_of_re {a:D} (A:1<=a) {u:J} (q : |u.re| <=a-2/5) :‖q0 a u‖<=(25/2*∑' n:ℕ,(1:D)/((n:D)+1)^3)*‖u‖^2:=by
 have p:Summable (fun n:ℕ=>(1:D)/((n:D)+1)^3):=
  qv (by omega)
 have e:∀ n:ℕ,‖2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))‖<=(25/2*‖u‖^2)*((1:D)/((n:D)+1)^3):=by
  intro n;have y:(0:D) < (n:D)+1:=by positivity
  have s:(n:D)+1<=(n:D)+a:=(by linarith);have k:(0:D) < (n:D)+a:=by linarith
  have l:(2/5:D)*((n:D)+1)<=((n:J)+(a:J)-u).re:=by
   simp only [sub_re,add_re,natCast_re,ofReal_re]
   have:=(abs_le.mp q).2
   linarith
  have m:(2/5:D)*((n:D)+1)<=((n:J)+(a:J)+u).re:=by
   simp only [add_re,natCast_re,ofReal_re]
   have:=(abs_le.mp q).1
   linarith
  have f:(2/5:D)*((n:D)+1)<=‖(n:J)+(a:J)-u‖:=
   ZQ l (Z2 _)
  have g:(2/5:D)*((n:D)+1)<=‖(n:J)+(a:J)+u‖:=
   ZQ m (Z2 _)
  have h:(n:D)+1<=‖(n:J)+(a:J)‖:=by
   rw [show (n:J)+(a:J)=(((n:D)+a:D):J) by push_cast;rfl,T,Z,Xi k]
   exact s
  have r:((n:J)+(a:J))^2-u^2=((n:J)+(a:J)-u)*((n:J)+(a:J)+u):=by ring
  have i:(4/25:D)*((n:D)+1)^3<=‖((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2)‖:=by
   rw [r,X5,X5];have v:(4/25:D)*((n:D)+1)^2<=‖(n:J)+(a:J)-u‖*‖(n:J)+(a:J)+u‖:=by have x:0<=(2/5:D)*((n:D)+1):=(by positivity);nlinarith [ZZ f g x (ZW _)]
   have t:0<=(4/25:D)*((n:D)+1)^2:=(by positivity);have F:=ZZ h v t (ZW _);linarith
  have j:(0:D) < (4/25:D)*((n:D)+1)^3:=(by positivity);rw [X7,X5,X6,XP]
  calc 2*‖u‖^2/‖((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2)‖
    <=2*‖u‖^2/((4/25:D)*((n:D)+1)^3):=
         X1 (by positivity) j i
   _=(25/2*‖u‖^2)*(1/((n:D)+1)^3):=by field_simp;ring
 unfold q0
 have d:Summable (fun n:ℕ=>(25/2*‖u‖^2)*((1:D)/((n:D)+1)^3)):=
  p.mul_left _
 calc ‖∑' n:ℕ,2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))‖
   <=∑' n:ℕ,‖2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))‖:=
        Xv (d.of_nonneg_of_le (fun _=>ZW _) e)
  _<=∑' n:ℕ,(25/2*‖u‖^2)*((1:D)/((n:D)+1)^3):=
        ZO e (d.of_nonneg_of_le (fun _=>ZW _) e) d
  _=(25/2*∑' n:ℕ,(1:D)/((n:D)+1)^3)*‖u‖^2:=by rw [tsum_mul_left];ring
lemma uO (n r:ℕ):(choose n r:D)<=(2:D)^n:=by
 have h:choose n r<=2^n:=by
  calc choose n r<=∑ i∈range (n+1),choose n i:=by
         by_cases hr:r<=n
         · exact single_le_sum (fun _ _=>Nat.zero_le _) (Zz.mpr (by omega))
         · rw [Nat.choose_eq_zero_of_lt (by omega)];exact Nat.zero_le _
   _=2^n:=Nat.sum_range_choose n
 exact_mod_cast h
lemma Mp (k:ℕ):(4:D)^k/(2*(k:D)+1)<=(choose (2*k) k:D):=by
 have a:(2:ℕ)^(2*k)<=(2*k+1)*choose (2*k) k:=by
  calc 2^(2*k)=∑ i∈range (2*k+1),choose (2*k) i:=(Nat.sum_range_choose (2*k)).symm
   _<=∑ _i∈range (2*k+1),choose (2*k) k:=
    Finset.sum_le_sum fun i _=>by
         have h:=Nat.choose_le_middle i (2*k);rw [show 2*k/2=k by omega] at h;exact h
   _=(2*k+1)*choose (2*k) k:=by simp
 have f:(4:D)^k<=(2*(k:D)+1)*(choose (2*k) k:D):=by
  have e:(4:ℕ)^k=2^(2*k):=by rw [XJ];norm_num
  rw [← e] at a;exact_mod_cast a
 have d:(0:D) < 2*(k:D)+1:=by positivity
 exact (div_le_iff₀ d).mpr (by linarith)
lemma KB {z w:J} {a:D} (d:0 < a)
  (e : |z.re| <=a*w.re) (him : |z.im| <=a* |w.im|) :
  ‖z‖<=a*‖w‖:=by
 have h:‖z‖^2<=(a*‖w‖)^2:=by
  rw [XG,O,O,Complex.normSq_apply,Complex.normSq_apply];have f:z.re^2<=(a*w.re)^2:=by rw [← sq_abs z.re];exact X0 (Xh _) e 2
  have g:z.im^2<=(a* |w.im|)^2:=by rw [← sq_abs z.im];exact X0 (Xh _) him 2
  rw [XG,sq_abs] at g;rw [XG] at f;nlinarith
 have f:0<=a*‖w‖:=Xm (ZR d) (ZW w);nlinarith [ZW z]
lemma zD (N:ℕ) :(∏ j∈Icc 1 N,((j:J)^2))=((factorial N:J)^2):=by
 rw [Finset.prod_pow];congr 1
 induction N with
 | zero=>simp
 | succ N ih=>
   have a:Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by ext j;simp only [Zy,Finset.mem_insert];omega
   rw [a,prod_insert (by simp),ih,Nat.factorial_succ];push_cast;ring
lemma Rb (N:ℕ) (u:J) :(∏ j∈Icc 1 N,(1-u^2/(j:J)^2))=(∏ j∈Icc 1 N,((j:J)^2-u^2))/((factorial N:J)^2):=by
 have d:(factorial N:J)^2≠0:=
  Xq 2 (ZL (factorial_ne_zero N))
 rw [← zD N,← prod_div_distrib]
 refine Xs rfl fun j e=>?_
 have a:(j:J)≠0:=ZL (by have:=(Zy.mp e).1;omega)
 field_simp [a]
lemma Si (k:ℕ) (hk:1<=k) (b a d e:J) :qh k b a d e=((choose (4*k) (2*k):J)*(k:J)^9/(4*(k:J)-1))*(∏ j∈Icc 1 (k-1),((j:J)^2-b^2)*((j:J)^2-a^2)*((j:J)^2-d^2)*((j:J)^2-e^2)*((j:J)^2-(qY b a d e)^2)*((j:J)^2-(qZ b a d e)^2)*((j:J)^2-(y0 b a d e)^2)*((j:J)^2-(y1 b a d e)^2)) / (∏ m∈Icc 1 (2*k),((m:J)^2-(qF b a d e)^2)*((m:J)^2-(qG b a d e)^2)*((m:J)^2-(qH b a d e)^2)*((m:J)^2-(ql b a d e)^2)):=by
 have l:(factorial (2*k):J)=(choose (2*k) k:J)*(k:J)^2*(factorial (k-1):J)^2:=by
  have y:=Nat.choose_mul_factorial_mul_factorial (by omega:k<=2*k);have v:2*k-k=k:=by omega
  rw [v] at y
  have A:factorial k=k*factorial (k-1):=by
   cases k with
   | zero=>omega
   | succ m=>exact Nat.factorial_succ m
  have x:factorial (2*k)=choose (2*k) k*k^2*factorial (k-1)^2:=by rw [← y,A];ring
  exact_mod_cast x
 unfold qh yz;simp only [prod_mul_distrib,Rb];have g:(factorial (k-1):J)≠0:=ZL (factorial_ne_zero _);have p:(factorial (2*k):J)≠0:=ZL (factorial_ne_zero _)
 have n:(choose (2*k) k:J)≠0:=
  ZL (Nat.ne_of_gt (Nat.choose_pos (by omega)))
 have r:(k:J)≠0:=ZL (by omega)
 have h:4*(k:J)-1≠0:=by
  have:(4*k-1:ℕ)≠0:=by omega
  have s:((4*k-1:ℕ):J)=4*(k:J)-1:=by rw [cast_sub (by omega)];push_cast;ring
  rw [← s];exact ZL this
 have q:((factorial (2*k):J)^2)^4/(((factorial (k-1):J)^2)^8)=(choose (2*k) k:J)^8*(k:J)^16:=by rw [l];field_simp [g]
 set F:=∏ j∈Icc 1 (k-1),((j:J)^2-b^2);set G:=∏ j∈Icc 1 (k-1),((j:J)^2-a^2);set M:=∏ j∈Icc 1 (k-1),((j:J)^2-d^2);set N:=∏ j∈Icc 1 (k-1),((j:J)^2-e^2);set Q:=∏ j∈Icc 1 (k-1),((j:J)^2-(qY b a d e)^2);set R:=∏ j∈Icc 1 (k-1),((j:J)^2-(qZ b a d e)^2);set U:=∏ j∈Icc 1 (k-1),((j:J)^2-(y0 b a d e)^2);set W:=∏ j∈Icc 1 (k-1),((j:J)^2-(y1 b a d e)^2);set Y:=∏ m∈Icc 1 (2*k),((m:J)^2-(qF b a d e)^2);set D2:=∏ m∈Icc 1 (2*k),((m:J)^2-(qG b a d e)^2);set D3:=∏ m∈Icc 1 (2*k),((m:J)^2-(qH b a d e)^2);set D4:=∏ m∈Icc 1 (2*k),((m:J)^2-(ql b a d e)^2);have v3:∀ (f i:J),f≠0->i≠0->(choose (4*k) (2*k):J)/((4*(k:J)-1)*(k:J)^7*(choose (2*k) k:J)^8)*(F/f*(G/f)*(M/f)*(N/f)*(Q/f)*(R/f)*(U/f)*(W/f)) / (Y/i*(D2/i)*(D3/i)*(D4/i))=((choose (4*k) (2*k):J)/((4*(k:J)-1)*(k:J)^7*(choose (2*k) k:J)^8)*(i^4/f^8))*(F*G*M*N*Q*R*U*W)/(Y*D2*D3*D4):=by intro f i _ _;simp only [Xy,mul_inv,inv_inv];ring
 rw [v3 _ _ (Xq 2 g) (Xq 2 p),q];have t:(choose (4*k) (2*k):J)/((4*(k:J)-1)*(k:J)^7*(choose (2*k) k:J)^8)*((choose (2*k) k:J)^8*(k:J)^16)=(choose (4*k) (2*k):J)*(k:J)^9/(4*(k:J)-1):=by field_simp [h,r,n]
 rw [t]
structure f5 (b:J) (r2 r3 r4:D):Prop where
 fF : |b.re| <=11/10
 hr2 : |r2| <=1/30
 hr3 : |r3| <=1/30
 hr4 : |r4| <=1/30
lemma f5.fG {b:J} {r2 r3 r4:D} (a:f5 b r2 r3 r4) :
   |(qY b r2 r3 r4).re| <=3/5∧ |(qZ b r2 r3 r4).re| <=3/5∧
   |(y0 b r2 r3 r4).re| <=3/5∧ |(y1 b r2 r3 r4).re| <=3/5:=by
 have hb:=abs_le.mp a.fF;have d:=abs_le.mp a.hr2;have e:=abs_le.mp a.hr3;have f:=abs_le.mp a.hr4
 refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;>
 · simp only [qY,qZ,y0,y1,div_ofNat_re,add_re,sub_re,ofReal_re];constructor <;> linarith
lemma f5.fH {b:J} {r2 r3 r4:D} (a:f5 b r2 r3 r4) :
   |(qF b r2 r3 r4).re| <=3/5∧ |(qG b r2 r3 r4).re| <=3/5∧
   |(qH b r2 r3 r4).re| <=3/5∧ |(ql b r2 r3 r4).re| <=3/5:=by
 have hb:=abs_le.mp a.fF;have d:=abs_le.mp a.hr2;have e:=abs_le.mp a.hr3;have f:=abs_le.mp a.hr4
 refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;>
 · simp only [qF,qG,qH,ql,div_ofNat_re,add_re,sub_re,neg_re,ofReal_re];constructor <;> linarith
lemma f5.fI {b:J} {r2 r3 r4:D} :(qY b r2 r3 r4).im=b.im/2∧(qZ b r2 r3 r4).im=b.im/2∧(y0 b r2 r3 r4).im=b.im/2∧(y1 b r2 r3 r4).im=b.im/2∧(qF b r2 r3 r4).im=b.im/2∧(qG b r2 r3 r4).im=b.im/2∧(qH b r2 r3 r4).im=b.im/2∧(ql b r2 r3 r4).im=-(b.im/2):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
 · simp only [qY,qZ,y0,y1,qF,qG,qH,ql,div_ofNat_im,add_im,sub_im,neg_im,ofReal_im];ring
lemma f5.fJ {b:J} {e f g:D} (n:f5 b e f g) (m:ℕ) (j:1<=m) :((m:J)^2-(qF b e f g)^2)≠0∧((m:J)^2-(qG b e f g)^2)≠0∧((m:J)^2-(qH b e f g)^2)≠0∧((m:J)^2-(ql b e f g)^2)≠0:=by
 have a:=n.fH
 have d:∀ u:J,|u.re| <=3/5->(m:J)^2-u^2≠0:=by
  intro u l
  have p:((m:J)-u).re>=2/5:=by
   simp only [sub_re,natCast_re];have k:(1:D)<=(m:D):=by exact_mod_cast j
   linarith [(abs_le.mp l).2]
  have q:((m:J)+u).re>=2/5:=by
   simp only [add_re,natCast_re];have k:(1:D)<=(m:D):=by exact_mod_cast j
   linarith [(abs_le.mp l).1]
  have i:(m:J)^2-u^2=((m:J)-u)*((m:J)+u):=(by ring);rw [i]
  exact Xp
   (fun h=>by rw [h,zero_re] at p;linarith)
   (fun h=>by rw [h,zero_re] at q;linarith)
 exact ⟨d _ a.1,d _ a.2.1,d _ a.2.2.1,d _ a.2.2.2⟩
lemma KT (k:ℕ) (x:1<=k) (f:ℕ->D) :∏ m∈Icc 1 (2*k),f m=(f 1*f 2)*(∏ j∈Icc 1 (k-1),f (j+2))*(∏ j∈Icc 1 (k-1),f (j+k+1)):=by
 have p:Icc 1 (2*k)=Icc 1 (k+1) ∪ Icc (k+2) (2*k):=by ext m;simp only [Zy,mem_union];omega
 have h:Disjoint (Icc 1 (k+1)) (Icc (k+2) (2*k)):=by rw [disjoint_left];intro m a d;simp only [Zy] at a d;omega
 have q:Icc 1 (k+1)=Icc 1 2 ∪ Icc 3 (k+1):=by ext m;simp only [Zy,mem_union];omega
 have i:Disjoint (Icc 1 2) (Icc 3 (k+1)):=by rw [disjoint_left];intro m a d;simp only [Zy] at a d;omega
 rw [p,prod_union h,q,prod_union i];have l:Icc 1 2={1,2}:=by decide
 rw [l,Finset.prod_pair (by decide:(1:ℕ)≠2)]
 have r:∏ m∈Icc 3 (k+1),f m=∏ j∈Icc 1 (k-1),f (j+2):=by
  refine Finset.prod_bij (fun m _=>m-2) ?_ ?_ ?_ ?_
  · intro m e;simp only [Zy] at e ⊢;omega
  · intro t a v d n;simp only [Zy] at a d;omega
  · intro j g;simp only [Zy] at g;exact ⟨j+2,Zy.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro m e;simp only [Zy] at e;congr 1;omega
 have s:∏ m∈Icc (k+2) (2*k),f m=∏ j∈Icc 1 (k-1),f (j+k+1):=by
  refine Finset.prod_bij (fun m _=>m-(k+1)) ?_ ?_ ?_ ?_
  · intro m e;simp only [Zy] at e ⊢;omega
  · intro t a v d n;simp only [Zy] at a d;omega
  · intro j g;simp only [Zy] at g;exact ⟨j+k+1,Zy.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro m e;simp only [Zy] at e;congr 1;omega
 rw [r,s]
lemma Rc (k:ℕ) (r:1<=k) :(∏ j∈Icc 1 (k-1),((j+k:D)^2))=((factorial (2*k-1):D)/(factorial k:D))^2:=by
 rw [Finset.prod_pow];congr 1;have f:(factorial k:D)≠0:=ZL (factorial_ne_zero k);rw [eq_div_iff f]
 have g:(∏ j∈Icc 1 (k-1),(j+k))*factorial k=factorial (2*k-1):=by
  have a:∀ N:ℕ,∏ j∈Icc 1 N,j=factorial N:=by
    intro N;induction N with
    | zero=>simp
    | succ N ih=>
      have h:Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by ext j;simp only [Zy,Finset.mem_insert];omega
      rw [h,prod_insert (by simp),ih,Nat.factorial_succ]
  have d:Icc 1 (2*k-1)=Icc 1 k ∪ Icc (k+1) (2*k-1):=by ext m;simp only [Zy,mem_union];omega
  have e:Disjoint (Icc 1 k) (Icc (k+1) (2*k-1)):=by rw [disjoint_left];intro m i l;simp only [Zy] at i l;omega
  rw [← a (2*k-1),d,prod_union e,a k,mul_comm];congr 1
  refine Finset.prod_bij (fun j _=>j+k) ?_ ?_ ?_ ?_
  · intro j n;simp only [Zy] at n ⊢;omega
  · intro s _ t _ q;omega
  · intro m p;simp only [Zy] at p;exact ⟨m-k,Zy.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro _ _;rfl
 exact_mod_cast g
lemma Rd {k:ℕ} (q:1<=k) :((16:D)^k*(k:D)^9)*(256*(4:D)^k*(4/(choose (2*k) k:D)^2)^3)<=12000000*(k:D)^15*(1/64:D)^k:=by
 have i:=Mp k;have a:(0:D) < (4:D)^k/(2*(k:D)+1):=by positivity
 have d:1/(choose (2*k) k:D)<=(2*(k:D)+1)/(4:D)^k:=by have g:=one_div_le_one_div_of_le a i;simpa [one_div_div] using g
 have e:(4/(choose (2*k) k:D)^2)^3<=64*((2*(k:D)+1)/(4:D)^k)^6:=by
  have g:(1/(choose (2*k) k:D))^6<=((2*(k:D)+1)/(4:D)^k)^6:=
   X0 (by positivity) d 6
  have j:(4/(choose (2*k) k:D)^2)^3=64*(1/(choose (2*k) k:D))^6:=(by ring);rw [j];linarith
 have f:(2*(k:D)+1)^6<=729*(k:D)^6:=by
  have s:(1:D)<=(k:D):=(by exact_mod_cast q);have g:2*(k:D)+1<=3*(k:D):=by linarith
  calc (2*(k:D)+1)^6<=(3*(k:D))^6:=X0 (by positivity) g 6
   _=729*(k:D)^6:=by ring
 have h:(16:D)^k*(4:D)^k/((4:D)^k)^6=(1/64:D)^k:=by rw [← XJ,mul_comm k 6,XJ,← XG,← XH];congr 1;norm_num
 have l:((16:D)^k*(k:D)^9)*(256*(4:D)^k*(4/(choose (2*k) k:D)^2)^3)<=((16:D)^k*(k:D)^9)*(256*(4:D)^k*(64*((2*(k:D)+1)/(4:D)^k)^6)):=
  ZX (ZX e (by positivity)) (by positivity)
 have m:((16:D)^k*(k:D)^9)*(256*(4:D)^k*(64*((2*(k:D)+1)/(4:D)^k)^6))=16384*(k:D)^9*(2*(k:D)+1)^6*(1/64:D)^k:=by rw [← h,XH];ring
 have n:16384*(k:D)^9*(2*(k:D)+1)^6*(1/64:D)^k<=16384*(k:D)^9*(729*(k:D)^6)*(1/64:D)^k:=
  ZY (ZX f (by positivity)) (by positivity)
 have p:16384*(k:D)^9*(729*(k:D)^6)*(1/64:D)^k<=12000000*(k:D)^15*(1/64:D)^k:=by
  have r:=ZY (show (16384:D)*729<=12000000 by norm_num)
   (show (0:D)<=(k:D)^15*(1/64:D)^k by positivity)
  linarith [show (16384:D)*(k:D)^9*(729*(k:D)^6)*(1/64:D)^k=(16384*729)*((k:D)^15*(1/64:D)^k) by ring,show 12000000*(k:D)^15*(1/64:D)^k=12000000*((k:D)^15*(1/64:D)^k) by ring]
 linarith
set_option maxHeartbeats 600000 in
theorem yX {k:ℕ} (hk:1<=k) {b:J} {r2 r3 r4:D}
  (hs:f5 b r2 r3 r4) :
  ‖qh k b r2 r3 r4‖<=12000000*(k:D)^15*(1/64:D)^k:=by
 rw [Si k hk b r2 r3 r4];set u1:=qY b r2 r3 r4;set u2:=qZ b r2 r3 r4;set u3:=y0 b r2 r3 r4;set u4:=y1 b r2 r3 r4;set f:=qF b r2 r3 r4;set F:=qG b r2 r3 r4;set G:=qH b r2 r3 r4;set M:=ql b r2 r3 r4;have W:=hs.fG;have d:=hs.fH;have him:=f5.fI (b:=b) (r2:=r2) (r3:=r3) (r4:=r4)
 have vA:‖(choose (4*k) (2*k):J)*(k:J)^9/(4*(k:J)-1)‖<=(16:D)^k*(k:D)^9:=by
  rw [X7,X5,X6,o,o]
  have vu:(1:D)<=‖4*(k:J)-1‖:=by
   have vR:(1:D)<=(k:D):=(by exact_mod_cast hk);have v2:4*(k:J)-1=((4*(k:D)-1:D):J):=by push_cast;rfl
   rw [v2,T,Z,Xi (by linarith)];linarith
  have vK:(choose (4*k) (2*k):D)<=(16:D)^k:=by
   calc (choose (4*k) (2*k):D)<=(2:D)^(4*k):=uO _ _
      _=(16:D)^k:=by rw [XJ];norm_num
  calc (choose (4*k) (2*k):D)*(k:D)^9/‖4*(k:J)-1‖
      <=(choose (4*k) (2*k):D)*(k:D)^9/1:=
         X1 (by positivity) XL vu
   _<=(16:D)^k*(k:D)^9:=by rw [div_one];exact ZY vK (by positivity)
 have v8:∀ (u p:J),|u.re| <=3/5-> |p.re| <=3/5-> |u.im| = |p.im| ->∀ j∈Icc 1 (k-1),‖(j:J)^2-u^2‖<=‖((j+2:ℕ):J)^2-p^2‖:=by
  intro u p hu s vO j hj;have vz:(1:D)<=(j:D):=by exact_mod_cast (Zy.mp hj).1
  have vl:(j:J)^2-u^2=((j:J)-u)*((j:J)+u):=(by ring);have vm:((j+2:ℕ):J)^2-p^2=(((j+2:ℕ):J)-p)*(((j+2:ℕ):J)+p):=by ring
  rw [vl,vm,X5,X5]
  have vn:‖(j:J)-u‖<=‖((j+2:ℕ):J)-p‖:=by
   have U:=KB XL (z:=(j:J)-u) (w:=((j+2:ℕ):J)-p)
      (by
        simp only [XF,cast_add,cast_ofNat,sub_re,add_re,natCast_re,re_ofNat];rw [Xj (by linarith [(abs_le.mp hu).2])]
        linarith [(abs_le.mp hu).1,(abs_le.mp s).2])
      (by simp only [XF,sub_im,natCast_im,zero_sub,Xl];linarith)
   simpa using U
  have vo:‖(j:J)+u‖<=‖((j+2:ℕ):J)+p‖:=by
   have U:=KB XL (z:=(j:J)+u) (w:=((j+2:ℕ):J)+p)
      (by
        simp only [XF,cast_add,cast_ofNat,add_re,natCast_re,re_ofNat];rw [Xj (by linarith [(abs_le.mp hu).1])]
        linarith [(abs_le.mp hu).2,(abs_le.mp s).1])
      (by simp only [XF,add_im,natCast_im,XB];linarith)
   simpa using U
  exact ZZ vn vo (ZW _) (ZW _)
 have vg:∀ j∈Icc 1 (k-1),‖(j:J)^2-b^2‖<=4*‖((j+k+1:ℕ):J)^2-f^2‖:=by
  intro j hj;have vz:(1:D)<=(j:D):=by exact_mod_cast (Zy.mp hj).1
  have vS:(1:D)<=(k:D):=(by exact_mod_cast hk);have vl:(j:J)^2-b^2=((j:J)-b)*((j:J)+b):=by ring
  have vm:((j+k+1:ℕ):J)^2-f^2=(((j+k+1:ℕ):J)-f)*(((j+k+1:ℕ):J)+f):=(by ring);rw [vl,vm,X5,X5]
  have vn:‖(j:J)-b‖<=2*‖((j+k+1:ℕ):J)-f‖:=by
   refine KB (by norm_num) ?_ ?_
   ·  simp only [cast_add,cast_one,sub_re,add_re,natCast_re,one_re];rw [abs_le];constructor <;> linarith [(abs_le.mp hs.fF).1,(abs_le.mp hs.fF).2,(abs_le.mp d.1).2]
   ·  simp only [sub_im,natCast_im,zero_sub,Xl];rw [show f.im=b.im/2 from him.2.2.2.2.1,abs_div,Xi (by norm_num:(0:D) < 2)];linarith
  have vo:‖(j:J)+b‖<=2*‖((j+k+1:ℕ):J)+f‖:=by
   refine KB (by norm_num) ?_ ?_
   ·  simp only [cast_add,cast_one,add_re,natCast_re,one_re];rw [abs_le];constructor <;> linarith [(abs_le.mp hs.fF).1,(abs_le.mp hs.fF).2,(abs_le.mp d.1).1]
   ·  simp only [add_im,natCast_im,XB];rw [show f.im=b.im/2 from him.2.2.2.2.1,abs_div,Xi (by norm_num:(0:D) < 2)];linarith
  calc ‖(j:J)-b‖*‖(j:J)+b‖
      <=(2*‖((j+k+1:ℕ):J)-f‖)*(2*‖((j+k+1:ℕ):J)+f‖):=
         ZZ vn vo (ZW _) (by positivity)
   _=4*(‖((j+k+1:ℕ):J)-f‖*‖((j+k+1:ℕ):J)+f‖):=by ring
 have v4:∀ (r:D),|r| <=1/30->∀ j∈Icc 1 (k-1),‖(j:J)^2-(r:J)^2‖<=(j:D)^2:=by
  intro r hr j hj;have vz:(1:D)<=(j:D):=by exact_mod_cast (Zy.mp hj).1
  have v2:(j:J)^2-(r:J)^2=(((j:D)^2-r^2:D):J):=by push_cast;rfl
  rw [v2,T,Z];have hr2:r^2<=(1/30:D)^2:=by rw [← sq_abs r];exact X0 (Xh _) hr 2
  rw [Xj (by nlinarith)];nlinarith [Xn r]
 have v5:∀ (p:J),|p.re| <=3/5->∀ j∈Icc 1 (k-1),((j+k:D)^2)<=‖((j+k+1:ℕ):J)^2-p^2‖:=by
  intro p s j _;have hf:((j+k+1:ℕ):J)^2-p^2=(((j+k+1:ℕ):J)-p)*(((j+k+1:ℕ):J)+p):=by ring
  rw [hf,X5];have U:(j+k:D)<=‖((j+k+1:ℕ):J)-p‖:=by refine ZQ ?_ (Z2 _);simp only [cast_add,cast_one,sub_re,add_re,natCast_re,one_re];linarith [(abs_le.mp s).2]
  have h2:(j+k:D)<=‖((j+k+1:ℕ):J)+p‖:=by refine ZQ ?_ (Z2 _);simp only [cast_add,cast_one,add_re,natCast_re,one_re];linarith [(abs_le.mp s).1]
  have vB:(0:D)<=(j:D)+(k:D):=(by positivity);nlinarith [ZZ U h2 vB (ZW _)]
 have v:∀ (p:J),|p.re| <=3/5->(1/4:D)<=‖((1:ℕ):J)^2-p^2‖*‖((2:ℕ):J)^2-p^2‖:=by
  intro p s
  have U:(4/25:D)<=‖((1:ℕ):J)^2-p^2‖:=by
   rw [show ((1:ℕ):J)^2-p^2=(1-p)*(1+p) by simp;ring,X5]
   have ha:(2/5:D)<=‖1-p‖:=ZQ (by simp;linarith [(abs_le.mp s).2]) (Z2 _)
   have hb:(2/5:D)<=‖1+p‖:=ZQ (by simp;linarith [(abs_le.mp s).1]) (Z2 _)
   nlinarith [ZZ ha hb (by norm_num) (ZW _)]
  have h2:(49/25:D)<=‖((2:ℕ):J)^2-p^2‖:=by
   rw [show ((2:ℕ):J)^2-p^2=(2-p)*(2+p) by push_cast;ring,X5]
   have ha:(7/5:D)<=‖2-p‖:=ZQ (by simp;linarith [(abs_le.mp s).2]) (Z2 _)
   have hb:(7/5:D)<=‖2+p‖:=ZQ (by simp;linarith [(abs_le.mp s).1]) (Z2 _)
   nlinarith [ZZ ha hb (by norm_num) (ZW _)]
  nlinarith [ZZ U h2 (by norm_num) (ZW _)]
 rw [X7,X5];simp only [prod_mul_distrib,X5,norm_prod];let g:J->D:=fun u=>∏ j∈Icc 1 (k-1),‖(j:J)^2-u^2‖;let i:J->D:=fun p=>∏ j∈Icc 1 (k-1),‖((j+2:ℕ):J)^2-p^2‖;let a:J->D:=fun p=>∏ j∈Icc 1 (k-1),‖((j+k+1:ℕ):J)^2-p^2‖;let t:J->D:=fun p=>‖((1:ℕ):J)^2-p^2‖*‖((2:ℕ):J)^2-p^2‖;rw [KT k hk (fun m=>‖(m:J)^2-f^2‖),KT k hk (fun m=>‖(m:J)^2-F^2‖),KT k hk (fun m=>‖(m:J)^2-G^2‖),KT k hk (fun m=>‖(m:J)^2-M^2‖)]
 have v6:∀ (p:J),|p.re| <=3/5->∀ (m:ℕ),1<=m->(0:D) < ‖(m:J)^2-p^2‖:=fun p s m hm=>by
  have vT:(1:D)<=(m:D):=(by exact_mod_cast hm);have U:((m:J)-p).re>=2/5:=by simp only [sub_re,natCast_re];linarith [(abs_le.mp s).2]
  have h2:((m:J)+p).re>=2/5:=by simp only [add_re,natCast_re];linarith [(abs_le.mp s).1]
  exact norm_pos_iff.mpr (by rw [show (m:J)^2-p^2=((m:J)-p)*((m:J)+p) by ring];exact Xp (fun h=>by rw [h,zero_re] at U;linarith) (fun h=>by rw [h,zero_re] at h2;linarith))
 have e:∀ u:J,0<=g u:=fun _=>Xu fun _ _=>ZW _;have q:∀ (p:J),|p.re| <=3/5->0 < i p:=fun p s=>Finset.prod_pos fun j _=>v6 p s (j+2) (by omega);have n:∀ (p:J),|p.re| <=3/5->0 < a p:=fun p s=>Finset.prod_pos fun j _=>v6 p s (j+k+1) (by omega)
 have Q:∀ (u p:J),|u.re| <=3/5-> |p.re| <=3/5-> |u.im| = |p.im| ->g u<=i p:=
  fun u p hu s vJ=>Xt (fun _ _=>ZW _) (v8 u p hu s vJ)
 have vq:g b<=(4:D)^k*a f:=by
  calc g b<=∏ j∈Icc 1 (k-1),(4*‖((j+k+1:ℕ):J)^2-f^2‖):=
         Xt (fun _ _=>ZW _) vg
   _=(4:D)^(k-1)*a f:=by rw [prod_mul_distrib,prod_const];simp [a]
   _<=(4:D)^k*a f:=ZY (X4 (by norm_num) (Nat.sub_le k 1)) (Xu fun _ _=>ZW _)
 have x:∀ (r:D),|r| <=1/30->g r<=(factorial (k-1):D)^2:=fun r hr=>
  (Xt (fun _ _=>ZW _) (v4 r hr)).trans_eq (by exact_mod_cast zD (k-1))
 have y:∀ (p:J),|p.re| <=3/5->((factorial (2*k-1):D)/(factorial k:D))^2<=a p:=fun p s=>by
  rw [← Rc k hk];exact Xt (fun _ _=>by positivity) (v5 p s)
 have v3:(factorial (k-1):D)^2/((factorial (2*k-1):D)/(factorial k:D))^2=4/(choose (2*k) k:D)^2:=by
  have vr:(choose (2*k) k:D)*(factorial (k-1):D)*(factorial k:D)=2*(factorial (2*k-1):D):=by
   have U:=Nat.choose_mul_factorial_mul_factorial (by omega:k<=2*k);rw [show 2*k-k=k by omega] at U;have vL:factorial k=k*factorial (k-1):=by cases k with | zero=>omega | succ m=>exact Nat.factorial_succ m
   have vD:factorial (2*k)=2*k*factorial (2*k-1):=by
      have:2*k=(2*k-1)+1:=by omega
      conv_lhs=>rw [this,Nat.factorial_succ]
      rw [← this]
   have vE:k*(choose (2*k) k*factorial (k-1)*factorial k)=k*(2*factorial (2*k-1)):=by
      calc _=choose (2*k) k*(k*factorial (k-1))*factorial k:=by ring
       _=choose (2*k) k*factorial k*factorial k:=by rw [← vL]
       _=factorial (2*k):=U
       _=_:=by rw [vD];ring
   exact_mod_cast Nat.eq_of_mul_eq_mul_left (by omega:0 < k) vE
  field_simp [ZL (factorial_ne_zero k),ZL (factorial_ne_zero (2*k-1)),ZL (Nat.ne_of_gt (Nat.choose_pos (by omega:k<=2*k)))];linear_combination ((choose (2*k) k:D)*(factorial (k-1):D)*(factorial k:D)+2*(factorial (2*k-1):D))*vr
 set R:=t f*t F*t G*t M;set l:=i f*i F*i G*i M;have v9:(1/256:D)<=R:=by have vM:=ZZ (v f d.1) (v F d.2.1) (by norm_num) (by positivity);have vN:=ZZ (v G d.2.2.1) (v M d.2.2.2) (by norm_num) (by positivity);exact le_of_eq_of_le (by norm_num) ((ZZ vM vN (by norm_num) (by positivity)).trans_eq (by dsimp only [R,t];ring))
 have N:0 < l:=mul_pos (mul_pos (mul_pos (q f d.1) (q F d.2.1)) (q G d.2.2.1)) (q M d.2.2.2);have A:=n f d.1;have Y:=n F d.2.1;have va:=n G d.2.2.1;have vF:=n M d.2.2.2;have vb:(t f*i f*a f)*(t F*i F*a F)*(t G*i G*a G)*(t M*i M*a M)=R*l*(a f*a F*a G*a M):=by dsimp only [R,l];ring
 change ‖(choose (4*k) (2*k):J)*(k:J)^9/(4*(k:J)-1)‖*(g b*g r2*g r3*g r4*g u1*g u2*g u3*g u4) / ((t f*i f*a f)*(t F*i F*a F)*(t G*i G*a G)*(t M*i M*a M))<=_;rw [vb]
 have vh:g b*g r2*g r3*g r4*g u1*g u2*g u3*g u4<=((4:D)^k*a f)*((factorial (k-1):D)^2)^3*l:=by
  have vv:=ZZ (Q u1 f W.1 d.1 (by rw [him.1,him.2.2.2.2.1]))
   (Q u2 F W.2.1 d.2.1 (by rw [him.2.1,him.2.2.2.2.2.1])) (e _) (by positivity)
  have vw:=ZZ (Q u3 G W.2.2.1 d.2.2.1 (by rw [him.2.2.1,him.2.2.2.2.2.2.1]))
   (Q u4 M W.2.2.2 d.2.2.2 (by rw [him.2.2.2.1,him.2.2.2.2.2.2.2,Xl])) (e _) (by positivity)
  have vs:g u1*g u2*g u3*g u4<=l:=by have:=ZZ vv vw (Xm (e _) (e _)) (by positivity);dsimp only [l];linarith
  have vx:=ZZ (ZZ (x r2 hs.hr2) (x r3 hs.hr3) (e _) (by positivity))
   (x r4 hs.hr4) (e _) (by positivity)
  have vG:=ZZ (ZZ vq vx (by positivity) (by positivity)) vs (by positivity) (by positivity);exact le_of_eq_of_le (by ring) (vG.trans_eq (by ring))
 have vi:(1/256:D)*l*(a f*(((factorial (2*k-1):D)/(factorial k:D))^2)^3)<=R*l*(a f*a F*a G*a M):=by
  have vH:=ZZ (ZZ (y F d.2.1) (y G d.2.2.1) (by positivity) Y.le)
   (y M d.2.2.2) (by positivity) (Xm Y.le va.le)
  have vy:a f*(((factorial (2*k-1):D)/(factorial k:D))^2)^3<=a f*a F*a G*a M:=
   le_of_eq_of_le (by ring) ((ZX vH A.le).trans_eq (by ring))
  exact ZZ (ZY v9 N.le) vy (Xm A.le (by positivity)) (by positivity)
 have v7:(0:D) < (1/256:D)*l*(a f*(((factorial (2*k-1):D)/(factorial k:D))^2)^3):=
  mul_pos (mul_pos (by norm_num) N) (mul_pos A (pow_pos (pow_pos (div_pos (cast_pos.mpr (factorial_pos _)) (cast_pos.mpr (factorial_pos _))) 2) 3))
 have vj:0<=g b*g r2*g r3*g r4*g u1*g u2*g u3*g u4:=
  Xm (Xm (Xm (Xm (Xm (Xm (Xm (e b) (e r2)) (e r3)) (e r4)) (e u1)) (e u2)) (e u3)) (e u4)
 refine ZQ ?_ (Rd hk)
 calc _<=((16:D)^k*(k:D)^9)*(((4:D)^k*a f)*((factorial (k-1):D)^2)^3*l) / ((1/256:D)*l*(a f*(((factorial (2*k-1):D)/(factorial k:D))^2)^3)):=
        X3 (by positivity) (ZZ vA vh vj (by positivity)) v7 vi
  _=((16:D)^k*(k:D)^9)*(256*(4:D)^k*((factorial (k-1):D)^2/((factorial (2*k-1):D)/(factorial k:D))^2)^3):=by rw [XH];field_simp [N.ne',A.ne']
  _=_:=by rw [v3]
lemma S4 (b a d e:J)
  (x:‖a‖<=1) (y:‖d‖<=1) (v7:‖e‖<=1) :
  let R:=1+‖b‖;let f:=b^4-2*q1 a d e*b^2-8*q6 a d e*b+q9 a d e;let A:=3*b^2-q1 a d e;let B:=b^3-b*q1 a d e-2*q6 a d e;let m:=b^2+q1 a d e;let n:=2*A^2+f-16*b*B;let W:=2*m^2-n;let v:=4*B^2-A*f;let r:=f^2
  ‖m‖<=4*R^2∧‖n‖<=204*R^4∧‖W‖<=236*R^4∧‖v‖<=360*R^6∧‖r‖<=1296*R^8:=by
 set R:D:=1+‖b‖;have k:1<=R:=by dsimp only [R];linarith [ZW b]
 have l:‖b‖<=R:=by dsimp only [R];linarith
 have g:∀ {i j:ℕ},i<=j->R^i<=R^j:=fun U=>X4 k U;have Y:‖a‖^2<=1:=by nlinarith [ZW a]
 have v0:‖d‖^2<=1:=by nlinarith [ZW d]
 have v1:‖e‖^2<=1:=by nlinarith [ZW e]
 have v8:‖q1 a d e‖<=3:=by unfold q1;have:=X8 (a^2+d^2) (e^2);have:=X8 (a^2) (d^2);simp only [X6] at*;linarith
 have v9:‖KX a d e‖<=3:=by
  unfold KX;have:=X8 (a^2*d^2+a^2*e^2) (d^2*e^2)
  have:=X8 (a^2*d^2) (a^2*e^2);simp only [X5,X6] at*
  nlinarith [Xn ‖a‖,Xn ‖d‖,Xn ‖e‖]
 have hv:‖q9 a d e‖<=21:=by
  unfold q9;have:=X9 ((q1 a d e)^2) (4*KX a d e)
  rw [X6,X5,XQ] at this;nlinarith [ZW (q1 a d e)]
 have va:‖q6 a d e‖<=1:=by unfold q6;rw [X5,X5];nlinarith [ZW a,ZW d,ZW e,ZZ x y (ZW d) XM]
 dsimp only;set f:=b^4-2*q1 a d e*b^2-8*q6 a d e*b+q9 a d e;set A:=3*b^2-q1 a d e;set B:=b^3-b*q1 a d e-2*q6 a d e;set m:=b^2+q1 a d e;set n:=2*A^2+f-16*b*B;set W:=2*m^2-n;set v:=4*B^2-A*f;set r:=f^2;have vb:‖b‖^2<=R^2:=X0 (ZW _) l 2;have vc:‖b‖^3<=R^3:=X0 (ZW _) l 3;have vd:‖b‖^4<=R^4:=X0 (ZW _) l 4;have v2:1<=R^2:=Xe k;have v3:1<=R^3:=Xe k;have v4:1<=R^4:=Xe k;have s:‖f‖<=36*R^4:=by dsimp only [f];have p:=X8 (b^4-2*q1 a d e*b^2-8*q6 a d e*b) (q9 a d e);have q:=X9 (b^4-2*q1 a d e*b^2) (8*q6 a d e*b);have h3:=X9 (b^4) (2*q1 a d e*b^2);simp only [X5,X6,XP,XR] at p q h3;nlinarith [ZW b,ZW (q1 a d e),ZW (q6 a d e),g (i:=2) (j:=4) (by omega),show R<=R^4 by simpa using g (i:=1) (j:=4) (by omega)]
 have F:‖A‖<=6*R^2:=by have h:=X9 (3*b^2) (q1 a d e);rw [X5,X6,show ‖(3:J)‖=3 by norm_num] at h;linarith
 have G:‖B‖<=6*R^3:=by have p:=X9 (b^3-b*q1 a d e) (2*q6 a d e);have q:=X9 (b^3) (b*q1 a d e);simp only [X5,X6,XP] at p q;nlinarith [ZW b,show R<=R^3 by simpa using g (i:=1) (j:=3) (by omega)]
 have t:‖m‖<=4*R^2:=by have h:=X8 (b^2) (q1 a d e);rw [X6] at h;linarith
 have M:‖n‖<=204*R^4:=by have p:=X9 (2*A^2+f) (16*b*B);have q:=X8 (2*A^2) f;simp only [X5,X6,XP,XS] at p q;linarith [X0 (ZW _) F 2,ZZ l G (ZW _) (by positivity),show (6*R^2)^2=36*R^4 by ring,show R*(6*R^3)=6*R^4 by ring]
 have hW:‖W‖<=236*R^4:=by have h:=X9 (2*m^2) n;rw [X5,X6,XP] at h;linarith [X0 (ZW _) t 2,show (4*R^2)^2=16*R^4 by ring]
 have N:‖v‖<=360*R^6:=by have h:=X9 (4*B^2) (A*f);simp only [X5,X6,XQ] at h;linarith [X0 (ZW _) G 2,ZZ F s (ZW _) (by positivity),show (6*R^3)^2=36*R^6 by ring,show (6*R^2)*(36*R^4)=216*R^6 by ring]
 have Q:‖r‖<=1296*R^8:=by dsimp only [r];rw [X6];exact (X0 (ZW _) s 2).trans_eq (by ring)
 exact ⟨t,M,hW,N,Q⟩
lemma SM {k:ℕ} (i:1<=k) {m:J} (l:‖m‖<=2*(k:D))
  (a d e a1 f:J) :
  ‖a*m^4+d*m^3+e*m^2+a1*m+f‖<=(16*‖a‖+8*‖d‖+4*‖e‖+2*‖a1‖+‖f‖)*(k:D)^4:=by
 have h:(1:D)<=(k:D):=by exact_mod_cast i
 have p:=X8 (a*m^4+d*m^3+e*m^2+a1*m) f;have q:=X8 (a*m^4+d*m^3+e*m^2) (a1*m);have r:=X8 (a*m^4+d*m^3) (e*m^2);have s:=X8 (a*m^4) (d*m^3);simp only [X5,X6] at p q r s
 have g:∀ j:ℕ,j<=4->‖m‖^j<=2^j*(k:D)^4:=fun j A=>
  ((X0 (ZW _) l j).trans_eq (by rw [XG])).trans
   (ZX (X4 h A) (by positivity))
 have t:=ZX (g 4 (by omega)) (ZW a);have v:=ZX (g 3 (by omega)) (ZW d);have x:=ZX (g 2 (by omega)) (ZW e);have y:=ZX (by simpa using g 1 (by omega)) (ZW a1);have F:=ZX (Xe h (n:=4)) (ZW f);norm_num at t v x y;linarith
lemma SN {k:ℕ} (g:1<=k) {m:J} (h:‖m‖<=2*(k:D))
  (a a1 d:J) :
  ‖a*m^2+a1*m+d‖<=(4*‖a‖+2*‖a1‖+‖d‖)*(k:D)^2:=by
 have e:(1:D)<=(k:D):=by exact_mod_cast g
 have i:=X8 (a*m^2+a1*m) d;have j:=X8 (a*m^2) (a1*m);simp only [X5,X6] at i j;have f:‖m‖^2<=4*(k:D)^2:=by nlinarith [ZW m]
 have l:=ZX f (ZW a);have p:=ZX (h.trans (ZX (by simpa using X4 e (show 1<=2 by omega)) (by norm_num))) (ZW a1);have q:=ZX (Xe e (n:=2)) (ZW d);linarith
lemma SP {k:ℕ} (e:1<=k) {m:J} (f:‖m‖<=2*(k:D))
  (a1 a:J) :
  ‖a1*m+a‖<=(2*‖a1‖+‖a‖)*(k:D):=by
 have d:(1:D)<=(k:D):=by exact_mod_cast e
 have g:=X8 (a1*m) a;rw [X5] at g;have h:=ZX f (ZW a1);have i:=ZX d (ZW a);linarith
set_option maxHeartbeats 400000 in
lemma KY (k:ℕ) (hk:1<=k) (b r s t:J)
  (v3:‖r‖<=1) (v4:‖s‖<=1) (v5:‖t‖<=1)
  (m:J) (hm:‖m‖<=2*(k:D)) :
  ‖y6 m b (q1 r s t) (q9 r s t) (q6 r s t)‖<=(10:D)^15*(k:D)^13*(1+‖b‖)^12:=by
 set R:D:=1+‖b‖;have vE:1<=R:=by dsimp only [R];linarith [ZW b]
 have vF:(1:D)<=(k:D):=by exact_mod_cast hk
 have hd:‖m+1‖<=3*(k:D):=by
  calc ‖m+1‖<=‖m‖+‖(1:J)‖:=X8 _ _
   _<=2*(k:D)+1:=by simp;linarith
   _<=3*(k:D):=by linarith
 have vl:∀ {i j:ℕ},i<=j->R^i<=R^j:=fun vh=>X4 vE vh;have vm:∀ {i j:ℕ},i<=j->(k:D)^i<=(k:D)^j:=fun vh=>X4 vF vh;have v7:∀ n:ℕ,‖m+1‖^n<=(3*(k:D))^n:=fun n=>X0 (ZW _) hd n;obtain ⟨y,v0,hW,vi,vj⟩:=S4 b r s t v3 v4 v5;set c0:=b^4-2*q1 r s t*b^2-8*q6 r s t*b+q9 r s t;set A:=3*b^2-q1 r s t;set B:=b^3-b*q1 r s t-2*q6 r s t;set e1:=b^2+q1 r s t;set E2:=2*A^2+c0-16*b*B;set W:=2*e1^2-E2;set E3:=4*B^2-A*c0;set E4:=c0^2
 have N:∀ a4 a3 G a1 l C,16*‖a4‖+8*‖a3‖+4*‖G‖+2*‖a1‖+‖l‖<=C->‖a4*m^4+a3*m^3+G*m^2+a1*m+l‖<=C*(k:D)^4:=
  fun a4 a3 G a1 l C F=>(SM hk hm a4 a3 G a1 l).trans (ZY F (by positivity))
 have v:∀ G a1 l C,4*‖G‖+2*‖a1‖+‖l‖<=C->‖G*m^2+a1*m+l‖<=C*(k:D)^2:=
  fun G a1 l C F=>(SN hk hm G a1 l).trans (ZY F (by positivity))
 have h:∀ a1 l C,2*‖a1‖+‖l‖<=C->‖a1*m+l‖<=C*(k:D)^1:=
  fun a1 l C F=>by simpa only [pow_one] using (SP hk hm a1 l).trans (ZY F (by positivity))
 unfold y6;dsimp only;set M:=5*(10:D)^13*(k:D)^13*R^12;have f:∀ {B1 B2:J} {g q:D} {i1 i2:ℕ},‖B1‖<=g*R^i1->‖B2‖<=q*R^i2->‖B1*B2‖<=(g*q)*R^(i1+i2):=by intro B1 B2 g q i1 i2 b1 b2;have h1:0<=g:=nonneg_of_mul_nonneg_left ((ZW _).trans b1) (by positivity);rw [X5,XI];exact (ZZ b1 b2 (ZW _) (by positivity)).trans_eq (by ring)
 have v6:∀ (n:ℕ) {B1:J} {g:D} {i1:ℕ},‖B1‖<=g*R^i1->‖B1^n‖<=g^n*R^(i1*n):=by intro n B1 g i1 b1;rw [X6,XJ];exact (X0 (ZW _) b1 n).trans_eq (by rw [XG])
 have d:∀ (a:ℕ) (c:D) {U Y:ℕ} {g q:D} {p B:J},‖p‖<=g*(k:D)^U->‖B‖<=q*R^Y->0<=c->c*3^a*g*q<=5*(10:D)^13->a+U<=13->Y<=12->‖(c:J)*((m+1)^a*p)*B‖<=M:=by
  intro a c U Y g q p B hp hB hc F hi hj;have vU:0<=g:=nonneg_of_mul_nonneg_left ((ZW _).trans hp) (by positivity);have vV:0<=q:=nonneg_of_mul_nonneg_left ((ZW _).trans hB) (by positivity);have vI:‖(c:J)*((m+1)^a*p)*B‖<=(c*3^a*g*q)*(k:D)^(a+U)*R^Y:=by rw [X5,X5,X5,X6,T,Z,Xj hc];have h1:=ZZ (v7 a) hp (ZW _) (by positivity);exact (ZZ (ZX h1 hc) hB (ZW _) (by positivity)).trans_eq (by rw [XG,XI];ring)
  exact vI.trans (ZZ (ZZ F (vm hi) (by positivity) (by positivity)) (vl hj) (by positivity) (by positivity))
 have Q:∀ (c:D) {U Y:ℕ} {g q:D} {p B:J},‖p‖<=g*(k:D)^U->‖B‖<=q*R^Y->0<=c->c*g*q<=5*(10:D)^13->U<=13->Y<=12->‖(c:J)*p*B‖<=M:=by intro c U Y g q p B hp hB hc F hi hj;simpa only [pow_zero,XF] using d 0 c hp hB hc (by simpa using F) (by omega) hj
 have vJ:‖7328*m^4-1232*m^3-8752*m^2-4976*m-688‖<=200000*(k:D)^4:=by rw [show 7328*m^4-1232*m^3-8752*m^2-4976*m-688=7328*m^4+(-1232)*m^3+(-8752)*m^2+(-4976)*m+(-688) by ring];exact N _ _ _ _ _ 200000 (by simp only [Xb];norm_num)
 have v9:=h 2 1 5 (by norm_num);have x:‖e1^2‖<=16*R^4:=by simpa [show (4:D)^2=16 by norm_num] using v6 2 y
 have vu:‖W^2‖<=236^2*R^8:=v6 2 hW
 have vK:‖4*(m+1)^9*(43680*m^4+41264*m^3+17360*m^2+3728*m+336)‖<=M:=by
  simpa only [Zc,XE,mul_assoc] using
   d 9 4 (N _ _ _ _ _ 1200000 (by norm_num)) (show ‖(1:J)‖<=1*R^0 by simp) (by norm_num) (by norm_num) (by omega) (by omega)
 have v3:=d 7 8 (N 29088 38832 23888 6672 720 1000000 (by norm_num)) y (by norm_num) (by norm_num) (by omega) (by omega);have v4:=d 5 2 vJ v0 (by norm_num) (by norm_num) (by omega) (by omega);have v5:=d 3 16 (N 1344 2960 3248 1712 336 70000 (by norm_num)) vi (by norm_num) (by norm_num) (by omega) (by omega)
 have vL:‖(m+1)*(1728*m^4+4304*m^3+4976*m^2+2672*m+528)*E4‖<=M:=by
  simpa only [Zd,XF,pow_one] using
   d 1 1 (N _ _ _ _ _ 100000 (by norm_num)) vj (by norm_num) (by norm_num) (by omega) (by omega)
 have vv:=d 7 16 (v 4792 3348 604 30000 (by norm_num)) x (by norm_num) (by norm_num) (by omega) (by omega);have vw:=d 6 256 (h 94 31 300 (by norm_num)) (f y x) (by norm_num) (by norm_num) (by omega) (by omega);have vx:=d 5 32 (v 136 364 100 2000 (by norm_num)) (f y v0) (by norm_num) (by norm_num) (by omega) (by omega)
 have vM:‖(64*51:J)*((m+1)^4*(2*m+1))*(e1^2*e1^2)‖<=M:=by
  simpa only [Z8,Zc] using
   d 4 (64*51) v9 (f x x) (by norm_num) (by norm_num) (by omega) (by omega)
 have va:=d 4 64 (h 58 37 200 (by norm_num)) (f x v0) (by norm_num) (by norm_num) (by omega) (by omega);have vb:=d 3 128 (v 48 44 12 300 (by norm_num)) (f y vi) (by norm_num) (by norm_num) (by omega) (by omega);have vc:=d 4 16 (h 14 23 60 (by norm_num)) (f v0 v0) (by norm_num) (by norm_num) (by omega) (by omega);have vd:=d 2 160 v9 (f y vu) (by norm_num) (by norm_num) (by omega) (by omega);have ve:=d 2 128 (h 4 1 10 (by norm_num)) (f hW vi) (by norm_num) (by norm_num) (by omega) (by omega)
 have vA:‖8*((m+1)*(80*m^2+92*m+28))*(e1*E4)‖<=M:=by
  simpa only [Zc,pow_one] using
   d 1 8 (v 80 92 28 600 (by norm_num)) (f y vj) (by norm_num) (by norm_num) (by omega) (by omega)
 have vf:=Q 8 v9 (f hW vu) (by norm_num) (by norm_num) (by omega) (by omega);have vg:=Q 8 (h 4 3 12 (by norm_num)) (f hW vj) (by norm_num) (by norm_num) (by omega) (by omega);simp only [Zc] at v3 v4 v5 vv vw vx va vb vc vd ve vf vg
 have e:∀ {a b:J} {M1 M2:D},‖a‖<=M1->‖b‖<=M2->‖a+b‖<=M1+M2∧‖a-b‖<=M1+M2:=
  fun ha hb=>⟨(X8 _ _).trans (ZT ha hb),(X9 _ _).trans (ZT ha hb)⟩
 have vN:=(e (e (e (e (e (e (e (e (e (e (e (e (e (e (e (e vK v3).2 v4).1 v5).2 vL).1 vv).1 vw).2 vx).1 vM).1 va).2 vb).1 vc).1 vd).2 ve).2 vA).2 vf).1 vg).2;dsimp only [M] at vN;have vQ:0<=(k:D)^13*R^12:=by positivity
 linarith [show (10:D)^15*(k:D)^13*R^12 - (5*(10:D)^13*(k:D)^13*R^12*17)=15*(10:D)^13*((k:D)^13*R^12) by ring]
lemma ul (k:ℕ) (t:1<=k) (b a d e:J)
  (m:‖a‖<=1) (n:‖d‖<=1) (p:‖e‖<=1) :
  ‖y3 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(10:D)^19*(k:D)^13*(1+‖b‖)^12:=by
 set f:J->J:=fun z=>y6 z b (q1 a d e) (q9 a d e) (q6 a d e);set c:J:=2*(k:J)-1;have i:Differentiable J f:=fun z=>(zv b _ _ _ z).differentiableAt
 have j:deriv f c=y3 c b (q1 a d e) (q9 a d e) (q6 a d e):=
  (zv b _ _ _ c).deriv
 rw [← j]
 have h:∀ z∈Metric.sphere c 1,‖f z‖<=(10:D)^15*((k+1:ℕ):D)^13*(1+‖b‖)^12:=by
  intro z x
  have l:‖z‖<=2*((k+1:ℕ):D):=by
   have r:‖z-c‖=1:=by simpa [Metric.mem_sphere] using x
   have s:‖c‖<=2*(k:D)+1:=by
    dsimp only [c]
    calc ‖2*(k:J)-1‖<=‖2*(k:J)‖+‖(1:J)‖:=X9 _ _
     _=2*(k:D)+1:=by rw [X5,XP,o,Xc]
   calc ‖z‖<=‖z-c‖+‖c‖:=by simpa using X8 (z-c) c
    _<=1+(2*(k:D)+1):=by linarith
    _=2*((k+1:ℕ):D):=by push_cast;ring
  exact KY (k+1) (by omega) b a d e m n p z l
 have g:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le XL
  i.diffContOnCl h
 rw [div_one] at g
 have y:((k+1:ℕ):D)^13<=8192*(k:D)^13:=by
  have A:(1:D)<=(k:D):=(by exact_mod_cast t);have q:((k+1:ℕ):D)<=2*(k:D):=by push_cast;linarith
  calc ((k+1:ℕ):D)^13<=(2*(k:D))^13:=X0 (by positivity) q 13
   _=8192*(k:D)^13:=by ring
 calc ‖deriv f c‖<=(10:D)^15*((k+1:ℕ):D)^13*(1+‖b‖)^12:=g
  _<=(10:D)^15*(8192*(k:D)^13)*(1+‖b‖)^12:=by gcongr
  _<=(10:D)^19*(k:D)^13*(1+‖b‖)^12:=by have v:0<=(k:D)^13*(1+‖b‖)^12:=(by positivity);nlinarith [show (10:D)^15*(8192*(k:D)^13)*(1+‖b‖)^12=(8192*(10:D)^15)*((k:D)^13*(1+‖b‖)^12) by ring,show (10:D)^19*(k:D)^13*(1+‖b‖)^12=((10:D)^19)*((k:D)^13*(1+‖b‖)^12) by ring]
lemma yh (k:ℕ) (d:1<=k):‖2*(k:J)-1‖<=2*(k:D):=by
 have e:(1:D)<=(k:D):=by exact_mod_cast d
 have a:2*(k:J)-1=((2*(k:D)-1:D):J):=by push_cast;rfl
 rw [a,T,Z,Xi (by linarith)];linarith
theorem zg {k:ℕ} (i:1<=k) {b:J} {a d e:D}
  (g:f5 b a d e) :
  ‖M1 k b a d e‖<=(10:D)^17*(k:D)^19*(1/64:D)^k*(1+‖b‖)^12:=by
 have hr2:‖(a:J)‖<=1:=by rw [T,Z];linarith [g.hr2]
 have hr3:‖(d:J)‖<=1:=by rw [T,Z];linarith [g.hr3]
 have hr4:‖(e:J)‖<=1:=by rw [T,Z];linarith [g.hr4]
 have h:=yX i g;have m:=KY k i b (a:J) (d:J) (e:J) hr2 hr3 hr4 (2*(k:J)-1) (yh k i);unfold M1;rw [X7,X5,X5,X6,o,XU];have f:(0:D) < (k:D):=cast_pos.mpr (by omega);have j:=ZZ h m (ZW _) (by positivity)
 calc ‖qh k b a d e‖*‖y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖ / (262144*(k:D)^9)
   <=(12000000*(k:D)^15*(1/64:D)^k)*((10:D)^15*(k:D)^13*(1+‖b‖)^12) / (262144*(k:D)^9):=
        X2 j (by positivity)
  _=(12000000*(10:D)^15/262144)*((k:D)^19*(1/64:D)^k*(1+‖b‖)^12):=by field_simp [ne_of_gt f]
  _<=(10:D)^17*(k:D)^19*(1/64:D)^k*(1+‖b‖)^12:=by
        have l:0<=(k:D)^19*(1/64:D)^k*(1+‖b‖)^12:=(by positivity);have n:(12000000*(10:D)^15/262144:D)<=(10:D)^17:=by norm_num
        nlinarith [ZY n l]
def qy:D:=25/2*∑' n:ℕ,(1:D)/((n:D)+1)^3
lemma yG:0<=qy:=by unfold qy;exact Xm (by norm_num) (Xw fun _=>by positivity)
lemma Mt (n:ℕ):‖yj n 1‖<=(n:D):=by
 unfold yj
 calc ‖∑ j∈Icc 1 n,(1:J)/(j:J)^1‖
   <=∑ j∈Icc 1 n,‖(1:J)/(j:J)^1‖:=norm_sum_le _ _
  _<=∑ _j∈Icc 1 n,(1:D):=by
        refine Finset.sum_le_sum fun j d=>?_
        have a:(1:D)<=(j:D):=(by exact_mod_cast (Zy.mp d).1);rw [pow_one,X7,Xc,o];exact div_le_one_of_le₀ a (by linarith)
  _=(n:D):=by simp
lemma RQ (k:ℕ):‖KC k‖<=40*(k:D):=by unfold KC;have a:=X9 (5*yj (2*k) 1-4*yj k 1) (yj (4*k) 1);have d:=X9 (5*yj (2*k) 1) (4*yj k 1);simp only [X5,XY,XQ] at a d;have e:=Mt (2*k);have hb:=Mt k;have f:=Mt (4*k);push_cast at e f;linarith
lemma f5.fK {b:J} {r2 r3 r4:D} (d:f5 b r2 r3 r4) :‖b‖<=1+‖b‖∧‖(r2:J)‖<=1+‖b‖∧‖(r3:J)‖<=1+‖b‖∧‖(r4:J)‖<=1+‖b‖∧‖qY b r2 r3 r4‖<=1+‖b‖∧‖qZ b r2 r3 r4‖<=1+‖b‖∧‖y0 b r2 r3 r4‖<=1+‖b‖∧‖y1 b r2 r3 r4‖<=1+‖b‖∧‖qF b r2 r3 r4‖<=1+‖b‖∧‖qG b r2 r3 r4‖<=1+‖b‖∧‖qH b r2 r3 r4‖<=1+‖b‖∧‖ql b r2 r3 r4‖<=1+‖b‖:=by
 have hr2:‖(r2:J)‖<=1/30:=by rw [T,Z];exact d.hr2
 have hr3:‖(r3:J)‖<=1/30:=by rw [T,Z];exact d.hr3
 have hr4:‖(r4:J)‖<=1/30:=by rw [T,Z];exact d.hr4
 have a:∀ (e f g h:D),|e| =1-> |f| =1-> |g| =1-> |h| =1->‖((e:J)*b+(f:J)*(r2:J)+(g:J)*(r3:J)+(h:J)*(r4:J))/2‖<=1+‖b‖:=by intro e f g h i j k l;rw [X7,XP];have m:=X8 ((e:J)*b+(f:J)*(r2:J)+(g:J)*(r3:J)) ((h:J)*(r4:J));have n:=X8 ((e:J)*b+(f:J)*(r2:J)) ((g:J)*(r3:J));have p:=X8 ((e:J)*b) ((f:J)*(r2:J));simp only [X5,T,Z,i,j,k,l,XF] at m n p;linarith [ZW b,d.hr2,d.hr3,d.hr4]
 refine ⟨by linarith,by linarith [ZW b],by linarith [ZW b],by linarith [ZW b],?_,?_,?_,?_,?_,?_,?_,?_⟩
 · simpa [qY] using a 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 · convert a 1 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qZ];push_cast;ring
 · convert a 1 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [y0];push_cast;ring
 · convert a 1 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [y1];push_cast;ring
 · convert a 1 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qF];push_cast;ring
 · convert a 1 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qG];push_cast;ring
 · convert a 1 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qH];push_cast;ring
 · convert a (-1) 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [ql];push_cast;ring
lemma ue {k:ℕ} (hk:2<=k) {b:J} {t v F:D}
  (G:f5 b t v F) :
  ‖qm k b t v F‖<=(180+16*qy)*(k:D)*(1+‖b‖)^2:=by
 set R:D:=1+‖b‖;have vt:1<=R:=by dsimp only [R];linarith [ZW b]
 have va:1<=R^2:=by nlinarith
 have vu:(2:D)<=(k:D):=by exact_mod_cast hk
 have f:=G.fK;have h:=G.fG;have i:=G.fH;have e:∀ u:J,|u.re| <=11/10->‖u‖<=R->‖q0 (k:D) u‖<=qy*R^2:=by intro u v9 v2;have U:=norm_PsiShift_le_of_re (a:=(k:D)) (u:=u) (by linarith) (by linarith);change ‖q0 (k:D) u‖<=qy*‖u‖^2 at U;exact ZQ U (ZX (X0 (ZW _) v2 2) yG)
 have g:∀ u:J,|u.re| <=3/5->‖u‖<=R->‖q0 ((2*k+1:ℕ):D) u‖<=qy*R^2:=by
  intro u v9 v2;have ha:(1:D)<=((2*k+1:ℕ):D):=by push_cast;linarith
  have U:=norm_PsiShift_le_of_re (a:=((2*k+1:ℕ):D)) (u:=u) ha (by push_cast;linarith)
  change ‖q0 ((2*k+1:ℕ):D) u‖<=qy*‖u‖^2 at U;exact ZQ U (ZX (X0 (ZW _) v2 2) yG)
 have W:=e b G.fF f.1;have M:=e (t:J) (by simp;linarith [G.hr2]) f.2.1
 have N:=e (v:J) (by simp;linarith [G.hr3]) f.2.2.1
 have Q:=e (F:J) (by simp;linarith [G.hr4]) f.2.2.2.1
 have j:=e _ (by linarith [h.1]) f.2.2.2.2.1;have l:=e _ (by linarith [h.2.1]) f.2.2.2.2.2.1;have m:=e _ (by linarith [h.2.2.1]) f.2.2.2.2.2.2.1;have n:=e _ (by linarith [h.2.2.2]) f.2.2.2.2.2.2.2.1;have p:=g _ i.1 f.2.2.2.2.2.2.2.2.1;have q:=g _ i.2.1 f.2.2.2.2.2.2.2.2.2.1;have r:=g _ i.2.2.1 f.2.2.2.2.2.2.2.2.2.2.1;have s:=g _ i.2.2.2 f.2.2.2.2.2.2.2.2.2.2.2;have v5:‖-4*KC k‖<=160*(k:D):=by rw [X5,Xb,XQ];linarith [RQ k]
 have Y:‖(4:J)/(4*(k:J)-1)‖<=4:=by
  rw [X7,XQ]
  have vo:(1:D)<=‖4*(k:J)-1‖:=by
   have v3:4*(k:J)-1=((4*(k:D)-1:D):J):=by push_cast;rfl
   rw [v3,T,Z,Xi (by linarith)];linarith
  exact Xg (by linarith) (by norm_num) (by linarith)
 have v0:‖(16:J)/(k:J)‖<=16:=by rw [X7,XS,o];exact Xg (by linarith) (by norm_num) (by linarith)
 have d:∀ (x y:J) (A B:D),‖x‖<=A->‖y‖<=B->‖x+y‖<=A+B∧‖x-y‖<=A+B:=
  fun x y A B hx hy=>⟨ZQ (X8 x y) (ZT hx hy),ZQ (X9 x y) (ZT hx hy)⟩
 unfold qm;have s1:=(d _ _ _ _ v5 Y).2;have s2:=(d _ _ _ _ s1 v0).2;have s3:=(d _ _ _ _ s2 W).2;have s4:=(d _ _ _ _ s3 M).2;have s5:=(d _ _ _ _ s4 N).2;have s6:=(d _ _ _ _ s5 Q).2;have s7:=(d _ _ _ _ s6 j).2;have s8:=(d _ _ _ _ s7 l).2;have s9:=(d _ _ _ _ s8 m).2;have v6:=(d _ _ _ _ s9 n).2;have v7:=(d _ _ _ _ p q).1;have v1:=(d _ _ _ _ v7 r).1;have v4:=(d _ _ _ _ v1 s).1;have v8:‖(2:J)*(q0 ((2*k+1:ℕ):D) (qF b t v F)+q0 ((2*k+1:ℕ):D) (qG b t v F)+q0 ((2*k+1:ℕ):D) (qH b t v F)+q0 ((2*k+1:ℕ):D) (ql b t v F))‖<=8*(qy*R^2):=by rw [X5,XP];linarith
 have vp:=(d _ _ _ _ v6 v8).1
 clear e g W M N Q j l m n p q r s
  v5 Y v0 s1 s2 s3 s4 s5 s6 s7 s8 s9 v6 v7 v1 v4 v8 d f h i
 have vq:160*(k:D)<=160*(k:D)*R^2:=by
  have:=ZX va (show 0<=160*(k:D) by positivity)
  linarith
 have vv:(20:D)<=20*(k:D)*R^2:=by have vr:(1:D)<=(k:D)*R^2:=(by nlinarith);linarith
 have vs:16*(qy*R^2)<=16*qy*(k:D)*R^2:=by
  have:=ZX (show (1:D)<=(k:D) by linarith)
   (Xm (Xm (by norm_num:(0:D)<=16) yG) (by positivity:(0:D)<=R^2))
  linarith
 linarith
def Kl:D:=(10:D)^17*(180+16*qy)+(10:D)^21
lemma MD:0<=Kl:=by unfold Kl;have:=yG;positivity
theorem KP {k:ℕ} (t:2<=k) {b:J} {a d e:D}
  (g:f5 b a d e) :
  ‖qd k b a d e‖<=Kl*(k:D)^20*(1/64:D)^k*(1+‖b‖)^14:=by
 have f:1<=k:=by omega
 have hr2:‖(a:J)‖<=1:=by rw [T,Z];linarith [g.hr2]
 have hr3:‖(d:J)‖<=1:=by rw [T,Z];linarith [g.hr3]
 have hr4:‖(e:J)‖<=1:=by rw [T,Z];linarith [g.hr4]
 have j:=yX f g;have n:=KY k f b (a:J) (d:J) (e:J) hr2 hr3 hr4 (2*(k:J)-1) (yh k f);have s:=ul k f b (a:J) (d:J) (e:J) hr2 hr3 hr4;have v:=ue t g;set R:D:=1+‖b‖;have p:1<=R:=by dsimp only [R];linarith [ZW b]
 have q:(1:D)<=(k:D):=by exact_mod_cast f
 have h:(0:D) < (k:D):=by linarith
 have l:‖qh k b a d e/(262144*(k:J)^9)‖<=50*(k:D)^6*(1/64:D)^k:=by
  rw [X7,X5,X6,o,XU]
  calc ‖qh k b a d e‖/(262144*(k:D)^9)
    <=(12000000*(k:D)^15*(1/64:D)^k)/(262144*(k:D)^9):=
         X2 j (by positivity)
   _=(12000000/262144:D)*((k:D)^6*(1/64:D)^k):=by field_simp [ne_of_gt h]
   _<=50*(k:D)^6*(1/64:D)^k:=by have i:0<=(k:D)^6*(1/64:D)^k:=(by positivity);nlinarith
 have r:‖y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*qm k b a d e+2*y3 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=((10:D)^15*(180+16*qy)+2*(10:D)^19)*(k:D)^14*R^14:=by
  have x:=X8
   (y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*qm k b a d e)
   (2*y3 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e))
  rw [X5,X5,XP] at x
  have F:‖y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖*‖qm k b a d e‖<=((10:D)^15*(180+16*qy))*(k:D)^14*R^14:=by
   have m:=ZZ n v (ZW _) (by positivity)
   calc _<=((10:D)^15*(k:D)^13*R^12)*((180+16*qy)*(k:D)*R^2):=m
    _=((10:D)^15*(180+16*qy))*(k:D)^14*R^14:=by ring
  have G:2*‖y3 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(2*(10:D)^19)*(k:D)^14*R^14:=by
   have M:(k:D)^13*R^12<=(k:D)^14*R^14:=
    ZZ (X4 q (by omega)) (X4 p (by omega))
     (by positivity) (by positivity)
   nlinarith
  linarith
 unfold qd;rw [X5,X5,Xb,XV];have m:=ZZ l r (ZW _) (by positivity);have y:(1/4:D)*(50*(k:D)^6*(1/64:D)^k)*(((10:D)^15*(180+16*qy)+2*(10:D)^19)*(k:D)^14*R^14)=(25/2*((10:D)^15*(180+16*qy)+2*(10:D)^19))*((k:D)^20*(1/64:D)^k*R^14):=by ring
 have A:25/2*((10:D)^15*(180+16*qy)+2*(10:D)^19)<=Kl:=by unfold Kl;have:=yG;linarith
 have i:0<=(k:D)^20*(1/64:D)^k*R^14:=by positivity
 calc (1/4:D)*‖qh k b a d e/(262144*(k:J)^9)‖*‖y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*qm k b a d e+2*y3 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖
   <=(1/4:D)*(50*(k:D)^6*(1/64:D)^k)*(((10:D)^15*(180+16*qy)+2*(10:D)^19)*(k:D)^14*R^14):=by
        have:=ZX m (by norm_num:(0:D)<=1/4)
        linarith
  _=(25/2*((10:D)^15*(180+16*qy)+2*(10:D)^19))*((k:D)^20*(1/64:D)^k*R^14):=y
  _<=Kl*(k:D)^20*(1/64:D)^k*R^14:=by nlinarith [ZY A i]
lemma summable_pow_mul_geom (d:ℕ) {r:D} (f:0<=r) (t:r < 1) :Summable (fun k:ℕ=>(k:D)^d*r^k):=by
 by_cases hr_zero:r=0
 · subst hr_zero
   refine summable_of_ne_finset_zero (s:={0}) fun k h=>?_
   have i:k≠0:=(by simpa using h);simp [zero_pow i]
 · have j:0 < r:=lt_of_le_of_ne f (Ne.symm hr_zero);set q:D:=(r+1)/2;have g:0<=q:=(by dsimp only [q];linarith);have l:q < 1:=by dsimp only [q];linarith
   have m:r/q < 1:=by
    have a:0 < q:=by dsimp only [q];linarith
    rw [div_lt_one a];dsimp only [q];linarith
   have e:Tendsto (fun k:ℕ=>(k:D)^d*(r/q)^k) atTop (𝓝 0):=
    tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg f g) m
   have hev:∀ᶠ (k:ℕ) in atTop,‖(k:D)^d*r^k‖<=q^k:=by
    have p:∀ᶠ (k:ℕ) in atTop,(k:D)^d*(r/q)^k < 1:=e.eventually (Iio_mem_nhds XL)
    refine p.mono fun k h=>?_
    have a:0 < q:=by dsimp only [q];linarith
    rw [Real.norm_of_nonneg (by positivity)];have n:(k:D)^d*r^k=((k:D)^d*(r/q)^k)*q^k:=by rw [XH];field_simp [ne_of_gt a]
    rw [n];exact mul_le_of_le_one_left (by positivity) (ZR h)
   exact Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one g l)
    (Nat.cofinite_eq_atTop ▸ hev)
lemma SQ (b a v d:J) :∃ C:D,0<=C∧∀ z:J,‖qi z b a v d‖<=C*(1+‖z‖)^4:=by
 refine ⟨16*(1+‖b‖)^4+8*‖a‖*(1+‖b‖)^2+16*‖d‖*(1+‖b‖)+‖v‖,
  by positivity,fun z=>?_⟩
 unfold qi;set u:=2*z-b;have f:‖u‖<=2*(1+‖b‖)*(1+‖z‖):=by dsimp only [u];have h:=X9 (2*z) b;rw [X5,XP] at h;nlinarith [ZW z,ZW b]
 have e:1<=1+‖z‖:=by linarith [ZW z]
 have i:=X8 (u^4-2*a*u^2+8*d*u) v;have j:=X8 (u^4-2*a*u^2) (8*d*u);have k:=X9 (u^4) (2*a*u^2);simp only [X5,X6,XP,XR] at i j k
 have m:‖u‖^4<=16*(1+‖b‖)^4*(1+‖z‖)^4:=by
  calc ‖u‖^4<=(2*(1+‖b‖)*(1+‖z‖))^4:=X0 (ZW _) f 4
   _=16*(1+‖b‖)^4*(1+‖z‖)^4:=by ring
 have n:‖u‖^2<=4*(1+‖b‖)^2*(1+‖z‖)^4:=by
  have g:(1+‖z‖)^2<=(1+‖z‖)^4:=X4 e (by omega)
  calc ‖u‖^2<=(2*(1+‖b‖)*(1+‖z‖))^2:=X0 (ZW _) f 2
   _=4*(1+‖b‖)^2*(1+‖z‖)^2:=by ring
   _<=4*(1+‖b‖)^2*(1+‖z‖)^4:=by gcongr
 have p:‖u‖<=2*(1+‖b‖)*(1+‖z‖)^4:=by have g:(1+‖z‖)<=(1+‖z‖)^4:=(by simpa using X4 e (show 1<=4 by omega));nlinarith [ZW b]
 have l:1<=(1+‖z‖)^4:=by simpa using X4 e (show 0<=4 by omega)
 nlinarith [ZW a,ZW d,ZW v]
lemma S5 (b a d:J) :∃ C:D,0<=C∧∀ z:J,‖qK z b a d‖<=C*(1+‖z‖)^3:=by
 refine ⟨64*(1+‖b‖)^3+16*‖a‖*(1+‖b‖)+16*‖d‖,by positivity,fun z=>?_⟩;unfold qK;set u:=2*z-b;have f:‖u‖<=2*(1+‖b‖)*(1+‖z‖):=by dsimp only [u];have h:=X9 (2*z) b;rw [X5,XP] at h;nlinarith [ZW z,ZW b]
 have e:1<=1+‖z‖:=by linarith [ZW z]
 have g:=X8 (8*u^3-8*a*u) (16*d);have i:=X9 (8*u^3) (8*a*u);simp only [X5,X6,XR,XS] at g i
 have k:‖u‖^3<=8*(1+‖b‖)^3*(1+‖z‖)^3:=by
  calc ‖u‖^3<=(2*(1+‖b‖)*(1+‖z‖))^3:=X0 (ZW _) f 3
   _=8*(1+‖b‖)^3*(1+‖z‖)^3:=by ring
 have l:‖u‖<=2*(1+‖b‖)*(1+‖z‖)^3:=by have m:(1+‖z‖)<=(1+‖z‖)^3:=(by simpa using X4 e (show 1<=3 by omega));nlinarith [ZW b]
 have j:1<=(1+‖z‖)^3:=by simpa using X4 e (show 0<=3 by omega)
 rw [show 2*(4*u^3-4*a*u+8*d)=8*u^3-8*a*u+16*d by ring];nlinarith [ZW a,ZW d]
lemma S6 (b a d:J) :∃ C:D,0<=C∧∀ z:J,‖y8 z b a d‖<=C*(1+‖z‖)^3:=by
 refine ⟨64*(1+‖b‖)^3+16*‖a‖*(1+‖b‖)+16*‖d‖,by positivity,fun z=>?_⟩;unfold y8;set u:=2*z-b;have f:‖u‖<=2*(1+‖b‖)*(1+‖z‖):=by dsimp only [u];have h:=X9 (2*z) b;rw [X5,XP] at h;nlinarith [ZW z,ZW b]
 have e:1<=1+‖z‖:=by linarith [ZW z]
 have g:=X9 (8*u^3-8*a*u) (16*d);have i:=X9 (8*u^3) (8*a*u);simp only [X5,X6,XR,XS] at g i
 have k:‖u‖^3<=8*(1+‖b‖)^3*(1+‖z‖)^3:=by
  calc ‖u‖^3<=(2*(1+‖b‖)*(1+‖z‖))^3:=X0 (ZW _) f 3
   _=8*(1+‖b‖)^3*(1+‖z‖)^3:=by ring
 have l:‖u‖<=2*(1+‖b‖)*(1+‖z‖)^3:=by have m:(1+‖z‖)<=(1+‖z‖)^3:=(by simpa using X4 e (show 1<=3 by omega));nlinarith [ZW b]
 have j:1<=(1+‖z‖)^3:=by simpa using X4 e (show 0<=3 by omega)
 rw [show 2*(4*u^3-4*a*u-8*d)=8*u^3-8*a*u-16*d by ring];nlinarith [ZW a,ZW d]
lemma Ro (b g v h:J) :∃ C:D,0<=C∧∀ z:J,‖yF z b g v h‖<=C*(1+‖z‖)^4:=by
 unfold yF;dsimp only;set d:=2+12*b+27*b^2+29*b^3+15*b^4+3*b^5 - g*(1+5*b+6*b^2+2*b^3)-(1+b)*v-2*h;set e:=8*((1+b)^3-(1+b)*g+2*h);set f:=20*(1+b)*g-24*h-24-64*b-60*b^2-20*b^3;set i:=32*(1+b);set j:=-64*(1+b);refine ⟨16*‖d‖+8*‖e‖+4*‖f‖+2*‖i‖+‖j‖,by positivity,fun z=>?_⟩;have a:1<=1+‖z‖:=by linarith [ZW z]
 have k:=X8 (16*d+8*z*e+4*z^2*f+2*z^3*i) (z^4*j);have l:=X8 (16*d+8*z*e+4*z^2*f) (2*z^3*i);have m:=X8 (16*d+8*z*e) (4*z^2*f);have n:=X8 (16*d) (8*z*e);simp only [X5,X6,XS,XR,XQ,XP] at k l m n;have p:‖z‖^4<=(1+‖z‖)^4:=X0 (ZW _) (by linarith) 4
 have q:‖z‖^3<=(1+‖z‖)^4:=
  ZQ (X0 (ZW _) (by linarith) 3) (X4 a (by omega))
 have r:‖z‖^2<=(1+‖z‖)^4:=
  ZQ (X0 (ZW _) (by linarith) 2) (X4 a (by omega))
 have s:‖z‖<=(1+‖z‖)^4:=
  ZQ (show ‖z‖<=1+‖z‖ by linarith) (by simpa using X4 a (show 1<=4 by omega))
 have t:(1:D)<=(1+‖z‖)^4:=by simpa using X4 a (show 0<=4 by omega)
 nlinarith [ZW d,ZW e,ZW f,ZW i,ZW j]
lemma Sj (b g h:J) :∃ C:D,0<=C∧∀ z:J,‖yV z b g h‖<=C*(1+‖z‖)^3:=by
 unfold yV;dsimp only;set a:=8*((1+b)^3-(1+b)*g+2*h);set d:=20*(1+b)*g-24*h-24-64*b-60*b^2-20*b^3;set f:=32*(1+b);set i:=-64*(1+b);refine ⟨8*‖a‖+8*‖d‖+6*‖f‖+4*‖i‖,by positivity,fun z=>?_⟩;have e:1<=1+‖z‖:=by linarith [ZW z]
 have j:=X8 (8*a+8*z*d+6*z^2*f) (4*z^3*i);have k:=X8 (8*a+8*z*d) (6*z^2*f);have l:=X8 (8*a) (8*z*d);simp only [X5,X6,XR,XZ,XQ] at j k l;have m:‖z‖^3<=(1+‖z‖)^3:=X0 (ZW _) (by linarith) 3
 have n:‖z‖^2<=(1+‖z‖)^3:=
  ZQ (X0 (ZW _) (by linarith) 2) (X4 e (by omega))
 have p:‖z‖<=(1+‖z‖)^3:=
  ZQ (show ‖z‖<=1+‖z‖ by linarith) (by simpa using X4 e (show 1<=3 by omega))
 have q:(1:D)<=(1+‖z‖)^3:=by simpa using X4 e (show 0<=3 by omega)
 nlinarith [ZW a,ZW d,ZW f,ZW i]
lemma uf {b:J} {a d e:D} (q:f5 b a d e) :∃ C:D,0<=C∧∀ k:ℕ,4<=k->‖yA (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=C*(k:D)^14:=by
 obtain ⟨f,j,p⟩:=SQ b (q1 a d e) (q9 a d e) (q6 a d e);refine ⟨8*(f*81)^3*2,by positivity,fun k M=>?_⟩;have Q:(4:D)<=(k:D):=by exact_mod_cast M
 have g:=q.fG;have R:(1:D)<=‖(k:J)-1-b‖:=by refine ZQ ?_ (Z2 _);simp only [sub_re,natCast_re,one_re];linarith [(abs_le.mp q.fF).2]
 have U:(1/2:D)<=‖(k:J)-2-b‖:=by refine ZQ ?_ (Z2 _);simp only [sub_re,natCast_re,re_ofNat];linarith [(abs_le.mp q.fF).2]
 have W:(1:D)<=‖qX ((k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖:=by
  rw [yS];simp only [X5,XS]
  have h:∀ u:J,|u.re| <=3/5->(1:D)<=‖(k:J)-1-u‖:=fun u N=>
   ZQ (by simp only [sub_re,natCast_re,one_re];linarith [(abs_le.mp N).2]) (Z2 _)
  have h1:=h _ g.1;have h2:=h _ g.2.1;have h3:=h _ g.2.2.1;have h4:=h _ g.2.2.2;have m:(1:D)<=‖(k:J)-1-qY b a d e‖*‖(k:J)-1-qZ b a d e‖:=by nlinarith
  have Y:(1:D)<=‖(k:J)-1-y0 b a d e‖*‖(k:J)-1-y1 b a d e‖:=(by nlinarith);nlinarith
 have l:(1/2:D)<=‖((k:J)-1-b)*((k:J)-2-b)*qX ((k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖:=by
  rw [X5,X5];have m:(1/2:D)<=‖(k:J)-1-b‖*‖(k:J)-2-b‖:=by nlinarith
  nlinarith
 have n:∀ z:J,‖z‖<=2*(k:D)->(1+‖z‖)^4<=81*(k:D)^4:=by
  intro z hz;have v:1+‖z‖<=3*(k:D):=by linarith
  calc (1+‖z‖)^4<=(3*(k:D))^4:=X0 (by positivity) v 4
   _=81*(k:D)^4:=by ring
 have x:‖qi (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(f*81)*(k:D)^4:=by
  calc _<=f*(1+‖2*(k:J)-1‖)^4:=p _
   _<=f*(81*(k:D)^4):=ZX (n _ (yh k (by omega))) j
   _=(f*81)*(k:D)^4:=by ring
 have y:‖qi (2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(f*81)*(k:D)^4:=by
  have i:‖2*(k:J)‖<=2*(k:D):=by rw [X5,XP,o]
  calc _<=f*(1+‖2*(k:J)‖)^4:=p _
   _<=f*(81*(k:D)^4):=ZX (n _ i) j
   _=(f*81)*(k:D)^4:=by ring
 have A:‖qi (-2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(f*81)*(k:D)^4:=by
  have i:‖-2*(k:J)‖<=2*(k:D):=by rw [X5,Xb,XP,o]
  calc _<=f*(1+‖-2*(k:J)‖)^4:=p _
   _<=f*(81*(k:D)^4):=ZX (n _ i) j
   _=(f*81)*(k:D)^4:=by ring
 unfold yA;rw [X7]
 have r:‖4*(k:J)*(2*(k:J)-1)*qi (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*qi (2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)*qi (-2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=8*(f*81)^3*(k:D)^14:=by
  simp only [X5,XQ,o];have F:=yh k (by omega);have m:=ZZ x y (ZW _) (by positivity);have s:=ZZ m A (ZW _) (by positivity);have t:4*(k:D)*‖2*(k:J)-1‖<=8*(k:D)^2:=by nlinarith
  have G:=ZZ t s (by positivity) (by positivity)
  calc _<=(8*(k:D)^2)*(((f*81)*(k:D)^4)*((f*81)*(k:D)^4)*((f*81)*(k:D)^4)):=by
         linarith
   _=8*(f*81)^3*(k:D)^14:=by ring
 calc _<=(8*(f*81)^3*(k:D)^14)/(1/2:D):=
        X3 (by positivity) r (by norm_num) l
  _=8*(f*81)^3*2*(k:D)^14:=by ring
lemma uY {b:J} {a d e:D} (F:f5 b a d e) :∃ C:D,0<=C∧∀ k:ℕ,4<=k->‖ya (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=C*(k:D)^3:=by
 obtain ⟨q,R,vd⟩:=S5 b (q1 a d e) (q6 a d e);obtain ⟨v,U,ve⟩:=S6 b (q1 a d e) (q6 a d e);refine ⟨6+162*q+27*v,by positivity,fun k hk=>?_⟩;have vk:(4:D)<=(k:D):=by exact_mod_cast hk
 have i:=F.fH;have j:=F.fG
 have f:∀ z:J,(∀ u:J,|u.re| <=3/5->(1:D)<=‖z-u‖)->(1:D)<=‖qi z b (q1 a d e) (q9 a d e) (q6 a d e)‖:=by
  intro z n;rw [yb];simp only [X5,XS];have h1:=n _ i.1;have h2:=n _ i.2.1;have h3:=n _ i.2.2.1;have W:=n (-ql b a d e) (by simp only [neg_re,Xl];exact i.2.2.2)
  have Y:z - -ql b a d e=z+ql b a d e:=(by ring);rw [Y] at W;have v0:(1:D)<=‖z-qF b a d e‖*‖z-qG b a d e‖:=by nlinarith
  have v1:(1:D)<=‖z-qH b a d e‖*‖z+ql b a d e‖:=(by nlinarith);nlinarith
 have r:(1:D)<=‖qi (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖:=
  f _ fun u p=>ZQ (by simp only [sub_re,mul_re,re_ofNat,im_ofNat,natCast_re,natCast_im,one_re];linarith [(abs_le.mp p).2]) (Z2 _)
 have G:(1:D)<=‖qi (2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)‖:=
  f _ fun u p=>ZQ (by simp only [sub_re,mul_re,re_ofNat,im_ofNat,natCast_re,natCast_im];linarith [(abs_le.mp p).2]) (Z2 _)
 have s:(1:D)<=‖qi (-2*(k:J)) b (q1 a d e) (q9 a d e) (q6 a d e)‖:=
  f _ fun u p=>by
   have v2:(1:D)<=(-(-2*(k:J)-u)).re:=by simp only [neg_re,sub_re,mul_re,re_ofNat,natCast_re,natCast_im];linarith [(abs_le.mp p).1]
   rw [← Xb];exact ZQ v2 (Z2 _)
 have t:(1:D)<=‖qX ((k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖:=by
  rw [yS];simp only [X5,XS]
  have l:∀ u:J,|u.re| <=3/5->(1:D)<=‖(k:J)-1-u‖:=fun u p=>
   ZQ (by simp only [sub_re,natCast_re,one_re];linarith [(abs_le.mp p).2]) (Z2 _)
  have h1:=l _ j.1;have h2:=l _ j.2.1;have h3:=l _ j.2.2.1;have W:=l _ j.2.2.2;have v0:(1:D)<=‖(k:J)-1-qY b a d e‖*‖(k:J)-1-qZ b a d e‖:=by nlinarith
  have v1:(1:D)<=‖(k:J)-1-y0 b a d e‖*‖(k:J)-1-y1 b a d e‖:=(by nlinarith);nlinarith
 have N:∀ z:J,‖z‖<=2*(k:D)->(1+‖z‖)^3<=27*(k:D)^3:=fun z n=>
  (X0 (b:=3*(k:D)) (by positivity) (by linarith) 3).trans_eq (by ring)
 have g:∀ z:J,‖z‖<=2*(k:D)->(1:D)<=‖qi z b (q1 a d e) (q9 a d e) (q6 a d e)‖->‖2*qK z b (q1 a d e) (q6 a d e)/qi z b (q1 a d e) (q9 a d e) (q6 a d e)‖<=54*q*(k:D)^3:=fun z n hd=>by
  rw [X7,X5,XP];have m:2*‖qK z b (q1 a d e) (q6 a d e)‖<=54*q*(k:D)^3:=by have:=vd z;nlinarith [ZX (N z n) R]
  exact Xg (by linarith) (by positivity) (m.trans (le_mul_of_one_le_right (by positivity) hd))
 have v3:‖(1:J)/(k:J)‖<=1:=by rw [X7,Xc,o];exact div_le_one_of_le₀ (by linarith) (by linarith)
 have v4:‖(2:J)/(2*(k:J)-1)‖<=2:=by
  rw [X7,XP]
  have Q:(1:D)<=‖2*(k:J)-1‖:=
   ZQ (by simp only [sub_re,mul_re,re_ofNat,im_ofNat,natCast_re,natCast_im,one_re];linarith) (Z2 _)
  exact Xg (by linarith) (by norm_num) (by linarith)
 have v5:=g _ (yh k (by omega)) r;have v6:=g (2*(k:J)) (by rw [X5,XP,o]) G;have v7:=g (-2*(k:J)) (by rw [X5,Xb,XP,o]) s;have v8:‖(1:J)/((k:J)-1-b)‖<=1:=by rw [X7,Xc];exact div_le_one_of_le₀ (ZQ (by simp only [sub_re,natCast_re,one_re];linarith [(abs_le.mp F.fF).2]) (Z2 _)) (ZW _)
 have v9:‖(1:J)/((k:J)-2-b)‖<=2:=by
  rw [X7,Xc]
  have Q:(1/2:D)<=‖(k:J)-2-b‖:=
   ZQ (by simp only [sub_re,natCast_re,re_ofNat];linarith [(abs_le.mp F.fF).2]) (Z2 _)
  exact Xg (by linarith) (by norm_num) (by linarith)
 have va:‖y8 ((k:J)-1) b (q1 a d e) (q6 a d e) / qX ((k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=27*v*(k:D)^3:=by
  rw [X7];have M:‖(k:J)-1‖<=2*(k:D):=by rw [show (k:J)-1=(((k:D)-1:D):J) by push_cast;rfl,T,Z,Xi (by linarith)];linarith
  have m:‖y8 ((k:J)-1) b (q1 a d e) (q6 a d e)‖<=27*v*(k:D)^3:=by have:=ve ((k:J)-1);nlinarith [ZX (N _ M) U]
  exact Xg (by linarith) (by positivity) (m.trans (le_mul_of_one_le_right (by positivity) t))
 have h:∀ (x y:J) (A B:D),‖x‖<=A->‖y‖<=B->‖x+y‖<=A+B∧‖x-y‖<=A+B:=
  fun x y A B hx hy=>⟨(X8 x y).trans (ZT hx hy),(X9 x y).trans (ZT hx hy)⟩
 unfold ya;have s7:=(h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ v3 v4).1 v5).1 v6).1 v7).2 v8).2 v9).2 va).2;have vl:(1:D)<=(k:D)^3:=Xe (by linarith);linarith [show (6+162*q+27*v)*(k:D)^3=6*(k:D)^3+54*q*(k:D)^3+54*q*(k:D)^3+54*q*(k:D)^3+27*v*(k:D)^3 by ring]
theorem Sk {b:J} {a d e:D} (r:f5 b a d e) :Tendsto (fun k:ℕ=>G1 k b a d e) atTop (𝓝 0):=by
 obtain ⟨m,G,p⟩:=uf r;obtain ⟨f,j,q⟩:=Ro b (q1 a d e) (q9 a d e) (q6 a d e);set A:D:=‖qc b a d e*qa b a d e/qq b a d e‖;set C:D:=A*50*m*(f*81)
 have h:Tendsto (fun k:ℕ=>C*((k:D)^24*(1/64:D)^k)) atTop (𝓝 0):=by
  simpa [XA] using (tendsto_pow_const_mul_const_pow_of_lt_one 24 (by norm_num:(0:D)<=1/64)
   (by
     norm_num:(1/64:D) < 1)).const_mul C
 refine squeeze_zero_norm' ?_ h
 filter_upwards [Filter.eventually_ge_atTop 4] with k F
 have l:1<=k:=by omega
 have R:(4:D)<=(k:D):=by exact_mod_cast F
 have i:=yX l r
 have n:‖qh k b a d e/(262144*(k:J)^9)‖<=50*(k:D)^6*(1/64:D)^k:=by
  rw [X7,X5,X6,o,XU];have g:(0:D) < (k:D):=by linarith
  calc _<=(12000000*(k:D)^15*(1/64:D)^k)/(262144*(k:D)^9):=
         X2 i (by positivity)
   _=(12000000/262144:D)*((k:D)^6*(1/64:D)^k):=by field_simp [ne_of_gt g]
   _<=50*(k:D)^6*(1/64:D)^k:=by have M:0<=(k:D)^6*(1/64:D)^k:=(by positivity);nlinarith
 have s:=p k F
 have t:‖yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(f*81)*(k:D)^4:=by
  have N:=q (2*(k:J)-1)
  have Q:(1+‖2*(k:J)-1‖)^4<=81*(k:D)^4:=by
   have v:1+‖2*(k:J)-1‖<=3*(k:D):=by linarith [yh k l]
   calc (1+‖2*(k:J)-1‖)^4<=(3*(k:D))^4:=X0 (by positivity) v 4
    _=81*(k:D)^4:=by ring
  calc _<=f*(81*(k:D)^4):=ZQ N (ZX Q j)
   _=(f*81)*(k:D)^4:=by ring
 unfold G1;simp only [X5];have x:=ZZ n s (ZW _) (by positivity);have y:=ZZ x t (ZW _) (by positivity);have U:=ZX y (ZW (qc b a d e*qa b a d e/qq b a d e))
 calc A*‖qh k b a d e/(262144*(k:J)^9)‖*‖yA (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)‖*‖yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖
   <=A*((50*(k:D)^6*(1/64:D)^k)*(m*(k:D)^14)*((f*81)*(k:D)^4)):=by dsimp only [A];linarith
  _=C*((k:D)^24*(1/64:D)^k):=by dsimp only [C];ring
theorem ME {b:J} {a d e:D} (s:f5 b a d e) :Tendsto (fun k:ℕ=>zf k b a d e) atTop (𝓝 0):=by
 obtain ⟨y,v6,R⟩:=uf s;obtain ⟨j,v7,U⟩:=uY s;obtain ⟨h,x,W⟩:=Ro b (q1 a d e) (q9 a d e) (q6 a d e);obtain ⟨g,l,Y⟩:=Sj b (q1 a d e) (q6 a d e);set A:D:=‖qc b a d e*qa b a d e/qq b a d e‖;set f:D:=(180+16*qy)*(1+‖b‖)^2;set i:D:=(h*81)*(f+j)+54*g;set C:D:=(1/4:D)*A*50*y*i;have F:0<=f:=by dsimp only [f];have:=yG;positivity
 have t:Tendsto (fun k:ℕ=>C*((k:D)^27*(1/64:D)^k)) atTop (𝓝 0):=by
  simpa [XA] using (tendsto_pow_const_mul_const_pow_of_lt_one 27 (by norm_num:(0:D)<=1/64)
   (by
     norm_num:(1/64:D) < 1)).const_mul C
 refine squeeze_zero_norm' ?_ t
 filter_upwards [Filter.eventually_ge_atTop 4] with k hk
 have p:1<=k:=by omega
 have vb:(4:D)<=(k:D):=by exact_mod_cast hk
 have v:=yX p s
 have G:‖qh k b a d e/(262144*(k:J)^9)‖<=50*(k:D)^6*(1/64:D)^k:=by
  rw [X7,X5,X6,o,XU];have q:(0:D) < (k:D):=by linarith
  calc _<=(12000000*(k:D)^15*(1/64:D)^k)/(262144*(k:D)^9):=
         X2 v (by positivity)
   _=(12000000/262144:D)*((k:D)^6*(1/64:D)^k):=by field_simp [ne_of_gt q]
   _<=50*(k:D)^6*(1/64:D)^k:=by have v8:0<=(k:D)^6*(1/64:D)^k:=(by positivity);nlinarith
 have v1:=R k hk;have vc:=U k hk
 have hL:‖qm k b a d e‖<=f*(k:D)^3:=by
  have m:=ue (k:=k) (by omega) s;have M:(k:D)<=(k:D)^3:=by simpa using X4 (show (1:D)<=(k:D) by linarith) (show 1<=3 by omega)
  calc ‖qm k b a d e‖<=f*(k:D):=by dsimp only [f];linarith
   _<=f*(k:D)^3:=ZX M F
 have v2:‖yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(h*81)*(k:D)^4:=by
  have m:=W (2*(k:J)-1)
  have N:(1+‖2*(k:J)-1‖)^4<=81*(k:D)^4:=by
   have r:1+‖2*(k:J)-1‖<=3*(k:D):=by linarith [yh k p]
   calc (1+‖2*(k:J)-1‖)^4<=(3*(k:D))^4:=X0 (by positivity) r 4
    _=81*(k:D)^4:=by ring
  calc _<=h*(81*(k:D)^4):=ZQ m (ZX N x)
   _=(h*81)*(k:D)^4:=by ring
 have vd:‖yV (2*(k:J)-1) b (q1 a d e) (q6 a d e)‖<=(g*27)*(k:D)^7:=by
  have m:=Y (2*(k:J)-1)
  have N:(1+‖2*(k:J)-1‖)^3<=27*(k:D)^3:=by
   have r:1+‖2*(k:J)-1‖<=3*(k:D):=by linarith [yh k p]
   calc (1+‖2*(k:J)-1‖)^3<=(3*(k:D))^3:=X0 (by positivity) r 3
    _=27*(k:D)^3:=by ring
  have v9:(k:D)^3<=(k:D)^7:=X4 (by linarith) (by omega)
  calc _<=g*(27*(k:D)^3):=ZQ m (ZX N l)
   _<=g*(27*(k:D)^7):=ZX (by nlinarith) l
   _=(g*27)*(k:D)^7:=by ring
 have v3:‖yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*(qm k b a d e+ya (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))+2*yV (2*(k:J)-1) b (q1 a d e) (q6 a d e)‖<=i*(k:D)^7:=by
  have m:=X8
   (yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*(qm k b a d e+ya (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)))
   (2*yV (2*(k:J)-1) b (q1 a d e) (q6 a d e))
  rw [X5,X5,XP] at m
  have Q:‖qm k b a d e+ya (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=(f+j)*(k:D)^3:=by
   have:=X8 (qm k b a d e) (ya (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))
   linarith
  have va:=ZZ v2 Q (ZW _) (by positivity);dsimp only [i]
  calc _<=((h*81)*(k:D)^4)*((f+j)*(k:D)^3)+2*((g*27)*(k:D)^7):=by
         linarith
   _=((h*81)*(f+j)+54*g)*(k:D)^7:=by ring
 unfold zf;simp only [X5,Xb,XV];have v4:=ZZ G v1 (ZW _) (by positivity);have v5:=ZZ v4 v3 (ZW _) (by positivity);have n:0<=(1/4:D)*A:=by dsimp only [A];positivity
 have ve:=ZX v5 n
 calc (1/4:D)*A*‖qh k b a d e/(262144*(k:J)^9)‖*‖yA (k:J) b (q1 a d e) (q9 a d e) (q6 a d e)‖*‖yF (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)*(qm k b a d e+ya (k:J) b (q1 a d e) (q9 a d e) (q6 a d e))+2*yV (2*(k:J)-1) b (q1 a d e) (q6 a d e)‖
   <=((1/4:D)*A)*((50*(k:D)^6*(1/64:D)^k)*(y*(k:D)^14)*(i*(k:D)^7)):=by dsimp only [A];linarith
  _=C*((k:D)^27*(1/64:D)^k):=by dsimp only [C];ring
structure f6 (b t2 t3 t4:J):Prop where
 hb:‖b‖<=1/30
 ht2:‖t2‖<=1/30
 ht3:‖t3‖<=1/30
 ht4:‖t4‖<=1/30
lemma f6.fL {b d e f:J} (hb:f6 b d e f) :‖qY b d e f‖<=1/15∧‖qZ b d e f‖<=1/15∧‖y0 b d e f‖<=1/15∧‖y1 b d e f‖<=1/15∧‖qF b d e f‖<=1/15∧‖qG b d e f‖<=1/15∧‖qH b d e f‖<=1/15∧‖ql b d e f‖<=1/15:=by
 have a:∀ (g h i j:D),|g| =1-> |h| =1-> |i| =1-> |j| =1->‖((g:J)*b+(h:J)*d+(i:J)*e+(j:J)*f)/2‖<=1/15:=by intro g h i j k l m n;rw [X7,XP];have p:=X8 ((g:J)*b+(h:J)*d+(i:J)*e) ((j:J)*f);have q:=X8 ((g:J)*b+(h:J)*d) ((i:J)*e);have r:=X8 ((g:J)*b) ((h:J)*d);simp only [X5,T,Z,k,l,m,n,XF] at p q r;linarith [hb.hb,hb.ht2,hb.ht3,hb.ht4]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · simpa [qY] using a 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 · convert a 1 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qZ];push_cast;ring
 · convert a 1 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [y0];push_cast;ring
 · convert a 1 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [y1];push_cast;ring
 · convert a 1 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qF];push_cast;ring
 · convert a 1 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qG];push_cast;ring
 · convert a 1 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [qH];push_cast;ring
 · convert a (-1) 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2;simp only [ql];push_cast;ring
lemma uP (N:ℕ) :∑ j∈Icc 1 N,(1:D)/(j:D)^2<=2:=by
 have a:∀ M:ℕ,1<=M->∑ j∈Icc 1 M,(1:D)/(j:D)^2<=2-1/(M:D):=by
   intro M m
   induction M with
   | zero=>omega
   | succ M ih=>
     by_cases hM0:M=0
     · subst hM0;norm_num
     · have f:1<=M:=(by omega);have e:Icc 1 (M+1)=insert (M+1) (Icc 1 M):=by ext j;simp only [Zy,Finset.mem_insert];omega
       rw [e,Finset.sum_insert (by simp)];have g:=ih f;have d:(0:D) < (M:D):=cast_pos.mpr (by omega)
       have i:(1:D)/((M+1:ℕ):D)^2<=1/(M:D)-1/((M+1:ℕ):D):=by
        push_cast;have k:(0:D) < (M:D)+1:=by linarith
        rw [div_sub_div _ _ (ne_of_gt d) (ne_of_gt k)];rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
       linarith
 cases N with
 | zero=>simp
 | succ M=>
   have h:=a (M+1) (by omega);have l:(0:D)<=1/((M+1:ℕ):D):=by positivity
   linarith
lemma uF {j:Type*} (s:Finset j) (a:j->D)
   (e:∀ i∈s,0<=a i) (h:∀ i∈s,a i<=1) :
   1 - ∑ i∈s,a i<=∏ i∈s,(1-a i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert x s hx ih=>
   rw [Finset.sum_insert hx,prod_insert hx];have k:0<=a x:=e x (Finset.mem_insert_self x s);have l:a x<=1:=h x (Finset.mem_insert_self x s)
   have g:=ih (fun i f=>e i (Finset.mem_insert_of_mem f))
    (fun i f=>h i (Finset.mem_insert_of_mem f))
   have d:0<=∑ i∈s,a i:=Finset.sum_nonneg fun i f=>e i (Finset.mem_insert_of_mem f);have m:=ZX g (by linarith:0<=1-a x);nlinarith [Xm k d]
lemma yi (N:ℕ) {u:J} (i:‖u‖<=1/15) :(∏ j∈Icc 1 N,‖1-u^2/(j:J)^2‖)<=2:=by
 have e:∀ j∈Icc 1 N,‖1-u^2/(j:J)^2‖<=rexp ((1/225:D)*(1/(j:D)^2)):=by
  intro j n;have k:=X9 (1:J) (u^2/(j:J)^2);rw [Xc,X7,X6,X6,o] at k
  have h:‖u‖^2<=1/225:=by
   calc ‖u‖^2<=(1/15:D)^2:=X0 (ZW _) i 2
    _=1/225:=by norm_num
  have l:‖u‖^2/(j:D)^2<=(1/225:D)*(1/(j:D)^2):=by
   have f:0<=(1:D)/(j:D)^2:=by positivity
   calc ‖u‖^2/(j:D)^2=‖u‖^2*(1/(j:D)^2):=by ring
    _<=(1/225:D)*(1/(j:D)^2):=ZY h f
  have m:1+(1/225:D)*(1/(j:D)^2)<=rexp ((1/225:D)*(1/(j:D)^2)):=(by linarith [Real.add_one_le_exp ((1/225:D)*(1/(j:D)^2))]);linarith
 calc ∏ j∈Icc 1 N,‖1-u^2/(j:J)^2‖
   <=∏ j∈Icc 1 N,rexp ((1/225:D)*(1/(j:D)^2)):=
        Xt (fun _ _=>ZW _) e
  _=rexp (∑ j∈Icc 1 N,(1/225:D)*(1/(j:D)^2)):=
        (Real.exp_sum _ _).symm
  _<=rexp (1/2):=by apply Real.exp_le_exp.mpr;rw [← Finset.mul_sum];linarith [uP N]
  _<=2:=by
        have a:(1/2:D)<=rexp (-(1/2:D)):=(by linarith [Real.add_one_le_exp (-(1/2:D))]);rw [Real.exp_neg] at a;have d:0 < rexp (1/2:D):=Zx _;have g:=ZY a (ZR d);rw [inv_mul_cancel₀ (ne_of_gt d)] at g;linarith
lemma Kb (N:ℕ) {u:J} (i:‖u‖<=1/15) :(1/2:D)<=∏ m∈Icc 1 N,‖1-u^2/(m:J)^2‖:=by
 have a:∀ m∈Icc 1 N,1-(1/225:D)*(1/(m:D)^2)<=‖1-u^2/(m:J)^2‖:=by
  intro m d;have j:=Xa (1:J) (u^2/(m:J)^2);rw [Xc,X7,X6,X6,o] at j
  have f:‖u‖^2<=1/225:=by
   calc ‖u‖^2<=(1/15:D)^2:=X0 (ZW _) i 2
    _=1/225:=by norm_num
  have n:‖u‖^2/(m:D)^2<=(1/225:D)*(1/(m:D)^2):=by
   calc ‖u‖^2/(m:D)^2=‖u‖^2*(1/(m:D)^2):=by ring
    _<=(1/225:D)*(1/(m:D)^2):=ZY f (by positivity)
  linarith
 have g:∀ m∈Icc 1 N,0<=(1/225:D)*(1/(m:D)^2):=fun _ _=>by positivity
 have e:∀ m∈Icc 1 N,(1/225:D)*(1/(m:D)^2)<=1:=by
  intro m d;have l:(1:D)<=(m:D):=by exact_mod_cast (Zy.mp d).1
  have h:(1:D)<=(m:D)^2:=(by nlinarith);have k:1/(m:D)^2<=1:=div_le_one_of_le₀ h (by positivity);linarith
 calc (1/2:D)<=1 - ∑ m∈Icc 1 N,(1/225:D)*(1/(m:D)^2):=by
        rw [← Finset.mul_sum];linarith [uP N]
  _<=∏ m∈Icc 1 N,(1-(1/225:D)*(1/(m:D)^2)):=
        uF _ _ g e
  _<=∏ m∈Icc 1 N,‖1-u^2/(m:J)^2‖:=
        Xt (fun m d=>by linarith [e m d]) a
theorem um {k:ℕ} (hk:1<=k) {b e f g:J}
  (hb:f6 b e f g) :
  ‖qh k b e f g‖<=3*(10:D)^7*(k:D)^8*(1/4096:D)^k:=by
 have a:=hb.fL
 have hw:‖yz k‖<=6561*(k:D)^8*(1/4096:D)^k:=by
  unfold yz;rw [X7,o,X5,X5,X6,X6,o,o];have v:(1:D)<=(k:D):=by exact_mod_cast hk
  have v8:(1:D)<=‖4*(k:J)-1‖:=by
   have i:4*(k:J)-1=((4*(k:D)-1:D):J):=by push_cast;rfl
   rw [i,T,Z,Xi (by linarith)];linarith
  have vf:(1:D)<=(k:D)^7:=by exact Xe v
  have p:(choose (4*k) (2*k):D)<=(16:D)^k:=by
   calc (choose (4*k) (2*k):D)<=(2:D)^(4*k):=uO _ _
    _=(16:D)^k:=by rw [XJ];norm_num
  have x:(4:D)^k/(3*(k:D))<=(choose (2*k) k:D):=by
   calc (4:D)^k/(3*(k:D))<=(4:D)^k/(2*(k:D)+1):=
          X1 (by positivity) (by positivity) (by linarith)
    _<=(choose (2*k) k:D):=Mp k
  have vb:((4:D)^k/(3*(k:D)))^8<=(choose (2*k) k:D)^8:=
   X0 (by positivity) x 8
  have d:((4:D)^k/(3*(k:D)))^8<=‖4*(k:J)-1‖*(k:D)^7*(choose (2*k) k:D)^8:=by have h1:(1:D)<=‖4*(k:J)-1‖*(k:D)^7:=(by nlinarith);nlinarith [Xo (by positivity:(0:D)<=(4:D)^k/(3*(k:D))) 8]
  calc (choose (4*k) (2*k):D)/(‖4*(k:J)-1‖*(k:D)^7*(choose (2*k) k:D)^8)
    <=(16:D)^k/((4:D)^k/(3*(k:D)))^8:=
         X3 (by positivity) p (by positivity) d
   _=6561*(k:D)^8*((16:D)^k/((4:D)^k)^8):=by rw [XH];field_simp;ring
   _=6561*(k:D)^8*(1/4096:D)^k:=by congr 1;rw [← XJ,mul_comm k 8,XJ,← XH];congr 1;norm_num
 unfold qh;rw [X7,X5];simp only [prod_mul_distrib,X5,norm_prod];have y:‖b‖<=1/15:=by linarith [hb.hb]
 have q:‖e‖<=1/15:=by linarith [hb.ht2]
 have r:‖f‖<=1/15:=by linarith [hb.ht3]
 have s:‖g‖<=1/15:=by linarith [hb.ht4]
 have A:=yi (k-1) y;have F:=yi (k-1) q;have G:=yi (k-1) r;have M:=yi (k-1) s;have N:=yi (k-1) a.1;have Q:=yi (k-1) a.2.1;have R:=yi (k-1) a.2.2.1;have U:=yi (k-1) a.2.2.2.1;have W:=Kb (2*k) a.2.2.2.2.1;have Y:=Kb (2*k) a.2.2.2.2.2.1;have v0:=Kb (2*k) a.2.2.2.2.2.2.1;have v1:=Kb (2*k) a.2.2.2.2.2.2.2
 have h :(∏ j∈Icc 1 (k-1),‖1-b^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-e^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-f^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-g^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-(qY b e f g)^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-(qZ b e f g)^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-(y0 b e f g)^2/(j:J)^2‖)*(∏ j∈Icc 1 (k-1),‖1-(y1 b e f g)^2/(j:J)^2‖)<=256:=by have v2:=ZZ A F (Xu fun _ _=>ZW _) (by norm_num);have v3:=ZZ G M (Xu fun _ _=>ZW _) (by norm_num);have v4:=ZZ N Q (Xu fun _ _=>ZW _) (by norm_num);have v5:=ZZ R U (Xu fun _ _=>ZW _) (by norm_num);have l:=ZZ v2 v3 (by positivity) (by norm_num);have n:=ZZ v4 v5 (by positivity) (by norm_num);have vc:=ZZ l n (by positivity) (by norm_num);linarith
 have d:(1/16:D)<=(∏ m∈Icc 1 (2*k),‖1-(qF b e f g)^2/(m:J)^2‖)*(∏ m∈Icc 1 (2*k),‖1-(qG b e f g)^2/(m:J)^2‖)*(∏ m∈Icc 1 (2*k),‖1-(qH b e f g)^2/(m:J)^2‖)*(∏ m∈Icc 1 (2*k),‖1-(ql b e f g)^2/(m:J)^2‖):=by have v6:=ZZ W Y (by norm_num) (by linarith);have v7:=ZZ v0 v1 (by norm_num) (by linarith);have vd:=ZZ v6 v7 (by norm_num) (by linarith);linarith
 have t:=ZZ hw h (by positivity) (by positivity)
 calc _<=(6561*(k:D)^8*(1/4096:D)^k*256)/(1/16:D):=
        X3 (by positivity) t (by norm_num) d
  _=26873856*((k:D)^8*(1/4096:D)^k):=by ring
  _<=3*(10:D)^7*(k:D)^8*(1/4096:D)^k:=by have ve:0<=(k:D)^8*(1/4096:D)^k:=(by positivity);nlinarith
theorem Mq {k:ℕ} (h:1<=k) {b a d e:J}
  (hb:f6 b a d e) :
  ‖M1 k b a d e‖<=(10:D)^21*(k:D)^12*(1/4096:D)^k:=by
 have g:=um h hb
 have n:=KY k h b a d e (by linarith [hb.ht2]) (by linarith [hb.ht3]) (by linarith [hb.ht4])
  (2*(k:J)-1) (yh k h)
 have i:(1+‖b‖)^12<=(2:D)^12:=X0 (by positivity) (by linarith [hb.hb]) 12
 have j:‖y6 (2*(k:J)-1) b (q1 a d e) (q9 a d e) (q6 a d e)‖<=4096*(10:D)^15*(k:D)^13:=by
  calc _<=(10:D)^15*(k:D)^13*(1+‖b‖)^12:=n
   _<=(10:D)^15*(k:D)^13*(2:D)^12:=ZX i (by positivity)
   _=4096*(10:D)^15*(k:D)^13:=by ring
 unfold M1;rw [X7,X5,X5,X6,o,XU];have f:(0:D) < (k:D):=cast_pos.mpr (by omega);have l:=ZZ g j (ZW _) (by positivity)
 calc _<=(3*(10:D)^7*(k:D)^8*(1/4096:D)^k)*(4096*(10:D)^15*(k:D)^13) / (262144*(k:D)^9):=
        X2 l (by positivity)
  _=(3*(10:D)^7*4096*(10:D)^15/262144)*((k:D)^12*(1/4096:D)^k):=by field_simp [ne_of_gt f]
  _<=(10:D)^21*(k:D)^12*(1/4096:D)^k:=by
        have m:0<=(k:D)^12*(1/4096:D)^k:=(by positivity);have p:(3*(10:D)^7*4096*(10:D)^15/262144:D)<=(10:D)^21:=by norm_num
        nlinarith [ZY p m]
set_option maxHeartbeats 400000 in
theorem KZ {k:ℕ} (n:1<=k) {b e f g:J}
  (hb:f6 b e f g) :
  ‖qd k b e f g‖<=(10:D)^26*(1+qy)*(k:D)^13*(1/4096:D)^k:=by
 have q:=um n hb;have i:=hb.fL;have p:(1+‖b‖)^12<=4096:=(X0 (b:=(2:D)) (by positivity) (by linarith [hb.hb]) 12).trans_eq (by norm_num)
 have s:‖y6 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g)‖<=4096*(10:D)^15*(k:D)^13:=
  ((KY k n b e f g (by linarith [hb.ht2]) (by linarith [hb.ht3]) (by linarith [hb.ht4])
   (2*(k:J)-1) (yh k n)).trans (ZX p (by positivity))).trans_eq (by ring)
 have G:‖y3 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g)‖<=4096*(10:D)^19*(k:D)^13:=
  ((ul k n b e f g (by linarith [hb.ht2]) (by linarith [hb.ht3]) (by linarith [hb.ht4])).trans
   (ZX p (by positivity))).trans_eq (by ring)
 have j:(1:D)<=(k:D):=by exact_mod_cast n
 have m:(0:D) < (k:D):=by linarith
 have d:∀ (a:D),1<=a->∀ u:J,‖u‖<=1/15->‖q0 a u‖<=qy:=fun a ha u hu=>
  (norm_PsiShift_le_of_re ha (u:=u) (by linarith [Z0 u])).trans
   (mul_le_of_le_one_right yG (by nlinarith [ZW u]))
 have hL:‖qm k b e f g‖<=(180+16*qy)*(k:D):=by
  have M:‖-4*KC k‖<=160*(k:D):=by rw [X5,Xb,XQ];linarith [RQ k]
  have t:‖(4:J)/(4*(k:J)-1)‖<=4:=by
   rw [X7,XQ];have v1:(1:D)<=‖4*(k:J)-1‖:=by rw [show 4*(k:J)-1=((4*(k:D)-1:D):J) by push_cast;rfl,T,Z,Xi (by linarith)];linarith
   exact Xg (by linarith) (by norm_num) (by linarith)
  have v:‖(16:J)/(k:J)‖<=16:=by rw [X7,XS,o];exact Xg (by linarith) (by norm_num) (by linarith)
  have l:(1:D)<=((2*k+1:ℕ):D):=by push_cast;linarith
  have h:∀ (x y:J) (A B:D),‖x‖<=A->‖y‖<=B->‖x+y‖<=A+B∧‖x-y‖<=A+B:=
   fun x y A B U W=>⟨(X8 x y).trans (ZT U W),(X9 x y).trans (ZT U W)⟩
  unfold qm
  have N:=(h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _
   (h _ _ _ _ (h _ _ _ _ M t).2 v).2 (d (k:D) j b (by linarith [hb.hb]))).2
   (d (k:D) j e (by linarith [hb.ht2]))).2 (d (k:D) j f (by linarith [hb.ht3]))).2
   (d (k:D) j g (by linarith [hb.ht4]))).2 (d (k:D) j _ i.1)).2
   (d (k:D) j _ i.2.1)).2 (d (k:D) j _ i.2.2.1)).2 (d (k:D) j _ i.2.2.2.1)).2
  have Y:=(h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (d _ l _ i.2.2.2.2.1)
   (d _ l _ i.2.2.2.2.2.1)).1 (d _ l _ i.2.2.2.2.2.2.1)).1
   (d _ l _ i.2.2.2.2.2.2.2)).1
  have Q:‖(2:J)*(q0 ((2*k+1:ℕ):D) (qF b e f g)+q0 ((2*k+1:ℕ):D) (qG b e f g)+q0 ((2*k+1:ℕ):D) (qH b e f g)+q0 ((2*k+1:ℕ):D) (ql b e f g))‖<=8*qy:=by rw [X5,XP];linarith
  have v2:=(h _ _ _ _ N Q).1;have:=yG;nlinarith
 have F:‖qh k b e f g/(262144*(k:J)^9)‖<=120*(1/4096:D)^k/(k:D):=by
  rw [X7,X5,X6,o,XU]
  calc _<=(3*(10:D)^7*(k:D)^8*(1/4096:D)^k)/(262144*(k:D)^9):=X2 q (by positivity)
   _=(3*(10:D)^7/262144:D)*((1/4096:D)^k/(k:D)):=by field_simp [m.ne']
   _<=120*((1/4096:D)^k/(k:D)):=ZY (by norm_num) (by positivity)
   _=_:=by ring
 have R:‖y6 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g)*qm k b e f g+2*y3 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g)‖<=(10:D)^24*(1+qy)*(k:D)^14:=by
  have h1:=X8 (y6 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g)*qm k b e f g)
   (2*y3 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g))
  rw [X5,X5,XP] at h1;have v6:=(ZZ s hL (ZW _) (by positivity)).trans_eq (by ring:(4096*(10:D)^15*(k:D)^13)*((180+16*qy)*(k:D))=4096*(10:D)^15*(180+16*qy)*(k:D)^14);have ht2:2*‖y3 (2*(k:J)-1) b (q1 e f g) (q9 e f g) (q6 e f g)‖<=8192*(10:D)^19*(k:D)^14:=by have:=ZX (X4 j (show 13<=14 by omega)) (show (0:D)<=8192*(10:D)^19 by positivity);linarith
  have r:=yG;have v4:=ZY (show 4096*(10:D)^15*(180+16*qy)+8192*(10:D)^19<=(10:D)^24*(1+qy) by linarith) (show (0:D)<=(k:D)^14 by positivity);linarith [show (4096*(10:D)^15*(180+16*qy)+8192*(10:D)^19)*(k:D)^14=4096*(10:D)^15*(180+16*qy)*(k:D)^14+8192*(10:D)^19*(k:D)^14 by ring]
 unfold qd;rw [X5,X5,Xb,XV];have hm:=ZX (ZZ F R (ZW _) (by positivity)) (by norm_num:(0:D)<=1/4);have r:=yG
 calc _<=(1/4:D)*(120*(1/4096:D)^k/(k:D))*((10:D)^24*(1+qy)*(k:D)^14):=by linarith
  _=(30*(10:D)^24)*((1+qy)*(k:D)^13*(1/4096:D)^k):=by field_simp [m.ne'];ring
  _<=(10:D)^26*((1+qy)*(k:D)^13*(1/4096:D)^k):=ZY (by norm_num) (by positivity)
  _=_:=by ring
end
end MO487665.MasterI
namespace MO487665.MasterI
open Complex Real Filter Topology Finset OMA.S_mo_487665 MO487665.PolyCert
noncomputable section
def sinc_pi (z:J):J:=
 if z=0 then 1 else Complex.sin (π*z)/(π*z)
lemma Rp:sinc_pi 0=1:=by simp [sinc_pi]
lemma qP (z:J):(π:J)*z*sinc_pi z=Complex.sin (π*z):=by
 by_cases hz:z=0
 · subst hz;simp [sinc_pi]
 · unfold sinc_pi;rw [if_neg hz];have a:(π:J)≠0:=ZK Zv;field_simp [a,hz]
lemma RL (z:J) :sinc_pi z=(π:J)⁻¹*dslope (fun w:J=>Complex.sin (π*w)) 0 z:=by
 have d:(π:J)≠0:=ZK Zv
 by_cases hz:z=0
 · subst hz;rw [Rp,dslope_same]
   have a:HasDerivAt (fun w:J=>Complex.sin (π*w)) (π:J) 0:=by
    have e:HasDerivAt (fun w:J=>(π:J)*w) (π:J) 0:=(by simpa using (ZE (0:J)).const_mul (π:J));have f:=(Complex.hasDerivAt_sin ((π:J)*0)).comp (0:J) e;simpa [comp_def,Complex.cos_zero] using f
   rw [a.deriv,inv_mul_cancel₀ d]
 · unfold sinc_pi;rw [if_neg hz,dslope_of_ne _ hz,slope_def_field];simp only [XA,Complex.sin_zero,XD];field_simp [d,hz]
lemma qo:Differentiable J sinc_pi:=by
 have a:sinc_pi=fun z=>(π:J)⁻¹*dslope (fun w:J=>Complex.sin (π*w)) 0 z:=
  funext RL
 rw [a];have d:DifferentiableOn J (dslope (fun w:J=>Complex.sin (π*w)) 0) Set.univ:=by rw [Complex.differentiableOn_dslope Filter.univ_mem];exact (Complex.differentiable_sin.comp ((ZC _).mul differentiable_id)).differentiableOn
 exact (ZC _).mul (differentiableOn_univ.mp d)
lemma Rq (w:J):‖Complex.sin w‖<=rexp |w.im|:=by
 rw [Complex.sin,X7,X5,Z6,XE,XP];have e:=X9 (Complex.exp (-w*I)) (Complex.exp (w*I));rw [Z7,Z7] at e;have a:(-w*I).re=w.im:=by simp
 have d:(w*I).re=-w.im:=by simp
 rw [a,d] at e;have f:rexp w.im<=rexp |w.im|:=Real.exp_le_exp.mpr (le_abs_self _);have hb:rexp (-w.im)<=rexp |w.im|:=Real.exp_le_exp.mpr (neg_le_abs _);linarith
lemma ux (z:J):‖Complex.sin (π*z)‖<=rexp (π* |z.im|):=by
 have h:=Rq ((π:J)*z);have him:((π:J)*z).im=π*z.im:=by simp
 rw [him,Xk,Xi Zu] at h;exact h
lemma u0:∃ C:D,1<=C∧∀ z:J,‖sinc_pi z‖<=C*rexp (π* |z.im|):=by
 obtain ⟨M,g⟩:=(isCompact_closedBall (0:J) 1).exists_bound_of_continuousOn
   qo.continuous.continuousOn
 refine ⟨max 1 M,ZU 1 M,fun z=>?_⟩
 by_cases hz:‖z‖<=1
 · have f:‖sinc_pi z‖<=M:=g z (by simpa [Metric.mem_closedBall]);have a:(1:D)<=rexp (π* |z.im|):=Real.one_le_exp (by positivity)
   calc ‖sinc_pi z‖<=max 1 M:=ZQ f (ZV 1 M)
    _<=max 1 M*rexp (π* |z.im|):=le_mul_of_one_le_right (by linarith [ZU 1 M]) a
 · push Not at hz
   have e:z≠0:=fun h=>by subst h;simp at hz;linarith
   unfold sinc_pi;rw [if_neg e,X7,X5,T,Z,Xi Zu];have d:(1:D)<=π*‖z‖:=by have i:(1:D)<=π:=(by linarith [Real.pi_gt_three]);nlinarith
   calc ‖Complex.sin ((π:J)*z)‖/(π*‖z‖)
     <=‖Complex.sin ((π:J)*z)‖:=Xf (ZW _) d
    _<=rexp (π* |z.im|):=ux z
    _<=max 1 M*rexp (π* |z.im|):=
          le_mul_of_one_le_left (Zx _).le (ZU 1 M)
lemma Ku (z:J):Complex.sin ((π:J)*(z+1))=-Complex.sin ((π:J)*z):=by rw [mul_add,XE,Complex.sin_add_pi]
lemma Sq (z:J):Complex.sin ((π:J)*(z-1))=-Complex.sin ((π:J)*z):=by
 have h:=Ku (z-1);rw [sub_add_cancel] at h
 calc Complex.sin ((π:J)*(z-1))
   =-(-Complex.sin ((π:J)*(z-1))):=by ring
  _=-Complex.sin ((π:J)*z):=by rw [← h]
lemma Sr (z:J):Complex.sin ((π:J)*(z+2))=Complex.sin ((π:J)*z):=by rw [show z+2=(z+1)+1 by ring,Ku,Ku,neg_neg]
lemma qI {z:J} (f:‖z‖ < 1):sinc_pi z≠0:=by
 by_cases h0:z=0
 · subst h0;simp [sinc_pi]
 · unfold sinc_pi;rw [if_neg h0];refine div_ne_zero ?_ (Xp (ZK Zv) h0);intro d;rw [Complex.sin_eq_zero_iff] at d;obtain ⟨k,i⟩:=d;have a:z=(k:J):=by have g:(π:J)≠0:=ZK Zv;exact mul_left_cancel₀ g (by linear_combination i)
   have h:k=0:=by
    rw [a,Complex.norm_intCast] at f;have e : |(k:D)| < 1:=by exact_mod_cast f
    rw [abs_lt] at e;have j:(-1:ℤ) < k:=by exact_mod_cast e.1
    have l:k < (1:ℤ):=(by exact_mod_cast e.2);omega
   subst h;exact h0 (by simpa using a)
def qQ (b t2 t3 t4:J):J:=
 sinc_pi (qF b t2 t3 t4)*sinc_pi (qG b t2 t3 t4)*sinc_pi (qH b t2 t3 t4)*sinc_pi (ql b t2 t3 t4)
def zh (b t2 t3 t4:J):J:=
 Complex.sin ((π:J)*qF b t2 t3 t4)*Complex.sin ((π:J)*qG b t2 t3 t4)*Complex.sin ((π:J)*qH b t2 t3 t4)*Complex.sin ((π:J)*ql b t2 t3 t4)
lemma R6 (b a d e:J) :zh b a d e=(π:J)^4*qq b a d e*qQ b a d e:=by unfold zh qq qQ;rw [← qP (qF b a d e),← qP (qG b a d e),← qP (qH b a d e),← qP (ql b a d e)];ring
lemma uG (b a d e:J) :zh (b+2) a d e=zh b a d e:=by unfold zh;rw [KL,KM,KN,KO,Ku,Ku,Ku,Sq];ring
structure f8 (r2 r3 r4:D):Prop where
 fP:0 < r2
 fQ:r2 < r3
 fS:r3 < r4
 hsum:r2+r3 < r4
 fT:r4 < 1/30
lemma f8.fM {r2 r3 r4:D} (hg:f8 r2 r3 r4) {b:J} (hb : |b.re| <=11/10) :f5 b r2 r3 r4 where
 fF:=hb
 hr2:=abs_le.mpr ⟨by linarith [hg.fP],by linarith [hg.fQ,hg.fS,hg.fT]⟩
 hr3:=abs_le.mpr ⟨by linarith [hg.fP,hg.fQ],by linarith [hg.fS,hg.fT]⟩
 hr4:=abs_le.mpr ⟨by linarith [hg.fP,hg.fQ,hg.fS],by linarith [hg.fT]⟩
lemma f8.fN {r2 r3 r4:D} (g:f8 r2 r3 r4) {b:J} (him:b.im≠0) :f0 b r2 r3 r4:=by
 have f:∀ (r:D),0 < r->r < 1/30->∀ n:ℤ,(r:J)+(n:J)≠0:=by
  intro r q s n h;have i:=ZP Complex.re h;simp only [add_re,ofReal_re,intCast_re,zero_re] at i;have j:-1 < (n:D)∧(n:D) < 0:=⟨by linarith,by linarith⟩;have m:(-1:ℤ) < n:=by exact_mod_cast j.1
  have p:n < (0:ℤ):=(by exact_mod_cast j.2);omega
 have a:∀ (u:J),u.im≠0->∀ n:ℤ,u+(n:J)≠0:=by intro u l n h;have k:=ZP Complex.im h;simp only [add_im,intCast_im,XC,zero_im] at k;exact l k
 have d:=f5.fI (b:=b) (r2:=r2) (r3:=r3) (r4:=r4);have e:b.im/2≠0:=div_ne_zero him (by norm_num)
 exact {
  fc:=a b him
  fd:=f r2 g.fP (by linarith [g.fQ,g.fS,g.fT])
  fe:=f r3 (by linarith [g.fP,g.fQ]) (by linarith [g.fS,g.fT])
  ff:=f r4 (by linarith [g.fP,g.fQ,g.fS]) g.fT
  fg:=a _ (by rw [d.1];exact e)
  fh:=a _ (by rw [d.2.1];exact e)
  fi:=a _ (by rw [d.2.2.1];exact e)
  fj:=a _ (by rw [d.2.2.2.1];exact e)
  fk:=a _ (by rw [d.2.2.2.2.1];exact e)
  fl:=a _ (by rw [d.2.2.2.2.2.1];exact e)
  fm:=a _ (by rw [d.2.2.2.2.2.2.1];exact e)
  fn:=a _ (by rw [d.2.2.2.2.2.2.2];exact neg_ne_zero.mpr e)
 }
def yu (r2 r3 r4:D):Fin 5->J
 | ⟨0,_⟩=>((0:D):J)
 | ⟨1,_⟩=>((-r2-r3-r4:D):J)
 | ⟨2,_⟩=>((-r2+r3+r4:D):J)
 | ⟨3,_⟩=>((r2-r3+r4:D):J)
 | ⟨4,_⟩=>((r2+r3-r4:D):J)
lemma f8.fO {d e f:D} (a:f8 d e f) :Function.Injective (fun j:Fin 5=>Complex.exp ((π:J)*I*yu d e f j)):=by
 set x:Fin 5->D:=fun
  | ⟨0,_⟩=>0
  | ⟨1,_⟩=>-d-e-f
  | ⟨2,_⟩=>-d+e+f
  | ⟨3,_⟩=>d-e+f
  | ⟨4,_⟩=>d+e-f
 have h:∀ j:Fin 5,yu d e f j=(x j:J):=by intro j;fin_cases j <;> rfl
 have k:∀ j:Fin 5,|x j| < 1/5:=by
  intro j;have v:0 < d:=a.fP;have M:0 < e:=by linarith [a.fQ]
  have N:0 < f:=(by linarith [a.fS]);have Y:f < 1/30:=a.fT;have h3:e < 1/30:=by linarith [a.fS]
  have r:d < 1/30:=by linarith [a.fQ]
  fin_cases j <;> (dsimp only [x];rw [abs_lt];constructor <;> linarith)
 have l:Function.Injective x:=by
  intro i j F;have v:=a.fP;have Q:=a.fQ;have R:=a.fS;have hs:=a.hsum
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals (dsimp only [x] at F;linarith)
 intro i j p;dsimp only at p;rw [h i,h j,Complex.exp_eq_exp_iff_exists_int] at p;obtain ⟨m,G⟩:=p;have s:(π:J)*I≠0:=Xp (ZK Zv) Complex.I_ne_zero
 have q:((x i-x j:D):J)=((2*m:ℤ):J):=by
  have n:(π:J)*I*((x i:J)-(x j:J))=(π:J)*I*(2*(m:J)):=(by linear_combination G);have r:=mul_left_cancel₀ s n;push_cast at r ⊢;exact r
 have g:x i-x j=2*(m:D):=by
  have:=ZP Complex.re q
  simp only [ofReal_re,Int.cast_mul,Int.cast_ofNat,mul_re,re_ofNat,im_ofNat,intCast_re,intCast_im,XA,XD] at this;exact this
 have y : |x i-x j| < 2/5:=by
  calc |x i-x j| <= |x i| + |x j|:=abs_sub _ _
    _ < 1/5+1/5:=add_lt_add (k i) (k j)
    _=2/5:=by norm_num
 have A:m=0:=by
  rw [g,Xk,Xi (by norm_num:(0:D) < 2)] at y;have n : |(m:D)| < 1:=by linarith
  rw [abs_lt] at n;have U:(-1:ℤ) < m:=by exact_mod_cast n.1
  have W:m < (1:ℤ):=(by exact_mod_cast n.2);omega
 subst A;have t:x i=x j:=by simp at g;linarith
 exact l t
lemma uv {a d g:ℕ->J}
  (j:Summable a) (l:Summable d)
  (i:∀ k:ℕ,a k-d k=g (k+1)-g k)
  (p:Tendsto g atTop (𝓝 0)) :
  (∑' k:ℕ,a k)-(∑' k:ℕ,d k)=-g 0:=by
 have f:HasSum (fun k:ℕ=>a k-d k) ((∑' k,a k)-(∑' k,d k)):=
  j.hasSum.sub l.hasSum
 have m:Tendsto (fun N:ℕ=>∑ k∈range N,(a k-d k)) atTop
    (𝓝 ((∑' k,a k)-(∑' k,d k))):=f.tendsto_sum_nat
 have e:∀ N:ℕ,∑ k∈range N,(a k-d k)=g N-g 0:=by
  intro N
  induction N with
  | zero=>simp
  | succ N ih=>rw [sum_range_succ,ih,i N];ring
 have n:Tendsto (fun N:ℕ=>∑ k∈range N,(a k-d k)) atTop (𝓝 (-g 0)):=by have h:=p.sub_const (g 0);rw [zero_sub] at h;exact h.congr (fun N=>(e N).symm)
 exact Xz m n
lemma yO {f:J->J} {R a b:D}
  (M:a < b) (N:-R < a) (hb:b<=R)
  (j:DifferentiableOn J f (ball (0:J) R))
  (k:∀ r:D,a < r->r < b->f (r:J)=0) :
  ∀ z∈ball (0:J) R,f z=0:=by
 set c:D:=(a+b)/2;have e:(c:J)∈ball (0:J) R:=by rw [mem_ball,XK,T,Z,abs_lt];dsimp only [c];constructor <;> linarith
 have q:AnalyticOnNhd J f (ball (0:J) R):=j.analyticOnNhd isOpen_ball
 have l:∃ᶠ z in nhdsWithin (c:J) {(c:J)}ᶜ,f z=0:=by
  rw [Filter.frequently_iff];intro U v;rw [mem_nhdsWithin] at v;obtain ⟨V,i,x,y⟩:=v;obtain ⟨A,F,m⟩:=Metric.isOpen_iff.mp i (c:J) x;set d:D:=min (A / 2) ((b-a)/4);have g:0 < d:=lt_min (by linarith) (by linarith);have n:d<=A / 2:=min_le_left _ _;have p:d<=(b-a)/4:=min_le_right _ _;refine ⟨((c+d:D):J),y ⟨m ?_,?_⟩,k (c+d) (by dsimp only [c];linarith) (by dsimp only [c];linarith)⟩
  · rw [mem_ball,dist_eq_norm,show ((c+d:D):J)-(c:J)=(d:J) by push_cast;ring,T,Z,Xi g];linarith
  · intro h;have s:=ZP Complex.re h;simp only [ofReal_re] at s;linarith
 have t:=q.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0:J) R).isPreconnected e l;exact fun z G=>t G
lemma eq_of_eq_on_im_ne_zero {f g:J->J} {U:Set J} (j:IsOpen U)
   (r:ContinuousOn f U) (s:ContinuousOn g U)
   (i:∀ z∈U,z.im≠0->f z=g z) :
   ∀ z∈U,f z=g z:=by
 intro z e
 by_cases him:z.im≠0
 · exact i z e him
 · have k:ContinuousAt f z:=r.continuousAt (j.mem_nhds e);have l:ContinuousAt g z:=s.continuousAt (j.mem_nhds e);set d:ℕ->J:=fun n=>z+((1/((n:D)+1):D):J)*I
   have a:Tendsto d atTop (𝓝 z):=by
    have t:Tendsto (fun n:ℕ=>(1:D)/((n:D)+1)) atTop (𝓝 0):=
     tendsto_one_div_add_atTop_nhds_zero_nat
    have v:Tendsto (fun n:ℕ=>((1/((n:D)+1):D):J)*I) atTop (𝓝 0):=(by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp t).mul_const I);simpa [d] using (tendsto_const_nhds (x:=z)).add v
   have m:Tendsto (fun n=>f (d n)) atTop (𝓝 (f z)):=k.tendsto.comp a;have p:Tendsto (fun n=>g (d n)) atTop (𝓝 (g z)):=l.tendsto.comp a
   have hev:∀ᶠ n in atTop,f (d n)=g (d n):=by
    filter_upwards [a.eventually (j.mem_nhds e)] with n A
    refine i (d n) A ?_
    have q:z.im=0:=not_not.mp him;have y:(0:D) < 1/((n:D)+1):=by positivity
    simp only [d,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,q];linarith
   exact Xz m (p.congr' (hev.mono fun _ h=>h.symm))
def yv (b t2 t3 t4:J):J:=
 (π:J)^4*qQ b t2 t3 t4*(qc b t2 t3 t4*(qa b t2 t3 t4*(∑' k:ℕ,M1 (k+1) b t2 t3 t4)-1))+
 Complex.sin ((π:J)*b)*Complex.sin ((π:J)*t2)*Complex.sin ((π:J)*t3)*Complex.sin ((π:J)*t4)
lemma zl {d:Type*} (s:Finset d) (f:d->J->J)
   (e:∀ i∈s,Differentiable J (f i)) :
   Differentiable J (fun z=>∏ i∈s,f i z):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [differentiable_const]
 | @insert a s ha ih=>
   have g:(fun z=>∏ i∈insert a s,f i z)=fun z=>f a z*∏ i∈s,f i z:=by ext z;exact prod_insert ha
   rw [g];exact (e a (Finset.mem_insert_self a s)).mul (ih fun i h=>e i (Finset.mem_insert_of_mem h))
lemma z0 {d:Type*} (s:Finset d) (f:d->J->J) {U:Set J}
   (e:∀ i∈s,DifferentiableOn J (f i) U) :
   DifferentiableOn J (fun z=>∏ i∈s,f i z) U:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [differentiableOn_const]
 | @insert a s ha ih=>
   have g:(fun z=>∏ i∈insert a s,f i z)=fun z=>f a z*∏ i∈s,f i z:=by ext z;exact prod_insert ha
   rw [g];exact (e a (Finset.mem_insert_self a s)).mul (ih fun i h=>e i (Finset.mem_insert_of_mem h))
lemma qS (f:J->J) (hf:Differentiable J f) (m:ℕ) :Differentiable J (fun z=>(1:J)-f z^2/(m:J)^2):=
 (ZC 1).sub ((hf.pow 2).div_const _)
lemma yD {a d e:D} (F:f8 a d e) (k:ℕ) (_hk:1<=k) :DifferentiableOn J (fun b=>qh k b a d e) {b:J | |b.re| < 11/10}:=by
 unfold qh;have i:Differentiable J (fun b=>qF b a d e):=by unfold qF;fun_prop
 have l:Differentiable J (fun b=>qG b a d e):=by unfold qG;fun_prop
 have n:Differentiable J (fun b=>qH b a d e):=by unfold qH;fun_prop
 have p:Differentiable J (fun b=>ql b a d e):=by unfold ql;fun_prop
 have q:Differentiable J (fun b=>qY b a d e):=by unfold qY;fun_prop
 have r:Differentiable J (fun b=>qZ b a d e):=by unfold qZ;fun_prop
 have s:Differentiable J (fun b=>y0 b a d e):=by unfold y0;fun_prop
 have t:Differentiable J (fun b=>y1 b a d e):=by unfold y1;fun_prop
 have v:Differentiable J (fun b=>yz k*∏ j∈Icc 1 (k-1),(1-b^2/(j:J)^2)*(1-(a:J)^2/(j:J)^2)*(1-(d:J)^2/(j:J)^2)*(1-(e:J)^2/(j:J)^2)*(1-(qY b a d e)^2/(j:J)^2)*(1-(qZ b a d e)^2/(j:J)^2)*(1-(y0 b a d e)^2/(j:J)^2)*(1-(y1 b a d e)^2/(j:J)^2)):=by
  refine (ZC _).mul (zl _ _ fun j _=>?_)
  exact (((((((qS id differentiable_id j).mul (ZC _)).mul
   (ZC _)).mul (ZC _)).mul
   (qS _ q j)).mul (qS _ r j)).mul
   (qS _ s j)).mul (qS _ t j)
 have x:Differentiable J (fun b=>
   ∏ m∈Icc 1 (2*k),(1-(qF b a d e)^2/(m:J)^2)*(1-(qG b a d e)^2/(m:J)^2)*(1-(qH b a d e)^2/(m:J)^2)*(1-(ql b a d e)^2/(m:J)^2)):=by
  refine zl _ _ fun m _=>?_
  exact (((qS _ i m).mul (qS _ l m)).mul
   (qS _ n m)).mul (qS _ p m)
 refine v.differentiableOn.div x.differentiableOn fun b hb=>?_
 have G:=F.fM (ZR hb)
 refine Finset.prod_ne_zero_iff.mpr fun m N=>?_
 have y:1<=m:=(Zy.mp N).1;have A:(m:J)≠0:=ZL (by omega);have g:=G.fJ m y
 have f:∀ u:J,(m:J)^2-u^2≠0->1-u^2/(m:J)^2≠0:=by
  intro u M h;apply M
  have:(m:J)^2-u^2=(m:J)^2*(1-u^2/(m:J)^2):=by field_simp [A]
  rw [this,h,XA]
 exact Xp (Xp (Xp (f _ g.1) (f _ g.2.1))
  (f _ g.2.2.1)) (f _ g.2.2.2)
lemma K6 (m a v d:J) :Differentiable J (fun b:J=>y6 m b a v d):=by unfold y6;fun_prop
lemma z8 (m a v d:J) :Differentiable J (fun b:J=>y3 m b a v d):=by unfold y3;fun_prop
lemma un {f g h:D} (p:f8 f g h) :DifferentiableOn J (fun b=>∑' k:ℕ,M1 (k+1) b f g h) {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have d:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD;intro b hb;obtain ⟨n,t,j⟩:=Metric.isOpen_iff.mp d b hb;set V:=ball b n;have a:V ⊆ S:=j;set R:D:=1+(‖b‖+n);have i:Summable (fun k:ℕ=>(10:D)^17*R^12*(((k+1:ℕ):D)^19*(1/64:D)^(k+1))):=by have l:=(summable_nat_add_iff 1).mpr (summable_pow_mul_geom 19 (by norm_num:(0:D)<=1/64) (by norm_num));exact l.mul_left _
 have e:DifferentiableOn J (fun z=>∑' k:ℕ,M1 (k+1) z f g h) V:=by
  refine qT isOpen_ball _ _ i (fun k=>?_) (fun k z s=>?_)
  · unfold M1
    exact ((yD p (k+1) (by omega)).mono a).mul
     (K6 _ _ _ _).differentiableOn |>.div_const _
  · have q : |z.re| < 11/10:=a s;have l:=zg (k:=k+1) (by omega) (p.fM (ZR q))
    have r:1+‖z‖<=R:=by
     have v:‖z-b‖ < n:=by simpa [V,mem_ball,dist_eq_norm] using s
     have:‖z‖<=‖z-b‖+‖b‖:=by simpa using X8 (z-b) b
     dsimp only [R];linarith
    have m:(1+‖z‖)^12<=R^12:=X0 (by positivity) r 12
    calc ‖M1 (k+1) z f g h‖
      <=(10:D)^17*((k+1:ℕ):D)^19*(1/64:D)^(k+1)*(1+‖z‖)^12:=l
     _<=(10:D)^17*((k+1:ℕ):D)^19*(1/64:D)^(k+1)*R^12:=
           ZX m (by positivity)
     _=(10:D)^17*R^12*(((k+1:ℕ):D)^19*(1/64:D)^(k+1)):=by ring
 exact (e.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self t))).differentiableWithinAt
lemma K7 {a d e:D} (j:f8 a d e) :DifferentiableOn J (fun b=>yv b a d e) {b:J | |b.re| < 11/10}:=by
 unfold yv qQ qc qa
 have k:Differentiable J (fun b:J=>
   (π:J)^4*(sinc_pi (qF b a d e)*sinc_pi (qG b a d e)*sinc_pi (qH b a d e)*sinc_pi (ql b a d e))):=by
  have f:Differentiable J (fun b=>qF b a d e):=by unfold qF;fun_prop
  have g:Differentiable J (fun b=>qG b a d e):=by unfold qG;fun_prop
  have h:Differentiable J (fun b=>qH b a d e):=by unfold qH;fun_prop
  have i:Differentiable J (fun b=>ql b a d e):=by unfold ql;fun_prop
  exact (ZC _).mul
   ((((qo.comp f).mul (qo.comp g)).mul
    (qo.comp h)).mul (qo.comp i))
 have l:Differentiable J (fun b:J=>b*(a:J)*(d:J)*(e:J)):=by fun_prop
 have m:Differentiable J (fun b:J=>qY b a d e*qZ b a d e*y0 b a d e*y1 b a d e):=by unfold qY qZ y0 y1;fun_prop
 have n:Differentiable J (fun b:J=>Complex.sin ((π:J)*b)*Complex.sin ((π:J)*(a:J))*Complex.sin ((π:J)*(d:J))*Complex.sin ((π:J)*(e:J))):=by fun_prop
 exact (k.differentiableOn.mul (l.differentiableOn.mul
  ((m.differentiableOn.mul (un j)).sub (ZA 1)))).add
  n.differentiableOn
lemma uQ {a d e:D} (f:f8 a d e) {b:J} (hb : |b.re| <=11/10) :Summable (fun k:ℕ=>M1 (k+1) b a d e):=by
 have hdom:Summable (fun k:ℕ=>(10:D)^17*(1+‖b‖)^12*(((k+1:ℕ):D)^19*(1/64:D)^(k+1))):=
  ((summable_nat_add_iff 1).mpr (summable_pow_mul_geom 19 (by norm_num) (by norm_num))).mul_left _
 refine ZN hdom fun k=>?_
 have h:=zg (k:=k+1) (by omega) (f.fM hb);linarith [show (10:D)^17*((k+1:ℕ):D)^19*(1/64:D)^(k+1)*(1+‖b‖)^12=(10:D)^17*(1+‖b‖)^12*(((k+1:ℕ):D)^19*(1/64:D)^(k+1)) by ring]
lemma MF {a d e:D} (m:f8 a d e) :∀ b:J,-11/10 < b.re->b.re < -9/10->yv (b+2) a d e=yv b a d e:=by
 set U:Set J:={b:J | -11/10 < b.re∧b.re < -9/10}
 have n:IsOpen U:=
  (isOpen_lt ZD E).inter (isOpen_lt E ZD)
 have g:U ⊆ {b:J | |b.re| < 11/10}:=fun b hb=>by
  simp only [U,ZH] at hb ⊢;exact abs_lt.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
 have i:Set.MapsTo (fun b:J=>b+2) U {b:J | |b.re| < 11/10}:=fun b hb=>by
  simp only [U,ZH] at hb;simp only [ZH,add_re,re_ofNat,abs_lt];exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
 have hf_cont:ContinuousOn (fun b=>yv (b+2) a d e) U:=
  (K7 m).continuousOn.comp (continuous_id.add ZD).continuousOn i
 have hg_cont:ContinuousOn (fun b=>yv b a d e) U:=
  (K7 m).continuousOn.mono g
 suffices h:∀ b∈U,yv (b+2) a d e=yv b a d e from fun b y A=>h b ⟨y,A⟩
 refine eq_of_eq_on_im_ne_zero n hf_cont hg_cont fun b hb him=>?_
 have q:=m.fN him;have f : |b.re| <=11/10:=ZR (g hb);have j : |(b+2).re| <=11/10:=ZR (i hb)
 have s:Summable (fun k:ℕ=>a1 (k+1) (b+2) a d e):=
  (uQ m j).mul_left _
 have t:Summable (fun k:ℕ=>a1 (k+1) b a d e):=
  (uQ m f).mul_left _
 have r:(∑' k:ℕ,a1 (k+1) (b+2) a d e)-(∑' k:ℕ,a1 (k+1) b a d e)=-G1 1 b a d e:=
  uv s t (fun k=>Sp (k+1) (by omega) q)
   ((Sk (m.fM f)).comp (tendsto_add_atTop_nat 1))
 have v:=MC q;have p:(∑' k:ℕ,a1 (k+1) (b+2) a d e)+uj (b+2) a d e=(∑' k:ℕ,a1 (k+1) b a d e)+uj b a d e:=by linear_combination r+v
 have l:∀ z:J,qq z a d e≠0->yv z a d e=zh z a d e*((∑' k:ℕ,a1 (k+1) z a d e)+uj z a d e)+Complex.sin ((π:J)*z)*Complex.sin ((π:J)*(a:J))*Complex.sin ((π:J)*(d:J))*Complex.sin ((π:J)*(e:J)):=by intro z x;unfold yv a1 uj;rw [tsum_mul_left,R6];field_simp [x];ring
 rw [l (b+2) q.fw.fB,l b q.fB,uG,p,Sr]
set_option maxHeartbeats 400000 in
lemma uR {r2 r3 r4:D} (F:f8 r2 r3 r4) {d:D} (G:1<=d)
  (x:∀ z:J,‖sinc_pi z‖<=d*rexp (π* |z.im|)) {s t:D} (U:1<= |t|) :
  let w:J:=((s:J)+(t:J)*I)-2*((round (((s:J)+(t:J)*I).re/2):ℤ):J)
  |w.re| <=1∧w.im=t∧‖w‖<=2* |t| ∧1+‖w‖<=4* |t| ∧
  ‖qQ w r2 r3 r4‖<=d^4*rexp (π*(2:D)* |t|)∧
  ‖qc w r2 r3 r4‖<=4* |t| ∧‖qa w r2 r3 r4‖<=(4* |t|)^4:=by
 set z:J:=(s:J)+(t:J)*I;set m:ℤ:=round (z.re/2);set w:J:=z-2*(m:J)
 have l : |w.re| <=1:=by
  have h:=abs_sub_round (z.re/2);have y:w.re=2*(z.re/2-(m:D)):=by simp [w];ring
  rw [y,Xk,Xi (by norm_num:(0:D) < 2)];linarith
 have a:w.im=t:=by simp [w,z]
 have e:‖w‖<=2* |t|:=by have:=Z3 w;rw [a] at this;linarith
 have n:=F.fM (b:=w) (by linarith);have him:=f5.fI (b:=w) (r2:=r2) (r3:=r3) (r4:=r4);have f:=n.fK
 have g:‖qQ w r2 r3 r4‖<=d^4*rexp (π*(2:D)* |t|):=by
  unfold qQ;simp only [X5]
  have p:∀ u:J,|u.im| = |t| / 2->‖sinc_pi u‖<=d*rexp (π*(|t| / 2)):=fun u R=>by
   simpa [R] using x u
  have i : |(t:D)/2| = |t| / 2:=(by rw [abs_div,Xi (by norm_num:(0:D) < 2)]);have j:=ZZ (p _ (by rw [him.2.2.2.2.1,a,i])) (p _ (by rw [him.2.2.2.2.2.1,a,i])) (ZW _) (by positivity);have k:=ZZ (p _ (by rw [him.2.2.2.2.2.2.1,a,i])) (p _ (by rw [him.2.2.2.2.2.2.2,Xl,a,i])) (ZW _) (by positivity);have M:=ZZ j k (by positivity) (by positivity)
  have N:(d*rexp (π*(|t| / 2)))*(d*rexp (π*(|t| / 2)))*((d*rexp (π*(|t| / 2)))*(d*rexp (π*(|t| / 2))))=d^4*rexp (π*(2:D)* |t|):=by
   have:rexp (π*(|t| / 2))^4=rexp (π*(2:D)* |t|):=by rw [← Real.exp_nat_mul];congr 1;ring
   linear_combination d^4*this
  linarith
 have A:‖qc w r2 r3 r4‖<=4* |t|:=by
  unfold qc;simp only [X5];have q:∀ r:D,|r| <=1/30->‖(r:J)‖<=1:=fun r q=>by rw [T,Z];linarith
  have Q:=ZZ e (q r2 n.hr2) (ZW _) (by positivity);have i:=ZZ Q (q r3 n.hr3) (ZW _) (by positivity);have W:=ZZ i (q r4 n.hr4) (ZW _) (by positivity);linarith
 have v:‖qa w r2 r3 r4‖<=(4* |t|)^4:=by
  unfold qa;simp only [X5]
  have j:=ZZ (show ‖qY w r2 r3 r4‖<=4* |t| by linarith [f.2.2.2.2.1])
   (show ‖qZ w r2 r3 r4‖<=4* |t| by linarith [f.2.2.2.2.2.1]) (ZW _) (by positivity)
  have k:=ZZ (show ‖y0 w r2 r3 r4‖<=4* |t| by linarith [f.2.2.2.2.2.2.1])
   (show ‖y1 w r2 r3 r4‖<=4* |t| by linarith [f.2.2.2.2.2.2.2.1]) (ZW _) (by positivity)
  linarith [ZZ j k (by positivity) (by positivity),show (4* |t|)*(4* |t|)*((4* |t|)*(4* |t|))=(4* |t|)^4 by ring]
 exact ⟨l,a,e,by linarith,g,A,v⟩
lemma uo {f:ℕ->J} {C R:D} {a p q:ℕ}
  (g:∀ k:ℕ,‖f k‖<=C*((k+a:ℕ):D)^p*(1/64:D)^(k+a)*R^q) :
  ‖∑' k:ℕ,f k‖<=C*(∑' k:ℕ,(((k+a:ℕ):D)^p*(1/64:D)^(k+a)))*R^q:=by
 have e:Summable (fun k:ℕ=>(((k+a:ℕ):D)^p*(1/64:D)^(k+a))):=
  (summable_nat_add_iff a).mpr (summable_pow_mul_geom p (by norm_num) (by norm_num))
 have hdom:Summable (fun k:ℕ=>C*R^q*(((k+a:ℕ):D)^p*(1/64:D)^(k+a))):=e.mul_left _
 have d:∀ k:ℕ,‖f k‖<=C*R^q*(((k+a:ℕ):D)^p*(1/64:D)^(k+a)):=fun k=>
  (g k).trans_eq (by ring)
 calc ‖∑' k:ℕ,f k‖<=∑' k:ℕ,‖f k‖:=Xv (hdom.of_nonneg_of_le (fun _=>ZW _) d)
  _<=∑' k:ℕ,C*R^q*(((k+a:ℕ):D)^p*(1/64:D)^(k+a)):=
        ZO d (hdom.of_nonneg_of_le (fun _=>ZW _) d) hdom
  _=_:=by rw [tsum_mul_left];ring
lemma MW {a e f:D} (F:f8 a e f) :∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖qV (fun b=>yv b a e f) ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(2:D)* |t|):=by
 obtain ⟨m,v,R⟩:=u0;set g:D:=∑' k:ℕ,(((k+1:ℕ):D)^19*(1/64:D)^(k+1));have y:0<=g:=Xw fun _=>by positivity
 set G:D:=π^4*m^4*(4^5*((10:D)^17*g*4^12+1))+1;refine ⟨G,20,by positivity,fun s _ t l=>?_⟩;obtain ⟨Y,n,_,U,i,W,x⟩:=uR F v R l;set w:J:=((s:J)+(t:J)*I)-2*((round (((s:J)+(t:J)*I).re/2):ℤ):J);change ‖yv w a e f‖<=_;have hs:=F.fM (b:=w) (by linarith)
 have h:‖∑' k:ℕ,M1 (k+1) w a e f‖<=(10:D)^17*g*(4* |t|)^12:=
  uo fun k=>
   (zg (k:=k+1) (by omega) hs).trans
    (ZX (X0 (by positivity) U 12) (by positivity))
 have A:‖Complex.sin ((π:J)*w)*Complex.sin ((π:J)*(a:J))*Complex.sin ((π:J)*(e:J))*Complex.sin ((π:J)*(f:J))‖<=
   |t| ^20*rexp (π*(2:D)* |t|):=by
  simp only [X5];have M:=ux w;rw [n] at M;have p:∀ r:D,‖Complex.sin ((π:J)*(r:J))‖<=1:=fun r=>by simpa using ux (r:J)
  have m3:=ZZ (ZZ (ZZ M (p a) (ZW _) (Zx _).le)
   (p e) (ZW _) (by positivity)) (p f) (ZW _) (by positivity)
  calc _<=rexp (π* |t|):=by linarith
   _<=rexp (π*(2:D)* |t|):=Real.exp_le_exp.mpr (by nlinarith [Zu])
   _<= |t| ^20*rexp (π*(2:D)* |t|):=le_mul_of_one_le_left (Zx _).le (Xe l)
 unfold yv
 have v1:=X8
  ((π:J)^4*qQ w a e f*(qc w a e f*(qa w a e f*(∑' k:ℕ,M1 (k+1) w a e f)-1)))
  (Complex.sin ((π:J)*w)*Complex.sin ((π:J)*(a:J))*Complex.sin ((π:J)*(e:J))*Complex.sin ((π:J)*(f:J)))
 have N:‖(π:J)^4*qQ w a e f*(qc w a e f*(qa w a e f*(∑' k:ℕ,M1 (k+1) w a e f)-1))‖<=(π^4*m^4*(4^5*((10:D)^17*g*4^12+1)))*
    |t| ^20*rexp (π*(2:D)* |t|):=by
  simp only [X5,X6,T,Z,Xi Zu]
  have Q:‖qa w a e f*(∑' k:ℕ,M1 (k+1) w a e f)-1‖<=((10:D)^17*g*4^12+1)*(4* |t|)^4* |t| ^12:=by
   have q:=X9 (qa w a e f*(∑' k:ℕ,M1 (k+1) w a e f)) 1;rw [X5,Xc] at q;have v2:=ZZ x h (ZW _) (by positivity);have v3:(1:D)<=(4* |t|)^4* |t| ^12:=one_le_mul_of_one_le_of_one_le (Xe (by linarith)) (Xe l)
   calc _<=(4* |t|)^4*((10:D)^17*g*(4* |t|)^12)+1:=by linarith
    _=(10:D)^17*g*4^12*((4* |t|)^4* |t| ^12)+1:=by ring
    _<=((10:D)^17*g*4^12+1)*(4* |t|)^4* |t| ^12:=by nlinarith
  have j:‖qc w a e f‖*‖qa w a e f*(∑' k:ℕ,M1 (k+1) w a e f)-1‖<=4^5*((10:D)^17*g*4^12+1)* |t| ^20:=by
   have hm:=ZZ W Q (ZW _) (by positivity)
   calc _<=(4* |t|)*(((10:D)^17*g*4^12+1)*(4* |t|)^4* |t| ^12):=hm
    _=4^5*((10:D)^17*g*4^12+1)* |t| ^17:=by ring
    _<=4^5*((10:D)^17*g*4^12+1)* |t| ^20:=ZX (X4 l (by omega)) (by positivity)
  have m2:=ZZ (ZX i (by positivity:(0:D)<=π^4)) j (by positivity) (by positivity);exact m2.trans_eq (by ring)
 dsimp only [G];linarith [show (π^4*m^4*(4^5*((10:D)^17*g*4^12+1))+1)*
  |t| ^20*rexp (π*(2:D)* |t|)=π^4*m^4*(4^5*((10:D)^17*g*4^12+1))*
   |t| ^20*rexp (π*(2:D)* |t|)+ |t| ^20*rexp (π*(2:D)* |t|) by ring]
lemma SR {a d e:D} (j:Fin 5) :yv (yu a d e j) a d e=0:=by
 have r:(π:J)≠0:=ZK Zv
 fin_cases j
 · simp [yu,yv,qc]
 ·
   dsimp only [yu];set b:J:=((-a-d-e:D):J);have m:qY b a d e=0:=by unfold qY;push_cast [b];ring
   have k:qa b a d e=0:=by unfold qa;rw [m];ring
   have f:qF b a d e=-(e:J):=by unfold qF;push_cast [b];ring
   have g:qG b a d e=-(d:J):=by unfold qG;push_cast [b];ring
   have h:qH b a d e=-(a:J):=by unfold qH;push_cast [b];ring
   have i:ql b a d e=-b:=by unfold ql;push_cast [b];ring
   have l:∀ u:J,sinc_pi (-u)=sinc_pi u:=by
    intro u;by_cases hu:u=0
    · subst hu;simp [sinc_pi]
    · unfold sinc_pi;rw [if_neg (neg_ne_zero.mpr hu),if_neg hu];rw [mul_neg,Complex.sin_neg];field_simp [r,hu]
   unfold yv qQ qc;rw [k,zero_mul,zero_sub,f,g,h,i,l,l,l,l,← qP b,← qP (a:J),← qP (d:J),← qP (e:J)];ring
 ·
   dsimp only [yu];set b:J:=((-a+d+e:D):J);have n:qZ b a d e=0:=by unfold qZ;push_cast [b];ring
   have k:qa b a d e=0:=by unfold qa;rw [n];ring
   have f:qF b a d e=(d:J):=by unfold qF;push_cast [b];ring
   have g:qG b a d e=(e:J):=by unfold qG;push_cast [b];ring
   have h:qH b a d e=b:=by unfold qH;push_cast [b];ring
   have i:ql b a d e=(a:J):=by unfold ql;push_cast [b];ring
   unfold yv qQ qc;rw [k,zero_mul,zero_sub,f,g,h,i,← qP b,← qP (a:J),← qP (d:J),← qP (e:J)];ring
 ·
   dsimp only [yu];set b:J:=((a-d+e:D):J);have p:y0 b a d e=0:=by unfold y0;push_cast [b];ring
   have k:qa b a d e=0:=by unfold qa;rw [p];ring
   have f:qF b a d e=(a:J):=by unfold qF;push_cast [b];ring
   have g:qG b a d e=b:=by unfold qG;push_cast [b];ring
   have h:qH b a d e=(e:J):=by unfold qH;push_cast [b];ring
   have i:ql b a d e=(d:J):=by unfold ql;push_cast [b];ring
   unfold yv qQ qc;rw [k,zero_mul,zero_sub,f,g,h,i,← qP b,← qP (a:J),← qP (d:J),← qP (e:J)];ring
 ·
   dsimp only [yu];set b:J:=((a+d-e:D):J);have q:y1 b a d e=0:=by unfold y1;push_cast [b];ring
   have k:qa b a d e=0:=by unfold qa;rw [q];ring
   have f:qF b a d e=b:=by unfold qF;push_cast [b];ring
   have g:qG b a d e=(a:J):=by unfold qG;push_cast [b];ring
   have h:qH b a d e=(d:J):=by unfold qH;push_cast [b];ring
   have i:ql b a d e=(e:J):=by unfold ql;push_cast [b];ring
   unfold yv qQ qc;rw [k,zero_mul,zero_sub,f,g,h,i,← qP b,← qP (a:J),← qP (d:J),← qP (e:J)];ring
lemma ug {f g h:D} (a:f8 f g h) {b:J} (hb : |b.re| < 11/10) :yv b f g h=0:=by
 have d:=MF a
 have i:=Kv
  (yQ (K7 a) d)
  (yC _) 2 (MW a)
  (yu f g h) a.fO fun j=>by
   have e : |(yu f g h j).re| < 11/10:=by
    have k:=a.fP;have l:=a.fQ;have m:=a.fS;have n:=a.fT
    fin_cases j <;> (simp only [yu,ofReal_re,abs_lt];constructor <;> linarith)
   rw [qr d e];exact SR j
 rw [← qr (F:=fun b=>yv b f g h) d hb];exact i b
lemma Sl {r2 r3 r4:D} (g:f8 r2 r3 r4) :qa 1 r2 r3 r4*M1 1 1 r2 r3 r4=1∧qa (-1) r2 r3 r4*M1 1 (-1) r2 r3 r4=1:=by
 have v:∀ a:J,a=1∨a=-1->qa a r2 r3 r4*M1 1 a r2 r3 r4=1:=by
  intro a i;have x : |a.re| < 11/10:=by rcases i with rfl | rfl <;> norm_num
  have m:=ug g x
  have s:Complex.sin ((π:J)*a)=0:=by
   rcases i with rfl | rfl
   · simp [Complex.sin_pi]
   · simp [Complex.sin_pi]
  have n:qc a r2 r3 r4≠0:=by
   unfold qc;have y:a≠0:=by rcases i with rfl | rfl <;> norm_num
   have A:(r2:J)≠0:=ZK (ne_of_gt g.fP);have Q:(r3:J)≠0:=ZK (by linarith [g.fP,g.fQ]);have R:(r4:J)≠0:=ZK (by linarith [g.fP,g.fQ,g.fS]);exact Xp (Xp (Xp y A) Q) R
  have p:qQ a r2 r3 r4≠0:=by
   have U:=g.fM (ZR x);have d:=U.fH;have him:=f5.fI (b:=a) (r2:=r2) (r3:=r3) (r4:=r4);have e:a.im=0:=by rcases i with rfl | rfl <;> simp
   have f:∀ u:J,|u.re| <=3/5->u.im=0->‖u‖ < 1:=by intro u W N;have F:=Z3 u;rw [N,abs_zero,XC] at F;linarith
   unfold qQ
   exact Xp (Xp (Xp
     (qI (f _ d.1 (by rw [him.2.2.2.2.1,e];ring)))
     (qI (f _ d.2.1 (by rw [him.2.2.2.2.2.1,e];ring))))
     (qI (f _ d.2.2.1 (by rw [him.2.2.2.2.2.2.1,e];ring))))
     (qI (f _ d.2.2.2 (by rw [him.2.2.2.2.2.2.2,e];ring)))
  have G:(π:J)^4≠0:=Xq 4 (ZK Zv);unfold yv at m;rw [s,zero_mul,zero_mul,zero_mul,XC] at m
  have q:qa a r2 r3 r4*(∑' k:ℕ,M1 (k+1) a r2 r3 r4)-1=0:=by
   rcases mul_eq_zero.mp m with h | h
   · exact absurd h (Xp G p)
   · rcases mul_eq_zero.mp h with F | A
     · exact absurd F n
     · exact A
  have l:(∑' k:ℕ,M1 (k+1) a r2 r3 r4)=M1 1 a r2 r3 r4:=by
   rw [tsum_eq_single 0];intro k Y;unfold M1 qh;have t:1∈Icc 1 (k+1-1):=Zy.mpr ⟨le_rfl,by omega⟩;have M:a^2=1:=by rcases i with rfl | rfl <;> ring
   have r:(∏ j∈Icc 1 (k+1-1),(1 - a^2/(j:J)^2)*(1-(r2:J)^2/(j:J)^2)*(1-(r3:J)^2/(j:J)^2)*(1-(r4:J)^2/(j:J)^2)*(1-(qY a r2 r3 r4)^2/(j:J)^2)*(1-(qZ a r2 r3 r4)^2/(j:J)^2)*(1-(y0 a r2 r3 r4)^2/(j:J)^2)*(1-(y1 a r2 r3 r4)^2/(j:J)^2))=0:=
     Finset.prod_eq_zero t (by simp [M])
   rw [r];simp
  rw [l] at q;exact sub_eq_zero.mp q
 exact ⟨v 1 (Or.inl rfl),v (-1) (Or.inr rfl)⟩
def yP (b t2 t3 t4:J):J:=
 -4*KC 1-4/(4*(1:J)-1)-16/(1:J) - q0 (1:D) t2-q0 (1:D) t3-q0 (1:D) t4 - q0 (1:D) (qY b t2 t3 t4)-q0 (1:D) (qZ b t2 t3 t4) - q0 (1:D) (y0 b t2 t3 t4)-q0 (1:D) (y1 b t2 t3 t4)+2*(q0 ((2*1+1:ℕ):D) (qF b t2 t3 t4)+q0 ((2*1+1:ℕ):D) (qG b t2 t3 t4)+q0 ((2*1+1:ℕ):D) (qH b t2 t3 t4)+q0 ((2*1+1:ℕ):D) (ql b t2 t3 t4))
def K8 (b t2 t3 t4:J):J:=
 (-(1/4:J))*(qh 1 b t2 t3 t4/(262144*(1:J)^9))*(y6 (2*(1:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4)*yP b t2 t3 t4+2*y3 (2*(1:J)-1) b (q1 t2 t3 t4) (q9 t2 t3 t4) (q6 t2 t3 t4))
def u8 (b t2 t3 t4:J):J:=
 qa b t2 t3 t4*M1 1 b t2 t3 t4-1
def Rr (r2 r3 r4:D) (b:J):J:=
 -dslope (dslope (fun z=>u8 z r2 r3 r4) 1) (-1) b
def y9 (b:J) (r2 r3 r4:D):J:=
 (π:J)^4*qQ b r2 r3 r4*(qc b r2 r3 r4*qa b r2 r3 r4*(K8 b r2 r3 r4+∑' k:ℕ,qd (k+2) b r2 r3 r4)+(1/4:J)*qc b r2 r3 r4*(u8 b r2 r3 r4*q0 2 b+2*b^2*Rr r2 r3 r4 b) - (1/4:J)*qc b r2 r3 r4*(qe r2+qe r3+qe r4-qN (qF b r2 r3 r4) (qG b r2 r3 r4) (qH b r2 r3 r4) (ql b r2 r3 r4)) - (1/4:J)*qa b r2 r3 r4*(qN (qY b r2 r3 r4) (qZ b r2 r3 r4) (y0 b r2 r3 r4) (y1 b r2 r3 r4) - qN (qF b r2 r3 r4) (qG b r2 r3 r4) (qH b r2 r3 r4) (ql b r2 r3 r4)))
lemma RR {a d e:D} (p:f8 a d e) {b:J} (i:b≠1) (f:b≠-1) :Rr a d e b=u8 b a d e/(1-b^2):=by
 have j:=Sl p;have k:u8 1 a d e=0:=sub_eq_zero.mpr j.1;have l:u8 (-1) a d e=0:=sub_eq_zero.mpr j.2;have g:dslope (fun z=>u8 z a d e) 1 (-1)=0:=by rw [dslope_of_ne _ (by norm_num:(-1:J)≠1),slope_def_field,k,l];ring
 unfold Rr;rw [dslope_of_ne _ f,slope_def_field,g,XD,dslope_of_ne _ i,slope_def_field,k,XD];have m:b-1≠0:=sub_ne_zero.mpr i;have n:b - -1≠0:=sub_ne_zero.mpr f;have q:1-b^2≠0:=fun h=>Xp m n (by linear_combination -h);field_simp [m,n,q];ring
lemma KD {a d e:D} (f:f8 a d e) {b:J} (hb : |b.re| <=11/10) :Summable (fun k:ℕ=>qd (k+2) b a d e):=by
 have hdom:Summable (fun k:ℕ=>Kl*(1+‖b‖)^14*(((k+2:ℕ):D)^20*(1/64:D)^(k+2))):=
  ((summable_nat_add_iff 2).mpr (summable_pow_mul_geom 20 (by norm_num) (by norm_num))).mul_left _
 refine ZN hdom fun k=>?_
 have h:=KP (k:=k+2) (by omega) (f.fM hb);linarith [show Kl*((k+2:ℕ):D)^20*(1/64:D)^(k+2)*(1+‖b‖)^14=Kl*(1+‖b‖)^14*(((k+2:ℕ):D)^20*(1/64:D)^(k+2)) by ring]
lemma z5 {d e f:D} (t:f8 d e f) {b:J}
  (hb : |b.re| <=11/10) (q:b≠1) (l:b≠-1) :
  y9 b d e f=(π:J)^4*qQ b d e f*(qc b d e f*qa b d e f*(∑' k:ℕ,qd (k+1) b d e f) - (1/4:J)*qc b d e f*(qN b d e f-qN (qF b d e f) (qG b d e f) (qH b d e f) (ql b d e f)) - (1/4:J)*qa b d e f*(qN (qY b d e f) (qZ b d e f) (y0 b d e f) (y1 b d e f) - qN (qF b d e f) (qG b d e f) (qH b d e f) (ql b d e f))):=by
 have j:Summable (fun k:ℕ=>qd (k+1) b d e f):=
  (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using KD t hb)
 have g:(∑' k:ℕ,qd (k+1) b d e f)=qd 1 b d e f+∑' k:ℕ,qd (k+2) b d e f:=by simpa [Nat.add_assoc] using j.tsum_eq_zero_add
 have i:qe b=q0 2 b+2*b^2/(1-b^2):=by
  have v:∀ n:ℕ,((n:J)+(1:D))^2-b^2≠0:=by
   intro n;have r:((n:J)+(1:D))^2-b^2=((n:J)+1-b)*((n:J)+1+b):=by push_cast;ring
   rw [r]
   cases n with
   | zero=>
     simp only [cast_zero,XB];exact Xp (fun h=>q (by linear_combination -h)) (fun h=>l (by linear_combination h))
   | succ m=>
     have G:(2:D)<=((m+1:ℕ):D)+1:=by push_cast;linarith
     have A:(9/10:D)<=(((m+1:ℕ):J)+1-b).re:=by simp only [sub_re,add_re,natCast_re,one_re];linarith [(abs_le.mp hb).2]
     have F:(9/10:D)<=(((m+1:ℕ):J)+1+b).re:=by simp only [add_re,natCast_re,one_re];linarith [(abs_le.mp hb).1]
     exact Xp (fun h=>by rw [h,zero_re] at A;linarith) (fun h=>by rw [h,zero_re] at F;linarith)
  have h:=KG (a:=1) XL v;unfold qe;have x:(1:D)+1=2:=by norm_num
  rw [x] at h;have p:2*b^2/(((1:D):J)*(((1:D):J)^2-b^2))=2*b^2/(1-b^2):=by push_cast;ring
  rw [p] at h;linear_combination -h
 have y:qm 1 b d e f=yP b d e f-qe b:=by unfold qm yP qe;push_cast;ring
 have s:qd 1 b d e f=K8 b d e f+(1/4:J)*M1 1 b d e f*qe b:=by unfold qd K8 M1;rw [y];ring
 rw [g,s,y9,RR t q l];unfold u8 qN;rw [i];ring
lemma qj {a:D} (l:1<=a) {f:J->J} {S:Set J}
  (i:Differentiable J f) (d:∀ z∈S,|(f z).re| <=a-2/5) :
  DifferentiableOn J (fun z=>q0 a (f z)) S:=by
 intro z g;refine (yc (by linarith) fun n=>?_).comp z (i z) |>.differentiableWithinAt;have e:((n:J)+(a:J))^2-(f z)^2=((n:J)+(a:J)-f z)*((n:J)+(a:J)+f z):=by ring
 rw [e];have j:(2/5:D)<=((n:J)+(a:J)-f z).re:=by simp only [sub_re,add_re,natCast_re,ofReal_re];linarith [(abs_le.mp (d z g)).2,cast_nonneg (α:=D) n]
 have k:(2/5:D)<=((n:J)+(a:J)+f z).re:=by simp only [add_re,natCast_re,ofReal_re];linarith [(abs_le.mp (d z g)).1,cast_nonneg (α:=D) n]
 exact Xp (fun h=>by rw [h,zero_re] at j;linarith) (fun h=>by rw [h,zero_re] at k;linarith)
lemma up {e f g:D} (i:f8 e f g) (k:ℕ) (Q:2<=k) :DifferentiableOn J (fun b=>qm k b e f g) {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have R:(2:D)<=(k:D):=by exact_mod_cast Q
 have h:(1:D)<=((2*k+1:ℕ):D):=by push_cast;linarith
 have t:Differentiable J (fun b=>qF b e f g):=by unfold qF;fun_prop
 have v:Differentiable J (fun b=>qG b e f g):=by unfold qG;fun_prop
 have x:Differentiable J (fun b=>qH b e f g):=by unfold qH;fun_prop
 have y:Differentiable J (fun b=>ql b e f g):=by unfold ql;fun_prop
 have A:Differentiable J (fun b=>qY b e f g):=by unfold qY;fun_prop
 have F:Differentiable J (fun b=>qZ b e f g):=by unfold qZ;fun_prop
 have G:Differentiable J (fun b=>y0 b e f g):=by unfold y0;fun_prop
 have M:Differentiable J (fun b=>y1 b e f g):=by unfold y1;fun_prop
 have N:=qj (a:=(k:D)) (by linarith) differentiable_id (S:=S)
  (fun z d=>by dsimp only [id];linarith [show |z.re| < 11/10 from d])
 have j:=qj (a:=(k:D)) (by linarith) A (S:=S)
  (fun z d=>by linarith [(i.fM (ZR d)).fG.1])
 have l:=qj (a:=(k:D)) (by linarith) F (S:=S)
  (fun z d=>by linarith [(i.fM (ZR d)).fG.2.1])
 have m:=qj (a:=(k:D)) (by linarith) G (S:=S)
  (fun z d=>by linarith [(i.fM (ZR d)).fG.2.2.1])
 have n:=qj (a:=(k:D)) (by linarith) M (S:=S)
  (fun z d=>by linarith [(i.fM (ZR d)).fG.2.2.2])
 have p:=qj (a:=((2*k+1:ℕ):D)) h t (S:=S)
  (fun z d=>by push_cast;linarith [(i.fM (ZR d)).fH.1])
 have q:=qj (a:=((2*k+1:ℕ):D)) h v (S:=S)
  (fun z d=>by push_cast;linarith [(i.fM (ZR d)).fH.2.1])
 have r:=qj (a:=((2*k+1:ℕ):D)) h x (S:=S)
  (fun z d=>by push_cast;linarith [(i.fM (ZR d)).fH.2.2.1])
 have s:=qj (a:=((2*k+1:ℕ):D)) h y (S:=S)
  (fun z d=>by push_cast;linarith [(i.fM (ZR d)).fH.2.2.2])
 unfold qm
 exact ((((((((((ZA _).sub N).sub (ZA _)).sub
  (ZA _)).sub (ZA _)).sub j).sub l).sub m).sub n).add
  ((ZA _).mul (((p.add q).add r).add s)))
lemma zE {f g h:D} (j:f8 f g h) :DifferentiableOn J (fun b=>∑' k:ℕ,qd (k+2) b f g h) {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have d:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD;intro b hb;obtain ⟨m,r,a⟩:=Metric.isOpen_iff.mp d b hb;set V:=ball b m;set R:D:=1+(‖b‖+m)
 have i:Summable (fun k:ℕ=>Kl*R^14*(((k+2:ℕ):D)^20*(1/64:D)^(k+2))):=
  ((summable_nat_add_iff 2).mpr (summable_pow_mul_geom 20 (by norm_num) (by norm_num))).mul_left _
 have e:DifferentiableOn J (fun z=>∑' k:ℕ,qd (k+2) z f g h) V:=by
  refine qT isOpen_ball _ _ i (fun k=>?_) (fun k z q=>?_)
  · unfold qd
    exact ((ZA _).mul (((yD j (k+2) (by omega)).mono a).div_const _)).mul
     (((K6 _ _ _ _).differentiableOn.mul
      ((up j (k+2) (by omega)).mono a)).add
      ((ZA _).mul (z8 _ _ _ _).differentiableOn))
  · have n : |z.re| < 11/10:=a q;have t:=KP (k:=k+2) (by omega) (j.fM (ZR n))
    have p:1+‖z‖<=R:=by
     have s:‖z-b‖ < m:=by simpa [V,mem_ball,dist_eq_norm] using q
     have:‖z‖<=‖z-b‖+‖b‖:=by simpa using X8 (z-b) b
     dsimp only [R];linarith
    have l:(1+‖z‖)^14<=R^14:=X0 (by positivity) p 14;have v:=MD
    calc ‖qd (k+2) z f g h‖
      <=Kl*((k+2:ℕ):D)^20*(1/64:D)^(k+2)*(1+‖z‖)^14:=t
     _<=Kl*((k+2:ℕ):D)^20*(1/64:D)^(k+2)*R^14:=
           ZX l (by positivity)
     _=Kl*R^14*(((k+2:ℕ):D)^20*(1/64:D)^(k+2)):=by ring
 exact (e.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self r))).differentiableWithinAt
lemma Ka {e g h:D} (j:f8 e g h) :DifferentiableOn J (fun b=>y9 b e g h) {b:J | |b.re| < 11/10}:=by
 set S:Set J:={b:J | |b.re| < 11/10};have l:IsOpen S:=isOpen_lt (continuous_abs.comp E) ZD;have r:Differentiable J (fun b=>qF b e g h):=by unfold qF;fun_prop
 have s:Differentiable J (fun b=>qG b e g h):=by unfold qG;fun_prop
 have t:Differentiable J (fun b=>qH b e g h):=by unfold qH;fun_prop
 have v:Differentiable J (fun b=>ql b e g h):=by unfold ql;fun_prop
 have v4:Differentiable J (fun b=>qY b e g h):=by unfold qY;fun_prop
 have v5:Differentiable J (fun b=>qZ b e g h):=by unfold qZ;fun_prop
 have v6:Differentiable J (fun b=>y0 b e g h):=by unfold y0;fun_prop
 have v7:Differentiable J (fun b=>y1 b e g h):=by unfold y1;fun_prop
 have d:∀ (f:J->J),Differentiable J f->(∀ z∈S,|(f z).re| <=3/5)->DifferentiableOn J (fun z=>qe (f z)) S:=fun f hf va=>
  qj (a:=1) le_rfl hf (fun z i=>by linarith [va z i])
 have m:=d _ v4 fun z i=>(j.fM (ZR i)).fG.1;have n:=d _ v5 fun z i=>(j.fM (ZR i)).fG.2.1;have p:=d _ v6 fun z i=>(j.fM (ZR i)).fG.2.2.1;have q:=d _ v7 fun z i=>(j.fM (ZR i)).fG.2.2.2;have G:=d _ r fun z i=>(j.fM (ZR i)).fH.1;have M:=d _ s fun z i=>(j.fM (ZR i)).fH.2.1;have N:=d _ t fun z i=>(j.fM (ZR i)).fH.2.2.1;have Q:=d _ v fun z i=>(j.fM (ZR i)).fH.2.2.2
 have R:=qj (a:=((2*1+1:ℕ):D)) (by norm_num) r (S:=S)
  fun z i=>by norm_num;linarith [(j.fM (ZR i)).fH.1]
 have U:=qj (a:=((2*1+1:ℕ):D)) (by norm_num) s (S:=S)
  fun z i=>by norm_num;linarith [(j.fM (ZR i)).fH.2.1]
 have W:=qj (a:=((2*1+1:ℕ):D)) (by norm_num) t (S:=S)
  fun z i=>by norm_num;linarith [(j.fM (ZR i)).fH.2.2.1]
 have Y:=qj (a:=((2*1+1:ℕ):D)) (by norm_num) v (S:=S)
  fun z i=>by norm_num;linarith [(j.fM (ZR i)).fH.2.2.2]
 have y:DifferentiableOn J (fun b=>yP b e g h) S:=by
  unfold yP
  exact (((((((ZA _).sub m).sub n).sub p).sub q).add
   ((ZA _).mul (((R.add U).add W).add Y))))
 have A:DifferentiableOn J (fun b=>K8 b e g h) S:=by
  unfold K8
  exact ((ZA _).mul ((yD j 1 le_rfl).div_const _)).mul
   (((K6 _ _ _ _).differentiableOn.mul y).add
    ((ZA _).mul (z8 _ _ _ _).differentiableOn))
 have k:DifferentiableOn J (fun b=>u8 b e g h) S:=by
  unfold u8 M1;have v9:Differentiable J (fun b=>qa b e g h):=by unfold qa qY qZ y0 y1;fun_prop
  exact (v9.differentiableOn.mul (((yD j 1 le_rfl).mul
   (K6 _ _ _ _).differentiableOn).div_const _)).sub (ZA 1)
 have F:DifferentiableOn J (Rr e g h) S:=by
  unfold Rr
  have h1:DifferentiableOn J (dslope (fun z=>u8 z e g h) 1) S:=
   (Complex.differentiableOn_dslope (l.mem_nhds (by simp [S];norm_num))).mpr k
  have h2:DifferentiableOn J (dslope (dslope (fun z=>u8 z e g h) 1) (-1)) S:=
   (Complex.differentiableOn_dslope (l.mem_nhds (by simp [S];norm_num))).mpr h1
  exact h2.neg
 have v2:DifferentiableOn J (q0 2) S:=
  qj (a:=2) (by norm_num) differentiable_id (S:=S)
   fun z i=>by linarith [show |z.re| < 11/10 from i]
 have v8:Differentiable J (fun b=>(π:J)^4*qQ b e g h):=by
  unfold qQ
  exact (ZC _).mul
   ((((qo.comp r).mul (qo.comp s)).mul
    (qo.comp t)).mul (qo.comp v))
 have v0:Differentiable J (fun b=>qc b e g h):=by unfold qc;fun_prop
 have v1:Differentiable J (fun b=>qa b e g h):=by unfold qa qY qZ y0 y1;fun_prop
 have x:DifferentiableOn J (fun b=>qN (qF b e g h) (qG b e g h) (qH b e g h) (ql b e g h)) S:=
  ((G.add M).add N).add Q
 have v3:DifferentiableOn J (fun b=>qN (qY b e g h) (qZ b e g h) (y0 b e g h) (y1 b e g h)) S:=
  ((m.add n).add p).add q
 unfold y9
 refine v8.differentiableOn.mul ?_
 refine ((((v0.differentiableOn.mul v1.differentiableOn).mul
  (A.add (zE j))).add
  (((ZA _).mul v0.differentiableOn).mul
   ((k.mul v2).add (((ZA _).mul (ZB.pow 2)).mul F)))).sub
  (((ZA _).mul v0.differentiableOn).mul ((ZA _).sub x))).sub
  (((ZA _).mul v1.differentiableOn).mul (v3.sub x))
lemma MX {a d e:D} (l:f8 a d e) :∀ b:J,-11/10 < b.re->b.re < -9/10->y9 (b+2) a d e=y9 b a d e:=by
 set U:Set J:={b:J | -11/10 < b.re∧b.re < -9/10}
 have n:IsOpen U:=
  (isOpen_lt ZD E).inter (isOpen_lt E ZD)
 have i:U ⊆ {b:J | |b.re| < 11/10}:=fun b hb=>by
  simp only [U,ZH] at hb ⊢;exact abs_lt.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
 have j:Set.MapsTo (fun b:J=>b+2) U {b:J | |b.re| < 11/10}:=fun b hb=>by
  simp only [U,ZH] at hb;simp only [ZH,add_re,re_ofNat,abs_lt];exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
 have hf_cont:ContinuousOn (fun b=>y9 (b+2) a d e) U:=
  (Ka l).continuousOn.comp (continuous_id.add ZD).continuousOn j
 have hg_cont:ContinuousOn (fun b=>y9 b a d e) U:=
  (Ka l).continuousOn.mono i
 suffices h:∀ b∈U,y9 (b+2) a d e=y9 b a d e from fun b M N=>h b ⟨M,N⟩
 refine eq_of_eq_on_im_ne_zero n hf_cont hg_cont fun b hb him=>?_
 have t:=l.fN him;have f : |b.re| <=11/10:=ZR (i hb);have g : |(b+2).re| <=11/10:=ZR (j hb)
 have p:Summable (fun k:ℕ=>qd (k+1) (b+2) a d e):=
  (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using KD l g)
 have q:Summable (fun k:ℕ=>qd (k+1) b a d e):=
  (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using KD l f)
 have v:(∑' k:ℕ,ze (k+1) (b+2) a d e)-(∑' k:ℕ,ze (k+1) b a d e)=-zf 1 b a d e:=
  uv (p.mul_left _) (q.mul_left _)
   (fun k=>MV (k+1) (by omega) t)
   ((ME (l.fM f)).comp (tendsto_add_atTop_nat 1))
 have x:=Sh t;have r:(∑' k:ℕ,ze (k+1) (b+2) a d e)-ud (b+2) a d e=(∑' k:ℕ,ze (k+1) b a d e)-ud b a d e:=by linear_combination v-x
 have m:∀ z:J,|z.re| <=11/10->z.im≠0->qq z a d e≠0->y9 z a d e=zh z a d e*((∑' k:ℕ,ze (k+1) z a d e)-ud z a d e):=by
  intro z G s A;have F:z≠1:=fun h=>s (by rw [h];simp)
  have y:z≠-1:=fun h=>s (by rw [h];simp)
  rw [z5 l G F y,R6];unfold ze ud;rw [tsum_mul_left];field_simp [A];ring
 rw [m (b+2) g (by simpa using him) t.fw.fB,m b f him t.fB,uG,r]
set_option maxHeartbeats 600000 in
lemma Re {e f g:D} (hg:f8 e f g) :∃ C:D,∃ d:ℕ,0<=C∧∀ s∈Set.Icc (0:D) 2,∀ t:D,1<= |t| ->‖qV (fun b=>y9 b e f g) ((s:J)+(t:J)*I)‖<=C* |t| ^d*rexp (π*(2:D)* |t|):=by
 obtain ⟨Cs,vG,vY⟩:=u0;set ve:D:=∑' k:ℕ,(((k+2:ℕ):D)^20*(1/64:D)^(k+2));have vH:0<=ve:=Xw fun _=>by positivity
 have v5:=yG;have we:=MD;set F:D:=(1/4:D)*50*((10:D)^15*(180+16*qy)+2*(10:D)^19);set v:D:=Kl*ve*4^14;set p:D:=4^4*(10:D)^17*4^12+1;set vf:D:=4^5*(F*4^14+v)+p*(qy*4+8)+(7*qy*16+4^4*8*qy*16);refine ⟨π^4*Cs^4*vf,25,by positivity,fun s _ t ht=>?_⟩;obtain ⟨w0,U,Q,vw,vd,vZ,vq⟩:=uR hg vG vY ht;set w:J:=((s:J)+(t:J)*I)-2*((round (((s:J)+(t:J)*I).re/2):ℤ):J);have q:=hg.fM (b:=w) (by linarith);have m:=q.fK;have G:=q.fG;have n:=q.fH;change ‖y9 w e f g‖<=_
 have l:∀ a:D,1<=a->∀ u:J,|u.re| <=3/5->‖u‖<=4* |t| ->‖q0 a u‖<=qy*(4* |t|)^2:=fun a ha u wh vS=>
  (norm_PsiShift_le_of_re ha (u:=u) (by linarith)).trans (ZX (X0 (ZW _) vS 2) v5)
 have v9:‖q0 2 w‖<=qy*(2* |t|)^2:=
  (norm_PsiShift_le_of_re (a:=2) (by norm_num) (u:=w) (by linarith)).trans
   (ZX (X0 (ZW _) Q 2) v5)
 have j:∀ {x y:J} {A B:D},‖x‖<=A->‖y‖<=B->‖x+y‖<=A+B∧‖x-y‖<=A+B:=
  fun hx hy=>⟨(X8 _ _).trans (ZT hx hy),(X9 _ _).trans (ZT hx hy)⟩
 set vg:=qN (qF w e f g) (qG w e f g) (qH w e f g) (ql w e f g);set v6:=qN (qY w e f g) (qZ w e f g) (y0 w e f g) (y1 w e f g);set Pr:=qe e+qe f+qe g;set W:=qc w e f g;set N:=qa w e f g
 have R:∀ a:D,1<=a->∀ u1 u2 u3 u4:J,
   |u1.re| <=3/5-> |u2.re| <=3/5-> |u3.re| <=3/5-> |u4.re| <=3/5->
   ‖u1‖<=4* |t| ->‖u2‖<=4* |t| ->‖u3‖<=4* |t| ->‖u4‖<=4* |t| ->
   ‖q0 a u1+q0 a u2+q0 a u3+q0 a u4‖<=4*qy*(4* |t|)^2:=
  fun a ha u1 u2 u3 u4 r1 vV vW vX n1 n2 n3 n4=>by
   have s3:=(j (j (j (l a ha u1 r1 n1) (l a ha u2 vV n2)).1 (l a ha u3 vW n3)).1 (l a ha u4 vX n4)).1;linarith
 have v7:‖vg‖<=4*qy*(4* |t|)^2:=
  R 1 le_rfl _ _ _ _ n.1 n.2.1 n.2.2.1 n.2.2.2
   (by linarith [m.2.2.2.2.2.2.2.2.1]) (by linarith [m.2.2.2.2.2.2.2.2.2.1])
   (by linarith [m.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [m.2.2.2.2.2.2.2.2.2.2.2])
 have v8:‖v6‖<=4*qy*(4* |t|)^2:=
  R 1 le_rfl _ _ _ _ G.1 G.2.1 G.2.2.1 G.2.2.2
   (by linarith [m.2.2.2.2.1]) (by linarith [m.2.2.2.2.2.1])
   (by linarith [m.2.2.2.2.2.2.1]) (by linarith [m.2.2.2.2.2.2.2.1])
 have vv:‖Pr‖<=3*qy*(4* |t|)^2:=by
  have s2:=(j (j (l 1 le_rfl (e:J) (by simp;linarith [q.hr2]) (by linarith [m.2.1]))
   (l 1 le_rfl (f:J) (by simp;linarith [q.hr3]) (by linarith [m.2.2.1]))).1
   (l 1 le_rfl (g:J) (by simp;linarith [q.hr4]) (by linarith [m.2.2.2.1]))).1
  dsimp only [Pr];unfold qe;linarith
 have vr:‖yP w e f g‖<=(180+16*qy)*(4* |t|)^2:=by
  have vy:‖-4*KC 1-4/(4*(1:J)-1)-16/(1:J)‖<=180:=by unfold KC yj;rw [show Icc 1 (2*1)={1,2} by decide,show Icc 1 1={1} by decide,show Icc 1 (4*1)={1,2,3,4} by decide];norm_num
  set v1:=q0 ((2*1+1:ℕ):D) (qF w e f g)+q0 ((2*1+1:ℕ):D) (qG w e f g)+q0 ((2*1+1:ℕ):D) (qH w e f g)+q0 ((2*1+1:ℕ):D) (ql w e f g)
  have vI:‖(2:J)*v1‖<=8*(qy*(4* |t|)^2):=by
   rw [X5,XP]
   linarith [R ((2*1+1:ℕ):D) (by norm_num) _ _ _ _ n.1 n.2.1 n.2.2.1 n.2.2.2
    (by linarith [m.2.2.2.2.2.2.2.2.1]) (by linarith [m.2.2.2.2.2.2.2.2.2.1])
    (by
      linarith [m.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [m.2.2.2.2.2.2.2.2.2.2.2])]
  rw [show yP w e f g=((-4*KC 1-4/(4*(1:J)-1)-16/(1:J))-Pr-v6)+2*v1 by
   dsimp only [Pr,v6,v1];unfold yP qN qe;ring]
  have w1:=(j (j (j vy vv).2 v8).2 vI).1;have w2:(1:D)<=(4* |t|)^2:=Xe (by linarith);have wf:0<=qy*(4* |t|)^2:=by positivity
  linarith [show (180+16*qy)*(4* |t|)^2=180*(4* |t|)^2+16*(qy*(4* |t|)^2) by ring]
 have v2:(1+‖w‖)^12<=(4* |t|)^12:=X0 (by positivity) vw 12
 have vi:‖K8 w e f g‖<=F*(4* |t|)^14:=by
  have hr:∀ r:D,|r| <=1/30->‖(r:J)‖<=1:=fun r hr=>by rw [T,Z];linarith
  set PC:=y6 (2*(1:J)-1) w (q1 e f g) (q9 e f g) (q6 e f g);set Y:=y3 (2*(1:J)-1) w (q1 e f g) (q9 e f g) (q6 e f g);have vt:=yX (k:=1) le_rfl q;have vJ:=KY 1 le_rfl w e f g (hr _ q.hr2) (hr _ q.hr3) (hr _ q.hr4) (2*(1:J)-1) (by norm_num);have vu:=ul 1 le_rfl w e f g (hr _ q.hr2) (hr _ q.hr3) (hr _ q.hr4);have vz:‖qh 1 w e f g/(262144*(1:J)^9)‖<=50:=by rw [X7,X5,X6,Xc,one_pow,XE,XU];norm_num at vt;exact Xg (by norm_num) (by norm_num) (by linarith)
  have vA:‖PC‖<=(10:D)^15*(4* |t|)^12:=
   vJ.trans (by simp only [cast_one,one_pow,XE];exact ZX v2 (by positivity))
  have vK:‖Y‖<=(10:D)^19*(4* |t|)^14:=
   (by simpa only [cast_one] using vu:‖Y‖<=(10:D)^19*((1:ℕ):D)^13*(1+‖w‖)^12).trans
    (by simp only [cast_one,one_pow,XE];exact ZX (v2.trans (X4 (by linarith) (by omega))) (by positivity))
  unfold K8;rw [X5,X5,Xb,XV];have vB:=X8 (PC*yP w e f g) (2*Y);rw [X5,X5,XP] at vB;have vj:‖PC*yP w e f g+2*Y‖<=((10:D)^15*(180+16*qy)+2*(10:D)^19)*(4* |t|)^14:=by have wg:=ZZ vA vr (ZW _) (by positivity);linarith [show ((10:D)^15*(4* |t|)^12)*((180+16*qy)*(4* |t|)^2)+2*((10:D)^19*(4* |t|)^14)=((10:D)^15*(180+16*qy)+2*(10:D)^19)*(4* |t|)^14 by ring]
  have vC:=ZZ vz vj (ZW _) (by positivity);dsimp only [F,PC,Y] at vC ⊢;linarith
 have v4:‖∑' k:ℕ,qd (k+2) w e f g‖<=v* |t| ^14:=
  (uo fun k=>
   (KP (k:=k+2) (by omega) q).trans
    (ZX (X0 (by positivity) vw 14) (by positivity))).trans_eq (by dsimp only [v,ve];ring)
 have vk:‖u8 w e f g‖<=p* |t| ^16:=by
  unfold u8;have h1:=X9 (N*M1 1 w e f g) 1;rw [X5,Xc] at h1;have vD:‖M1 1 w e f g‖<=(10:D)^17*(4* |t|)^12:=by have vL:=zg (k:=1) le_rfl q;simp only [cast_one,one_pow,XE,pow_one] at vL;linarith [ZX v2 (show (0:D)<=(10:D)^17 by positivity),show (0:D)<=(10:D)^17*(1+‖w‖)^12 by positivity]
  have hm:=ZZ vq vD (ZW _) (by positivity);have w4:(1:D)<= |t| ^16:=Xe ht;dsimp only [p];linarith [show (4* |t|)^4*((10:D)^17*(4* |t|)^12)=(4^4*(10:D)^17*4^12)* |t| ^16 by ring]
 have vE:‖Rr e f g w‖<=p* |t| ^16:=by
  have vl:w.im≠0:=by rw [U];intro h0;rw [h0,abs_zero] at ht;linarith
  rw [RR hg (fun h=>vl (by rw [h];simp)) (fun h=>vl (by rw [h];simp)),X7]
  have vF:(1:D)<=‖1-w^2‖:=by
   rw [show 1-w^2=(1-w)*(1+w) by ring,X5]
   exact one_le_mul_of_one_le_of_one_le
    (le_trans (by rw [← abs_neg,show -(1-w).im=t by simp [U]];exact ht) (Complex.abs_im_le_norm _))
    (le_trans (by rw [show (1+w).im=t by simp [U]];exact ht) (Complex.abs_im_le_norm _))
  exact (Xf (ZW _) vF).trans vk
 have M:∀ (i:ℕ),i<=25-> |t| ^i<= |t| ^25:=fun _ hi=>X4 ht hi;have vM:‖W*N*(K8 w e f g+∑' k:ℕ,qd (k+2) w e f g)‖<=4^5*(F*4^14+v)* |t| ^25:=by rw [X5,X5];have h2:=ZZ (ZZ vZ vq (ZW _) (by positivity)) (j vi v4).1 (ZW _) (by positivity);exact (h2.trans_eq (by ring)).trans (ZX (M 19 (by omega)) (by positivity))
 have vN:‖(1/4:J)*W*(u8 w e f g*q0 2 w+2*w^2*Rr e f g w)‖<=p*(qy*4+8)* |t| ^25:=by
  rw [X5,X5,XV];have ha:‖u8 w e f g*q0 2 w‖<=p*qy*4* |t| ^18:=by rw [X5];exact (ZZ vk v9 (ZW _) (by positivity)).trans_eq (by ring)
  have vO:‖2*w^2*Rr e f g w‖<=p*8* |t| ^18:=by
   rw [X5,X5,X6,XP];have vP:2*‖w‖^2<=8* |t| ^2:=by linarith [X0 (ZW _) Q 2,show (2* |t|)^2=4* |t| ^2 by ring]
   exact (ZZ vP vE (ZW _) (by positivity)).trans_eq (by ring)
  have hm:=ZZ (show (1/4:D)*‖W‖<= |t| by linarith) (j ha vO).1 (ZW _) (by positivity);exact (hm.trans_eq (by ring)).trans (ZX (M 19 (by omega)) (by positivity))
 have vQ:‖(1/4:J)*W*(Pr-vg)‖<=7*qy*16* |t| ^25:=by rw [X5,X5,XV];have hm:=ZZ (show (1/4:D)*‖W‖<= |t| by linarith) (j vv v7).2 (ZW _) (by positivity);exact (hm.trans_eq (by ring)).trans (ZX (M 3 (by omega)) (by positivity))
 have vR:‖(1/4:J)*N*(v6 - vg)‖<=4^4*8*qy*16* |t| ^25:=by rw [X5,X5,XV];have hm:=ZZ (show (1/4:D)*‖N‖<=(4* |t|)^4 by linarith [ZW N]) (j v8 v7).2 (ZW _) (by positivity);exact (hm.trans_eq (by ring)).trans (ZX (M 6 (by omega)) (by positivity))
 have vb:=(j (j (j vM vN).1 vQ).2 vR).2;unfold y9;rw [X5,X5,X6,T,Z,Xi Zu];exact (ZZ (ZX vd (by positivity:(0:D)<=π^4)) vb (ZW _) (by positivity)).trans_eq (by dsimp only [vf];ring)
lemma Rs {d e f:D} (q:f8 d e f) (j:Fin 5) :y9 (yu d e f j) d e f=0:=by
 have p : |(yu d e f j).re| <=1/5:=by
   have Q:=q.fP;have R:=q.fQ;have U:=q.fS;have A:=q.fT
   fin_cases j <;> (simp only [yu,ofReal_re,abs_le];constructor <;> linarith)
 have s:yu d e f j≠1:=fun h=>by
   have:=ZP Complex.re h;simp only [one_re] at this;rw [this] at p;norm_num at p
 have r:yu d e f j≠-1:=fun h=>by
   have:=ZP Complex.re h;simp only [neg_re,one_re] at this;rw [this] at p;norm_num at p
 rw [z5 q (by linarith) s r];have g:∀ u:J,qe (-u)=qe u:=fun u=>qW (a:=1) u
 fin_cases j
 ·
   dsimp only [yu];have F:qc 0 d e f=0:=by simp [qc]
   have G:qY 0 d e f=ql 0 d e f:=by unfold qY ql;ring
   have M:qZ 0 d e f=-qH 0 d e f:=by unfold qZ qH;ring
   have N:y0 0 d e f=-qG 0 d e f:=by unfold y0 qG;ring
   have A:y1 0 d e f=-qF 0 d e f:=by unfold y1 qF;ring
   simp only [ofReal_zero,F,zero_mul,XA,XD,zero_sub];unfold qN;rw [G,M,N,A,g,g,g];ring
 ·
   dsimp only [yu];set b:J:=((-d-e-f:D):J);have t:qY b d e f=0:=by unfold qY;push_cast [b];ring
   have n:qa b d e f=0:=by unfold qa;rw [t];ring
   have i:qF b d e f=-(f:J):=by unfold qF;push_cast [b];ring
   have k:qG b d e f=-(e:J):=by unfold qG;push_cast [b];ring
   have l:qH b d e f=-(d:J):=by unfold qH;push_cast [b];ring
   have m:ql b d e f=-b:=by unfold ql;push_cast [b];ring
   rw [n,XA,zero_mul,i,k,l,m];unfold qN;rw [g,g,g,g];ring
 ·
   dsimp only [yu];set b:J:=((-d+e+f:D):J);have v:qZ b d e f=0:=by unfold qZ;push_cast [b];ring
   have n:qa b d e f=0:=by unfold qa;rw [v];ring
   have i:qF b d e f=(e:J):=by unfold qF;push_cast [b];ring
   have k:qG b d e f=(f:J):=by unfold qG;push_cast [b];ring
   have l:qH b d e f=b:=by unfold qH;push_cast [b];ring
   have m:ql b d e f=(d:J):=by unfold ql;push_cast [b];ring
   rw [n,XA,zero_mul,i,k,l,m];unfold qN;ring
 ·
   dsimp only [yu];set b:J:=((d-e+f:D):J);have x:y0 b d e f=0:=by unfold y0;push_cast [b];ring
   have n:qa b d e f=0:=by unfold qa;rw [x];ring
   have i:qF b d e f=(d:J):=by unfold qF;push_cast [b];ring
   have k:qG b d e f=b:=by unfold qG;push_cast [b];ring
   have l:qH b d e f=(f:J):=by unfold qH;push_cast [b];ring
   have m:ql b d e f=(e:J):=by unfold ql;push_cast [b];ring
   rw [n,XA,zero_mul,i,k,l,m];unfold qN;ring
 ·
   dsimp only [yu];set b:J:=((d+e-f:D):J);have y:y1 b d e f=0:=by unfold y1;push_cast [b];ring
   have n:qa b d e f=0:=by unfold qa;rw [y];ring
   have i:qF b d e f=b:=by unfold qF;push_cast [b];ring
   have k:qG b d e f=(d:J):=by unfold qG;push_cast [b];ring
   have l:qH b d e f=(e:J):=by unfold qH;push_cast [b];ring
   have m:ql b d e f=(f:J):=by unfold ql;push_cast [b];ring
   rw [n,XA,zero_mul,i,k,l,m];unfold qN;ring
lemma MY {f g h:D} (a:f8 f g h) {b:J} (hb : |b.re| < 11/10) :y9 b f g h=0:=by
 have d:=MX a
 have i:=Kv
  (yQ (Ka a) d)
  (yC _) 2 (Re a)
  (yu f g h) a.fO fun j=>by
   have e : |(yu f g h j).re| < 11/10:=by
    have k:=a.fP;have l:=a.fQ;have m:=a.fS;have n:=a.fT
    fin_cases j <;> (simp only [yu,ofReal_re,abs_lt];constructor <;> linarith)
   rw [qr d e];exact Rs a j
 rw [← qr (F:=fun b=>y9 b f g h) d hb];exact i b
def Kz (b t2 t3 t4:J):J:=
 qQ b t2 t3 t4*(qa b t2 t3 t4*(∑' k:ℕ,M1 (k+1) b t2 t3 t4)-1)+sinc_pi b*sinc_pi t2*sinc_pi t3*sinc_pi t4
def KQ (b t2 t3 t4:J):J:=
 qc b t2 t3 t4*qa b t2 t3 t4*(∑' k:ℕ,qd (k+1) b t2 t3 t4) - (1/4:J)*qc b t2 t3 t4*(qN b t2 t3 t4-qN (qF b t2 t3 t4) (qG b t2 t3 t4) (qH b t2 t3 t4) (ql b t2 t3 t4)) - (1/4:J)*qa b t2 t3 t4*(qN (qY b t2 t3 t4) (qZ b t2 t3 t4) (y0 b t2 t3 t4) (y1 b t2 t3 t4) - qN (qF b t2 t3 t4) (qG b t2 t3 t4) (qH b t2 t3 t4) (ql b t2 t3 t4))
lemma uL {U:Set J} (g a d e:J->J)
  (f:DifferentiableOn J g U) (h:DifferentiableOn J a U)
  (i:DifferentiableOn J d U) (j:DifferentiableOn J e U) :
  let m:=fun z=>q1 (a z) (d z) (e z);let v:=fun z=>q9 (a z) (d z) (e z);let s:=fun z=>q6 (a z) (d z) (e z);let r:=fun z=>g z^4-2*m z*g z^2-8*s z*g z+v z;let A:=fun z=>3*g z^2-m z;let B:=fun z=>g z^3-g z*m z-2*s z;let t:=fun z=>g z^2+m z;let x:=fun z=>2*A z^2+r z-16*g z*B z;let W:=fun z=>2*t z^2-x z;let M:=fun z=>4*B z^2-A z*r z;let N:=fun z=>r z^2
  DifferentiableOn J t U∧DifferentiableOn J x U∧DifferentiableOn J W U∧DifferentiableOn J M U∧DifferentiableOn J N U:=by
 have k:DifferentiableOn J (fun z=>q1 (a z) (d z) (e z)) U:=by unfold q1;exact ((h.pow 2).add (i.pow 2)).add (j.pow 2)
 have y:DifferentiableOn J (fun z=>KX (a z) (d z) (e z)) U:=by unfold KX;exact (((h.pow 2).mul (i.pow 2)).add ((h.pow 2).mul (j.pow 2))).add ((i.pow 2).mul (j.pow 2))
 have Q:DifferentiableOn J (fun z=>q9 (a z) (d z) (e z)) U:=by unfold q9;exact (k.pow 2).sub ((ZA 4).mul y)
 have n:DifferentiableOn J (fun z=>q6 (a z) (d z) (e z)) U:=by unfold q6;exact (h.mul i).mul j
 have l:=(((f.pow 4).sub (((ZA 2).mul k).mul (f.pow 2))).sub
  (((ZA 8).mul n).mul f)).add Q
 have F:=((ZA 3).mul (f.pow 2)).sub k;have G:=((f.pow 3).sub (f.mul k)).sub ((ZA 2).mul n);have p:=(f.pow 2).add k;have q:=(((ZA 2).mul (F.pow 2)).add l).sub (((ZA 16).mul f).mul G);exact ⟨p,q,((ZA 2).mul (p.pow 2)).sub q,((ZA 4).mul (G.pow 2)).sub (F.mul l),l.pow 2⟩
lemma zm {U:Set J}
  {e1 E2 W E3 E4:J->J} (he1:DifferentiableOn J e1 U) (hE2:DifferentiableOn J E2 U)
  (hW:DifferentiableOn J W U) (hE3:DifferentiableOn J E3 U) (hE4:DifferentiableOn J E4 U)
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16:J) :
  DifferentiableOn J (fun z=>c0-c1*e1 z+c2*E2 z-c3*E3 z+c4*E4 z+c5*e1 z^2-c6*(e1 z*e1 z^2)+c7*(e1 z*E2 z)+c8*(e1 z^2*e1 z^2)-c9*(e1 z^2*E2 z)+c10*(e1 z*E3 z)+c11*(E2 z*E2 z)-c12*(e1 z*W z^2)-c13*(W z*E3 z) - c14*(e1 z*E4 z)+c15*(W z*W z^2)-c16*(W z*E4 z)) U:=
 ((((((((((((((((ZA _).sub ((ZA _).mul he1)).add
  ((ZA _).mul hE2)).sub ((ZA _).mul hE3)).add
  ((ZA _).mul hE4)).add ((ZA _).mul (he1.pow 2))).sub
  ((ZA _).mul (he1.mul (he1.pow 2)))).add ((ZA _).mul (he1.mul hE2))).add
  ((ZA _).mul ((he1.pow 2).mul (he1.pow 2)))).sub
  ((ZA _).mul ((he1.pow 2).mul hE2))).add ((ZA _).mul (he1.mul hE3))).add
  ((ZA _).mul (hE2.mul hE2))).sub ((ZA _).mul (he1.mul (hW.pow 2)))).sub
  ((ZA _).mul (hW.mul hE3))).sub ((ZA _).mul (he1.mul hE4))).add
  ((ZA _).mul (hW.mul (hW.pow 2)))).sub ((ZA _).mul (hW.mul hE4))
lemma zn {U:Set J} (m:J) (f a d e:J->J)
  (p:DifferentiableOn J f U) (k:DifferentiableOn J a U)
  (l:DifferentiableOn J d U) (n:DifferentiableOn J e U) :
  DifferentiableOn J (fun z=>y6 m (f z) (q1 (a z) (d z) (e z))
   (q9 (a z) (d z) (e z)) (q6 (a z) (d z) (e z))) U∧
  DifferentiableOn J (fun z=>y3 m (f z) (q1 (a z) (d z) (e z))
   (q9 (a z) (d z) (e z)) (q6 (a z) (d z) (e z))) U:=by
 obtain ⟨g,h,q,i,j⟩:=uL f a d e p k l n
 exact ⟨by unfold y6;exact zm g h q i j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    by unfold y3;exact zm g h q i j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
lemma yE {U:Set J} {fb ft2 ft3 ft4:J->J}
   (hfb:DifferentiableOn J fb U) (hft2:DifferentiableOn J ft2 U)
   (hft3:DifferentiableOn J ft3 U) (hft4:DifferentiableOn J ft4 U) :
   DifferentiableOn J (fun z=>qY (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>qZ (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>y0 (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>y1 (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>qF (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>qG (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>qH (fb z) (ft2 z) (ft3 z) (ft4 z)) U∧
   DifferentiableOn J (fun z=>ql (fb z) (ft2 z) (ft3 z) (ft4 z)) U:=
 ⟨(((hfb.add hft2).add hft3).add hft4).div_const _,(((hfb.add hft2).sub hft3).sub hft4).div_const _,(((hfb.sub hft2).add hft3).sub hft4).div_const _,(((hfb.sub hft2).sub hft3).add hft4).div_const _,(((hfb.add hft2).add hft3).sub hft4).div_const _,(((hfb.add hft2).sub hft3).add hft4).div_const _,(((hfb.sub hft2).add hft3).add hft4).div_const _,(((hfb.neg.add hft2).add hft3).add hft4).div_const _⟩
lemma qb {U:Set J} (a:D) (l:1<=a) (f:J->J)
  (i:DifferentiableOn J f U) (e:∀ z∈U,‖f z‖<=1/15) :
  DifferentiableOn J (fun z=>q0 a (f z)) U:=fun z g=>by
 refine (yc (by linarith) fun n=>?_).comp_differentiableWithinAt z (i z g);have d : |(f z).re| <=1/15:=ZQ (Z0 _) (e z g);rw [show ((n:J)+(a:J))^2-(f z)^2=((n:J)+(a:J)-f z)*((n:J)+(a:J)+f z) by ring];have j:(2/5:D)<=((n:J)+(a:J)-f z).re:=by simp only [sub_re,add_re,natCast_re,ofReal_re];linarith [(abs_le.mp d).2,cast_nonneg (α:=D) n]
 have k:(2/5:D)<=((n:J)+(a:J)+f z).re:=by simp only [add_re,natCast_re,ofReal_re];linarith [(abs_le.mp d).1,cast_nonneg (α:=D) n]
 exact Xp (fun h=>by rw [h,zero_re] at j;linarith) (fun h=>by rw [h,zero_re] at k;linarith)
lemma Km {U:Set J} (k:ℕ)
  (r g h i:J->J)
  (q:DifferentiableOn J r U) (l:DifferentiableOn J g U)
  (n:DifferentiableOn J h U) (p:DifferentiableOn J i U)
  (M:∀ z∈U,f6 (r z) (g z) (h z) (i z)) :
  DifferentiableOn J (fun z=>qh (k+1) (r z) (g z) (h z) (i z)) U:=by
 obtain ⟨s,t,v,x,y,A,F,G⟩:=yE q l n p
 have a:∀ (f:J->J),DifferentiableOn J f U->∀ m:ℕ,DifferentiableOn J (fun z=>(1:J)-f z^2/(m:J)^2) U:=fun f Y m=>
  (ZA 1).sub ((Y.pow 2).div_const _)
 unfold qh
 refine ((ZA _).mul (z0 _ _ fun j _=>
  (((((((a _ q j).mul (a _ l j)).mul (a _ n j)).mul (a _ p j)).mul
   (a _ s j)).mul (a _ t j)).mul (a _ v j)).mul (a _ x j))).div
  (z0 _ _ fun m _=>
   (((a _ y m).mul (a _ A m)).mul (a _ F m)).mul (a _ G m)) fun z hz=>?_
 have d:=(M z hz).fL
 refine Finset.prod_ne_zero_iff.mpr fun m hm=>?_
 have v2:(1:D)<=(m:D):=by exact_mod_cast (Zy.mp hm).1
 have e:∀ u:J,‖u‖<=1/15->1-u^2/(m:J)^2≠0:=by
  intro u R W;have Q:‖u^2/(m:J)^2‖=1:=by rw [show u^2/(m:J)^2=1 by linear_combination -W,Xc]
  rw [X7,X6,X6,o] at Q;have N:‖u‖^2<=1/225:=ZQ (X0 (ZW _) R 2) (by norm_num);have v3:‖u‖^2/(m:D)^2<=1/225:=ZQ (Xf (by positivity) (by nlinarith)) N;linarith
 exact Xp (Xp (Xp (e _ d.2.2.2.2.1) (e _ d.2.2.2.2.2.1))
  (e _ d.2.2.2.2.2.2.1)) (e _ d.2.2.2.2.2.2.2)
lemma KK {U:Set J} (p:IsOpen U)
   (f a d e:J->J)
   (m:DifferentiableOn J f U) (g:DifferentiableOn J a U)
   (i:DifferentiableOn J d U) (j:DifferentiableOn J e U)
   (n:∀ z∈U,f6 (f z) (a z) (d z) (e z)) :
   DifferentiableOn J (fun z=>∑' k:ℕ,M1 (k+1) (f z) (a z) (d z) (e z)) U:=by
 have l:Summable (fun k:ℕ=>(10:D)^21*(((k+1:ℕ):D)^12*(1/4096:D)^(k+1))):=
   ((summable_nat_add_iff 1).mpr (summable_pow_mul_geom 12 (by norm_num) (by norm_num))).mul_left _
 refine qT p _ _ l (fun k=>?_) (fun k z q=>?_)
 · exact ((Km k f a d e m g i j n).mul
    (zn (2*((k+1:ℕ):J)-1) f a d e m g i j).1).div_const _
 · have h:=Mq (k:=k+1) (by omega) (n z q);linarith [show (10:D)^21*((k+1:ℕ):D)^12*(1/4096:D)^(k+1)=(10:D)^21*(((k+1:ℕ):D)^12*(1/4096:D)^(k+1)) by ring]
lemma Kk {U:Set J} (k:ℕ)
  (p f g h:J->J)
  (m:DifferentiableOn J p U) (i:DifferentiableOn J f U)
  (j:DifferentiableOn J g U) (l:DifferentiableOn J h U)
  (d:∀ z∈U,f6 (p z) (f z) (g z) (h z)) :
  DifferentiableOn J (fun z=>qd (k+1) (p z) (f z) (g z) (h z)) U:=by
 obtain ⟨s,t,v,x,y,A,F,G⟩:=yE m i j l;have q:=Km k p f g h m i j l d;obtain ⟨M,r⟩:=zn (2*((k+1:ℕ):J)-1) p f g h m i j l;have e:(1:D)<=((k+1:ℕ):D):=by exact_mod_cast (by omega:1<=k+1)
 have n:(1:D)<=((2*(k+1)+1:ℕ):D):=by exact_mod_cast (by omega:1<=2*(k+1)+1)
 have N:DifferentiableOn J (fun z=>qm (k+1) (p z) (f z) (g z) (h z)) U:=by
  unfold qm
  exact ((((((((((ZA _).sub
   (qb _ e _ m fun z a=>by linarith [(d z a).hb])).sub
   (qb _ e _ i fun z a=>by linarith [(d z a).ht2])).sub
   (qb _ e _ j fun z a=>by linarith [(d z a).ht3])).sub
   (qb _ e _ l fun z a=>by linarith [(d z a).ht4])).sub
   (qb _ e _ s fun z a=>(d z a).fL.1)).sub
   (qb _ e _ t fun z a=>(d z a).fL.2.1)).sub
   (qb _ e _ v fun z a=>(d z a).fL.2.2.1)).sub
   (qb _ e _ x fun z a=>(d z a).fL.2.2.2.1)).add
   ((ZA _).mul
    ((((qb _ n _ y fun z a=>(d z a).fL.2.2.2.2.1).add
     (qb _ n _ A fun z a=>(d z a).fL.2.2.2.2.2.1)).add
     (qb _ n _ F fun z a=>(d z a).fL.2.2.2.2.2.2.1)).add
     (qb _ n _ G fun z a=>(d z a).fL.2.2.2.2.2.2.2))))
 unfold qd
 exact ((ZA _).mul (q.div_const _)).mul
  ((M.mul N).add ((ZA _).mul r))
lemma yH {U:Set J} (p:IsOpen U)
  (f a d e:J->J)
  (n:DifferentiableOn J f U) (j:DifferentiableOn J a U)
  (l:DifferentiableOn J d U) (m:DifferentiableOn J e U)
  (i:∀ z∈U,f6 (f z) (a z) (d z) (e z)) :
  DifferentiableOn J (fun z=>∑' k:ℕ,qd (k+1) (f z) (a z) (d z) (e z)) U:=by
 have g:Summable (fun k:ℕ=>(10:D)^26*(1+qy)*(((k+1:ℕ):D)^13*(1/4096:D)^(k+1))):=
  ((summable_nat_add_iff 1).mpr (summable_pow_mul_geom 13 (by norm_num) (by norm_num))).mul_left _
 refine qT p _ _ g
  (fun k=>Kk k f a d e n j l m i)
  (fun k z q=>?_)
 have h:=KZ (k:=k+1) (by omega) (i z q);linarith [show (10:D)^26*(1+qy)*((k+1:ℕ):D)^13*(1/4096:D)^(k+1)=(10:D)^26*(1+qy)*(((k+1:ℕ):D)^13*(1/4096:D)^(k+1)) by ring]
lemma yw {U:Set J} (A:IsOpen U)
  (f a d e:J->J)
  (j:DifferentiableOn J f U) (g:DifferentiableOn J a U)
  (h:DifferentiableOn J d U) (i:DifferentiableOn J e U)
  (v:∀ z∈U,f6 (f z) (a z) (d z) (e z)) :
  DifferentiableOn J (fun z=>Kz (f z) (a z) (d z) (e z)) U:=by
 have F:=KK A f a d e j g h i v;obtain ⟨l,m,n,p,q,r,s,t⟩:=yE j g h i;have k:DifferentiableOn J (fun z=>qa (f z) (a z) (d z) (e z)) U:=((l.mul m).mul n).mul p
 have x:DifferentiableOn J (fun z=>qQ (f z) (a z) (d z) (e z)) U:=
  (((qo.comp_differentiableOn q).mul (qo.comp_differentiableOn r)).mul
   (qo.comp_differentiableOn s)).mul (qo.comp_differentiableOn t)
 have y:DifferentiableOn J (fun z=>sinc_pi (f z)*sinc_pi (a z)*sinc_pi (d z)*sinc_pi (e z)) U:=
  (((qo.comp_differentiableOn j).mul (qo.comp_differentiableOn g)).mul
   (qo.comp_differentiableOn h)).mul (qo.comp_differentiableOn i)
 exact (x.mul ((k.mul F).sub (ZA 1))).add y
lemma yM {U:Set J} (Q:IsOpen U)
  (m e f g:J->J)
  (k:DifferentiableOn J m U) (h:DifferentiableOn J e U)
  (i:DifferentiableOn J f U) (j:DifferentiableOn J g U)
  (d:∀ z∈U,f6 (m z) (e z) (f z) (g z)) :
  DifferentiableOn J (fun z=>KQ (m z) (e z) (f z) (g z)) U:=by
 have R:=yH Q m e f g k h i j d;obtain ⟨q,r,s,t,F,G,M,N⟩:=yE k h i j
 have n:∀ {f1 f2 f3 f4:J->J},DifferentiableOn J f1 U->DifferentiableOn J f2 U->DifferentiableOn J f3 U->DifferentiableOn J f4 U->(∀ z∈U,‖f1 z‖<=1/15∧‖f2 z‖<=1/15∧‖f3 z‖<=1/15∧‖f4 z‖<=1/15)->DifferentiableOn J (fun z=>qN (f1 z) (f2 z) (f3 z) (f4 z)) U:=fun W Y h3 h4 x=>
  (((qb 1 le_rfl _ W fun z a=>(x z a).1).add
   (qb 1 le_rfl _ Y fun z a=>(x z a).2.1)).add
   (qb 1 le_rfl _ h3 fun z a=>(x z a).2.2.1)).add
   (qb 1 le_rfl _ h4 fun z a=>(x z a).2.2.2)
 have A:=n k h i j fun z a=>⟨by linarith [(d z a).hb],by linarith [(d z a).ht2],
  by linarith [(d z a).ht3],by linarith [(d z a).ht4]⟩
 have v:=n q r s t fun z a=>⟨(d z a).fL.1,(d z a).fL.2.1,(d z a).fL.2.2.1,(d z a).fL.2.2.2.1⟩;have l:=n F G M N fun z a=>⟨(d z a).fL.2.2.2.2.1,(d z a).fL.2.2.2.2.2.1,(d z a).fL.2.2.2.2.2.2.1,(d z a).fL.2.2.2.2.2.2.2⟩;have y:DifferentiableOn J (fun z=>qc (m z) (e z) (f z) (g z)) U:=((k.mul h).mul i).mul j;have p:DifferentiableOn J (fun z=>qa (m z) (e z) (f z) (g z)) U:=((q.mul r).mul s).mul t
 exact (((y.mul p).mul R).sub (((ZA _).mul y).mul (A.sub l))).sub
  (((ZA _).mul p).mul (v.sub l))
lemma zF {F:J->J->J->J->J}
  (k:∀ b h f,‖b‖ < 1/30->‖h‖ < 1/30->‖f‖ < 1/30->DifferentiableOn J (fun e=>F b h f e) (ball 0 (1/30)))
  (l:∀ b h e,‖b‖ < 1/30->‖h‖ < 1/30->‖e‖ < 1/30->DifferentiableOn J (fun f=>F b h f e) (ball 0 (1/30)))
  (m:∀ b f e,‖b‖ < 1/30->‖f‖ < 1/30->‖e‖ < 1/30->DifferentiableOn J (fun h=>F b h f e) (ball 0 (1/30)))
  (s:∀ {d g t:D},f8 d g t->∀ b:J,‖b‖ < 1/30->F b d g t=0) :
  ∀ {b h f e:J},‖b‖ < 1/30->‖h‖ < 1/30->‖f‖ < 1/30->‖e‖ < 1/30->F b h f e=0:=by
 intro b h f e hb x r q
 have n:∀ (d g:D),0 < d->d < g->g < 1/100->F b d g e=0:=by
  intro d g i y W;have j:‖(d:J)‖ < 1/30:=by rw [T,Z,Xi i];linarith
  have v:‖(g:J)‖ < 1/30:=by rw [T,Z,Xi (by linarith)];linarith
  refine yO (R:=1/30) (a:=d+g) (b:=1/30)
   (by linarith) (by linarith) le_rfl (k b d g hb j v) ?_ e (by simpa using q)
  intro t A G;exact s ⟨i,y,by linarith,A,G⟩ b hb
 have p:∀ (d:D),0 < d->d < 1/200->F b d f e=0:=by
  intro d i Y;have j:‖(d:J)‖ < 1/30:=by rw [T,Z,Xi i];linarith
  refine yO (R:=1/30) (a:=d) (b:=1/100)
   (by linarith) (by linarith) (by norm_num) (l b d e hb j q) ?_ f (by simpa using r)
  intro g M N;exact n d g i M N
 refine yO (R:=1/30) (a:=0) (b:=1/200)
  (by norm_num) (by norm_num) (by norm_num) (m b f e hb r q) ?_ h (by simpa using x)
 intro d Q U;exact p d Q U
theorem G4 {b G M N:J}
   (hb:‖b‖ < 1/30) (Q:‖G‖ < 1/30) (R:‖M‖ < 1/30) (U:‖N‖ < 1/30) :
   Kz b G M N=0:=by
 refine zF (F:=Kz) ?_ ?_ ?_ ?_ hb Q R U
 · intro f q r d g i
   exact yw isOpen_ball
     (fun _=>f) (fun _=>q) (fun _=>r) id
     (ZA _) (ZA _) (ZA _) ZB
     fun z e=>⟨ZR d,ZR g,ZR i,ZR (by simpa using e)⟩
 · intro f q s d g j
   exact yw isOpen_ball
     (fun _=>f) (fun _=>q) id (fun _=>s)
     (ZA _) (ZA _) ZB (ZA _)
     fun z e=>⟨ZR d,ZR g,ZR (by simpa using e),ZR j⟩
 · intro f r s d i j
   exact yw isOpen_ball
     (fun _=>f) id (fun _=>r) (fun _=>s)
     (ZA _) ZB (ZA _) (ZA _)
     fun z e=>⟨ZR d,ZR (by simpa using e),ZR i,ZR j⟩
 · intro k l m a f d
   have n:DifferentiableOn J (fun z=>Kz z k l m) (ball 0 (1/30)):=
     yw isOpen_ball id (fun _=>k) (fun _=>l) (fun _=>m)
      ZB (ZA _) (ZA _) (ZA _)
      fun z e=>
       ⟨ZR (by simpa using e),
        by rw [T,Z,Xi a.fP];linarith [a.fQ,a.fS,a.fT],
        by rw [T,Z,Xi (by linarith [a.fP,a.fQ])];linarith [a.fS,a.fT],
        by rw [T,Z,Xi (by linarith [a.fP,a.fQ,a.fS])];linarith [a.fT]⟩
   refine eq_of_eq_on_im_ne_zero isOpen_ball n.continuousOn continuousOn_const (fun z e A=>?_) f (by simpa using d);have W:‖z‖ < 1/30:=by simpa using e
   have t : |z.re| < 11/10:=lt_of_le_of_lt (Z0 z) (by linarith);have v:=ug a t;have x:yv z k l m=(π:J)^4*qc z k l m*Kz z k l m:=by unfold yv Kz qc;rw [← qP z,← qP (k:J),← qP (l:J),← qP (m:J)];ring
   rw [x] at v;have y:(π:J)^4≠0:=Xq 4 (ZK Zv);have p:qc z k l m≠0:=(a.fN A).fE;rcases mul_eq_zero.mp v with h | h
   · exact absurd h (Xp y p)
   · exact h
theorem uy {b t2 t3 t4:J}
   (hb:‖b‖ < 1/30) (v:‖t2‖ < 1/30) (x:‖t3‖ < 1/30) (y:‖t4‖ < 1/30) :
   KQ b t2 t3 t4=0:=by
 refine zF (F:=KQ) ?_ ?_ ?_ ?_ hb v x y
 · intro e l m a g i
   exact yM isOpen_ball
     (fun _=>e) (fun _=>l) (fun _=>m) id
     (ZA _) (ZA _) (ZA _) ZB
     fun z p=>⟨ZR a,ZR g,ZR i,ZR (by simpa using p)⟩
 · intro e l n a g j
   exact yM isOpen_ball
     (fun _=>e) (fun _=>l) id (fun _=>n)
     (ZA _) (ZA _) ZB (ZA _)
     fun z p=>⟨ZR a,ZR g,ZR (by simpa using p),ZR j⟩
 · intro e m n a i j
   exact yM isOpen_ball
     (fun _=>e) id (fun _=>m) (fun _=>n)
     (ZA _) ZB (ZA _) (ZA _)
     fun z p=>⟨ZR a,ZR (by simpa using p),ZR i,ZR j⟩
 · intro M N Q d e a;have r : |e.re| < 11/10:=lt_of_le_of_lt (Z0 e) (by linarith);have A:e≠1:=fun h=>by subst h;simp at a;linarith
   have s:e≠-1:=fun h=>by subst h;simp at a;linarith
   have G:=MY d r;rw [z5 d (ZR r) A s] at G
   have q:f6 e M N Q:=
     ⟨ZR a,
      by rw [T,Z,Xi d.fP];linarith [d.fQ,d.fS,d.fT],
      by rw [T,Z,Xi (by linarith [d.fP,d.fQ])];linarith [d.fS,d.fT],
      by rw [T,Z,Xi (by linarith [d.fP,d.fQ,d.fS])];linarith [d.fT]⟩
   have f:=q.fL;have t:(π:J)^4≠0:=Xq 4 (ZK Zv)
   have k:qQ e M N Q≠0:=by
     unfold qQ
     exact Xp (Xp (Xp
       (qI (by linarith [f.2.2.2.2.1]))
       (qI (by linarith [f.2.2.2.2.2.1])))
       (qI (by linarith [f.2.2.2.2.2.2.1])))
       (qI (by linarith [f.2.2.2.2.2.2.2]))
   rcases mul_eq_zero.mp G with h | h
   · exact absurd h (Xp t k)
   · exact h
end
end MO487665.MasterI
namespace MO487665.Assembly
open Complex Real Filter Topology OMA.S_mo_487665 MO487665.PolyCert MO487665.MasterI
noncomputable section
lemma hasSum_of_tendsto_div_pow {R:D} (l:0 < R) (p:ℕ)
  {f:ℕ->J->J} {c:ℕ->J} {M:ℕ->D}
  (N:Summable M)
  (y:∀ k,DifferentiableOn J (f k) (ball 0 R))
  (i:∀ k,∀ z∈ball (0:J) R,‖f k z‖<=M k)
  (hc:∀ k,Tendsto (fun z=>(f k z-f k 0)/z^p) (𝓝[≠] 0) (𝓝 (c k)))
  {L:J} (hL:Tendsto (fun z=>((∑' k:ℕ,f k z)-(∑' k:ℕ,f k 0))/z^p) (𝓝[≠] 0) (𝓝 L)) :
  HasSum c L:=by
 let g:ℕ->J->J:=fun k z=>if z=0 then c k else (f k z-f k 0)/z^p
 have a:∀ k,ContinuousAt (g k) 0:=fun k=>by
  rw [continuousAt_iff_punctured_nhds];have v:g k 0=c k:=if_pos rfl;rw [v]
  refine (hc k).congr' ?_
  filter_upwards [ZI] with z d
  exact (if_neg (ZG d)).symm
 have t:∀ k,DifferentiableOn J (g k) (ball 0 R):=fun k=>by
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
   (ball_mem_nhds 0 l)).mp ⟨?_,a k⟩
  have hd:DifferentiableOn J (fun z=>(f k z-f k 0)/z^p) (ball 0 R \ {0}):=
   ((y k).mono Set.sdiff_subset |>.sub (ZA _)).div
    ((ZB.pow p).mono Set.sdiff_subset) fun z d=>Xq p d.2
  exact hd.congr fun z d=>if_neg d.2
 have j:0 < R/2:=half_pos l
 have e:Metric.closedBall (0:J) (R/2) ⊆ ball 0 R:=
  Metric.closedBall_subset_ball (half_lt_self l)
 have v6:∀ k,0<=M k:=fun k=>ZQ (ZW _) (i k 0 (mem_ball_self l))
 have q:∀ k,∀ z∈Metric.closedBall (0:J) (R/2),‖g k z‖<=(2/(R/2)^p)*M k:=by
  intro k z d;have m:DiffContOnCl J (g k) (ball 0 (R/2)):=by have r:=(t k).mono e;exact ⟨r.mono Metric.ball_subset_closedBall,by rw [closure_ball (0:J) j.ne'];exact r.continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball m (fun w F=>?_)
   (by rwa [closure_ball (0:J) j.ne'])
  rw [frontier_ball (0:J) j.ne',Metric.mem_sphere,XK] at F;have v2:w≠0:=by intro h;rw [h,norm_zero] at F;linarith
  have v3:w∈ball (0:J) R:=e (by simp [Metric.mem_closedBall,F])
  have Q:‖f k w-f k 0‖<=2*M k:=by
   calc ‖f k w-f k 0‖<=‖f k w‖+‖f k 0‖:=X9 _ _
    _<=M k+M k:=ZT (i k w v3) (i k 0 (mem_ball_self l))
    _=2*M k:=by ring
  change ‖if w=0 then c k else (f k w-f k 0)/w^p‖<=_;rw [if_neg v2,X7,X6,F]
  calc ‖f k w-f k 0‖/(R/2)^p<=(2*M k)/(R/2)^p:=
         X2 Q (by positivity)
   _=(2/(R/2)^p)*M k:=by ring
 have G:Summable (fun k=>(2/(R/2)^p)*M k):=N.mul_left _;have U:∀ᶠ z in 𝓝[≠] (0:J),∀ k:ℕ,‖g k z‖<=(2/(R/2)^p)*M k:=by refine Filter.mem_of_superset (ZJ (Metric.closedBall_mem_nhds 0 j)) fun z d k=>q k z d
 have A:Tendsto (fun z=>∑' k:ℕ,g k z) (𝓝[≠] 0) (𝓝 (∑' k:ℕ,g k 0)):=
  tendsto_tsum_of_dominated_convergence G (fun k=>(a k).tendsto.mono_left (ZJ (s:={0}ᶜ))) U
 have n:∀ᶠ z in 𝓝[≠] (0:J),(∑' k:ℕ,g k z)=((∑' k:ℕ,f k z)-(∑' k:ℕ,f k 0))/z^p:=by
  filter_upwards [ZJ (ball_mem_nhds 0 l),ZI] with z d v1
  have v4:z≠0:=ZG v1;have W:Summable (fun k=>f k z):=ZN N fun k=>i k z d;have Y:Summable (fun k=>f k 0):=ZN N fun k=>i k 0 (mem_ball_self l);have x:(fun k=>g k z)=(fun k=>(f k z-f k 0)/z^p):=funext fun k=>if_neg v4;rw [x,tsum_div_const,W.tsum_sub Y]
 have htend2:Tendsto (fun z=>∑' k:ℕ,g k z) (𝓝[≠] 0) (𝓝 L):=hL.congr' (n.mono fun _ h=>h.symm);have v0:(∑' k:ℕ,c k)=L:=by have v:(fun k=>g k 0)=c:=funext fun k=>if_pos rfl;rw [← v];exact Xz A htend2
 have v5:Summable c:=by
  refine ZN G fun k=>?_
  have v:c k=g k 0:=(if_pos rfl).symm;rw [v];exact q k 0 (Metric.mem_closedBall_self j.le)
 rw [← v0];exact v5.hasSum
def fa (f:J->J) (a b:J) (p:ℕ):Prop:=
 Tendsto (fun z:J=>(f z-a)/z^p) (𝓝[≠] 0) (𝓝 b)
lemma fa.fU {f:J->J} {a b:J} {p:ℕ} (j:1<=p) (h:fa f a b p) :Tendsto f (𝓝[≠] 0) (𝓝 a):=by
 have d:Tendsto (fun z:J=>z^p) (𝓝[≠] 0) (𝓝 0):=by
  have:=((continuous_pow p).tendsto (0:J)).mono_left (ZJ (s:={0}ᶜ))
  rwa [zero_pow (by omega)] at this
 have e:=(Tendsto.mul h d).add_const a;simp only [XA,XB] at e
 refine e.congr' ?_
 filter_upwards [ZI] with z i
 have g:z^p≠0:=Xq p (ZG i);field_simp [g];ring
lemma fa.congr {f g:J->J} {a b:J} {p:ℕ}
  (h:fa f a b p) (heq:∀ z,f z=g z):fa g a b p:=
 Tendsto.congr (fun z=>by rw [heq z]) h
lemma fa.const (a:J) (p:ℕ):fa (fun _=>a) a 0 p:=by unfold fa;simp only [sub_self,zero_div];exact tendsto_const_nhds
lemma fa.fV (p:ℕ):fa (fun z=>z^p) 0 1 p:=by
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [ZI] with z d
 have a:z^p≠0:=pow_ne_zero p (Set.mem_compl_singleton_iff.mp d);simp [div_self a]
lemma fa.fW {m p:ℕ} (a:p < m):fa (fun z=>z^m) 0 0 p:=by
 have e:Tendsto (fun z:J=>z^(m-p)) (𝓝[≠] 0) (𝓝 0):=by
  have:=((continuous_pow (m-p)).tendsto (0:J)).mono_left (ZJ (s:={0}ᶜ))
  rwa [zero_pow (by omega)] at this
 refine e.congr' ?_
 filter_upwards [ZI] with z g
 have d:z^p≠0:=Xq p (ZG g);have f:z^m=z^(m-p)*z^p:=by rw [← XI,Nat.sub_add_cancel (ZR a)]
 rw [XD,f,mul_div_cancel_right₀ _ d]
lemma fa.add {f g:J->J} {a1 a d e:J} {p:ℕ}
  (h:fa f a1 a p) (i:fa g d e p) :
  fa (fun z=>f z+g z) (a1+d) (a+e) p:=by
 refine (Tendsto.add h i).congr fun z=>?_;ring
lemma fa.sub {f g:J->J} {a1 a d e:J} {p:ℕ}
  (h:fa f a1 a p) (i:fa g d e p) :
  fa (fun z=>f z-g z) (a1-d) (a-e) p:=by
 refine (Tendsto.sub h i).congr fun z=>?_;ring
lemma fa.const_mul (c:J) {f:J->J} {a b:J} {p:ℕ} (d:fa f a b p) :fa (fun z=>c*f z) (c*a) (c*b) p:=by refine (Tendsto.const_mul c d).congr fun z=>?_;ring
lemma fa.div_const {f:J->J} {a b:J} {p:ℕ} (d:fa f a b p) (c:J) :fa (fun z=>f z/c) (a/c) (b/c) p:=by refine (Tendsto.div_const d c).congr fun z=>?_;ring
lemma fa.mul {f g:J->J} {a1 d a e:J} {p:ℕ} (k:1<=p)
  (l:fa f a1 d p) (i:fa g a e p) :
  fa (fun z=>f z*g z) (a1*a) (a1*e+d*a) p:=by
 have j:=Tendsto.add (Tendsto.mul l (i.fU k)) (Tendsto.const_mul a1 i);have h:d*a+a1*e=a1*e+d*a:=by ring
 rw [h] at j;refine j.congr fun z=>?_;ring
lemma fa.div {f g:J->J} {a1 h a i:J} {p:ℕ} (r:1<=p)
  (s:fa f a1 h p) (l:fa g a i p) (e:a≠0) :
  fa (fun z=>f z/g z) (a1/a) ((h*a-a1*i)/a^2) p:=by
 have d:=l.fU r;have j:Tendsto (fun z=>g z*a) (𝓝[≠] 0) (𝓝 (a*a)):=d.mul_const a
 have k:Tendsto (fun z=>(f z-a1)/z^p*a-a1*((g z-a)/z^p)) (𝓝[≠] 0)
   (𝓝 (h*a-a1*i)):=Tendsto.sub (Tendsto.mul_const a s) (Tendsto.const_mul a1 l)
 have m:=k.div j (Xp e e);rw [← sq] at m
 refine m.congr' ?_
 filter_upwards [d.eventually_ne e,ZI] with z q t
 have n:z^p≠0:=Xq p (ZG t);dsimp only [Pi.div_apply];field_simp [q,e,n];ring
lemma fa.pow_one {f:J->J} {b:J} {p:ℕ} (n:ℕ) (d:1<=p) (e:fa f 1 b p) :fa (fun z=>f z^n) 1 ((n:J)*b) p:=by
 induction n with
 | zero=>simp only [pow_zero,cast_zero,zero_mul];exact fa.const 1 p
 | succ n ih=>
   have a:=ih.mul d e;have g:(1:J)*1=1:=XF 1;have h:(1:J)*b+(n:J)*b*1=((n+1:ℕ):J)*b:=by push_cast;ring
   rw [g,h] at a;exact a.congr fun z=>(pow_succ (f z) n).symm
lemma fa.fX {d:Type*} (s:Finset d) {f:d->J->J} {b:d->J} {p:ℕ}
   (l:1<=p) (h:∀ i∈s,fa (f i) 1 (b i) p) :
   fa (fun z=>∏ i∈s,f i z) 1 (∑ i∈s,b i) p:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [prod_empty,sum_empty];exact fa.const 1 p
 | insert a s ha ih=>
   have j:=h a (Finset.mem_insert_self a s);have k:=ih fun i m=>h i (Finset.mem_insert_of_mem m);have e:=j.mul l k;simp only [XF,XE] at e;have g:(∑ i∈s,b i)+b a=∑ i∈insert a s,b i:=by rw [Finset.sum_insert ha];ring
   rw [g] at e;exact e.congr fun z=>(prod_insert (f:=fun i=>f i z) ha).symm
lemma zL (N p r:ℕ) (e:1<=p) (c:J) :fa (fun z:J=>∏ j∈Icc 1 N,(1+c*z^p/(j:J)^p)^r)
   1 ((r:J)*c*yj N p) p:=by
 have g:=fa.fX (Icc 1 N) (p:=p) e
  (f:=fun j z=>(1+c*z^p/(j:J)^p)^r)
  (b:=fun j=>(r:J)*c/(j:J)^p) fun j _=>by
   have a:fa (fun z=>1+c*z^p/(j:J)^p) 1 (c/(j:J)^p) p:=(by simpa using (fa.const 1 p).add (((fa.fV p).const_mul c).div_const ((j:J)^p)));have h:=a.pow_one r e;simpa only [show (r:J)*(c/(j:J)^p)=(r:J)*c/(j:J)^p by ring] using h
 have d:(∑ j∈Icc 1 N,(r:J)*c/(j:J)^p)=(r:J)*c*yj N p:=by
  unfold yj;rw [Finset.mul_sum];refine Xr rfl fun j _=>by ring
 rwa [d] at g
lemma Kp {k p:ℕ} (l:1<=p)
  {n d e f:J->J} (g:J->J) {a:J}
  (q:∀ z,qh k (n z) (d z) (e z) (f z)=yz k*g z/(∏ m∈Icc 1 (2*k),(1-z^p/(m:J)^p)))
  (i:fa g 1 a p) :
  fa (fun z=>qh k (n z) (d z) (e z) (f z)/(262144*(k:J)^9))
   (yz k/(262144*(k:J)^9))
   (yz k*(a+yj (2*k) p)/(262144*(k:J)^9)) p:=by
 have j:fa (fun z:J=>∏ m∈Icc 1 (2*k),(1-z^p/(m:J)^p))
   1 (-yj (2*k) p) p:=by
  have h:=zL (2*k) p 1 l (-1);simp only [cast_one,XF,neg_one_mul,pow_one] at h;exact h.congr fun z=>Xs rfl fun m _=>by ring
 have r:=((i.const_mul (yz k)).div l j one_ne_zero).div_const (262144*(k:J)^9);have s:yz k*1/1/(262144*(k:J)^9)=yz k/(262144*(k:J)^9):=by ring
 have hb:(yz k*a*1-yz k*1*-yj (2*k) p)/1^2/(262144*(k:J)^9)=yz k*(a+yj (2*k) p)/(262144*(k:J)^9):=by ring
 rw [s,hb] at r;exact r.congr fun z=>by rw [q z]
lemma fa.fY {f g:J->J} {a b:J} {p:ℕ}
  (d:∀ z,f z=a+b*z^p+z^(p+1)*g z) (h:ContinuousAt g 0) :
  fa f a b p:=by
 have i:Tendsto (fun z:J=>b+z*g z) (𝓝[≠] 0) (𝓝 b):=by
  have:=(tendsto_const_nhds (x:=b)).add
   ((continuousAt_id.tendsto.mono_left (ZJ (s:={0}ᶜ))).mul
    (h.tendsto.mono_left (ZJ (s:={0}ᶜ))))
  simpa using this
 refine i.congr' ?_
 filter_upwards [ZI] with z j
 have e:z^p≠0:=Xq p (ZG j);rw [d z,pow_succ];field_simp [e];ring
lemma Kd (n:ℕ):‖(n:J)+1‖=(n:D)+1:=by rw [show (n:J)+1=((n+1:D):J) by push_cast;rfl,T,Z,Xi (by positivity)]
lemma yB (n:ℕ) {v:J} (d:‖v‖<=1/2) :((n:D)+1)^2/2<=‖((n:J)+1)^2-v^2‖:=by
 have e:(1:D)<=((n:D)+1)^2:=Xe (by linarith [cast_nonneg (α:=D) n]);have a:‖((n:J)+1)^2‖=((n:D)+1)^2:=by rw [X6,Kd]
 have f:‖v^2‖<=1/4:=by rw [X6];exact ZQ (X0 (ZW _) d 2) (by norm_num)
 have:=Xa (((n:J)+1)^2) (v^2)
 rw [a] at this;linarith
lemma y5 (n:ℕ) {v:J} (hv:‖v‖<=1/2) :((n:J)+1)^2-v^2≠0:=fun a=>by
 have:=yB n hv
 rw [a,norm_zero] at this;linarith [show (0:D) < ((n:D)+1)^2/2 by positivity]
lemma yq {k m:ℕ} (v:1<=k) (x:2<=m) :(∑' n:ℕ,(1:J)/((n:J)+(k:J))^m)=(zeta m:J)-yj (k-1) m:=by
 have l:Summable (fun n:ℕ=>(1:D)/((n:D)+1)^m):=
  qv (by omega)
 have p:Summable (fun n:ℕ=>(1:J)/((n:J)+1)^m):=by
  have:=Complex.ofRealCLM.summable l
  exact this.congr fun n=>by simp [Complex.ofRealCLM_apply]
 have a:=p.sum_add_tsum_nat_add (k-1);have d:(zeta m:J)=∑' n:ℕ,(1:J)/((n:J)+1)^m:=by unfold zeta;rw [Complex.ofReal_tsum];congr 1;ext n;push_cast;rfl
 have s:(∑ i∈range (k-1),(1:J)/((i:J)+1)^m)=yj (k-1) m:=by
  unfold yj;symm
  refine Finset.sum_bij (fun j _=>j-1) (fun j g=>?_) (fun y e A r h=>?_)
    (fun i t=>⟨i+1,?_,by omega⟩) (fun j g=>?_)
  · rw [Zy] at g;rw [Zz];omega
  · rw [Zy] at e r;omega
  · rw [Zz] at t;rw [Zy];omega
  · rw [Zy] at g;have e:((j-1:ℕ):J)+1=(j:J):=by exact_mod_cast (by omega:j-1+1=j)
    rw [e]
 have f:(∑' n:ℕ,(1:J)/(((n+(k-1):ℕ):J)+1)^m)=∑' n:ℕ,(1:J)/((n:J)+(k:J))^m:=by
  congr 1;ext n
  have q:(((n+(k-1):ℕ):J)+1)=(n:J)+(k:J):=by
    have:n+(k-1)+1=n+k:=by omega
    exact_mod_cast this
  rw [q]
 rw [s,f,← d] at a;linear_combination a
lemma SS (A u:J) (M:ℕ) (d:A≠0) (f:A^2-u^2≠0) :2*u^2/(A*(A^2-u^2))=(∑ r∈range M,2*u^(2*r+2)/A^(2*r+3))+2*u^(2*M+2)/(A^(2*M+1)*(A^2-u^2)):=by
 induction M with
 | zero=>simp
 | succ M ih=>
   rw [sum_range_succ,ih]
   have a:2*u^(2*M+2)/(A^(2*M+1)*(A^2-u^2))=2*u^(2*M+2)/A^(2*M+3)+2*u^(2*(M+1)+2)/(A^(2*(M+1)+1)*(A^2-u^2)):=by
    have g:A^(2*M+1)≠0:=Xq _ d;have i:A^(2*M+3)≠0:=Xq _ d;have h:2*(M+1)+1=2*M+3:=by omega
    have e:2*(M+1)+2=(2*M+2)+2:=(by omega);rw [h,e,XI,show A^(2*M+3)=A^(2*M+1)*A^2 by rw [← XI]];field_simp [g,d,f];ring
   linear_combination a
lemma uw {a:D} (Q:1<=a) (M:ℕ) {u:J} (A:‖u‖<=1/2) :q0 a u=(∑ r∈range M,2*u^(2*r+2)*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*r+3)))+u^(2*M+2)*(∑' n:ℕ,(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2)))∧‖∑' n:ℕ,(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2))‖<=4*∑' n:ℕ,(1:D)/((n:D)+1)^3:=by
 have q:∀ n:ℕ,(n:D)+1<=(n:D)+a:=fun n=>by linarith
 have e:∀ n:ℕ,(n:D)+1<=‖(n:J)+(a:J)‖:=fun n=>by
   have x:((n:J)+(a:J)).re=(n:D)+a:=by simp
   calc (n:D)+1<=(n:D)+a:=q n
    _<= |((n:J)+(a:J)).re|:=by rw [x];exact le_abs_self _
    _<=‖(n:J)+(a:J)‖:=Z0 _
 have d:∀ n:ℕ,(0:D) < (n:D)+1:=fun n=>by positivity
 have g:∀ n:ℕ,((n:D)+1)^2/2<=‖((n:J)+(a:J))^2-u^2‖:=fun n=>by
   have k:=e n;have G:((n:D)+1)^2<=‖(n:J)+(a:J)‖^2:=X0 (d n).le k 2
   have N:‖u‖^2<=1/4:=by
    calc ‖u‖^2<=(1/2:D)^2:=X0 (ZW _) A 2
      _=1/4:=by norm_num
   have F:(1:D)<=((n:D)+1)^2:=Xe (by linarith [cast_nonneg (α:=D) n])
   calc ((n:D)+1)^2/2<=((n:D)+1)^2-1/4:=by linarith
    _<=‖(n:J)+(a:J)‖^2-‖u‖^2:=by linarith
    _=‖((n:J)+(a:J))^2‖-‖u^2‖:=by rw [X6,X6]
    _<=‖((n:J)+(a:J))^2-u^2‖:=Xa _ _
 have s:∀ n:ℕ,(n:J)+(a:J)≠0:=fun n h=>by
   have:=e n;rw [h,norm_zero] at this;linarith [d n]
 have l:∀ n:ℕ,((n:J)+(a:J))^2-u^2≠0:=fun n h=>by
   have:=g n;rw [h,norm_zero] at this;have:=d n;nlinarith
 have m:Summable (fun n:ℕ=>(1:D)/((n:D)+1)^3):=
   qv (by norm_num)
 have j:∀ n:ℕ,‖(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2))‖<=4*((1:D)/((n:D)+1)^3):=by
   intro n;rw [X7,X5,X6,XP]
   have k:(n:D)+1<=‖(n:J)+(a:J)‖^(2*M+1):=by
    calc (n:D)+1=((n:D)+1)^1:=(pow_one _).symm
      _<=((n:D)+1)^(2*M+1):=X4 (by linarith [cast_nonneg (α:=D) n]) (by omega)
      _<=‖(n:J)+(a:J)‖^(2*M+1):=X0 (d n).le (e n) _
   have t:((n:D)+1)^3/2<=‖(n:J)+(a:J)‖^(2*M+1)*‖((n:J)+(a:J))^2-u^2‖:=by
    have:=ZZ k (g n) (by positivity) (by positivity)
    linarith [show ((n:D)+1)*(((n:D)+1)^2/2)=((n:D)+1)^3/2 by ring]
   have v:0 < ((n:D)+1)^3/2:=by positivity
   calc (2:D)/(‖(n:J)+(a:J)‖^(2*M+1)*‖((n:J)+(a:J))^2-u^2‖)
      <=2/(((n:D)+1)^3/2):=X1 (by norm_num) v t
    _=4*(1/((n:D)+1)^3):=by field_simp;ring
 have f:Summable (fun n:ℕ=>(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2))):=
   ZN (m.mul_left 4) j
 have i:∀ r:ℕ,Summable (fun n:ℕ=>(1:J)/((n:J)+(a:J))^(2*r+3)):=fun r=>by
   refine ZN m fun n=>?_
   rw [X7,Xc,X6]
   have k:((n:D)+1)^3<=‖(n:J)+(a:J)‖^(2*r+3):=by
    calc ((n:D)+1)^3<=((n:D)+1)^(2*r+3):=
           X4 (by linarith [cast_nonneg (α:=D) n]) (by omega)
      _<=‖(n:J)+(a:J)‖^(2*r+3):=X0 (d n).le (e n) _
   exact X1 XM (by positivity) k
 constructor
 · unfold q0
   have y:∀ n:ℕ,2*u^2/(((n:J)+(a:J))*(((n:J)+(a:J))^2-u^2))=(∑ r∈range M,(2*u^(2*r+2))*((1:J)/((n:J)+(a:J))^(2*r+3)))+u^(2*M+2)*((2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2))):=by
    intro n;rw [SS ((n:J)+(a:J)) u M (s n) (l n)];congr 1
    · refine Xr rfl fun r _=>by ring
    · ring
   simp_rw [y]
   have p:Summable (fun n:ℕ=>∑ r∈range M,(2*u^(2*r+2))*((1:J)/((n:J)+(a:J))^(2*r+3))):=
    summable_sum fun r _=>(i r).mul_left _
   rw [p.tsum_add (f.mul_left _),Summable.tsum_finsetSum (fun r _=>(i r).mul_left _),tsum_mul_left];congr 1;refine Xr rfl fun r _=>tsum_mul_left
 · calc ‖∑' n:ℕ,(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2))‖
      <=∑' n:ℕ,‖(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-u^2))‖:=
       Xv f.norm
    _<=∑' n:ℕ,4*((1:D)/((n:D)+1)^3):=
       ZO j f.norm (m.mul_left 4)
    _=4*∑' n:ℕ,(1:D)/((n:D)+1)^3:=tsum_mul_left
lemma zG {a:D} (k:1<=a) {N:ℕ} (M:ℕ) (c w:Fin N->J) :∃ R B:D,0 < R∧∀ z:J,‖z‖ < R->‖(∑ i:Fin N,c i*q0 a (w i*z)) - ∑ r∈range M,2*(∑ i:Fin N,c i*(w i)^(2*r+2))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*r+3))*z^(2*r+2)‖<=B*‖z‖^(2*M+2):=by
 let W:D:=1+∑ i:Fin N,‖w i‖;have l:0 < W:=by positivity
 let R:D:=1/(2*W);let m:D:=4*∑' n:ℕ,(1:D)/((n:D)+1)^3;let B:D:=∑ i:Fin N,‖c i‖*‖w i‖^(2*M+2)*m;refine ⟨R,B,by positivity,fun z q=>?_⟩
 have f:∀ i:Fin N,‖w i*z‖<=1/2:=fun i=>by
  rw [X5];have p:‖w i‖<=W:=ZQ (single_le_sum (fun j _=>ZW _) (Finset.mem_univ i)) (by linarith)
  calc ‖w i‖*‖z‖<=W*R:=ZZ p q.le (ZW _) l.le
   _=1/2:=by dsimp only [R];field_simp [l.ne']
 let d:Fin N->J:=fun i=>
  ∑' n:ℕ,(2:J)/(((n:J)+(a:J))^(2*M+1)*(((n:J)+(a:J))^2-(w i*z)^2))
 have g:∀ i:Fin N,q0 a (w i*z)=(∑ r∈range M,2*(w i*z)^(2*r+2)*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*r+3)))+(w i*z)^(2*M+2)*d i:=fun i=>(uw k M (f i)).1;have h:∀ i:Fin N,‖d i‖<=m:=fun i=>(uw k M (f i)).2
 have e:(∑ i:Fin N,c i*q0 a (w i*z)) - (∑ r∈range M,2*(∑ i:Fin N,c i*(w i)^(2*r+2))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*r+3))*z^(2*r+2))=z^(2*M+2)*(∑ i:Fin N,c i*(w i)^(2*M+2)*d i):=by
  have s:(∑ i:Fin N,c i*q0 a (w i*z))=(∑ r∈range M,2*(∑ i:Fin N,c i*(w i)^(2*r+2))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*r+3))*z^(2*r+2))+z^(2*M+2)*(∑ i:Fin N,c i*(w i)^(2*M+2)*d i):=by
   simp_rw [g,mul_add,Finset.sum_add_distrib,Finset.mul_sum];congr 1
   · rw [Finset.sum_comm];refine Xr rfl fun r _=>?_
     rw [Finset.sum_mul,Finset.sum_mul];refine Xr rfl fun i _=>by rw [XG];ring
   · refine Xr rfl fun i _=>by rw [XG];ring
  rw [s,add_sub_cancel_left]
 rw [e,X5,X6]
 have t:‖∑ i:Fin N,c i*(w i)^(2*M+2)*d i‖<=B:=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>by
   rw [X5,X5,X6];exact ZX (h i) (by positivity))
 calc ‖z‖^(2*M+2)*‖∑ i:Fin N,c i*(w i)^(2*M+2)*d i‖
   <=‖z‖^(2*M+2)*B:=ZX t (by positivity)
  _=B*‖z‖^(2*M+2):=by ring
lemma KR {a:D} (t:1<=a) {N:ℕ} (M:ℕ) (A:1<=M)
  (c w:Fin N->J)
  (k:∀ r:ℕ,r < M-1->∑ i:Fin N,c i*(w i)^(2*r+2)=0) :
  Tendsto (fun z:J=>(∑ i:Fin N,c i*q0 a (w i*z))/z^(2*M)) (𝓝[≠] 0)
   (𝓝 (2*(∑ i:Fin N,c i*(w i)^(2*M))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*M+1)))):=by
 obtain ⟨R,B,x,l⟩:=zG t M c w
 have d:∀ᶠ z in 𝓝[≠] (0:J),‖(∑ i:Fin N,c i*q0 a (w i*z))/z^(2*M) - 2*(∑ i:Fin N,c i*(w i)^(2*M))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*M+1))‖<=B*‖z‖^2:=by
  filter_upwards [ZJ (ball_mem_nhds 0 x),ZI] with z y m
  have h:z≠0:=ZG m;have p:z^(2*M)≠0:=Xq _ h
  have e:(∑ r∈range M,2*(∑ i:Fin N,c i*(w i)^(2*r+2))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*r+3))*z^(2*r+2))=2*(∑ i:Fin N,c i*(w i)^(2*M))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*M+1))*z^(2*M):=by
   conv_lhs=>rw [show M=(M-1)+1 by omega,sum_range_succ]
   rw [Finset.sum_eq_zero fun r v=>by rw [k r (Zz.mp v)];ring,XB,show 2*(M-1)+2=2*M by omega,show 2*(M-1)+3=2*M+1 by omega]
  have f:=l z (by simpa using y);rw [e] at f;have q:(∑ i:Fin N,c i*q0 a (w i*z))/z^(2*M) - 2*(∑ i:Fin N,c i*(w i)^(2*M))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*M+1))=((∑ i:Fin N,c i*q0 a (w i*z)) - 2*(∑ i:Fin N,c i*(w i)^(2*M))*(∑' n:ℕ,(1:J)/((n:J)+(a:J))^(2*M+1))*z^(2*M))/z^(2*M):=by rw [sub_div,mul_div_cancel_right₀ _ p]
  rw [q,X7,X6];have j:(0:D) < ‖z‖^(2*M):=pow_pos (norm_pos_iff.mpr h) _
  calc _<=(B*‖z‖^(2*M+2))/‖z‖^(2*M):=X2 f j.le
   _=B*‖z‖^2:=by rw [XI];field_simp [j.ne']
 have g:Tendsto (fun z:J=>B*‖z‖^2) (𝓝[≠] 0) (𝓝 0):=by simpa using (((continuous_norm.pow 2).const_mul B).tendsto (0:J)).mono_left (ZJ (s:={0}ᶜ))
 exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _=>ZW _) d g)
lemma KE {N:ℕ} (M:ℕ) (hM:3<=M) (c w:Fin N->J)
  (l:∑ i:Fin N,c i*(w i)^2=0)
  (d:∀ r:ℕ,2<=r->r < M-1->∑ i:Fin N,c i*(w i)^(2*r+2)=0) :
  Tendsto (fun z:J=>
   ((∑ i:Fin N,c i*qe (w i*z))/z^4 - 2*(∑ i:Fin N,c i*(w i)^4)*(zeta 5:J))/z^(2*M-4)) (𝓝[≠] 0)
   (𝓝 (2*(∑ i:Fin N,c i*(w i)^(2*M))*(zeta (2*M+1):J))):=by
 have x:(∑' n:ℕ,(1:J)/((n:J)+(1:D))^5)=(zeta 5:J):=by simpa [yj] using yq (k:=1) (m:=5) le_rfl (by omega)
 have y:(∑' n:ℕ,(1:J)/((n:J)+(1:D))^(2*M+1))=(zeta (2*M+1):J):=by simpa [yj] using yq (k:=1) (m:=2*M+1) le_rfl (by omega)
 obtain ⟨R,B,W,t⟩:=zG (a:=1) le_rfl M c w
 have e:∀ᶠ z in 𝓝[≠] (0:J),‖((∑ i:Fin N,c i*qe (w i*z))/z^4 - 2*(∑ i:Fin N,c i*(w i)^4)*(zeta 5:J))/z^(2*M-4) - 2*(∑ i:Fin N,c i*(w i)^(2*M))*(zeta (2*M+1):J)‖<=B*‖z‖^2:=by
  filter_upwards [ZJ (ball_mem_nhds 0 W),ZI] with z Y v
  have f:z≠0:=ZG v;have A:z^4≠0:=Xq 4 f;have F:z^(2*M-4)≠0:=Xq _ f
  have g:(∑ r∈range M,2*(∑ i:Fin N,c i*(w i)^(2*r+2))*(∑' n:ℕ,(1:J)/((n:J)+(1:D))^(2*r+3))*z^(2*r+2))=2*(∑ i:Fin N,c i*(w i)^4)*(zeta 5:J)*z^4+2*(∑ i:Fin N,c i*(w i)^(2*M))*(zeta (2*M+1):J)*z^(2*M):=by
   conv_lhs=>rw [show M=(M-1)+1 by omega,sum_range_succ]
   rw [show 2*(M-1)+2=2*M by omega,show 2*(M-1)+3=2*M+1 by omega,y];congr 1;rw [Finset.sum_eq_single 1]
   · simp only [XE,show 2+2=4 by norm_num,show 2+3=5 by norm_num,x]
   · intro r U v0;rcases Nat.eq_zero_or_pos r with rfl | hrp
     ·  simp only [XA,XB];rw [l];ring
     ·  rw [d r (by omega) (Zz.mp U)];ring
   · intro h;exact absurd (Zz.mpr (by omega)) h
  have j:=t z (by simpa using Y);rw [g] at j;have G:z^(2*M)=z^4*z^(2*M-4):=by rw [← XI,show 4+(2*M-4)=2*M by omega]
  have Q:((∑ i:Fin N,c i*qe (w i*z))/z^4 - 2*(∑ i:Fin N,c i*(w i)^4)*(zeta 5:J))/z^(2*M-4) - 2*(∑ i:Fin N,c i*(w i)^(2*M))*(zeta (2*M+1):J)=((∑ i:Fin N,c i*q0 1 (w i*z)) - (2*(∑ i:Fin N,c i*(w i)^4)*(zeta 5:J)*z^4+2*(∑ i:Fin N,c i*(w i)^(2*M))*(zeta (2*M+1):J)*z^(2*M)))/z^(2*M):=by unfold qe;set S:=∑ i:Fin N,c i*q0 1 (w i*z);rw [G];field_simp [A,F];ring
  rw [Q,X7,X6];have q:(0:D) < ‖z‖^(2*M):=pow_pos (norm_pos_iff.mpr f) _
  calc _<=(B*‖z‖^(2*M+2))/‖z‖^(2*M):=X2 j q.le
   _=B*‖z‖^2:=by rw [XI];field_simp [q.ne']
 have p:Tendsto (fun z:J=>B*‖z‖^2) (𝓝[≠] 0) (𝓝 0):=by simpa using (((continuous_norm.pow 2).const_mul B).tendsto (0:J)).mono_left (ZJ (s:={0}ᶜ))
 exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _=>ZW _) e p)
lemma y4 (n m:ℕ):yj n m=(H n m:J):=by unfold yj H;push_cast;rfl
lemma KH (k:ℕ):KC k=(L k:J):=by unfold KC L;simp only [y4];push_cast;rfl
lemma Ke (k:ℕ):yz k=(w k:J):=by unfold yz w;push_cast;rfl
lemma H_C_succ (n m:ℕ) :yj (n+1) m=yj n m+1/((n+1:ℕ):J)^m:=by
 unfold yj;have a:Icc 1 (n+1)=insert (n+1) (Icc 1 n):=by ext j;simp only [Zy,Finset.mem_insert];omega
 rw [a,Finset.sum_insert (by simp),add_comm]
lemma Kr {k m:ℕ} (e:1<=k) :yj (2*k) m=yj (2*k-1) m+1/(2*(k:J))^m:=by
 have a:2*k=(2*k-1)+1:=by omega
 conv_lhs=>rw [a]
 rw [H_C_succ];have d:(((2*k-1)+1:ℕ):J)=2*(k:J):=by exact_mod_cast a.symm
 rw [d]
lemma Rt (k:ℕ):qh k 0 0 0 0=yz k:=by unfold qh qY qZ y0 y1 qF qG qH ql;simp
lemma Gu (k:ℕ) (d:1<=k) :y6 (2*(k:J)-1) 0 (q1 0 0 0) (q9 0 0 0) (q6 0 0 0)/(262144*(k:J)^9)=(P k:J):=by have a:(k:J)≠0:=ZL (by omega);unfold y6 q9 q1 KX q6 P;push_cast;field_simp [a];ring
lemma GR (k:ℕ) (a:1<=k):M1 k 0 0 0 0=((w k*P k:D):J):=by unfold M1;rw [Rt,mul_div_assoc,Gu k a,Ke];push_cast;rfl
lemma G5 (k:ℕ) :qm k 0 0 0 0=-4*KC k-4/(4*(k:J)-1)-16/(k:J):=by
 unfold qm qY qZ y0 y1 qF qG qH ql;have d:∀ a:D,q0 a 0=0:=fun a=>by unfold q0;simp
 simp [d]
lemma uM (k:ℕ) (e:1<=k) :qd k 0 0 0 0=((w k*Z5 k:D):J):=by
 have a:(k:J)≠0:=ZL (by omega)
 have d:4*(k:J)-1≠0:=by
  have:(1:D)<=(k:D):=by exact_mod_cast e
  intro h;have:=ZP Complex.re h;simp at this;linarith
 unfold qd;rw [Rt,G5,Ke,KH];unfold y6 y3 q9 q1 KX q6 Z5 P R5;push_cast;field_simp [a,d];ring
lemma zP {h h':D->D} {x M:D}
   (j:h 0=0) (i:∀ y,HasDerivAt h (h' y) y)
   (k:∀ y,|y| <= |x| -> |h' y| <=M) : |h x| <=M* |x|:=by
 rcases lt_trichotomy x 0 with hx | rfl | hx
 · obtain ⟨c,g,a⟩:=exists_hasDerivAt_eq_slope h h' hx
    (fun y _=>(i y).continuousAt.continuousWithinAt) (fun y _=>i y)
   have d : |c| <= |x|:=by rw [abs_of_neg hx,abs_le];constructor <;> linarith [g.1,g.2]
   have e:h x=h' c*x:=by rw [j,zero_sub,zero_sub,neg_div_neg_eq] at a;have f:x≠0:=hx.ne;field_simp [f] at a;linarith
   rw [e,Xk];exact ZY (k c d) (Xh x)
 · simp [j]
 · obtain ⟨c,g,a⟩:=exists_hasDerivAt_eq_slope h h' hx
    (fun y _=>(i y).continuousAt.continuousWithinAt) (fun y _=>i y)
   have d : |c| <= |x|:=by rw [Xi hx,abs_le];constructor <;> linarith [g.1,g.2]
   have e:h x=h' c*x:=by rw [j,XD,XD] at a;have f:x≠0:=hx.ne';field_simp [f] at a;linarith
   rw [e,Xk,Xi hx];exact ZY (k c d) hx.le
lemma Sm {x:D} (i : |x| <=1) :
  |Real.sin x-(x-x^3/6+x^5/120)| <= |x| ^7/100:=by
 let a:D->D:=fun t=>Real.cos t-(1-t^2/2+t^4/24);let e:D->D:=fun t=>Real.sin t-(t-t^3/6+t^5/120)
 have d:∀ y,|y| <= |x| -> |a y| <= |x| ^6/100:=by
  intro y f
  have j:=zP (h:=a) (h':=fun t=>-(Real.sin t-(t-t^3/6)))
   (x:=y) (M:=|y| ^5/100) (by simp [a])
   (fun t=>by
    have h:=(Real.hasDerivAt_cos t).sub
     (((hasDerivAt_const t (1:D)).sub ((ZF 2 t).div_const 2)).add
      ((ZF 4 t).div_const 24))
    exact h.congr_deriv (by ring))
   (fun t g=>by
    rw [Xl]
    exact ZQ (Real.sin_bound (ZQ g (ZQ f i)))
     (X2 (X0 (Xh _) g 5) (by norm_num)))
  calc |a y| <= |y| ^5/100* |y|:=j
   _= |y| ^6/100:=by ring
   _<= |x| ^6/100:=X2 (X0 (Xh _) f 6) (by norm_num)
 have k:=zP (h:=e) (h':=a) (x:=x) (M:=|x| ^6/100)
  (by simp [e])
  (fun t=>by
   have h:=(Real.hasDerivAt_sin t).sub
    (((ZE t).sub ((ZF 3 t).div_const 6)).add
     ((ZF 5 t).div_const 120))
   exact h.congr_deriv (by dsimp only [a];ring))
  d
 calc |e x| <= |x| ^6/100* |x|:=k
  _= |x| ^7/100:=by ring
lemma Mj :Tendsto (fun x:D=>16*((Real.sin (π*(x/2))/(π*(x/2)))^4 - Real.sin (π*x)/(π*x))/(x^4*(Real.sin (π*x)/(π*x))))
    (𝓝[≠] 0) (𝓝 (6*zeta 4)):=by
 let f:D->D:=fun u=>Real.sin u/u;let a:D->D:=fun u=>1-u^2/6+u^4/120
 have d:∀ c:D,c≠0->Tendsto (fun x:D=>(f (c*x)-a (c*x))/x^4) (𝓝[≠] 0) (𝓝 0):=fun c p=>by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (g:=fun x=>|c| ^6/100* |x| ^2) (Eventually.of_forall fun _=>ZW _) ?_ ?_)
  · filter_upwards [ZJ (ball_mem_nhds (0:D) (show (0:D) < 1/(|c| +1) by positivity)),ZI] with x k v
    have e:x≠0:=ZG v;have y : |x| < 1/(|c| +1):=by simpa [Real.dist_eq] using k
    have A : |c*x| <=1:=by
      rw [Xk]
      exact (ZX y.le (Xh c)).trans
       (by rw [mul_one_div,div_le_one (by positivity)];linarith)
    have q:=Sm A;have F:(f (c*x)-a (c*x))/x^4=(Real.sin (c*x)-(c*x-(c*x)^3/6+(c*x)^5/120))/(c*x^5):=by dsimp only [f,a];field_simp [p,e]
    rw [XD,Z,F,abs_div,Xk,abs_pow]
    calc |Real.sin (c*x)-(c*x-(c*x)^3/6+(c*x)^5/120)| / (|c| * |x| ^5)
       <=(|c*x| ^7/100)/(|c| * |x| ^5):=X2 q (by positivity)
      _= |c| ^6/100* |x| ^2:=by rw [Xk,XG];have U : |c| ≠0:=abs_ne_zero.mpr p;have G : |x| ≠0:=abs_ne_zero.mpr e;field_simp [U,G]
  · have:=((by fun_prop:Continuous (fun x:D=>|c| ^6/100* |x| ^2)).tendsto 0).mono_left
      (ZJ (s:={0}ᶜ))
    simpa using this
 have i:∀ c:D,c≠0->Tendsto (fun x:D=>f (c*x)) (𝓝[≠] 0) (𝓝 1):=fun c p=>by
  have W:Tendsto (fun x:D=>a (c*x)) (𝓝[≠] 0) (𝓝 1):=by
    have:=((by fun_prop:Continuous (fun x:D=>a (c*x))).tendsto 0).mono_left (ZJ (s:={0}ᶜ))
    simpa [a] using this
  have M:Tendsto (fun x:D=>x^4) (𝓝[≠] 0) (𝓝 0):=(by simpa using ((continuous_pow 4).tendsto (0:D)).mono_left (ZJ (s:={0}ᶜ)));have h:=((d c p).mul M).add W;rw [zero_mul,XB] at h
  refine h.congr' ?_
  filter_upwards [ZI] with x k
  have e:x≠0:=ZG k;field_simp [e];ring
 have q:=d π Zv;have Y:=d (π/2) (div_ne_zero Zv two_ne_zero);have m:=i (π/2) (div_ne_zero Zv two_ne_zero);have N:=i π Zv
 have n:Tendsto (fun x:D=>a (π/2*x)) (𝓝[≠] 0) (𝓝 1):=by
  have:=((by fun_prop:Continuous (fun x:D=>a (π/2*x))).tendsto 0).mono_left (ZJ (s:={0}ᶜ))
  simpa [a] using this
 have r:Tendsto (fun x:D=>f (π/2*x)^3+f (π/2*x)^2*a (π/2*x)+f (π/2*x)*a (π/2*x)^2+a (π/2*x)^3) (𝓝[≠] 0) (𝓝 4):=by
  have:=(((m.pow 3).add ((m.pow 2).mul n)).add (m.mul (n.pow 2))).add (n.pow 3)
  simpa [show (1:D)+1+1+1=4 by norm_num] using this
 have j:Tendsto (fun x:D=>(a (π/2*x)^4-a (π*x))/x^4)
    (𝓝[≠] 0) (𝓝 (π^4/240)):=by
  let Q:D->D:=fun x=>π^4/240+(π*x)^2*π^4*(-19/34560+257/16588800*(π*x)^2-19/66355200*(π*x)^4+1/294912000*(π*x)^6-1/42467328000*(π*x)^8+1/13589544960000*(π*x)^10)
  have hQ:Tendsto Q (𝓝[≠] 0) (𝓝 (π^4/240)):=by
    have:=((by fun_prop:Continuous Q).tendsto 0).mono_left (ZJ (s:={0}ᶜ))
    simpa [Q] using this
  refine hQ.congr' ?_
  filter_upwards [ZI] with x k
  have e:x≠0:=ZG k;dsimp only [Q,a];field_simp [e];ring
 have t:Tendsto (fun x:D=>16*((f (π*(x/2)))^4-f (π*x))/x^4)
    (𝓝[≠] 0) (𝓝 (π^4/15)):=by
  have l:=(((Y.mul r).add j).sub q).const_mul 16;rw [zero_mul,XB,XD,show (16:D)*(π^4/240)=π^4/15 by ring] at l
  refine l.congr' ?_
  filter_upwards [ZI] with x k
  have e:x≠0:=ZG k;rw [show π*(x/2)=π/2*x by ring];field_simp [e];ring
 have R:=t.div N one_ne_zero;rw [div_one,show π^4/15=6*zeta 4 by rw [Rf];ring] at R
 exact R.congr fun x=>by dsimp only [f,Pi.div_apply];rw [div_div]
lemma Gf (z:J):sinc_pi (-z)=sinc_pi z:=by
 by_cases h:z=0
 · subst h;simp [sinc_pi]
 · unfold sinc_pi;rw [if_neg (neg_ne_zero.mpr h),if_neg h,mul_neg,Complex.sin_neg];ring
lemma MG (x:D) (a:x≠0) :sinc_pi (x:J)=((Real.sin (π*x)/(π*x):D):J):=by unfold sinc_pi;rw [if_neg (ZK a)];push_cast;rfl
lemma RS:HasSum (fun k:ℕ=>w (k+1)*P (k+1)) (6*zeta 4):=by
 have hM:Summable (fun k:ℕ=>(10:D)^21*(((k+1:ℕ):D)^12*(1/4096:D)^(k+1))):=
  ((summable_nat_add_iff 1).mpr (summable_pow_mul_geom 12 (by norm_num) (by norm_num))).mul_left _
 have n:DifferentiableOn J (fun z:J=>∑' k:ℕ,M1 (k+1) (z/2) (z/2) (z/2) (-z/2))
   (ball 0 (1/20)):=
  KK isOpen_ball
   (fun z=>z/2) (fun z=>z/2) (fun z=>z/2) (fun z=>-z/2)
   (ZB.div_const _) (ZB.div_const _)
   (ZB.div_const _) (ZB.neg.div_const _)
   fun z hz=>by
    have v6:‖z‖ < 1/20:=(by simpa using hz);have a:‖z/2‖<=1/30:=by rw [X7,XP];linarith
    have f:‖-z/2‖<=1/30:=by rw [X7,Xb,XP];linarith
    exact ⟨a,a,a,f⟩
 have g:ContinuousAt (fun z:J=>∑' k:ℕ,M1 (k+1) (z/2) (z/2) (z/2) (-z/2)) 0:=
  (n.differentiableAt (ball_mem_nhds 0 (by norm_num))).continuousAt
 have Y:Tendsto (fun x:D=>∑' k:ℕ,M1 (k+1) ((x:J)/2) ((x:J)/2) ((x:J)/2) (-(x:J)/2))
   (𝓝[≠] 0) (𝓝 (∑' k:ℕ,M1 (k+1) 0 0 0 0)):=by
  have e:=g.tendsto.comp (Complex.continuous_ofReal.tendsto (0:D));simp only [comp_def,zero_div,neg_zero] at e;exact e.mono_left (ZJ (s:={0}ᶜ))
 have v0:Tendsto (fun x:D=>∑' k:ℕ,M1 (k+1) ((x:J)/2) ((x:J)/2) ((x:J)/2) (-(x:J)/2))
   (𝓝[≠] 0) (𝓝 ((6*zeta 4:D):J)):=by
  have hR:=(Complex.continuous_ofReal.tendsto (6*zeta 4)).comp Mj
  refine hR.congr' ?_
  filter_upwards [ZJ (ball_mem_nhds (0:D) (show (0:D) < 1/20 by norm_num)),ZI] with x hx W
  have i:x≠0:=ZG W;have v7 : |x| < 1/20:=by simpa [Real.dist_eq] using hx
  have a:‖(x:J)/2‖ < 1/30:=by rw [X7,T,Z,XP];linarith
  have f:‖-(x:J)/2‖ < 1/30:=by rw [X7,Xb,T,Z,XP];linarith
  have r:=G4 a a a f;unfold Kz qQ qa qF qG qH ql qY qZ y0 y1 at r;have t:((x:J)/2+(x:J)/2+(x:J)/2 - -(x:J)/2)/2=(x:J):=by ring
  have v:((x:J)/2+(x:J)/2-(x:J)/2+-(x:J)/2)/2=0:=(by ring);have y:((x:J)/2-(x:J)/2+(x:J)/2+-(x:J)/2)/2=0:=by ring
  have A:(-((x:J)/2)+(x:J)/2+(x:J)/2+-(x:J)/2)/2=0:=(by ring);have F:((x:J)/2+(x:J)/2+(x:J)/2+-(x:J)/2)/2=(x:J)/2:=by ring
  have G:((x:J)/2+(x:J)/2-(x:J)/2 - -(x:J)/2)/2=(x:J)/2:=(by ring);have M:((x:J)/2-(x:J)/2+(x:J)/2 - -(x:J)/2)/2=(x:J)/2:=by ring
  have N:((x:J)/2-(x:J)/2-(x:J)/2+-(x:J)/2)/2=-((x:J)/2):=(by ring);rw [t,v,y,A,F,G,M,N,Rp,show -(x:J)/2=-((x:J)/2) by ring,Gf] at r;have j:sinc_pi (x:J)≠0:=qI (by rw [T,Z];linarith)
  have v1:(x:J)≠0:=ZK i;have l:∑' k:ℕ,M1 (k+1) ((x:J)/2) ((x:J)/2) ((x:J)/2) (-((x:J)/2))=16*((sinc_pi ((x:J)/2))^4-sinc_pi (x:J))/((x:J)^4*sinc_pi (x:J)):=by have Q:(x:J)^4*sinc_pi (x:J)≠0:=Xp (Xq 4 v1) j;field_simp [Q];linear_combination -16*r
  have d:-(x:J)/2=-((x:J)/2):=(by ring);rw [d,l];have R:=MG x i;have m:=MG (x/2) (div_ne_zero i two_ne_zero);simp only [ofReal_div,ofReal_ofNat] at m;rw [R,m];dsimp only [comp_def];push_cast;rfl
 have U:(∑' k:ℕ,M1 (k+1) 0 0 0 0)=((6*zeta 4:D):J):=Xz Y v0
 have p:Summable (fun k:ℕ=>M1 (k+1) 0 0 0 0):=by
  refine ZN hM fun k=>?_
  have h:=Mq (k:=k+1) (by omega) (⟨by simp,by simp,by simp,by simp⟩:f6 0 0 0 0);linarith [show (10:D)^21*((k+1:ℕ):D)^12*(1/4096:D)^(k+1)=(10:D)^21*(((k+1:ℕ):D)^12*(1/4096:D)^(k+1)) by ring]
 have q:HasSum (fun k:ℕ=>((w (k+1)*P (k+1):D):J)) ((6*zeta 4:D):J):=by rw [← U];exact p.hasSum.congr_fun fun k=>(GR (k+1) (by omega)).symm
 exact Complex.hasSum_ofReal.mp q
lemma zQ :Summable (fun k:ℕ=>(10:D)^26*(1+qy)*(((k+1:ℕ):D)^13*(1/4096:D)^(k+1))):=
 ((summable_nat_add_iff 1).mpr (summable_pow_mul_geom 13 (by norm_num) (by norm_num))).mul_left _
def KS (m:J):J:=43680*m^4+41264*m^3+17360*m^2+3728*m+336
def zU (m:J):J:=174720*m^3+123792*m^2+34720*m+3728
lemma yI {N:ℕ} (k M:ℕ) (f:1<=k) (h:1<=M) (c w:Fin N->J) (S:J)
  (e:∀ r:ℕ,r < M-1->∑ i:Fin N,c i*(w i)^(2*r+2)=0)
  (j:2*(∑ i:Fin N,c i*(w i)^(2*M))=S) :
  fa (fun z=>∑ i:Fin N,c i*q0 (k:D) (w i*z)) 0
   (S*((zeta (2*M+1):J)-yj (k-1) (2*M+1))) (2*M):=by
 have g:=KR (a:=(k:D)) (by exact_mod_cast f) M h c w e;have d:(∑' n:ℕ,(1:J)/((n:J)+((k:D):J))^(2*M+1))=(zeta (2*M+1):J)-yj (k-1) (2*M+1):=by simpa [Zb] using yq (k:=k) (m:=2*M+1) f (by omega)
 rw [j,d] at g;exact Tendsto.congr (fun z=>by rw [XD]) g
lemma Kn {k p:ℕ} {f a d e g i:J->J} {j l m:J}
  (q:fa g 0 j p) (r:fa i 0 l p) (s:j+l=m)
  (n:∀ z,-4*KC k-4/(4*(k:J)-1)-16/(k:J)+g z+i z=qm k (f z) (a z) (d z) (e z)) :
  fa (fun z=>qm k (f z) (a z) (d z) (e z))
   (-4*KC k-4/(4*(k:J)-1)-16/(k:J)) m p:=by
 have h:=((fa.const (-4*KC k-4/(4*(k:J)-1)-16/(k:J)) p).add q).add r;rw [XC,XC,XB,s] at h;exact h.congr n
lemma Kg {k p:ℕ} (r:1<=k) (s:1<=p)
  {l a d e:J->J} {g q i t f:J}
  (m:fa (fun z=>qh k (l z) (a z) (d z) (e z)/(262144*(k:J)^9))
   (yz k/(262144*(k:J)^9)) (yz k*g/(262144*(k:J)^9)) p)
  (v:fa (fun z=>y6 (2*(k:J)-1) (l z) (q1 (a z) (d z) (e z))
    (q9 (a z) (d z) (e z)) (q6 (a z) (d z) (e z)))
   (4*(2*(k:J))^9*KS (2*(k:J)-1)) q p)
  (n:fa (fun z=>y3 (2*(k:J)-1) (l z) (q1 (a z) (d z) (e z))
    (q9 (a z) (d z) (e z)) (q6 (a z) (d z) (e z)))
   (4*(9*(2*(k:J))^8*KS (2*(k:J)-1)+(2*(k:J))^9*zU (2*(k:J)-1))) i p)
  (G:fa (fun z=>qm k (l z) (a z) (d z) (e z))
   (-4*KC k-4/(4*(k:J)-1)-16/(k:J)) t p)
  (x:-(1/4:J)*(yz k/(262144*(k:J)^9))*(4*(2*(k:J))^9*KS (2*(k:J)-1)*t+q*(-4*KC k-4/(4*(k:J)-1)-16/(k:J))+2*i)+-(1/4:J)*(yz k*g/(262144*(k:J)^9))*(4*(2*(k:J))^9*KS (2*(k:J)-1)*(-4*KC k-4/(4*(k:J)-1)-16/(k:J))+2*(4*(9*(2*(k:J))^8*KS (2*(k:J)-1)+(2*(k:J))^9*zU (2*(k:J)-1))))=f) :
  fa (fun z=>qd k (l z) (a z) (d z) (e z)) (qd k 0 0 0 0) f p:=by
 have y:(k:J)≠0:=ZL (by omega)
 have A:4*(k:J)-1≠0:=by
  have:(1:D)<=(k:D):=by exact_mod_cast r
  intro h;have:=ZP Complex.re h;simp at this;linarith
 have j:=(m.const_mul (-(1/4:J))).mul s ((v.mul s G).add (n.const_mul 2));have F:-(1/4:J)*(yz k/(262144*(k:J)^9))*(4*(2*(k:J))^9*KS (2*(k:J)-1)*(-4*KC k-4/(4*(k:J)-1)-16/(k:J))+2*(4*(9*(2*(k:J))^8*KS (2*(k:J)-1)+(2*(k:J))^9*zU (2*(k:J)-1))))=qd k 0 0 0 0:=by rw [uM k r,Ke,KH];unfold KS zU Z5 P R5;push_cast;field_simp [y,A];ring
 rw [F,x] at j;exact j.congr fun z=>by unfold qd;rfl
lemma Ru (z:J) :qF (z/2) (z/2) (z/2) (-z/2)=z∧qG (z/2) (z/2) (z/2) (-z/2)=0∧qH (z/2) (z/2) (z/2) (-z/2)=0∧ql (z/2) (z/2) (z/2) (-z/2)=0∧qY (z/2) (z/2) (z/2) (-z/2)=z/2∧qZ (z/2) (z/2) (z/2) (-z/2)=z/2∧y0 (z/2) (z/2) (z/2) (-z/2)=z/2∧y1 (z/2) (z/2) (z/2) (-z/2)=-z/2:=by unfold qF qG qH ql qY qZ y0 y1;refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩
lemma SD {z:J} (p:‖z‖ < 1/20) (f:z≠0) :(∑' k:ℕ,qd (k+1) (z/2) (z/2) (z/2) (-z/2))=8*(qe z-4*qe (z/2))/z^4:=by
 have h:‖z/2‖ < 1/30:=by rw [X7,XP];linarith
 have j:‖-z/2‖ < 1/30:=by rw [X7,Xb,XP];linarith
 have e:=uy h h h j;have d:=Ru z;unfold KQ qc qa qN at e;rw [d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,d.2.2.2.2.2.2.2] at e;have l:qe 0=0:=by unfold qe q0;simp
 have m:qe (-z/2)=qe (z/2):=by rw [show -z/2=-(z/2) by ring];exact qW (a:=1) (z/2)
 rw [l,m] at e;have n:z^8≠0:=Xq 8 f;have g:z^4≠0:=Xq 4 f;rw [eq_div_iff g];have i:z^8*(∑' k:ℕ,qd (k+1) (z/2) (z/2) (z/2) (-z/2))=z^4*(8*(qe z-4*qe (z/2))):=by linear_combination 256*e
 exact mul_left_cancel₀ g (by linear_combination i)
theorem SE:HasSum (fun k:ℕ=>w (k+1)*Z5 (k+1)) (12*zeta 5):=by
 have g:DifferentiableOn J (fun z:J=>∑' k:ℕ,qd (k+1) (z/2) (z/2) (z/2) (-z/2))
   (ball 0 (1/20)):=
  yH isOpen_ball
   (fun z=>z/2) (fun z=>z/2) (fun z=>z/2) (fun z=>-z/2)
   (ZB.div_const _) (ZB.div_const _)
   (ZB.div_const _) (ZB.neg.div_const _)
   fun z t=>by
    have N:‖z‖ < 1/20:=(by simpa using t);have p:‖z/2‖<=1/30:=by rw [X7,XP];linarith
    have x:‖-z/2‖<=1/30:=by rw [X7,Xb,XP];linarith
    exact ⟨p,p,p,x⟩
 have e:ContinuousAt (fun z:J=>∑' k:ℕ,qd (k+1) (z/2) (z/2) (z/2) (-z/2)) 0:=
  (g.differentiableAt (ball_mem_nhds 0 (by norm_num))).continuousAt
 have y:Tendsto (fun z:J=>∑' k:ℕ,qd (k+1) (z/2) (z/2) (z/2) (-z/2))
   (𝓝[≠] 0) (𝓝 (∑' k:ℕ,qd (k+1) 0 0 0 0)):=by
  have:=e.tendsto.mono_left (ZJ (s:={0}ᶜ))
  simpa only [zero_div,neg_zero] using this
 have q:Tendsto (fun z:J=>8*(qe z-4*qe (z/2))/z^4) (𝓝[≠] 0) (𝓝 ((12*zeta 5:D):J)):=by
  let c:Fin 2->J:=![8,-32];let f:Fin 2->J:=![1,1/2]
  have A:=KR (a:=1) le_rfl 2 (by omega) c f fun r Q=>by
   have F:r=0:=(by omega);subst F;simp [sum_univ_two,c,f];ring
  have G:(∑' n:ℕ,(1:J)/((n:J)+(1:D))^5)=(zeta 5:J):=by have h:=yq (k:=1) (m:=5) le_rfl (by omega);simpa [yj] using h
  have d:2*(∑ i:Fin 2,c i*(f i)^4)*(∑' n:ℕ,(1:J)/((n:J)+(1:D))^5)=((12*zeta 5:D):J):=by rw [G];simp only [sum_univ_two,XN,XO,c,f];push_cast;ring
  rw [d] at A
  refine A.congr fun z=>?_
  simp [sum_univ_two,c,f,qe];ring
 have M:Tendsto (fun z:J=>∑' k:ℕ,qd (k+1) (z/2) (z/2) (z/2) (-z/2))
   (𝓝[≠] 0) (𝓝 ((12*zeta 5:D):J)):=by
  refine q.congr' ?_
  filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/20)),ZI] with z t v
  exact (SD (by simpa using t) (ZG v)).symm
 have d:(∑' k:ℕ,qd (k+1) 0 0 0 0)=((12*zeta 5:D):J):=Xz y M
 have j:Summable (fun k:ℕ=>qd (k+1) 0 0 0 0):=by
  refine ZN zQ fun k=>?_
  have h:=KZ (k:=k+1) (by omega) (⟨by simp,by simp,by simp,by simp⟩:f6 0 0 0 0);linarith [show (10:D)^26*(1+qy)*((k+1:ℕ):D)^13*(1/4096:D)^(k+1)=(10:D)^26*(1+qy)*(((k+1:ℕ):D)^13*(1/4096:D)^(k+1)) by ring]
 have l:HasSum (fun k:ℕ=>((w (k+1)*Z5 (k+1):D):J)) ((12*zeta 5:D):J):=by rw [← d];exact j.hasSum.congr_fun fun k=>(uM (k+1) (by omega)).symm
 exact Complex.hasSum_ofReal.mp l
lemma Kq {R:D} (s:0 < R) (p:ℕ)
  (g a d e:J->J)
  (r:DifferentiableOn J g (ball 0 R)) (l:DifferentiableOn J a (ball 0 R))
  (m:DifferentiableOn J d (ball 0 R)) (n:DifferentiableOn J e (ball 0 R))
  (f:g 0=0∧a 0=0∧d 0=0∧e 0=0)
  (i:∀ z∈ball (0:J) R,f6 (g z) (a z) (d z) (e z))
  {c:ℕ->D} {L:D}
  (q:∀ k:ℕ,fa (fun z=>qd (k+1) (g z) (a z) (d z) (e z))
   (qd (k+1) 0 0 0 0) (c k:J) p)
  (v:Tendsto (fun z=>((∑' k:ℕ,qd (k+1) (g z) (a z) (d z) (e z)) - ((12*zeta 5:D):J))/z^p) (𝓝[≠] 0) (𝓝 (L:J))) :
  HasSum c L:=by
 have j:(∑' k:ℕ,qd (k+1) (g 0) (a 0) (d 0) (e 0))=((12*zeta 5:D):J):=by rw [f.1,f.2.1,f.2.2.1,f.2.2.2,← (Complex.hasSum_ofReal.mpr SE).tsum_eq];congr 1;ext k;exact uM (k+1) (by omega)
 refine Complex.hasSum_ofReal.mp (hasSum_of_tendsto_div_pow s p zQ
  (fun k=>Kk k g a d e r l m n i)
  (fun k z t=>by
   have h:=KZ (k:=k+1) (by omega) (i z t)
   linarith [show (10:D)^26*(1+qy)*((k+1:ℕ):D)^13*(1/4096:D)^(k+1)=(10:D)^26*(1+qy)*(((k+1:ℕ):D)^13*(1/4096:D)^(k+1)) by ring])
  (fun k=>by rw [f.1,f.2.1,f.2.2.1,f.2.2.2];exact q k)
  (by
    rwa [j]))
lemma RM (k:ℕ) (l:1<=k) :fa (fun z:J=>qd k (z/2) (z/2) (z/2) (-z/2))
   (qd k 0 0 0 0) ((w k*f7 k:D):J) 2:=by
 have s:(k:J)≠0:=ZL (by omega)
 have t:4*(k:J)-1≠0:=by
  have:(1:D)<=(k:D):=by exact_mod_cast l
  intro h;have:=ZP Complex.re h;simp at this;linarith
 have e:fa (fun z=>qh k (z/2) (z/2) (z/2) (-z/2)/(262144*(k:J)^9))
   (yz k/(262144*(k:J)^9))
   (yz k*(-2*yj (k-1) 2+yj (2*k) 2)/(262144*(k:J)^9)) 2:=
  Kp (by omega)
   (fun z=>∏ j∈Icc 1 (k-1),(1-z^2/(4*(j:J)^2))^8)
   (fun z=>by
    have a:=Ru z;unfold qh;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2];congr 1
    · congr 1;exact Xs rfl fun j _=>by ring
    · exact Xs rfl fun m _=>by ring)
   (by
    have h:=zL (k-1) 2 8 (by omega) (-(1/4:J));rw [show (8:ℕ)*-(1/4:J)*yj (k-1) 2=-2*yj (k-1) 2 by push_cast;ring] at h
    exact h.congr fun z=>Xs rfl fun j _=>by ring)
 set m:J:=2*(k:J)-1;set d:J:=2*(k:J);set n:J:=29088*m^4+38832*m^3+23888*m^2+6672*m+720;set p:J:=116352*m^3+116496*m^2+47776*m+6672
 have i:fa (fun z=>y6 m (z/2) (q1 (z/2) (z/2) (-z/2))
    (q9 (z/2) (z/2) (-z/2)) (q6 (z/2) (z/2) (-z/2)))
   (4*d^9*KS m) (-8*d^7*n) 2:=
  fa.fY (g:=fun z=>(16*d^7*(4792*m^2+3348*m+604))*z+(-256*d^6*(94*m+31))*z^3+(64*51*d^4*(2*m+1))*z^5+(-160*d^2*(2*m+1)*4)*z^7+(8*(2*m+1)*8)*z^9)
   (fun z=>by unfold y6 q9 q1 KX q6 KS;dsimp only [m,d,n];ring) (by fun_prop)
 have f:fa (fun z=>y3 m (z/2) (q1 (z/2) (z/2) (-z/2))
    (q9 (z/2) (z/2) (-z/2)) (q6 (z/2) (z/2) (-z/2)))
   (4*(9*d^8*KS m+d^9*zU m)) (-8*(7*d^6*n+d^7*p)) 2:=
  fa.fY (g:=fun z=>
   (16*(7*d^6*(4792*m^2+3348*m+604)+d^7*(9584*m+3348)))*z+
   (-256*(6*d^5*(94*m+31)+d^6*94))*z^3+
   (64*51*(4*d^3*(2*m+1)+d^4*2))*z^5+
   (-160*(2*d*(2*m+1)+d^2*2)*4)*z^7+(16*8)*z^9)
   (fun z=>by unfold y3 q9 q1 KX q6 KS zU;dsimp only [m,d,n,p];ring) (by fun_prop)
 have q:fa (fun z=>qm k (z/2) (z/2) (z/2) (-z/2))
   (-4*KC k-4/(4*(k:J)-1)-16/(k:J))
   (4*(yj (k-1) 3-yj (2*k) 3)) 2:=
  Kn
   (yI k 1 l le_rfl ![-8] ![1/2] (-4) (fun r v=>by omega) (by simp;ring))
   (yI (2*k+1) 1 (by omega) le_rfl ![2] ![1] 4 (fun r v=>by omega) (by simp;ring))
   (by simp only [Nat.add_sub_cancel];ring) fun z=>by
    have a:=Ru z;unfold qm;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2,show q0 (k:D) (-z/2)=q0 (k:D) (z/2) by rw [show -z/2=-(z/2) by ring];exact qW _,show q0 ((2*k+1:ℕ):D) 0=0 by unfold q0;simp]
    simp only [Fin.sum_univ_one,XN,XF,show (1/2:J)*z=z/2 by ring];ring
 refine Kg l (by omega) e i f q ?_
 rw [Kr (m:=2) l,Kr (m:=3) l,Ke,KH,y4,y4,y4,y4];unfold f7 Z5 P R5 KS zU;dsimp only [m,d,n,p];push_cast;field_simp [s,t];ring
theorem Gv:HasSum (fun k:ℕ=>w (k+1)*f7 (k+1)) (15*zeta 7):=by
 refine Kq (R:=1/20) (by norm_num) 2
  (fun z=>z/2) (fun z=>z/2) (fun z=>z/2) (fun z=>-z/2)
  (ZB.div_const _) (ZB.div_const _)
  (ZB.div_const _) (ZB.neg.div_const _)
  ⟨by ring,by ring,by ring,by ring⟩
  (fun z g=>by
   have l:‖z‖ < 1/20:=(by simpa using g);have f:‖z/2‖<=1/30:=by rw [X7,XP];linarith
   exact ⟨f,f,f,by rw [X7,Xb,XP];linarith⟩)
  (fun k=>RM (k+1) (by omega)) ?_
 let c:Fin 2->J:=![8,-32];let a:Fin 2->J:=![1,1/2]
 have j:=KE (N:=2) 3 le_rfl c a
  (by simp [sum_univ_two,c,a];ring) (fun r m n=>by omega)
 have d:2*(∑ i:Fin 2,c i*(a i)^4)*(zeta 5:J)=((12*zeta 5:D):J):=by simp only [sum_univ_two,XN,XO,c,a];push_cast;ring
 have e:2*(∑ i:Fin 2,c i*(a i)^6)*(zeta 7:J)=((15*zeta 7:D):J):=by simp only [sum_univ_two,XN,XO,c,a];push_cast;ring
 simp only [show 2*3-4=2 by norm_num,show 2*3=6 by norm_num,show 2*3+1=7 by norm_num,d,e] at j
 refine j.congr' ?_
 filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/20)),ZI] with z g h
 rw [SD (by simpa using g) (Set.mem_compl_singleton_iff.mp h)];simp [sum_univ_two,c,a];ring
def qJ:J:=(1+I)/2
def qs:J:=(1-I)/2
lemma Mc:qJ^2=I/2:=by unfold qJ;rw [XH];linear_combination (1/4:J)*Z4
lemma Md:qs^2=-I/2:=by unfold qs;rw [XH];linear_combination (1/4:J)*Z4
lemma Me:qJ^4=-(1/4:J):=by
 calc qJ^4=(qJ^2)^2:=by ring
  _=(I/2)^2:=by rw [Mc]
  _=-(1/4:J):=by rw [XH,Z4];ring
lemma MZ:qs^4=-(1/4:J):=by
 calc qs^4=(qs^2)^2:=by ring
  _=(-I/2)^2:=by rw [Md]
  _=-(1/4:J):=by rw [XH,neg_sq,Z4];ring
lemma G7:‖qJ‖<=1:=by
 unfold qJ;rw [X7,XP]
 have:=X8 (1:J) I;rw [Xc,Z6] at this;linarith
lemma G8:‖qs‖<=1:=by
 unfold qs;rw [X7,XP]
 have:=X9 (1:J) I;rw [Xc,Z6] at this;linarith
lemma Rv (z:J) :qF (qJ*z) (qJ*z) (qs*z) (-qs*z)=z∧qG (qJ*z) (qJ*z) (qs*z) (-qs*z)=I*z∧qH (qJ*z) (qJ*z) (qs*z) (-qs*z)=0∧ql (qJ*z) (qJ*z) (qs*z) (-qs*z)=0∧qY (qJ*z) (qJ*z) (qs*z) (-qs*z)=qJ*z∧qZ (qJ*z) (qJ*z) (qs*z) (-qs*z)=qJ*z∧y0 (qJ*z) (qJ*z) (qs*z) (-qs*z)=qs*z∧y1 (qJ*z) (qJ*z) (qs*z) (-qs*z)=-qs*z:=by unfold qF qG qH ql qY qZ y0 y1 qJ qs;refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩
lemma Gw {z:J} (p:‖z‖ < 1/40) (h:z≠0) :(∑' k:ℕ,qd (k+1) (qJ*z) (qJ*z) (qs*z) (-qs*z))=2*(qe z+qe (I*z)-2*qe (qJ*z)-2*qe (qs*z))/z^4:=by
 have i:‖qJ*z‖ < 1/30:=by
  rw [X5];calc ‖qJ‖*‖z‖<=1*‖z‖:=ZY G7 (ZW _)
   _ < 1/30:=by linarith
 have hb:‖qs*z‖ < 1/30:=by
  rw [X5];calc ‖qs‖*‖z‖<=1*‖z‖:=ZY G8 (ZW _)
   _ < 1/30:=by linarith
 have j:‖-qs*z‖ < 1/30:=by rwa [neg_mul,Xb]
 have e:=uy i i hb j;have d:=Rv z;unfold KQ qc qa qN at e;rw [d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,d.2.2.2.2.2.2.2] at e;have l:qe 0=0:=by unfold qe q0;simp
 have m:qe (-qs*z)=qe (qs*z):=by rw [neg_mul];exact qW (a:=1) (qs*z)
 have n:(qJ*z)*(qJ*z)*(qs*z)*(-qs*z)=-z^4/4:=by
  calc (qJ*z)*(qJ*z)*(qs*z)*(-qs*z)=-(qJ^2*qs^2)*z^4:=by ring
   _=-(I/2*(-I/2))*z^4:=by rw [Mc,Md]
   _=-z^4/4:=by linear_combination (1/4:J)*z^4*Z4
 rw [l,m,n] at e;have f:z^4≠0:=Xq 4 h;rw [eq_div_iff f];have g:z^8*(∑' k:ℕ,qd (k+1) (qJ*z) (qJ*z) (qs*z) (-qs*z))=z^4*(2*(qe z+qe (I*z)-2*qe (qJ*z)-2*qe (qs*z))):=by linear_combination 16*e
 exact mul_left_cancel₀ f (by linear_combination g)
lemma RN (k:ℕ) (y:1<=k) :fa (fun z:J=>qd k (qJ*z) (qJ*z) (qs*z) (-qs*z))
   (qd k 0 0 0 0) ((w k*(f9 k-3*zeta 5*P k):D):J) 4:=by
 have v5:(k:J)≠0:=ZL (by omega)
 have v6:4*(k:J)-1≠0:=by
  have:(1:D)<=(k:D):=by exact_mod_cast y
  intro h;have:=ZP Complex.re h;simp at this;linarith
 have i:fa (fun z=>qh k (qJ*z) (qJ*z) (qs*z) (-qs*z)/(262144*(k:J)^9))
   (yz k/(262144*(k:J)^9))
   (yz k*(yj (k-1) 4+yj (2*k) 4)/(262144*(k:J)^9)) 4:=
  Kp (by omega)
   (fun z=>∏ j∈Icc 1 (k-1),(1+z^4/(4*(j:J)^4))^4)
   (fun z=>by
    have a:=Rv z;unfold qh;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2];congr 1
    · congr 1;refine Xs rfl fun j _=>?_
      have v1:(1-(qJ*z)^2/(j:J)^2)*(1-(qs*z)^2/(j:J)^2)=1+z^4/(4*(j:J)^4):=by
       rw [XG,XG,Mc,Md]
       by_cases hj:(j:J)=0
       · simp [hj]
       · field_simp [hj];linear_combination -4*z^4*Z4
      rw [show (-qs*z)^2=(qs*z)^2 by ring,show (1-(qJ*z)^2/(j:J)^2)*(1-(qJ*z)^2/(j:J)^2)*(1-(qs*z)^2/(j:J)^2)*(1-(qs*z)^2/(j:J)^2)*(1-(qJ*z)^2/(j:J)^2)*(1-(qJ*z)^2/(j:J)^2)*(1-(qs*z)^2/(j:J)^2)*(1-(qs*z)^2/(j:J)^2)=((1-(qJ*z)^2/(j:J)^2)*(1-(qs*z)^2/(j:J)^2))^4 by ring,v1]
    · exact Xs rfl fun m _=>by rw [XG,Z4];ring)
   (by
    have h:=zL (k-1) 4 4 (by omega) (1/4:J);rw [show (4:ℕ)*(1/4:J)*yj (k-1) 4=yj (k-1) 4 by push_cast;ring] at h
    exact h.congr fun z=>Xs rfl fun j _=>by ring)
 set m:J:=2*(k:J)-1;set d:J:=2*(k:J);set F:J:=7328*m^4-1232*m^3-8752*m^2-4976*m-688;set G:J:=29312*m^3-3696*m^2-17504*m-4976
 have f:∀ z:J,let Y:=q1 (qJ*z) (qs*z) (-qs*z);let v:=q9 (qJ*z) (qs*z) (-qs*z)
   let k3:=q6 (qJ*z) (qs*z) (-qs*z);let l:=qJ*z;let c0:=l^4-2*Y*l^2-8*k3*l+v;let A:=3*l^2-Y;let B:=l^3-l*Y-2*k3;let e1:=l^2+Y;let E2:=2*A^2+c0-16*l*B;let W:=2*e1^2-E2;let E3:=4*B^2-A*c0;let E4:=c0^2
   e1=0∧E2=-8*z^4∧W=8*z^4∧E3=0∧E4=0:=by
  intro z;have s:qJ*qs=1/2:=by unfold qJ qs;linear_combination -(1/4:J)*Z4
  have e:(qJ*z)^2=(I/2)*z^2:=(by rw [XG,Mc]);have q:(qs*z)^2=(-I/2)*z^2:=by rw [XG,Md]
  have t:(-qs*z)^2=(-I/2)*z^2:=(by rw [neg_mul,neg_sq,q]);have n:q1 (qJ*z) (qs*z) (-qs*z)=(-I/2)*z^2:=by unfold q1;rw [e,q,t];ring
  have va:KX (qJ*z) (qs*z) (-qs*z)=(1/4:J)*z^4:=by unfold KX;rw [e,q,t];linear_combination -(1/4:J)*z^4*Z4
  have hv:q9 (qJ*z) (qs*z) (-qs*z)=-(5/4:J)*z^4:=by unfold q9;rw [n,va];linear_combination (1/4:J)*z^4*Z4
  have v0:q6 (qJ*z) (qs*z) (-qs*z)=-(1/2:J)*qs*z^3:=by unfold q6;linear_combination -qs*z^3*s
  have vb:(qJ*z)^4-2*q1 (qJ*z) (qs*z) (-qs*z)*(qJ*z)^2 - 8*q6 (qJ*z) (qs*z) (-qs*z)*(qJ*z)+q9 (qJ*z) (qs*z) (-qs*z)=0:=by rw [XG,Me,n,e,v0,hv];linear_combination (1/2:J)*z^4*Z4+4*z^4*s
  have hA:3*(qJ*z)^2-q1 (qJ*z) (qs*z) (-qs*z)=2*I*z^2:=by rw [e,n];ring
  have hB:(qJ*z)^3-(qJ*z)*q1 (qJ*z) (qs*z) (-qs*z)-2*q6 (qJ*z) (qs*z) (-qs*z)=0:=by
   rw [show (qJ*z)^3=(qJ*z)*(qJ*z)^2 by ring,e,n,v0];have v3:I*qJ+qs=0:=by unfold qJ qs;linear_combination (1/2:J)*Z4
   linear_combination z^3*v3
  dsimp only;rw [vb,hA,hB,e,n];exact ⟨by ring,by linear_combination 8*z^4*Z4,by linear_combination -8*z^4*Z4,by ring,by ring⟩
 have x:fa (fun z=>y6 m (qJ*z) (q1 (qJ*z) (qs*z) (-qs*z))
    (q9 (qJ*z) (qs*z) (-qs*z)) (q6 (qJ*z) (qs*z) (-qs*z)))
   (4*d^9*KS m) (-16*d^5*F) 4:=
  fa.fY (g:=fun z=>(16*d^4*(14*m+23)*64)*z^3+(8*(2*m+1)*512)*z^7)
   (fun z=>by obtain ⟨N,Q,hW,R,U⟩:=f z;unfold y6 KS;dsimp only;rw [hW,Q,R,U,N];dsimp only [m,d,F];ring) (by fun_prop)
 have p:fa (fun z=>y3 m (qJ*z) (q1 (qJ*z) (qs*z) (-qs*z))
    (q9 (qJ*z) (qs*z) (-qs*z)) (q6 (qJ*z) (qs*z) (-qs*z)))
   (4*(9*d^8*KS m+d^9*zU m)) (-16*(5*d^4*F+d^5*G)) 4:=
  fa.fY (g:=fun z=>(16*(4*d^3*(14*m+23)+d^4*14)*64)*z^3+(16*512)*z^7)
   (fun z=>by obtain ⟨N,Q,hW,R,U⟩:=f z;unfold y3 KS zU;dsimp only;rw [hW,Q,R,U,N];dsimp only [m,d,F,G];ring) (by fun_prop)
 have M:fa (fun z=>qm k (qJ*z) (qJ*z) (qs*z) (-qs*z))
   (-4*KC k-4/(4*(k:J)-1)-16/(k:J))
   (12*(zeta 5:J)-4*yj (k-1) 5-8*yj (2*k) 5) 4:=
  Kn
   (yI k 2 y (by omega) ![-4,-4] ![qJ,qs] 4
    (fun r hr=>by obtain rfl:r=0:=(by omega);simp [sum_univ_two,Mc,Md];ring)
    (by
       simp [sum_univ_two,Me,MZ];ring))
   (yI (2*k+1) 2 (by omega) (by omega) ![2,2] ![1,I] 8
    (fun r hr=>by obtain rfl:r=0:=(by omega);simp [sum_univ_two,Complex.I_sq])
    (by
       have vc:(I:J)^4=1:=by rw [show (4:ℕ)=2*2 by rfl,XJ,Z4];norm_num
       simp [sum_univ_two,vc];ring))
   (by simp only [Nat.add_sub_cancel];ring) fun z=>by
    have a:=Rv z;unfold qm;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2,show q0 (k:D) (-qs*z)=q0 (k:D) (qs*z) by rw [neg_mul];exact qW _,show q0 ((2*k+1:ℕ):D) 0=0 by unfold q0;simp]
    simp [sum_univ_two];ring
 refine Kg y (by omega) i x p M ?_
 rw [Kr (m:=4) y,Kr (m:=5) y,Ke,KH,y4,y4,y4,y4];unfold f9 Z5 P R5 KS zU;dsimp only [m,d,F,G];push_cast;field_simp [v5,v6];ring
theorem Gx:HasSum (fun k:ℕ=>w (k+1)*f9 (k+1)) (7*zeta 9+18*zeta 4*zeta 5):=by
 have e:HasSum (fun k:ℕ=>w (k+1)*(f9 (k+1)-3*zeta 5*P (k+1))) (7*zeta 9):=by
  refine Kq (R:=1/40) (by norm_num) 4
   (fun z=>qJ*z) (fun z=>qJ*z) (fun z=>qs*z) (fun z=>-qs*z)
   (ZB.const_mul _) (ZB.const_mul _)
   (ZB.const_mul _) (ZB.const_mul _)
   ⟨XA _,XA _,XA _,XA _⟩
   (fun z n=>by
    have y:‖z‖ < 1/40:=(by simpa using n);have q:‖qJ*z‖<=1/30:=by rw [X5];exact ZQ (ZY G7 (ZW _)) (by linarith)
    have hb:‖qs*z‖<=1/30:=by rw [X5];exact ZQ (ZY G8 (ZW _)) (by linarith)
    exact ⟨q,q,hb,by rwa [neg_mul,Xb]⟩)
   (fun k=>RN (k+1) (by omega)) ?_
  let c:Fin 4->J:=![2,2,-4,-4];let a:Fin 4->J:=![1,I,qJ,qs];have s:(I:J)^4=1:=by rw [show (4:ℕ)=2*2 by rfl,XJ,Z4];norm_num
  have t:(I:J)^6=-1:=by rw [show (6:ℕ)=2*3 by rfl,XJ,Z4];norm_num
  have v:(I:J)^8=1:=by rw [show (8:ℕ)=2*4 by rfl,XJ,Z4];norm_num
  have h:qJ^6=-I/8:=by rw [show qJ^6=qJ^4*qJ^2 by ring,Me,Mc];ring
  have j:qs^6=I/8:=by rw [show qs^6=qs^4*qs^2 by ring,MZ,Md];ring
  have l:qJ^8=1/16:=by rw [show qJ^8=(qJ^4)^2 by ring,Me];ring
  have m:qs^8=1/16:=by rw [show qs^8=(qs^4)^2 by ring,MZ];ring
  have x:=KE (N:=4) 4 (by omega) c a
   (by simp [sum_univ_four,c,a,Complex.I_sq,Mc,Md];ring)
   (fun r A F=>by
    obtain rfl:r=2:=by omega
    simp [sum_univ_four,c,a,t,h,j];ring)
  have f:2*(∑ i:Fin 4,c i*(a i)^4)*(zeta 5:J)=((12*zeta 5:D):J):=by simp only [sum_univ_four,XN,XO,cons_val,c,a,s,Me,MZ];push_cast;ring
  have g:2*(∑ i:Fin 4,c i*(a i)^8)*(zeta 9:J)=((7*zeta 9:D):J):=by simp only [sum_univ_four,XN,XO,cons_val,c,a,v,l,m];push_cast;ring
  simp only [show 2*4-4=4 by norm_num,show 2*4=8 by norm_num,show 2*4+1=9 by norm_num,f,g] at x
  refine x.congr' ?_
  filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/40)),ZI] with z n p
  rw [Gw (by simpa using n) (Set.mem_compl_singleton_iff.mp p)];simp [sum_univ_four,c,a];ring
 have d:=e.add (RS.mul_left (3*zeta 5));rw [show 7*zeta 9+3*zeta 5*(6*zeta 4)=7*zeta 9+18*zeta 4*zeta 5 by ring] at d;exact d.congr_fun fun k=>by ring
def q7:J:=-(1/2:J)+((Real.sqrt 3/2:D):J)*I
lemma yk:q7^2+q7+1=0:=by
 unfold q7;have a:((Real.sqrt 3:D):J)^2=3:=by exact_mod_cast ZM (by norm_num:(0:D)<=3)
 push_cast;linear_combination (1/4:J)*((Real.sqrt 3:D):J)^2*Z4-(1/4:J)*a
lemma Ko:q7^3=1:=by linear_combination (q7-1)*yk
lemma zH:‖q7‖=1:=by
 have a:‖q7‖^2=1:=by rw [O,Complex.normSq_apply];unfold q7;simp only [add_re,neg_re,div_ofNat_re,one_re,mul_re,ofReal_re,I_re,XA,ofReal_im,I_im,XE,sub_self,XC,add_im,neg_im,div_ofNat_im,one_im,zero_div,neg_zero,mul_im,XB];nlinarith [ZM (by norm_num:(0:D)<=3)]
 nlinarith [ZW q7]
lemma MH (x y:J) :let b:=y/2-q7^2*x
  let a:=y/2-q7*x;let d:=y/2-x;let e:=-(y/2)
  qF b a d e=y∧qG b a d e=x∧qH b a d e=q7*x∧ql b a d e=q7^2*x∧
  qY b a d e=y/2∧qZ b a d e=y/2+x∧y0 b a d e=y/2+q7*x∧
  y1 b a d e=-(y/2+q7^2*x):=by
 dsimp only;unfold qF qG qH ql qY qZ y0 y1
 refine ⟨by linear_combination -(1/2:J)*x*yk,
   by linear_combination -(1/2:J)*x*yk,
   by linear_combination -(1/2:J)*x*yk,
   by linear_combination -(1/2:J)*x*yk,
   by linear_combination -(1/2:J)*x*yk,
   by linear_combination -(1/2:J)*x*yk,
   by linear_combination -(1/2:J)*x*yk,
   by linear_combination (1/2:J)*x*yk⟩
lemma zi (u:J) (N:‖u‖<=1/4) :Tendsto (fun y:J=>(qe (u-y/2)-qe (u+y/2))/y) (𝓝[≠] 0)
    (𝓝 (∑' n:ℕ,(-4*((n:J)+1)*u)/(((n:J)+1)^2-u^2)^2)):=by
 have h:∀ᶠ y in 𝓝[≠] (0:J),‖y‖ < 1/4:=by
  filter_upwards [ZJ (ball_mem_nhds (0:J) (by norm_num:(0:D) < 1/4))] with y d
  simpa using d
 have g:∀ y:J,‖y‖ < 1/4->‖u-y/2‖<=1/2∧‖u+y/2‖<=1/2:=fun y d=>by
  have M:‖y/2‖ < 1/8:=by rw [X7,XP];linarith
  exact ⟨(X9 _ _).trans (by linarith),(X8 _ _).trans (by linarith)⟩
 have e:∀ y:J,‖y‖ < 1/4->y≠0->(qe (u-y/2)-qe (u+y/2))/y=∑' n:ℕ,(-4*((n:J)+1)*u) / ((((n:J)+1)^2-(u-y/2)^2)*(((n:J)+1)^2-(u+y/2)^2)):=by
  intro y d A;obtain ⟨F,G⟩:=g y d;have i:=yl (a:=1) XL (u:=u-y/2) (fun n=>by simpa using y5 n F);have j:=yl (a:=1) XL (u:=u+y/2) (fun n=>by simpa using y5 n G);unfold qe q0;rw [← i.tsum_sub j,Xy,← tsum_mul_right];congr 1;ext n;have m:(n:J)+1≠0:=by exact_mod_cast succ_ne_zero n
  have k:=y5 n F;have l:=y5 n G;simp only [ofReal_one];rw [div_sub_div _ _ (Xp m k) (Xp m l),← Xy,div_div,div_eq_div_iff (Xp (Xp (Xp m k) (Xp m l)) A) (Xp k l)];ring
 have f:Tendsto (fun y:J=>∑' n:ℕ,(-4*((n:J)+1)*u) / ((((n:J)+1)^2-(u-y/2)^2)*(((n:J)+1)^2-(u+y/2)^2))) (𝓝[≠] 0)
    (𝓝 (∑' n:ℕ,(-4*((n:J)+1)*u)/(((n:J)+1)^2-u^2)^2)):=by
  refine tendsto_tsum_of_dominated_convergence ((qv (by norm_num:2<=3)).mul_left 64) (fun n=>?_) ?_
  · have q:=y5 n (by linarith:‖u‖<=1/2)
    have p:ContinuousAt (fun y:J=>(-4*((n:J)+1)*u) / ((((n:J)+1)^2-(u-y/2)^2)*(((n:J)+1)^2-(u+y/2)^2))) 0:=
     continuousAt_const.div ((by fun_prop:ContinuousAt (fun y:J=>((n:J)+1)^2-(u-y/2)^2) 0).mul
      (by
        fun_prop)) (by simp [mul_ne_zero q q])
    simpa [sq] using p.tendsto.mono_left (ZJ (s:={0}ᶜ))
  · filter_upwards [h] with y d n
    obtain ⟨i,j⟩:=g y d;rw [X7,X5,X5,X5,show ‖(-4:J)‖=4 by norm_num,Kd];have r:4*((n:D)+1)*‖u‖<=4*((n:D)+1):=by nlinarith [show (0:D)<=(n:D)+1 by positivity]
    have t:((n:D)+1)^4/4<=‖((n:J)+1)^2-(u-y/2)^2‖*‖((n:J)+1)^2-(u+y/2)^2‖:=by
     have:=ZZ (yB n i) (yB n j) (by positivity) (by positivity)
     linarith [show (((n:D)+1)^2/2)*(((n:D)+1)^2/2)=((n:D)+1)^4/4 by ring]
    calc 4*((n:D)+1)*‖u‖ / (‖((n:J)+1)^2-(u-y/2)^2‖*‖((n:J)+1)^2-(u+y/2)^2‖)
      <=(4*((n:D)+1))/(((n:D)+1)^4/4):=X3 (by positivity) r (by positivity) t
     _=16*((1:D)/((n:D)+1)^3):=by have x:(n:D)+1≠0:=(by positivity);field_simp [x];ring
     _<=64*((1:D)/((n:D)+1)^3):=by linarith [show (0:D)<=1/((n:D)+1)^3 by positivity]
 refine f.congr' ?_
 filter_upwards [h,ZI] with y d v
 exact (e y d (ZG v)).symm
lemma Gy {x:J} (hx:‖x‖ < 1/60) (v8:x≠0) :(∑' k:ℕ,qd (k+1) (-q7^2*x) (-q7*x) (-x) 0)=(1/(2*x^3))*∑' n:ℕ,4*((n:J)+1)*(x/(((n:J)+1)^2-x^2)^2+(q7*x)/(((n:J)+1)^2-(q7*x)^2)^2+(q7^2*x)/(((n:J)+1)^2-(q7^2*x)^2)^2):=by
 have vc:‖q7*x‖ < 1/60:=by rw [X5,zH,XF];exact hx
 have vd:‖q7^2*x‖ < 1/60:=by rw [X5,X6,zH,one_pow,XF];exact hx
 have r:DifferentiableOn J
   (fun y:J=>∑' k:ℕ,qd (k+1) (y/2-q7^2*x) (y/2-q7*x) (y/2-x) (-(y/2)))
   (ball 0 (1/60)):=
  yH isOpen_ball
   (fun y=>y/2-q7^2*x) (fun y=>y/2-q7*x) (fun y=>y/2-x) (fun y=>-(y/2))
   ((ZB.div_const _).sub (ZA _))
   ((ZB.div_const _).sub (ZA _))
   ((ZB.div_const _).sub (ZA _))
   (ZB.div_const _).neg fun y hy=>by
    have v9:‖y‖ < 1/60:=(by simpa using hy);have t:‖y/2‖<=1/120:=by rw [X7,XP];linarith
    exact ⟨(X9 _ _).trans (by linarith),(X9 _ _).trans (by linarith),(X9 _ _).trans (by linarith),by rw [Xb];linarith⟩
 have A:=(r.differentiableAt (ball_mem_nhds 0 (by norm_num))).continuousAt
 have F:Tendsto
   (fun y:J=>(-(1/4:J)*x^6+y^6/256)*∑' k:ℕ,qd (k+1) (y/2-q7^2*x) (y/2-q7*x) (y/2-x) (-(y/2)))
   (𝓝[≠] 0) (𝓝 (-(1/4:J)*x^6*∑' k:ℕ,qd (k+1) (-q7^2*x) (-q7*x) (-x) 0)):=by
  have Q:Tendsto (fun y:J=>-(1/4:J)*x^6+y^6/256) (𝓝[≠] 0) (𝓝 (-(1/4:J)*x^6)):=by
   simpa using ((by fun_prop:Continuous (fun y:J=>-(1/4:J)*x^6+y^6/256)).tendsto 0).mono_left
    (ZJ (s:={0}ᶜ))
  exact Q.mul (by simpa only [zero_div,zero_sub,neg_zero,neg_mul] using A.tendsto.mono_left (ZJ (s:={0}ᶜ)))
 have m:‖x‖<=1/4:=by linarith
 have p:‖q7*x‖<=1/4:=by linarith
 have G:‖q7^2*x‖<=1/4:=by linarith
 have i:=((zi x m).add (zi (q7*x) p)).add (zi (q7^2*x) G)
 have g:Tendsto (fun y:J=>
   (-(1/64:J)*y^2)*(qe (y/2-q7^2*x)+qe (y/2-q7*x)+qe (y/2-x)+qe (-(y/2))+qe (y/2)+qe (y/2+x)+qe (y/2+q7*x)+qe (-(y/2+q7^2*x)) - 2*(qe y+qe x+qe (q7*x)+qe (q7^2*x)))) (𝓝[≠] 0) (𝓝 0):=by
  have d:∀ u:J,‖u‖<=1/4->ContinuousAt (fun y:J=>qe (y/2+u)) 0:=fun u hu=>
   ContinuousAt.comp (by simpa [qe] using (yc XL fun n=>by
    simpa using y5 n (by linarith:‖u‖<=1/2)).continuousAt) (by fun_prop)
  have M:ContinuousAt (fun y:J=>
    qe (y/2-q7^2*x)+qe (y/2-q7*x)+qe (y/2-x)+qe (-(y/2))+
    qe (y/2)+qe (y/2+x)+qe (y/2+q7*x)+qe (-(y/2+q7^2*x)) -
    2*(qe y+qe x+qe (q7*x)+qe (q7^2*x))) 0:=by
   have h1:ContinuousAt (fun y:J=>qe (y/2-q7^2*x)) 0:=(by simpa [sub_eq_add_neg] using d (-(q7^2*x)) (by rwa [Xb]));have h2:ContinuousAt (fun y:J=>qe (y/2-q7*x)) 0:=by simpa [sub_eq_add_neg] using d (-(q7*x)) (by rwa [Xb])
   have h3:ContinuousAt (fun y:J=>qe (y/2-x)) 0:=(by simpa [sub_eq_add_neg] using d (-x) (by rwa [Xb]));have h5:ContinuousAt (fun y:J=>qe (y/2)) 0:=by simpa using d 0 (by simp)
   have h4:ContinuousAt (fun y:J=>qe (-(y/2))) 0:=
    h5.congr (Eventually.of_forall fun y=>(qW (a:=1) (y/2)).symm)
   have h8:ContinuousAt (fun y:J=>qe (-(y/2+q7^2*x))) 0:=
    (d (q7^2*x) G).congr (Eventually.of_forall fun y=>(qW (a:=1) _).symm)
   have h9:ContinuousAt (fun y:J=>qe y) 0:=
    (yc (a:=1) XL (u:=0) (fun n=>by
      simpa using y5 n (v:=0) (by simp))).continuousAt
   exact (((((((h1.add h2).add h3).add h4).add h5).add (d x m)).add (d (q7*x) p)).add h8).sub
    (continuousAt_const.mul (((h9.add continuousAt_const).add continuousAt_const).add continuousAt_const))
  have t:Tendsto (fun y:J=>-(1/64:J)*y^2) (𝓝[≠] 0) (𝓝 0):=(by simpa using (((continuous_pow 2).const_mul (-(1/64:J))).tendsto (0:J)).mono_left (ZJ (s:={0}ᶜ)));simpa only [zero_mul] using t.mul (M.tendsto.mono_left (ZJ (s:={0}ᶜ)))
 have j:Tendsto
   (fun y:J=>(-(1/4:J)*x^6+y^6/256)*∑' k:ℕ,qd (k+1) (y/2-q7^2*x) (y/2-q7*x) (y/2-x) (-(y/2)))
   (𝓝[≠] 0)
   (𝓝 ((1/8:J)*x^3*((∑' n:ℕ,(-4*((n:J)+1)*x)/(((n:J)+1)^2-x^2)^2)+(∑' n:ℕ,(-4*((n:J)+1)*(q7*x))/(((n:J)+1)^2-(q7*x)^2)^2)+(∑' n:ℕ,(-4*((n:J)+1)*(q7^2*x))/(((n:J)+1)^2-(q7^2*x)^2)^2)))):=by
  have q:=(i.const_mul ((1/8:J)*x^3)).add g;rw [XC] at q
  refine q.congr' ?_
  filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/60)),ZI] with y hy v6
  have v0:y≠0:=ZG v6;have v9:‖y‖ < 1/60:=by simpa using hy
  have t:‖y/2‖ < 1/120:=by rw [X7,XP];linarith
  have R:=uy
   (b:=y/2-q7^2*x) (t2:=y/2-q7*x) (t3:=y/2-x) (t4:=-(y/2))
   (lt_of_le_of_lt (X9 _ _) (by linarith)) (lt_of_le_of_lt (X9 _ _) (by linarith))
   (lt_of_le_of_lt (X9 _ _) (by linarith)) (by rw [Xb];linarith)
  have h:=MH x y;unfold KQ qc qa qN at R;rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2] at R;have v3:(y/2-q7^2*x)*(y/2-q7*x)*(y/2-x)*-(y/2)=(1/2:J)*y*x^3-y^4/16:=by linear_combination ((1/8:J)*y^3*x-(1/4:J)*y^2*x^2*q7)*yk+((1/2:J)*y*x^3)*Ko
  have U:(y/2)*(y/2+x)*(y/2+q7*x)*-(y/2+q7^2*x)=-(1/2:J)*y*x^3-y^4/16:=(by linear_combination (-(1/8:J)*y^3*x-(1/4:J)*y^2*x^2*q7)*yk - ((1/2:J)*y*x^3)*Ko);rw [v3,U] at R
  have l:∀ a:J,qe (y/2-a)=qe (a-y/2):=fun a=>by
   rw [show y/2-a=-(a-y/2) by ring];exact qW _
  have W:qe (-(y/2))=qe (y/2):=qW _;have Y:qe (-(y/2+q7^2*x))=qe (q7^2*x+y/2):=by rw [show qe (-(y/2+q7^2*x))=qe (y/2+q7^2*x) from qW _,add_comm]
  symm;apply mul_left_cancel₀ (Xq 2 v0);rw [mul_add];have h1:y^2*((1/8:J)*x^3*((qe (x-y/2)-qe (x+y/2))/y+(qe (q7*x-y/2)-qe (q7*x+y/2))/y+(qe (q7^2*x-y/2)-qe (q7^2*x+y/2))/y))=(1/8:J)*y*x^3*((qe (x-y/2)-qe (x+y/2))+(qe (q7*x-y/2)-qe (q7*x+y/2))+(qe (q7^2*x-y/2)-qe (q7^2*x+y/2))):=by field_simp [v0]
  rw [h1];linear_combination R+((1/8:J)*y*x^3)*(l x+l (q7*x)+l (q7^2*x)+W-Y) - ((1/8:J)*y*x^3)*(ZP qe (add_comm (y/2) x)+ZP qe (add_comm (y/2) (q7*x)))
 have v1:=Xz F j
 have e:∀ u:J,‖u‖<=1/4->Summable (fun n:ℕ=>(-4*((n:J)+1)*u)/(((n:J)+1)^2-u^2)^2):=fun u hu=>by
  refine ZN ((qv (by norm_num:2<=3)).mul_left 16) fun n=>?_
  rw [X7,X6,X5,X5,show ‖(-4:J)‖=4 by norm_num,Kd]
  have v4:((n:D)+1)^4/4<=‖((n:J)+1)^2-u^2‖^2:=by
   have:=X0 (by positivity) (yB n (v:=u) (by linarith)) 2
   linarith [show (((n:D)+1)^2/2)^2=((n:D)+1)^4/4 by ring]
  calc 4*((n:D)+1)*‖u‖/‖((n:J)+1)^2-u^2‖^2
    <=(4*((n:D)+1))/(((n:D)+1)^4/4):=
         X3 (by positivity) (by nlinarith [show (0:D)<=(n:D)+1 by positivity]) (by positivity) v4
   _=16*((1:D)/((n:D)+1)^3):=by have vb:(n:D)+1≠0:=(by positivity);field_simp [vb];ring
 have f :(∑' n:ℕ,(-4*((n:J)+1)*x)/(((n:J)+1)^2-x^2)^2)+(∑' n:ℕ,(-4*((n:J)+1)*(q7*x))/(((n:J)+1)^2-(q7*x)^2)^2)+(∑' n:ℕ,(-4*((n:J)+1)*(q7^2*x))/(((n:J)+1)^2-(q7^2*x)^2)^2)=-(∑' n:ℕ,4*((n:J)+1)*(x/(((n:J)+1)^2-x^2)^2+(q7*x)/(((n:J)+1)^2-(q7*x)^2)^2+(q7^2*x)/(((n:J)+1)^2-(q7^2*x)^2)^2)):=by rw [← (e x m).tsum_add (e (q7*x) p),← ((e x m).add (e (q7*x) p)).tsum_add (e (q7^2*x) G),← tsum_neg];congr 1;ext n;ring
 rw [f] at v1;have N:x^3≠0:=Xq 3 v8;rw [one_div,← div_eq_inv_mul,eq_div_iff (Xp two_ne_zero N)];apply mul_left_cancel₀ N;linear_combination -8*v1
lemma Ss :Tendsto (fun x:J=>
   ((1/(2*x^3))*(∑' n:ℕ,4*((n:J)+1)*(x/(((n:J)+1)^2-x^2)^2+(q7*x)/(((n:J)+1)^2-(q7*x)^2)^2+(q7^2*x)/(((n:J)+1)^2-(q7^2*x)^2)^2)) - ((12*zeta 5:D):J))/x^6) (𝓝[≠] 0) (𝓝 ((30*zeta 11:D):J)):=by
 have Q:Summable (fun n:ℕ=>(1:D)/((n:D)+1)^3):=qv (by norm_num);let l:D:=∑' n:ℕ,(1:D)/((n:D)+1)^3
 have p:∀ᶠ x in 𝓝[≠] (0:J),‖((1/(2*x^3))*(∑' n:ℕ,4*((n:J)+1)*(x/(((n:J)+1)^2-x^2)^2+(q7*x)/(((n:J)+1)^2-(q7*x)^2)^2+(q7^2*x)/(((n:J)+1)^2-(q7^2*x)^2)^2)) - ((12*zeta 5:D):J))/x^6-((30*zeta 11:D):J)‖<=500*l*‖x‖^2:=by
  filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/4)),ZI] with x hx v9
  have U:x≠0:=ZG v9;have vo:‖x‖ < 1/4:=by simpa using hx
  have e:∀ (A u:J),A≠0->A^2-u^2≠0->u/(A^2-u^2)^2=u/A^4+2*u^3/A^6+3*u^5/A^8+4*u^7/A^10+5*u^9/A^12+u^11*(6*A^2-5*u^2)/(A^12*(A^2-u^2)^2):=fun A u i vg=>by
   field_simp [i,Xq 12 i,vg];ring
  have W:‖x‖<=1/2:=(by linarith);have Y:‖q7*x‖<=1/2:=by rw [X5,zH,XF];linarith
  have v0:‖q7^2*x‖<=1/2:=by rw [X5,X6,zH,one_pow,XF];linarith
  let f:ℕ->J->J->J:=fun n c u=>
   c*(6*((n:J)+1)^2-5*u^2)/(((n:J)+1)^12*(((n:J)+1)^2-u^2)^2)
  let R:ℕ->J:=fun n=>2*((n:J)+1)*(f n 1 x+f n (q7^11) (q7*x)+f n (q7^22) (q7^2*x))
  have j:∀ n:ℕ,‖R n‖<=500*((1:D)/((n:D)+1)^3):=fun n=>by
   have g:∀ (c u:J),‖c‖=1->‖u‖<=1/2->‖f n c u‖<=40/((n:D)+1)^4:=fun c u hc hu=>by
    dsimp only [f];rw [X7,X5,X5,X6,X6,hc,XF,Kd];have vp:(1:D)<=((n:D)+1)^2:=Xe (by linarith [cast_nonneg (α:=D) n]);have v2:‖6*((n:J)+1)^2-5*u^2‖<=10*((n:D)+1)^2:=by have t:=X9 (6*((n:J)+1)^2) (5*u^2);rw [X5,X5,X6,X6,Kd,XZ,XY] at t;have vq:‖u‖^2<=1/4:=(X0 (ZW _) hu 2).trans (by norm_num);linarith
    have v3:((n:D)+1)^6/4<=((n:D)+1)^12*‖((n:J)+1)^2-u^2‖^2:=by
      have F:=ZZ (X4 (a:=(n:D)+1) (by linarith [cast_nonneg (α:=D) n]) (show 2<=12 by omega))
        (X0 (by positivity) (yB n hu) 2) (by positivity) (by positivity)
      linarith [show ((n:D)+1)^2*(((n:D)+1)^2/2)^2=((n:D)+1)^6/4 by ring]
    calc _<=(10*((n:D)+1)^2)/(((n:D)+1)^6/4):=X3 (by positivity) v2 (by positivity) v3
      _=40/((n:D)+1)^4:=by have q:(n:D)+1≠0:=(by positivity);field_simp [q];ring
   dsimp only [R];rw [X5,X5,XP,Kd];have v4:‖f n 1 x+f n (q7^11) (q7*x)+f n (q7^22) (q7^2*x)‖<=120/((n:D)+1)^4:=by have t1:=g 1 x Xc W;have t2:=g (q7^11) (q7*x) (by rw [X6,zH,one_pow]) Y;have t3:=g (q7^22) (q7^2*x) (by rw [X6,zH,one_pow]) v0;have a1:=(X8 _ _).trans (ZT ((X8 _ _).trans (ZT t1 t2)) t3);linarith [show 40/((n:D)+1)^4+40/((n:D)+1)^4+40/((n:D)+1)^4=120/((n:D)+1)^4 by ring]
   calc 2*((n:D)+1)*_<=2*((n:D)+1)*(120/((n:D)+1)^4):=ZX v4 (by positivity)
    _=240*((1:D)/((n:D)+1)^3):=by have q:(n:D)+1≠0:=(by positivity);field_simp [q];ring
    _<=500*((1:D)/((n:D)+1)^3):=by linarith [show (0:D)<=1/((n:D)+1)^3 by positivity]
  have d:Summable R:=ZN (Q.mul_left 500) j
  have h:∀ m:ℕ,2<=m->Summable (fun n:ℕ=>(1:J)/((n:J)+1)^m):=fun m F=>
   (Complex.ofRealCLM.summable (qv F)).congr fun n=>by simp [Complex.ofRealCLM_apply]
  have v1:=h 5 (by omega);have r:=h 11 (by omega)
  have va:∀ n:ℕ,4*((n:J)+1)*(x/(((n:J)+1)^2-x^2)^2+(q7*x)/(((n:J)+1)^2-(q7*x)^2)^2+(q7^2*x)/(((n:J)+1)^2-(q7^2*x)^2)^2)=(24*x^3)*((1:J)/((n:J)+1)^5)+(60*x^9)*((1:J)/((n:J)+1)^11)+(2*x^11)*R n:=fun n=>by
   have i:(n:J)+1≠0:=(by exact_mod_cast succ_ne_zero n);rw [e _ _ i (y5 n W),e _ _ i (y5 n Y),e _ _ i (y5 n v0)];dsimp only [R,f];have v5:1+q7+q7^2=0:=by linear_combination yk
   have v6:1+q7^5+q7^10=0:=by rw [show q7^5=q7^3*q7^2 by ring,show q7^10=(q7^3)^3*q7 by ring,Ko];linear_combination yk
   have v7:1+q7^7+q7^14=0:=by rw [show q7^7=(q7^3)^2*q7 by ring,show q7^14=(q7^3)^4*q7^2 by ring,Ko];linear_combination yk
   have G:1+q7^3+(q7^2)^3=3:=by rw [show (q7^2)^3=(q7^3)^2 by ring,Ko];norm_num
   have M:1+q7^9+(q7^2)^9=3:=by rw [show q7^9=(q7^3)^3 by ring,show (q7^2)^9=(q7^3)^6 by ring,Ko];norm_num
   have v:(q7*x)^11=q7^11*x^11∧(q7^2*x)^11=q7^22*x^11:=
    ⟨XG _ _ _,by rw [XG,← XJ]⟩
   rw [v.1,v.2]
   have v8:∀ A:J,A≠0->4*A*(x/A^4+2*x^3/A^6+3*x^5/A^8+4*x^7/A^10+5*x^9/A^12+(q7*x/A^4+2*(q7*x)^3/A^6+3*(q7*x)^5/A^8+4*(q7*x)^7/A^10+5*(q7*x)^9/A^12)+(q7^2*x/A^4+2*(q7^2*x)^3/A^6+3*(q7^2*x)^5/A^8+4*(q7^2*x)^7/A^10+5*(q7^2*x)^9/A^12))=(24*x^3)*(1/A^5)+(60*x^9)*(1/A^11):=fun A vi=>by
    have h1:(q7*x)^3=q7^3*x^3∧(q7^2*x)^3=(q7^2)^3*x^3:=⟨XG _ _ _,XG _ _ _⟩;have h2:(q7*x)^5=q7^5*x^5∧(q7^2*x)^5=q7^10*x^5:=⟨XG _ _ _,by rw [XG,← XJ]⟩;have h3:(q7*x)^7=q7^7*x^7∧(q7^2*x)^7=q7^14*x^7:=⟨XG _ _ _,by rw [XG,← XJ]⟩;have h4:(q7*x)^9=q7^9*x^9∧(q7^2*x)^9=(q7^2)^9*x^9:=⟨XG _ _ _,XG _ _ _⟩;rw [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2];field_simp [vi];linear_combination 4*A^8*v5+8*A^6*x^2*G+12*A^4*x^4*v6+16*A^2*x^6*v7+20*x^8*M
   linear_combination v8 ((n:J)+1) i
  simp_rw [va];rw [((v1.mul_left _).add (r.mul_left _)).tsum_add (d.mul_left _),(v1.mul_left _).tsum_add (r.mul_left _),tsum_mul_left,tsum_mul_left,tsum_mul_left]
  have hz:∀ m:ℕ,2<=m->(∑' n:ℕ,(1:J)/((n:J)+1)^m)=(zeta m:J):=fun m F=>by
   simpa [yj] using yq (k:=1) (m:=m) le_rfl F
  rw [hz 5 (by omega),hz 11 (by omega)];have N:((1/(2*x^3))*(24*x^3*(zeta 5:J)+60*x^9*(zeta 11:J)+2*x^11*∑' n:ℕ,R n)-((12*zeta 5:D):J))/x^6-((30*zeta 11:D):J)=x^2*∑' n:ℕ,R n:=by push_cast;field_simp [Xq 3 U,Xq 6 U];ring
  rw [N,X5,X6]
  have y:‖∑' n:ℕ,R n‖<=500*l:=
   (Xv d.norm).trans
    ((ZO j d.norm (Q.mul_left 500)).trans_eq tsum_mul_left)
  calc ‖x‖^2*‖∑' n:ℕ,R n‖<=‖x‖^2*(500*l):=ZX y (by positivity)
   _=500*l*‖x‖^2:=by ring
 exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _=>ZW _) p
  (by
    simpa using (((continuous_norm.pow 2).const_mul (500*l)).tendsto (0:J)).mono_left (ZJ (s:={0}ᶜ))))
lemma RO (k:ℕ) (M:1<=k) :fa (fun z:J=>qd k (-q7^2*z) (-q7*z) (-z) 0)
   (qd k 0 0 0 0) ((w k*f11 k:D):J) 6:=by
 have vd:(k:J)≠0:=ZL (by omega)
 have ve:4*(k:J)-1≠0:=by
  have:(1:D)<=(k:D):=by exact_mod_cast M
  intro h;have:=ZP Complex.re h;simp at this;linarith
 have F:∀ z:J,qF (-q7^2*z) (-q7*z) (-z) 0=0∧qG (-q7^2*z) (-q7*z) (-z) 0=z∧qH (-q7^2*z) (-q7*z) (-z) 0=q7*z∧ql (-q7^2*z) (-q7*z) (-z) 0=q7^2*z∧qY (-q7^2*z) (-q7*z) (-z) 0=0∧qZ (-q7^2*z) (-q7*z) (-z) 0=z∧y0 (-q7^2*z) (-q7*z) (-z) 0=q7*z∧y1 (-q7^2*z) (-q7*z) (-z) 0=-(q7^2*z):=fun z=>by
  simpa only [zero_div,zero_sub,XB,neg_zero,neg_mul] using MH z 0
 have l:q7^4=q7:=by rw [show q7^4=q7^3*q7 by ring,Ko,XF]
 have p:∀ u:J,(1-u)*(1-q7^2*u)*(1-q7^4*u)=1-u^3:=fun u=>by
  rw [l];linear_combination (-u+u^2*q7)*yk-u^3*Ko
 have q:fa (fun z=>qh k (-q7^2*z) (-q7*z) (-z) 0/(262144*(k:J)^9))
   (yz k/(262144*(k:J)^9))
   (yz k*(-2*yj (k-1) 6+yj (2*k) 6)/(262144*(k:J)^9)) 6:=
  Kp (by omega)
   (fun z=>∏ j∈Icc 1 (k-1),(1-z^6/(j:J)^6)^2)
   (fun z=>by
    have a:=F z;unfold qh;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2];congr 1
    · congr 1;refine Xs rfl fun j _=>?_
      have h3:=p (z^2/(j:J)^2);have v7:(1-(-q7^2*z)^2/(j:J)^2)*(1-(-q7*z)^2/(j:J)^2)*(1-(-z)^2/(j:J)^2)*(1-(0:J)^2/(j:J)^2)*(1-(0:J)^2/(j:J)^2)*(1-z^2/(j:J)^2)*(1-(q7*z)^2/(j:J)^2)*(1-(-(q7^2*z))^2/(j:J)^2)=((1-z^2/(j:J)^2)*(1-q7^2*(z^2/(j:J)^2))*(1-q7^4*(z^2/(j:J)^2)))^2:=by ring
      rw [v7,h3];ring
    · refine Xs rfl fun m _=>?_
      have h3:=p (z^2/(m:J)^2)
      rw [show (1-(0:J)^2/(m:J)^2)*(1-z^2/(m:J)^2)*(1-(q7*z)^2/(m:J)^2)*(1-(q7^2*z)^2/(m:J)^2)=(1-z^2/(m:J)^2)*(1-q7^2*(z^2/(m:J)^2))*(1-q7^4*(z^2/(m:J)^2)) by ring,h3];ring)
   (by
    have h:=zL (k-1) 6 2 (by omega) (-1:J);rw [show (2:ℕ)*(-1:J)*yj (k-1) 6=-2*yj (k-1) 6 by push_cast;ring] at h
    exact h.congr fun z=>Xs rfl fun j _=>by ring)
 set m:J:=2*(k:J)-1;set d:J:=2*(k:J);set N:J:=1344*m^4+2960*m^3+3248*m^2+1712*m+336;set Q:J:=5376*m^3+8880*m^2+6496*m+1712
 have f:∀ z:J,let s1:=q1 (-q7*z) (-z) 0;let v:=q9 (-q7*z) (-z) 0
   let k3:=q6 (-q7*z) (-z) 0;let t:=-q7^2*z;let c0:=t^4-2*s1*t^2-8*k3*t+v;let A:=3*t^2-s1;let B:=t^3-t*s1-2*k3;let e1:=t^2+s1;let E2:=2*A^2+c0-16*t*B;let W:=2*e1^2-E2;let E3:=4*B^2-A*c0;let E4:=c0^2
   e1=0∧E2=0∧W=0∧E3=16*z^6∧E4=0:=fun z=>by
  have x:q1 (-q7*z) (-z) 0=-q7*z^2:=by unfold q1;linear_combination z^2*yk
  have vi:KX (-q7*z) (-z) 0=q7^2*z^4:=by unfold KX;ring
  have hv:q9 (-q7*z) (-z) 0=-3*q7^2*z^4:=by unfold q9;rw [x,vi];ring
  have v5:q6 (-q7*z) (-z) 0=0:=by unfold q6;ring
  have e:(-q7^2*z)^2=q7*z^2:=(by rw [show (-q7^2*z)^2=q7^4*z^2 by ring,l]);have v9:(-q7^2*z)^4=q7^2*z^4:=by rw [show (-q7^2*z)^4=((-q7^2*z)^2)^2 by ring,e];ring
  have F:(-q7^2*z)^4-2*q1 (-q7*z) (-z) 0*(-q7^2*z)^2 - 8*q6 (-q7*z) (-z) 0*(-q7^2*z)+q9 (-q7*z) (-z) 0=0:=by rw [v9,x,e,v5,hv];ring
  have hA:3*(-q7^2*z)^2-q1 (-q7*z) (-z) 0=4*q7*z^2:=by rw [e,x];ring
  have hB:(-q7^2*z)^3-(-q7^2*z)*q1 (-q7*z) (-z) 0-2*q6 (-q7*z) (-z) 0=-2*z^3:=by rw [show (-q7^2*z)^3=(-q7^2*z)*(-q7^2*z)^2 by ring,e,x,v5];linear_combination -2*z^3*Ko
  dsimp only;rw [F,hA,hB,e,x];exact ⟨by ring,by ring,by ring,by ring,by ring⟩
 have G:fa (fun z=>y6 m (-q7^2*z) (q1 (-q7*z) (-z) 0)
    (q9 (-q7*z) (-z) 0) (q6 (-q7*z) (-z) 0)) (4*d^9*KS m) (-256*d^3*N) 6:=
  fa.fY (g:=fun _=>0)
   (fun z=>by obtain ⟨Y,v0,hW,v1,v2⟩:=f z;unfold y6 KS;dsimp only;rw [hW,v0,v1,v2,Y];dsimp only [m,d,N];ring) continuousAt_const
 have y:fa (fun z=>y3 m (-q7^2*z) (q1 (-q7*z) (-z) 0)
    (q9 (-q7*z) (-z) 0) (q6 (-q7*z) (-z) 0))
   (4*(9*d^8*KS m+d^9*zU m)) (-256*(3*d^2*N+d^3*Q)) 6:=
  fa.fY (g:=fun _=>0)
   (fun z=>by obtain ⟨Y,v0,hW,v1,v2⟩:=f z;unfold y3 KS zU;dsimp only;rw [hW,v0,v1,v2,Y];dsimp only [m,d,N,Q];ring) continuousAt_const
 have R:fa (fun z=>qm k (-q7^2*z) (-q7*z) (-z) 0)
   (-4*KC k-4/(4*(k:J)-1)-16/(k:J)) (12*(yj (k-1) 7-yj (2*k) 7)) 6:=by
  have va:q7^6=1:=by rw [show q7^6=(q7^3)^2 by ring,Ko];ring
  have vb:q7^8=q7^2:=by rw [show q7^8=(q7^3)^2*q7^2 by ring,Ko];ring
  have v4:q7^12=1:=by rw [show q7^12=(q7^3)^4 by ring,Ko];ring
  have U:∀ (n:ℕ) (hn:1<=n) (s:J),fa (fun z=>∑ i:Fin 3,(![s,s,s]:Fin 3->J) i*q0 (n:D) ((![1,q7,q7^2]:Fin 3->J) i*z))
      0 ((6*s)*((zeta 7:J)-yj (n-1) 7)) 6:=fun n hn s=>
   yI n 3 hn (by omega) ![s,s,s] ![1,q7,q7^2] (6*s)
    (fun r hr=>by
      rcases (by omega:r=0∨r=1) with rfl | rfl
      · simp [Fin.sum_univ_three,show (q7^2)^2=q7^4 by ring,l];linear_combination s*yk
      · simp [Fin.sum_univ_three,show (q7^2)^4=q7^8 by ring,l,vb];linear_combination s*yk)
    (by simp [Fin.sum_univ_three,show (q7^2)^6=q7^12 by ring,va,v4];ring)
  exact Kn (U k M (-2)) (U (2*k+1) (by omega) 2) (by simp only [Nat.add_sub_cancel];ring) fun z=>by
   have a:=F z;unfold qm;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2,show q0 (k:D) 0=0 by unfold q0;simp,show q0 ((2*k+1:ℕ):D) 0=0 by unfold q0;simp,show q0 (k:D) (-q7^2*z)=q0 (k:D) (q7^2*z) by rw [neg_mul];exact qW _,show q0 (k:D) (-q7*z)=q0 (k:D) (q7*z) by rw [neg_mul];exact qW _,qW _,qW _]
   simp [Fin.sum_univ_three];ring
 refine Kg M (by omega) q G y R ?_
 rw [Kr (m:=6) M,Kr (m:=7) M,Ke,KH,y4,y4,y4,y4];unfold f11 Z5 P R5 KS zU;dsimp only [m,d,N,Q];push_cast;field_simp [vd,ve];ring
theorem Gz:HasSum (fun k:ℕ=>w (k+1)*f11 (k+1)) (30*zeta 11):=by
 refine Kq (R:=1/60) (by norm_num) 6
  (fun z=>-q7^2*z) (fun z=>-q7*z) (fun z=>-z) (fun _=>0)
  (ZB.const_mul _) (ZB.const_mul _) ZB.neg (ZA 0)
  ⟨XA _,XA _,neg_zero,rfl⟩
  (fun z a=>by
   have e:‖z‖ < 1/60:=by simpa using a
   exact ⟨by rw [neg_mul,Xb,X5,X6,zH,one_pow,XF];linarith,
    by rw [neg_mul,Xb,X5,zH,XF];linarith,
    by rw [Xb];linarith,by simp⟩)
  (fun k=>RO (k+1) (by omega)) ?_
 refine Ss.congr' ?_
 filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/60)),ZI] with z a d
 rw [Gy (by simpa using a) (ZG d)]
def qp:J:=((Real.sqrt 2/2:D):J)+((Real.sqrt 2/2:D):J)*I
lemma yY:qp^2=I:=by
 unfold qp;have a:((Real.sqrt 2:D):J)^2=2:=by exact_mod_cast ZM (by norm_num:(0:D)<=2)
 push_cast;linear_combination (1/4:J)*((Real.sqrt 2:D):J)^2*Z4+((1/4:J)*(1-1+2*I))*a
lemma S7:‖qp‖=1:=by
 have a:‖qp‖^2=1:=by rw [O,Complex.normSq_apply];unfold qp;simp only [add_re,ofReal_re,mul_re,I_re,XA,ofReal_im,I_im,XE,sub_self,XC,add_im,mul_im,XB];nlinarith [ZM (by norm_num:(0:D)<=2)]
 nlinarith [ZW qp]
def qD:J:=(1+qp+qp^2-qp^3)/2
def ye:J:=(1+qp-qp^2+qp^3)/2
def qx:J:=(1-qp+qp^2+qp^3)/2
def yf:J:=(-1+qp+qp^2+qp^3)/2
def yr:J:=(1+I)/2+(1+I)/2*qp
def u9:J:=(1-I)/2+(1-I)/2*qp
def ys:J:=(1+I)/2-(1+I)/2*qp
def zj:J:=(1-I)/2-(1-I)/2*qp
lemma SF :qD=(1+I)/2+(1-I)/2*qp∧ye=(1-I)/2+(1+I)/2*qp∧qx=(1+I)/2-(1-I)/2*qp∧yf=(-1+I)/2+(1+I)/2*qp:=by
 have a:qp^3=I*qp:=by rw [show qp^3=qp^2*qp by ring,yY]
 unfold qD ye qx yf;rw [a,yY];refine ⟨by ring,by ring,by ring,by ring⟩
lemma Rz :yf=I*qD∧ye=-I*qx∧qD^2=(1+I)/2+qp∧qx^2=(1+I)/2-qp∧qD^4+qx^4=3*I∧qD^4*qx^4=-(1/4:J)∧qD^2*qx^2=-I/2:=by
 obtain ⟨j,l,k,m⟩:=SF;have h:yf=I*qD:=by rw [m,j];linear_combination -(1/2:J)*(1-qp)*Z4
 have i:ye=-I*qx:=by rw [l,k];linear_combination (1/2:J)*(1+qp)*Z4
 have d:qD^2=(1+I)/2+qp:=by
  rw [j]
  calc ((1+I)/2+(1-I)/2*qp)^2
    =(1+2*I+I ^2)/4+((1-I ^2)/2)*qp+((1-2*I+I ^2)/4)*qp^2:=by ring
   _=(1+I)/2+qp:=by rw [yY,Z4];linear_combination -(1/2:J)*Z4
 have e:qx^2=(1+I)/2-qp:=by
  rw [k]
  calc ((1+I)/2-(1-I)/2*qp)^2
    =(1+2*I+I ^2)/4-((1-I ^2)/2)*qp+((1-2*I+I ^2)/4)*qp^2:=by ring
   _=(1+I)/2-qp:=by rw [yY,Z4];linear_combination -(1/2:J)*Z4
 have a:qD^2*qx^2=-I/2:=by rw [d,e];linear_combination (1/4:J)*Z4-yY
 have g:qD^4+qx^4=3*I:=by
  calc qD^4+qx^4=(qD^2)^2+(qx^2)^2:=by ring
   _=((1+I)/2+qp)^2+((1+I)/2-qp)^2:=by rw [d,e]
   _=3*I:=by linear_combination (1/2:J)*Z4+2*yY
 have f:qD^4*qx^4=-(1/4:J):=by
  calc qD^4*qx^4=(qD^2*qx^2)^2:=by ring
   _=(-I/2)^2:=by rw [a]
   _=-(1/4:J):=by rw [XH,neg_sq,Z4];ring
 exact ⟨h,i,d,e,g,f,a⟩
lemma RA :u9=-I*yr∧zj=-I*ys∧yr^2=(-1+I)/2+I*qp∧ys^2=(-1+I)/2-I*qp∧yr^4+ys^4=-3*I∧yr^4*ys^4=-(1/4:J):=by
 have h:u9=-I*yr:=by unfold u9 yr;linear_combination (1/2:J)*(1+qp)*Z4
 have i:zj=-I*ys:=by unfold zj ys;linear_combination (1/2:J)*(1-qp)*Z4
 have a:yr^2=(-1+I)/2+I*qp:=by
  unfold yr
  calc ((1+I)/2+(1+I)/2*qp)^2
    =(1+2*I+I ^2)/4+((1+2*I+I ^2)/2)*qp+((1+2*I+I ^2)/4)*qp^2:=by ring
   _=(-1+I)/2+I*qp:=by rw [yY,Z4];linear_combination (1/2:J)*Z4
 have d:ys^2=(-1+I)/2-I*qp:=by
  unfold ys
  calc ((1+I)/2-(1+I)/2*qp)^2
    =(1+2*I+I ^2)/4-((1+2*I+I ^2)/2)*qp+((1+2*I+I ^2)/4)*qp^2:=by ring
   _=(-1+I)/2-I*qp:=by rw [yY,Z4];linear_combination (1/2:J)*Z4
 have e:yr^2*ys^2=I/2:=by
  rw [a,d]
  calc ((-1+I)/2+I*qp)*((-1+I)/2-I*qp)
    =(1-2*I+I ^2)/4-I ^2*qp^2:=by ring
   _=I/2:=by rw [yY,Z4];ring
 have g:yr^4+ys^4=-3*I:=by
  calc yr^4+ys^4=(yr^2)^2+(ys^2)^2:=by ring
   _=((-1+I)/2+I*qp)^2+((-1+I)/2-I*qp)^2:=by rw [a,d]
   _=-3*I:=by linear_combination (1/2:J)*Z4+2*I ^2*yY+2*I*Z4
 have f:yr^4*ys^4=-(1/4:J):=by
  calc yr^4*ys^4=(yr^2*ys^2)^2:=by ring
   _=(I/2)^2:=by rw [e]
   _=-(1/4:J):=by rw [XH,Z4];ring
 exact ⟨h,i,a,d,g,f⟩
lemma RT :‖qD‖<=2∧‖ye‖<=2∧‖qx‖<=2∧‖yf‖<=2∧‖yr‖<=2∧‖u9‖<=2∧‖ys‖<=2∧‖zj‖<=2:=by
 have h:∀ i j m n:J,‖i‖=1->‖j‖=1->‖m‖=1->‖n‖=1->‖(i+j+m+n)/2‖<=2:=fun i j m n t x y A=>by
   rw [X7,XP];have q:=X8 (i+j+m) n;have r:=X8 (i+j) m;have s:=X8 i j;linarith
 have g:‖(1:J)‖=1:=Xc;have d:‖qp‖=1:=S7;have k:‖qp^2‖=1:=by rw [X6,S7,one_pow]
 have l:‖qp^3‖=1:=by rw [X6,S7,one_pow]
 have p:‖(I:J)‖=1:=Z6;have a:∀ u v:J,‖u‖<=1->‖v‖<=1->‖u+v‖<=2:=fun u v F G=>ZQ (X8 u v) (by linarith);have e:‖(1+I)/2‖<=1:=by rw [X7,XP];have:=X8 (1:J) I;rw [g,p] at this;linarith
 have f:‖(1-I)/2‖<=1:=by rw [X7,XP];have:=X9 (1:J) I;rw [g,p] at this;linarith
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold qD;simpa [sub_eq_add_neg] using h 1 qp (qp^2) (-(qp^3)) g d k (by rwa [Xb])
 · unfold ye;simpa [sub_eq_add_neg] using h 1 qp (-(qp^2)) (qp^3) g d (by rwa [Xb]) l
 · unfold qx;simpa [sub_eq_add_neg] using h 1 (-qp) (qp^2) (qp^3) g (by rwa [Xb]) k l
 · unfold yf;simpa [sub_eq_add_neg] using h (-1) qp (qp^2) (qp^3) (by rwa [Xb]) d k l
 · unfold yr;exact a _ _ e (by rw [X5,d,XE];exact e)
 · unfold u9;exact a _ _ f (by rw [X5,d,XE];exact f)
 · unfold ys;rw [sub_eq_add_neg];exact a _ _ e (by rw [Xb,X5,d,XE];exact e)
 · unfold zj;rw [sub_eq_add_neg];exact a _ _ f (by rw [Xb,X5,d,XE];exact f)
lemma Rw (z:J) :qF (qD*z) (ye*z) (qx*z) (yf*z)=z∧qG (qD*z) (ye*z) (qx*z) (yf*z)=qp*z∧qH (qD*z) (ye*z) (qx*z) (yf*z)=qp^2*z∧ql (qD*z) (ye*z) (qx*z) (yf*z)=qp^3*z∧qY (qD*z) (ye*z) (qx*z) (yf*z)=yr*z∧qZ (qD*z) (ye*z) (qx*z) (yf*z)=u9*z∧y0 (qD*z) (ye*z) (qx*z) (yf*z)=ys*z∧y1 (qD*z) (ye*z) (qx*z) (yf*z)=-zj*z:=by
 obtain ⟨d,e,f,g⟩:=SF;have a:qp^3=I*qp:=by rw [show qp^3=qp^2*qp by ring,yY]
 unfold qF qG qH ql qY qZ y0 y1 yr u9 ys zj;rw [d,e,f,g,yY,a];refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩
lemma GA {z:J} (A:‖z‖ < 1/70) (q:z≠0) :(∑' k:ℕ,qd (k+1) (qD*z) (ye*z) (qx*z) (yf*z))=(-(I/2))*(qe (qD*z)+qe (ye*z)+qe (qx*z)+qe (yf*z) - (qe (yr*z)+qe (u9*z)+qe (ys*z)+qe (zj*z)))/z^4:=by
 have d:=RT
 have e:∀ u:J,‖u‖<=2->‖u*z‖ < 1/30:=fun u y=>by
  rw [X5];calc ‖u‖*‖z‖<=2*‖z‖:=ZY y (ZW _)
   _ < 1/30:=by linarith
 have h:=uy (e _ d.1) (e _ d.2.1) (e _ d.2.2.1) (e _ d.2.2.2.1);have a:=Rw z;unfold KQ qc qa qN at h;rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2] at h;have r:qe (-zj*z)=qe (zj*z):=by rw [neg_mul];exact qW _
 obtain ⟨s,t,_,_,_,_,g⟩:=Rz;obtain ⟨v,x,n,p,_,_⟩:=RA
 have l:(qD*z)*(ye*z)*(qx*z)*(yf*z)=-(I/2)*z^4:=by
  rw [s,t]
  calc (qD*z)*(-I*qx*z)*(qx*z)*(I*qD*z)=-(I ^2)*(qD^2*qx^2)*z^4:=by ring
   _=-(I/2)*z^4:=by rw [Z4,g];ring
 have f:yr^2*ys^2=I/2:=by
  rw [n,p]
  calc ((-1+I)/2+I*qp)*((-1+I)/2-I*qp)
    =(1-2*I+I ^2)/4-I ^2*qp^2:=by ring
   _=I/2:=by rw [yY,Z4];ring
 have i:(yr*z)*(u9*z)*(ys*z)*(-zj*z)=(I/2)*z^4:=by
  rw [v,x]
  calc (yr*z)*(-I*yr*z)*(ys*z)*(-(-I*ys)*z)=-(I ^2)*(yr^2*ys^2)*z^4:=by ring
   _=(I/2)*z^4:=by rw [Z4,f];ring
 rw [r,l,i] at h;have j:z^4≠0:=Xq 4 q;rw [eq_div_iff j];have m:z^8*(∑' k:ℕ,qd (k+1) (qD*z) (ye*z) (qx*z) (yf*z))=z^4*(-(I/2)*(qe (qD*z)+qe (ye*z)+qe (qx*z)+qe (yf*z) - (qe (yr*z)+qe (u9*z)+qe (ys*z)+qe (zj*z)))):=by linear_combination 4*h+(z^8*(∑' k:ℕ,qd (k+1) (qD*z) (ye*z) (qx*z) (yf*z)))*Z4
 exact mul_left_cancel₀ j (by linear_combination m)
lemma RU :(∀ a:ℕ,(qD^(2*a)+ye^(2*a)+qx^(2*a)+yf^(2*a))=(1+(-1:J)^a)*(qD^(2*a)+qx^(2*a))∧(yr^(2*a)+u9^(2*a)+ys^(2*a)+zj^(2*a))=(1+(-1:J)^a)*(yr^(2*a)+ys^(2*a)))∧qD^8+qx^8=-(17/2:J)∧yr^8+ys^8=-(17/2:J)∧qD^12+qx^12=-(99/4:J)*I∧yr^12+ys^12=(99/4:J)*I:=by
 obtain ⟨h,i,_,_,f,d,_⟩:=Rz;obtain ⟨j,k,_,_,g,e⟩:=RA
 refine ⟨fun a=>by
  rw [h,i,j,k,XG,XG,XG,XG,XJ I 2 a,XJ (-I) 2 a,neg_sq,Z4];exact ⟨by ring,by ring⟩,
  by calc qD^8+qx^8=(qD^4+qx^4)^2-2*(qD^4*qx^4):=by ring
    _=(3*I)^2-2*(-(1/4:J)):=by rw [f,d]
    _=-(17/2:J):=by linear_combination 9*Z4,
  by calc yr^8+ys^8=(yr^4+ys^4)^2-2*(yr^4*ys^4):=by ring
    _=(-3*I)^2-2*(-(1/4:J)):=by rw [g,e]
    _=-(17/2:J):=by linear_combination 9*Z4,
  by calc qD^12+qx^12=(qD^4+qx^4)^3-3*(qD^4*qx^4)*(qD^4+qx^4):=by ring
    _=(3*I)^3-3*(-(1/4:J))*(3*I):=by rw [f,d]
    _=-(99/4:J)*I:=by linear_combination 27*I*Z4,
  by calc yr^12+ys^12=(yr^4+ys^4)^3-3*(yr^4*ys^4)*(yr^4+ys^4):=by ring
    _=(-3*I)^3-3*(-(1/4:J))*(-3*I):=by rw [g,e]
    _=(99/4:J)*I:=by linear_combination -27*I*Z4⟩
lemma RP (k:ℕ) (R:1<=k) :fa (fun z:J=>qd k (qD*z) (ye*z) (qx*z) (yf*z))
   (qd k 0 0 0 0) ((w k*((1/2)*f13 k-21*zeta 9*P k):D):J) 8:=by
 have vn:(k:J)≠0:=ZL (by omega)
 have vo:4*(k:J)-1≠0:=by
  have:(1:D)<=(k:D):=by exact_mod_cast R
  intro h;have:=ZP Complex.re h;simp at this;linarith
 obtain ⟨v4,v5,vk,vl,G,vf,l⟩:=Rz;obtain ⟨vz,vA,_,_,v6,vg⟩:=RA;obtain ⟨a,vB,vC,_,_⟩:=RU
 have s:fa (fun z=>qh k (qD*z) (ye*z) (qx*z) (yf*z)/(262144*(k:J)^9))
   (yz k/(262144*(k:J)^9))
   (yz k*((17/2:J)*yj (k-1) 8+yj (2*k) 8)/(262144*(k:J)^9)) 8:=
  Kp (by omega)
   (fun z=>∏ j∈Icc 1 (k-1),(1+(17/2:J)*z^8/(j:J)^8+(1/16:J)*z^16/(j:J)^16))
   (fun z=>by
    have e:=Rw z;unfold qh;rw [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2];congr 1
    · congr 1;refine Xs rfl fun j _=>?_
      set u:J:=z^2/(j:J)^2
      have vp:(1-qD^2*u)*(1-ye^2*u)*(1-qx^2*u)*(1-yf^2*u)=1-3*I*u^2-(1/4:J)*u^4:=by
        rw [v4,v5,XG,XG,neg_sq,Z4]
        calc _=1-(qD^4+qx^4)*u^2+(qD^4*qx^4)*u^4:=by ring
         _=_:=by rw [G,vf];ring
      have vq:(1-yr^2*u)*(1-u9^2*u)*(1-ys^2*u)*(1-zj^2*u)=1+3*I*u^2-(1/4:J)*u^4:=by
        rw [vz,vA,XG,XG,neg_sq,Z4]
        calc _=1-(yr^4+ys^4)*u^2+(yr^4*ys^4)*u^4:=by ring
         _=_:=by rw [v6,vg];ring
      calc _=((1-qD^2*u)*(1-ye^2*u)*(1-qx^2*u)*(1-yf^2*u))*((1-yr^2*u)*(1-u9^2*u)*(1-ys^2*u)*(1-zj^2*u)):=by dsimp only [u];ring
        _=(1-3*I*u^2-(1/4:J)*u^4)*(1+3*I*u^2-(1/4:J)*u^4):=by rw [vp,vq]
        _=1+(17/2:J)*z^8/(j:J)^8+(1/16:J)*z^16/(j:J)^16:=by dsimp only [u];linear_combination -9*(z^2/(j:J)^2)^4*Z4
    · refine Xs rfl fun m _=>?_
      have h6:(qp^3)^2=-I:=by rw [show (qp^3)^2=(qp^2)^3 by ring,yY,show I ^3=I ^2*I by ring,Z4];ring
      set u:J:=z^2/(m:J)^2
      have hp:(1-u)*(1-qp^2*u)*(1-(qp^2)^2*u)*(1-(qp^3)^2*u)=1-u^4:=by
        rw [yY,h6,Z4]
        calc _=(1-u^2)*(1-I ^2*u^2):=by ring
         _=_:=by rw [Z4];ring
      rw [show (1-z^2/(m:J)^2)*(1-(qp*z)^2/(m:J)^2)*(1-(qp^2*z)^2/(m:J)^2)*(1-(qp^3*z)^2/(m:J)^2)=(1-u)*(1-qp^2*u)*(1-(qp^2)^2*u)*(1-(qp^3)^2*u) by dsimp only [u];ring,hp];dsimp only [u];ring)
   (by
    have h1:=fa.fX (Icc 1 (k-1)) (p:=8) (by omega)
      (f:=fun j z=>1+(17/2:J)*z^8/(j:J)^8+(1/16:J)*z^16/(j:J)^16)
      (b:=fun j=>(17/2:J)/(j:J)^8) fun j _=>
        fa.fY (g:=fun z=>(1/16:J)*z^7/(j:J)^16) (fun z=>by ring) (by fun_prop)
    have vi:(∑ j∈Icc 1 (k-1),(17/2:J)/(j:J)^8)=(17/2:J)*yj (k-1) 8:=by
      unfold yj;rw [Finset.mul_sum];exact Xr rfl fun j _=>by ring
    rwa [vi] at h1)
 set m:J:=2*(k:J)-1;set d:J:=2*(k:J);set U:J:=1728*m^4+4304*m^3+4976*m^2+2672*m+528;set Y:J:=6912*m^3+12912*m^2+9952*m+2672
 have n:∀ z:J,let s1:=q1 (ye*z) (qx*z) (yf*z);let v:=q9 (ye*z) (qx*z) (yf*z)
   let k3:=q6 (ye*z) (qx*z) (yf*z);let t:=qD*z;let c0:=t^4-2*s1*t^2-8*k3*t+v;let A:=3*t^2-s1;let B:=t^3-t*s1-2*k3;let e1:=t^2+s1;let E2:=2*A^2+c0-16*t*B;let W:=2*e1^2-E2;let E3:=4*B^2-A*c0;let E4:=c0^2
   e1=0∧E2=0∧W=0∧E3=0∧E4=-256*z^8:=fun z=>by
  have v0:(ye*z)^2=-qx^2*z^2:=by rw [v5];linear_combination qx^2*z^2*Z4
  have v1:(yf*z)^2=-qD^2*z^2:=by rw [v4];linear_combination qD^2*z^2*Z4
  have x:q1 (ye*z) (qx*z) (yf*z)=-qD^2*z^2:=by unfold q1;rw [v0,v1];ring
  have vu:KX (ye*z) (qx*z) (yf*z)=-qx^4*z^4:=by unfold KX;rw [v0,v1];ring
  have hv:q9 (ye*z) (qx*z) (yf*z)=(qD^4+4*qx^4)*z^4:=by unfold q9;rw [x,vu];ring
  have vh:q6 (ye*z) (qx*z) (yf*z)=qD*qx^2*z^3:=by unfold q6;rw [v5,v4];linear_combination -qD*qx^2*z^3*Z4
  have vv:(qD*z)^4-2*q1 (ye*z) (qx*z) (yf*z)*(qD*z)^2 - 8*q6 (ye*z) (qx*z) (yf*z)*(qD*z)+q9 (ye*z) (qx*z) (yf*z)=16*I*z^4:=by rw [x,vh,hv];linear_combination 4*z^4*G-8*z^4*l
  have hA:3*(qD*z)^2-q1 (ye*z) (qx*z) (yf*z)=4*qD^2*z^2:=by rw [x];ring
  have hB:(qD*z)^3-(qD*z)*q1 (ye*z) (qx*z) (yf*z) - 2*q6 (ye*z) (qx*z) (yf*z)=2*qD*(qD^2-qx^2)*z^3:=by rw [x,vh];ring
  have F:(qD^2-qx^2)^2=4*I:=by rw [vk,vl];linear_combination 4*yY
  dsimp only;rw [vv,hA,hB,x]
  exact ⟨by ring,by linear_combination 32*z^4*l,by linear_combination -32*z^4*l,
   by linear_combination 16*qD^2*z^6*F,by linear_combination 256*z^8*Z4⟩
 have Q:fa (fun z=>y6 m (qD*z) (q1 (ye*z) (qx*z) (yf*z))
    (q9 (ye*z) (qx*z) (yf*z)) (q6 (ye*z) (qx*z) (yf*z)))
   (4*d^9*KS m) (-256*d*U) 8:=
  fa.fY (g:=fun _=>0)
   (fun z=>by obtain ⟨v7,v8,hW,v9,va⟩:=n z;unfold y6 KS;dsimp only;rw [hW,v8,v9,va,v7];dsimp only [m,d,U];ring) continuousAt_const
 have y:fa (fun z=>y3 m (qD*z) (q1 (ye*z) (qx*z) (yf*z))
    (q9 (ye*z) (qx*z) (yf*z)) (q6 (ye*z) (qx*z) (yf*z)))
   (4*(9*d^8*KS m+d^9*zU m)) (-256*(U+d*Y)) 8:=
  fa.fY (g:=fun _=>0)
   (fun z=>by obtain ⟨v7,v8,hW,v9,va⟩:=n z;unfold y3 KS zU;dsimp only;rw [hW,v8,v9,va,v7];dsimp only [m,d,U,Y];ring) continuousAt_const
 have v2:fa (fun z=>qm k (qD*z) (ye*z) (qx*z) (yf*z))
   (-4*KC k-4/(4*(k:J)-1)-16/(k:J))
   (84*(zeta 9:J)-68*yj (k-1) 9-16*yj (2*k) 9) 8:=by
  have i:qp^4=-1:=(by rw [show qp^4=(qp^2)^2 by ring,yY,Z4]);have v3:qp^6=-I:=by rw [show qp^6=qp^4*qp^2 by ring,i,yY];ring
  have q:qp^8=1:=by rw [show qp^8=(qp^4)^2 by ring,i];ring
  have M:qp^12=-1:=by rw [show qp^12=(qp^4)^3 by ring,i];ring
  have N:qp^16=1:=by rw [show qp^16=(qp^8)^2 by ring,q];ring
  have vd:qp^18=I:=(by rw [show qp^18=qp^16*qp^2 by ring,N,yY,XF]);have ve:qp^24=1:=by rw [show qp^24=(qp^8)^3 by ring,q];ring
  exact Kn
   (yI k 4 R (by omega) ![-1,-1,-1,-1,-1,-1,-1,-1]
    ![qD,ye,qx,yf,yr,u9,ys,zj] 68
    (fun r hr=>by
      rcases (by omega:r=0∨r=1∨r=2) with rfl | rfl | rfl
      · have h1:=a 1;simp only [sum_univ_eight,XN,XO,cons_val];linear_combination -(h1.1+h1.2)
      · have h2:=a 2;simp only [sum_univ_eight,XN,XO,cons_val];linear_combination -(h2.1+h2.2)-2*(G+v6)
      · have h3:=a 3;simp only [sum_univ_eight,XN,XO,cons_val];linear_combination -(h3.1+h3.2))
    (by
        have h4:=a 4;simp only [sum_univ_eight,XN,XO,cons_val]
        linear_combination -2*(h4.1+h4.2)-4*(vB+vC)))
   (yI (2*k+1) 4 (by omega) (by omega) ![2,2,2,2] ![1,qp,qp^2,qp^3] 16
    (fun r hr=>by
      rcases (by omega:r=0∨r=1∨r=2) with rfl | rfl | rfl
      · simp only [sum_univ_four,XN,XO,cons_val,← XJ,v3];linear_combination 2*yY+2*i
      · simp only [sum_univ_four,XN,XO,cons_val,← XJ,i,q,M];ring
      · simp only [sum_univ_four,XN,XO,cons_val,← XJ,v3,M,vd];ring)
    (by
        simp only [sum_univ_four,XN,XO,cons_val,← XJ,q,N,ve];ring))
   (by simp only [Nat.add_sub_cancel];ring) fun z=>by
    have e:=Rw z;unfold qm;rw [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2,show q0 (k:D) (-zj*z)=q0 (k:D) (zj*z) by rw [neg_mul];exact qW _]
    simp only [sum_univ_eight,sum_univ_four,XN,XO,cons_val];ring
 refine Kg R (by omega) s Q y v2 ?_
 rw [Kr (m:=8) R,Kr (m:=9) R,Ke,KH,y4,y4,y4,y4];unfold f13 Z5 P R5 KS zU;dsimp only [m,d,U,Y];push_cast;field_simp [vn,vo];ring
theorem GB:HasSum (fun k:ℕ=>w (k+1)*f13 (k+1)) (252*zeta 4*zeta 9-198*zeta 13):=by
 obtain ⟨_,_,_,_,n,_,_⟩:=Rz;obtain ⟨_,_,_,_,p,_⟩:=RA;obtain ⟨a,Q,U,q,s⟩:=RU;have e:=RT
 have h:HasSum (fun k:ℕ=>w (k+1)*((1/2)*f13 (k+1)-21*zeta 9*P (k+1))) (-99*zeta 13):=by
  refine Kq (R:=1/70) (by norm_num) 8
   (fun z=>qD*z) (fun z=>ye*z) (fun z=>qx*z) (fun z=>yf*z)
   (ZB.const_mul _) (ZB.const_mul _)
   (ZB.const_mul _) (ZB.const_mul _)
   ⟨XA _,XA _,XA _,XA _⟩
   (fun z m=>by
    have Y:‖z‖ < 1/70:=by simpa using m
    have f:∀ u:J,‖u‖<=2->‖u*z‖<=1/30:=fun u W=>by
      rw [X5];exact ZQ (ZY W (ZW _)) (by linarith)
    exact ⟨f _ e.1,f _ e.2.1,f _ e.2.2.1,f _ e.2.2.2.1⟩)
   (fun k=>RP (k+1) (by omega)) ?_
  let c:Fin 8->J:=![-(I/2),-(I/2),-(I/2),-(I/2),I/2,I/2,I/2,I/2];let d:Fin 8->J:=![qD,ye,qx,yf,yr,u9,ys,zj]
  have v:=KE (N:=8) 6 (by omega) c d
   (by have x:=a 1;simp only [sum_univ_eight,c,d,XN,XO,cons_val];linear_combination -(I/2)*(x.1-x.2))
   (fun r v0 v1=>by
    rcases (by omega:r=2∨r=3∨r=4) with rfl | rfl | rfl
    · have y:=a 3;simp only [sum_univ_eight,c,d,XN,XO,cons_val];linear_combination -(I/2)*(y.1-y.2)
    · have A:=a 4;simp only [sum_univ_eight,c,d,XN,XO,cons_val];linear_combination -(I/2)*(A.1-A.2)-I*(Q-U)
    · have F:=a 5;simp only [sum_univ_eight,c,d,XN,XO,cons_val];linear_combination -(I/2)*(F.1-F.2))
  have j:2*(∑ i:Fin 8,c i*(d i)^4)*(zeta 5:J)=((12*zeta 5:D):J):=by
   rw [show (∑ i:Fin 8,c i*(d i)^4)=6 by
    have G:=a 2;simp only [sum_univ_eight,c,d,XN,XO,cons_val]
    linear_combination -(I/2)*(G.1-G.2)-I*(n-p)-6*Z4];push_cast;ring
  have l:2*(∑ i:Fin 8,c i*(d i)^12)*(zeta 13:J)=((-99*zeta 13:D):J):=by
   rw [show (∑ i:Fin 8,c i*(d i)^12)=-(99/2:J) by
    have M:=a 6;simp only [sum_univ_eight,c,d,XN,XO,cons_val]
    linear_combination -(I/2)*(M.1-M.2)-I*(q-s)+(99/2:J)*Z4];push_cast;ring
  simp only [show 2*6-4=8 by norm_num,show 2*6=12 by norm_num,show 2*6+1=13 by norm_num,j,l] at v
  refine v.congr' ?_
  filter_upwards [ZJ (ball_mem_nhds 0 (by norm_num:(0:D) < 1/70)),ZI] with z m t
  rw [GA (by simpa using m) (ZG t)];simp only [sum_univ_eight,c,d,XN,XO,cons_val];ring
 have g:=(h.mul_left 2).add (RS.mul_left (42*zeta 9));rw [show 2*(-99*zeta 13)+42*zeta 9*(6*zeta 4)=252*zeta 4*zeta 9-198*zeta 13 by ring] at g;exact g.congr_fun fun k=>by ring
theorem B8 :HasSum (fun k:ℕ=>w (k+1)*Z5 (k+1)) (12*zeta 5)∧HasSum (fun k:ℕ=>w (k+1)*f7 (k+1)) (15*zeta 7)∧HasSum (fun k:ℕ=>w (k+1)*f9 (k+1)) (7*zeta 9+18*zeta 4*zeta 5)∧HasSum (fun k:ℕ=>w (k+1)*f11 (k+1)) (30*zeta 11)∧HasSum (fun k:ℕ=>w (k+1)*f13 (k+1)) (252*zeta 4*zeta 9-198*zeta 13)∧HasSum (fun k:ℕ=>g6 (k+1)) (93*zeta 5+180*zeta 4*Real.log 2):=
 ⟨SE,Gv,Gx,Gz,GB,OMA.S_mo_487665.identity6⟩
end
end MO487665.Assembly

theorem OMA.solution : type_of% @OMA.S_mo_487665.main :=
  MO487665.Assembly.B8
