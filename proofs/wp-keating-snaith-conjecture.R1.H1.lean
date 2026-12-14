import OMAReductions.R_wp_keating_snaith_conjecture_R1

/-!
Unconditional proof of `OMA.R_wp_keating_snaith_conjecture_R1.H1`: Hardy-Littlewood (1918)
second moment (`k = 1`, `C_1 = 1`) and Ingham (1926) fourth moment (`k = 2`, `C_2 = 1 / (2 * pi^2)`)
for the Riemann zeta function on the critical line via smooth approximate functional equations,
Gamma-ratio bounds, weighted Montgomery-Vaughan mean value theorems, divisor/Mobius asymptotics,
cross-term contour shifting to `Re(s) = 3/8`, and dyadic summation.
-/

open Filter MeasureTheory OMA.S_wp_keating_snaith_conjecture
open scoped BigOperators ENNReal Topology

namespace KSWork
open Real (log exp sqrt rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
lemma q0 (m:ℕ) :
   (ascPochhammer ℝ m).eval (2:ℝ)=((m+1).factorial:ℝ):=by
 induction m with
 | zero =>
   simp [ascPochhammer_zero]
 | succ m ih =>
   rw [ascPochhammer_succ_eval,ih]
   have hfac: (m+1+1).factorial=(m+2)*(m+1).factorial:=Nat.factorial_succ (m+1)
   rw [show m+1+1=m+2 from rfl] at hfac
   rw [show (m+1+1)=(m+2) from rfl,hfac,cast_mul]
   push_cast
   ring
lemma q1 {r: ℝ} (hr0: 0≤ r) (hr1: r < 1) :
   Summable (fun m:ℕ=>((m+1:ℝ)^2)*r^m):=by
 have hρ0: 0≤ (1+r)/2:=by linarith
 have hρpos: 0 < (1+r)/2:=by linarith
 have hρ1: (1+r)/2 < 1:=by linarith
 have hrρ: r < (1+r)/2:=by linarith
 have hratio: 0≤ r/((1+r)/2):=div_nonneg hr0 hρ0
 have hratio1: r/((1+r)/2) < 1:=(div_lt_one hρpos).mpr hrρ
 have hlim: Tendsto (fun m:ℕ=>((m+1:ℝ)^2)*(r/((1+r)/2))^m) atTop (𝓝 0):=by
   have hpow: Tendsto (fun m:ℕ=>((m:ℝ)^2)*(r/((1+r)/2))^m) atTop (𝓝 0):=by simpa using tendsto_pow_const_mul_const_pow_of_lt_one 2 hratio hratio1
   have hlin: Tendsto (fun m:ℕ=>((m:ℝ))*(r/((1+r)/2))^m) atTop (𝓝 0):=by simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hratio hratio1
   have hcst: Tendsto (fun m:ℕ=>(r/((1+r)/2))^m) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratio1
   have hcomb:=(hpow.add (hlin.const_mul 2)).add hcst
   simp only [mul_zero,add_zero] at hcomb
   exact hcomb.congr (fun m=>by ring)
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp
   ((hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun m hm=>hm.le)
 let C:ℝ:=Finset.sup' (range (N+1)) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
   (fun k:ℕ=>max 1 (((k+1:ℝ)^2)*(r/((1+r)/2))^k))
 refine Summable.of_nonneg_of_le (fun m=>by positivity) (fun m=>?_)
   ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C)
 have hleC: ((m+1:ℝ)^2)*(r/((1+r)/2))^m≤ C:=by
   by_cases hm: m≤ N
   · exact le_trans (le_max_right 1 _)
       (Finset.le_sup' (fun k:ℕ=>max 1 (((k+1:ℝ)^2)*(r/((1+r)/2))^k))
         (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
   · have h1: ((m+1:ℝ)^2)*(r/((1+r)/2))^m≤ 1:=hN m (by omega)
     exact le_trans h1 (le_trans (le_max_left 1 _)
       (Finset.le_sup' (fun k:ℕ=>max 1 (((k+1:ℝ)^2)*(r/((1+r)/2))^k))
         (Finset.mem_range.mpr (Nat.succ_pos _))))
 have hmul:=mul_le_mul_of_nonneg_right hleC (pow_nonneg hρpos.le m)
 rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero m hρpos.ne')] at hmul
 exact hmul
lemma q2 {r: ℝ} (hr0: 0≤ r) (hr1: r < 1) :
   Summable (fun m:ℕ=>((m+1:ℝ))*r^m):=by
 refine Summable.of_nonneg_of_le (fun m=>by positivity) (fun m=>?_)
   (q1 hr0 hr1)
 have hm1: (1:ℝ)≤ (m:ℝ)+1:=by linarith [cast_nonneg (α:=ℝ) m]
 have hsq: (m:ℝ)+1≤ ((m:ℝ)+1)^2:=by nlinarith
 exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hr0 m)
lemma q3 {r: ℝ} (hr0: 0≤ r) (hr1: r < 1) :
   ∑' m:ℕ,((m+1:ℝ))*r^m=(1 - r)⁻¹^2:=by
 have h1:=q2 hr0 hr1
 have h0:=summable_geometric_of_lt_one hr0 hr1
 have hsub: (1 - r)*(∑' m:ℕ,((m+1:ℝ))*r^m)=∑' m:ℕ,r^m:=by
   have hsplit: ∑' m:ℕ,((m+1:ℝ))*r^m =
       1+∑' m:ℕ,((m+2:ℝ))*r^(m+1):=by
     rw [h1.tsum_eq_zero_add]
     congr 1
     · simp
     · congr 1; ext m; push_cast; ring
   have hmul: r*(∑' m:ℕ,((m+1:ℝ))*r^m) =
       ∑' m:ℕ,((m+1:ℝ))*r^(m+1):=by
     rw [← tsum_mul_left]
     congr 1; ext m; ring
   have h1': Summable (fun m:ℕ=>((m+2:ℝ))*r^(m+1)) :=
     (h1.comp_injective Nat.succ_injective).congr fun m=>by simp only [Function.comp_def,Nat.succ_eq_add_one]; push_cast; ring
   have h2': Summable (fun m:ℕ=>((m+1:ℝ))*r^(m+1)):=(h1.mul_left r).congr fun m=>by ring
   have h0': ∑' m:ℕ,r^m=1+∑' m:ℕ,r^(m+1):=by rw [h0.tsum_eq_zero_add]; simp
   calc (1 - r)*(∑' m:ℕ,((m+1:ℝ))*r^m)
      =(∑' m:ℕ,((m+1:ℝ))*r^m) - r*(∑' m:ℕ,((m+1:ℝ))*r^m):=by ring
     _ = 1+((∑' m:ℕ,((m+2:ℝ))*r^(m+1)) -
           ∑' m:ℕ,((m+1:ℝ))*r^(m+1)):=by rw [hmul,hsplit]; ring
     _ = 1+∑' m:ℕ,(((m+2:ℝ))*r^(m+1) - ((m+1:ℝ))*r^(m+1)):=by rw [← h1'.tsum_sub h2']
     _ = 1+∑' m:ℕ,r^(m+1):=by congr 1; congr 1; ext m; ring
     _ = ∑' m:ℕ,r^m:=h0'.symm
 rw [tsum_geometric_of_lt_one hr0 hr1] at hsub
 have hne: 1 - r≠0:=by linarith
 calc ∑' m:ℕ,((m+1:ℝ))*r^m
    =(1 - r)⁻¹*((1 - r)*∑' m:ℕ,((m+1:ℝ))*r^m):=by rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul]
   _ = (1 - r)⁻¹*(1 - r)⁻¹:=by rw [hsub]
   _ = (1 - r)⁻¹^2:=by ring
lemma q4 {r: ℝ} (hr0: 0≤ r) (hr1: r < 1) :
   ∑' m:ℕ,((m+1:ℝ)^2)*r^m=(1+r)/(1 - r)^3:=by
 have h2:=q1 hr0 hr1
 have h1:=q2 hr0 hr1
 have h0:=summable_geometric_of_lt_one hr0 hr1
 have hsub: (1 - r)*(∑' m:ℕ,((m+1:ℝ)^2)*r^m) =
     (∑' m:ℕ,r^m)+2*r*(∑' m:ℕ,((m+1:ℝ))*r^m):=by
   have hsplit: ∑' m:ℕ,((m+1:ℝ)^2)*r^m =
       1+∑' m:ℕ,((m+2:ℝ)^2)*r^(m+1):=by
     rw [h2.tsum_eq_zero_add]
     congr 1
     · simp
     · congr 1; ext m; push_cast; ring
   have hmul: r*(∑' m:ℕ,((m+1:ℝ)^2)*r^m) =
       ∑' m:ℕ,((m+1:ℝ)^2)*r^(m+1):=by
     rw [← tsum_mul_left]
     congr 1; ext m; ring
   have h2a: Summable (fun m:ℕ=>((m+2:ℝ)^2)*r^(m+1)) :=
     (h2.comp_injective Nat.succ_injective).congr fun m=>by simp only [Function.comp_def,Nat.succ_eq_add_one]; push_cast; ring
   have h2b: Summable (fun m:ℕ=>((m+1:ℝ)^2)*r^(m+1)):=(h2.mul_left r).congr fun m=>by ring
   have h0': ∑' m:ℕ,r^m=1+∑' m:ℕ,r^(m+1):=by rw [h0.tsum_eq_zero_add]; simp
   have h0s: Summable (fun m:ℕ=>r^(m+1)):=(h0.mul_left r).congr fun m=>by ring
   have h1s: Summable (fun m:ℕ=>2*r*(((m+1:ℝ))*r^m)):=h1.mul_left (2*r)
   calc (1 - r)*(∑' m:ℕ,((m+1:ℝ)^2)*r^m)
      =(∑' m:ℕ,((m+1:ℝ)^2)*r^m) -
           r*(∑' m:ℕ,((m+1:ℝ)^2)*r^m):=by ring
     _ = 1+((∑' m:ℕ,((m+2:ℝ)^2)*r^(m+1)) -
           ∑' m:ℕ,((m+1:ℝ)^2)*r^(m+1)):=by rw [hmul,hsplit]; ring
     _ = 1+∑' m:ℕ,(((m+2:ℝ)^2)*r^(m+1) -
           ((m+1:ℝ)^2)*r^(m+1)):=by rw [← h2a.tsum_sub h2b]
     _ = 1+∑' m:ℕ,(r^(m+1)+2*r*(((m+1:ℝ))*r^m)):=by congr 1; congr 1; ext m; ring
     _ = 1+((∑' m:ℕ,r^(m+1))+∑' m:ℕ,2*r*(((m+1:ℝ))*r^m)):=by rw [h0s.tsum_add h1s]
     _ = (1+∑' m:ℕ,r^(m+1))+2*r*(∑' m:ℕ,((m+1:ℝ))*r^m):=by rw [tsum_mul_left]; ring
     _ = (∑' m:ℕ,r^m)+2*r*(∑' m:ℕ,((m+1:ℝ))*r^m):=by rw [← h0']
 rw [tsum_geometric_of_lt_one hr0 hr1,q3 hr0 hr1] at hsub
 have hne: 1 - r≠0:=by linarith
 have hval: (1 - r)⁻¹+2*r*(1 - r)⁻¹^2=(1+r)/(1 - r)^2:=by
   field_simp
   ring
 rw [hval] at hsub
 calc ∑' m:ℕ,((m+1:ℝ)^2)*r^m
    =((1 - r)*∑' m:ℕ,((m+1:ℝ)^2)*r^m)/(1 - r):=by rw [mul_div_cancel_left₀ _ hne]
   _ = ((1+r)/(1 - r)^2)/(1 - r):=by rw [hsub]
   _ = (1+r)/(1 - r)^3:=by field_simp
lemma arithmeticFactor_two: arithmeticFactor 2=6/Real.pi^2:=by
 unfold arithmeticFactor
 have hfactor: ∀ p: Nat.Primes,
     (let q:ℝ:=(p:ℕ)
      (1 - 1/q)^((2:ℝ)^2)*∑' m:ℕ,((ascPochhammer ℝ m).eval (2:ℝ)/(m.factorial:ℝ))^2/q^m) =
     1 - 1/((p:ℕ):ℝ)^2:=by
   intro p
   dsimp only
   have hp2: (2:ℝ)≤ ((p:ℕ):ℝ):=by exact_mod_cast p.2.two_le
   have hq_pos: (0:ℝ) < ((p:ℕ):ℝ):=by linarith
   have hr0: 0≤ 1/((p:ℕ):ℝ):=by positivity
   have hr1: 1/((p:ℕ):ℝ) < 1:=(div_lt_one hq_pos).mpr (by linarith)
   have hsub_ne: 1 - 1/((p:ℕ):ℝ)≠0:=by linarith
   have hpow: (1 - 1/((p:ℕ):ℝ))^((2:ℝ)^2) =
       (1 - 1/((p:ℕ):ℝ))^(4:ℕ):=by
     have: (2:ℝ)^2=((4:ℕ):ℝ):=by norm_num
     rw [this,rpow_natCast]
   have hterm: (fun m: ℕ =>
       ((ascPochhammer ℝ m).eval (2:ℝ)/(m.factorial:ℝ))^2/((p:ℕ):ℝ)^m) =
       fun m:ℕ=>((m+1:ℝ)^2)*(1/((p:ℕ):ℝ))^m:=by
     funext m
     have hfac_ne: (m.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
     rw [q0,Nat.factorial_succ,cast_mul,mul_div_cancel_right₀ _ hfac_ne]
     push_cast
     rw [one_div_pow,div_eq_mul_inv,one_div]
   rw [hpow,hterm,q4 hr0 hr1]
   field_simp [hsub_ne,hq_pos.ne']
   ring
 rw [funext hfactor]
 have hzeta: HasProd (fun p: Nat.Primes=>(1 - ((p:ℕ):ℂ)^(-(2:ℂ)))⁻¹)
     (riemannZeta 2) :=
   riemannZeta_eulerProduct_hasProd (by norm_num)
 rw [riemannZeta_two] at hzeta
 have hpi_ne: ((Real.pi:ℂ)^2/6)≠0:=by
   have: (Real.pi^2/6:ℝ)≠0:=by positivity
   exact_mod_cast this
 have hinv: HasProd (fun p: Nat.Primes=>1 - ((p:ℕ):ℂ)^(-(2:ℂ)))
     (((Real.pi:ℂ)^2/6)⁻¹):=by
   rw [HasProd] at hzeta ⊢
   have h1:=hzeta.inv₀ hpi_ne
   refine h1.congr (fun s=>?_)
   rw [← Finset.prod_inv_distrib]
   exact Finset.prod_congr rfl fun p _=>inv_inv _
 have hcast: ∀ p: Nat.Primes,
     (((1 - 1/((p:ℕ):ℝ)^2:ℝ):ℂ))=1 - ((p:ℕ):ℂ)^(-(2:ℂ)):=by
   intro p
   have hcpow: ((p:ℕ):ℂ)^(-(2:ℂ))=(((1/((p:ℕ):ℝ)^2:ℝ):ℂ)):=by
     rw [Complex.cpow_neg,show (2:ℂ)=((2:ℕ):ℂ) by norm_num,Complex.cpow_natCast]
     push_cast
     rw [one_div]
   rw [hcpow]
   push_cast
   rfl
 have hinv': HasProd (fun p: Nat.Primes=>((1 - 1/((p:ℕ):ℝ)^2:ℝ):ℂ))
     ((6/Real.pi^2:ℝ):ℂ):=by
   rw [HasProd] at hinv ⊢
   have hval: (((Real.pi:ℂ)^2/6)⁻¹)=((6/Real.pi^2:ℝ):ℂ):=by push_cast; rw [inv_div]
   rw [← hval]
   exact hinv.congr (fun s=>Finset.prod_congr rfl fun p _=>(hcast p).symm)
 have hreal: HasProd (fun p: Nat.Primes=>1 - 1/((p:ℕ):ℝ)^2) (6/Real.pi^2):=by
   rw [HasProd] at hinv' ⊢
   have hcomp:=Complex.continuous_re.continuousAt.tendsto.comp hinv'
   refine hcomp.congr (fun s=>?_)
   simp only [Function.comp_def]
   rw [← Complex.ofReal_prod,Complex.ofReal_re]
 exact hreal.tprod_eq
lemma q5 {x: ℝ} (hx: 0≤ x) :
   0≤ log (1+x) - x+x^2/2∧log (1+x) - x+x^2/2≤ x^3/3:=by
 let f:ℝ->ℝ:=fun t=>log (1+t) - t+t^2/2
 have hderiv: ∀ t∈Set.Icc (0:ℝ) x,
     HasDerivAt f (t^2/(1+t)) t:=by
   intro t ht
   have h1t: 1+t≠0:=by linarith [ht.1]
   have h1: HasDerivAt (fun s:ℝ=>log (1+s)) (1/(1+t)) t:=by simpa using ((hasDerivAt_id t).const_add 1).log h1t
   have h2: HasDerivAt (fun s:ℝ=>s) 1 t:=hasDerivAt_id t
   have h3: HasDerivAt (fun s:ℝ=>s^2/2) t t:=by simpa using ((hasDerivAt_pow 2 t).div_const 2)
   have hcomb:=(h1.sub h2).add h3
   have heq: 1/(1+t) - 1+t=t^2/(1+t):=by
     field_simp [h1t]
     ring
   rwa [heq] at hcomb
 constructor
 · have hmono: MonotoneOn f (Set.Icc 0 x):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
     · exact fun t ht=>(hderiv t ht).continuousAt.continuousWithinAt
     · exact fun t ht=>(hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
     · intro t ht
       rw [(hderiv t (interior_subset ht)).deriv]
       have ht0: 0≤ t:=(interior_subset ht).1
       positivity
   have h0: f 0=0:=by simp [f]
   simpa [h0,f] using hmono ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
 · let g:ℝ->ℝ:=fun t=>t^3/3 - f t
   have hderiv_g: ∀ t∈Set.Icc (0:ℝ) x,
       HasDerivAt g (t^3/(1+t)) t:=by
     intro t ht
     have h1t: 1+t≠0:=by linarith [ht.1]
     have h3: HasDerivAt (fun s:ℝ=>s^3/3) (t^2) t:=by simpa using ((hasDerivAt_pow 3 t).div_const 3)
     have hcomb:=h3.sub (hderiv t ht)
     have heq: t^2 - t^2/(1+t)=t^3/(1+t):=by
       field_simp [h1t]
       ring
     rwa [heq] at hcomb
   have hmono: MonotoneOn g (Set.Icc 0 x):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
     · exact fun t ht=>(hderiv_g t ht).continuousAt.continuousWithinAt
     · exact fun t ht=>(hderiv_g t (interior_subset ht)).differentiableAt.differentiableWithinAt
     · intro t ht
       rw [(hderiv_g t (interior_subset ht)).deriv]
       have ht0: 0≤ t:=(interior_subset ht).1
       positivity
   have h0: g 0=0:=by simp [g,f]
   have hgx:=hmono ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
   rw [h0] at hgx
   dsimp only [g,f] at hgx
   linarith
lemma q6 {z: ℝ} (hz: 0≤ z) :
   Summable (fun j: ℕ =>
     let n:ℝ:=(j+1:ℕ)
     n*log (1+z/n) - z+z^2/(2*n)):=by
 have hsum_inv_sq: Summable (fun j:ℕ=>(z^3/3)*(1/((j+1:ℕ):ℝ)^2)):=by
   have h:=(Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)).comp_injective Nat.succ_injective
   exact (h.mul_left (z^3/3)).congr fun j=>by simp only [Function.comp_def,one_div]
 refine Summable.of_nonneg_of_le (fun j=>?_) (fun j=>?_) hsum_inv_sq
 · dsimp only
   set n:ℝ:=((j+1:ℕ):ℝ)
   have hn: 0 < n:=by positivity
   have h:=(q5 (div_nonneg hz hn.le)).1
   have heq: n*log (1+z/n) - z+z^2/(2*n) =
       n*(log (1+z/n) - z/n+(z/n)^2/2):=by
     field_simp [hn.ne']
   rw [heq]
   exact mul_nonneg hn.le h
 · dsimp only
   set n:ℝ:=((j+1:ℕ):ℝ)
   have hn: 0 < n:=by positivity
   have h:=(q5 (div_nonneg hz hn.le)).2
   have heq: n*log (1+z/n) - z+z^2/(2*n) =
       n*(log (1+z/n) - z/n+(z/n)^2/2):=by
     field_simp [hn.ne']
   rw [heq]
   have hle:=mul_le_mul_of_nonneg_left h hn.le
   refine hle.trans_eq ?_
   field_simp [hn.ne']
lemma q7 (m N:ℕ) :
   ∑ j∈range N,
     (((j+1:ℕ):ℝ)*(log ((j+1+m+1:ℕ):ℝ) -
       log ((j+1+m:ℕ):ℝ))) =
   (N:ℝ)*log ((N+m+1:ℕ):ℝ) -
     (log ((N+m).factorial:ℝ) - log (m.factorial:ℝ)):=by
 induction N with
 | zero =>
   simp
 | succ N ih =>
   rw [sum_range_succ,ih,Nat.add_right_comm N 1 m,Nat.factorial_succ,cast_mul,Real.log_mul (by positivity) (by positivity)]
   push_cast
   ring
lemma q8 (m:ℕ) :
   Tendsto (fun N: ℕ =>
     log ((N+m).factorial:ℝ) -
       ((N+m:ℝ)+1/2)*log (N+m:ℝ)+(N+m:ℝ) -
       log (2*Real.pi)/2) atTop (𝓝 0):=by
 have hst:=Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m)
 have hlog: Tendsto (fun N:ℕ=>log (Stirling.stirlingSeq (N+m))) atTop
     (𝓝 (log √Real.pi)) :=
   (Real.continuousAt_log (sqrt_pos.mpr pi_pos).ne').tendsto.comp hst
 have hsub:=hlog.sub_const (log √Real.pi)
 rw [sub_self] at hsub
 refine hsub.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with N hN
 have hNm_pos: (0:ℝ) < (N+m:ℝ):=by positivity
 have hNm_nat: ((N+m:ℕ):ℝ)=(N+m:ℝ):=by push_cast; rfl
 have hfac_pos: (0:ℝ) < ((N+m).factorial:ℝ):=by positivity
 have h2Nm_pos: (0:ℝ) < 2*(N+m:ℝ):=by positivity
 have hsqrt_pos: (0:ℝ) < √(2*(N+m:ℝ)):=sqrt_pos.mpr h2Nm_pos
 have hpow_pos: (0:ℝ) < ((N+m:ℝ)/exp 1)^(N+m):=by positivity
 have hst_eq: Stirling.stirlingSeq (N+m) =
     ((N+m).factorial:ℝ)/(√(2*(N+m:ℝ))*((N+m:ℝ)/exp 1)^(N+m)):=by
   simp [Stirling.stirlingSeq,hNm_nat]
 rw [hst_eq,Real.log_div hfac_pos.ne' (mul_pos hsqrt_pos hpow_pos).ne',
   Real.log_mul hsqrt_pos.ne' hpow_pos.ne',Real.log_sqrt h2Nm_pos.le,
   Real.log_mul (by norm_num) hNm_pos.ne',log_pow,
   Real.log_div hNm_pos.ne' (exp_pos 1).ne',Real.log_exp,
   Real.log_sqrt pi_pos.le,Real.log_mul (by norm_num) pi_pos.ne']
 push_cast
 ring
lemma q9 (m:ℕ) :
   Tendsto (fun N:ℕ=>(N:ℝ)*(log ((N+m+1:ℕ):ℝ) - log ((N+m:ℕ):ℝ))) atTop (𝓝 1):=by
 have h1: Tendsto (fun N:ℕ=>(N:ℝ)/((N+m:ℕ):ℝ)) atTop (𝓝 1):=by
   have hinv: Tendsto (fun N:ℕ=>(m:ℝ)/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
   have hden: Tendsto (fun N:ℕ=>1+(m:ℝ)/(N:ℝ)) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add hinv
   have hq: Tendsto (fun N:ℕ=>(1+(m:ℝ)/(N:ℝ))⁻¹) atTop (𝓝 1):=by simpa using hden.inv₀ one_ne_zero
   refine hq.congr' ?_
   filter_upwards [Filter.eventually_ge_atTop 1] with N hN
   have hNpos: (N:ℝ)≠0:=by positivity
   push_cast
   field_simp [hNpos]
 have h2: Tendsto (fun N: ℕ =>
     ((N+m:ℕ):ℝ)*log (1+1/((N+m:ℕ):ℝ))) atTop (𝓝 1):=by
   have hlim: Tendsto (fun x:ℝ=>log (1+x)/x) (𝓝[≠] 0) (𝓝 1):=by
     have hd: HasDerivAt (fun x:ℝ=>log (1+x)) 1 0:=by simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num)
     have hsl:=hasDerivAt_iff_tendsto_slope.mp hd
     refine hsl.congr (fun x=>?_)
     simp [slope_def_field]
   have hinv: Tendsto (fun N:ℕ=>(1:ℝ)/((N+m:ℕ):ℝ)) atTop (𝓝[≠] 0):=by
     rw [tendsto_nhdsWithin_iff]
     refine ⟨?_,?_⟩
     · exact tendsto_const_nhds.div_atTop
         (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m))
     · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
       have: (0:ℝ) < ((N+m:ℕ):ℝ):=by positivity
       exact (one_div_pos.mpr this).ne'
   refine (hlim.comp hinv).congr' ?_
   filter_upwards [Filter.eventually_ge_atTop 1] with N hN
   simp only [Function.comp_def,one_div,div_inv_eq_mul,mul_comm]
 have hmul:=h1.mul h2
 rw [one_mul] at hmul
 refine hmul.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with N hN
 have hNm: (0:ℝ) < ((N+m:ℕ):ℝ):=by positivity
 have hNm1: (0:ℝ) < ((N+m+1:ℕ):ℝ):=by positivity
 have hdiv: (1:ℝ)+1/((N+m:ℕ):ℝ)=((N+m+1:ℕ):ℝ)/((N+m:ℕ):ℝ):=by
   push_cast
   field_simp [hNm.ne']
 rw [hdiv,Real.log_div hNm1.ne' hNm.ne']
 field_simp [hNm.ne']
lemma q10 (m:ℕ) :
   logBarnesOnePlus ((m+1:ℕ):ℝ) - logBarnesOnePlus (m:ℝ)=log (m.factorial:ℝ):=by
 unfold logBarnesOnePlus
 have hs1:=q6 (z:=((m+1:ℕ):ℝ)) (by positivity)
 have hs0:=q6 (z:=(m:ℝ)) (by positivity)
 have htsum: (∑' j:ℕ,
     let n:ℝ:=(j+1:ℕ)
     n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
     (∑' j:ℕ,
       let n:ℝ:=(j+1:ℕ)
       n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n)) =
     ∑' j:ℕ,
       let n:ℝ:=(j+1:ℕ)
       (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n)) :=
   (hs1.tsum_sub hs0).symm
 have hlim_sum: Tendsto (fun N: ℕ =>
     ∑ j∈range N,
       let n:ℝ:=(j+1:ℕ)
       (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))) atTop
     (𝓝 (∑' j:ℕ,
       let n:ℝ:=(j+1:ℕ)
       (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n)))) :=
   (hs1.sub hs0).hasSum.tendsto_sum_nat
 let C0: ℝ :=
   (((m+1:ℕ):ℝ)/2*log (2*Real.pi) -
       (((m+1:ℕ):ℝ)+(1+Real.eulerMascheroniConstant)*((m+1:ℕ):ℝ)^2)/2) -
     ((m:ℝ)/2*log (2*Real.pi) -
       ((m:ℝ)+(1+Real.eulerMascheroniConstant)*(m:ℝ)^2)/2)
 have hconst_add: Tendsto (fun N: ℕ =>
     C0+∑ j∈range N,
       let n:ℝ:=(j+1:ℕ)
       (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))) atTop
     (𝓝 ((((m+1:ℕ):ℝ)/2*log (2*Real.pi) -
         (((m+1:ℕ):ℝ)+(1+Real.eulerMascheroniConstant)*((m+1:ℕ):ℝ)^2)/2 +
         ∑' j:ℕ,
           let n:ℝ:=(j+1:ℕ)
           n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       ((m:ℝ)/2*log (2*Real.pi) -
         ((m:ℝ)+(1+Real.eulerMascheroniConstant)*(m:ℝ)^2)/2 +
         ∑' j:ℕ,
           let n:ℝ:=(j+1:ℕ)
           n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n)))):=by
   have hadd:=(tendsto_const_nhds (x:=C0)).add hlim_sum
   have hlim_eq: C0+(∑' j:ℕ,
       let n:ℝ:=(j+1:ℕ)
       (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))) =
       ((((m+1:ℕ):ℝ)/2*log (2*Real.pi) -
         (((m+1:ℕ):ℝ)+(1+Real.eulerMascheroniConstant)*((m+1:ℕ):ℝ)^2)/2 +
         ∑' j:ℕ,
           let n:ℝ:=(j+1:ℕ)
           n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       ((m:ℝ)/2*log (2*Real.pi) -
         ((m:ℝ)+(1+Real.eulerMascheroniConstant)*(m:ℝ)^2)/2 +
         ∑' j:ℕ,
           let n:ℝ:=(j+1:ℕ)
           n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))):=by
     rw [← htsum]
     dsimp only [C0]
     ring
   rwa [hlim_eq] at hadd
 have hlim_rhs: Tendsto (fun N: ℕ =>
     C0+∑ j∈range N,
       let n:ℝ:=(j+1:ℕ)
       (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
       (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))) atTop
     (𝓝 (log (m.factorial:ℝ))):=by
   have heuler: Tendsto (fun N: ℕ =>
       (harmonic N:ℝ) - log ((N+m:ℕ):ℝ) - Real.eulerMascheroniConstant) atTop (𝓝 0):=by
     have h1:=Real.tendsto_eulerMascheroniSeq.sub_const Real.eulerMascheroniConstant
     rw [sub_self] at h1
     have hlogdiff: Tendsto (fun N: ℕ =>
         log ((N:ℝ)+1) - log ((N+m:ℕ):ℝ)) atTop (𝓝 0):=by
       have hq: Tendsto (fun N:ℕ=>((N:ℝ)+1)/((N+m:ℕ):ℝ)) atTop (𝓝 1):=by
         have hnum0: Tendsto (fun N:ℕ=>(1:ℝ)/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
         have hnum: Tendsto (fun N:ℕ=>(1:ℝ)+(1:ℝ)/(N:ℝ)) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hnum0
         have hden0: Tendsto (fun N:ℕ=>(m:ℝ)/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
         have hden: Tendsto (fun N:ℕ=>(1:ℝ)+(m:ℝ)/(N:ℝ)) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hden0
         have hdiv:=hnum.div hden one_ne_zero
         rw [div_one] at hdiv
         refine hdiv.congr' ?_
         filter_upwards [Filter.eventually_ge_atTop 1] with N hN
         have hNpos: (N:ℝ)≠0:=by positivity
         simp only [Pi.div_apply]
         push_cast
         field_simp [hNpos]
       have hl:=(Real.continuousAt_log one_ne_zero).tendsto.comp hq
       rw [Real.log_one] at hl
       refine hl.congr' ?_
       filter_upwards [Filter.eventually_ge_atTop 1] with N hN
       simp only [Function.comp_def]
       exact Real.log_div (by positivity) (by positivity)
     have hadd:=h1.add hlogdiff
     rw [add_zero] at hadd
     refine hadd.congr (fun N=>?_)
     simp only [Real.eulerMascheroniSeq]
     ring
   have hmain: Tendsto (fun N: ℕ =>
       log (m.factorial:ℝ) +
         ((N:ℝ)*(log ((N+m+1:ℕ):ℝ) - log ((N+m:ℕ):ℝ)) - 1) +
         ((2*(m:ℝ)+1)/2)*((harmonic N:ℝ) - log ((N+m:ℕ):ℝ) - Real.eulerMascheroniConstant) -
         (log ((N+m).factorial:ℝ) -
           ((N+m:ℝ)+1/2)*log (N+m:ℝ)+(N+m:ℝ) -
           log (2*Real.pi)/2)) atTop (𝓝 (log (m.factorial:ℝ))):=by
     have ht1:=(q9 m).sub_const 1
     rw [sub_self] at ht1
     have ht2:=heuler.const_mul ((2*(m:ℝ)+1)/2)
     rw [mul_zero] at ht2
     have ht3:=q8 m
     have htot:=(((tendsto_const_nhds (x:=log (m.factorial:ℝ))).add ht1).add ht2).sub ht3
     simpa using htot
   refine hmain.congr' ?_
   filter_upwards [Filter.eventually_ge_atTop 1] with N hN
   have hsum_simp: ∑ j∈range N,
       (let n:ℝ:=(j+1:ℕ)
        (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
        (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))) =
       (∑ j∈range N,
         (((j+1:ℕ):ℝ)*(log ((j+1+m+1:ℕ):ℝ) -
           log ((j+1+m:ℕ):ℝ)))) -
         (N:ℝ)+((2*(m:ℝ)+1)/2)*(harmonic N:ℝ):=by
     have hterm_eq: ∀ j∈range N,
         (let n:ℝ:=(j+1:ℕ)
          (n*log (1+((m+1:ℕ):ℝ)/n) - ((m+1:ℕ):ℝ)+((m+1:ℕ):ℝ)^2/(2*n)) -
          (n*log (1+(m:ℝ)/n) - (m:ℝ)+(m:ℝ)^2/(2*n))) =
         (((j+1:ℕ):ℝ)*(log ((j+1+m+1:ℕ):ℝ) -
           log ((j+1+m:ℕ):ℝ))) - 1 +
           ((2*(m:ℝ)+1)/2)*(((j+1:ℕ):ℝ)⁻¹):=by
       intro j _
       dsimp only
       have hn: (0:ℝ) < ((j+1:ℕ):ℝ):=by positivity
       have h1: 1+((m+1:ℕ):ℝ)/((j+1:ℕ):ℝ) =
           ((j+1+m+1:ℕ):ℝ)/((j+1:ℕ):ℝ):=by
         push_cast; field_simp [hn.ne']; ring
       have h2: 1+(m:ℝ)/((j+1:ℕ):ℝ) =
           ((j+1+m:ℕ):ℝ)/((j+1:ℕ):ℝ):=by
         push_cast; field_simp [hn.ne']
       rw [h1,h2,Real.log_div (by positivity) hn.ne',Real.log_div (by positivity) hn.ne']
       push_cast
       field_simp [hn.ne']
       ring
     rw [sum_congr rfl hterm_eq,sum_add_distrib,Finset.sum_sub_distrib,sum_const,Finset.card_range,nsmul_eq_mul,mul_one,← mul_sum]
     have hharm: (harmonic N:ℝ)=∑ j∈range N,(((j+1:ℕ):ℝ)⁻¹):=by simp [harmonic]
     rw [hharm]
   rw [hsum_simp,q7 m N]
   dsimp only [C0]
   push_cast
   ring
 exact tendsto_nhds_unique hconst_add hlim_rhs
lemma q11: logBarnesOnePlus 0=0:=by
 unfold logBarnesOnePlus
 simp
lemma logBarnesOnePlus_one: logBarnesOnePlus 1=0:=by
 have h:=q10 0
 simp [q11] at h
 exact h
lemma logBarnesOnePlus_two: logBarnesOnePlus 2=0:=by
 have h:=q10 1
 norm_num [logBarnesOnePlus_one] at h
 exact h
lemma logBarnesOnePlus_four: logBarnesOnePlus 4=log 12:=by
 have h2:=q10 2
 have h3:=q10 3
 norm_num [logBarnesOnePlus_two] at h2
 norm_num [h2] at h3
 have hlog: log 6+log 2=log 12:=by
   rw [← Real.log_mul (by norm_num) (by norm_num)]
   norm_num
 linarith
end KSWork

namespace KSGamma
open Complex
open Real (rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
lemma q12 {z: ℂ} (hz: 0 < z.re) :
   |z.arg| < Real.pi/2:=by
 have hz0: z≠0:=by intro h; rw [h,Complex.zero_re] at hz; linarith
 have hcos: 0 < Real.cos z.arg:=by
   rw [Complex.cos_arg hz0]
   exact div_pos hz (norm_pos_iff.mpr hz0)
 have hpi: |z.arg|≤ Real.pi:=Complex.abs_arg_le_pi z
 rw [abs_lt]
 constructor
 · by_contra h
   push Not at h
   have h1: Real.pi/2≤ -z.arg:=by linarith
   have h2: -z.arg≤ Real.pi+Real.pi/2:=by linarith [(abs_le.mp hpi).1,pi_pos]
   have hnp: Real.cos (-z.arg)≤ 0:=Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
   rw [Real.cos_neg] at hnp
   linarith
 · by_contra h
   push Not at h
   have hnp: Real.cos z.arg≤ 0:=Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [(abs_le.mp hpi).2,pi_pos])
   linarith
lemma q13 {a b: ℂ} (ha: 0 < a.re) (hb: 0 < b.re) :
   log (a/b)=log a - log b:=by
 have ha0: a≠0:=by intro h0; rw [h0,Complex.zero_re] at ha; linarith
 have hb0: b≠0:=by intro h0; rw [h0,Complex.zero_re] at hb; linarith
 have harg_a: |a.arg| < Real.pi/2:=q12 ha
 have harg_b: |b.arg| < Real.pi/2:=q12 hb
 have him_gt: -Real.pi < (log a - log b).im:=by
   simp only [Complex.sub_im,Complex.log_im]
   linarith [(abs_lt.mp harg_a).1,(abs_lt.mp harg_b).2]
 have him_le: (log a - log b).im≤ Real.pi:=by
   simp only [Complex.sub_im,Complex.log_im]
   linarith [(abs_lt.mp harg_a).2,(abs_lt.mp harg_b).1]
 have hexp: exp (log a - log b)=a/b:=by rw [Complex.exp_sub,Complex.exp_log ha0,Complex.exp_log hb0]
 rw [← hexp,Complex.log_exp him_gt him_le]
lemma q14 {z: ℂ} (hz: ‖z‖≤ 1/2) :
   ‖log (1+z) - z‖≤ ‖z‖^2:=by
 let f:ℝ->ℂ:=fun t=>log (1+(t:ℂ)*z) - (t:ℂ)*z
 have hderiv: ∀ t∈Set.Icc (0:ℝ) 1,
     HasDerivAt f (-(t:ℂ)*z^2/(1+(t:ℂ)*z)) t:=by
   intro t ht
   have hnorm: ‖(t:ℂ)*z‖≤ 1/2:=by
     rw [norm_mul,norm_real,norm_of_nonneg ht.1]
     nlinarith [ht.2,norm_nonneg z]
   have hre: 0 < (1+(t:ℂ)*z).re:=by
     have hle: |((t:ℂ)*z).re|≤ 1/2:=(abs_re_le_norm _).trans hnorm
     simp only [add_re,one_re]
     linarith [(abs_le.mp hle).1]
   have hslit: 1+(t:ℂ)*z∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hre)
   have hne: 1+(t:ℂ)*z≠0:=Complex.slitPlane_ne_zero hslit
   have h1c: HasDerivAt (fun s:ℂ=>(1:ℂ)+s*z) z (t:ℂ):=by simpa using ((hasDerivAt_id (t:ℂ)).mul_const z).const_add (1:ℂ)
   have hlogc: HasDerivAt (fun s:ℂ=>log (1+s*z) - s*z)
       ((1+(t:ℂ)*z)⁻¹*z - z) (t:ℂ):=by
     have hlog1:=(Complex.hasDerivAt_log hslit).comp (t:ℂ) h1c
     have hlin1: HasDerivAt (fun s:ℂ=>s*z) z (t:ℂ):=by simpa using (hasDerivAt_id (t:ℂ)).mul_const z
     exact hlog1.sub hlin1
   have hreal: HasDerivAt f ((1+(t:ℂ)*z)⁻¹*z - z) t:=hlogc.comp_ofReal
   have heq: (1+(t:ℂ)*z)⁻¹*z - z=-(t:ℂ)*z^2/(1+(t:ℂ)*z):=by
     field_simp [hne]
     ring
   rwa [heq] at hreal
 have hbound: ∀ t∈Set.Icc (0:ℝ) 1,
     ‖-(t:ℂ)*z^2/(1+(t:ℂ)*z)‖≤ 2*t*‖z‖^2:=by
   intro t ht
   have hnorm: ‖(t:ℂ)*z‖≤ 1/2:=by
     rw [norm_mul,norm_real,norm_of_nonneg ht.1]
     nlinarith [ht.2,norm_nonneg z]
   have hden: 1/2≤ ‖1+(t:ℂ)*z‖:=by
     have h1:=norm_sub_norm_le (1:ℂ) (-(t:ℂ)*z)
     have h2: (1:ℂ) - (-(t:ℂ)*z)=1+(t:ℂ)*z:=by ring
     have h3: ‖-(t:ℂ)*z‖=‖(t:ℂ)*z‖:=by rw [show -(t:ℂ)*z=-((t:ℂ)*z) by ring,norm_neg]
     rw [norm_one,h2,h3] at h1
     linarith
   rw [norm_div,norm_mul,norm_neg,norm_real,norm_of_nonneg ht.1,norm_pow]
   rw [div_le_iff₀ (by linarith)]
   have hnn: 0≤ t*‖z‖^2:=mul_nonneg ht.1 (sq_nonneg _)
   nlinarith [hden,hnn]
 have hcont: ContinuousOn (fun t:ℝ=>-(t:ℂ)*z^2/(1+(t:ℂ)*z)) (Set.Icc 0 1):=by
   intro t ht
   have hnorm: ‖(t:ℂ)*z‖≤ 1/2:=by
     rw [norm_mul,norm_real,norm_of_nonneg ht.1]
     nlinarith [ht.2,norm_nonneg z]
   have hne: 1+(t:ℂ)*z≠0:=by
     intro h0
     have h1:=norm_sub_norm_le (1:ℂ) (-(t:ℂ)*z)
     have h2: (1:ℂ) - (-(t:ℂ)*z)=1+(t:ℂ)*z:=by ring
     have h3: ‖-(t:ℂ)*z‖=‖(t:ℂ)*z‖:=by rw [show -(t:ℂ)*z=-((t:ℂ)*z) by ring,norm_neg]
     rw [norm_one,h2,h3,h0,norm_zero] at h1
     linarith
   fun_prop (disch:=exact hne)
 have hftc: ∫ t in (0:ℝ)..1,-(t:ℂ)*z^2/(1+(t:ℂ)*z)=f 1 - f 0 :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun t ht=>hderiv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
     (hcont.intervalIntegrable_of_Icc zero_le_one)
 have hf0: f 0=0:=by simp [f]
 have hf1: f 1=log (1+z) - z:=by simp [f]
 rw [hf1,hf0,sub_zero] at hftc
 rw [← hftc]
 have hint_rhs: IntervalIntegrable (fun t:ℝ=>2*t*‖z‖^2) volume 0 1:=(Continuous.intervalIntegrable (by continuity) 0 1)
 have hle:=intervalIntegral.norm_integral_le_of_norm_le zero_le_one
   (Eventually.of_forall fun t ht=>hbound t ⟨ht.1.le,ht.2⟩) hint_rhs
 have heval: ∫ t in (0:ℝ)..1,2*t*‖z‖^2=‖z‖^2:=by
   have: (fun t:ℝ=>2*t*‖z‖^2)=fun t=>(2*‖z‖^2)*t:=by ext t; ring
   rw [this,intervalIntegral.integral_const_mul,integral_id]
   ring
 exact hle.trans_eq heval
noncomputable def q15 (z w:ℂ) (n:ℕ):ℂ:=w*log (1+1/(z+(n:ℂ))) - log (1+w/(z+(n:ℂ)))
lemma q16 {z w: ℂ} (hz: 0 < z.re) (hzw: 0 < (z+w).re) (n:ℕ) :
   q15 z w n =
     w*(log (z+(n:ℂ)+1) - log (z+(n:ℂ))) -
       (log (z+w+(n:ℂ)) - log (z+(n:ℂ))):=by
 unfold q15
 have hzn: 0 < (z+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re]; linarith [cast_nonneg (α:=ℝ) n]
 have hzn1: 0 < (z+(n:ℂ)+1).re:=by simp only [add_re,Complex.natCast_re,one_re]; linarith [cast_nonneg (α:=ℝ) n]
 have hzwn: 0 < (z+w+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re] at hzw ⊢; linarith [cast_nonneg (α:=ℝ) n]
 have hzn0: z+(n:ℂ)≠0:=by intro h; rw [h,Complex.zero_re] at hzn; linarith
 have h1: 1+1/(z+(n:ℂ))=(z+(n:ℂ)+1)/(z+(n:ℂ)):=by field_simp [hzn0]
 have h2: 1+w/(z+(n:ℂ))=(z+w+(n:ℂ))/(z+(n:ℂ)):=by field_simp [hzn0]; ring
 rw [h1,h2,q13 hzn1 hzn,q13 hzwn hzn]
lemma q17 {z w: ℂ} {n: ℕ}
   (h1: ‖1/(z+(n:ℂ))‖≤ 1/2) (h2: ‖w/(z+(n:ℂ))‖≤ 1/2) :
   ‖q15 z w n‖≤ (‖w‖+‖w‖^2) / ‖z+(n:ℂ)‖^2:=by
 have heq: q15 z w n =
     w*(log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ))) -
       (log (1+w/(z+(n:ℂ))) - w/(z+(n:ℂ))):=by
   unfold q15
   ring
 rw [heq]
 calc ‖w*(log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ))) -
         (log (1+w/(z+(n:ℂ))) - w/(z+(n:ℂ)))‖
    ≤ ‖w*(log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ)))‖+‖log (1+w/(z+(n:ℂ))) - w/(z+(n:ℂ))‖:=norm_sub_le _ _
   _ = ‖w‖*‖log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ))‖+‖log (1+w/(z+(n:ℂ))) - w/(z+(n:ℂ))‖:=by rw [norm_mul]
   _ ≤ ‖w‖*‖1/(z+(n:ℂ))‖^2+‖w/(z+(n:ℂ))‖^2 :=
         add_le_add (mul_le_mul_of_nonneg_left (q14 h1) (norm_nonneg w))
           (q14 h2)
   _ = (‖w‖+‖w‖^2) / ‖z+(n:ℂ)‖^2:=by
         rw [norm_div,norm_one,norm_div]
         ring
lemma q18 {z w: ℂ} (hz: 0 < z.re) :
   Summable (q15 z w):=by
 obtain ⟨N,hN⟩:=exists_nat_gt (2*(1+‖w‖))
 have hsum_inv_sq: Summable (fun n:ℕ=>(‖w‖+‖w‖^2)*((n:ℝ)^2)⁻¹):=(Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)).mul_left (‖w‖+‖w‖^2)
 refine Summable.of_norm_bounded_eventually_nat (g:=fun n:ℕ=>(‖w‖+‖w‖^2)*((n:ℝ)^2)⁻¹)
   hsum_inv_sq ?_
 filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
 have hnN: (N:ℝ)≤ n:=by exact_mod_cast le_trans (le_max_left _ _) hn
 have hn1: (1:ℝ)≤ n:=by exact_mod_cast le_trans (le_max_right _ _) hn
 have hzn_ge: (n:ℝ)≤ ‖z+(n:ℂ)‖:=by
   have hre: (n:ℝ)≤ (z+(n:ℂ)).re:=by simp; linarith
   exact hre.trans (Complex.re_le_norm _)
 have hzn_pos: 0 < ‖z+(n:ℂ)‖:=by linarith
 have h1: ‖1/(z+(n:ℂ))‖≤ 1/2:=by
   rw [norm_div,norm_one,div_le_iff₀ hzn_pos]
   linarith [norm_nonneg w]
 have h2: ‖w/(z+(n:ℂ))‖≤ 1/2:=by
   rw [norm_div,div_le_iff₀ hzn_pos]
   linarith [norm_nonneg w]
 calc ‖q15 z w n‖
    ≤ (‖w‖+‖w‖^2) / ‖z+(n:ℂ)‖^2:=q17 h1 h2
   _ ≤ (‖w‖+‖w‖^2)/(n:ℝ)^2:=by gcongr
   _ = (‖w‖+‖w‖^2)*((n:ℝ)^2)⁻¹:=by rw [div_eq_mul_inv]
lemma q19 {z w: ℂ} (hz: 0 < z.re) (hzw: 0 < (z+w).re) (n:ℕ) :
   HasDerivAt (fun z':ℂ=>q15 z' w n)
     (w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))) z:=by
 have hzn: 0 < (z+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re]; linarith [cast_nonneg (α:=ℝ) n]
 have hzn1: 0 < (z+(n:ℂ)+1).re:=by simp only [add_re,Complex.natCast_re,one_re]; linarith [cast_nonneg (α:=ℝ) n]
 have hzwn: 0 < (z+w+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re] at hzw ⊢; linarith [cast_nonneg (α:=ℝ) n]
 have hzn0: z+(n:ℂ)≠0:=by intro h; rw [h,Complex.zero_re] at hzn; linarith
 have hzn10: z+(n:ℂ)+1≠0:=by intro h; rw [h,Complex.zero_re] at hzn1; linarith
 have hzwn0: z+w+(n:ℂ)≠0:=by intro h; rw [h,Complex.zero_re] at hzwn; linarith
 have hOpen: IsOpen {z': ℂ | 0 < z'.re∧0 < (z'+w).re} :=
   (isOpen_lt continuous_const continuous_re).inter
     (isOpen_lt continuous_const (continuous_re.comp (continuous_id.add continuous_const)))
 have hev: (fun z':ℂ=>q15 z' w n) =ᶠ[𝓝 z]
     fun z': ℂ =>
       w*(log (z'+(n:ℂ)+1) - log (z'+(n:ℂ))) -
         (log (z'+w+(n:ℂ)) - log (z'+(n:ℂ))):=by
   filter_upwards [hOpen.mem_nhds ⟨hz,hzw⟩] with z' hz'
   exact q16 hz'.1 hz'.2 n
 refine HasDerivAt.congr_of_eventuallyEq ?_ hev
 have hd1: HasDerivAt (fun z':ℂ=>log (z'+(n:ℂ)+1))
     ((z+(n:ℂ)+1)⁻¹) z:=by
   have h:=(Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hzn1))).comp z
     (((hasDerivAt_id z).add_const (n:ℂ)).add_const 1)
   rw [mul_one] at h
   exact h
 have hd2: HasDerivAt (fun z':ℂ=>log (z'+(n:ℂ)))
     ((z+(n:ℂ))⁻¹) z:=by
   have h:=(Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hzn))).comp z
     ((hasDerivAt_id z).add_const (n:ℂ))
   rw [mul_one] at h
   exact h
 have hd3: HasDerivAt (fun z':ℂ=>log (z'+w+(n:ℂ)))
     ((z+w+(n:ℂ))⁻¹) z:=by
   have h:=(Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hzwn))).comp z
     (((hasDerivAt_id z).add_const w).add_const (n:ℂ))
   rw [mul_one] at h
   exact h
 have hcomb:=((hd1.sub hd2).const_mul w).sub (hd3.sub hd2)
 have halg: w*((z+(n:ℂ)+1)⁻¹ - (z+(n:ℂ))⁻¹) -
     ((z+w+(n:ℂ))⁻¹ - (z+(n:ℂ))⁻¹) =
     w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ))):=by
   field_simp [hzn0,hzn10,hzwn0]
   ring
 rwa [halg] at hcomb
lemma q20 {z w: ℂ} (hz: 0 < z.re) (hzw: 0 < (z+w).re) (n:ℕ) :
   HasDerivAt (fun w':ℂ=>q15 z w' n)
     (log (1+1/(z+(n:ℂ))) - 1/(z+w+(n:ℂ))) w:=by
 have hzn: 0 < (z+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re]; linarith [cast_nonneg (α:=ℝ) n]
 have hzwn: 0 < (z+w+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re] at hzw ⊢; linarith [cast_nonneg (α:=ℝ) n]
 have hOpen: IsOpen {w': ℂ | 0 < (z+w').re}:=isOpen_lt continuous_const (continuous_re.comp (continuous_const.add continuous_id))
 have hev: (fun w':ℂ=>q15 z w' n) =ᶠ[𝓝 w]
     fun w': ℂ =>
       w'*log (1+1/(z+(n:ℂ))) -
         (log (z+w'+(n:ℂ)) - log (z+(n:ℂ))):=by
   filter_upwards [hOpen.mem_nhds hzw] with w' hw'
   unfold q15
   have hzn0: z+(n:ℂ)≠0:=by intro h; rw [h,Complex.zero_re] at hzn; linarith
   have hzwn': 0 < (z+w'+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re] at hw' ⊢; linarith [cast_nonneg (α:=ℝ) n]
   have h2: 1+w' / (z+(n:ℂ))=(z+w'+(n:ℂ))/(z+(n:ℂ)):=by field_simp [hzn0]; ring
   rw [h2,q13 hzwn' hzn]
 refine HasDerivAt.congr_of_eventuallyEq ?_ hev
 have hd1: HasDerivAt (fun w':ℂ=>w'*log (1+1/(z+(n:ℂ))))
     (log (1+1/(z+(n:ℂ)))) w:=by
   have h:=(hasDerivAt_id w).mul_const (log (1+1/(z+(n:ℂ))))
   rw [one_mul] at h
   exact h
 have hd2: HasDerivAt (fun w':ℂ=>log (z+w'+(n:ℂ)) - log (z+(n:ℂ)))
     ((z+w+(n:ℂ))⁻¹) w:=by
   have h:=(Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hzwn))).comp w
     (((hasDerivAt_id w).const_add z).add_const (n:ℂ))
   rw [mul_one] at h
   exact h.sub_const (log (z+(n:ℂ)))
 have hsub:=hd1.sub hd2
 rw [← one_div] at hsub
 exact hsub
lemma q21 {z w: ℂ} (hz: 0 < z.re) (hzw: 0 < (z+w).re) :
   HasDerivAt (fun z':ℂ=>∑' n:ℕ,q15 z' w n)
     (∑' n:ℕ,w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))) z:=by
 set r:ℝ:=min z.re (z+w).re/2 with hr_def
 have hr: 0 < r:=by
   rw [hr_def]
   have: 0 < min z.re (z+w).re:=lt_min hz hzw
   linarith
 let U: Set ℂ:=Metric.ball z r
 have hU_open: IsOpen U:=Metric.isOpen_ball
 have hU_conn: IsPreconnected U:=(convex_ball z r).isPreconnected
 have hz_mem: z∈U:=Metric.mem_ball_self hr
 have hU_re: ∀ z'∈U,r≤ z'.re∧r≤ (z'+w).re:=by
   intro z' hz'
   have hdist: ‖z' - z‖ < r:=by simpa [U,Metric.mem_ball,dist_eq_norm] using hz'
   have hre1: |z'.re - z.re| < r:=(abs_re_le_norm (z' - z)).trans_lt hdist
   have hmin1: 2*r≤ z.re:=by rw [hr_def]; linarith [min_le_left z.re (z+w).re]
   have hmin2: 2*r≤ (z+w).re:=by rw [hr_def]; linarith [min_le_right z.re (z+w).re]
   constructor
   · linarith [(abs_lt.mp hre1).1]
   · simp only [add_re] at hmin2 ⊢
     linarith [(abs_lt.mp hre1).1]
 set c:ℝ:=min r 1 with hc_def
 have hc_pos: 0 < c:=lt_min hr zero_lt_one
 have hc_le_r: c≤ r:=min_le_left _ _
 have hc_le_1: c≤ 1:=min_le_right _ _
 let u:ℕ->ℝ:=fun n=>‖w*(1 - w)‖ / (r*c^2*((n+1:ℕ):ℝ)^2)
 have hu_sum: Summable u:=by
   have h:=(Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)).comp_injective Nat.succ_injective
   exact (h.mul_left (‖w*(1 - w)‖ / (r*c^2))).congr fun n=>by simp only [u,Function.comp_def,div_eq_mul_inv,mul_inv,mul_assoc]
 exact hasDerivAt_tsum_of_isPreconnected hu_sum hU_open hU_conn
   (fun n z' hz'=>q19 (lt_of_lt_of_le hr (hU_re z' hz').1)
     (lt_of_lt_of_le hr (hU_re z' hz').2) n)
   (fun n z' hz'=>by
     dsimp [u]
     have h1: c*((n+1:ℕ):ℝ)≤ ‖z'+(n:ℂ)‖:=by
       have hre: c*((n+1:ℕ):ℝ)≤ (z'+(n:ℂ)).re:=by
         simp only [add_re,Complex.natCast_re]
         push_cast
         nlinarith [(hU_re z' hz').1,cast_nonneg (α:=ℝ) n]
       exact hre.trans (Complex.re_le_norm _)
     have h2: c*((n+1:ℕ):ℝ)≤ ‖z'+(n:ℂ)+1‖:=by
       have hre: c*((n+1:ℕ):ℝ)≤ (z'+(n:ℂ)+1).re:=by
         simp only [add_re,Complex.natCast_re,one_re]
         push_cast
         nlinarith [(hU_re z' hz').1,cast_nonneg (α:=ℝ) n]
       exact hre.trans (Complex.re_le_norm _)
     have h3: r≤ ‖z'+w+(n:ℂ)‖:=by
       have hre: r≤ (z'+w+(n:ℂ)).re:=by
         have hzw':=(hU_re z' hz').2
         simp only [add_re,Complex.natCast_re] at hzw' ⊢
         linarith [cast_nonneg (α:=ℝ) n]
       exact hre.trans (Complex.re_le_norm _)
     have hden: r*c^2*((n+1:ℕ):ℝ)^2 ≤
         ‖z'+(n:ℂ)‖*‖z'+(n:ℂ)+1‖*‖z'+w+(n:ℂ)‖:=by
       have h12: c^2*((n+1:ℕ):ℝ)^2≤ ‖z'+(n:ℂ)‖*‖z'+(n:ℂ)+1‖:=by
         calc c^2*((n+1:ℕ):ℝ)^2
            =(c*((n+1:ℕ):ℝ))*(c*((n+1:ℕ):ℝ)):=by ring
           _ ≤ ‖z'+(n:ℂ)‖*‖z'+(n:ℂ)+1‖:=mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
       calc r*c^2*((n+1:ℕ):ℝ)^2
          =(c^2*((n+1:ℕ):ℝ)^2)*r:=by ring
         _ ≤ (‖z'+(n:ℂ)‖*‖z'+(n:ℂ)+1‖)*‖z'+w+(n:ℂ)‖:=mul_le_mul h12 h3 hr.le (by positivity)
     rw [norm_div,norm_mul ((z'+(n:ℂ))*(z'+(n:ℂ)+1)),norm_mul (z'+(n:ℂ))]
     exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden)
   hz_mem (q18 hz) hz_mem
lemma q22 {z w: ℂ} (hz: 0 < z.re) (hzw: 0 < (z+w).re) :
   HasDerivAt (fun w':ℂ=>∑' n:ℕ,q15 z w' n)
     (∑' n:ℕ,(log (1+1/(z+(n:ℂ))) - 1/(z+w+(n:ℂ)))) w:=by
 set r:ℝ:=(z+w).re/2 with hr_def
 have hr: 0 < r:=by rw [hr_def]; linarith
 let U: Set ℂ:=Metric.ball w r
 have hU_open: IsOpen U:=Metric.isOpen_ball
 have hU_conn: IsPreconnected U:=(convex_ball w r).isPreconnected
 have hw_mem: w∈U:=Metric.mem_ball_self hr
 have hU_re: ∀ w'∈U,r≤ (z+w').re∧‖w'‖≤ ‖w‖+r:=by
   intro w' hw'
   have hdist: ‖w' - w‖ < r:=by simpa [U,Metric.mem_ball,dist_eq_norm] using hw'
   have hre1: |w'.re - w.re| < r:=(abs_re_le_norm (w' - w)).trans_lt hdist
   constructor
   · simp only [add_re] at hr_def ⊢
     linarith [(abs_lt.mp hre1).1]
   · have:=norm_sub_le (w' - w) (-w)
     simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at this
     linarith
 let c:ℝ:=min r (min z.re 1)
 have hc_pos: 0 < c:=lt_min hr (lt_min hz zero_lt_one)
 let M:ℝ:=(1+‖w‖+r)/c^2+‖log (1+1/z)‖+‖log (1+1/(z+1))‖+2/r
 let u:ℕ->ℝ:=fun n=>if n < 2 then M else (1+‖w‖+r)/(n:ℝ)^2
 have hu_sum: Summable u:=by
   have htail: Summable (fun n:ℕ=>(1+‖w‖+r)*((n:ℝ)^2)⁻¹):=(Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)).mul_left (1+‖w‖+r)
   refine Summable.of_norm_bounded_eventually_nat
     (g:=fun n:ℕ=>(1+‖w‖+r)*((n:ℝ)^2)⁻¹) htail ?_
   filter_upwards [Filter.eventually_ge_atTop 2] with n hn
   have hnot: ¬ n < 2:=by omega
   simp only [u,if_neg hnot,div_eq_mul_inv]
   rw [norm_of_nonneg (by positivity)]
 exact hasDerivAt_tsum_of_isPreconnected hu_sum hU_open hU_conn
   (fun n w' hw'=>q20 hz (lt_of_lt_of_le hr (hU_re w' hw').1) n)
   (fun n w' hw'=>by
     dsimp [u]
     by_cases hn2: n < 2
     · rw [if_pos hn2]
       have hzw'_ge: r≤ ‖z+w'+(n:ℂ)‖:=by
         have hre: r≤ (z+w'+(n:ℂ)).re:=by
           have hzw':=(hU_re w' hw').1
           simp only [add_re,Complex.natCast_re] at hzw' ⊢
           linarith [cast_nonneg (α:=ℝ) n]
         exact hre.trans (Complex.re_le_norm _)
       have hinv: ‖1/(z+w'+(n:ℂ))‖≤ 1/r:=by
         rw [norm_div,norm_one]
         exact one_div_le_one_div_of_le hr hzw'_ge
       have hlog: ‖log (1+1/(z+(n:ℂ)))‖ ≤
           ‖log (1+1/z)‖+‖log (1+1/(z+1))‖:=by
         interval_cases n
         · simp
         · simp
       have h1: 0≤ (1+‖w‖+r)/c^2:=by positivity
       have h2: 0≤ 1/r:=by positivity
       have hM_ge: (‖log (1+1/z)‖+‖log (1+1/(z+1))‖)+1/r≤ M:=by
         dsimp [M]
         have h2r: 1/r≤ 2/r:=by gcongr; norm_num
         linarith
       calc ‖log (1+1/(z+(n:ℂ))) - 1/(z+w'+(n:ℂ))‖
          ≤ ‖log (1+1/(z+(n:ℂ)))‖+‖1/(z+w'+(n:ℂ))‖:=norm_sub_le _ _
         _ ≤ (‖log (1+1/z)‖+‖log (1+1/(z+1))‖)+1/r:=add_le_add hlog hinv
         _ ≤ M:=hM_ge
     · rw [if_neg hn2]
       have hn_ge2: (2:ℝ)≤ (n:ℝ):=by exact_mod_cast (show 2≤ n by omega)
       have hzn_ge: (n:ℝ)≤ ‖z+(n:ℂ)‖:=by
         have hre: (n:ℝ)≤ (z+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re]; linarith
         exact hre.trans (Complex.re_le_norm _)
       have hzw'_ge: (n:ℝ)≤ ‖z+w'+(n:ℂ)‖:=by
         have hre: (n:ℝ)≤ (z+w'+(n:ℂ)).re:=by
           have:=(hU_re w' hw').1
           simp only [add_re,Complex.natCast_re] at this ⊢
           linarith
         exact hre.trans (Complex.re_le_norm _)
       have hzn0: z+(n:ℂ)≠0:=by intro h; rw [h,norm_zero] at hzn_ge; linarith
       have hzw'0: z+w'+(n:ℂ)≠0:=by intro h; rw [h,norm_zero] at hzw'_ge; linarith
       have h1: ‖1/(z+(n:ℂ))‖≤ 1/2:=by
         rw [norm_div,norm_one,div_le_iff₀ (by linarith)]
         linarith
       have hsplit: log (1+1/(z+(n:ℂ))) - 1/(z+w'+(n:ℂ)) =
           (log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ)))+w' / ((z+(n:ℂ))*(z+w'+(n:ℂ))):=by
         field_simp [hzn0,hzw'0]
         ring
       rw [hsplit]
       calc ‖(log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ))) +
               w' / ((z+(n:ℂ))*(z+w'+(n:ℂ)))‖
          ≤ ‖log (1+1/(z+(n:ℂ))) - 1/(z+(n:ℂ))‖+‖w' / ((z+(n:ℂ))*(z+w'+(n:ℂ)))‖:=norm_add_le _ _
         _ ≤ ‖1/(z+(n:ℂ))‖^2+‖w'‖ / (‖z+(n:ℂ)‖*‖z+w'+(n:ℂ)‖):=by
               rw [norm_div,norm_mul]
               exact add_le_add (q14 h1) le_rfl
         _ ≤ 1/(n:ℝ)^2+(‖w‖+r)/(n:ℝ)^2:=by
               rw [norm_div,norm_one,one_div_pow]
               have hsq1: (1:ℝ) / ‖z+(n:ℂ)‖^2≤ 1/(n:ℝ)^2:=by gcongr
               have hsq2: ‖w'‖ / (‖z+(n:ℂ)‖*‖z+w'+(n:ℂ)‖)≤ (‖w‖+r)/(n:ℝ)^2:=by
                 have hmul: (n:ℝ)^2≤ ‖z+(n:ℂ)‖*‖z+w'+(n:ℂ)‖:=by nlinarith
                 have hw'le:=(hU_re w' hw').2
                 exact div_le_div₀ (by positivity) hw'le (by positivity) hmul
               exact add_le_add hsq1 hsq2
         _ = (1+‖w‖+r)/(n:ℝ)^2:=by ring)
   hw_mem (q18 hz) hw_mem
lemma q23 {x y: ℝ} (hx: 0 < x) (hy: 0 < y) :
   Gamma ((x:ℂ)+(y:ℂ))/Gamma (x:ℂ) =
     exp ((y:ℂ)*log (x:ℂ)+∑' n:ℕ,q15 (x:ℂ) (y:ℂ) n):=by
 have hxy: 0 < x+y:=by linarith
 have hsum: Summable (q15 (x:ℂ) (y:ℂ)):=q18 (by simpa using hx)
 have hreal_term: ∀ n:ℕ,q15 (x:ℂ) (y:ℂ) n =
     ((y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ))):ℝ):ℂ):=by
   intro n
   rw [q16 (by simpa using hx) (by simp; linarith) n]
   have h1: (x:ℂ)+(n:ℂ)+1=((x+(n:ℝ)+1:ℝ):ℂ):=by push_cast; rfl
   have h2: (x:ℂ)+(n:ℂ)=((x+(n:ℝ):ℝ):ℂ):=by push_cast; rfl
   have h3: (x:ℂ)+(y:ℂ)+(n:ℂ)=((x+y+(n:ℝ):ℝ):ℂ):=by push_cast; rfl
   rw [h1,h2,h3,← Complex.ofReal_log (by positivity),← Complex.ofReal_log (by positivity),← Complex.ofReal_log (by positivity)]
   push_cast
   rfl
 have hsum_real: Summable (fun n: ℕ =>
     y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ)))):=by
   have h1: Summable (fun n:ℕ=>((y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ))):ℝ):ℂ)) :=
     hsum.congr hreal_term
   exact Complex.summable_ofReal.mp h1
 have hlim_sum:=hsum_real.hasSum.tendsto_sum_nat
 have hlim_lhs: Tendsto (fun N: ℕ =>
     y*Real.log x+∑ n∈range N,
       (y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
         (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ))))) atTop
     (𝓝 (y*Real.log x+∑' n:ℕ,
       (y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
         (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ)))))) :=
   (tendsto_const_nhds (x:=y*Real.log x)).add hlim_sum
 have htelescope: ∀ N:ℕ,
     y*Real.log x+∑ n∈range N,y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) =
     y*Real.log (x+(N:ℝ)):=by
   intro N
   induction N with
   | zero=>simp
   | succ N ih =>
     rw [sum_range_succ,← add_assoc,ih]
     push_cast
     ring
 have hlim_rhs: Tendsto (fun N: ℕ =>
     y*Real.log x+∑ n∈range N,
       (y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
         (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ))))) atTop
     (𝓝 (Real.log (Real.Gamma (x+y)) - Real.log (Real.Gamma x))):=by
   have hbm1: Tendsto (fun N:ℕ=>Real.BohrMollerup.logGammaSeq (x+y) (N - 1)) atTop
       (𝓝 (Real.log (Real.Gamma (x+y)))) :=
     (Real.BohrMollerup.tendsto_log_gamma hxy).comp (tendsto_sub_atTop_nat 1)
   have hbm2: Tendsto (fun N:ℕ=>Real.BohrMollerup.logGammaSeq x (N - 1)) atTop
       (𝓝 (Real.log (Real.Gamma x))) :=
     (Real.BohrMollerup.tendsto_log_gamma hx).comp (tendsto_sub_atTop_nat 1)
   have hlog_ratio: Tendsto (fun N: ℕ =>
       y*(Real.log (x+(N:ℝ)) - Real.log ((N - 1:ℕ):ℝ))) atTop (𝓝 0):=by
     have hq: Tendsto (fun N:ℕ=>(x+(N:ℝ))/((N - 1:ℕ):ℝ)) atTop (𝓝 1):=by
       have hnum0: Tendsto (fun N:ℕ=>x/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
       have hnum: Tendsto (fun N:ℕ=>x/(N:ℝ)+1) atTop (𝓝 1):=by simpa using hnum0.add (tendsto_const_nhds (x:=(1:ℝ)))
       have hden0: Tendsto (fun N:ℕ=>(1:ℝ)/(N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
       have hden: Tendsto (fun N:ℕ=>(1:ℝ) - (1:ℝ)/(N:ℝ)) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hden0
       have hd:=hnum.div hden one_ne_zero
       rw [div_one] at hd
       refine hd.congr' ?_
       filter_upwards [Filter.eventually_ge_atTop 2] with N hN
       have hN1: ((N - 1:ℕ):ℝ)=(N:ℝ) - 1:=by rw [Nat.cast_sub (by omega: 1≤ N),cast_one]
       have hNpos: (N:ℝ)≠0:=by positivity
       have hN1pos: (N:ℝ) - 1≠0:=by
         have: (2:ℝ)≤ N:=by exact_mod_cast hN
         linarith
       simp only [Pi.div_apply,hN1]
       field_simp [hNpos,hN1pos]
     have hl:=(Real.continuousAt_log one_ne_zero).tendsto.comp hq
     rw [Real.log_one] at hl
     have hmul:=hl.const_mul y
     rw [mul_zero] at hmul
     refine hmul.congr' ?_
     filter_upwards [Filter.eventually_ge_atTop 2] with N hN
     have hN1pos: (0:ℝ) < ((N - 1:ℕ):ℝ):=by
       have: 1≤ N - 1:=by omega
       positivity
     simp only [Function.comp_def]
     rw [Real.log_div (by positivity) hN1pos.ne']
   have hcomb:=(hbm1.sub hbm2).add hlog_ratio
   rw [add_zero] at hcomb
   refine hcomb.congr' ?_
   filter_upwards [Filter.eventually_ge_atTop 2] with N hN
   have hN1: N - 1+1=N:=by omega
   rw [Finset.sum_sub_distrib,← add_sub_assoc,htelescope N]
   simp only [Real.BohrMollerup.logGammaSeq,hN1]
   rw [Finset.sum_sub_distrib]
   ring
 have hval: y*Real.log x+∑' n:ℕ,
     (y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ)))) =
     Real.log (Real.Gamma (x+y)) - Real.log (Real.Gamma x) :=
   tendsto_nhds_unique hlim_lhs hlim_rhs
 have hexp_real: Real.exp (y*Real.log x+∑' n:ℕ,
     (y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ))))) =
     Real.Gamma (x+y)/Real.Gamma x:=by
   rw [hval,Real.exp_sub,Real.exp_log (Real.Gamma_pos_of_pos hxy),Real.exp_log (Real.Gamma_pos_of_pos hx)]
 have htsum_eq: ∑' n:ℕ,q15 (x:ℂ) (y:ℂ) n =
     ((∑' n:ℕ,(y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ)))):ℝ):ℂ):=by
   rw [Complex.ofReal_tsum]
   congr 1
   ext n
   exact hreal_term n
 have hrhs_cast: (y:ℂ)*log (x:ℂ)+∑' n:ℕ,q15 (x:ℂ) (y:ℂ) n =
     ((y*Real.log x+∑' n:ℕ,(y*(Real.log (x+(n:ℝ)+1) - Real.log (x+(n:ℝ))) -
       (Real.log (x+y+(n:ℝ)) - Real.log (x+(n:ℝ)))):ℝ):ℂ):=by
   rw [htsum_eq,← Complex.ofReal_log hx.le]
   push_cast
   rfl
 rw [hrhs_cast,← Complex.ofReal_exp,hexp_real,← ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.ofReal_div]
lemma q24 {z w: ℂ} (hz: 0 < z.re) (hzw: 0 < (z+w).re) :
   Gamma (z+w)/Gamma z =
     exp (w*log z+∑' n:ℕ,q15 z w n):=by
 have hstep1: ∀ y:ℝ,0 < y->∀ z':ℂ,0 < z'.re ->
     Gamma (z'+(y:ℂ))/Gamma z' =
       exp ((y:ℂ)*log z'+∑' n:ℕ,q15 z' (y:ℂ) n):=by
   intro y hy
   let U: Set ℂ:={z': ℂ | 0 < z'.re}
   have hU_open: IsOpen U:=isOpen_lt continuous_const continuous_re
   have hU_conn: IsPreconnected U:=by
     have hconv: Convex ℝ U:=by
       intro a ha b hb t s ht hs hts
       change 0 < (t • a+s • b).re
       have ha': 0 < a.re:=ha
       have hb': 0 < b.re:=hb
       simp only [add_re,Complex.real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
       by_cases ht0: t=0
       · subst ht0; simp at hts; rw [hts]; linarith
       · have htpos: 0 < t:=lt_of_le_of_ne ht (Ne.symm ht0)
         nlinarith
     exact hconv.isPreconnected
   let f:ℂ->ℂ:=fun z'=>Gamma (z'+(y:ℂ))/Gamma z'
   let g:ℂ->ℂ:=fun z'=>exp ((y:ℂ)*log z'+∑' n:ℕ,q15 z' (y:ℂ) n)
   have hf_diff: DifferentiableOn ℂ f U:=by
     intro z' hz'
     have hz'p: 0 < z'.re:=hz'
     have hz'y: 0 < (z'+(y:ℂ)).re:=by simp only [add_re,ofReal_re]; linarith
     have h1: DifferentiableAt ℂ (fun u:ℂ=>Gamma (u+(y:ℂ))) z' :=
       (differentiableAt_Gamma _ fun m hm=>by
         have:=congr_arg Complex.re hm
         simp only [add_re,ofReal_re,Complex.neg_re,Complex.natCast_re] at this
         linarith [cast_nonneg (α:=ℝ) m]).comp
         z' ((differentiableAt_id).add (differentiableAt_const _))
     have h2: DifferentiableAt ℂ Gamma z' :=
       differentiableAt_Gamma _ fun m hm=>by
         have:=congr_arg Complex.re hm
         simp only [Complex.neg_re,Complex.natCast_re] at this
         linarith [cast_nonneg (α:=ℝ) m]
     exact (h1.div h2 (Gamma_ne_zero_of_re_pos hz'p)).differentiableWithinAt
   have hg_diff: DifferentiableOn ℂ g U:=by
     intro z' hz'
     have hz'p: 0 < z'.re:=hz'
     have hz'y: 0 < (z'+(y:ℂ)).re:=by simp only [add_re,ofReal_re]; linarith
     have h1: DifferentiableAt ℂ (fun u:ℂ=>(y:ℂ)*log u) z':=(Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hz'p))).differentiableAt.const_mul _
     have h2: DifferentiableAt ℂ (fun u:ℂ=>∑' n:ℕ,q15 u (y:ℂ) n) z':=(q21 hz'p hz'y).differentiableAt
     exact (h1.add h2).cexp.differentiableWithinAt
   have hfreq: ∃ᶠ z' in 𝓝[≠] (1:ℂ),f z'=g z':=by
     rw [Filter.frequently_iff]
     intro s hs
     rw [mem_nhdsWithin] at hs
     obtain ⟨t,ht_open,ht1,hts⟩:=hs
     obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp ht_open 1 ht1
     refine ⟨((1+ε / 2:ℝ):ℂ),hts ⟨hball ?_,?_⟩,?_⟩
     · simp only [Metric.mem_ball,dist_eq_norm]
       have: ((1+ε / 2:ℝ):ℂ) - 1=((ε / 2:ℝ):ℂ):=by push_cast; ring
       rw [this,norm_real,norm_of_nonneg (by linarith)]
       linarith
     · simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
       intro h
       have:=congr_arg Complex.re h
       simp at this
       linarith
     · exact q23 (by linarith) hy
   have heq:=(hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
     (hg_diff.analyticOnNhd hU_open) hU_conn (by simp [U]) hfreq
   intro z' hz'
   exact heq hz'
 let V: Set ℂ:={w': ℂ | 0 < (z+w').re}
 have hV_open: IsOpen V:=isOpen_lt continuous_const (continuous_re.comp (continuous_const.add continuous_id))
 have hV_conn: IsPreconnected V:=by
   have hconv: Convex ℝ V:=by
     intro a ha b hb t s ht hs hts
     change 0 < (z+(t • a+s • b)).re
     have ha': 0 < (z+a).re:=ha
     have hb': 0 < (z+b).re:=hb
     have hz_eq: z=t • z+s • z:=by rw [← add_smul,hts,one_smul]
     have: z+(t • a+s • b)=t • (z+a)+s • (z+b):=by
       calc z+(t • a+s • b)=(t • z+s • z)+(t • a+s • b):=by rw [← hz_eq]
         _ = t • (z+a)+s • (z+b):=by simp [smul_add]; abel
     rw [this]
     simp only [add_re,Complex.real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at ha' hb' ⊢
     by_cases ht0: t=0
     · subst ht0; simp at hts; rw [hts]; linarith
     · have htpos: 0 < t:=lt_of_le_of_ne ht (Ne.symm ht0)
       nlinarith
   exact hconv.isPreconnected
 let f2:ℂ->ℂ:=fun w'=>Gamma (z+w')/Gamma z
 let g2:ℂ->ℂ:=fun w'=>exp (w'*log z+∑' n:ℕ,q15 z w' n)
 have hf2_diff: DifferentiableOn ℂ f2 V:=by
   intro w' hw'
   have hw'p: 0 < (z+w').re:=hw'
   have h1: DifferentiableAt ℂ (fun u:ℂ=>Gamma (z+u)) w' :=
     (differentiableAt_Gamma _ fun m hm=>by
       have:=congr_arg Complex.re hm
       simp only [Complex.neg_re,Complex.natCast_re] at this
       linarith [cast_nonneg (α:=ℝ) m]).comp
       w' ((differentiableAt_const _).add differentiableAt_id)
   exact (h1.div_const _).differentiableWithinAt
 have hg2_diff: DifferentiableOn ℂ g2 V:=by
   intro w' hw'
   have hw'p: 0 < (z+w').re:=hw'
   have h1: DifferentiableAt ℂ (fun u:ℂ=>u*log z) w':=differentiableAt_id.mul_const _
   have h2: DifferentiableAt ℂ (fun u:ℂ=>∑' n:ℕ,q15 z u n) w':=(q22 hz hw'p).differentiableAt
   exact (h1.add h2).cexp.differentiableWithinAt
 have h1V: (1:ℂ)∈V:=by simp [V]; linarith
 have hfreq2: ∃ᶠ w' in 𝓝[≠] (1:ℂ),f2 w'=g2 w':=by
   rw [Filter.frequently_iff]
   intro s hs
   rw [mem_nhdsWithin] at hs
   obtain ⟨t,ht_open,ht1,hts⟩:=hs
   obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp ht_open 1 ht1
   refine ⟨((1+ε / 2:ℝ):ℂ),hts ⟨hball ?_,?_⟩,?_⟩
   · simp only [Metric.mem_ball,dist_eq_norm]
     have: ((1+ε / 2:ℝ):ℂ) - 1=((ε / 2:ℝ):ℂ):=by push_cast; ring
     rw [this,norm_real,norm_of_nonneg (by linarith)]
     linarith
   · simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
     intro h
     have:=congr_arg Complex.re h
     simp at this
     linarith
   · exact hstep1 (1+ε / 2) (by linarith) z hz
 have heq2:=(hf2_diff.analyticOnNhd hV_open).eqOn_of_preconnected_of_frequently_eq
   (hg2_diff.analyticOnNhd hV_open) hV_conn h1V hfreq2
 exact heq2 hzw
lemma q25 {t: ℝ} (ht: 1≤ t) :
   ∑' n:ℕ,(1:ℝ)/((n:ℝ)^2+t^2)≤ 3/t:=by
 have hsum: Summable (fun n:ℕ=>(1:ℝ)/((n:ℝ)^2+t^2)):=by
   have h1:=Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)
   refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_)
     (h1.add (summable_of_ne_finset_zero (s:={0}) (f:=fun n:ℕ=>if n=0 then 1/t^2 else 0)
       fun n hn=>if_neg (by simpa using hn)))
   by_cases hn: n=0
   · subst hn; simp
   · simp only [if_neg hn,add_zero]
     have hn_pos: (0:ℝ) < (n:ℝ)^2:=by positivity
     rw [one_div]
     exact inv_anti₀ hn_pos (by nlinarith)
 have hsum_succ: Summable (fun n:ℕ=>(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2)):=hsum.comp_injective Nat.succ_injective
 have hcont_all: Continuous (fun x:ℝ=>(1:ℝ)/(x^2+t^2)):=by
   apply continuous_const.div (by continuity)
   intro x; positivity
 have hbound_partial: ∀ N:ℕ,
     ∑ n∈range N,(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2)≤ 2/t:=by
   intro N
   have hle_int: ∀ n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2) ≤
       ∫ x in (n:ℝ)..((n+1:ℕ):ℝ),(1:ℝ)/(x^2+t^2):=by
     intro n
     have hmin: ∀ x∈Set.Icc (n:ℝ) ((n+1:ℕ):ℝ),
         (1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2)≤ (1:ℝ)/(x^2+t^2):=by
       intro x hx
       have hx0: 0≤ x:=le_trans (cast_nonneg n) hx.1
       have hsq: x^2≤ ((n+1:ℕ):ℝ)^2:=by nlinarith [hx.2]
       exact one_div_le_one_div_of_le (by positivity) (by linarith)
     have hint:=intervalIntegral.integral_mono_on (μ:=volume) (by push_cast; linarith)
       intervalIntegrable_const (hcont_all.intervalIntegrable _ _) hmin
     simp only [intervalIntegral.integral_const,smul_eq_mul] at hint
     have hsub: ((n+1:ℕ):ℝ) - (n:ℝ)=1:=by push_cast; ring
     rwa [hsub,one_mul] at hint
   have hsum_le: ∑ n∈range N,(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2) ≤
       ∫ x in (0:ℝ)..(N:ℝ),(1:ℝ)/(x^2+t^2):=by
     have hsum_int: ∑ n∈range N,
         ∫ x in (n:ℝ)..((n+1:ℕ):ℝ),(1:ℝ)/(x^2+t^2) =
         ∫ x in (0:ℝ)..(N:ℝ),(1:ℝ)/(x^2+t^2):=by
       induction N with
       | zero=>simp
       | succ N ih =>
         rw [sum_range_succ,ih]
         exact intervalIntegral.integral_add_adjacent_intervals
           (hcont_all.intervalIntegrable _ _) (hcont_all.intervalIntegrable _ _)
     rw [← hsum_int]
     exact sum_le_sum fun n _=>hle_int n
   have heval: ∫ x in (0:ℝ)..(N:ℝ),(1:ℝ)/(x^2+t^2) =
       Real.arctan ((N:ℝ)/t)/t:=by
     have hderiv: ∀ x∈Set.uIcc (0:ℝ) (N:ℝ),
         HasDerivAt (fun u:ℝ=>Real.arctan (u/t)/t) (1/(x^2+t^2)) x:=by
       intro x _
       have h1: HasDerivAt (fun u:ℝ=>Real.arctan (u/t))
           ((1+(x/t)^2)⁻¹*(1/t)) x:=by
         have h:=(Real.hasDerivAt_arctan (x/t)).comp x ((hasDerivAt_id x).div_const t)
         simpa only [Function.comp_def,id_eq,one_div] using h
       have h2:=h1.div_const t
       have heq: (1+(x/t)^2)⁻¹*(1/t)/t=1/(x^2+t^2):=by
         have ht0: t≠0:=by linarith
         field_simp [ht0]
         ring
       rwa [heq] at h2
     have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
       (hcont_all.intervalIntegrable _ _)
     simpa using hftc
   calc ∑ n∈range N,(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2)
      ≤ Real.arctan ((N:ℝ)/t)/t:=hsum_le.trans_eq heval
     _ ≤ (Real.pi/2)/t:=by
           gcongr
           exact (Real.arctan_lt_pi_div_two _).le
     _ ≤ 2/t:=by
           gcongr
           linarith [Real.pi_lt_four]
 have htsum_succ_le: ∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2)≤ 2/t:=le_of_tendsto hsum_succ.hasSum.tendsto_sum_nat (Eventually.of_forall hbound_partial)
 rw [hsum.tsum_eq_zero_add]
 simp only [cast_zero,sq,mul_zero,zero_add]
 have h0: (1:ℝ)/(t*t)≤ 1/t:=one_div_le_one_div_of_le (by linarith) (by nlinarith)
 have hsucc_eq: (∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)*((n+1:ℕ):ℝ)+t*t)) =
     ∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)^2+t^2):=by
   congr 1; ext n; ring
 rw [hsucc_eq]
 have h12: (1:ℝ)/t+2/t=3/t:=by ring
 linarith [h0,htsum_succ_le,h12]
lemma q26 {z w: ℂ} (hz: 0 < z.re) (him: 2≤ z.im)
   (hw: ‖w‖≤ z.im/2) :
   ‖∑' n:ℕ,q15 z w n‖≤ 3*(‖w‖+‖w‖^2)/z.im:=by
 have hterm: ∀ n:ℕ,‖q15 z w n‖≤ (‖w‖+‖w‖^2)/((n:ℝ)^2+z.im^2):=by
   intro n
   have hnorm_sq: (n:ℝ)^2+z.im^2≤ ‖z+(n:ℂ)‖^2:=by
     rw [Complex.sq_norm,Complex.normSq_apply]
     simp only [add_re,Complex.natCast_re,Complex.add_im,Complex.natCast_im,add_zero]
     nlinarith [cast_nonneg (α:=ℝ) n]
   have hnorm_ge: z.im≤ ‖z+(n:ℂ)‖:=by
     have: z.im=|(z+(n:ℂ)).im|:=by simp [abs_of_pos (by linarith: 0 < z.im)]
     rw [this]
     exact abs_im_le_norm _
   have h1: ‖1/(z+(n:ℂ))‖≤ 1/2:=by
     rw [norm_div,norm_one,div_le_iff₀ (by linarith)]
     linarith
   have h2: ‖w/(z+(n:ℂ))‖≤ 1/2:=by
     rw [norm_div,div_le_iff₀ (by linarith)]
     linarith
   exact (q17 h1 h2).trans (by gcongr)
 have hsum_rhs: Summable (fun n:ℕ=>(‖w‖+‖w‖^2)*((1:ℝ)/((n:ℝ)^2+z.im^2))):=by
   have h1:=Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)
   have hbase: Summable (fun n:ℕ=>(1:ℝ)/((n:ℝ)^2+z.im^2)):=by
     refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_)
       (h1.add (summable_of_ne_finset_zero (s:={0}) (f:=fun n:ℕ=>if n=0 then 1/z.im^2 else 0)
         fun n hn=>if_neg (by simpa using hn)))
     by_cases hn: n=0
     · subst hn; simp
     · simp only [if_neg hn,add_zero,one_div]
       exact inv_anti₀ (by positivity) (by nlinarith)
   exact hbase.mul_left _
 calc ‖∑' n:ℕ,q15 z w n‖
    ≤ ∑' n:ℕ,‖q15 z w n‖:=norm_tsum_le_tsum_norm (q18 hz).norm
   _ ≤ ∑' n:ℕ,(‖w‖+‖w‖^2)*((1:ℝ)/((n:ℝ)^2+z.im^2)):=by
         refine Summable.tsum_le_tsum (fun n=>?_) (q18 hz).norm hsum_rhs
         have:=hterm n
         rwa [mul_one_div]
   _ = (‖w‖+‖w‖^2)*∑' n:ℕ,(1:ℝ)/((n:ℝ)^2+z.im^2):=tsum_mul_left
   _ ≤ (‖w‖+‖w‖^2)*(3/z.im):=mul_le_mul_of_nonneg_left (q25 (by linarith)) (by positivity)
   _ = 3*(‖w‖+‖w‖^2)/z.im:=by ring
lemma q27 {z w: ℂ} (hz: 0 < z.re) (him: 2≤ z.im)
   (hw: ‖w‖≤ z.im/2) :
   ‖∑' n:ℕ,w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖ ≤
     6*‖w‖*(1+‖w‖)/z.im^2:=by
 have hbase: Summable (fun n:ℕ=>(1:ℝ)/((n:ℝ)^2+z.im^2)):=by
   have h1:=Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)
   refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_)
     (h1.add (summable_of_ne_finset_zero (s:={0}) (f:=fun n:ℕ=>if n=0 then 1/z.im^2 else 0)
       fun n hn=>if_neg (by simpa using hn)))
   by_cases hn: n=0
   · subst hn; simp
   · simp only [if_neg hn,add_zero,one_div]
     exact inv_anti₀ (by positivity) (by nlinarith)
 have hterm: ∀ n:ℕ,
     ‖w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖ ≤
     (2*‖w‖*(1+‖w‖)/z.im)*((1:ℝ)/((n:ℝ)^2+z.im^2)):=by
   intro n
   have hnorm_sq: (n:ℝ)^2+z.im^2≤ ‖z+(n:ℂ)‖^2:=by
     rw [Complex.sq_norm,Complex.normSq_apply]
     simp only [add_re,Complex.natCast_re,Complex.add_im,Complex.natCast_im,add_zero]
     nlinarith [cast_nonneg (α:=ℝ) n]
   have hnorm_ge: z.im≤ ‖z+(n:ℂ)‖:=by
     have: z.im=|(z+(n:ℂ)).im|:=by simp [abs_of_pos (by linarith: 0 < z.im)]
     rw [this]
     exact abs_im_le_norm _
   have h1_ge: ‖z+(n:ℂ)‖≤ ‖z+(n:ℂ)+1‖:=by
     have hsq: ‖z+(n:ℂ)‖^2≤ ‖z+(n:ℂ)+1‖^2:=by
       rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
       simp only [add_re,Complex.natCast_re,one_re,Complex.add_im,Complex.natCast_im,Complex.one_im,add_zero]
       nlinarith [cast_nonneg (α:=ℝ) n]
     nlinarith [norm_nonneg (z+(n:ℂ)),norm_nonneg (z+(n:ℂ)+1)]
   have hw_ge: ‖z+(n:ℂ)‖ / 2≤ ‖z+w+(n:ℂ)‖:=by
     have heq: z+w+(n:ℂ)=(z+(n:ℂ)) - (-w):=by ring
     rw [heq]
     have hsub:=norm_sub_norm_le (z+(n:ℂ)) (-w)
     rw [norm_neg] at hsub
     linarith
   have hnum: ‖w*(1 - w)‖≤ ‖w‖*(1+‖w‖):=by
     rw [norm_mul]
     exact mul_le_mul_of_nonneg_left ((norm_sub_le 1 w).trans_eq (by rw [norm_one])) (norm_nonneg w)
   have hden: (z.im*((n:ℝ)^2+z.im^2))/2 ≤
       ‖z+(n:ℂ)‖*‖z+(n:ℂ)+1‖*‖z+w+(n:ℂ)‖:=by
     have h12: (n:ℝ)^2+z.im^2≤ ‖z+(n:ℂ)‖*‖z+(n:ℂ)+1‖:=by nlinarith [hnorm_sq,h1_ge,norm_nonneg (z+(n:ℂ))]
     have h3: z.im/2≤ ‖z+w+(n:ℂ)‖:=by linarith
     nlinarith [h12,h3]
   rw [norm_div,norm_mul ((z+(n:ℂ))*(z+(n:ℂ)+1)),norm_mul (z+(n:ℂ))]
   calc ‖w*(1 - w)‖ / (‖z+(n:ℂ)‖*‖z+(n:ℂ)+1‖*‖z+w+(n:ℂ)‖)
      ≤ (‖w‖*(1+‖w‖))/((z.im*((n:ℝ)^2+z.im^2))/2):=div_le_div₀ (by positivity) hnum (by positivity) hden
     _ = (2*‖w‖*(1+‖w‖)/z.im)*((1:ℝ)/((n:ℝ)^2+z.im^2)):=by field_simp [show z.im≠0 by linarith,show (n:ℝ)^2+z.im^2≠0 by positivity]
 have hsum_norm: Summable (fun n: ℕ =>
     ‖w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖) :=
   Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm (hbase.mul_left _)
 calc ‖∑' n:ℕ,w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖
    ≤ ∑' n:ℕ,‖w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖:=norm_tsum_le_tsum_norm hsum_norm
   _ ≤ ∑' n:ℕ,(2*‖w‖*(1+‖w‖)/z.im)*((1:ℝ)/((n:ℝ)^2+z.im^2)):=Summable.tsum_le_tsum hterm hsum_norm (hbase.mul_left _)
   _ = (2*‖w‖*(1+‖w‖)/z.im)*∑' n:ℕ,(1:ℝ)/((n:ℝ)^2+z.im^2):=tsum_mul_left
   _ ≤ (2*‖w‖*(1+‖w‖)/z.im)*(3/z.im):=mul_le_mul_of_nonneg_left (q25 (by linarith)) (by positivity)
   _ = 6*‖w‖*(1+‖w‖)/z.im^2:=by ring
lemma q28 {z w: ℂ}
   (hz: 1/16≤ z.re) (hzw: 1/16≤ (z+w).re) :
   ‖∑' n:ℕ,w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖ ≤
     512*‖w‖*(1+‖w‖):=by
 have hbase: Summable (fun n:ℕ=>(1:ℝ)/((n+1:ℕ):ℝ)^2):=by
   have h:=(Real.summable_nat_pow_inv.mpr (by norm_num: 1 < 2)).comp_injective Nat.succ_injective
   exact h.congr fun n=>by simp [one_div]
 have hterm: ∀ n:ℕ,
     ‖w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖ ≤
     (256*‖w‖*(1+‖w‖))*((1:ℝ)/((n+1:ℕ):ℝ)^2):=by
   intro n
   have h1: (1/16:ℝ)*((n+1:ℕ):ℝ)≤ ‖z+(n:ℂ)‖:=by
     have hre: (1/16:ℝ)*((n+1:ℕ):ℝ)≤ (z+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re]; push_cast; linarith [cast_nonneg (α:=ℝ) n]
     exact hre.trans (Complex.re_le_norm _)
   have h2: ((n+1:ℕ):ℝ)≤ ‖z+(n:ℂ)+1‖:=by
     have hre: ((n+1:ℕ):ℝ)≤ (z+(n:ℂ)+1).re:=by simp only [add_re,Complex.natCast_re,one_re]; push_cast; linarith
     exact hre.trans (Complex.re_le_norm _)
   have h3: (1/16:ℝ)≤ ‖z+w+(n:ℂ)‖:=by
     have hre: (1/16:ℝ)≤ (z+w+(n:ℂ)).re:=by simp only [add_re,Complex.natCast_re] at hzw ⊢; linarith [cast_nonneg (α:=ℝ) n]
     exact hre.trans (Complex.re_le_norm _)
   have hnum: ‖w*(1 - w)‖≤ ‖w‖*(1+‖w‖):=by
     rw [norm_mul]
     exact mul_le_mul_of_nonneg_left ((norm_sub_le 1 w).trans_eq (by rw [norm_one])) (norm_nonneg w)
   have hden: ((n+1:ℕ):ℝ)^2/256 ≤
       ‖z+(n:ℂ)‖*‖z+(n:ℂ)+1‖*‖z+w+(n:ℂ)‖:=by
     have h12: ((n+1:ℕ):ℝ)^2/16≤ ‖z+(n:ℂ)‖*‖z+(n:ℂ)+1‖:=by nlinarith
     nlinarith [h12,h3]
   rw [norm_div,norm_mul ((z+(n:ℂ))*(z+(n:ℂ)+1)),norm_mul (z+(n:ℂ))]
   calc ‖w*(1 - w)‖ / (‖z+(n:ℂ)‖*‖z+(n:ℂ)+1‖*‖z+w+(n:ℂ)‖)
      ≤ (‖w‖*(1+‖w‖))/(((n+1:ℕ):ℝ)^2/256):=div_le_div₀ (by positivity) hnum (by positivity) hden
     _ = (256*‖w‖*(1+‖w‖))*((1:ℝ)/((n+1:ℕ):ℝ)^2):=by field_simp [show ((n+1:ℕ):ℝ)^2≠0 by positivity]
 have hsum_le2: ∑' n:ℕ,(1:ℝ)/((n+1:ℕ):ℝ)^2≤ 2:=by
   have hpartial: ∀ N:ℕ,∑ n∈range N,(1:ℝ)/((n+1:ℕ):ℝ)^2≤ 2:=by
     intro N
     cases N with
     | zero=>simp
     | succ N =>
       have htel: ∀ M:ℕ,
           ∑ n∈range M,(1:ℝ)/(((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ)) =
             1 - 1/((M+1:ℕ):ℝ):=by
         intro M
         induction M with
         | zero=>simp
         | succ M ih =>
           rw [sum_range_succ,ih]
           push_cast
           field_simp
           ring
       rw [Finset.sum_range_succ']
       simp only [zero_add]
       have hle: ∑ k∈range N,(1:ℝ)/((k+1+1:ℕ):ℝ)^2 ≤
           ∑ k∈range N,(1:ℝ)/(((k+1:ℕ):ℝ)*((k+2:ℕ):ℝ)):=by
         refine sum_le_sum fun k _=>?_
         apply one_div_le_one_div_of_le (by positivity)
         push_cast
         nlinarith [cast_nonneg (α:=ℝ) k]
       rw [htel N] at hle
       have: (0:ℝ)≤ 1/((N+1:ℕ):ℝ):=by positivity
       linarith
   exact le_of_tendsto hbase.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)
 have hsum_norm: Summable (fun n: ℕ =>
     ‖w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖) :=
   Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm (hbase.mul_left _)
 calc ‖∑' n:ℕ,w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖
    ≤ ∑' n:ℕ,‖w*(1 - w)/((z+(n:ℂ))*(z+(n:ℂ)+1)*(z+w+(n:ℂ)))‖:=norm_tsum_le_tsum_norm hsum_norm
   _ ≤ ∑' n:ℕ,(256*‖w‖*(1+‖w‖))*((1:ℝ)/((n+1:ℕ):ℝ)^2):=Summable.tsum_le_tsum hterm hsum_norm (hbase.mul_left _)
   _ = (256*‖w‖*(1+‖w‖))*∑' n:ℕ,(1:ℝ)/((n+1:ℕ):ℝ)^2:=tsum_mul_left
   _ ≤ (256*‖w‖*(1+‖w‖))*2:=mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
   _ = 512*‖w‖*(1+‖w‖):=by ring
lemma q29 {z: ℂ} (hz: 0 < z.re) :
   ‖Gamma z‖≤ Real.Gamma z.re:=by
 rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz]
 unfold Complex.GammaIntegral
 calc ‖∫ x: ℝ in Set.Ioi 0,↑(Real.exp (-x))*(x:ℂ)^(z - 1)‖
    ≤ ∫ x: ℝ in Set.Ioi 0,‖↑(Real.exp (-x))*(x:ℂ)^(z - 1)‖:=norm_integral_le_integral_norm _
   _ = ∫ x: ℝ in Set.Ioi 0,Real.exp (-x)*x^(z.re - 1):=by
       refine setIntegral_congr_fun measurableSet_Ioi fun x hx=>?_
       rw [norm_mul,norm_real,norm_of_nonneg (exp_pos _).le,norm_cpow_eq_rpow_re_of_pos hx]
       simp
noncomputable def chi (s:ℂ):ℂ:=(1 - s).Gammaℝ/s.Gammaℝ
noncomputable def q30 (k:ℕ) (s u:ℂ):ℂ:=((s+u).Gammaℝ/s.Gammaℝ)^k
lemma q31 (s:ℂ): (starRingEnd ℂ s).Gammaℝ=starRingEnd ℂ (s.Gammaℝ):=by
 rw [Gammaℝ_def,Gammaℝ_def,map_mul]
 congr 1
 · rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),
     cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),← Complex.exp_conj]
   congr 1
   rw [map_mul,← Complex.ofReal_log pi_pos.le,Complex.conj_ofReal]
   congr 1
   rw [map_div₀,map_neg,map_ofNat]
 · rw [← Complex.Gamma_conj]
   congr 1
   rw [map_div₀,map_ofNat]
lemma q32 (t:ℝ) :
   ‖chi ((1/2:ℂ)+(t:ℂ)*I)‖=1:=by
 unfold chi
 set s:ℂ:=(1/2:ℂ)+(t:ℂ)*I
 have h1s: 1 - s=starRingEnd ℂ s:=by
   apply Complex.ext
   · simp [s]; ring
   · simp [s]
 rw [h1s,q31,norm_div,norm_conj]
 have hs_ne: s.Gammaℝ≠0:=by
   rw [Gammaℝ_def]
   refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]))
   rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
   exact exp_ne_zero _
 exact div_self (norm_ne_zero_iff.mpr hs_ne)
lemma q33 :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (1/4:ℝ) (3/4),∀ t:ℝ,4≤ t ->
     ‖(((σ:ℂ)+(t:ℂ)*I).Gammaℝ)‖⁻¹≤ C*Real.exp (Real.pi*t/2):=by
 have hcont_gam: ContinuousOn Real.Gamma (Set.Icc (1/2:ℝ) 1):=by
   intro x hx
   exact (Real.differentiableAt_Gamma fun m hm=>by linarith [hx.1,cast_nonneg (α:=ℝ) m]).continuousAt.continuousWithinAt
 obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hcont_gam
 refine ⟨max 1 (Real.pi^(1/2:ℝ)*(|M|+1)/Real.pi),by positivity,fun σ hσ t ht=>?_⟩
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 have hz_re: (1/8:ℝ)≤ (s/2).re:=by simp [s]; linarith [hσ.1]
 have h1z_re: (1 - s/2).re∈Set.Icc (1/2:ℝ) 1:=by
   simp only [sub_re,one_re,div_ofNat_re,Set.mem_Icc,s,
     add_re,ofReal_re,mul_re,I_re,mul_zero,
     ofReal_im,I_im,mul_one,sub_self,add_zero]
   constructor <;> linarith [hσ.1,hσ.2]
 have hgam_1z: ‖Gamma (1 - s/2)‖≤ |M|+1:=by
   calc ‖Gamma (1 - s/2)‖≤ Real.Gamma (1 - s/2).re :=
         q29 (by linarith [h1z_re.1])
     _ ≤ ‖Real.Gamma (1 - s/2).re‖:=le_abs_self _
     _ ≤ M:=hM _ h1z_re
     _ ≤ |M|+1:=by linarith [le_abs_self M]
 have hsin: ‖Complex.sin ((Real.pi:ℂ)*(s/2))‖≤ Real.exp (Real.pi*t/2):=by
   rw [Complex.sin]
   have him: ((Real.pi:ℂ)*(s/2)).im=Real.pi*t/2:=by simp [s]; ring
   have hre1: (-((Real.pi:ℂ)*(s/2))*I).re=Real.pi*t/2:=by simp [mul_re,him]
   have hre2: (((Real.pi:ℂ)*(s/2))*I).re=-(Real.pi*t/2):=by simp [mul_re,him]
   have hnorm1: ‖exp (-((Real.pi:ℂ)*(s/2))*I)‖ =
       Real.exp (Real.pi*t/2):=by
     rw [norm_exp,hre1]
   have hnorm2: ‖exp (((Real.pi:ℂ)*(s/2))*I)‖ =
       Real.exp (-(Real.pi*t/2)):=by
     rw [norm_exp,hre2]
   have hle_exp: Real.exp (-(Real.pi*t/2))≤ Real.exp (Real.pi*t/2):=exp_le_exp.mpr (by nlinarith [pi_pos])
   rw [norm_div,norm_mul,norm_ofNat,norm_I,mul_one]
   calc ‖exp (-((Real.pi:ℂ)*(s/2))*I) -
           exp (((Real.pi:ℂ)*(s/2))*I)‖ / 2
      ≤ (‖exp (-((Real.pi:ℂ)*(s/2))*I)‖ +
           ‖exp (((Real.pi:ℂ)*(s/2))*I)‖)/2:=by
         gcongr; exact norm_sub_le _ _
     _ ≤ (Real.exp (Real.pi*t/2)+Real.exp (Real.pi*t/2))/2:=by rw [hnorm1,hnorm2]; linarith
     _ = Real.exp (Real.pi*t/2):=by ring
 have hrefl:=Complex.Gamma_mul_Gamma_one_sub (s/2)
 have hgam_ne: Gamma (s/2)≠0:=Gamma_ne_zero_of_re_pos (by linarith)
 have hgam1_ne: Gamma (1 - s/2)≠0:=Gamma_ne_zero_of_re_pos (by linarith [h1z_re.1])
 have hsin_ne: Complex.sin ((Real.pi:ℂ)*(s/2))≠0:=by
   intro h0
   rw [h0,div_zero] at hrefl
   exact mul_ne_zero hgam_ne hgam1_ne hrefl
 have hinv_gam: (Gamma (s/2))⁻¹ =
     Gamma (1 - s/2)*Complex.sin ((Real.pi:ℂ)*(s/2))/(Real.pi:ℂ):=by
   have hpi_ne: (Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
   have h1: Gamma (s/2)*(Gamma (1 - s/2)*Complex.sin ((Real.pi:ℂ)*(s/2))) =
       (Real.pi:ℂ):=by
     have hmul:=congr_arg (·*Complex.sin ((Real.pi:ℂ)*(s/2))) hrefl
     rw [div_mul_cancel₀ _ hsin_ne,mul_assoc] at hmul
     exact hmul
   rw [eq_div_iff hpi_ne]
   calc (Gamma (s/2))⁻¹*(Real.pi:ℂ)
      =(Gamma (s/2))⁻¹ *
           (Gamma (s/2)*(Gamma (1 - s/2)*Complex.sin ((Real.pi:ℂ)*(s/2)))):=by
         rw [h1]
     _ = Gamma (1 - s/2)*Complex.sin ((Real.pi:ℂ)*(s/2)):=by rw [inv_mul_cancel_left₀ hgam_ne]
 have hpi_pow: ‖(Real.pi:ℂ)^(-s/2)‖⁻¹≤ Real.pi^(1/2:ℝ):=by
   rw [norm_cpow_eq_rpow_re_of_pos pi_pos,← rpow_neg pi_pos.le]
   have hre: -(-s/2).re=σ / 2:=by simp [s]; ring
   rw [hre]
   exact rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) (by linarith [hσ.2])
 rw [Gammaℝ_def,norm_mul,mul_inv]
 have hinv_gam_norm: ‖Gamma (s/2)‖⁻¹≤ (|M|+1)*Real.exp (Real.pi*t/2)/Real.pi:=by
   rw [← norm_inv,hinv_gam,norm_div,norm_mul,norm_real,norm_of_nonneg pi_pos.le]
   gcongr
 calc ‖(Real.pi:ℂ)^(-s/2)‖⁻¹*‖Gamma (s/2)‖⁻¹
    ≤ Real.pi^(1/2:ℝ)*((|M|+1)*Real.exp (Real.pi*t/2)/Real.pi):=mul_le_mul hpi_pow hinv_gam_norm (by positivity) (by positivity)
   _ = (Real.pi^(1/2:ℝ)*(|M|+1)/Real.pi)*Real.exp (Real.pi*t/2):=by ring
   _ ≤ max 1 (Real.pi^(1/2:ℝ)*(|M|+1)/Real.pi)*Real.exp (Real.pi*t/2):=by gcongr; exact le_max_right _ _
lemma q34 :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ t:ℝ,4≤ t ->
     ‖(chi ((σ:ℂ)+(t:ℂ)*I))⁻¹‖≤ C*t^(σ - 1/2):=by
 refine ⟨Real.exp 20*Real.pi,by positivity,fun σ hσ t ht=>?_⟩
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 unfold chi
 rw [inv_div,Gammaℝ_def,Gammaℝ_def]
 set z:ℂ:=(((1 - σ)/2:ℝ):ℂ)+((t/2:ℝ):ℂ)*I
 have hgam_conj: ‖Gamma ((1 - s)/2)‖=‖Gamma z‖:=by
   rw [← norm_conj,← Complex.Gamma_conj]
   congr 2
   rw [map_div₀,map_sub,map_one,map_ofNat]
   apply Complex.ext
   · simp [s,z]
   · simp [s,z]
 set w:ℂ:=((σ - 1/2:ℝ):ℂ)
 have hzw_eq: z+w=s/2:=by
   apply Complex.ext
   · simp [z,w,s]; ring
   · simp [z,w,s]
 have hz_re: 0 < z.re:=by simp [z]; linarith [hσ.2]
 have hzw_re: 0 < (z+w).re:=by rw [hzw_eq]; simp [s]; linarith [hσ.1]
 have hz_im: 2≤ z.im:=by simp [z]; linarith
 have hw_norm: ‖w‖≤ 1/8:=by
   rw [show w=((σ - 1/2:ℝ):ℂ) from rfl,norm_real,norm_eq_abs,abs_le]
   constructor <;> linarith [hσ.1,hσ.2]
 have hratio: Gamma (s/2)/Gamma z =
     exp (w*log z+∑' n:ℕ,q15 z w n):=by
   rw [← hzw_eq]
   exact q24 hz_re hzw_re
 have hnorm_ratio: ‖Gamma (s/2)/Gamma z‖ ≤
     Real.exp 2*(t/2)^(σ - 1/2):=by
   rw [hratio,norm_exp,add_re]
   have hw_log_re: (w*log z).re=(σ - 1/2)*Real.log ‖z‖:=by simp [w,mul_re,Complex.log_re]
   have hnormz_ge: t/2≤ ‖z‖:=by
     have: t/2=|z.im|:=by simp [z,abs_of_pos (by linarith: 0 < t/2)]
     rw [this]
     exact abs_im_le_norm z
   have hlog_ge: Real.log (t/2)≤ Real.log ‖z‖:=log_le_log (by linarith) hnormz_ge
   have hw_le: (w*log z).re≤ (σ - 1/2)*Real.log (t/2):=by
     rw [hw_log_re]
     have hneg: σ - 1/2≤ 0:=by linarith [hσ.2]
     exact mul_le_mul_of_nonpos_left hlog_ge hneg
   have htsum_le: (∑' n:ℕ,q15 z w n).re≤ 2:=by
     have h1:=(Complex.re_le_norm _).trans
       (q26 hz_re hz_im (w:=w) (by linarith))
     have h2: 3*(‖w‖+‖w‖^2)/z.im≤ 2:=by
       rw [div_le_iff₀ (by linarith)]
       nlinarith [hw_norm,norm_nonneg w,hz_im]
     exact h1.trans h2
   calc Real.exp ((w*log z).re+(∑' n:ℕ,q15 z w n).re)
      ≤ Real.exp ((σ - 1/2)*Real.log (t/2)+2):=exp_le_exp.mpr (by linarith)
     _ = Real.exp 2*Real.exp ((σ - 1/2)*Real.log (t/2)):=by rw [Real.exp_add]; ring
     _ = Real.exp 2*(t/2)^(σ - 1/2):=by rw [Real.rpow_def_of_pos (by linarith),mul_comm (Real.log (t/2))]
 have hpi_ratio: ‖(Real.pi:ℂ)^(-s/2)/(Real.pi:ℂ)^(-(1 - s)/2)‖≤ Real.pi:=by
   rw [norm_div,norm_cpow_eq_rpow_re_of_pos pi_pos,norm_cpow_eq_rpow_re_of_pos pi_pos,← Real.rpow_sub pi_pos]
   have hexp: (-s/2).re - (-(1 - s)/2).re=1/2 - σ:=by simp [s]; ring
   rw [hexp]
   exact (rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) (by linarith [hσ.1])).trans_eq
     (rpow_one Real.pi)
 have hpow2: (t/2)^(σ - 1/2)≤ 2*t^(σ - 1/2):=by
   rw [div_rpow (by linarith) (by norm_num)]
   have h2: (1/2:ℝ)≤ (2:ℝ)^(σ - 1/2):=by
     have: (2:ℝ)^(-1:ℝ)≤ (2:ℝ)^(σ - 1/2):=rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ.1])
     simpa [Real.rpow_neg_one] using this
   rw [div_le_iff₀ (rpow_pos_of_pos (by norm_num) _)]
   nlinarith [rpow_pos_of_pos (by linarith: 0 < t) (σ - 1/2)]
 have hnorm_eq: ‖((Real.pi:ℂ)^(-s/2)*Gamma (s/2)) /
     ((Real.pi:ℂ)^(-(1 - s)/2)*Gamma ((1 - s)/2))‖ =
     ‖(Real.pi:ℂ)^(-s/2)/(Real.pi:ℂ)^(-(1 - s)/2)‖*‖Gamma (s/2)/Gamma z‖:=by
   rw [norm_div,norm_mul,norm_mul,hgam_conj,norm_div,norm_div]
   ring
 rw [hnorm_eq]
 have h2le: 2*Real.exp 2≤ Real.exp 20:=by
   have: (2:ℝ)≤ Real.exp 18:=by
     have h1:=Real.add_one_le_exp (18:ℝ)
     linarith
   calc 2*Real.exp 2≤ Real.exp 18*Real.exp 2:=by gcongr
     _ = Real.exp 20:=by rw [← Real.exp_add]; norm_num
 calc ‖(Real.pi:ℂ)^(-s/2)/(Real.pi:ℂ)^(-(1 - s)/2)‖ *
       ‖Gamma (s/2)/Gamma z‖
    ≤ Real.pi*(Real.exp 2*(t/2)^(σ - 1/2)):=mul_le_mul hpi_ratio hnorm_ratio (norm_nonneg _) pi_pos.le
   _ ≤ Real.pi*(Real.exp 2*(2*t^(σ - 1/2))):=by gcongr
   _ = (2*Real.exp 2)*Real.pi*t^(σ - 1/2):=by ring
   _ ≤ Real.exp 20*Real.pi*t^(σ - 1/2):=by gcongr
lemma q35 (k:ℕ) {s u: ℂ} (hs: 0 < s.re) (hsu: 0 < (s+u).re) :
   q30 k s u =
     exp ((k:ℂ)*(-u/2*log (Real.pi:ℂ)+u/2*log (s/2)+∑' n:ℕ,q15 (s/2) (u/2) n)):=by
 unfold q30
 have hratio: (s+u).Gammaℝ/s.Gammaℝ =
     exp (-u/2*log (Real.pi:ℂ)+u/2*log (s/2)+∑' n:ℕ,q15 (s/2) (u/2) n):=by
   rw [Gammaℝ_def,Gammaℝ_def]
   have hsplit: ((Real.pi:ℂ)^(-(s+u)/2)*Gamma ((s+u)/2)) /
       ((Real.pi:ℂ)^(-s/2)*Gamma (s/2)) =
       ((Real.pi:ℂ)^(-(s+u)/2)/(Real.pi:ℂ)^(-s/2))*(Gamma ((s+u)/2)/Gamma (s/2)):=by ring
   rw [hsplit]
   have hpi_ne: (Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
   have hpi: (Real.pi:ℂ)^(-(s+u)/2)/(Real.pi:ℂ)^(-s/2) =
       exp (-u/2*log (Real.pi:ℂ)):=by
     rw [cpow_def_of_ne_zero hpi_ne,cpow_def_of_ne_zero hpi_ne,← Complex.exp_sub]
     congr 1
     ring
   have hgam: Gamma ((s+u)/2)/Gamma (s/2) =
       exp (u/2*log (s/2)+∑' n:ℕ,q15 (s/2) (u/2) n):=by
     have hadd: (s+u)/2=s/2+u/2:=by ring
     have hre1: 0 < (s/2).re:=by simp only [div_ofNat_re]; linarith
     have hre2: 0 < (s/2+u/2).re:=by rw [← hadd]; simp only [div_ofNat_re]; linarith
     rw [hadd]
     exact q24 hre1 hre2
   rw [hpi,hgam,← Complex.exp_add]
   congr 1
   ring
 rw [hratio,← Complex.exp_nat_mul]
lemma q36 (k:ℕ) {σ t c v: ℝ}
   (hσ: 0 < σ) (hσc: 0 < σ+c) :
   let s:ℂ:=(σ:ℂ)+(t:ℂ)*I
   let u:ℂ:=(c:ℂ)+(v:ℂ)*I
   HasDerivAt (fun τ:ℝ=>q30 k ((σ:ℂ)+(τ:ℂ)*I) u)
     (q30 k s u*((k:ℂ)*(I/2) *
       (u/2 / (s/2) +
         ∑' n:ℕ,(u/2)*(1 - u/2) /
           ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))))) t:=by
 intro s u
 have heq: (fun τ:ℝ=>q30 k ((σ:ℂ)+(τ:ℂ)*I) u) =
     fun τ:ℝ=>exp ((k:ℂ)*(-u/2*log (Real.pi:ℂ) +
       u/2*log (((σ:ℂ)+(τ:ℂ)*I)/2) +
       ∑' n:ℕ,q15 (((σ:ℂ)+(τ:ℂ)*I)/2) (u/2) n)):=by
   ext τ
   exact q35 k (by simp; linarith) (by simp [u]; linarith)
 rw [heq]
 have hs_re: 0 < (s/2).re:=by simp [s]; linarith
 have hsu_re: 0 < (s/2+u/2).re:=by simp [s,u]; linarith
 let g:ℂ->ℂ:=fun z=>exp ((k:ℂ)*(-u/2*log (Real.pi:ℂ) +
     u/2*log (((σ:ℂ)+z*I)/2) +
     ∑' n:ℕ,q15 (((σ:ℂ)+z*I)/2) (u/2) n))
 have hz_deriv: HasDerivAt (fun z:ℂ=>((σ:ℂ)+z*I)/2)
     (I/2) (t:ℂ):=by
   have h1: HasDerivAt (fun z:ℂ=>(σ:ℂ)+z*I) I (t:ℂ):=by
     have h:=((hasDerivAt_id (t:ℂ)).mul_const I).const_add (σ:ℂ)
     rw [one_mul] at h
     exact h
   exact h1.div_const 2
 have hlog_deriv: HasDerivAt (fun z:ℂ=>u/2*log (((σ:ℂ)+z*I)/2))
     (u/2*((s/2)⁻¹*(I/2))) (t:ℂ):=by
   have h:=(Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hs_re))).comp (t:ℂ) hz_deriv
   exact h.const_mul (u/2)
 have htsum_deriv: HasDerivAt
     (fun z:ℂ=>∑' n:ℕ,q15 (((σ:ℂ)+z*I)/2) (u/2) n)
     ((∑' n:ℕ,(u/2)*(1 - u/2) /
       ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ))))*(I/2)) (t:ℂ):=by
   have h:=HasDerivAt.comp (t:ℂ) (q21 hs_re hsu_re) hz_deriv
   exact h
 have hinner: HasDerivAt (fun z:ℂ=>(k:ℂ)*(-u/2*log (Real.pi:ℂ) +
     u/2*log (((σ:ℂ)+z*I)/2) +
     ∑' n:ℕ,q15 (((σ:ℂ)+z*I)/2) (u/2) n))
     ((k:ℂ)*(u/2*((s/2)⁻¹*(I/2)) +
       (∑' n:ℕ,(u/2)*(1 - u/2) /
         ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ))))*(I/2))) (t:ℂ) :=
   ((hlog_deriv.const_add (-u/2*log (Real.pi:ℂ))).add htsum_deriv).const_mul (k:ℂ)
 have hexp: HasDerivAt g
     (g (t:ℂ)*((k:ℂ)*(u/2*((s/2)⁻¹*(I/2)) +
       (∑' n:ℕ,(u/2)*(1 - u/2) /
         ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ))))*(I/2)))) (t:ℂ) :=
   hinner.cexp
 have hreal:=hexp.comp_ofReal
 have hgt: g (t:ℂ)=q30 k s u:=(q35 k (by simp; linarith) (by simp [u]; linarith)).symm
 rw [hgt] at hreal
 have hderiv_eq: q30 k s u*((k:ℂ)*(u/2*((s/2)⁻¹*(I/2)) +
     (∑' n:ℕ,(u/2)*(1 - u/2) /
       ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ))))*(I/2))) =
     q30 k s u*((k:ℂ)*(I/2) *
       (u/2 / (s/2) +
         ∑' n:ℕ,(u/2)*(1 - u/2) /
           ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ))))):=by
   rw [div_eq_mul_inv (u/2) (s/2)]
   ring
 rw [hderiv_eq] at hreal
 exact hreal
lemma q37 (k:ℕ) (hk: k≤ 2) :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ c∈Set.Icc (-1/4:ℝ) 4,
     ∀ t:ℝ,20≤ t->∀ v:ℝ,|v|≤ t/4 ->
     ‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖ ≤
       C*t^((k:ℝ)*c/2)*Real.exp (20*|v|):=by
 refine ⟨Real.exp 100,by positivity,fun σ hσ c hc t ht v hv=>?_⟩
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 set u:ℂ:=(c:ℂ)+(v:ℂ)*I
 have hs_re: 0 < s.re:=by simp [s]; linarith [hσ.1]
 have hsu_re: 0 < (s+u).re:=by simp [s,u]; linarith [hσ.1,hc.1]
 rw [q35 k hs_re hsu_re,norm_exp]
 have hz_re: 0 < (s/2).re:=by simp [s]; linarith [hσ.1]
 have hzim: (s/2).im=t/2:=by simp [s]
 have hz_im: 2≤ (s/2).im:=by rw [hzim]; linarith
 have hu_norm: ‖u/2‖≤ 2+|v| / 2:=by
   rw [norm_div,norm_ofNat]
   have hle: ‖u‖≤ |c|+|v|:=by
     calc ‖(c:ℂ)+(v:ℂ)*I‖≤ ‖(c:ℂ)‖+‖(v:ℂ)*I‖:=norm_add_le _ _
       _ = |c|+|v|:=by simp [norm_real,norm_eq_abs]
   have hc_abs: |c|≤ 4:=abs_le.mpr ⟨by linarith [hc.1],hc.2⟩
   linarith
 have hw_le: ‖u/2‖≤ (s/2).im/2:=by
   rw [hzim]
   linarith
 have htsum_le: (∑' n:ℕ,q15 (s/2) (u/2) n).re≤ 10+2*|v|:=by
   have h1:=(Complex.re_le_norm _).trans (q26 hz_re hz_im hw_le)
   rw [hzim] at h1
   have hnum: 3*(‖u/2‖+‖u/2‖^2)/(t/2)≤ 10+2*|v|:=by
     rw [div_le_iff₀ (by linarith)]
     have hsq: ‖u/2‖^2≤ (2+|v| / 2)^2:=by nlinarith [hu_norm,norm_nonneg (u/2)]
     nlinarith [hu_norm,hsq,hv,abs_nonneg v]
   exact h1.trans hnum
 have hnorm_z_lo: t/2≤ ‖s/2‖:=by
   have: t/2=|(s/2).im|:=by rw [hzim,abs_of_pos (by linarith)]
   rw [this]
   exact abs_im_le_norm (s/2)
 have hnorm_z_hi: ‖s/2‖≤ t:=by
   calc ‖s/2‖=‖s‖ / 2:=by rw [norm_div,norm_ofNat]
     _ ≤ (‖(σ:ℂ)‖+‖(t:ℂ)*I‖)/2:=by gcongr; exact norm_add_le _ _
     _ = (|σ|+|t|)/2:=by simp [norm_real,norm_eq_abs]
     _ ≤ t:=by
           rw [abs_of_pos (by linarith [hσ.1]),abs_of_pos (by linarith)]
           linarith [hσ.2]
 have hlog_re_le: c/2*Real.log ‖s/2‖≤ c/2*Real.log t+2:=by
   by_cases hc0: 0≤ c
   · have hll: Real.log ‖s/2‖≤ Real.log t :=
       log_le_log (by linarith) hnorm_z_hi
     have:=mul_le_mul_of_nonneg_left hll (by linarith: 0≤ c/2)
     linarith
   · push Not at hc0
     have hll: Real.log (t/2)≤ Real.log ‖s/2‖:=log_le_log (by linarith) hnorm_z_lo
     have h1: c/2*Real.log ‖s/2‖≤ c/2*Real.log (t/2):=mul_le_mul_of_nonpos_left hll (by linarith)
     rw [Real.log_div (by linarith) (by norm_num)] at h1
     have hlog2: Real.log 2≤ 1:=by linarith [Real.log_two_lt_d9]
     nlinarith [hc.1,hlog2,log_nonneg (by norm_num: (1:ℝ)≤ 2)]
 have harg_le: |(s/2).arg|≤ Real.pi/2:=(q12 hz_re).le
 have hpi_re: (-u/2*log (Real.pi:ℂ)).re=-c/2*Real.log Real.pi:=by
   rw [← Complex.ofReal_log pi_pos.le]
   simp [u,mul_re]
 have hlog_pi_le: -c/2*Real.log Real.pi≤ 2:=by
   have hlp0: 0≤ Real.log Real.pi:=log_nonneg (by linarith [pi_gt_three])
   have hlp2: Real.log Real.pi≤ 2:=by
     have: Real.pi≤ Real.exp 2:=by
       have h1: (2:ℝ)^2/2+2+1≤ Real.exp 2:=by
         have:=Real.sum_le_exp_of_nonneg (by norm_num: (0:ℝ)≤ 2) 3
         simp [sum_range_succ,Nat.factorial] at this
         linarith
       linarith [Real.pi_lt_four]
     exact (log_le_log pi_pos this).trans_eq (Real.log_exp 2)
   nlinarith [hc.1,hc.2]
 have hmul_log_re: (u/2*log (s/2)).re =
     c/2*Real.log ‖s/2‖ - v/2*(s/2).arg:=by
   simp [u,mul_re,Complex.log_re,Complex.log_im]
 have hvarg_le: -(v/2*(s/2).arg)≤ 2*|v|:=by
   have h1: -(v/2*(s/2).arg)≤ |v/2*(s/2).arg|:=neg_le_abs _
   rw [abs_mul,abs_div,abs_of_pos (by norm_num: (0:ℝ) < 2)] at h1
   have hpi4: Real.pi/2≤ 4:=by linarith [Real.pi_lt_four]
   nlinarith [h1,harg_le,abs_nonneg v]
 have hinner_re: ((k:ℂ)*(-u/2*log (Real.pi:ℂ) +
     u/2*log (s/2)+∑' n:ℕ,q15 (s/2) (u/2) n)).re ≤
     100+(k:ℝ)*c/2*Real.log t+20*|v|:=by
   have hk_nat: ((k:ℂ)*(-u/2*log (Real.pi:ℂ) +
       u/2*log (s/2)+∑' n:ℕ,q15 (s/2) (u/2) n)).re =
       (k:ℝ)*((-u/2*log (Real.pi:ℂ)).re+(u/2*log (s/2)).re+(∑' n:ℕ,q15 (s/2) (u/2) n).re):=by
     simp [mul_re]
   rw [hk_nat,hpi_re,hmul_log_re]
   have hsum1: -c/2*Real.log Real.pi+(c/2*Real.log ‖s/2‖ - v/2*(s/2).arg) +
       (∑' n:ℕ,q15 (s/2) (u/2) n).re ≤
       14+c/2*Real.log t+4*|v|:=by
     linarith [hlog_pi_le,hlog_re_le,hvarg_le,htsum_le]
   have hk_le: (k:ℝ)≤ 2:=by exact_mod_cast hk
   have hk_nn: (0:ℝ)≤ (k:ℝ):=cast_nonneg k
   have hmul:=mul_le_mul_of_nonneg_left hsum1 hk_nn
   nlinarith [hmul,abs_nonneg v]
 calc Real.exp ((k:ℂ)*(-u/2*log (Real.pi:ℂ) +
         u/2*log (s/2)+∑' n:ℕ,q15 (s/2) (u/2) n)).re
    ≤ Real.exp (100+(k:ℝ)*c/2*Real.log t+20*|v|):=exp_le_exp.mpr hinner_re
   _ = Real.exp 100*Real.exp ((k:ℝ)*c/2*Real.log t)*Real.exp (20*|v|):=by rw [Real.exp_add,Real.exp_add]
   _ = Real.exp 100*t^((k:ℝ)*c/2)*Real.exp (20*|v|):=by rw [Real.rpow_def_of_pos (by linarith),mul_comm ((k:ℝ)*c/2)]
lemma q38 (k:ℕ) (hk: k≤ 2) :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ c∈Set.Icc (-1/4:ℝ) 4,
     ∀ t:ℝ,20≤ t->∀ v:ℝ,t/4≤ |v| ->
     ‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖ ≤
       C*Real.exp (20*|v|):=by
 obtain ⟨C0,hC0,hinv⟩:=q33
 have hcont_gam: ContinuousOn Real.Gamma (Set.Icc (1/16:ℝ) 3):=by
   intro x hx
   exact (Real.differentiableAt_Gamma fun m hm=>by linarith [hx.1,cast_nonneg (α:=ℝ) m]).continuousAt.continuousWithinAt
 obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hcont_gam
 let B:ℝ:=max 1 (Real.pi^(1/2:ℝ)*(|M|+1)*C0)
 refine ⟨B^2,by positivity,fun σ hσ c hc t ht v hv=>?_⟩
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 set u:ℂ:=(c:ℂ)+(v:ℂ)*I
 have hsu_re: ((s+u)/2).re∈Set.Icc (1/16:ℝ) 3:=by
   simp only [s,u,div_ofNat_re,add_re,ofReal_re,
     mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
     sub_self,add_zero,Set.mem_Icc]
   constructor <;> linarith [hσ.1,hσ.2,hc.1,hc.2]
 have hgam_su: ‖Gamma ((s+u)/2)‖≤ |M|+1:=by
   calc ‖Gamma ((s+u)/2)‖≤ Real.Gamma ((s+u)/2).re :=
         q29 (by linarith [hsu_re.1])
     _ ≤ ‖Real.Gamma ((s+u)/2).re‖:=le_abs_self _
     _ ≤ M:=hM _ hsu_re
     _ ≤ |M|+1:=by linarith [le_abs_self M]
 have hpi_su: ‖(Real.pi:ℂ)^(-(s+u)/2)‖≤ Real.pi^(1/2:ℝ):=by
   rw [norm_cpow_eq_rpow_re_of_pos pi_pos]
   have hre: (-(s+u)/2).re=-(σ+c)/2:=by simp [s,u]
   rw [hre]
   exact rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) (by linarith [hσ.1,hc.1])
 have hnorm_su: ‖(s+u).Gammaℝ‖≤ Real.pi^(1/2:ℝ)*(|M|+1):=by
   rw [Gammaℝ_def,norm_mul]
   exact mul_le_mul hpi_su hgam_su (norm_nonneg _) (by positivity)
 have hnorm_s_inv: ‖s.Gammaℝ‖⁻¹≤ C0*Real.exp (Real.pi*t/2):=hinv σ ⟨by linarith [hσ.1],by linarith [hσ.2]⟩ t (by linarith)
 have hbase: ‖(s+u).Gammaℝ/s.Gammaℝ‖≤ B*Real.exp (10*|v|):=by
   rw [norm_div,div_eq_mul_inv]
   have hexp_le: Real.exp (Real.pi*t/2)≤ Real.exp (10*|v|):=by
     apply exp_le_exp.mpr
     have hpi4: Real.pi≤ 4:=Real.pi_lt_four.le
     nlinarith [hv,abs_nonneg v,pi_pos]
   calc ‖(s+u).Gammaℝ‖*‖s.Gammaℝ‖⁻¹
      ≤ (Real.pi^(1/2:ℝ)*(|M|+1))*(C0*Real.exp (Real.pi*t/2)):=mul_le_mul hnorm_su hnorm_s_inv (by positivity) (by positivity)
     _ = (Real.pi^(1/2:ℝ)*(|M|+1)*C0)*Real.exp (Real.pi*t/2):=by ring
     _ ≤ B*Real.exp (10*|v|):=mul_le_mul (le_max_right _ _) hexp_le (exp_pos _).le (by positivity)
 unfold q30
 rw [norm_pow]
 have hB1: 1≤ B:=le_max_left _ _
 have hge1: 1≤ B*Real.exp (10*|v|):=by
   have: 1≤ Real.exp (10*|v|):=Real.one_le_exp (by positivity)
   nlinarith
 calc ‖(s+u).Gammaℝ/s.Gammaℝ‖^k
    ≤ (B*Real.exp (10*|v|))^k:=pow_le_pow_left₀ (norm_nonneg _) hbase k
   _ ≤ (B*Real.exp (10*|v|))^2:=pow_le_pow_right₀ hge1 hk
   _ = B^2*Real.exp (20*|v|):=by
       rw [mul_pow,← Real.exp_nat_mul]
       congr 2
       push_cast
       ring
lemma q39 (k:ℕ) (hk: k≤ 2) :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ c∈Set.Icc (-1/4:ℝ) 4,
     ∀ t:ℝ,20≤ t->∀ v:ℝ,
     let s:ℂ:=(σ:ℂ)+(t:ℂ)*I
     let u:ℂ:=(c:ℂ)+(v:ℂ)*I
     ∃ D:ℂ,HasDerivAt (fun τ:ℝ=>q30 k ((σ:ℂ)+(τ:ℂ)*I) u) D t ∧
       (|v|≤ t/4->‖D‖≤ C*(1+|v|^2)/t*‖q30 k s u‖) ∧
       (t/4≤ |v|->‖D‖≤ C*(1+|v|^2)*‖q30 k s u‖):=by
 refine ⟨4000,by positivity,fun σ hσ c hc t ht v=>?_⟩
 dsimp only
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 set u:ℂ:=(c:ℂ)+(v:ℂ)*I
 refine ⟨q30 k s u*((k:ℂ)*(I/2) *
     (u/2 / (s/2) +
       ∑' n:ℕ,(u/2)*(1 - u/2) /
         ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ))))),
   q36 k (by linarith [hσ.1]) (by linarith [hσ.1,hc.1]),?_,?_⟩
 · intro hv
   have hz_re: 0 < (s/2).re:=by simp [s]; linarith [hσ.1]
   have hzim: (s/2).im=t/2:=by simp [s]
   have hz_im: 2≤ (s/2).im:=by rw [hzim]; linarith
   have hu_norm: ‖u/2‖≤ 2+|v| / 2:=by
     rw [norm_div,norm_ofNat]
     have hle: ‖u‖≤ |c|+|v|:=by
       calc ‖(c:ℂ)+(v:ℂ)*I‖≤ ‖(c:ℂ)‖+‖(v:ℂ)*I‖:=norm_add_le _ _
         _ = |c|+|v|:=by simp [norm_real,norm_eq_abs]
     have hc_abs: |c|≤ 4:=abs_le.mpr ⟨by linarith [hc.1],hc.2⟩
     linarith
   have hw_le: ‖u/2‖≤ (s/2).im/2:=by
     rw [hzim]
     linarith
   have hnorm_z: t/2≤ ‖s/2‖:=by
     have: t/2=|(s/2).im|:=by rw [hzim,abs_of_pos (by linarith)]
     rw [this]
     exact abs_im_le_norm (s/2)
   have hterm1: ‖u/2 / (s/2)‖≤ (4+|v|)/t:=by
     rw [norm_div]
     calc ‖u/2‖ / ‖s/2‖≤ (2+|v| / 2)/(t/2) :=
           div_le_div₀ (by positivity) hu_norm (by linarith) hnorm_z
       _ = (4+|v|)/t:=by ring
   have hterm2:=q27 hz_re hz_im hw_le
   rw [hzim] at hterm2
   have hterm2': 6*‖u/2‖*(1+‖u/2‖)/(t/2)^2≤ 200*(1+|v|^2)/t:=by
     have hsq: ‖u/2‖*(1+‖u/2‖)≤ (2+|v| / 2)*(3+|v| / 2):=by nlinarith [hu_norm,norm_nonneg (u/2)]
     have hlin: (2+|v| / 2)*(3+|v| / 2)≤ 10*(1+|v|^2):=by nlinarith [sq_nonneg (|v| - 1),abs_nonneg v]
     have hnum: 6*‖u/2‖*(1+‖u/2‖)≤ 60*(1+|v|^2):=by nlinarith
     rw [div_le_div_iff₀ (by positivity) (by linarith)]
     have ht2: 20*t≤ t^2:=by nlinarith
     nlinarith [hnum,ht2,sq_nonneg |v|]
   have hsum_le: ‖u/2 / (s/2)+∑' n:ℕ,(u/2)*(1 - u/2) /
       ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))‖ ≤
       300*(1+|v|^2)/t:=by
     calc _ ≤ ‖u/2 / (s/2)‖+‖∑' n:ℕ,(u/2)*(1 - u/2) /
             ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))‖ :=
           norm_add_le _ _
       _ ≤ (4+|v|)/t+200*(1+|v|^2)/t:=add_le_add hterm1 (hterm2.trans hterm2')
       _ ≤ 300*(1+|v|^2)/t:=by
           rw [← add_div]
           gcongr
           nlinarith [sq_nonneg (|v| - 1),abs_nonneg v]
   rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_div,norm_I,norm_ofNat]
   have hk_le: (k:ℝ)≤ 2:=by exact_mod_cast hk
   have hfactor: (k:ℝ)*(1/2)≤ 1:=by linarith
   calc ‖q30 k s u‖*((k:ℝ)*(1/2) *
         ‖u/2 / (s/2)+∑' n:ℕ,(u/2)*(1 - u/2) /
           ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))‖)
      ≤ ‖q30 k s u‖*(1*(300*(1+|v|^2)/t)):=by gcongr
     _ = 300*((1+|v|^2)/t*‖q30 k s u‖):=by ring
     _ ≤ 4000*((1+|v|^2)/t*‖q30 k s u‖):=by
         have: 0≤ (1+|v|^2)/t*‖q30 k s u‖:=by positivity
         linarith
     _ = 4000*(1+|v|^2)/t*‖q30 k s u‖:=by ring
 · intro hv
   have hz_re: 1/16≤ (s/2).re:=by simp [s]; linarith [hσ.1]
   have hzw_re: 1/16≤ (s/2+u/2).re:=by simp [s,u]; linarith [hσ.1,hc.1]
   have hu_norm: ‖u/2‖≤ 2+|v| / 2:=by
     rw [norm_div,norm_ofNat]
     have hle: ‖u‖≤ |c|+|v|:=by
       calc ‖(c:ℂ)+(v:ℂ)*I‖≤ ‖(c:ℂ)‖+‖(v:ℂ)*I‖:=norm_add_le _ _
         _ = |c|+|v|:=by simp [norm_real,norm_eq_abs]
     have hc_abs: |c|≤ 4:=abs_le.mpr ⟨by linarith [hc.1],hc.2⟩
     linarith
   have hnorm_z: (1:ℝ)≤ ‖s/2‖:=by
     have: t/2=|(s/2).im|:=by simp [s,abs_of_pos (by linarith: 0 < t/2)]
     have h1: t/2≤ ‖s/2‖:=by rw [this]; exact abs_im_le_norm _
     linarith
   have hterm1: ‖u/2 / (s/2)‖≤ 2+|v| / 2:=by
     rw [norm_div]
     exact (div_le_self (norm_nonneg _) hnorm_z).trans hu_norm
   have hterm2:=q28 hz_re hzw_re
   have hquad: 512*‖u/2‖*(1+‖u/2‖)≤ 3500*(1+|v|^2):=by
     have h1: ‖u/2‖*(1+‖u/2‖)≤ (2+|v| / 2)*(3+|v| / 2):=by nlinarith [hu_norm,norm_nonneg (u/2)]
     have h2: (2+|v| / 2)*(3+|v| / 2)≤ 6.5*(1+|v|^2):=by nlinarith [sq_nonneg (|v| - 1),abs_nonneg v]
     nlinarith
   have hsum_le: ‖u/2 / (s/2)+∑' n:ℕ,(u/2)*(1 - u/2) /
       ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))‖ ≤
       4000*(1+|v|^2):=by
     calc _ ≤ ‖u/2 / (s/2)‖+‖∑' n:ℕ,(u/2)*(1 - u/2) /
             ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))‖ :=
           norm_add_le _ _
       _ ≤ (2+|v| / 2)+3500*(1+|v|^2):=add_le_add hterm1 (hterm2.trans hquad)
       _ ≤ 4000*(1+|v|^2):=by nlinarith [sq_nonneg (|v| - 1),abs_nonneg v]
   rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_div,norm_I,norm_ofNat]
   have hk_le: (k:ℝ)≤ 2:=by exact_mod_cast hk
   have hfactor: (k:ℝ)*(1/2)≤ 1:=by linarith
   calc ‖q30 k s u‖*((k:ℝ)*(1/2) *
         ‖u/2 / (s/2)+∑' n:ℕ,(u/2)*(1 - u/2) /
           ((s/2+(n:ℂ))*(s/2+(n:ℂ)+1)*(s/2+u/2+(n:ℂ)))‖)
      ≤ ‖q30 k s u‖*(1*(4000*(1+|v|^2))):=by gcongr
     _ = 4000*(1+|v|^2)*‖q30 k s u‖:=by ring
end KSGamma

namespace KSMVT
open Complex
open Real (rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
lemma q40 (T α:ℝ) (hT: 0 < T) :
   ∫ t:ℝ,exp (-(((t - 3*T/2)/T)^2:ℝ):ℂ)*exp (I*(α:ℂ)*(t:ℂ)) =
   ((Real.sqrt Real.pi*T*Real.exp (-(α^2*T^2/4)):ℝ):ℂ)*exp (I*(α:ℂ)*((3*T/2:ℝ):ℂ)):=by
 have hshift:=integral_add_right_eq_self (μ:=volume)
   (fun t:ℝ=>exp (-(((t - 3*T/2)/T)^2:ℝ):ℂ)*exp (I*(α:ℂ)*(t:ℂ))) (3*T/2)
 rw [← hshift]
 have heq: (fun x:ℝ=>exp (-(((x+3*T/2 - 3*T/2)/T)^2:ℝ):ℂ) *
     exp (I*(α:ℂ)*((x+3*T/2:ℝ):ℂ))) =
     fun x: ℝ =>
       (exp (I*(α:ℂ)*(x:ℂ))*exp (-((1/T^2:ℝ):ℂ)*(x:ℂ)^2)) *
       exp (I*(α:ℂ)*((3*T/2:ℝ):ℂ)):=by
   ext x
   have h1: x+3*T/2 - 3*T/2=x:=by ring
   rw [h1]
   have h2: (-((x/T)^2:ℝ):ℂ)=-((1/T^2:ℝ):ℂ)*(x:ℂ)^2:=by push_cast; ring
   have h3: I*(α:ℂ)*((x+3*T/2:ℝ):ℂ) =
       I*(α:ℂ)*(x:ℂ)+I*(α:ℂ)*((3*T/2:ℝ):ℂ):=by
     push_cast; ring
   rw [h2,h3,Complex.exp_add]
   ring
 rw [heq,integral_mul_const]
 have hb_re: 0 < (((1/T^2:ℝ):ℂ)).re:=by
   simp only [ofReal_re]
   positivity
 have hfg:=fourierIntegral_gaussian hb_re (α:ℂ)
 rw [hfg]
 congr 1
 have hpi_div: ((Real.pi:ℂ)/((1/T^2:ℝ):ℂ))^((1:ℂ)/2) =
     ((Real.sqrt Real.pi*T:ℝ):ℂ):=by
   have hval: (Real.pi:ℂ)/((1/T^2:ℝ):ℂ)=((Real.pi*T^2:ℝ):ℂ):=by
     push_cast
     field_simp [hT.ne']
   have hhalf_c: ((1:ℂ)/2)=(((1/2:ℝ):ℂ)):=by push_cast; rfl
   rw [hval,hhalf_c,← ofReal_cpow (by positivity)]
   congr 1
   rw [← Real.sqrt_eq_rpow,sqrt_mul pi_pos.le,sqrt_sq hT.le]
 have hexp_eq: exp (-(α:ℂ)^2/(4*((1/T^2:ℝ):ℂ))) =
     ((Real.exp (-(α^2*T^2/4)):ℝ):ℂ):=by
   rw [Complex.ofReal_exp]
   congr 1
   push_cast
   field_simp [hT.ne']
 rw [hpi_div,hexp_eq,← ofReal_mul]
lemma q41 (a:ℝ) (ha: 0 < a) (M:ℕ) :
   ∑ d∈Icc 1 M,Real.exp (-a*(d:ℝ)^2)≤ Real.sqrt Real.pi/(2*Real.sqrt a):=by
 have hle_int: ∀ d:ℕ,1≤ d ->
     Real.exp (-a*(d:ℝ)^2)≤ ∫ x in ((d - 1:ℕ):ℝ)..(d:ℝ),Real.exp (-a*x^2):=by
   intro d hd
   have hcont: Continuous (fun x:ℝ=>Real.exp (-a*x^2)):=by continuity
   have hsub: ((d - 1:ℕ):ℝ)≤ (d:ℝ):=by exact_mod_cast Nat.sub_le d 1
   have hmono: ∀ x∈Set.Icc ((d - 1:ℕ):ℝ) (d:ℝ),
       Real.exp (-a*(d:ℝ)^2)≤ Real.exp (-a*x^2):=by
     intro x hx
     apply exp_le_exp.mpr
     have hx0: 0≤ x:=le_trans (cast_nonneg _) hx.1
     have hsq: x^2≤ (d:ℝ)^2:=by nlinarith [hx.2]
     nlinarith [ha,hsq]
   have hint:=intervalIntegral.integral_mono_on (μ:=volume) hsub
     intervalIntegrable_const (hcont.intervalIntegrable _ _) hmono
   simp only [intervalIntegral.integral_const,smul_eq_mul] at hint
   have hlen: (d:ℝ) - ((d - 1:ℕ):ℝ)=1:=by rw [Nat.cast_sub hd,cast_one]; ring
   rwa [hlen,one_mul] at hint
 have hsum_int: ∑ d∈Icc 1 M,
     ∫ x in ((d - 1:ℕ):ℝ)..(d:ℝ),Real.exp (-a*x^2) =
     ∫ x in (0:ℝ)..(M:ℝ),Real.exp (-a*x^2):=by
   induction M with
   | zero=>simp
   | succ M ih =>
     have hsplit: Icc 1 (M+1)=insert (M+1) (Icc 1 M):=by ext x; simp only [mem_Icc,Finset.mem_insert]; omega
     rw [hsplit,Finset.sum_insert (by simp),ih,add_comm]
     have hsub: M+1 - 1=M:=by omega
     rw [hsub]
     exact intervalIntegral.integral_add_adjacent_intervals
       ((by continuity: Continuous (fun x:ℝ=>Real.exp (-a*x^2))).intervalIntegrable _ _)
       ((by continuity: Continuous (fun x:ℝ=>Real.exp (-a*x^2))).intervalIntegrable _ _)
 have hle_M: ∑ d∈Icc 1 M,Real.exp (-a*(d:ℝ)^2) ≤
     ∫ x in (0:ℝ)..(M:ℝ),Real.exp (-a*x^2):=by
   rw [← hsum_int]
   exact sum_le_sum fun d hd=>hle_int d (mem_Icc.mp hd).1
 have hhalf: 2*∫ x in (0:ℝ)..(M:ℝ),Real.exp (-a*x^2) ≤
     Real.sqrt Real.pi/Real.sqrt a:=by
   have hcont: Continuous (fun x:ℝ=>Real.exp (-a*x^2)):=by continuity
   have hneg: ∫ x in (-(M:ℝ))..(0:ℝ),Real.exp (-a*x^2) =
       ∫ x in (0:ℝ)..(M:ℝ),Real.exp (-a*x^2):=by
     have h1:=intervalIntegral.integral_comp_neg (a:=-(M:ℝ)) (b:=(0:ℝ))
       (f:=fun x:ℝ=>Real.exp (-a*x^2))
     simpa only [neg_sq,neg_zero,neg_neg] using h1
   have hsum2: 2*∫ x in (0:ℝ)..(M:ℝ),Real.exp (-a*x^2) =
       ∫ x in (-(M:ℝ))..(M:ℝ),Real.exp (-a*x^2):=by
     have hadj:=intervalIntegral.integral_add_adjacent_intervals
       (hcont.intervalIntegrable (μ:=volume) (-(M:ℝ)) 0)
       (hcont.intervalIntegrable (μ:=volume) 0 (M:ℝ))
     linarith [hneg,hadj]
   rw [hsum2,intervalIntegral.integral_of_le (by linarith [cast_nonneg (α:=ℝ) M])]
   have hle:=setIntegral_le_integral (s:=Set.Ioc (-(M:ℝ)) (M:ℝ))
     (integrable_exp_neg_mul_sq ha) (Eventually.of_forall fun _=>(exp_pos _).le)
   rw [integral_gaussian a,Real.sqrt_div pi_pos.le] at hle
   exact hle
 have hdiv2: ∫ x in (0:ℝ)..(M:ℝ),Real.exp (-a*x^2) ≤
     Real.sqrt Real.pi/(2*Real.sqrt a):=by
   have h2: Real.sqrt Real.pi/(2*Real.sqrt a)=(Real.sqrt Real.pi/Real.sqrt a)/2:=by ring
   rw [h2]
   linarith [hhalf]
 exact hle_M.trans hdiv2
lemma q42 {n m: ℕ} (hn: 1≤ n) (hm: 1≤ m) (hmn: m≤ 2*n) :
   |(m:ℝ) - (n:ℝ)| / (2*(n:ℝ))≤ |Real.log ((m:ℝ)/(n:ℝ))|:=by
 have hn_pos: (0:ℝ) < n:=by positivity
 have hm_pos: (0:ℝ) < m:=by positivity
 have h2n_pos: (0:ℝ) < 2*n:=by positivity
 rcases le_total m n with hle | hle
 · have hleR: (m:ℝ)≤ (n:ℝ):=by exact_mod_cast hle
   have h1: (n:ℝ) - (m:ℝ)≤ (n:ℝ)*Real.log ((n:ℝ)/(m:ℝ)):=by
     have hsub:=Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
     rw [inv_div] at hsub
     have hmul:=mul_le_mul_of_nonneg_left hsub hn_pos.le
     have halg: (n:ℝ)*(1 - (m:ℝ)/(n:ℝ))=(n:ℝ) - (m:ℝ):=by field_simp [hn_pos.ne']
     rwa [halg] at hmul
   have hlog_neg: Real.log ((m:ℝ)/(n:ℝ))=-Real.log ((n:ℝ)/(m:ℝ)):=by rw [Real.log_div hm_pos.ne' hn_pos.ne',Real.log_div hn_pos.ne' hm_pos.ne']; ring
   rw [hlog_neg,abs_neg,abs_of_nonneg (log_nonneg ((one_le_div hm_pos).mpr hleR)),abs_of_nonpos (by linarith),neg_sub]
   rw [div_le_iff₀ h2n_pos]
   nlinarith [log_nonneg ((one_le_div hm_pos).mpr hleR)]
 · have hleR: (n:ℝ)≤ (m:ℝ):=by exact_mod_cast hle
   have h2nR: (m:ℝ)≤ 2*(n:ℝ):=by exact_mod_cast hmn
   have h1: (m:ℝ) - (n:ℝ)≤ (m:ℝ)*Real.log ((m:ℝ)/(n:ℝ)):=by
     have hsub:=Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hn_pos)
     rw [inv_div] at hsub
     have hmul:=mul_le_mul_of_nonneg_left hsub hm_pos.le
     have halg: (m:ℝ)*(1 - (n:ℝ)/(m:ℝ))=(m:ℝ) - (n:ℝ):=by field_simp [hm_pos.ne']
     rwa [halg] at hmul
   rw [abs_of_nonneg (log_nonneg ((one_le_div hn_pos).mpr hleR)),abs_of_nonneg (by linarith)]
   rw [div_le_iff₀ h2n_pos]
   nlinarith [log_nonneg ((one_le_div hn_pos).mpr hleR)]
lemma q43 {T: ℝ} (hT: 10≤ T) (S: Finset ℕ) (hS: ∀ n∈S,1≤ n)
   (a:ℕ->ℂ) :
   ∫ t in T..(2*T),‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     100*∑ n∈S,‖a n‖^2*(T+(n:ℝ)):=by
 have hT_pos: 0 < T:=by linarith
 have hle_gauss: ∫ t in T..(2*T),‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     Real.exp (1/4)*∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2)*‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2:=by
   have hcont_sum: Continuous (fun t:ℝ=>‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2):=by
     have h1: Continuous (fun t:ℝ=>∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)):=by
       refine continuous_finsetSum S fun n hn=>Continuous.mul continuous_const ?_
       have hn0: (n:ℂ)≠0:=by exact_mod_cast (show n≠0 by have:=hS n hn; omega)
       have hcpow: (fun t:ℝ=>(n:ℂ)^(-(t:ℂ)*I)) =
           fun t:ℝ=>exp (log (n:ℂ)*(-(t:ℂ)*I)):=by
         ext t; exact cpow_def_of_ne_zero hn0 _
       rw [hcpow]
       fun_prop
     exact h1.norm.pow 2
   have hbdd_sum: ∀ t:ℝ,‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
       (∑ n∈S,‖a n‖)^2:=by
     intro t
     have h1: ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖≤ ∑ n∈S,‖a n‖:=by
       calc ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖
          ≤ ∑ n∈S,‖a n*(n:ℂ)^(-(t:ℂ)*I)‖:=norm_sum_le _ _
         _ = ∑ n∈S,‖a n‖:=by
             refine sum_congr rfl fun n hn=>?_
             have hn_pos: (0:ℝ) < n:=by exact_mod_cast hS n hn
             rw [norm_mul,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]
             simp
     exact pow_le_pow_left₀ (norm_nonneg _) h1 2
   have hint_g: Integrable (fun t:ℝ=>Real.exp (-((t - 3*T/2)/T)^2)):=by
     have h1: Integrable (fun x:ℝ=>Real.exp (-(1/T^2)*x^2)):=integrable_exp_neg_mul_sq (by positivity)
     have h2:=h1.comp_sub_right (3*T/2)
     refine h2.congr (Eventually.of_forall fun t=>?_)
     dsimp only; congr 1; ring
   have hint_prod: Integrable (fun t:ℝ=>Real.exp (-((t - 3*T/2)/T)^2) *
       ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2):=by
     refine Integrable.mono' (hint_g.mul_const ((∑ n∈S,‖a n‖)^2))
       (((by continuity: Continuous fun t:ℝ=>Real.exp (-((t - 3*T/2)/T)^2)).mul
         hcont_sum).aestronglyMeasurable) (Eventually.of_forall fun t=>?_)
     rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
     exact mul_le_mul_of_nonneg_left (hbdd_sum t) (exp_pos _).le
   rw [intervalIntegral.integral_of_le (by linarith: T≤ 2*T)]
   have hpt: ∀ t∈Set.Ioc T (2*T),
       ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
       Real.exp (1/4)*(Real.exp (-((t - 3*T/2)/T)^2)*‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2):=by
     intro t ht
     have hsq: ((t - 3*T/2)/T)^2≤ 1/4:=by
       rw [div_pow,div_le_iff₀ (by positivity)]
       nlinarith [ht.1,ht.2]
     have hge1: 1≤ Real.exp (1/4)*Real.exp (-((t - 3*T/2)/T)^2):=by
       rw [← Real.exp_add]
       exact Real.one_le_exp (by linarith)
     rw [← mul_assoc]
     exact le_mul_of_one_le_left (sq_nonneg _) hge1
   calc ∫ t in Set.Ioc T (2*T),‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2
      ≤ ∫ t in Set.Ioc T (2*T),Real.exp (1/4)*(Real.exp (-((t - 3*T/2)/T)^2) *
           ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2) :=
         setIntegral_mono_on (hcont_sum.integrableOn_Ioc)
           (hint_prod.const_mul _).integrableOn measurableSet_Ioc hpt
     _ = Real.exp (1/4)*∫ t in Set.Ioc T (2*T),Real.exp (-((t - 3*T/2)/T)^2) *
           ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 :=
         integral_const_mul _ _
     _ ≤ Real.exp (1/4)*∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2) *
           ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 :=
         mul_le_mul_of_nonneg_left
           (setIntegral_le_integral (s:=Set.Ioc T (2*T)) hint_prod
             (Eventually.of_forall fun t=>mul_nonneg (exp_pos _).le (sq_nonneg _)))
           (exp_pos _).le
 have hexpand: ∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2) *
       ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     Real.sqrt Real.pi*T*∑ n∈S,‖a n‖^2*∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):=by
   have hterm_int: ∀ n∈S,∀ m∈S,
       Integrable (fun t: ℝ =>
         (a n*starRingEnd ℂ (a m)) *
           (exp (-(((t - 3*T/2)/T)^2:ℝ):ℂ)*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)))):=by
     intro n hn m hm
     have hg: Integrable (fun t:ℝ=>Real.exp (-((t - 3*T/2)/T)^2)):=by
       have h1:=(integrable_exp_neg_mul_sq (show 0 < 1/T^2 by positivity)).comp_sub_right (3*T/2)
       exact h1.congr (Eventually.of_forall fun t=>by dsimp only; congr 1; ring)
     refine Integrable.mono' (hg.const_mul ‖a n*starRingEnd ℂ (a m)‖) ?_
       (Eventually.of_forall fun t=>?_)
     · exact Continuous.aestronglyMeasurable (by fun_prop)
     · rw [norm_mul,norm_mul,norm_mul,norm_exp,norm_exp]
       have hre1: (-(((t - 3*T/2)/T)^2:ℝ):ℂ).re=-((t - 3*T/2)/T)^2:=by rw [Complex.neg_re,ofReal_re]
       have hre0: (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)).re=0:=by simp
       rw [hre1,hre0,Real.exp_zero,mul_one]
   have hsq_eq: ∀ t:ℝ,
       ((Real.exp (-((t - 3*T/2)/T)^2)*‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) =
       ∑ n∈S,∑ m∈S,
         (a n*starRingEnd ℂ (a m)) *
           (exp (-(((t - 3*T/2)/T)^2:ℝ):ℂ)*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ))):=by
     intro t
     have hnormsq: ((‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) =
         (∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I))*starRingEnd ℂ (∑ m∈S,a m*(m:ℂ)^(-(t:ℂ)*I)):=by
       rw [mul_conj,normSq_eq_norm_sq]
     rw [ofReal_mul,hnormsq,map_sum,sum_mul,mul_sum]
     refine sum_congr rfl fun n hn=>?_
     rw [mul_sum,mul_sum]
     refine sum_congr rfl fun m hm=>?_
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hS n hn
     have hm_pos: (0:ℝ) < m:=by exact_mod_cast hS m hm
     have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
     have hm0: (m:ℂ)≠0:=by exact_mod_cast hm_pos.ne'
     have hcpow_n: (n:ℂ)^(-(t:ℂ)*I) =
         exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ)):=by
       rw [cpow_def_of_ne_zero hn0,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,← Complex.ofReal_log hn_pos.le]
       ring
     have hcpow_m: starRingEnd ℂ ((m:ℂ)^(-(t:ℂ)*I)) =
         exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ)):=by
       rw [cpow_def_of_ne_zero hm0,show (m:ℂ)=(((m:ℝ):ℂ)) by push_cast; rfl,← Complex.ofReal_log hm_pos.le,← Complex.exp_conj]
       congr 1
       simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
       ring
     rw [map_mul,hcpow_n,hcpow_m,Complex.ofReal_exp,ofReal_neg]
     have hprod_exp: exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ)) *
         exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ)) =
         exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)):=by
       rw [← Complex.exp_add,Real.log_div hm_pos.ne' hn_pos.ne']
       congr 1; push_cast; ring
     calc exp (-(((t - 3*T/2)/T)^2:ℝ):ℂ) *
           (a n*exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ))*(starRingEnd ℂ (a m)*exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ))))
        =(a n*starRingEnd ℂ (a m)) *
             (exp (-(((t - 3*T/2)/T)^2:ℝ):ℂ) *
               (exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ))*exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ)))):=by ring
       _ = _:=by rw [hprod_exp]
   have hint_eq: ((∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2) *
         ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) =
       ∑ n∈S,∑ m∈S,(a n*starRingEnd ℂ (a m)) *
         (((Real.sqrt Real.pi*T*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):ℝ):ℂ)*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*((3*T/2:ℝ):ℂ))):=by
     rw [← Complex.ofRealCLM_apply,← Complex.ofRealCLM.integral_comp_comm]
     · simp_rw [Complex.ofRealCLM_apply,hsq_eq]
       rw [integral_finsetSum S fun n hn=>integrable_finsetSum S fun m hm=>hterm_int n hn m hm]
       refine sum_congr rfl fun n hn=>?_
       rw [integral_finsetSum S fun m hm=>hterm_int n hn m hm]
       refine sum_congr rfl fun m hm=>?_
       rw [integral_const_mul,q40 T _ hT_pos]
     · have hint_sum: Integrable (fun t: ℝ =>
           ((Real.exp (-((t - 3*T/2)/T)^2)*‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ)):=by
         simp_rw [hsq_eq]
         exact integrable_finsetSum S fun n hn=>integrable_finsetSum S fun m hm=>hterm_int n hn m hm
       exact (Complex.reCLM.integrable_comp hint_sum).congr
         (Eventually.of_forall fun t=>by simp only [Complex.reCLM_apply,ofReal_re])
   have hnn: 0≤ ∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2) *
       ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 :=
     integral_nonneg fun t=>mul_nonneg (exp_pos _).le (sq_nonneg _)
   have hnorm_lhs: ∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2) *
       ‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2 =
       ‖((∫ t:ℝ,Real.exp (-((t - 3*T/2)/T)^2)*‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ)‖:=by
     rw [norm_real,norm_of_nonneg hnn]
   rw [hnorm_lhs,hint_eq]
   calc ‖∑ n∈S,∑ m∈S,(a n*starRingEnd ℂ (a m)) *
           (((Real.sqrt Real.pi*T*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):ℝ):ℂ)*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*((3*T/2:ℝ):ℂ)))‖
      ≤ ∑ n∈S,∑ m∈S,
           ‖(a n*starRingEnd ℂ (a m)) *
             (((Real.sqrt Real.pi*T*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):ℝ):ℂ)*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*((3*T/2:ℝ):ℂ)))‖:=by
         exact (norm_sum_le _ _).trans (sum_le_sum fun n _=>norm_sum_le _ _)
     _ = Real.sqrt Real.pi*T*∑ n∈S,∑ m∈S,
           (‖a n‖*‖a m‖)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):=by
         rw [mul_sum]
         refine sum_congr rfl fun n _=>?_
         rw [mul_sum]
         refine sum_congr rfl fun m _=>?_
         rw [norm_mul,norm_mul,norm_conj,norm_mul,norm_real,norm_of_nonneg (by positivity),norm_exp]
         have hre0: (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*((3*T/2:ℝ):ℂ)).re=0:=by simp
         rw [hre0,Real.exp_zero,mul_one]
         ring
     _ ≤ Real.sqrt Real.pi*T*∑ n∈S,∑ m∈S,
           ((‖a n‖^2+‖a m‖^2)/2)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):=by
         gcongr with n _ m _
         nlinarith [sq_nonneg (‖a n‖ - ‖a m‖)]
     _ = Real.sqrt Real.pi*T*∑ n∈S,‖a n‖^2 *
           ∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):=by
         congr 1
         have hsym: ∀ n∈S,∀ m∈S,
             Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) =
             Real.exp (-(Real.log ((n:ℝ)/(m:ℝ))^2*T^2/4)):=by
           intro n hn m hm
           have hn_pos: (0:ℝ) < n:=by exact_mod_cast hS n hn
           have hm_pos: (0:ℝ) < m:=by exact_mod_cast hS m hm
           congr 2
           rw [Real.log_div hm_pos.ne' hn_pos.ne',Real.log_div hn_pos.ne' hm_pos.ne']
           ring
         have hsplit: ∑ n∈S,∑ m∈S,
             ((‖a n‖^2+‖a m‖^2)/2)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) =
             (∑ n∈S,∑ m∈S,(‖a n‖^2/2)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))) +
             (∑ n∈S,∑ m∈S,(‖a m‖^2/2)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))):=by
           rw [← sum_add_distrib]
           refine sum_congr rfl fun n _=>?_
           rw [← sum_add_distrib]
           refine sum_congr rfl fun m _=>by ring
         rw [hsplit]
         have hswap: ∑ n∈S,∑ m∈S,
             (‖a m‖^2/2)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) =
             ∑ n∈S,∑ m∈S,
             (‖a n‖^2/2)*Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)):=by
           rw [sum_comm]
           refine sum_congr rfl fun n hn=>sum_congr rfl fun m hm=>?_
           rw [hsym m hm n hn]
         rw [hswap,← sum_add_distrib]
         refine sum_congr rfl fun n _=>?_
         rw [← sum_add_distrib,mul_sum]
         refine sum_congr rfl fun m _=>by ring
 have hinner_bound: ∀ n∈S,
     T*∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) ≤
       35*(T+(n:ℝ)):=by
   intro n hn
   have hn1: 1≤ n:=hS n hn
   have hn_pos: (0:ℝ) < n:=by positivity
   let S1:=S.filter (fun m=>m=n)
   let S2:=S.filter (fun m=>m≠n∧m≤ 2*n)
   let S3:=S.filter (fun m=>2*n < m)
   have hpart: ∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) =
       (∑ m∈S1,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))) +
       (∑ m∈S2,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))) +
       (∑ m∈S3,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))):=by
     have hd12: Disjoint S1 S2:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2.1 h1
     have hd123: Disjoint (S1 ∪ S2) S3:=by
       rw [Finset.disjoint_left]
       intro m hm12 hm3
       simp only [S1,S2,S3,Finset.mem_union,mem_filter] at hm12 hm3
       rcases hm12 with ⟨_,rfl⟩ | ⟨_,_,hle⟩ <;> omega
     have hunion: S1 ∪ S2 ∪ S3=S:=by
       ext m; simp only [S1,S2,S3,Finset.mem_union,mem_filter]
       constructor
       · rintro ((⟨hm,_⟩ | ⟨hm,_⟩) | ⟨hm,_⟩) <;> exact hm
       · intro hm
         by_cases h1: m=n
         · exact Or.inl (Or.inl ⟨hm,h1⟩)
         · by_cases h2: m≤ 2*n
           · exact Or.inl (Or.inr ⟨hm,h1,h2⟩)
           · exact Or.inr ⟨hm,by omega⟩
     rw [← sum_union hd12,← sum_union hd123,hunion]
   have hS1: ∑ m∈S1,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))≤ 1:=by
     have hsub: S1 ⊆ {n}:=fun m hm=>by simp [S1] at hm; simp [hm.2]
     calc _ ≤ ∑ m∈({n}: Finset ℕ),Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) :=
           sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>(exp_pos _).le
       _ = 1:=by simp [div_self hn_pos.ne']
   have hS2: ∑ m∈S2,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) ≤
       8*(n:ℝ)/T:=by
     set a0:ℝ:=T^2/(16*(n:ℝ)^2)
     have ha0: 0 < a0:=by positivity
     have hterm: ∀ m∈S2,
         Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) ≤
           Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2):=by
       intro m hm
       have hmS: m∈S:=(mem_filter.mp hm).1
       have hmn: m≤ 2*n:=(mem_filter.mp hm).2.2
       have hlb:=q42 hn1 (hS m hmS) hmn
       have hsq: (((m:ℝ) - (n:ℝ))/(2*(n:ℝ)))^2≤ Real.log ((m:ℝ)/(n:ℝ))^2:=by
         have h1:=pow_le_pow_left₀ (by positivity) hlb 2
         rw [div_pow,sq_abs,sq_abs] at h1
         rwa [div_pow]
       have habs: ((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2=((m:ℝ) - (n:ℝ))^2:=by
         rcases le_total m n with hle | hle
         · have hnat: Int.natAbs ((m:ℤ) - (n:ℤ))=n - m:=by omega
           rw [hnat,Nat.cast_sub hle]; ring
         · have hnat: Int.natAbs ((m:ℤ) - (n:ℤ))=m - n:=by omega
           rw [hnat,Nat.cast_sub hle]
       apply exp_le_exp.mpr
       rw [habs]
       have heq: -a0*((m:ℝ) - (n:ℝ))^2=-((((m:ℝ) - (n:ℝ))/(2*(n:ℝ)))^2*T^2/4):=by dsimp [a0]; ring
       rw [heq]
       nlinarith [hsq,sq_nonneg T]
     let S2L:=S2.filter (fun m=>m < n)
     let S2R:=S2.filter (fun m=>n < m)
     have hdisj: Disjoint S2L S2R:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega
     have hunion: S2L ∪ S2R=S2:=by
       ext m; simp only [S2L,S2R,S2,Finset.mem_union,mem_filter]
       constructor
       · rintro (⟨hm,_⟩ | ⟨hm,_⟩) <;> exact hm
       · intro hm; by_cases hlt: m < n
         · exact Or.inl ⟨hm,hlt⟩
         · exact Or.inr ⟨hm,by omega⟩
     have hL: ∑ m∈S2L,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2) ≤
         ∑ d∈Icc 1 n,Real.exp (-a0*(d:ℝ)^2):=by
       have hinj: Set.InjOn (fun m:ℕ=>n - m) (S2L: Set ℕ):=by
         intro x hx y hy hxy
         dsimp only at hxy
         simp only [Finset.mem_coe,S2L,mem_filter] at hx hy
         omega
       have himg: S2L.image (fun m=>n - m) ⊆ Icc 1 n:=by
         intro d hd
         rcases Finset.mem_image.mp hd with ⟨m,hm,rfl⟩
         simp only [S2L,mem_filter] at hm
         simp only [mem_Icc]
         omega
       have heq_sum: ∑ m∈S2L,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2) =
           ∑ d∈S2L.image (fun m=>n - m),Real.exp (-a0*(d:ℝ)^2):=by
         rw [Finset.sum_image (fun x hx y hy hxy=>hinj hx hy hxy)]
         refine sum_congr rfl fun m hm=>?_
         simp only [S2L,mem_filter] at hm
         have habs: Int.natAbs ((m:ℤ) - (n:ℤ))=n - m:=by omega
         rw [habs]
       rw [heq_sum]
       exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _=>(exp_pos _).le
     have hR: ∑ m∈S2R,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2) ≤
         ∑ d∈Icc 1 n,Real.exp (-a0*(d:ℝ)^2):=by
       have hinj: Set.InjOn (fun m:ℕ=>m - n) (S2R: Set ℕ):=by
         intro x hx y hy hxy
         dsimp only at hxy
         simp only [Finset.mem_coe,S2R,mem_filter] at hx hy
         omega
       have himg: S2R.image (fun m=>m - n) ⊆ Icc 1 n:=by
         intro d hd
         rcases Finset.mem_image.mp hd with ⟨m,hm,rfl⟩
         simp only [S2R,S2,mem_filter] at hm
         simp only [mem_Icc]
         omega
       have heq_sum: ∑ m∈S2R,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2) =
           ∑ d∈S2R.image (fun m=>m - n),Real.exp (-a0*(d:ℝ)^2):=by
         rw [Finset.sum_image (fun x hx y hy hxy=>hinj hx hy hxy)]
         refine sum_congr rfl fun m hm=>?_
         simp only [S2R,mem_filter] at hm
         have habs: Int.natAbs ((m:ℤ) - (n:ℤ))=m - n:=by omega
         rw [habs]
       rw [heq_sum]
       exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _=>(exp_pos _).le
     have hgauss_sum:=q41 a0 ha0 n
     have hsqrt_a0: Real.sqrt a0=T/(4*(n:ℝ)):=by
       dsimp [a0]
       rw [Real.sqrt_div (sq_nonneg T),sqrt_sq hT_pos.le,
         show 16*(n:ℝ)^2=(4*(n:ℝ))^2 by ring,
         sqrt_sq (by positivity)]
     have hsqrt_pi: Real.sqrt Real.pi≤ 2:=by
       calc Real.sqrt Real.pi≤ Real.sqrt 4:=sqrt_le_sqrt Real.pi_lt_four.le
         _ = 2:=by norm_num
     calc ∑ m∈S2,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))
        ≤ ∑ m∈S2,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2):=sum_le_sum hterm
       _ = (∑ m∈S2L,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2)) +
           (∑ m∈S2R,Real.exp (-a0*((Int.natAbs ((m:ℤ) - (n:ℤ)):ℕ):ℝ)^2)):=by
           rw [← sum_union hdisj,hunion]
       _ ≤ 2*∑ d∈Icc 1 n,Real.exp (-a0*(d:ℝ)^2):=by linarith [hL,hR]
       _ ≤ 2*(Real.sqrt Real.pi/(2*Real.sqrt a0)):=by gcongr
       _ = Real.sqrt Real.pi*(4*(n:ℝ)/T):=by rw [hsqrt_a0]; field_simp [hT_pos.ne',hn_pos.ne']
       _ ≤ 2*(4*(n:ℝ)/T):=by gcongr
       _ = 8*(n:ℝ)/T:=by ring
   have hS3: ∑ m∈S3,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) ≤
       4*(n:ℝ)/T:=by
     have hterm3: ∀ m∈S3,
         Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) ≤
           (4*(n:ℝ)^2/T)*(1/((m:ℝ)*((m:ℝ) - 1))):=by
       intro m hm
       have hm2n: 2*n < m:=(mem_filter.mp hm).2
       have hm_pos: (0:ℝ) < m:=by
         have: 1≤ m:=by omega
         positivity
       have hratio2: (2:ℝ)≤ (m:ℝ)/(n:ℝ):=by
         rw [le_div_iff₀ hn_pos]
         have: (2*n:ℝ)≤ m:=by exact_mod_cast hm2n.le
         linarith
       have hlog_ge: (1/2:ℝ)≤ Real.log ((m:ℝ)/(n:ℝ)):=by
         have h1: Real.log 2≤ Real.log ((m:ℝ)/(n:ℝ)):=log_le_log (by norm_num) hratio2
         linarith [Real.log_two_gt_d9]
       have hexp_le: -(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4) ≤
           -(T^2/32) - 2*Real.log ((m:ℝ)/(n:ℝ)):=by
         have hsq: (1/4:ℝ)≤ Real.log ((m:ℝ)/(n:ℝ))^2:=by nlinarith
         have hpart1: T^2/32≤ Real.log ((m:ℝ)/(n:ℝ))^2*T^2/8:=by nlinarith
         have hpart2: 2*Real.log ((m:ℝ)/(n:ℝ)) ≤
             Real.log ((m:ℝ)/(n:ℝ))^2*T^2/8:=by
           have hT2: 100≤ T^2:=by nlinarith
           have h1: 16≤ Real.log ((m:ℝ)/(n:ℝ))*T^2:=by nlinarith
           nlinarith [hlog_ge]
         linarith
       have hexp_T: Real.exp (-(T^2/32))≤ 4/T:=by
         rw [Real.exp_neg,← one_div]
         have h1: T^2/32+1≤ Real.exp (T^2/32):=Real.add_one_le_exp _
         have h2: T/4≤ Real.exp (T^2/32):=by nlinarith [hT]
         calc (1:ℝ)/Real.exp (T^2/32)≤ 1/(T/4) :=
               one_div_le_one_div_of_le (by linarith) h2
           _ = 4/T:=by ring
       have hexp_mn: Real.exp (-(2*Real.log ((m:ℝ)/(n:ℝ))))=(n:ℝ)^2/(m:ℝ)^2:=by
         rw [Real.exp_neg,show 2*Real.log ((m:ℝ)/(n:ℝ))=Real.log (((m:ℝ)/(n:ℝ))^2) by rw [log_pow]; ring,Real.exp_log (by positivity),div_pow,inv_div]
       have hm_sub: (m:ℝ)*((m:ℝ) - 1)≤ (m:ℝ)^2:=by nlinarith
       have hm1_pos: (0:ℝ) < (m:ℝ) - 1:=by
         have: (2:ℝ)≤ m:=by exact_mod_cast (show 2≤ m by omega)
         linarith
       calc Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))
          ≤ Real.exp (-(T^2/32) - 2*Real.log ((m:ℝ)/(n:ℝ))):=exp_le_exp.mpr hexp_le
         _ = Real.exp (-(T^2/32))*Real.exp (-(2*Real.log ((m:ℝ)/(n:ℝ)))):=by rw [sub_eq_add_neg,Real.exp_add]
         _ = Real.exp (-(T^2/32))*((n:ℝ)^2/(m:ℝ)^2):=by rw [hexp_mn]
         _ ≤ (4/T)*((n:ℝ)^2/(m:ℝ)^2):=by gcongr
         _ ≤ (4/T)*((n:ℝ)^2/((m:ℝ)*((m:ℝ) - 1))):=by gcongr
         _ = (4*(n:ℝ)^2/T)*(1/((m:ℝ)*((m:ℝ) - 1))):=by ring
     let M:=S3.sup id+2*n+1
     have hsub3: S3 ⊆ Icc (2*n+1) M:=by
       intro m hm
       have hm2n: 2*n < m:=(mem_filter.mp hm).2
       have hmM: m≤ S3.sup id:=Finset.le_sup (f:=id) hm
       simp only [mem_Icc]
       omega
     have htel: ∀ K:ℕ,
         ∑ m∈Icc (2*n+1) (2*n+1+K),(1:ℝ)/((m:ℝ)*((m:ℝ) - 1)) =
           1/((2*n:ℝ)) - 1/((2*n+1+K:ℕ):ℝ):=by
       intro K
       induction K with
       | zero =>
         simp only [add_zero,Finset.Icc_self,Finset.sum_singleton]
         push_cast
         have h2n: (2*(n:ℝ))≠0:=by positivity
         have h2n1: (2*(n:ℝ)+1)≠0:=by positivity
         field_simp [h2n,h2n1]
         ring
       | succ K ih =>
         have hsplit: Icc (2*n+1) (2*n+1+(K+1)) =
             insert (2*n+1+(K+1)) (Icc (2*n+1) (2*n+1+K)):=by
           ext x; simp only [mem_Icc,Finset.mem_insert]; omega
         rw [hsplit,Finset.sum_insert (by simp),ih]
         push_cast
         have hsub_eq: (2*(n:ℝ)+1+((K:ℝ)+1)) - 1=2*(n:ℝ)+1+(K:ℝ):=by ring
         rw [hsub_eq]
         have h1: (2*(n:ℝ)+1+(K:ℝ))≠0:=by positivity
         have h2: (2*(n:ℝ)+1+((K:ℝ)+1))≠0:=by positivity
         have h2n: (2*(n:ℝ))≠0:=by positivity
         field_simp [h1,h2,h2n]
         ring
     have hsum_inv: ∑ m∈S3,(1:ℝ)/((m:ℝ)*((m:ℝ) - 1))≤ 1/(n:ℝ):=by
       calc ∑ m∈S3,(1:ℝ)/((m:ℝ)*((m:ℝ) - 1))
          ≤ ∑ m∈Icc (2*n+1) M,(1:ℝ)/((m:ℝ)*((m:ℝ) - 1)):=by
             refine sum_le_sum_of_subset_of_nonneg hsub3 fun m hm _=>?_
             have hm2: 2≤ m:=by simp only [mem_Icc] at hm; omega
             have: (1:ℝ) < m:=by exact_mod_cast (show 1 < m by omega)
             have: (0:ℝ) < (m:ℝ) - 1:=by linarith
             positivity
         _ = 1/((2*n:ℝ)) - 1/((M:ℕ):ℝ):=by
             have hM_eq: M=2*n+1+S3.sup id:=by dsimp [M]; omega
             rw [hM_eq,htel]
         _ ≤ 1/(n:ℝ):=by
             have h1: (0:ℝ)≤ 1/((M:ℕ):ℝ):=by positivity
             have h2: (1:ℝ)/(2*(n:ℝ))≤ 1/(n:ℝ):=one_div_le_one_div_of_le hn_pos (by linarith)
             linarith
     calc ∑ m∈S3,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))
        ≤ ∑ m∈S3,(4*(n:ℝ)^2/T)*(1/((m:ℝ)*((m:ℝ) - 1))):=sum_le_sum hterm3
       _ = (4*(n:ℝ)^2/T)*∑ m∈S3,(1:ℝ)/((m:ℝ)*((m:ℝ) - 1)):=by rw [← mul_sum]
       _ ≤ (4*(n:ℝ)^2/T)*(1/(n:ℝ)):=by gcongr
       _ = 4*(n:ℝ)/T:=by field_simp [hn_pos.ne',hT_pos.ne']
   rw [hpart]
   have hsum_le: (∑ m∈S1,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))) +
       (∑ m∈S2,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))) +
       (∑ m∈S3,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))) ≤
       1+12*(n:ℝ)/T:=by
     have h84: 8*(n:ℝ)/T+4*(n:ℝ)/T=12*(n:ℝ)/T:=by ring
     linarith [hS1,hS2,hS3,h84]
   have hmul:=mul_le_mul_of_nonneg_left hsum_le hT_pos.le
   have halg: T*(1+12*(n:ℝ)/T)=T+12*(n:ℝ):=by field_simp [hT_pos.ne']
   rw [halg] at hmul
   linarith
 have hconst_le: Real.exp (1/4)*Real.sqrt Real.pi*35≤ 100:=by
   have hexp: Real.exp (1/4:ℝ)≤ 4/3:=by
     have h1:=Real.exp_bound (x:=1/4) (n:=2) (by norm_num) (by norm_num)
     simp only [sum_range_succ,Finset.sum_range_zero,Nat.factorial,cast_one,pow_zero,pow_one,div_one,zero_add] at h1
     norm_num at h1
     linarith [(abs_le.mp h1).2]
   have hsqrt: Real.sqrt Real.pi≤ 2:=by
     calc Real.sqrt Real.pi≤ Real.sqrt 4:=sqrt_le_sqrt Real.pi_lt_four.le
       _ = 2:=by norm_num
   nlinarith [exp_pos (1/4:ℝ),sqrt_nonneg Real.pi]
 calc ∫ t in T..(2*T),‖∑ n∈S,a n*(n:ℂ)^(-(t:ℂ)*I)‖^2
    ≤ Real.exp (1/4)*(Real.sqrt Real.pi*T*∑ n∈S,‖a n‖^2 *
         ∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))):=by
       exact hle_gauss.trans (mul_le_mul_of_nonneg_left hexpand (exp_pos _).le)
   _ = Real.exp (1/4)*Real.sqrt Real.pi*∑ n∈S,‖a n‖^2 *
         (T*∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))):=by
       have hTsum: T*∑ n∈S,‖a n‖^2 *
           ∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4)) =
           ∑ n∈S,‖a n‖^2*(T*∑ m∈S,Real.exp (-(Real.log ((m:ℝ)/(n:ℝ))^2*T^2/4))):=by
         rw [mul_sum]
         refine sum_congr rfl fun n _=>by ring
       rw [← hTsum]
       ring
   _ ≤ Real.exp (1/4)*Real.sqrt Real.pi*∑ n∈S,‖a n‖^2*(35*(T+(n:ℝ))) :=
       mul_le_mul_of_nonneg_left
         (sum_le_sum fun n hn=>mul_le_mul_of_nonneg_left (hinner_bound n hn) (sq_nonneg _))
         (by positivity)
   _ = (Real.exp (1/4)*Real.sqrt Real.pi*35)*∑ n∈S,‖a n‖^2*(T+(n:ℝ)):=by
       rw [mul_sum,mul_sum]
       refine sum_congr rfl fun n _=>by ring
   _ ≤ 100*∑ n∈S,‖a n‖^2*(T+(n:ℝ)):=by gcongr
lemma q44 {T: ℝ} (hT: 10≤ T) (S: Finset ℕ) (hS: ∀ n∈S,1≤ n)
   (c:ℕ->ℂ) (w w':ℕ->ℝ->ℂ) (B:ℕ->ℝ) (_hB: ∀ n∈S,0≤ B n)
   (hderiv: ∀ n∈S,∀ t∈Set.Icc T (2*T),HasDerivAt (w n) (w' n t) t)
   (hcont: ∀ n∈S,ContinuousOn (w' n) (Set.Icc T (2*T)))
   (hwT: ∀ n∈S,‖w n T‖≤ B n)
   (hw': ∀ n∈S,∀ t∈Set.Icc T (2*T),‖w' n t‖≤ B n/T) :
   ∫ t in T..(2*T),‖∑ n∈S,c n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     400*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
 have hT_pos: 0 < T:=by linarith
 have hT_le: T≤ 2*T:=by linarith
 have hcont_cpow: ∀ n∈S,Continuous (fun t:ℝ=>(n:ℂ)^(-(t:ℂ)*I)):=by
   intro n hn
   have hn0: (n:ℂ)≠0:=by exact_mod_cast (show n≠0 by have:=hS n hn; omega)
   have: (fun t:ℝ=>(n:ℂ)^(-(t:ℂ)*I)) =
       fun t:ℝ=>exp (log (n:ℂ)*(-(t:ℂ)*I)):=by
     ext t; exact cpow_def_of_ne_zero hn0 _
   rw [this]; fun_prop
 have hcont_w: ∀ n∈S,ContinuousOn (w n) (Set.Icc T (2*T)):=fun n hn t ht=>(hderiv n hn t ht).continuousAt.continuousWithinAt
 have hftc_sum: ∀ t∈Set.Icc T (2*T),
     ∑ n∈S,c n*w n t*(n:ℂ)^(-(t:ℂ)*I) =
     (∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)) +
     ∫ τ in T..t,(∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)):=by
   intro t ht
   have h1: ∀ n∈S,w n t=w n T+∫ τ in T..t,w' n τ:=by
     intro n hn
     have hsub: Set.uIcc T t ⊆ Set.Icc T (2*T):=by
       rw [Set.uIcc_of_le ht.1]
       exact Set.Icc_subset_Icc_right ht.2
     have hsub': Set.Icc T t ⊆ Set.Icc T (2*T):=Set.Icc_subset_Icc_right ht.2
     have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt
       (fun τ hτ=>hderiv n hn τ (hsub hτ))
       (((hcont n hn).mono hsub').intervalIntegrable_of_Icc ht.1)
     linear_combination -h
   have hint_n: ∀ n∈S,IntervalIntegrable
       (fun τ:ℝ=>(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)) volume T t:=by
     intro n hn
     have hsub: Set.Icc T t ⊆ Set.Icc T (2*T):=Set.Icc_subset_Icc_right ht.2
     have hc: ContinuousOn (fun τ:ℝ=>(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I))
         (Set.Icc T t) :=
       ((continuousOn_const.mul ((hcont n hn).mono hsub)).mul continuousOn_const)
     exact hc.intervalIntegrable_of_Icc ht.1
   rw [intervalIntegral.integral_finsetSum hint_n,← sum_add_distrib]
   refine sum_congr rfl fun n hn=>?_
   rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,h1 n hn]
   ring
 have hpt: ∀ t∈Set.Icc T (2*T),
     ‖∑ n∈S,c n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     2*‖∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)‖^2 +
     2*T*∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2:=by
   intro t ht
   rw [hftc_sum t ht]
   have htri: ‖(∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)) +
       ∫ τ in T..t,(∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I))‖^2 ≤
       2*‖∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)‖^2 +
       2*‖∫ τ in T..t,(∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I))‖^2:=by
     set u1:ℂ:=∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)
     set u2:ℂ:=∫ τ in T..t,(∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I))
     have h1: ‖u1+u2‖≤ ‖u1‖+‖u2‖:=norm_add_le u1 u2
     have h2: ‖u1+u2‖^2≤ (‖u1‖+‖u2‖)^2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
     nlinarith [sq_nonneg (‖u1‖ - ‖u2‖)]
   have hcont_g: ContinuousOn (fun τ: ℝ =>
       ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖) (Set.Icc T (2*T)) :=
     (continuousOn_finsetSum S fun n hn=>(continuousOn_const.mul (hcont n hn)).mul continuousOn_const).norm
   have hcs: ‖∫ τ in T..t,(∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I))‖^2 ≤
       T*∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2:=by
     have h1: ‖∫ τ in T..t,(∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I))‖ ≤
         ∫ τ in T..t,‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖ :=
       intervalIntegral.norm_integral_le_integral_norm ht.1
     have h2: ∫ τ in T..t,‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖ ≤
         ∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖:=by
       rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hT_le]
       exact setIntegral_mono_set
         (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
         (Eventually.of_forall fun _=>norm_nonneg _)
         (Eventually.of_forall fun τ hτ=>⟨hτ.1,hτ.2.trans ht.2⟩)
     have h3: (∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖)^2 ≤
         T*∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2:=by
       let G:=∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖
       let μ:ℝ:=G/T
       have hnonneg: 0≤ ∫ τ in T..(2*T),
           (‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖ - μ)^2 :=
         intervalIntegral.integral_nonneg hT_le fun τ _=>sq_nonneg _
       have hexp: ∫ τ in T..(2*T),
           (‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖ - μ)^2 =
           (∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
           G^2/T:=by
         have hi1: IntervalIntegrable (fun τ: ℝ =>
             ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2) volume T (2*T) :=
           (hcont_g.pow 2).intervalIntegrable_of_Icc hT_le
         have hi2: IntervalIntegrable (fun τ: ℝ =>
             2*μ*‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖) volume T (2*T) :=
           (hcont_g.intervalIntegrable_of_Icc hT_le).const_mul _
         have heq_f: (fun τ: ℝ =>
             (‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖ - μ)^2) =
             fun τ: ℝ =>
               ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2 -
               2*μ*‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖+μ^2:=by
           ext τ; ring
         rw [heq_f,intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
           intervalIntegral.integral_sub hi1 hi2,intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const,smul_eq_mul]
         dsimp [μ,G]
         field_simp [hT_pos.ne']
         ring
       rw [hexp] at hnonneg
       have hdiv: G^2/T≤ ∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2:=by linarith
       rwa [div_le_iff₀ hT_pos,mul_comm] at hdiv
     exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2).trans h3
   linarith
 have hint_lhs: IntervalIntegrable
     (fun t:ℝ=>‖∑ n∈S,c n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2) volume T (2*T):=by
   have hc: ContinuousOn (fun t:ℝ=>‖∑ n∈S,c n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2)
       (Set.Icc T (2*T)) :=
     ((continuousOn_finsetSum S fun n hn=>(continuousOn_const.mul (hcont_w n hn)).mul (hcont_cpow n hn).continuousOn).norm).pow 2
   exact hc.intervalIntegrable_of_Icc hT_le
 have hint_t1: IntervalIntegrable
     (fun t:ℝ=>2*‖∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)‖^2) volume T (2*T):=by
   have hc: Continuous (fun t:ℝ=>2*‖∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)‖^2) :=
     continuous_const.mul (((continuous_finsetSum S fun n hn=>continuous_const.mul (hcont_cpow n hn)).norm).pow 2)
   exact hc.intervalIntegrable _ _
 have hF_cont: ContinuousOn (fun p: ℝ × ℝ =>
     ‖∑ n∈S,(c n*w' n p.2)*(n:ℂ)^(-(p.1:ℂ)*I)‖^2)
     (Set.Icc T (2*T) ×ˢ Set.Icc T (2*T)):=by
   have hsum: ContinuousOn (fun p: ℝ × ℝ =>
       ∑ n∈S,(c n*w' n p.2)*(n:ℂ)^(-(p.1:ℂ)*I))
       (Set.Icc T (2*T) ×ˢ Set.Icc T (2*T)) :=
     continuousOn_finsetSum S fun n hn =>
       (continuousOn_const.mul ((hcont n hn).comp continuousOn_snd fun p hp=>hp.2)).mul
         ((hcont_cpow n hn).comp continuous_fst).continuousOn
   exact hsum.norm.pow 2
 have hF_int: IntegrableOn (fun p: ℝ × ℝ =>
     ‖∑ n∈S,(c n*w' n p.2)*(n:ℂ)^(-(p.1:ℂ)*I)‖^2)
     (Set.Ioc T (2*T) ×ˢ Set.Ioc T (2*T)) :=
   (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
     (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
 have hF_int_prod: Integrable (fun p: ℝ × ℝ =>
     ‖∑ n∈S,(c n*w' n p.2)*(n:ℂ)^(-(p.1:ℂ)*I)‖^2)
     ((volume.restrict (Set.Ioc T (2*T))).prod (volume.restrict (Set.Ioc T (2*T)))):=by
   rw [Measure.prod_restrict]
   exact hF_int
 have hfubini: ∫ t in T..(2*T),∫ τ in T..(2*T),
     ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2 =
     ∫ τ in T..(2*T),∫ t in T..(2*T),
     ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2:=by
   simp_rw [intervalIntegral.integral_of_le hT_le]
   exact integral_integral_swap hF_int_prod
 have hint_t2: IntervalIntegrable (fun t: ℝ =>
     2*T*∫ τ in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2)
     volume T (2*T):=by
   rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_le]
   have h2: Integrable (fun t:ℝ=>∫ τ in Set.Ioc T (2*T),
       ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2)
       (volume.restrict (Set.Ioc T (2*T))) :=
     hF_int_prod.integral_prod_left
   have h3:=h2.const_mul (2*T)
   exact h3.congr (Eventually.of_forall fun t=>by simp_rw [intervalIntegral.integral_of_le hT_le])
 have hmono:=intervalIntegral.integral_mono_on hT_le hint_lhs (hint_t1.add hint_t2) hpt
 rw [intervalIntegral.integral_add hint_t1 hint_t2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hfubini] at hmono
 have hmvt1: ∫ t in T..(2*T),‖∑ n∈S,(c n*w n T)*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     100*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
   calc _ ≤ 100*∑ n∈S,‖c n*w n T‖^2*(T+(n:ℝ)):=q43 hT S hS _
     _ ≤ 100*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
         gcongr with n hn
         rw [norm_mul,mul_pow]
         gcongr
         exact hwT n hn
 have hmvt2_inner: ∀ τ∈Set.Icc T (2*T),
     ∫ t in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
       100/T^2*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
   intro τ hτ
   calc _ ≤ 100*∑ n∈S,‖c n*w' n τ‖^2*(T+(n:ℝ)):=q43 hT S hS _
     _ ≤ 100*∑ n∈S,(‖c n‖^2*(B n/T)^2)*(T+(n:ℝ)):=by
         gcongr with n hn
         rw [norm_mul,mul_pow]
         gcongr
         exact hw' n hn τ hτ
     _ = 100/T^2*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
         rw [mul_sum,mul_sum]
         refine sum_congr rfl fun n _=>by ring
 have hint_inner_tau: IntervalIntegrable (fun τ: ℝ =>
     ∫ t in T..(2*T),‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2)
     volume T (2*T):=by
   rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_le]
   have h2: Integrable (fun τ:ℝ=>∫ t in Set.Ioc T (2*T),
       ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2)
       (volume.restrict (Set.Ioc T (2*T))) :=
     hF_int_prod.integral_prod_right
   exact h2.congr (Eventually.of_forall fun τ=>by simp_rw [intervalIntegral.integral_of_le hT_le])
 have hmvt2: ∫ τ in T..(2*T),∫ t in T..(2*T),
     ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     100/T*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
   have hle:=intervalIntegral.integral_mono_on hT_le hint_inner_tau intervalIntegrable_const hmvt2_inner
   simp only [intervalIntegral.integral_const,smul_eq_mul] at hle
   refine hle.trans_eq ?_
   have hsub: 2*T - T=T:=by ring
   rw [hsub]
   field_simp [hT_pos.ne']
 have hterm2_le: 2*T*∫ τ in T..(2*T),∫ t in T..(2*T),
     ‖∑ n∈S,(c n*w' n τ)*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
     200*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
   calc _ ≤ 2*T*(100/T*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ))) :=
         mul_le_mul_of_nonneg_left hmvt2 (by positivity)
     _ = 200*∑ n∈S,‖c n‖^2*(B n)^2*(T+(n:ℝ)):=by
         field_simp [hT_pos.ne']
         ring
 linarith
lemma q45 (N:ℕ) (hN: 1≤ N) :
   ∑ n∈Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
 have h1: ∀ n:ℕ,2≤ n->(1:ℝ)/(n:ℝ)≤ Real.log (n:ℝ) - Real.log ((n - 1:ℕ):ℝ):=by
   intro n hn
   have hn_pos: (0:ℝ) < n:=by positivity
   have hn1_pos: (0:ℝ) < ((n - 1:ℕ):ℝ):=by
     have: 1≤ n - 1:=by omega
     positivity
   have hsub:=Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hn1_pos)
   rw [inv_div,Real.log_div hn_pos.ne' hn1_pos.ne'] at hsub
   have hcast: ((n - 1:ℕ):ℝ)=(n:ℝ) - 1:=by rw [Nat.cast_sub (by omega: 1≤ n),cast_one]
   have halg: (1:ℝ) - ((n - 1:ℕ):ℝ)/(n:ℝ)=1/(n:ℝ):=by rw [hcast]; field_simp [hn_pos.ne']; ring
   rwa [halg] at hsub
 induction N with
 | zero=>omega
 | succ N ih =>
   by_cases hN0: N=0
   · subst hN0; simp
   · have hN1: 1≤ N:=by omega
     have hsplit: Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by ext x; simp only [mem_Icc,Finset.mem_insert]; omega
     rw [hsplit,Finset.sum_insert (by simp)]
     have hstep:=h1 (N+1) (by omega)
     simp only [Nat.add_sub_cancel] at hstep
     linarith [ih hN1]
lemma q46 (N:ℕ) (hN: 1≤ N) :
   Real.log ((N+1:ℕ):ℝ)≤ ∑ n∈Icc 1 N,(1:ℝ)/(n:ℝ):=by
 have h1: ∀ n:ℕ,1≤ n->Real.log ((n+1:ℕ):ℝ) - Real.log (n:ℝ)≤ (1:ℝ)/(n:ℝ):=by
   intro n hn
   have hn_pos: (0:ℝ) < n:=by positivity
   have hn1_pos: (0:ℝ) < ((n+1:ℕ):ℝ):=by positivity
   have h:=log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
   rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
   have halg: ((n+1:ℕ):ℝ)/(n:ℝ) - 1=1/(n:ℝ):=by push_cast; field_simp [hn_pos.ne']; ring
   rwa [halg] at h
 induction N with
 | zero=>omega
 | succ N ih =>
   by_cases hN0: N=0
   · subst hN0
     have h:=h1 1 le_rfl
     simp at h ⊢
     exact h
   · have hN1: 1≤ N:=by omega
     have hsplit: Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by ext x; simp only [mem_Icc,Finset.mem_insert]; omega
     rw [hsplit,Finset.sum_insert (by simp)]
     linarith [ih hN1,h1 (N+1) (by omega)]
lemma q47 {T: ℝ} (hT: 10≤ T) (N:ℕ) (hN: 1≤ N) (c:ℕ->ℂ) :
   |(∫ t in T..(2*T),‖∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
     T*∑ n∈Icc 1 N,‖c n‖^2| ≤
     4*(N:ℝ)*(Real.log (N:ℝ)+1)*∑ n∈Icc 1 N,‖c n‖^2:=by
 have hT_le: T≤ 2*T:=by linarith
 have hsq_eq: ∀ t:ℝ,
     ((‖∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) =
     ∑ n∈Icc 1 N,∑ m∈Icc 1 N,
       (c n*starRingEnd ℂ (c m))*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)):=by
   intro t
   have hnormsq: ((‖∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) =
       (∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I))*starRingEnd ℂ (∑ m∈Icc 1 N,c m*(m:ℂ)^(-(t:ℂ)*I)):=by
     rw [mul_conj,normSq_eq_norm_sq]
   rw [hnormsq,map_sum,sum_mul]
   refine sum_congr rfl fun n hn=>?_
   rw [mul_sum]
   refine sum_congr rfl fun m hm=>?_
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast (mem_Icc.mp hn).1
   have hm_pos: (0:ℝ) < m:=by exact_mod_cast (mem_Icc.mp hm).1
   have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
   have hm0: (m:ℂ)≠0:=by exact_mod_cast hm_pos.ne'
   have hcpow_n: (n:ℂ)^(-(t:ℂ)*I) =
       exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ)):=by
     rw [cpow_def_of_ne_zero hn0,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,← Complex.ofReal_log hn_pos.le]
     ring
   have hcpow_m: starRingEnd ℂ ((m:ℂ)^(-(t:ℂ)*I)) =
       exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ)):=by
     rw [cpow_def_of_ne_zero hm0,show (m:ℂ)=(((m:ℝ):ℂ)) by push_cast; rfl,← Complex.ofReal_log hm_pos.le,← Complex.exp_conj]
     congr 1
     simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
     ring
   rw [map_mul,hcpow_n,hcpow_m]
   have hprod_exp: exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ)) *
       exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ)) =
       exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)):=by
     rw [← Complex.exp_add,Real.log_div hm_pos.ne' hn_pos.ne']
     congr 1; push_cast; ring
   calc c n*exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ)) *
         (starRingEnd ℂ (c m)*exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ)))
      =(c n*starRingEnd ℂ (c m)) *
           (exp (-I*((Real.log n:ℝ):ℂ)*(t:ℂ))*exp (I*((Real.log m:ℝ):ℂ)*(t:ℂ))):=by ring
     _ = _:=by rw [hprod_exp]
 have hint_off: ∀ α:ℝ,α≠0 ->
     ‖∫ t in T..(2*T),exp (I*(α:ℂ)*(t:ℂ))‖≤ 2 / |α|:=by
   intro α hα
   have hαc: I*(α:ℂ)≠0:=mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hα)
   have hderiv: ∀ t∈Set.uIcc T (2*T),
       HasDerivAt (fun x:ℝ=>exp (I*(α:ℂ)*(x:ℂ))/(I*(α:ℂ)))
         (exp (I*(α:ℂ)*(t:ℂ))) t:=by
     intro t _
     have hc: HasDerivAt (fun z:ℂ=>exp (I*(α:ℂ)*z)/(I*(α:ℂ)))
         (exp (I*(α:ℂ)*(t:ℂ))) (t:ℂ):=by
       have h1: HasDerivAt (fun z:ℂ=>I*(α:ℂ)*z) (I*(α:ℂ)) (t:ℂ):=by simpa using (hasDerivAt_id (t:ℂ)).const_mul (I*(α:ℂ))
       have h2:=h1.cexp.div_const (I*(α:ℂ))
       rwa [mul_div_cancel_right₀ _ hαc] at h2
     exact hc.comp_ofReal
   have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
     ((by fun_prop: Continuous fun t:ℝ=>exp (I*(α:ℂ)*(t:ℂ))).intervalIntegrable _ _)
   rw [hftc,← sub_div,norm_div,norm_mul,norm_I,one_mul,norm_real,norm_eq_abs]
   have h1: ‖exp (I*(α:ℂ)*((2*T:ℝ):ℂ))‖=1:=by rw [norm_exp]; simp
   have h2: ‖exp (I*(α:ℂ)*(T:ℂ))‖=1:=by rw [norm_exp]; simp
   gcongr
   exact (norm_sub_le _ _).trans (by rw [h1,h2]; norm_num)
 have hint_total: ((∫ t in T..(2*T),‖∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) -
     ((T*∑ n∈Icc 1 N,‖c n‖^2:ℝ):ℂ) =
     ∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
       (c n*starRingEnd ℂ (c m))*∫ t in T..(2*T),exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)):=by
   rw [← intervalIntegral.integral_ofReal]
   simp_rw [hsq_eq]
   rw [intervalIntegral.integral_finsetSum (fun n _ =>
     (by fun_prop: Continuous fun t:ℝ=>∑ m∈Icc 1 N,
       (c n*starRingEnd ℂ (c m))*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ))).intervalIntegrable _ _)]
   have hdiag: ((T*∑ n∈Icc 1 N,‖c n‖^2:ℝ):ℂ) =
       ∑ n∈Icc 1 N,(c n*starRingEnd ℂ (c n))*(T:ℂ):=by
     rw [ofReal_mul,Complex.ofReal_sum,mul_sum]
     refine sum_congr rfl fun n _=>?_
     rw [mul_conj,normSq_eq_norm_sq]
     push_cast; ring
   rw [hdiag,← Finset.sum_sub_distrib]
   refine sum_congr rfl fun n hn=>?_
   rw [intervalIntegral.integral_finsetSum (fun m _ =>
     (by fun_prop: Continuous fun t:ℝ=>(c n*starRingEnd ℂ (c m))*exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ))).intervalIntegrable _ _)]
   have hsplit: Icc 1 N=insert n ((Icc 1 N).filter (·≠n)):=by ext m; simp only [Finset.mem_insert,mem_filter]; by_cases h: m=n <;> simp [h,hn]
   conv_lhs=>rw [hsplit]
   rw [Finset.sum_insert (by simp)]
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast (mem_Icc.mp hn).1
   have hdiag_n: ∫ t in T..(2*T),(c n*starRingEnd ℂ (c n)) *
       exp (I*((Real.log ((n:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ)) =
       (c n*starRingEnd ℂ (c n))*(T:ℂ):=by
     simp only [div_self hn_pos.ne',Real.log_one,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,intervalIntegral.integral_const,Complex.real_smul]
     push_cast; ring
   rw [hdiag_n,add_sub_cancel_left]
   refine sum_congr rfl fun m _=>intervalIntegral.integral_const_mul _ _
 have hlog_inv: ∀ n∈Icc 1 N,
     ∑ m∈(Icc 1 N).filter (·≠n),2 / |Real.log ((m:ℝ)/(n:ℝ))| ≤
       4*(N:ℝ)*(Real.log (N:ℝ)+1):=by
   intro n hn
   have hn1: 1≤ n:=(mem_Icc.mp hn).1
   have hnN: n≤ N:=(mem_Icc.mp hn).2
   let FL:=(Icc 1 N).filter (fun m=>m < n)
   let FR:=(Icc 1 N).filter (fun m=>n < m)
   have hdisj: Disjoint FL FR:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega
   have hunion: FL ∪ FR=(Icc 1 N).filter (·≠n):=by
     ext m; simp only [FL,FR,Finset.mem_union,mem_filter]
     constructor
     · rintro (⟨hm,hlt⟩ | ⟨hm,hgt⟩) <;> exact ⟨hm,by omega⟩
     · rintro ⟨hm,hne⟩; by_cases hlt: m < n
       · exact Or.inl ⟨hm,hlt⟩
       · exact Or.inr ⟨hm,by omega⟩
   rw [← hunion,sum_union hdisj]
   have hL: ∑ m∈FL,2 / |Real.log ((m:ℝ)/(n:ℝ))| ≤
       2*(N:ℝ)*(Real.log (N:ℝ)+1):=by
     have hterm: ∀ m∈FL,2 / |Real.log ((m:ℝ)/(n:ℝ))|≤ 2*(N:ℝ)/((n - m:ℕ):ℝ):=by
       intro m hm
       have hm1: 1≤ m:=(mem_Icc.mp (mem_filter.mp hm).1).1
       have hmn: m < n:=(mem_filter.mp hm).2
       have hn_pos: (0:ℝ) < n:=by positivity
       have hm_pos: (0:ℝ) < m:=by positivity
       have hsub:=Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
       rw [inv_div] at hsub
       have hlog_ge: ((n - m:ℕ):ℝ)/(N:ℝ)≤ |Real.log ((m:ℝ)/(n:ℝ))|:=by
         have h1: Real.log ((m:ℝ)/(n:ℝ))=-Real.log ((n:ℝ)/(m:ℝ)):=by rw [Real.log_div hm_pos.ne' hn_pos.ne',Real.log_div hn_pos.ne' hm_pos.ne']; ring
         rw [h1,abs_neg,abs_of_nonneg (log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmn.le)))]
         have h2: ((n - m:ℕ):ℝ)/(n:ℝ)=1 - (m:ℝ)/(n:ℝ):=by rw [Nat.cast_sub hmn.le]; field_simp [hn_pos.ne']
         have h3: ((n - m:ℕ):ℝ)/(N:ℝ)≤ ((n - m:ℕ):ℝ)/(n:ℝ):=div_le_div_of_nonneg_left (cast_nonneg _) hn_pos (by exact_mod_cast hnN)
         linarith
       have hdm: (0:ℝ) < ((n - m:ℕ):ℝ):=by
         have: 1≤ n - m:=by omega
         positivity
       calc 2 / |Real.log ((m:ℝ)/(n:ℝ))|
          ≤ 2/(((n - m:ℕ):ℝ)/(N:ℝ)):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
         _ = 2*(N:ℝ)/((n - m:ℕ):ℝ):=by rw [div_div_eq_mul_div]
     have hinj: Set.InjOn (fun m:ℕ=>n - m) (FL: Set ℕ):=by
       intro x hx y hy hxy
       dsimp only at hxy
       simp only [Finset.mem_coe,FL,mem_filter] at hx hy
       omega
     have himg: FL.image (fun m=>n - m) ⊆ Icc 1 N:=by
       intro d hd
       rcases Finset.mem_image.mp hd with ⟨m,hm,rfl⟩
       simp only [FL,mem_filter,mem_Icc] at hm ⊢
       omega
     calc ∑ m∈FL,2 / |Real.log ((m:ℝ)/(n:ℝ))|
        ≤ ∑ m∈FL,2*(N:ℝ)*(1/((n - m:ℕ):ℝ)):=by refine sum_le_sum fun m hm=>(hterm m hm).trans_eq (by ring)
       _ = 2*(N:ℝ)*∑ m∈FL,(1:ℝ)/((n - m:ℕ):ℝ):=by rw [← mul_sum]
       _ = 2*(N:ℝ)*∑ d∈FL.image (fun m=>n - m),(1:ℝ)/(d:ℝ):=by
           congr 1
           exact (Finset.sum_image (f:=fun d:ℕ=>(1:ℝ)/(d:ℝ))
             (fun x hx y hy hxy=>hinj hx hy hxy)).symm
       _ ≤ 2*(N:ℝ)*∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ) :=
           mul_le_mul_of_nonneg_left
             (sum_le_sum_of_subset_of_nonneg himg fun _ _ _=>by positivity) (by positivity)
       _ ≤ 2*(N:ℝ)*(Real.log (N:ℝ)+1):=by gcongr; exact q45 N hN
   have hR: ∑ m∈FR,2 / |Real.log ((m:ℝ)/(n:ℝ))| ≤
       2*(N:ℝ)*(Real.log (N:ℝ)+1):=by
     have hterm: ∀ m∈FR,2 / |Real.log ((m:ℝ)/(n:ℝ))|≤ 2*(N:ℝ)/((m - n:ℕ):ℝ):=by
       intro m hm
       have hmN: m≤ N:=(mem_Icc.mp (mem_filter.mp hm).1).2
       have hnm: n < m:=(mem_filter.mp hm).2
       have hn_pos: (0:ℝ) < n:=by positivity
       have hm_pos: (0:ℝ) < m:=by
         have: 1≤ m:=by omega
         positivity
       have hsub:=Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hn_pos)
       rw [inv_div] at hsub
       have hlog_ge: ((m - n:ℕ):ℝ)/(N:ℝ)≤ |Real.log ((m:ℝ)/(n:ℝ))|:=by
         rw [abs_of_nonneg (log_nonneg ((one_le_div hn_pos).mpr (by exact_mod_cast hnm.le)))]
         have h2: ((m - n:ℕ):ℝ)/(m:ℝ)=1 - (n:ℝ)/(m:ℝ):=by rw [Nat.cast_sub hnm.le]; field_simp [hm_pos.ne']
         have h3: ((m - n:ℕ):ℝ)/(N:ℝ)≤ ((m - n:ℕ):ℝ)/(m:ℝ):=div_le_div_of_nonneg_left (cast_nonneg _) hm_pos (by exact_mod_cast hmN)
         linarith
       have hdm: (0:ℝ) < ((m - n:ℕ):ℝ):=by
         have: 1≤ m - n:=by omega
         positivity
       calc 2 / |Real.log ((m:ℝ)/(n:ℝ))|
          ≤ 2/(((m - n:ℕ):ℝ)/(N:ℝ)):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
         _ = 2*(N:ℝ)/((m - n:ℕ):ℝ):=by rw [div_div_eq_mul_div]
     have hinj: Set.InjOn (fun m:ℕ=>m - n) (FR: Set ℕ):=by
       intro x hx y hy hxy
       dsimp only at hxy
       simp only [Finset.mem_coe,FR,mem_filter] at hx hy
       omega
     have himg: FR.image (fun m=>m - n) ⊆ Icc 1 N:=by
       intro d hd
       rcases Finset.mem_image.mp hd with ⟨m,hm,rfl⟩
       simp only [FR,mem_filter,mem_Icc] at hm ⊢
       omega
     calc ∑ m∈FR,2 / |Real.log ((m:ℝ)/(n:ℝ))|
        ≤ ∑ m∈FR,2*(N:ℝ)*(1/((m - n:ℕ):ℝ)):=by refine sum_le_sum fun m hm=>(hterm m hm).trans_eq (by ring)
       _ = 2*(N:ℝ)*∑ m∈FR,(1:ℝ)/((m - n:ℕ):ℝ):=by rw [← mul_sum]
       _ = 2*(N:ℝ)*∑ d∈FR.image (fun m=>m - n),(1:ℝ)/(d:ℝ):=by
           congr 1
           exact (Finset.sum_image (f:=fun d:ℕ=>(1:ℝ)/(d:ℝ))
             (fun x hx y hy hxy=>hinj hx hy hxy)).symm
       _ ≤ 2*(N:ℝ)*∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ) :=
           mul_le_mul_of_nonneg_left
             (sum_le_sum_of_subset_of_nonneg himg fun _ _ _=>by positivity) (by positivity)
       _ ≤ 2*(N:ℝ)*(Real.log (N:ℝ)+1):=by gcongr; exact q45 N hN
   linarith
 have habs_eq: |(∫ t in T..(2*T),‖∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
     T*∑ n∈Icc 1 N,‖c n‖^2| =
     ‖((∫ t in T..(2*T),‖∑ n∈Icc 1 N,c n*(n:ℂ)^(-(t:ℂ)*I)‖^2:ℝ):ℂ) -
       ((T*∑ n∈Icc 1 N,‖c n‖^2:ℝ):ℂ)‖:=by
   rw [← ofReal_sub,norm_real,norm_eq_abs]
 rw [habs_eq,hint_total]
 calc ‖∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
         (c n*starRingEnd ℂ (c m))*∫ t in T..(2*T),exp (I*((Real.log ((m:ℝ)/(n:ℝ)):ℝ):ℂ)*(t:ℂ))‖
    ≤ ∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
         (‖c n‖*‖c m‖)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|):=by
       refine (norm_sum_le _ _).trans (sum_le_sum fun n hn=>(norm_sum_le _ _).trans
         (sum_le_sum fun m hm=>?_))
       have hne: m≠n:=(mem_filter.mp hm).2
       have hn_pos: (0:ℝ) < n:=by exact_mod_cast (mem_Icc.mp hn).1
       have hm_pos: (0:ℝ) < m:=by exact_mod_cast (mem_Icc.mp (mem_filter.mp hm).1).1
       have hlog_ne: Real.log ((m:ℝ)/(n:ℝ))≠0:=by
         intro h0
         rw [Real.log_eq_zero] at h0
         rcases h0 with h0 | h0 | h0
         · linarith [div_pos hm_pos hn_pos]
         · have: (m:ℝ)=(n:ℝ):=(div_eq_one_iff_eq hn_pos.ne').mp h0
           exact hne (by exact_mod_cast this)
         · linarith [div_pos hm_pos hn_pos]
       rw [norm_mul,norm_mul,norm_conj]
       exact mul_le_mul_of_nonneg_left (hint_off _ hlog_ne) (by positivity)
   _ ≤ ∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
         ((‖c n‖^2+‖c m‖^2)/2)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|):=by
       gcongr with n _ m _
       nlinarith [sq_nonneg (‖c n‖ - ‖c m‖)]
   _ = ∑ n∈Icc 1 N,‖c n‖^2 *
         ∑ m∈(Icc 1 N).filter (·≠n),2 / |Real.log ((m:ℝ)/(n:ℝ))|:=by
       have hsym: ∀ n∈Icc 1 N,∀ m∈Icc 1 N,
           |Real.log ((m:ℝ)/(n:ℝ))|=|Real.log ((n:ℝ)/(m:ℝ))|:=by
         intro n hn m hm
         have hn_pos: (0:ℝ) < n:=by exact_mod_cast (mem_Icc.mp hn).1
         have hm_pos: (0:ℝ) < m:=by exact_mod_cast (mem_Icc.mp hm).1
         rw [Real.log_div hm_pos.ne' hn_pos.ne',Real.log_div hn_pos.ne' hm_pos.ne',← neg_sub,abs_neg]
       have hsplit: ∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
           ((‖c n‖^2+‖c m‖^2)/2)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|) =
           (∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),(‖c n‖^2/2)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|)) +
           (∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),(‖c m‖^2/2)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|)):=by
         rw [← sum_add_distrib]
         refine sum_congr rfl fun n _=>?_
         rw [← sum_add_distrib]
         refine sum_congr rfl fun m _=>by ring
       rw [hsplit]
       have hswap: ∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
           (‖c m‖^2/2)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|) =
           ∑ n∈Icc 1 N,∑ m∈(Icc 1 N).filter (·≠n),
           (‖c n‖^2/2)*(2 / |Real.log ((m:ℝ)/(n:ℝ))|):=by
         simp_rw [Finset.sum_filter]
         rw [sum_comm]
         refine sum_congr rfl fun n hn=>sum_congr rfl fun m hm=>?_
         by_cases h: m=n
         · simp [h]
         · have h': n≠m:=Ne.symm h
           simp only [if_pos h,if_pos h']
           rw [hsym m hm n hn]
       rw [hswap,← sum_add_distrib]
       refine sum_congr rfl fun n _=>?_
       rw [← sum_add_distrib,mul_sum]
       refine sum_congr rfl fun m _=>by ring
   _ ≤ ∑ n∈Icc 1 N,‖c n‖^2*(4*(N:ℝ)*(Real.log (N:ℝ)+1)):=by
       gcongr with n hn
       exact hlog_inv n hn
   _ = 4*(N:ℝ)*(Real.log (N:ℝ)+1)*∑ n∈Icc 1 N,‖c n‖^2:=by
       rw [mul_sum]
       refine sum_congr rfl fun n _=>by ring
end KSMVT

namespace KSDiv
open Complex ArithmeticFunction
open Real (rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
lemma q48 {X: ℝ} (hX: 1≤ X): 1≤ ⌊X⌋₊:=Nat.le_floor (by simpa using hX)
lemma q49 (m:ℕ): |(moebius m:ℝ)|≤ 1:=by
 by_cases hsf: Squarefree m
 · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
   push_cast
   rw [abs_pow,abs_neg,abs_one,one_pow]
 · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
   simp
lemma q50 (g:ℕ) (hg: 1≤ g) :
   (∑ m∈g.divisors,(moebius m:ℤ))=if g=1 then 1 else 0:=by
 have hmul:=congr_fun (congr_arg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) g
 simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,ArithmeticFunction.one_apply] at hmul
 have hanti: ∑ d∈g.divisorsAntidiagonal,
     (moebius d.1:ℤ)*(if d.2=0 then (0:ℤ) else 1) =
     ∑ m∈g.divisors,(moebius m:ℤ):=by
   rw [Nat.sum_divisorsAntidiagonal (f:=fun a b=>(moebius a:ℤ)*(if b=0 then (0:ℤ) else 1))]
   refine sum_congr rfl fun m hm=>?_
   have hpos: g/m≠0:=(Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm))
     (Nat.pos_of_mem_divisors hm)).ne'
   simp [hpos]
 rw [← hanti]
 exact_mod_cast hmul
lemma q51 {X: ℝ} (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ)≤ Real.log X+1:=by
 have hN1: 1≤ ⌊X⌋₊:=q48 hX
 have hstep: ∀ N:ℕ,1≤ N->∑ n∈Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
   intro N hN
   induction N with
   | zero=>omega
   | succ N ihN =>
     by_cases hN0: N=0
     · subst hN0; simp
     · have hsp: Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by
         ext x; simp only [mem_Icc,Finset.mem_insert]; omega
       rw [hsp,Finset.sum_insert (by simp)]
       have hNpos: (0:ℝ) < N:=by positivity
       have hN1pos: (0:ℝ) < ((N+1:ℕ):ℝ):=by positivity
       have hsub:=Real.one_sub_inv_le_log_of_pos (div_pos hN1pos hNpos)
       rw [inv_div,Real.log_div hN1pos.ne' hNpos.ne'] at hsub
       have halg: (1:ℝ) - (N:ℝ)/((N+1:ℕ):ℝ)=1/((N+1:ℕ):ℝ):=by push_cast; field_simp [hN1pos.ne']; ring
       rw [halg] at hsub
       linarith [ihN (by omega)]
 have hlog: Real.log (⌊X⌋₊:ℝ)≤ Real.log X:=log_le_log (by positivity) (floor_le (by linarith))
 linarith [hstep ⌊X⌋₊ hN1]
def divK:ℕ->ℕ->ℕ
 | 0,n=>if n=1 then 1 else 0
 | k+1,n=>∑ d∈n.divisors,divK k (n/d)
lemma q52 (n:ℕ): divK 0 n=if n=1 then 1 else 0:=rfl
lemma q53 (k n:ℕ): divK (k+1) n=∑ d∈n.divisors,divK k (n/d):=rfl
lemma q54 (k:ℕ): divK k 0=0:=by
 cases k with
 | zero=>simp [divK]
 | succ k=>simp [divK]
lemma q55 {n: ℕ} (hn: 1≤ n): divK 1 n=1:=by
 rw [q53]
 have h1: ∀ d∈n.divisors,divK 0 (n/d)=if d=n then 1 else 0:=by
   intro d hd
   have hd_pos: 0 < d:=Nat.pos_of_mem_divisors hd
   have hd_dvd: d ∣ n:=Nat.dvd_of_mem_divisors hd
   simp only [q52]
   by_cases hdn: d=n
   · subst hdn; simp [Nat.div_self hd_pos]
   · have hlt: d < n:=lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hdn
     have hne1: n/d≠1:=by
       intro h1
       have hmul:=Nat.div_mul_cancel hd_dvd
       rw [h1,one_mul] at hmul
       exact hdn hmul
     simp [hdn,hne1]
 rw [sum_congr rfl h1,Finset.sum_ite_eq']
 have hn_mem: n∈n.divisors:=Nat.mem_divisors.mpr ⟨dvd_refl n,by omega⟩
 simp [hn_mem]
lemma q56 (n:ℕ): divK 2 n=n.divisors.card:=by
 rw [q53]
 have h1: ∀ d∈n.divisors,divK 1 (n/d)=1:=by
   intro d hd
   have hpos: 1≤ n/d:=Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd |> fun _ =>
     Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
     (Nat.pos_of_mem_divisors hd)
   exact q55 hpos
 rw [sum_congr rfl h1,sum_const,smul_eq_mul,mul_one]
lemma q57 (k:ℕ) (X:ℝ) (hX: 1≤ X) (f:ℕ->ℝ) (hf: ∀ a b,1≤ a->1≤ b->f (a*b)=f a*f b) :
   ∑ n∈Icc 1 ⌊X⌋₊,(divK (k+1) n:ℝ)*f n =
     ∑ a∈Icc 1 ⌊X⌋₊,f a*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK k r:ℝ)*f r:=by
 have hL: ∑ n∈Icc 1 ⌊X⌋₊,(divK (k+1) n:ℝ)*f n =
     ∑ p∈(Icc 1 ⌊X⌋₊).sigma (fun n=>n.divisors),(divK k (p.1/p.2):ℝ)*f p.1:=by
   rw [Finset.sum_sigma]
   refine sum_congr rfl fun n _=>?_
   rw [q53,Nat.cast_sum,sum_mul]
 have hR: ∑ a∈Icc 1 ⌊X⌋₊,f a*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK k r:ℝ)*f r =
     ∑ q∈(Icc 1 ⌊X⌋₊).sigma (fun a=>Icc 1 ⌊X/(a:ℝ)⌋₊),(divK k q.2:ℝ)*f (q.1*q.2):=by
   rw [Finset.sum_sigma]
   refine sum_congr rfl fun a ha=>?_
   rw [mul_sum]
   refine sum_congr rfl fun r hr=>?_
   rw [hf a r (mem_Icc.mp ha).1 (mem_Icc.mp hr).1]
   ring
 rw [hL,hR]
 refine Finset.sum_nbij' (fun p=>⟨p.2,p.1/p.2⟩) (fun q=>⟨q.1*q.2,q.1⟩) ?_ ?_ ?_ ?_ ?_
 · intro p hp
   simp only [Finset.mem_sigma,mem_Icc,Nat.mem_divisors] at hp ⊢
   obtain ⟨⟨hn1,hnX⟩,⟨hdvd,hn0⟩⟩:=hp
   have hd_pos: 1≤ p.2:=Nat.pos_of_dvd_of_pos hdvd (by omega)
   have hd_le: p.2≤ p.1:=Nat.le_of_dvd (by omega) hdvd
   have hr_pos: 1≤ p.1/p.2:=Nat.div_pos hd_le hd_pos
   have hmul: p.2*(p.1/p.2)=p.1:=Nat.mul_div_cancel' hdvd
   have hmul_le: ((p.2:ℝ))*((p.1/p.2:ℕ):ℝ)≤ X:=by
     have h1: (p.1:ℝ)≤ X:=(le_floor_iff (by linarith)).mp hnX
     have h2: ((p.2*(p.1/p.2):ℕ):ℝ)=(p.1:ℝ):=by exact_mod_cast hmul
     rw [cast_mul] at h2
     linarith
   refine ⟨⟨hd_pos,hd_le.trans hnX⟩,hr_pos,?_⟩
   rw [le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
   linarith
 · intro q hq
   simp only [Finset.mem_sigma,mem_Icc,Nat.mem_divisors] at hq ⊢
   obtain ⟨⟨ha1,haX⟩,⟨hr1,hrX⟩⟩:=hq
   have ha_pos: (0:ℝ) < q.1:=by positivity
   have hprod_le: (q.1:ℝ)*(q.2:ℝ)≤ X:=by
     have h1: (q.2:ℝ)≤ X/(q.1:ℝ):=(le_floor_iff (by positivity)).mp hrX
     rwa [le_div_iff₀ ha_pos,mul_comm] at h1
   refine ⟨⟨Nat.mul_pos ha1 hr1,?_⟩,dvd_mul_right q.1 q.2,Nat.mul_ne_zero (by omega) (by omega)⟩
   rw [le_floor_iff (by linarith)]
   exact_mod_cast hprod_le
 · intro p hp
   simp only [Finset.mem_sigma,Nat.mem_divisors] at hp
   ext
   · exact Nat.mul_div_cancel' hp.2.1
   · rfl
 · intro q hq
   simp only [Finset.mem_sigma,mem_Icc] at hq
   have hq1: 0 < q.1:=by linarith [hq.1.1]
   exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hq1))
 · intro p hp
   simp only [Finset.mem_sigma,Nat.mem_divisors] at hp
   dsimp only
   rw [Nat.mul_div_cancel' hp.2.1]
lemma q58 (n:ℕ) (hn: 1≤ n) :
   divK 4 n =
     ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
       (fun x=>x.1*x.2.1*x.2.2.1*x.2.2.2=n)).card:=by
 have h1: ∀ m:ℕ,1≤ m ->
     divK 2 m=((Icc 1 m ×ˢ Icc 1 m).filter (fun x=>x.1*x.2=m)).card:=by
   intro m hm
   rw [q56]
   refine Finset.card_nbij' (fun a=>(a,m/a)) (fun x=>x.1) ?_ ?_ ?_ ?_
   · intro a ha
     simp only [Finset.mem_coe,mem_filter,Finset.mem_product,mem_Icc]
     have ha_dvd:=Nat.dvd_of_mem_divisors ha
     have ha_pos: 1≤ a:=Nat.pos_of_mem_divisors ha
     have ha_le: a≤ m:=Nat.le_of_dvd (by omega) ha_dvd
     exact ⟨⟨⟨ha_pos,ha_le⟩,Nat.div_pos ha_le ha_pos,Nat.div_le_self m a⟩,Nat.mul_div_cancel' ha_dvd⟩
   · intro x hx
     simp only [Finset.mem_coe,mem_filter,Finset.mem_product,mem_Icc] at hx
     exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨x.2,hx.2.symm⟩,by omega⟩)
   · intro a _; rfl
   · intro x hx
     simp only [Finset.mem_coe,mem_filter,Finset.mem_product,mem_Icc] at hx
     ext
     · rfl
     · dsimp only; rw [← hx.2,Nat.mul_div_cancel_left _ (by omega)]
 have h3: ∀ m:ℕ,1≤ m ->
     divK 3 m=((Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter
       (fun x=>x.1*x.2.1*x.2.2=m)).card:=by
   intro m hm
   rw [q53]
   have hstep: ∑ a∈m.divisors,divK 2 (m/a) =
       ∑ a∈m.divisors,((Icc 1 (m/a) ×ˢ Icc 1 (m/a)).filter
         (fun x=>x.1*x.2=m/a)).card:=by
     refine sum_congr rfl fun a ha=>?_
     have ha_dvd:=Nat.dvd_of_mem_divisors ha
     have ha_pos:=Nat.pos_of_mem_divisors ha
     exact h1 (m/a) (Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos)
   rw [hstep,← Finset.card_sigma]
   refine Finset.card_nbij' (fun p=>(p.1,p.2.1,p.2.2)) (fun x=>⟨x.1,(x.2.1,x.2.2)⟩) ?_ ?_ ?_ ?_
   · intro p hp
     simp only [Finset.mem_coe,Finset.mem_sigma,mem_filter,Finset.mem_product,mem_Icc,Nat.mem_divisors] at hp ⊢
     obtain ⟨⟨ha_dvd,hm0⟩,⟨⟨⟨hb1,hbm⟩,⟨hc1,hcm⟩⟩,hbc⟩⟩:=hp
     have ha_pos: 1≤ p.1:=Nat.pos_of_dvd_of_pos ha_dvd (by omega)
     have ha_le: p.1≤ m:=Nat.le_of_dvd (by omega) ha_dvd
     have hdiv_le: m/p.1≤ m:=Nat.div_le_self m p.1
     refine ⟨⟨⟨ha_pos,ha_le⟩,⟨hb1,hbm.trans hdiv_le⟩,⟨hc1,hcm.trans hdiv_le⟩⟩,?_⟩
     calc p.1*p.2.1*p.2.2=p.1*(p.2.1*p.2.2):=by ring
       _ = p.1*(m/p.1):=by rw [hbc]
       _ = m:=Nat.mul_div_cancel' ha_dvd
   · intro x hx
     simp only [Finset.mem_coe,Finset.mem_sigma,mem_filter,Finset.mem_product,mem_Icc,Nat.mem_divisors] at hx ⊢
     obtain ⟨⟨⟨ha1,_⟩,⟨hb1,_⟩,⟨hc1,_⟩⟩,hmul⟩:=hx
     have hmul': x.1*(x.2.1*x.2.2)=m:=by linarith [mul_assoc x.1 x.2.1 x.2.2]
     have hq: x.2.1*x.2.2=m/x.1:=by rw [← hmul',Nat.mul_div_cancel_left _ (by omega)]
     refine ⟨⟨⟨x.2.1*x.2.2,hmul'.symm⟩,by omega⟩,⟨⟨⟨hb1,?_⟩,⟨hc1,?_⟩⟩,hq⟩⟩
     · rw [← hq]; exact Nat.le_mul_of_pos_right _ (by omega)
     · rw [← hq]; exact Nat.le_mul_of_pos_left _ (by omega)
   · intro p _; rfl
   · intro x _; rfl
 rw [q53]
 have hstep: ∑ a∈n.divisors,divK 3 (n/a) =
     ∑ a∈n.divisors,((Icc 1 (n/a) ×ˢ Icc 1 (n/a) ×ˢ Icc 1 (n/a)).filter
       (fun x=>x.1*x.2.1*x.2.2=n/a)).card:=by
   refine sum_congr rfl fun a ha=>?_
   have ha_dvd:=Nat.dvd_of_mem_divisors ha
   have ha_pos:=Nat.pos_of_mem_divisors ha
   exact h3 (n/a) (Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos)
 rw [hstep,← Finset.card_sigma]
 refine Finset.card_nbij' (fun p=>(p.1,p.2.1,p.2.2.1,p.2.2.2))
   (fun x=>⟨x.1,(x.2.1,x.2.2.1,x.2.2.2)⟩) ?_ ?_ ?_ ?_
 · intro p hp
   simp only [Finset.mem_coe,Finset.mem_sigma,mem_filter,Finset.mem_product,mem_Icc,Nat.mem_divisors] at hp ⊢
   obtain ⟨⟨ha_dvd,hn0⟩,⟨⟨⟨hb1,hbn⟩,⟨hc1,hcn⟩,⟨hd1,hdn⟩⟩,hbcd⟩⟩:=hp
   have ha_pos: 1≤ p.1:=Nat.pos_of_dvd_of_pos ha_dvd (by omega)
   have ha_le: p.1≤ n:=Nat.le_of_dvd (by omega) ha_dvd
   have hdiv_le: n/p.1≤ n:=Nat.div_le_self n p.1
   refine ⟨⟨⟨ha_pos,ha_le⟩,⟨hb1,hbn.trans hdiv_le⟩,⟨hc1,hcn.trans hdiv_le⟩,⟨hd1,hdn.trans hdiv_le⟩⟩,?_⟩
   calc p.1*p.2.1*p.2.2.1*p.2.2.2=p.1*(p.2.1*p.2.2.1*p.2.2.2):=by ring
     _ = p.1*(n/p.1):=by rw [hbcd]
     _ = n:=Nat.mul_div_cancel' ha_dvd
 · intro x hx
   simp only [Finset.mem_coe,Finset.mem_sigma,mem_filter,Finset.mem_product,mem_Icc,Nat.mem_divisors] at hx ⊢
   obtain ⟨⟨⟨ha1,_⟩,⟨hb1,_⟩,⟨hc1,_⟩,⟨hd1,_⟩⟩,hmul⟩:=hx
   have hmul': x.1*(x.2.1*x.2.2.1*x.2.2.2)=n:=by
     calc x.1*(x.2.1*x.2.2.1*x.2.2.2)=x.1*x.2.1*x.2.2.1*x.2.2.2:=by ring
       _ = n:=hmul
   have hq: x.2.1*x.2.2.1*x.2.2.2=n/x.1:=by rw [← hmul',Nat.mul_div_cancel_left _ (by omega)]
   refine ⟨⟨⟨x.2.1*x.2.2.1*x.2.2.2,hmul'.symm⟩,by omega⟩,⟨⟨⟨hb1,?_⟩,⟨hc1,?_⟩,⟨hd1,?_⟩⟩,hq⟩⟩
   · rw [← hq]; exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
   · rw [← hq]; exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
   · rw [← hq]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
 · intro p _; rfl
 · intro x _; rfl
lemma q59 (n:ℕ) (hn: 1≤ n) :
   n.divisors.card^2 =
     ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
       (fun x=>x.1*x.2.1*x.2.2.1*x.2.2.2=n∧Nat.Coprime x.2.1 x.2.2.1)).card:=by
 rw [sq,← Finset.card_product]
 refine Finset.card_nbij'
   (fun p =>
     let g:=Nat.gcd p.1 p.2
     (g,p.1/g,p.2/g,n/(g*(p.1/g)*(p.2/g))))
   (fun x=>(x.1*x.2.1,x.1*x.2.2.1)) ?_ ?_ ?_ ?_
 · intro p hp
   simp only [Finset.mem_coe,Finset.mem_product,Nat.mem_divisors] at hp
   simp only [Finset.mem_coe,mem_filter,Finset.mem_product,mem_Icc]
   set g:=Nat.gcd p.1 p.2
   have hp1_pos: 0 < p.1:=Nat.pos_of_dvd_of_pos hp.1.1 (by omega)
   have hp2_pos: 0 < p.2:=Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
   have hg_pos: 0 < g:=Nat.gcd_pos_of_pos_left _ hp1_pos
   have hcop: Nat.Coprime (p.1/g) (p.2/g):=Nat.coprime_div_gcd_div_gcd hg_pos
   have ha_eq: g*(p.1/g)=p.1:=Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
   have hb_eq: g*(p.2/g)=p.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
   have hlcm_eq: Nat.lcm p.1 p.2=g*(p.1/g)*(p.2/g):=by
     have h1:=Nat.gcd_mul_lcm p.1 p.2
     have h2: g*(g*(p.1/g)*(p.2/g))=p.1*p.2:=by
       calc g*(g*(p.1/g)*(p.2/g))=(g*(p.1/g))*(g*(p.2/g)):=by ring
         _ = p.1*p.2:=by rw [ha_eq,hb_eq]
     exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
   have hdvd_n: g*(p.1/g)*(p.2/g) ∣ n:=by rw [← hlcm_eq]; exact Nat.lcm_dvd hp.1.1 hp.2.1
   have hprod_pos: 0 < g*(p.1/g)*(p.2/g):=by rw [← hlcm_eq]; exact Nat.lcm_pos hp1_pos hp2_pos
   have hprod_le: g*(p.1/g)*(p.2/g)≤ n:=Nat.le_of_dvd (by omega) hdvd_n
   have hp1_le: p.1≤ n:=Nat.le_of_dvd (by omega) hp.1.1
   have hp2_le: p.2≤ n:=Nat.le_of_dvd (by omega) hp.2.1
   refine ⟨⟨⟨hg_pos,(Nat.gcd_le_left _ hp1_pos).trans hp1_le⟩,
     ⟨Nat.div_pos (Nat.gcd_le_left _ hp1_pos) hg_pos,(Nat.div_le_self _ _).trans hp1_le⟩,
     ⟨Nat.div_pos (Nat.gcd_le_right _ hp2_pos) hg_pos,(Nat.div_le_self _ _).trans hp2_le⟩,
     ⟨Nat.div_pos hprod_le hprod_pos,Nat.div_le_self _ _⟩⟩,
     Nat.mul_div_cancel' hdvd_n,hcop⟩
 · intro x hx
   simp only [Finset.mem_coe,mem_filter,Finset.mem_product,mem_Icc] at hx
   simp only [Finset.mem_coe,Finset.mem_product,Nat.mem_divisors]
   obtain ⟨_,hmul,_⟩:=hx
   refine ⟨⟨⟨x.2.2.1*x.2.2.2,?_⟩,by omega⟩,⟨⟨x.2.1*x.2.2.2,?_⟩,by omega⟩⟩
   · calc n=x.1*x.2.1*x.2.2.1*x.2.2.2:=hmul.symm
       _ = (x.1*x.2.1)*(x.2.2.1*x.2.2.2):=by ring
   · calc n=x.1*x.2.1*x.2.2.1*x.2.2.2:=hmul.symm
       _ = (x.1*x.2.2.1)*(x.2.1*x.2.2.2):=by ring
 · intro p hp
   simp only [Finset.mem_coe,Finset.mem_product,Nat.mem_divisors] at hp
   ext
   · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
   · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
 · intro x hx
   simp only [Finset.mem_coe,mem_filter,Finset.mem_product,mem_Icc] at hx
   obtain ⟨⟨⟨hg1,_⟩,⟨ha1,_⟩,⟨hb1,_⟩,⟨hc1,_⟩⟩,hmul,hcop⟩:=hx
   have hgcd: Nat.gcd (x.1*x.2.1) (x.1*x.2.2.1)=x.1:=by rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]
   dsimp only
   rw [hgcd,Nat.mul_div_cancel_left _ (by omega),Nat.mul_div_cancel_left _ (by omega)]
   have hdiv_c: n/(x.1*x.2.1*x.2.2.1)=x.2.2.2:=by rw [← hmul,Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))]
   rw [hdiv_c]
lemma q60 (n:ℕ): n.divisors.card^2≤ divK 4 n:=by
 by_cases hn: n=0
 · subst hn; simp [divK]
 · rw [q59 n (by omega),q58 n (by omega)]
   exact Finset.card_le_card fun x hx=>by
     simp only [mem_filter] at hx ⊢
     exact ⟨hx.1,hx.2.1⟩
lemma q61 (n:ℕ) (hn: 1≤ n) :
   ((n.divisors.card:ℤ)^2) =
     ∑ m∈Icc 1 n,if m^2 ∣ n then (moebius m:ℤ)*(divK 4 (n/m^2):ℤ) else 0:=by
 let S:=(Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
   (fun x=>x.1*x.2.1*x.2.2.1*x.2.2.2=n)
 have hlhs: ((n.divisors.card:ℤ)^2) =
     ∑ x∈S,if Nat.Coprime x.2.1 x.2.2.1 then (1:ℤ) else 0:=by
   have hc:=q59 n hn
   have hfilt: S.filter (fun x=>Nat.Coprime x.2.1 x.2.2.1) =
       (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
         (fun x=>x.1*x.2.1*x.2.2.1*x.2.2.2=n∧Nat.Coprime x.2.1 x.2.2.1):=by
     ext x; simp only [S,mem_filter,and_assoc]
   rw [← Finset.sum_filter,hfilt,sum_const,nsmul_eq_mul,mul_one,← hc]
   push_cast; rfl
 have hmob: ∀ x∈S,(if Nat.Coprime x.2.1 x.2.2.1 then (1:ℤ) else 0) =
     ∑ m∈Icc 1 n,if m ∣ x.2.1∧m ∣ x.2.2.1 then (moebius m:ℤ) else 0:=by
   intro x hx
   simp only [S,mem_filter,Finset.mem_product,mem_Icc] at hx
   set g:=Nat.gcd x.2.1 x.2.2.1
   have hg_pos: 1≤ g:=Nat.gcd_pos_of_pos_left _ (by omega)
   have hsum_g: (∑ m∈g.divisors,(moebius m:ℤ)) =
       if g=1 then 1 else 0:=q50 g hg_pos
   have hcop_iff: Nat.Coprime x.2.1 x.2.2.1 ↔ g=1:=Iff.rfl
   rw [if_congr hcop_iff rfl rfl,← hsum_g,← Finset.sum_filter]
   congr 1
   ext m
   simp only [Nat.mem_divisors,mem_filter,mem_Icc]
   have hdvd_iff: m ∣ g ↔ m ∣ x.2.1∧m ∣ x.2.2.1:=Nat.dvd_gcd_iff
   rw [hdvd_iff]
   constructor
   · rintro ⟨⟨hm1,hm2⟩,_⟩
     have hx21_pos: 0 < x.2.1:=by omega
     exact ⟨⟨Nat.pos_of_dvd_of_pos hm1 hx21_pos,(Nat.le_of_dvd hx21_pos hm1).trans hx.1.2.1.2⟩,hm1,hm2⟩
   · rintro ⟨_,hm1,hm2⟩
     exact ⟨⟨hm1,hm2⟩,by omega⟩
 rw [hlhs,sum_congr rfl hmob,sum_comm]
 refine sum_congr rfl fun m hm=>?_
 have hm1: 1≤ m:=(mem_Icc.mp hm).1
 by_cases hmdvd: m^2 ∣ n
 · rw [if_pos hmdvd]
   have hfilt_eq: ∑ x∈S,(if m ∣ x.2.1∧m ∣ x.2.2.1 then (moebius m:ℤ) else 0) =
       (moebius m:ℤ)*((S.filter (fun x=>m ∣ x.2.1∧m ∣ x.2.2.1)).card:ℤ):=by
     rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm]
   rw [hfilt_eq]
   congr 1
   norm_cast
   have hq_pos: 1≤ n/m^2:=Nat.div_pos (Nat.le_of_dvd (by omega) hmdvd) (by positivity)
   rw [q58 (n/m^2) hq_pos]
   refine Finset.card_nbij'
     (fun x=>(x.1,x.2.1/m,x.2.2.1/m,x.2.2.2))
     (fun y=>(y.1,m*y.2.1,m*y.2.2.1,y.2.2.2)) ?_ ?_ ?_ ?_
   · intro x hx
     simp only [Finset.mem_coe,S,mem_filter,Finset.mem_product,mem_Icc] at hx ⊢
     obtain ⟨⟨⟨⟨ha1,_⟩,⟨hb1,_⟩,⟨hc1,_⟩,⟨hd1,_⟩⟩,hmul⟩,hmb,hmc⟩:=hx
     have hmul_q: x.1*(x.2.1/m)*(x.2.2.1/m)*x.2.2.2=n/m^2:=by
       have h1: m^2*(x.1*(x.2.1/m)*(x.2.2.1/m)*x.2.2.2)=n:=by
         calc m^2*(x.1*(x.2.1/m)*(x.2.2.1/m)*x.2.2.2)
            =x.1*(m*(x.2.1/m))*(m*(x.2.2.1/m))*x.2.2.2:=by ring
           _ = x.1*x.2.1*x.2.2.1*x.2.2.2:=by rw [Nat.mul_div_cancel' hmb,Nat.mul_div_cancel' hmc]
           _ = n:=hmul
       rw [← h1,Nat.mul_div_cancel_left _ (by positivity)]
     have hb': 1≤ x.2.1/m:=Nat.div_pos (Nat.le_of_dvd (by omega) hmb) (by omega)
     have hc': 1≤ x.2.2.1/m:=Nat.div_pos (Nat.le_of_dvd (by omega) hmc) (by omega)
     refine ⟨⟨⟨ha1,?_⟩,⟨hb',?_⟩,⟨hc',?_⟩,⟨hd1,?_⟩⟩,hmul_q⟩
     · rw [← hmul_q]; exact (Nat.le_mul_of_pos_right _ (by omega)).trans
         ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))
     · rw [← hmul_q]; exact (Nat.le_mul_of_pos_left _ (by omega)).trans
         ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))
     · rw [← hmul_q]; exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))).trans
         (Nat.le_mul_of_pos_right _ (by omega))
     · rw [← hmul_q]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
   · intro y hy
     simp only [Finset.mem_coe,S,mem_filter,Finset.mem_product,mem_Icc] at hy ⊢
     obtain ⟨⟨⟨ha1,_⟩,⟨hb1,_⟩,⟨hc1,_⟩,⟨hd1,_⟩⟩,hmul_q⟩:=hy
     have hmul: y.1*(m*y.2.1)*(m*y.2.2.1)*y.2.2.2=n:=by
       calc y.1*(m*y.2.1)*(m*y.2.2.1)*y.2.2.2
          =m^2*(y.1*y.2.1*y.2.2.1*y.2.2.2):=by ring
         _ = m^2*(n/m^2):=by rw [hmul_q]
         _ = n:=Nat.mul_div_cancel' hmdvd
     refine ⟨⟨⟨⟨ha1,?_⟩,⟨Nat.mul_pos hm1 hb1,?_⟩,⟨Nat.mul_pos hm1 hc1,?_⟩,⟨hd1,?_⟩⟩,hmul⟩,dvd_mul_right m y.2.1,dvd_mul_right m y.2.2.1⟩
     · rw [← hmul]; exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 hb1)).trans
         ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 hc1)).trans (Nat.le_mul_of_pos_right _ (by omega)))
     · rw [← hmul]; exact (Nat.le_mul_of_pos_left _ (by omega)).trans
         ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hm1 hc1)).trans (Nat.le_mul_of_pos_right _ (by omega)))
     · rw [← hmul]; exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.mul_pos hm1 hb1))).trans
         (Nat.le_mul_of_pos_right _ (by omega))
     · rw [← hmul]; exact Nat.le_mul_of_pos_left _
         (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hm1 hb1)) (Nat.mul_pos hm1 hc1))
   · intro x hx
     simp only [Finset.mem_coe,mem_filter] at hx
     ext
     · rfl
     · exact Nat.mul_div_cancel' hx.2.1
     · exact Nat.mul_div_cancel' hx.2.2
     · rfl
   · intro y _
     ext
     · rfl
     · exact Nat.mul_div_cancel_left _ (by omega)
     · exact Nat.mul_div_cancel_left _ (by omega)
     · rfl
 · rw [if_neg hmdvd]
   refine Finset.sum_eq_zero fun x hx=>?_
   simp only [S,mem_filter] at hx
   have hnot: ¬ (m ∣ x.2.1∧m ∣ x.2.2.1):=by
     rintro ⟨h1,h2⟩
     apply hmdvd
     rcases h1 with ⟨b,hb⟩
     rcases h2 with ⟨c,hc⟩
     refine ⟨x.1*b*c*x.2.2.2,?_⟩
     calc n=x.1*x.2.1*x.2.2.1*x.2.2.2:=hx.2.symm
       _ = x.1*(m*b)*(m*c)*x.2.2.2:=by rw [hb,hc]
       _ = m^2*(x.1*b*c*x.2.2.2):=by ring
   exact if_neg hnot
lemma q62 (n:ℕ): (n.divisors.card:ℝ)≤ 2*Real.sqrt (n:ℝ):=by
 by_cases hn: n=0
 · subst hn; simp
 · let A:=n.divisors.filter (fun d=>d*d≤ n)
   let B:=n.divisors.filter (fun d=>n < d*d)
   have hA_sub: A ⊆ Icc 1 (Nat.sqrt n):=by
     intro d hd
     simp only [A,mem_filter,mem_Icc] at hd ⊢
     exact ⟨Nat.pos_of_mem_divisors hd.1,Nat.le_sqrt.mpr hd.2⟩
   have hB_img: B.image (fun d=>n/d) ⊆ Icc 1 (Nat.sqrt n):=by
     intro q hq
     rcases Finset.mem_image.mp hq with ⟨d,hd,rfl⟩
     simp only [B,mem_filter,mem_Icc] at hd ⊢
     have hd_dvd:=Nat.dvd_of_mem_divisors hd.1
     have hd_pos:=Nat.pos_of_mem_divisors hd.1
     refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos,Nat.le_sqrt.mpr ?_⟩
     have hmul: d*(n/d)=n:=Nat.mul_div_cancel' hd_dvd
     have hlt: n/d < d:=by nlinarith [hd.2,hmul]
     nlinarith [hmul,hlt]
   have hB_inj: Set.InjOn (fun d:ℕ=>n/d) (B: Set ℕ):=by
     intro x hx y hy hxy
     dsimp only at hxy
     simp only [Finset.mem_coe,B,mem_filter] at hx hy
     have hx1: x*(n/x)=n:=Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx.1)
     have hy1: y*(n/y)=n:=Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hy.1)
     have hq_pos: 0 < n/x:=Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx.1))
       (Nat.pos_of_mem_divisors hx.1)
     rw [← hxy] at hy1
     exact Nat.eq_of_mul_eq_mul_right hq_pos (hx1.trans hy1.symm)
   have hcard: n.divisors.card≤ 2*Nat.sqrt n:=by
     have hunion: A ∪ B=n.divisors:=by
       ext d; simp only [A,B,Finset.mem_union,mem_filter]
       constructor
       · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
       · intro h; by_cases hle: d*d≤ n
         · exact Or.inl ⟨h,hle⟩
         · exact Or.inr ⟨h,by omega⟩
     have hA_le: A.card≤ Nat.sqrt n:=(Finset.card_le_card hA_sub).trans (by simp)
     have hB_le: B.card≤ Nat.sqrt n:=by
       rw [← Finset.card_image_of_injOn hB_inj]
       exact (Finset.card_le_card hB_img).trans (by simp)
     calc n.divisors.card=(A ∪ B).card:=by rw [hunion]
       _ ≤ A.card+B.card:=Finset.card_union_le A B
       _ ≤ 2*Nat.sqrt n:=by omega
   have hsqrt_le: (Nat.sqrt n:ℝ)≤ Real.sqrt (n:ℝ):=by
     rw [Real.le_sqrt (cast_nonneg _) (cast_nonneg _),sq]
     exact_mod_cast Nat.sqrt_le n
   calc (n.divisors.card:ℝ)≤ ((2*Nat.sqrt n:ℕ):ℝ):=by exact_mod_cast hcard
     _ = 2*(Nat.sqrt n:ℝ):=by push_cast; rfl
     _ ≤ 2*Real.sqrt (n:ℝ):=by linarith
lemma q63 {f g:ℕ->ℂ} (hf0: f 0=0) (hg0: g 0=0)
   (hf: Summable (fun n=>‖f n‖)) (hg: Summable (fun n=>‖g n‖)) :
   let h:ℕ->ℂ:=fun k=>∑ d∈k.divisors,f d*g (k/d)
   Summable h∧(∑' m:ℕ,f m)*(∑' n:ℕ,g n)=∑' k:ℕ,h k:=by
 intro h
 have hf_sum: Summable f:=Summable.of_norm hf
 have hg_sum: Summable g:=Summable.of_norm hg
 have hnorm_partial: ∀ N:ℕ,∑ k∈range N,‖h k‖≤ (∑' m:ℕ,‖f m‖)*(∑' n:ℕ,‖g n‖):=by
   intro N
   have hle1: ∑ k∈range N,‖h k‖ ≤
       ∑ k∈range N,∑ d∈k.divisors,‖f d‖*‖g (k/d)‖ :=
     sum_le_sum fun k _=>(norm_sum_le _ _).trans
       (sum_le_sum fun d _=>by rw [norm_mul])
   have hbij: ∑ k∈range N,∑ d∈k.divisors,‖f d‖*‖g (k/d)‖ ≤
       (∑ m∈range N,‖f m‖)*(∑ n∈range N,‖g n‖):=by
     have hsig: ∑ k∈range N,∑ d∈k.divisors,‖f d‖*‖g (k/d)‖ =
         ∑ p∈(range N).sigma (fun k=>k.divisors),‖f p.2‖*‖g (p.1/p.2)‖:=by
       rw [Finset.sum_sigma]
     have hprod: (∑ m∈range N,‖f m‖)*(∑ n∈range N,‖g n‖) =
         ∑ q∈range N ×ˢ range N,‖f q.1‖*‖g q.2‖:=by
       rw [Finset.sum_product]; dsimp only; rw [Finset.sum_mul_sum]
     rw [hsig,hprod]
     have hinj: ∀ p∈(range N).sigma (fun k=>k.divisors),
         (p.2,p.1/p.2)∈range N ×ˢ range N:=by
       intro p hp
       simp only [Finset.mem_sigma,Finset.mem_range,Nat.mem_divisors,Finset.mem_product] at hp ⊢
       obtain ⟨hkN,hdvd,hk0⟩:=hp
       exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd).trans_lt hkN,(Nat.div_le_self p.1 p.2).trans_lt hkN⟩
     have heq_img: ∑ p∈(range N).sigma (fun k=>k.divisors),‖f p.2‖*‖g (p.1/p.2)‖ =
         ∑ q∈((range N).sigma (fun k=>k.divisors)).image (fun p=>(p.2,p.1/p.2)),‖f q.1‖*‖g q.2‖:=by
       refine (Finset.sum_image (f:=fun q: ℕ × ℕ=>‖f q.1‖*‖g q.2‖)
         (g:=fun p: Σ _:ℕ,ℕ=>(p.2,p.1/p.2)) ?_).symm
       intro x hx y hy hxy
       simp only [Finset.mem_coe,Finset.mem_sigma,Nat.mem_divisors] at hx hy
       have h1: x.2=y.2:=congr_arg Prod.fst hxy
       have h2: x.1/x.2=y.1/y.2:=congr_arg Prod.snd hxy
       have h3: x.1=y.1:=by
         calc x.1=x.2*(x.1/x.2):=(Nat.mul_div_cancel' hx.2.1).symm
           _ = y.2*(y.1/y.2):=by rw [h2,h1]
           _ = y.1:=Nat.mul_div_cancel' hy.2.1
       exact Sigma.ext h3 (heq_of_eq h1)
     rw [heq_img]
     refine sum_le_sum_of_subset_of_nonneg (fun q hq=>?_) (fun _ _ _=>by positivity)
     rcases Finset.mem_image.mp hq with ⟨p,hp,rfl⟩
     exact hinj p hp
   have hf_le: ∑ m∈range N,‖f m‖≤ ∑' m:ℕ,‖f m‖:=hf.sum_le_tsum (range N) (fun _ _=>norm_nonneg _)
   have hg_le: ∑ n∈range N,‖g n‖≤ ∑' n:ℕ,‖g n‖:=hg.sum_le_tsum (range N) (fun _ _=>norm_nonneg _)
   exact hle1.trans (hbij.trans (mul_le_mul hf_le hg_le (sum_nonneg fun _ _=>norm_nonneg _)
     (tsum_nonneg fun _=>norm_nonneg _)))
 have hh_norm: Summable (fun k:ℕ=>‖h k‖):=summable_of_sum_range_le (fun _=>norm_nonneg _) hnorm_partial
 have hh_sum: Summable h:=Summable.of_norm hh_norm
 refine ⟨hh_sum,?_⟩
 have hlim_lhs: Tendsto (fun N:ℕ=>(∑ m∈range (N+1),f m)*(∑ n∈range (N+1),g n))
     atTop (𝓝 ((∑' m:ℕ,f m)*(∑' n:ℕ,g n))) :=
   (hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul
     (hg_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
 have hlim_rhs: Tendsto (fun N:ℕ=>∑ k∈range (N+1),h k) atTop (𝓝 (∑' k:ℕ,h k)):=hh_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 have hdiff_bound: ∀ N:ℕ,1≤ N ->
     ‖(∑ m∈range (N+1),f m)*(∑ n∈range (N+1),g n) -
       ∑ k∈range (N+1),h k‖ ≤
     (∑' m:ℕ,‖f (m+Nat.sqrt N)‖)*(∑' n:ℕ,‖g n‖) +
     (∑' m:ℕ,‖f m‖)*(∑' n:ℕ,‖g (n+Nat.sqrt N)‖):=by
   intro N hN
   let P:=Icc 1 N ×ˢ Icc 1 N
   let P_le:=P.filter (fun q=>q.1*q.2≤ N)
   let P_gt:=P.filter (fun q=>N < q.1*q.2)
   have hprod_eq: (∑ m∈range (N+1),f m)*(∑ n∈range (N+1),g n) =
       ∑ q∈P,f q.1*g q.2:=by
     have hr: ∀ s:ℕ->ℂ,s 0=0->∑ m∈range (N+1),s m=∑ m∈Icc 1 N,s m:=by
       intro s hs0
       rw [Finset.sum_range_succ',hs0,add_zero]
       refine Finset.sum_nbij' (·+1) (· - 1) ?_ ?_ ?_ ?_ ?_
       · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
       · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
       · intro x _; omega
       · intro x hx; simp only [mem_Icc] at hx; omega
       · intro _ _; rfl
     rw [hr f hf0,hr g hg0,Finset.sum_mul_sum]; dsimp only [P]; rw [Finset.sum_product]
   have hh_eq: ∑ k∈range (N+1),h k=∑ q∈P_le,f q.1*g q.2:=by
     have hh0: h 0=0:=by simp [h]
     have hr: ∑ k∈range (N+1),h k=∑ k∈Icc 1 N,h k:=by
       rw [Finset.sum_range_succ',hh0,add_zero]
       refine Finset.sum_nbij' (·+1) (· - 1) ?_ ?_ ?_ ?_ ?_
       · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
       · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
       · intro x _; omega
       · intro x hx; simp only [mem_Icc] at hx; omega
       · intro _ _; rfl
     rw [hr]
     simp only [h]
     have hsig: ∑ k∈Icc 1 N,∑ d∈k.divisors,f d*g (k/d) =
         ∑ p∈(Icc 1 N).sigma (fun k=>k.divisors),f p.2*g (p.1/p.2):=by
       rw [Finset.sum_sigma]
     rw [hsig]
     refine Finset.sum_nbij' (fun p=>(p.2,p.1/p.2)) (fun q=>⟨q.1*q.2,q.1⟩) ?_ ?_ ?_ ?_ ?_
     · intro p hp
       simp only [Finset.mem_sigma,mem_Icc,Nat.mem_divisors,P_le,P,mem_filter,Finset.mem_product] at hp ⊢
       obtain ⟨⟨hk1,hkN⟩,⟨hdvd,_⟩⟩:=hp
       have hd1: 1≤ p.2:=Nat.pos_of_dvd_of_pos hdvd (by omega)
       have hdle: p.2≤ p.1:=Nat.le_of_dvd (by omega) hdvd
       have hmul: p.2*(p.1/p.2)=p.1:=Nat.mul_div_cancel' hdvd
       exact ⟨⟨⟨hd1,hdle.trans hkN⟩,Nat.div_pos hdle hd1,(Nat.div_le_self _ _).trans hkN⟩,hmul.le.trans hkN⟩
     · intro q hq
       simp only [Finset.mem_sigma,mem_Icc,Nat.mem_divisors,P_le,P,mem_filter,Finset.mem_product] at hq ⊢
       obtain ⟨⟨⟨hm1,_⟩,⟨hn1,_⟩⟩,hmul⟩:=hq
       exact ⟨⟨Nat.mul_pos hm1 hn1,hmul⟩,dvd_mul_right q.1 q.2,Nat.mul_ne_zero (by omega) (by omega)⟩
     · intro p hp
       simp only [Finset.mem_sigma,Nat.mem_divisors] at hp
       exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) HEq.rfl
     · intro q hq
       simp only [P_le,P,mem_filter,Finset.mem_product,mem_Icc] at hq
       ext
       · rfl
       · exact Nat.mul_div_cancel_left q.2 (by omega)
     · intro _ _; rfl
   have hdisj: Disjoint P_le P_gt:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>by omega
   have hunion: P_le ∪ P_gt=P:=by
     ext q; simp only [P_le,P_gt,Finset.mem_union,mem_filter]
     constructor
     · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
     · intro h; by_cases hle: q.1*q.2≤ N
       · exact Or.inl ⟨h,hle⟩
       · exact Or.inr ⟨h,by omega⟩
   rw [hprod_eq,hh_eq,← hunion,sum_union hdisj,add_sub_cancel_left]
   let M:=Nat.sqrt N
   let Q1:=Icc M N ×ˢ Icc 1 N
   let Q2:=Icc 1 N ×ˢ Icc M N
   have hsub: P_gt ⊆ Q1 ∪ Q2:=by
     intro q hq
     simp only [P_gt,P,Q1,Q2,mem_filter,Finset.mem_union,Finset.mem_product,mem_Icc] at hq ⊢
     obtain ⟨⟨⟨hm1,hmN⟩,⟨hn1,hnN⟩⟩,hgt⟩:=hq
     by_cases hmM: M≤ q.1
     · exact Or.inl ⟨⟨hmM,hmN⟩,⟨hn1,hnN⟩⟩
     · refine Or.inr ⟨⟨hm1,hmN⟩,⟨?_,hnN⟩⟩
       have hM2: N < (M+1)*(M+1):=by
         have:=Nat.lt_succ_sqrt N
         exact this
       by_contra hlt
       push Not at hlt
       have hle1: q.1≤ M:=by omega
       have hle2: q.2≤ M:=by omega
       have hMsq: M*M≤ N:=Nat.sqrt_le N
       have: q.1*q.2≤ M*M:=Nat.mul_le_mul hle1 hle2
       omega
   have hnorm_sum: ‖∑ q∈P_gt,f q.1*g q.2‖ ≤
       (∑ q∈Q1,‖f q.1‖*‖g q.2‖)+(∑ q∈Q2,‖f q.1‖*‖g q.2‖):=by
     calc ‖∑ q∈P_gt,f q.1*g q.2‖
        ≤ ∑ q∈P_gt,‖f q.1‖*‖g q.2‖:=(norm_sum_le _ _).trans (sum_le_sum fun q _=>by rw [norm_mul])
       _ ≤ ∑ q∈Q1 ∪ Q2,‖f q.1‖*‖g q.2‖:=sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>by positivity
       _ ≤ (∑ q∈Q1,‖f q.1‖*‖g q.2‖)+(∑ q∈Q2,‖f q.1‖*‖g q.2‖):=by
           have hu:=Finset.sum_union_inter (s₁:=Q1) (s₂:=Q2) (f:=fun q: ℕ × ℕ=>‖f q.1‖*‖g q.2‖)
           have hi: 0≤ ∑ q∈Q1 ∩ Q2,‖f q.1‖*‖g q.2‖:=sum_nonneg fun _ _=>by positivity
           linarith
   have hQ1: ∑ q∈Q1,‖f q.1‖*‖g q.2‖≤ (∑' m:ℕ,‖f (m+M)‖)*(∑' n:ℕ,‖g n‖):=by
     dsimp only [Q1]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
     have h1: ∑ m∈Icc M N,‖f m‖≤ ∑' m:ℕ,‖f (m+M)‖:=by
       have hsum_shift: Summable (fun m:ℕ=>‖f (m+M)‖):=hf.comp_injective (add_left_injective M)
       have heq: ∑ m∈Icc M N,‖f m‖=∑ m∈range (N+1 - M),‖f (m+M)‖:=by
         refine Finset.sum_nbij' (· - M) (·+M) ?_ ?_ ?_ ?_ ?_
         · intro x hx; simp only [mem_Icc,Finset.mem_range] at hx ⊢; omega
         · intro x hx; simp only [mem_Icc,Finset.mem_range] at hx ⊢; omega
         · intro x hx; simp only [mem_Icc] at hx; omega
         · intro x _; omega
         · intro x hx; simp only [mem_Icc] at hx; congr 2; omega
       rw [heq]
       exact hsum_shift.sum_le_tsum _ (fun _ _=>norm_nonneg _)
     have h2: ∑ n∈Icc 1 N,‖g n‖≤ ∑' n:ℕ,‖g n‖:=hg.sum_le_tsum _ (fun _ _=>norm_nonneg _)
     exact mul_le_mul h1 h2 (sum_nonneg fun _ _=>norm_nonneg _) (tsum_nonneg fun _=>norm_nonneg _)
   have hQ2: ∑ q∈Q2,‖f q.1‖*‖g q.2‖≤ (∑' m:ℕ,‖f m‖)*(∑' n:ℕ,‖g (n+M)‖):=by
     dsimp only [Q2]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
     have h1: ∑ m∈Icc 1 N,‖f m‖≤ ∑' m:ℕ,‖f m‖:=hf.sum_le_tsum _ (fun _ _=>norm_nonneg _)
     have h2: ∑ n∈Icc M N,‖g n‖≤ ∑' n:ℕ,‖g (n+M)‖:=by
       have hsum_shift: Summable (fun n:ℕ=>‖g (n+M)‖):=hg.comp_injective (add_left_injective M)
       have heq: ∑ n∈Icc M N,‖g n‖=∑ n∈range (N+1 - M),‖g (n+M)‖:=by
         refine Finset.sum_nbij' (· - M) (·+M) ?_ ?_ ?_ ?_ ?_
         · intro x hx; simp only [mem_Icc,Finset.mem_range] at hx ⊢; omega
         · intro x hx; simp only [mem_Icc,Finset.mem_range] at hx ⊢; omega
         · intro x hx; simp only [mem_Icc] at hx; omega
         · intro x _; omega
         · intro x hx; simp only [mem_Icc] at hx; congr 2; omega
       rw [heq]
       exact hsum_shift.sum_le_tsum _ (fun _ _=>norm_nonneg _)
     exact mul_le_mul h1 h2 (sum_nonneg fun _ _=>norm_nonneg _) (tsum_nonneg fun _=>norm_nonneg _)
   exact hnorm_sum.trans (add_le_add hQ1 hQ2)
 have hsqrt_top: Tendsto Nat.sqrt atTop atTop:=by
   rw [tendsto_atTop_atTop]
   intro b
   refine ⟨b*b,fun n hn=>Nat.le_sqrt.mpr hn⟩
 have htail_f: Tendsto (fun N:ℕ=>∑' m:ℕ,‖f (m+Nat.sqrt N)‖) atTop (𝓝 0):=by
   have hbase: Tendsto (fun K:ℕ=>∑' m:ℕ,‖f (m+K)‖) atTop (𝓝 0):=by
     have hsub:=(tendsto_const_nhds (x:=∑' m:ℕ,‖f m‖)).sub hf.hasSum.tendsto_sum_nat
     rw [sub_self] at hsub
     refine hsub.congr fun K=>?_
     have hsplit:=hf.sum_add_tsum_nat_add K
     linarith
   exact hbase.comp hsqrt_top
 have htail_g: Tendsto (fun N:ℕ=>∑' n:ℕ,‖g (n+Nat.sqrt N)‖) atTop (𝓝 0):=by
   have hbase: Tendsto (fun K:ℕ=>∑' n:ℕ,‖g (n+K)‖) atTop (𝓝 0):=by
     have hsub:=(tendsto_const_nhds (x:=∑' n:ℕ,‖g n‖)).sub hg.hasSum.tendsto_sum_nat
     rw [sub_self] at hsub
     refine hsub.congr fun K=>?_
     have hsplit:=hg.sum_add_tsum_nat_add K
     linarith
   exact hbase.comp hsqrt_top
 have hzero: Tendsto (fun N: ℕ =>
     (∑ m∈range (N+1),f m)*(∑ n∈range (N+1),g n) -
       ∑ k∈range (N+1),h k) atTop (𝓝 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have hbound_zero: Tendsto (fun N: ℕ =>
       (∑' m:ℕ,‖f (m+Nat.sqrt N)‖)*(∑' n:ℕ,‖g n‖) +
       (∑' m:ℕ,‖f m‖)*(∑' n:ℕ,‖g (n+Nat.sqrt N)‖)) atTop (𝓝 0):=by
     simpa using (htail_f.mul_const (∑' n:ℕ,‖g n‖)).add (htail_g.const_mul (∑' m:ℕ,‖f m‖))
   exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
     (Filter.eventually_ge_atTop 1 |>.mono fun N hN=>hdiff_bound N hN) hbound_zero
 have hdiff_lim:=hlim_lhs.sub hlim_rhs
 have heq0:=tendsto_nhds_unique hdiff_lim hzero
 exact sub_eq_zero.mp heq0
lemma q64 :
   ∑' m:ℕ,(moebius m:ℝ)/(m:ℝ)^2=6/Real.pi^2:=by
 have hsum_inv2: Summable (fun n:ℕ=>(1:ℝ)/(n:ℝ)^2):=hasSum_zeta_two.summable
 let f:ℕ->ℂ:=fun m=>((moebius m:ℝ)/(m:ℝ)^2:ℝ)
 let g:ℕ->ℂ:=fun n=>if n=0 then 0 else (((1:ℝ)/(n:ℝ)^2:ℝ):ℂ)
 have hf_norm: Summable (fun m=>‖f m‖):=by
   refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>?_) hsum_inv2
   dsimp [f]
   rw [norm_real,norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (cast_nonneg (α:=ℝ) m)]
   exact div_le_div_of_nonneg_right (q49 m) (sq_nonneg _)
 have hg_norm: Summable (fun n=>‖g n‖):=by
   refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) hsum_inv2
   dsimp [g]
   by_cases hn: n=0
   · simp [hn]
   · simp [hn]
 have hdir:=(q63 (by simp [f]) (by simp [g]) hf_norm hg_norm).2
 have hconv: (∑' k:ℕ,∑ d∈k.divisors,f d*g (k/d))=1:=by
   rw [tsum_eq_single 1]
   · simp [f,g]
   · intro k hk
     by_cases hk0: k=0
     · subst hk0; simp
     · have hsum_k: (∑ d∈k.divisors,(moebius d:ℂ))=0:=by
         have hzeroZ: (∑ d∈k.divisors,(moebius d:ℤ))=0:=by rw [q50 k (Nat.pos_of_ne_zero hk0),if_neg hk]
         exact_mod_cast hzeroZ
       have heq_k: ∑ d∈k.divisors,f d*g (k/d) =
           (∑ d∈k.divisors,(moebius d:ℂ))/((k:ℂ)^2):=by
         rw [sum_div]
         refine sum_congr rfl fun d hd=>?_
         have hd_dvd:=Nat.dvd_of_mem_divisors hd
         have hd_pos:=Nat.pos_of_mem_divisors hd
         have hq_ne: k/d≠0:=(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd_dvd) hd_pos).ne'
         have hmul_kd: ((d:ℂ)*((k/d:ℕ):ℂ))=(k:ℂ):=by exact_mod_cast Nat.mul_div_cancel' hd_dvd
         dsimp [f,g]
         rw [if_neg hq_ne]
         push_cast
         rw [← hmul_kd]
         have hd0: (d:ℂ)≠0:=by exact_mod_cast hd_pos.ne'
         have hq0: ((k/d:ℕ):ℂ)≠0:=by exact_mod_cast hq_ne
         field_simp [hd0,hq0]
       rw [heq_k,hsum_k,zero_div]
 rw [hconv] at hdir
 have hg_val: ∑' n:ℕ,g n=((Real.pi^2/6:ℝ):ℂ):=by
   have hg_eq: g=fun n:ℕ=>(((1:ℝ)/(n:ℝ)^2:ℝ):ℂ):=by ext n; dsimp [g]; by_cases hn: n=0 <;> simp [hn]
   rw [hg_eq,← Complex.ofReal_tsum,hasSum_zeta_two.tsum_eq]
 have hf_val: ∑' m:ℕ,f m=(((∑' m:ℕ,(moebius m:ℝ)/(m:ℝ)^2:ℝ):ℂ)):=(Complex.ofReal_tsum _).symm
 rw [hf_val,hg_val,← ofReal_mul] at hdir
 have hreal: (∑' m:ℕ,(moebius m:ℝ)/(m:ℝ)^2)*(Real.pi^2/6)=1:=by exact_mod_cast hdir
 have hpi_ne: Real.pi^2/6≠0:=by positivity
 calc ∑' m:ℕ,(moebius m:ℝ)/(m:ℝ)^2
    =((∑' m:ℕ,(moebius m:ℝ)/(m:ℝ)^2)*(Real.pi^2/6)) /
         (Real.pi^2/6):=(mul_div_cancel_right₀ _ hpi_ne).symm
   _ = 1/(Real.pi^2/6):=by rw [hreal]
   _ = 6/Real.pi^2:=by field_simp
lemma q65 {s: ℂ} (hs: 1 < s.re) :
   riemannZeta s^2=∑' n:ℕ,(n.divisors.card:ℂ)/(n:ℂ)^s:=by
 let f:ℕ->ℂ:=fun n=>if n=0 then 0 else 1/(n:ℂ)^s
 have hf_norm: Summable (fun n:ℕ=>‖f n‖):=by
   have h1: Summable (fun n:ℕ=>((n:ℝ)^s.re)⁻¹):=Real.summable_nat_rpow_inv.mpr hs
   refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) h1
   dsimp [f]
   by_cases hn: n=0
   · simp [hn]; positivity
   · rw [if_neg hn,norm_div,norm_one,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn),one_div]
 have hdir:=(q63 (by simp [f]) (by simp [f]) hf_norm hf_norm).2
 have hf_eq: ∑' n:ℕ,f n=riemannZeta s:=by
   rw [zeta_eq_tsum_one_div_nat_cpow hs]
   congr 1; ext n; dsimp [f]
   by_cases hn: n=0
   · subst hn; simp [Complex.zero_cpow (show s≠0 by intro h; rw [h,Complex.zero_re] at hs; linarith)]
   · simp [hn]
 rw [hf_eq,← sq] at hdir
 rw [hdir]
 congr 1; ext k
 by_cases hk: k=0
 · subst hk; simp
 · have hsum_k: ∑ d∈k.divisors,f d*f (k/d) =
       ∑ d∈k.divisors,(1:ℂ)/(k:ℂ)^s:=by
     refine sum_congr rfl fun d hd=>?_
     have hd_dvd:=Nat.dvd_of_mem_divisors hd
     have hd_pos:=Nat.pos_of_mem_divisors hd
     have hq_pos: 0 < k/d:=Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd_dvd) hd_pos
     dsimp [f]
     rw [if_neg hd_pos.ne',if_neg hq_pos.ne',one_div_mul_one_div]
     have hcpow_mul: (d:ℂ)^s*((k/d:ℕ):ℂ)^s=(k:ℂ)^s:=by
       rw [show (d:ℂ)=(((d:ℝ):ℂ)) by push_cast; rfl,
         show ((k/d:ℕ):ℂ)=((((k/d:ℕ):ℝ):ℂ)) by push_cast; rfl,
         show (k:ℂ)=(((k:ℝ):ℂ)) by push_cast; rfl,
         ← Complex.mul_cpow_ofReal_nonneg (cast_nonneg _) (cast_nonneg _)]
       congr 1
       exact_mod_cast Nat.mul_div_cancel' hd_dvd
     rw [hcpow_mul]
   dsimp only
   rw [hsum_k,sum_const,nsmul_eq_mul,mul_one_div]
lemma q66 (m:ℕ) (hm: 1≤ m) :
   ∃ C:ℝ,0 < C∧∀ X:ℝ,1≤ X ->
     |∑ n∈Icc 1 ⌊X⌋₊,(divK m n:ℝ)/(n:ℝ) - Real.log X^m/(m.factorial:ℝ)| ≤
       C*(Real.log X+1)^(m - 1):=by
 induction m with
 | zero=>omega
 | succ m ih =>
   cases m with
   | zero =>
     refine ⟨2,by norm_num,fun X hX=>?_⟩
     simp only [tsub_self,pow_zero,mul_one]
     have h1: ∑ n∈Icc 1 ⌊X⌋₊,(divK 1 n:ℝ)/(n:ℝ) =
         ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ) :=
       sum_congr rfl fun n hn=>by rw [q55 (mem_Icc.mp hn).1,cast_one]
     rw [h1]
     have hN1: 1≤ ⌊X⌋₊:=q48 hX
     have hupper: ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ)≤ Real.log X+1:=q51 hX
     have hlower: Real.log X≤ ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ):=by
       have hstep: ∀ N:ℕ,1≤ N->Real.log ((N+1:ℕ):ℝ)≤ ∑ n∈Icc 1 N,(1:ℝ)/(n:ℝ):=by
         intro N hN
         induction N with
         | zero=>omega
         | succ N ihN =>
           have hNpos: (0:ℝ) < ((N+1:ℕ):ℝ):=by positivity
           have hN1pos: (0:ℝ) < ((N+2:ℕ):ℝ):=by positivity
           have hlog:=log_le_sub_one_of_pos (div_pos hN1pos hNpos)
           rw [Real.log_div hN1pos.ne' hNpos.ne'] at hlog
           have halg: ((N+2:ℕ):ℝ)/((N+1:ℕ):ℝ) - 1=1/((N+1:ℕ):ℝ):=by push_cast; field_simp [hNpos.ne']; ring
           rw [halg] at hlog
           by_cases hN0: N=0
           · subst hN0; simp at hlog ⊢; exact hlog
           · have hsp: Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by
               ext x; simp only [mem_Icc,Finset.mem_insert]; omega
             rw [hsp,Finset.sum_insert (by simp)]
             linarith [ihN (by omega)]
       exact (log_le_log (by linarith) (lt_floor_add_one X).le).trans
         (by simpa using hstep ⌊X⌋₊ hN1)
     rw [abs_le]
     constructor <;> linarith
   | succ m =>
     obtain ⟨C0,hC0,hih⟩:=ih (by omega)
     refine ⟨2*C0+2,by positivity,fun X hX=>?_⟩
     have hsplit:=q57 (m+1) X hX (fun n=>(1:ℝ)/(n:ℝ))
       (fun a b _ _=>by push_cast; rw [one_div_mul_one_div])
     have hrewrite: ∑ n∈Icc 1 ⌊X⌋₊,(divK (m+2) n:ℝ)/(n:ℝ) =
         ∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ))*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ):=by
       simpa only [mul_one_div] using hsplit
     rw [hrewrite]
     let g:ℝ->ℝ:=fun x=>(Real.log X - Real.log x)^(m+1)/x
     have hg_mono: ∀ x y:ℝ,1≤ x->x≤ y->y≤ X->g y≤ g x:=by
       intro x y hx hxy hy
       dsimp [g]
       have hx_pos: 0 < x:=by linarith
       have hy_pos: 0 < y:=by linarith
       have hlog1: Real.log x≤ Real.log y:=log_le_log hx_pos hxy
       have hlog2: Real.log y≤ Real.log X:=log_le_log hy_pos hy
       have hpow: (Real.log X - Real.log y)^(m+1)≤ (Real.log X - Real.log x)^(m+1):=pow_le_pow_left₀ (by linarith) (by linarith) _
       exact div_le_div₀ (pow_nonneg (by linarith) _) hpow hx_pos hxy
     have hg_cont: ContinuousOn g (Set.Icc 1 X):=by
       intro x hx
       have hx0: x≠0:=by linarith [hx.1]
       fun_prop (disch:=exact hx0)
     have hint_val: ∫ x in (1:ℝ)..X,g x=Real.log X^(m+2)/(m+2:ℝ):=by
       have hderiv: ∀ x∈Set.uIcc 1 X,
           HasDerivAt (fun u:ℝ=>-((Real.log X - Real.log u)^(m+2))/(m+2:ℝ)) (g x) x:=by
         intro x hx
         rw [Set.uIcc_of_le hX] at hx
         have hx0: x≠0:=by linarith [hx.1]
         have h1: HasDerivAt (fun u:ℝ=>Real.log X - Real.log u) (-x⁻¹) x:=by
           have h:=(hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx0)
           rwa [zero_sub] at h
         have h2: HasDerivAt (fun u:ℝ=>(Real.log X - Real.log u)^(m+2))
             (((m+2:ℕ):ℝ)*(Real.log X - Real.log x)^(m+1)*(-x⁻¹)) x:=by
           have h:=(hasDerivAt_pow (m+2) (Real.log X - Real.log x)).comp x h1
           exact h
         have h3:=(h2.neg).div_const ((m+2:ℝ))
         have heq: -(((m+2:ℕ):ℝ)*(Real.log X - Real.log x)^(m+1)*(-x⁻¹))/(m+2:ℝ) =
             g x:=by
           dsimp [g]; push_cast; field_simp [hx0,(by positivity: (m:ℝ)+2≠0)]
         rwa [heq] at h3
       have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
         (hg_cont.intervalIntegrable_of_Icc hX)
       simp only [sub_self,zero_pow (Nat.succ_ne_zero _),neg_zero,zero_div,Real.log_one,sub_zero,zero_sub,neg_div,neg_neg] at hftc
       exact hftc
     have hriemann: |∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ) - ∫ x in (1:ℝ)..X,g x| ≤
         Real.log X^(m+1):=by
       have hN1: 1≤ ⌊X⌋₊:=q48 hX
       have hlow: ∫ x in (1:ℝ)..X,g x≤ ∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ):=by
         have hseg: ∀ a∈Icc 1 ⌊X⌋₊,
             ∫ x in (a:ℝ)..(min ((a+1:ℕ):ℝ) X),g x≤ g (a:ℝ):=by
           intro a ha
           have ha1: (1:ℝ)≤ a:=by exact_mod_cast (mem_Icc.mp ha).1
           have haX: (a:ℝ)≤ X:=(le_floor_iff (by linarith)).mp (mem_Icc.mp ha).2
           have hle_end: (a:ℝ)≤ min ((a+1:ℕ):ℝ) X:=le_min (by push_cast; linarith) haX
           have hsub: Set.Icc (a:ℝ) (min ((a+1:ℕ):ℝ) X) ⊆ Set.Icc 1 X:=Set.Icc_subset_Icc ha1 (min_le_right _ _)
           have hle1:=intervalIntegral.integral_mono_on (μ:=volume) hle_end
             ((hg_cont.mono hsub).intervalIntegrable_of_Icc hle_end) intervalIntegrable_const
             (fun x hx=>hg_mono a x ha1 hx.1 (hx.2.trans (min_le_right _ _)))
           simp only [intervalIntegral.integral_const,smul_eq_mul] at hle1
           have hlen: min ((a+1:ℕ):ℝ) X - (a:ℝ)≤ 1:=by
             have h1: min ((a+1:ℕ):ℝ) X≤ ((a+1:ℕ):ℝ):=min_le_left _ _
             have h2: ((a+1:ℕ):ℝ)=(a:ℝ)+1:=by push_cast; rfl
             linarith
           have hg_nn: 0≤ g (a:ℝ):=by
             dsimp [g]
             exact div_nonneg (pow_nonneg (sub_nonneg.mpr (log_le_log (by linarith) haX)) _)
               (by linarith)
           exact hle1.trans (mul_le_of_le_one_left hg_nn hlen)
         have hsum_int: ∀ N:ℕ,1≤ N->(N:ℝ)≤ X ->
             ∑ a∈Icc 1 N,∫ x in (a:ℝ)..(min ((a+1:ℕ):ℝ) X),g x =
             ∫ x in (1:ℝ)..(min ((N+1:ℕ):ℝ) X),g x:=by
           intro N hN hNX
           induction N with
           | zero=>omega
           | succ N ihN =>
             by_cases hN0: N=0
             · subst hN0
               simp only [zero_add,Finset.Icc_self,Finset.sum_singleton,cast_one]
             · have hsp: Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by
                 ext x; simp only [mem_Icc,Finset.mem_insert]; omega
               rw [hsp,Finset.sum_insert (by simp)]
               have hNle: (N:ℝ)≤ X:=by push_cast at hNX; linarith
               rw [ihN (by omega) hNle,add_comm]
               have hmin1: min ((N+1:ℕ):ℝ) X=((N+1:ℕ):ℝ):=min_eq_left hNX
               rw [hmin1]
               refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
               · exact (hg_cont.mono (Set.Icc_subset_Icc le_rfl hNX)).intervalIntegrable_of_Icc
                   (by push_cast; linarith [cast_nonneg (α:=ℝ) N])
               · exact (hg_cont.mono (Set.Icc_subset_Icc (by push_cast; linarith [cast_nonneg (α:=ℝ) N])
                   (min_le_right _ _))).intervalIntegrable_of_Icc
                   (le_min (by push_cast; linarith) hNX)
         have hmin_end: min ((⌊X⌋₊+1:ℕ):ℝ) X=X:=min_eq_right (by push_cast; exact (lt_floor_add_one X).le)
         have htot:=hsum_int ⌊X⌋₊ hN1 (floor_le (by linarith))
         rw [hmin_end] at htot
         rw [← htot]
         exact sum_le_sum hseg
       have hup: ∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ)≤ g 1+∫ x in (1:ℝ)..X,g x:=by
         have hseg: ∀ a∈Icc 2 ⌊X⌋₊,
             g (a:ℝ)≤ ∫ x in ((a - 1:ℕ):ℝ)..(a:ℝ),g x:=by
           intro a ha
           have ha2: 2≤ a:=(mem_Icc.mp ha).1
           have haX: (a:ℝ)≤ X:=(le_floor_iff (by linarith)).mp (mem_Icc.mp ha).2
           have ha1: (1:ℝ)≤ ((a - 1:ℕ):ℝ):=by exact_mod_cast (show 1≤ a - 1 by omega)
           have hle_a: ((a - 1:ℕ):ℝ)≤ (a:ℝ):=by exact_mod_cast Nat.sub_le a 1
           have hsub: Set.Icc ((a - 1:ℕ):ℝ) (a:ℝ) ⊆ Set.Icc 1 X:=Set.Icc_subset_Icc ha1 haX
           have hle1:=intervalIntegral.integral_mono_on (μ:=volume) hle_a
             intervalIntegrable_const ((hg_cont.mono hsub).intervalIntegrable_of_Icc hle_a)
             (fun x hx=>hg_mono x a (ha1.trans hx.1) hx.2 haX)
           simp only [intervalIntegral.integral_const,smul_eq_mul] at hle1
           have hlen: (a:ℝ) - ((a - 1:ℕ):ℝ)=1:=by rw [Nat.cast_sub (by omega: 1≤ a),cast_one]; ring
           rwa [hlen,one_mul] at hle1
         have hsum_int: ∀ N:ℕ,1≤ N->(N:ℝ)≤ X ->
             ∑ a∈Icc 2 N,∫ x in ((a - 1:ℕ):ℝ)..(a:ℝ),g x =
             ∫ x in (1:ℝ)..(N:ℝ),g x:=by
           intro N hN hNX
           induction N with
           | zero=>omega
           | succ N ihN =>
             by_cases hN0: N=0
             · subst hN0; simp
             · have hsp: Icc 2 (N+1)=insert (N+1) (Icc 2 N):=by
                 ext x; simp only [mem_Icc,Finset.mem_insert]; omega
               rw [hsp,Finset.sum_insert (by simp)]
               have hNle: (N:ℝ)≤ X:=by push_cast at hNX; linarith
               rw [ihN (by omega) hNle,add_comm,Nat.add_sub_cancel]
               exact intervalIntegral.integral_add_adjacent_intervals
                 ((hg_cont.mono (Set.Icc_subset_Icc le_rfl hNle)).intervalIntegrable_of_Icc
                   (by exact_mod_cast (show 1≤ N by omega)))
                 ((hg_cont.mono (Set.Icc_subset_Icc (by exact_mod_cast (show 1≤ N by omega)) hNX)).intervalIntegrable_of_Icc
                   (by push_cast; linarith))
         have hsplit1: Icc 1 ⌊X⌋₊=insert 1 (Icc 2 ⌊X⌋₊):=by ext x; simp only [mem_Icc,Finset.mem_insert]; omega
         rw [hsplit1,Finset.sum_insert (by simp),cast_one]
         have hle_fl: ∫ x in (1:ℝ)..(⌊X⌋₊:ℝ),g x≤ ∫ x in (1:ℝ)..X,g x:=by
           have hfl_ge: (1:ℝ)≤ (⌊X⌋₊:ℝ):=by exact_mod_cast hN1
           have hfl_le: (⌊X⌋₊:ℝ)≤ X:=floor_le (by linarith)
           rw [intervalIntegral.integral_of_le hfl_ge,intervalIntegral.integral_of_le hX]
           refine setIntegral_mono_set
             ((hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) ?_
             (Eventually.of_forall fun x hx=>⟨hx.1,hx.2.trans hfl_le⟩)
           have hae: ∀ᵐ x ∂(volume.restrict (Set.Ioc 1 X)),0≤ g x:=by
             rw [ae_restrict_iff' measurableSet_Ioc]
             refine Eventually.of_forall fun x hx=>?_
             dsimp [g]
             exact div_nonneg (pow_nonneg (sub_nonneg.mpr (log_le_log (by linarith [hx.1]) hx.2)) _)
               (by linarith [hx.1])
           exact hae
         have hsum2: ∑ a∈Icc 2 ⌊X⌋₊,g (a:ℝ)≤ ∫ x in (1:ℝ)..(⌊X⌋₊:ℝ),g x:=by
           rw [← hsum_int ⌊X⌋₊ hN1 (floor_le (by linarith))]
           exact sum_le_sum hseg
         linarith
       have hg1: g 1=Real.log X^(m+1):=by simp [g]
       rw [hg1] at hup
       rw [abs_le]
       constructor <;> linarith
     have hmain_fac: (∫ x in (1:ℝ)..X,g x)/((m+1).factorial:ℝ) =
         Real.log X^(m+2)/((m+2).factorial:ℝ):=by
       rw [hint_val,div_div]
       congr 1
       rw [Nat.factorial_succ (m+1),cast_mul]
       push_cast; ring
     have hterm_diff: |∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
         ((∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ)) -
           Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ))| ≤
         C0*(Real.log X+1)^(m+1):=by
       calc _ ≤ ∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
             |∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ) -
               Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ)|:=by
             refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha=>?_)
             rw [abs_mul,abs_of_nonneg (by positivity: 0≤ (1:ℝ)/(a:ℝ))]
         _ ≤ ∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ))*(C0*(Real.log X+1)^m):=by
             refine sum_le_sum fun a ha=>?_
             have ha1: (1:ℝ)≤ a:=by exact_mod_cast (mem_Icc.mp ha).1
             have haX: (a:ℝ)≤ X:=(le_floor_iff (by linarith)).mp (mem_Icc.mp ha).2
             have hXa: 1≤ X/(a:ℝ):=(one_le_div (by linarith)).mpr haX
             have hlog_le: Real.log (X/(a:ℝ))≤ Real.log X:=log_le_log (by positivity) (div_le_self (by linarith) ha1)
             have hstep:=hih (X/(a:ℝ)) hXa
             have hpow: (Real.log (X/(a:ℝ))+1)^m≤ (Real.log X+1)^m:=pow_le_pow_left₀ (by linarith [log_nonneg hXa]) (by linarith) m
             exact mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left hpow hC0.le))
               (by positivity)
         _ = (C0*(Real.log X+1)^m)*∑ a∈Icc 1 ⌊X⌋₊,(1:ℝ)/(a:ℝ):=by rw [mul_sum]; refine sum_congr rfl fun a _=>by ring
         _ ≤ (C0*(Real.log X+1)^m)*(Real.log X+1):=by
             have hnn: 0≤ C0*(Real.log X+1)^m:=mul_nonneg hC0.le (pow_nonneg (by linarith [log_nonneg hX]) m)
             exact mul_le_mul_of_nonneg_left (q51 hX) hnn
         _ = C0*(Real.log X+1)^(m+1):=by ring
     have hg_sum_eq: ∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
         (Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ)) =
         (∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ))/((m+1).factorial:ℝ):=by
       rw [sum_div]
       refine sum_congr rfl fun a ha=>?_
       have ha_pos: (0:ℝ) < a:=by exact_mod_cast (mem_Icc.mp ha).1
       dsimp [g]
       rw [Real.log_div (by linarith) ha_pos.ne']
       ring
     have hdecomp: (∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
           ∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ)) -
         Real.log X^(m+2)/((m+2).factorial:ℝ) =
         (∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
           ((∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ)) -
             Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ))) +
         ((∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ)) - ∫ x in (1:ℝ)..X,g x)/((m+1).factorial:ℝ):=by
       rw [sub_div,hmain_fac,← hg_sum_eq]
       have hsub_sum: ∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
           ((∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ)) -
             Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ)) =
           (∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ))*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ)) -
           (∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ))*(Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ))):=by
         rw [← Finset.sum_sub_distrib]
         refine sum_congr rfl fun a _=>by ring
       rw [hsub_sum]; ring
     rw [hdecomp]
     have hfac_ge: (1:ℝ)≤ ((m+1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (m+1)
     have hlog_pow: Real.log X^(m+1)≤ (Real.log X+1)^(m+1):=pow_le_pow_left₀ (log_nonneg hX) (by linarith) _
     calc |(_:ℝ)+_|
        ≤ |∑ a∈Icc 1 ⌊X⌋₊,((1:ℝ)/(a:ℝ)) *
             ((∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)/(r:ℝ)) -
               Real.log (X/(a:ℝ))^(m+1)/((m+1).factorial:ℝ))| +
           |((∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ)) - ∫ x in (1:ℝ)..X,g x)/((m+1).factorial:ℝ)| :=
           abs_add_le _ _
       _ ≤ C0*(Real.log X+1)^(m+1)+Real.log X^(m+1):=by
           have hfac_pos: (0:ℝ) < ((m+1).factorial:ℝ):=by linarith
           have h2: |((∑ a∈Icc 1 ⌊X⌋₊,g (a:ℝ)) - ∫ x in (1:ℝ)..X,g x)/((m+1).factorial:ℝ)| ≤
               Real.log X^(m+1):=by
             rw [abs_div,abs_of_pos hfac_pos]
             exact (div_le_self (abs_nonneg _) hfac_ge).trans hriemann
           exact add_le_add hterm_diff h2
       _ ≤ (2*C0+2)*(Real.log X+1)^(m+1):=by
           have hnn: 0≤ (Real.log X+1)^(m+1):=pow_nonneg (by linarith [log_nonneg hX]) _
           nlinarith [hlog_pow,hC0,hnn]
lemma q67 (X:ℝ) (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ) =
     ∑ m∈Icc 1 (Nat.sqrt ⌊X⌋₊),((moebius m:ℝ)/(m:ℝ)^2)*∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ):=by
 let M:ℕ:=Nat.sqrt ⌊X⌋₊
 have h1: ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ) =
     ∑ n∈Icc 1 ⌊X⌋₊,∑ m∈Icc 1 ⌊X⌋₊,if m^2 ∣ n then ((moebius m:ℝ)*(divK 4 (n/m^2):ℝ))/(n:ℝ) else 0:=by
   refine sum_congr rfl fun n hn=>?_
   have hn1: 1≤ n:=(mem_Icc.mp hn).1
   have hnX: n≤ ⌊X⌋₊:=(mem_Icc.mp hn).2
   have hmob_n: (n.divisors.card:ℝ)^2 =
       ∑ m∈Icc 1 n,if m^2 ∣ n then (moebius m:ℝ)*(divK 4 (n/m^2):ℝ) else 0:=by
     exact_mod_cast q61 n hn1
   rw [hmob_n,sum_div]
   have hsub: Icc 1 n ⊆ Icc 1 ⌊X⌋₊:=Finset.Icc_subset_Icc_right hnX
   rw [← Finset.sum_subset hsub]
   · refine sum_congr rfl fun m _=>?_
     split_ifs <;> simp
   · intro m hm hmn
     have hgt: n < m:=by simp only [mem_Icc] at hm hmn; omega
     have hnot: ¬ m^2 ∣ n:=fun hdvd=>by
       have hle: m^2≤ n:=Nat.le_of_dvd (by omega) hdvd
       nlinarith
     exact if_neg hnot
 rw [h1,sum_comm]
 have hM_sub: Icc 1 M ⊆ Icc 1 ⌊X⌋₊:=Finset.Icc_subset_Icc_right (Nat.sqrt_le_self _)
 rw [← Finset.sum_subset hM_sub]
 · refine sum_congr rfl fun m hm=>?_
   have hm1: 1≤ m:=(mem_Icc.mp hm).1
   rw [mul_sum,← Finset.sum_filter]
   refine Finset.sum_nbij' (fun n=>n/m^2) (fun r=>m^2*r) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     simp only [mem_filter,mem_Icc] at hn ⊢
     obtain ⟨⟨hn1,hnX⟩,hmdvd⟩:=hn
     have hr1: 1≤ n/m^2:=Nat.div_pos (Nat.le_of_dvd (by omega) hmdvd) (by positivity)
     have hmul: m^2*(n/m^2)=n:=Nat.mul_div_cancel' hmdvd
     have hle_X: (n:ℝ)≤ X:=(le_floor_iff (by linarith)).mp hnX
     refine ⟨hr1,(le_floor_iff (by positivity)).mpr ?_⟩
     rw [le_div_iff₀ (by positivity)]
     have: ((m^2*(n/m^2):ℕ):ℝ)=(n:ℝ):=by exact_mod_cast hmul
     rw [cast_mul,Nat.cast_pow] at this
     linarith
   · intro r hr
     simp only [mem_filter,mem_Icc] at hr ⊢
     obtain ⟨hr1,hrX⟩:=hr
     have hrle: (r:ℝ)≤ X/(m:ℝ)^2:=(le_floor_iff (by positivity)).mp hrX
     rw [le_div_iff₀ (by positivity)] at hrle
     refine ⟨⟨Nat.mul_pos (by positivity) hr1,(le_floor_iff (by linarith)).mpr ?_⟩,dvd_mul_right _ _⟩
     push_cast; linarith
   · intro n hn
     simp only [mem_filter] at hn
     exact Nat.mul_div_cancel' hn.2
   · intro r _
     exact Nat.mul_div_cancel_left r (by positivity)
   · intro n hn
     simp only [mem_filter] at hn
     have hmul: ((m:ℝ)^2)*((n/m^2:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast Nat.mul_div_cancel' hn.2
     rw [← hmul]
     have hm0: (m:ℝ)≠0:=by positivity
     have hr0: ((n/m^2:ℕ):ℝ)≠0:=by
       have: 1≤ n/m^2:=Nat.div_pos (Nat.le_of_dvd (by
         have:=(mem_Icc.mp hn.1).1; omega) hn.2) (by positivity)
       positivity
     field_simp [hm0,hr0]
 · intro m hm hmM
   have hgt: M < m:=by simp only [mem_Icc] at hm hmM; omega
   refine Finset.sum_eq_zero fun n hn=>?_
   have hn1: 1≤ n:=(mem_Icc.mp hn).1
   have hnX: n≤ ⌊X⌋₊:=(mem_Icc.mp hn).2
   have hnot: ¬ m^2 ∣ n:=fun hdvd=>by
     have hle: m^2≤ ⌊X⌋₊:=(Nat.le_of_dvd (by omega) hdvd).trans hnX
     have hmsq: m*m≤ ⌊X⌋₊:=by simpa [sq] using hle
     have:=Nat.le_sqrt.mpr hmsq
     omega
   exact if_neg hnot
lemma q68 (M:ℕ) (hM: 1≤ M) :
   |(∑ m∈Icc 1 M,(moebius m:ℝ)/(m:ℝ)^2) - 6/Real.pi^2| ≤
     1/(M:ℝ):=by
 have hsum_inv2: Summable (fun m:ℕ=>(1:ℝ)/(m:ℝ)^2):=hasSum_zeta_two.summable
 have hsum_mob: Summable (fun m:ℕ=>(moebius m:ℝ)/(m:ℝ)^2):=by
   refine Summable.of_norm_bounded (g:=fun m:ℕ=>(1:ℝ)/(m:ℝ)^2) hsum_inv2 fun m=>?_
   rw [norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (cast_nonneg (α:=ℝ) m)]
   exact div_le_div_of_nonneg_right (q49 m) (sq_nonneg _)
 rw [← q64]
 have htail_eq: (∑ m∈Icc 1 M,(moebius m:ℝ)/(m:ℝ)^2) -
     (∑' m:ℕ,(moebius m:ℝ)/(m:ℝ)^2) =
     -(∑' m:ℕ,(moebius (m+(M+1)):ℝ)/((m+(M+1):ℕ):ℝ)^2):=by
   have hsplit:=hsum_mob.sum_add_tsum_nat_add (M+1)
   have hrange: ∑ m∈range (M+1),(moebius m:ℝ)/(m:ℝ)^2 =
       ∑ m∈Icc 1 M,(moebius m:ℝ)/(m:ℝ)^2:=by
     rw [Finset.sum_range_succ']
     simp only [cast_zero,sq,mul_zero,div_zero,add_zero]
     refine Finset.sum_nbij' (·+1) (· - 1) ?_ ?_ ?_ ?_ ?_
     · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
     · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
     · intro x _; omega
     · intro x hx; simp only [mem_Icc] at hx; omega
     · intro _ _; rfl
   rw [hrange] at hsplit
   linarith
 rw [htail_eq,abs_neg]
 have hsum_shift: Summable (fun m:ℕ=>(1:ℝ)/((m+(M+1):ℕ):ℝ)^2):=hsum_inv2.comp_injective (add_left_injective (M+1))
 have hsum_mob_shift: Summable (fun m: ℕ =>
     (moebius (m+(M+1)):ℝ)/((m+(M+1):ℕ):ℝ)^2) :=
   hsum_mob.comp_injective (add_left_injective (M+1))
 have hle_tsum: |∑' m:ℕ,(moebius (m+(M+1)):ℝ)/((m+(M+1):ℕ):ℝ)^2| ≤
     ∑' m:ℕ,(1:ℝ)/((m+(M+1):ℕ):ℝ)^2:=by
   calc _ ≤ ∑' m:ℕ,|(moebius (m+(M+1)):ℝ)/((m+(M+1):ℕ):ℝ)^2| :=
         norm_tsum_le_tsum_norm hsum_mob_shift.norm
     _ ≤ ∑' m:ℕ,(1:ℝ)/((m+(M+1):ℕ):ℝ)^2:=by
         refine Summable.tsum_le_tsum (fun m=>?_) hsum_mob_shift.norm hsum_shift
         rw [abs_div,abs_pow,abs_of_nonneg (cast_nonneg (α:=ℝ) _)]
         exact div_le_div_of_nonneg_right (q49 _) (sq_nonneg _)
 have htel_le: ∑' m:ℕ,(1:ℝ)/((m+(M+1):ℕ):ℝ)^2≤ 1/(M:ℝ):=by
   refine le_of_tendsto hsum_shift.hasSum.tendsto_sum_nat (Eventually.of_forall fun K=>?_)
   have htel: ∀ L:ℕ,∑ m∈range L,
       (1:ℝ)/(((m+M:ℕ):ℝ)*((m+(M+1):ℕ):ℝ)) =
       1/(M:ℝ) - 1/((L+M:ℕ):ℝ):=by
     intro L
     induction L with
     | zero=>simp
     | succ L ihL =>
       rw [sum_range_succ,ihL]
       push_cast
       have h1: (M:ℝ)≠0:=by positivity
       have h2: (L:ℝ)+(M:ℝ)≠0:=by positivity
       have h3: (L:ℝ)+1+(M:ℝ)≠0:=by positivity
       have h4: (L:ℝ)+((M:ℝ)+1)=(L:ℝ)+1+(M:ℝ):=by ring
       rw [h4]
       field_simp [h1,h2,h3]
       ring
   calc ∑ m∈range K,(1:ℝ)/((m+(M+1):ℕ):ℝ)^2
      ≤ ∑ m∈range K,(1:ℝ)/(((m+M:ℕ):ℝ)*((m+(M+1):ℕ):ℝ)):=by
         refine sum_le_sum fun m _=>?_
         apply one_div_le_one_div_of_le (by positivity)
         push_cast
         nlinarith [cast_nonneg (α:=ℝ) m,cast_nonneg (α:=ℝ) M]
     _ = 1/(M:ℝ) - 1/((K+M:ℕ):ℝ):=htel K
     _ ≤ 1/(M:ℝ):=sub_le_self _ (by positivity)
 exact hle_tsum.trans htel_le
lemma q69 :
   ∃ C:ℝ,0 < C∧∀ X:ℝ,1≤ X ->
     |∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ) -
       Real.log X^4/(4*Real.pi^2)|≤ C*(Real.log X+1)^3:=by
 obtain ⟨C4,hC4,hdiv4⟩:=q66 4 (by norm_num)
 have hsum_inv2: Summable (fun m:ℕ=>(1:ℝ)/(m:ℝ)^2):=hasSum_zeta_two.summable
 have hsum_log: Summable (fun m:ℕ=>(Real.log (m:ℝ)+1)^4/(m:ℝ)^2):=by
   have h32: Summable (fun m:ℕ=>10000*((m:ℝ)^(3/2:ℝ))⁻¹):=(Real.summable_nat_rpow_inv.mpr (by norm_num: (1:ℝ) < 3/2)).mul_left 10000
   refine Summable.of_nonneg_of_le (fun m=>by
     by_cases hm: m=0
     · simp [hm]
     · exact div_nonneg (pow_nonneg (by linarith [log_nonneg (by exact_mod_cast (show 1≤ m by omega): (1:ℝ)≤ m)]) _) (sq_nonneg _))
     (fun m=>?_) h32
   by_cases hm: m=0
   · subst hm; simp
   · have hm1: (1:ℝ)≤ m:=by exact_mod_cast (show 1≤ m by omega)
     have hm_pos: (0:ℝ) < m:=by linarith
     have hlog_le: Real.log (m:ℝ)≤ 8*(m:ℝ)^(1/8:ℝ):=by
       have h1: Real.log ((m:ℝ)^(1/8:ℝ))≤ (m:ℝ)^(1/8:ℝ):=(log_le_sub_one_of_pos (rpow_pos_of_pos hm_pos _)).trans (by linarith)
       rw [log_rpow hm_pos] at h1
       linarith
     have h1_le: (1:ℝ)≤ (m:ℝ)^(1/8:ℝ):=one_le_rpow hm1 (by norm_num)
     have hbase: Real.log (m:ℝ)+1≤ 9*(m:ℝ)^(1/8:ℝ):=by linarith
     have hpow4: (Real.log (m:ℝ)+1)^4≤ 10000*(m:ℝ)^(1/2:ℝ):=by
       have h1: (Real.log (m:ℝ)+1)^4≤ (9*(m:ℝ)^(1/8:ℝ))^4:=pow_le_pow_left₀ (by linarith [log_nonneg hm1]) hbase 4
       have h2: (9*(m:ℝ)^(1/8:ℝ))^4=6561*(m:ℝ)^(1/2:ℝ):=by
         rw [mul_pow,← rpow_natCast ((m:ℝ)^(1/8:ℝ)) 4,← rpow_mul hm_pos.le]
         norm_num
       rw [h2] at h1
       have: (0:ℝ)≤ (m:ℝ)^(1/2:ℝ):=by positivity
       linarith
     have hdiv_pow: (m:ℝ)^(1/2:ℝ)/(m:ℝ)^2=((m:ℝ)^(3/2:ℝ))⁻¹:=by
       rw [← rpow_natCast (m:ℝ) 2,← Real.rpow_sub hm_pos,show (1/2:ℝ) - (2:ℕ)=-(3/2:ℝ) by norm_num,rpow_neg hm_pos.le]
     calc (Real.log (m:ℝ)+1)^4/(m:ℝ)^2
        ≤ (10000*(m:ℝ)^(1/2:ℝ))/(m:ℝ)^2:=by gcongr
       _ = 10000*((m:ℝ)^(1/2:ℝ)/(m:ℝ)^2):=by ring
       _ = 10000*((m:ℝ)^(3/2:ℝ))⁻¹:=by rw [hdiv_pow]
 let L_sum:=∑' m:ℕ,(Real.log (m:ℝ)+1)^4/(m:ℝ)^2
 have hL_nn: 0≤ L_sum:=tsum_nonneg fun m=>by
   by_cases hm: m=0
   · simp [hm]
   · exact div_nonneg (pow_nonneg (by linarith [log_nonneg (by exact_mod_cast (show 1≤ m by omega): (1:ℝ)≤ m)]) _) (sq_nonneg _)
 refine ⟨C4*2+100*L_sum+10,by positivity,fun X hX=>?_⟩
 let M:ℕ:=Nat.sqrt ⌊X⌋₊
 rw [q67 X hX]
 have hM_pos: 1≤ M:=by
   have: 1≤ ⌊X⌋₊:=q48 hX
   exact Nat.le_sqrt.mpr (by simpa using this)
 have hM_gt: Real.sqrt X - 1≤ (M:ℝ):=by
   have hnat: ⌊X⌋₊+1≤ (M+1)^2:=by
     have hlt: ⌊X⌋₊ < (M+1)*(M+1):=Nat.lt_succ_sqrt ⌊X⌋₊
     rw [sq]; omega
   have hfl_lt: (⌊X⌋₊:ℝ)+1≤ ((M:ℝ)+1)^2:=by exact_mod_cast hnat
   have hsq: X≤ ((M:ℝ)+1)^2:=by linarith [lt_floor_add_one X]
   have h3: Real.sqrt X≤ (M:ℝ)+1:=Real.sqrt_le_iff.mpr ⟨by positivity,hsq⟩
   linarith
 have hmob_abs: ∀ m:ℕ,|(moebius m:ℝ)|≤ 1:=q49
 have hA: |∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2) *
     ((∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ)) -
       Real.log (X/(m:ℝ)^2)^4/24)|≤ C4*2*(Real.log X+1)^3:=by
   calc _ ≤ ∑ m∈Icc 1 M,((1:ℝ)/(m:ℝ)^2) *
         |∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ) -
           Real.log (X/(m:ℝ)^2)^4/24|:=by
         refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _=>?_)
         rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (cast_nonneg (α:=ℝ) m)]
         exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hmob_abs m) (sq_nonneg _))
           (abs_nonneg _)
     _ ≤ ∑ m∈Icc 1 M,((1:ℝ)/(m:ℝ)^2)*(C4*(Real.log X+1)^3):=by
         refine sum_le_sum fun m hm=>?_
         have hm1: 1≤ m:=(mem_Icc.mp hm).1
         have hmM: m≤ M:=(mem_Icc.mp hm).2
         have hmsq_le: (m:ℝ)^2≤ X:=by
           have h1: m*m≤ ⌊X⌋₊:=(Nat.mul_le_mul hmM hmM).trans (Nat.sqrt_le ⌊X⌋₊)
           have h2: ((m*m:ℕ):ℝ)≤ (⌊X⌋₊:ℝ):=by exact_mod_cast h1
           push_cast at h2
           nlinarith [floor_le (by linarith: 0≤ X)]
         have hXm: 1≤ X/(m:ℝ)^2:=(one_le_div (by positivity)).mpr hmsq_le
         have hstep:=hdiv4 (X/(m:ℝ)^2) hXm
         have hfac4: ((4:ℕ).factorial:ℝ)=24:=by norm_num [Nat.factorial]
         rw [hfac4] at hstep
         have hlog_le: Real.log (X/(m:ℝ)^2)≤ Real.log X:=log_le_log (by positivity) (div_le_self (by linarith) (by exact_mod_cast Nat.one_le_pow 2 m (by omega)))
         have hpow: (Real.log (X/(m:ℝ)^2)+1)^3≤ (Real.log X+1)^3:=pow_le_pow_left₀ (by linarith [log_nonneg hXm]) (by linarith) 3
         exact mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left hpow hC4.le)) (by positivity)
     _ = C4*(Real.log X+1)^3*∑ m∈Icc 1 M,(1:ℝ)/(m:ℝ)^2:=by rw [mul_sum]; refine sum_congr rfl fun m _=>by ring
     _ ≤ C4*(Real.log X+1)^3*2:=by
         have hle2: ∑ m∈Icc 1 M,(1:ℝ)/(m:ℝ)^2≤ 2:=by
           have h1:=hsum_inv2.sum_le_tsum (Icc 1 M) (fun _ _=>by positivity)
           rw [hasSum_zeta_two.tsum_eq] at h1
           have hpi: Real.pi^2/6≤ 2:=by nlinarith [Real.pi_lt_d4,pi_pos]
           linarith
         have hnn: 0≤ C4*(Real.log X+1)^3:=mul_nonneg hC4.le (pow_nonneg (by linarith [log_nonneg hX]) 3)
         exact mul_le_mul_of_nonneg_left hle2 hnn
     _ = C4*2*(Real.log X+1)^3:=by ring
 have hB: |∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2) *
     (Real.log (X/(m:ℝ)^2)^4 - Real.log X^4)/24|≤ 100*L_sum*(Real.log X+1)^3:=by
   calc _ ≤ ∑ m∈Icc 1 M,((1:ℝ)/(m:ℝ)^2) *
         |Real.log (X/(m:ℝ)^2)^4 - Real.log X^4|:=by
         refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _=>?_)
         rw [abs_div,abs_mul,abs_div,abs_pow,abs_of_nonneg (cast_nonneg (α:=ℝ) m),abs_of_pos (by norm_num: (0:ℝ) < 24)]
         have h1: |(moebius m:ℝ)| / (m:ℝ)^2 *
             |Real.log (X/(m:ℝ)^2)^4 - Real.log X^4| / 24 ≤
             |(moebius m:ℝ)| / (m:ℝ)^2 *
             |Real.log (X/(m:ℝ)^2)^4 - Real.log X^4| :=
           div_le_self (by positivity) (by norm_num)
         exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hmob_abs m) (sq_nonneg _))
           (abs_nonneg _))
     _ ≤ ∑ m∈Icc 1 M,100*((Real.log (m:ℝ)+1)^4/(m:ℝ)^2)*(Real.log X+1)^3:=by
         refine sum_le_sum fun m hm=>?_
         have hm1: (1:ℝ)≤ m:=by exact_mod_cast (mem_Icc.mp hm).1
         have hm_pos: (0:ℝ) < m:=by linarith
         have hlog_eq: Real.log (X/(m:ℝ)^2)=Real.log X - 2*Real.log (m:ℝ):=by rw [Real.log_div (by linarith) (by positivity),log_pow]; ring
         rw [hlog_eq]
         set a:=Real.log X
         set b:=Real.log (m:ℝ)
         have ha0: 0≤ a:=log_nonneg hX
         have hb0: 0≤ b:=log_nonneg hm1
         have hdiff: |(a - 2*b)^4 - a^4|≤ 100*(b+1)^4*(a+1)^3:=by
           have hA1: 0≤ a+1:=by linarith
           have hB1: 0≤ b+1:=by linarith
           have hpa0: (1:ℝ)≤ (a+1)^3:=one_le_pow₀ (by linarith)
           have hpa1: a≤ (a+1)^3:=by
             have h:=pow_le_pow_right₀ (by linarith: (1:ℝ)≤ a+1) (by norm_num: 1≤ 3)
             rw [pow_one] at h; linarith
           have hpa2: a^2≤ (a+1)^3:=(pow_le_pow_left₀ ha0 (by linarith) 2).trans
             (pow_le_pow_right₀ (by linarith) (by norm_num: 2≤ 3))
           have hpa3: a^3≤ (a+1)^3:=pow_le_pow_left₀ ha0 (by linarith) 3
           have hpb1: b≤ (b+1)^4:=by
             have h:=pow_le_pow_right₀ (by linarith: (1:ℝ)≤ b+1) (by norm_num: 1≤ 4)
             rw [pow_one] at h; linarith
           have hpb2: b^2≤ (b+1)^4:=(pow_le_pow_left₀ hb0 (by linarith) 2).trans
             (pow_le_pow_right₀ (by linarith) (by norm_num: 2≤ 4))
           have hpb3: b^3≤ (b+1)^4:=(pow_le_pow_left₀ hb0 (by linarith) 3).trans
             (pow_le_pow_right₀ (by linarith) (by norm_num: 3≤ 4))
           have hpb4: b^4≤ (b+1)^4:=pow_le_pow_left₀ hb0 (by linarith) 4
           have h1: a^3*b≤ (a+1)^3*(b+1)^4:=mul_le_mul hpa3 hpb1 hb0 (by positivity)
           have h2: a^2*b^2≤ (a+1)^3*(b+1)^4:=mul_le_mul hpa2 hpb2 (by positivity) (by positivity)
           have h3: a*b^3≤ (a+1)^3*(b+1)^4:=mul_le_mul hpa1 hpb3 (by positivity) (by positivity)
           have h4: b^4≤ (a+1)^3*(b+1)^4:=by
             calc b^4=1*b^4:=(one_mul _).symm
               _ ≤ (a+1)^3*(b+1)^4:=mul_le_mul hpa0 hpb4 (by positivity) (by positivity)
           have hexp: (a - 2*b)^4 - a^4 =
               -8*(a^3*b)+24*(a^2*b^2) - 32*(a*b^3)+16*b^4:=by ring
           rw [hexp,abs_le]
           have hnn1: 0≤ a^3*b:=by positivity
           have hnn2: 0≤ a^2*b^2:=by positivity
           have hnn3: 0≤ a*b^3:=by positivity
           have hnn4: 0≤ b^4:=by positivity
           have hnnP: 0≤ (b+1)^4*(a+1)^3:=by positivity
           constructor <;> linarith
         calc ((1:ℝ)/(m:ℝ)^2)*|(a - 2*b)^4 - a^4|
            ≤ ((1:ℝ)/(m:ℝ)^2)*(100*(b+1)^4*(a+1)^3):=mul_le_mul_of_nonneg_left hdiff (by positivity)
           _ = 100*((b+1)^4/(m:ℝ)^2)*(a+1)^3:=by ring
     _ = 100*(Real.log X+1)^3*∑ m∈Icc 1 M,(Real.log (m:ℝ)+1)^4/(m:ℝ)^2:=by rw [mul_sum]; refine sum_congr rfl fun m _=>by ring
     _ ≤ 100*(Real.log X+1)^3*L_sum:=by
         have hnn: 0≤ 100*(Real.log X+1)^3:=by
           have:=log_nonneg hX; positivity
         refine mul_le_mul_of_nonneg_left ?_ hnn
         exact hsum_log.sum_le_tsum (Icc 1 M) (fun m _=>by
           by_cases hm: m=0
           · simp [hm]
           · exact div_nonneg (pow_nonneg (by linarith [log_nonneg (by exact_mod_cast (show 1≤ m by omega): (1:ℝ)≤ m)]) _) (sq_nonneg _))
     _ = 100*L_sum*(Real.log X+1)^3:=by ring
 have hC: |((∑ m∈Icc 1 M,(moebius m:ℝ)/(m:ℝ)^2) - 6/Real.pi^2) *
     (Real.log X^4/24)|≤ 10*(Real.log X+1)^3:=by
   have hlog_nn: 0≤ Real.log X:=log_nonneg hX
   rw [abs_mul,abs_of_nonneg (by positivity: 0≤ Real.log X^4/24)]
   have hlog_div_M: (1/(M:ℝ))*(Real.log X^4/24)≤ 10*(Real.log X+1)^3:=by
     have hlog_sqrt: Real.log X≤ 2*Real.sqrt X:=by
       have h1:=log_le_sub_one_of_pos (sqrt_pos.mpr (by linarith: 0 < X))
       rw [Real.log_sqrt (by linarith)] at h1
       linarith
     have hsqrt_le: Real.sqrt X≤ 2*(M:ℝ):=by
       have hM1: (1:ℝ)≤ M:=by exact_mod_cast hM_pos
       linarith [hM_gt]
     have hlog_le_4M: Real.log X≤ 4*(M:ℝ):=by linarith
     have hdiv_le: Real.log X/(M:ℝ)≤ 4:=(div_le_iff₀ (by positivity)).mpr hlog_le_4M
     have hpow3: Real.log X^3≤ (Real.log X+1)^3:=pow_le_pow_left₀ hlog_nn (by linarith) 3
     calc (1/(M:ℝ))*(Real.log X^4/24)
        =(Real.log X/(M:ℝ))*(Real.log X^3/24):=by ring
       _ ≤ 4*((Real.log X+1)^3/24):=mul_le_mul hdiv_le (div_le_div_of_nonneg_right hpow3 (by norm_num)) (by positivity) (by norm_num)
       _ ≤ 10*(Real.log X+1)^3:=by
           have: 0≤ (Real.log X+1)^3:=pow_nonneg (by linarith) 3
           linarith
   exact (mul_le_mul_of_nonneg_right (q68 M hM_pos) (by positivity)).trans hlog_div_M
 have htotal: (∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2) *
       ∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ)) -
     Real.log X^4/(4*Real.pi^2) =
     (∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2) *
       ((∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ)) -
         Real.log (X/(m:ℝ)^2)^4/24)) +
     (∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2)*(Real.log (X/(m:ℝ)^2)^4 - Real.log X^4)/24) +
     ((∑ m∈Icc 1 M,(moebius m:ℝ)/(m:ℝ)^2) - 6/Real.pi^2)*(Real.log X^4/24):=by
   have hconst: (6/Real.pi^2)*(Real.log X^4/24)=Real.log X^4/(4*Real.pi^2):=by ring
   rw [sub_mul,hconst,sum_mul,← sum_add_distrib]
   have hcomb: ∀ m∈Icc 1 M,
       ((moebius m:ℝ)/(m:ℝ)^2) *
         ((∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ)) -
           Real.log (X/(m:ℝ)^2)^4/24) +
       ((moebius m:ℝ)/(m:ℝ)^2)*(Real.log (X/(m:ℝ)^2)^4 - Real.log X^4)/24 +
       ((moebius m:ℝ)/(m:ℝ)^2)*(Real.log X^4/24) =
       ((moebius m:ℝ)/(m:ℝ)^2)*∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ):=by
     intro m _; ring
   have hsum_all: (∑ m∈Icc 1 M,
       (((moebius m:ℝ)/(m:ℝ)^2) *
         ((∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ)) -
           Real.log (X/(m:ℝ)^2)^4/24) +
       ((moebius m:ℝ)/(m:ℝ)^2)*(Real.log (X/(m:ℝ)^2)^4 - Real.log X^4)/24)) +
       ∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2)*(Real.log X^4/24) =
       ∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2)*∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ):=by
     rw [← sum_add_distrib]
     exact sum_congr rfl hcomb
   linarith
 rw [htotal]
 calc |(_:ℝ)+_+_|
    ≤ |∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2) *
         ((∑ r∈Icc 1 ⌊X/(m:ℝ)^2⌋₊,(divK 4 r:ℝ)/(r:ℝ)) -
           Real.log (X/(m:ℝ)^2)^4/24)| +
       |∑ m∈Icc 1 M,((moebius m:ℝ)/(m:ℝ)^2)*(Real.log (X/(m:ℝ)^2)^4 - Real.log X^4)/24| +
       |((∑ m∈Icc 1 M,(moebius m:ℝ)/(m:ℝ)^2) - 6/Real.pi^2)*(Real.log X^4/24)|:=by
       exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
   _ ≤ C4*2*(Real.log X+1)^3+100*L_sum*(Real.log X+1)^3+10*(Real.log X+1)^3:=by linarith [hA,hB,hC]
   _ = (C4*2+100*L_sum+10)*(Real.log X+1)^3:=by ring
lemma q70 {α: ℝ} (hα0: 0 < α) (hα1: α < 1) {X: ℝ} (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(n:ℝ)^(-α)≤ (1/(1 - α))*X^(1 - α):=by
 have hstep: ∀ n:ℕ,1≤ n ->
     (n:ℝ)^(-α)≤ ((n:ℝ)^(1 - α) - ((n - 1:ℕ):ℝ)^(1 - α))/(1 - α):=by
   intro n hn
   by_cases hn1: n=1
   · subst hn1
     simp only [cast_one,Real.one_rpow,tsub_self,cast_zero,Real.zero_rpow (by linarith: 1 - α≠0),sub_zero]
     rw [le_div_iff₀ (by linarith)]
     linarith
   · have hn2: 2≤ n:=by omega
     have ha: (0:ℝ) < ((n - 1:ℕ):ℝ):=by
       have: 1≤ n - 1:=by omega
       positivity
     have hb: ((n - 1:ℕ):ℝ) < (n:ℝ):=by exact_mod_cast (show n - 1 < n by omega)
     have hderiv: ∀ x∈Set.Ioo ((n - 1:ℕ):ℝ) (n:ℝ),
         HasDerivAt (fun u:ℝ=>u^(1 - α)) ((1 - α)*x^(-α)) x:=by
       intro x hx
       have hx0: 0 < x:=ha.trans hx.1
       have h:=Real.hasDerivAt_rpow_const (p:=1 - α) (Or.inl hx0.ne')
       rwa [show (1 - α) - 1=-α by ring] at h
     have hcont: ContinuousOn (fun u:ℝ=>u^(1 - α)) (Set.Icc ((n - 1:ℕ):ℝ) (n:ℝ)):=fun x hx=>(Real.continuousAt_rpow_const x (1 - α) (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
     obtain ⟨c,hc,hmc⟩:=exists_hasDerivAt_eq_slope (fun u:ℝ=>u^(1 - α))
       (fun x=>(1 - α)*x^(-α)) hb hcont hderiv
     have hlen: (n:ℝ) - ((n - 1:ℕ):ℝ)=1:=by rw [Nat.cast_sub (by omega: 1≤ n),cast_one]; ring
     rw [hlen,div_one] at hmc
     have hdec: (n:ℝ)^(-α)≤ c^(-α):=by
       rw [rpow_neg (by positivity),rpow_neg (ha.trans hc.1).le]
       exact inv_anti₀ (rpow_pos_of_pos (ha.trans hc.1) α)
         (rpow_le_rpow (ha.trans hc.1).le hc.2.le hα0.le)
     rw [le_div_iff₀ (by linarith),mul_comm,← hmc]
     exact mul_le_mul_of_nonneg_left hdec (by linarith)
 have htel: ∀ N:ℕ,∑ n∈Icc 1 N,
     ((n:ℝ)^(1 - α) - ((n - 1:ℕ):ℝ)^(1 - α))=(N:ℝ)^(1 - α):=by
   intro N
   induction N with
   | zero=>simp [Real.zero_rpow (by linarith: 1 - α≠0)]
   | succ N ih =>
     have hsp: Icc 1 (N+1)=insert (N+1) (Icc 1 N):=by ext x; simp only [mem_Icc,Finset.mem_insert]; omega
     rw [hsp,Finset.sum_insert (by simp),ih,Nat.add_sub_cancel]
     ring
 calc ∑ n∈Icc 1 ⌊X⌋₊,(n:ℝ)^(-α)
    ≤ ∑ n∈Icc 1 ⌊X⌋₊,((n:ℝ)^(1 - α) - ((n - 1:ℕ):ℝ)^(1 - α))/(1 - α):=sum_le_sum fun n hn=>hstep n (mem_Icc.mp hn).1
   _ = (∑ n∈Icc 1 ⌊X⌋₊,((n:ℝ)^(1 - α) - ((n - 1:ℕ):ℝ)^(1 - α)))/(1 - α):=by rw [sum_div]
   _ = (⌊X⌋₊:ℝ)^(1 - α)/(1 - α):=by rw [htel]
   _ ≤ X^(1 - α)/(1 - α) :=
       div_le_div_of_nonneg_right
         (rpow_le_rpow (cast_nonneg _) (floor_le (by linarith)) (by linarith))
         (by linarith)
   _ = (1/(1 - α))*X^(1 - α):=by ring
lemma q71 {σ: ℝ} (hσ0: 0 < σ) (hσ1: σ < 1) {X: ℝ} (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) ≤
     (1/(1 - σ))*X^(1 - σ)*(Real.log X+1):=by
 have h1: ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) =
     ∑ a∈Icc 1 ⌊X⌋₊,(a:ℝ)^(-σ)*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(r:ℝ)^(-σ):=by
   have hsp:=q57 1 X hX (fun n=>(n:ℝ)^(-σ))
     (fun a b _ _=>by rw [cast_mul,mul_rpow (cast_nonneg a) (cast_nonneg b)])
   have hL: ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) =
       ∑ n∈Icc 1 ⌊X⌋₊,(divK 2 n:ℝ)*(n:ℝ)^(-σ) :=
     sum_congr rfl fun n _=>by rw [q56]
   rw [hL,hsp]
   refine sum_congr rfl fun a _=>?_
   congr 1
   refine sum_congr rfl fun r hr=>?_
   rw [q55 (mem_Icc.mp hr).1,cast_one,one_mul]
 rw [h1]
 calc ∑ a∈Icc 1 ⌊X⌋₊,(a:ℝ)^(-σ)*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(r:ℝ)^(-σ)
    ≤ ∑ a∈Icc 1 ⌊X⌋₊,(a:ℝ)^(-σ)*((1/(1 - σ))*(X/(a:ℝ))^(1 - σ)):=by
       refine sum_le_sum fun a ha=>?_
       have ha1: (1:ℝ)≤ a:=by exact_mod_cast (mem_Icc.mp ha).1
       have haX: (a:ℝ)≤ X:=(le_floor_iff (by linarith)).mp (mem_Icc.mp ha).2
       exact mul_le_mul_of_nonneg_left (q70 hσ0 hσ1 ((one_le_div (by linarith)).mpr haX))
         (rpow_nonneg (cast_nonneg a) _)
   _ = ((1/(1 - σ))*X^(1 - σ))*∑ a∈Icc 1 ⌊X⌋₊,(1:ℝ)/(a:ℝ):=by
       rw [mul_sum]
       refine sum_congr rfl fun a ha=>?_
       have ha_pos: (0:ℝ) < a:=by exact_mod_cast (mem_Icc.mp ha).1
       rw [div_rpow (by linarith) ha_pos.le]
       have hpow: (a:ℝ)^(-σ)/(a:ℝ)^(1 - σ)=1/(a:ℝ):=by rw [← Real.rpow_sub ha_pos,show -σ - (1 - σ)=-1 by ring,Real.rpow_neg_one,one_div]
       calc (a:ℝ)^(-σ)*(1/(1 - σ)*(X^(1 - σ)/(a:ℝ)^(1 - σ)))
          =1/(1 - σ)*X^(1 - σ)*((a:ℝ)^(-σ)/(a:ℝ)^(1 - σ)):=by ring
         _ = 1/(1 - σ)*X^(1 - σ)*(1/(a:ℝ)):=by rw [hpow]
   _ ≤ ((1/(1 - σ))*X^(1 - σ))*(Real.log X+1):=by exact mul_le_mul_of_nonneg_left (q51 hX) (by positivity)
lemma q72 {X: ℝ} (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ)^(3/4:ℝ) ≤
     4*X^(1/4:ℝ)*(Real.log X+1)^3:=by
 have hdivK_bound: ∀ m:ℕ,1≤ m->∀ Y:ℝ,1≤ Y ->
     ∑ n∈Icc 1 ⌊Y⌋₊,(divK m n:ℝ)*(n:ℝ)^(-(3/4:ℝ)) ≤
       4*Y^(1/4:ℝ)*(Real.log Y+1)^(m - 1):=by
   intro m hm
   induction m with
   | zero=>omega
   | succ m ih =>
     intro Y hY
     cases m with
     | zero =>
       simp only [tsub_self,pow_zero,mul_one]
       have h1: ∑ n∈Icc 1 ⌊Y⌋₊,(divK 1 n:ℝ)*(n:ℝ)^(-(3/4:ℝ)) =
           ∑ n∈Icc 1 ⌊Y⌋₊,(n:ℝ)^(-(3/4:ℝ)) :=
         sum_congr rfl fun n hn=>by rw [q55 (mem_Icc.mp hn).1,cast_one,one_mul]
       rw [h1]
       have hle:=q70 (α:=3/4) (by norm_num) (by norm_num) hY
       norm_num at hle
       exact hle
     | succ m =>
       have hsp:=q57 (m+1) Y hY (fun n=>(n:ℝ)^(-(3/4:ℝ)))
         (fun a b _ _=>by rw [cast_mul,mul_rpow (cast_nonneg a) (cast_nonneg b)])
       rw [hsp]
       calc ∑ a∈Icc 1 ⌊Y⌋₊,(a:ℝ)^(-(3/4:ℝ)) *
             ∑ r∈Icc 1 ⌊Y/(a:ℝ)⌋₊,(divK (m+1) r:ℝ)*(r:ℝ)^(-(3/4:ℝ))
          ≤ ∑ a∈Icc 1 ⌊Y⌋₊,(a:ℝ)^(-(3/4:ℝ)) *
               (4*(Y/(a:ℝ))^(1/4:ℝ)*(Real.log Y+1)^m):=by
             refine sum_le_sum fun a ha=>?_
             have ha1: (1:ℝ)≤ a:=by exact_mod_cast (mem_Icc.mp ha).1
             have haY: (a:ℝ)≤ Y:=(le_floor_iff (by linarith)).mp (mem_Icc.mp ha).2
             have hYa: 1≤ Y/(a:ℝ):=(one_le_div (by linarith)).mpr haY
             have hstep:=ih (by omega) (Y/(a:ℝ)) hYa
             simp only [Nat.add_sub_cancel] at hstep
             have hlog_le: Real.log (Y/(a:ℝ))≤ Real.log Y:=log_le_log (by positivity) (div_le_self (by linarith) ha1)
             have hpow: (Real.log (Y/(a:ℝ))+1)^m≤ (Real.log Y+1)^m:=pow_le_pow_left₀ (by linarith [log_nonneg hYa]) (by linarith) m
             refine mul_le_mul_of_nonneg_left (hstep.trans ?_) (rpow_nonneg (cast_nonneg a) _)
             exact mul_le_mul_of_nonneg_left hpow (by positivity)
         _ = (4*Y^(1/4:ℝ)*(Real.log Y+1)^m)*∑ a∈Icc 1 ⌊Y⌋₊,(1:ℝ)/(a:ℝ):=by
             rw [mul_sum]
             refine sum_congr rfl fun a ha=>?_
             have ha_pos: (0:ℝ) < a:=by exact_mod_cast (mem_Icc.mp ha).1
             rw [div_rpow (by linarith) ha_pos.le]
             have hpow: (a:ℝ)^(-(3/4:ℝ))/(a:ℝ)^(1/4:ℝ)=1/(a:ℝ):=by
               rw [← Real.rpow_sub ha_pos,show -(3/4:ℝ) - 1/4=-1 by norm_num,Real.rpow_neg_one,one_div]
             calc (a:ℝ)^(-(3/4:ℝ))*(4*(Y^(1/4:ℝ)/(a:ℝ)^(1/4:ℝ))*(Real.log Y+1)^m)
                =4*Y^(1/4:ℝ)*(Real.log Y+1)^m*((a:ℝ)^(-(3/4:ℝ))/(a:ℝ)^(1/4:ℝ)):=by ring
               _ = 4*Y^(1/4:ℝ)*(Real.log Y+1)^m*(1/(a:ℝ)):=by rw [hpow]
         _ ≤ (4*Y^(1/4:ℝ)*(Real.log Y+1)^m)*(Real.log Y+1):=by
             have hnn: 0≤ 4*Y^(1/4:ℝ)*(Real.log Y+1)^m:=mul_nonneg (by positivity) (pow_nonneg (by linarith [log_nonneg hY]) m)
             exact mul_le_mul_of_nonneg_left (q51 hY) hnn
         _ = 4*Y^(1/4:ℝ)*(Real.log Y+1)^(m+1):=by ring
 calc ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ)^(3/4:ℝ)
    ≤ ∑ n∈Icc 1 ⌊X⌋₊,(divK 4 n:ℝ)*(n:ℝ)^(-(3/4:ℝ)):=by
       refine sum_le_sum fun n _=>?_
       have hle: (n.divisors.card:ℝ)^2≤ (divK 4 n:ℝ):=by exact_mod_cast q60 n
       rw [rpow_neg (cast_nonneg n),← div_eq_mul_inv]
       exact div_le_div_of_nonneg_right hle (by positivity)
   _ ≤ 4*X^(1/4:ℝ)*(Real.log X+1)^3:=hdivK_bound 4 (by norm_num) X hX
end KSDiv

namespace KSAFE
open Complex KSGamma KSDiv
open Real (rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
lemma q73 (a b:ℝ) (_hab: a≤ b) :
   ∃ M:ℝ,0 < M∧∀ s:ℂ,a≤ s.re->s.re≤ b->‖completedRiemannZeta₀ s‖≤ M:=by
 let P:=HurwitzZeta.hurwitzEvenFEPair 0
 have ha_m: MellinConvergent P.f_modif ((a/2:ℝ):ℂ):=(P.isStrongFEPair_toStrongFEPair.hasMellin _).1
 have hb_m: MellinConvergent P.f_modif ((b/2:ℝ):ℂ):=(P.isStrongFEPair_toStrongFEPair.hasMellin _).1
 have ha_int: IntegrableOn (fun x:ℝ=>x^(a/2 - 1)*‖P.f_modif x‖) (Set.Ioi 0) volume:=by
   refine IntegrableOn.congr_fun ha_m.norm (fun x hx=>?_) measurableSet_Ioi
   rw [norm_smul,norm_cpow_eq_rpow_re_of_pos hx]
   simp
 have hb_int: IntegrableOn (fun x:ℝ=>x^(b/2 - 1)*‖P.f_modif x‖) (Set.Ioi 0) volume:=by
   refine IntegrableOn.congr_fun hb_m.norm (fun x hx=>?_) measurableSet_Ioi
   rw [norm_smul,norm_cpow_eq_rpow_re_of_pos hx]
   simp
 let B:ℝ:=∫ x in Set.Ioi (0:ℝ),(x^(a/2 - 1)*‖P.f_modif x‖+x^(b/2 - 1)*‖P.f_modif x‖)
 have hB_nn: 0≤ B :=
   setIntegral_nonneg measurableSet_Ioi fun x hx =>
     add_nonneg (mul_nonneg (rpow_nonneg hx.le _) (norm_nonneg _))
       (mul_nonneg (rpow_nonneg hx.le _) (norm_nonneg _))
 refine ⟨B/2+1,by linarith,fun s hsa hsb=>?_⟩
 have hdef: completedRiemannZeta₀ s=mellin P.f_modif (s/2)/2:=rfl
 rw [hdef,norm_div,norm_ofNat]
 have hs_m: MellinConvergent P.f_modif (s/2):=(P.isStrongFEPair_toStrongFEPair.hasMellin (s/2)).1
 have hle: ‖mellin P.f_modif (s/2)‖≤ B:=by
   unfold mellin
   calc ‖∫ x in Set.Ioi (0:ℝ),(x:ℂ)^(s/2 - 1) • P.f_modif x‖
      ≤ ∫ x in Set.Ioi (0:ℝ),‖(x:ℂ)^(s/2 - 1) • P.f_modif x‖:=norm_integral_le_integral_norm _
     _ ≤ B:=by
         refine setIntegral_mono_on hs_m.norm (ha_int.add hb_int) measurableSet_Ioi fun x hx=>?_
         rw [norm_smul,norm_cpow_eq_rpow_re_of_pos hx]
         have hre: (s/2 - 1).re=s.re/2 - 1:=by simp
         rw [hre]
         have hpow: x^(s.re/2 - 1)≤ x^(a/2 - 1)+x^(b/2 - 1):=by
           by_cases hx1: x≤ 1
           · have h1: x^(s.re/2 - 1)≤ x^(a/2 - 1) :=
               Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
             linarith [rpow_nonneg hx.le (b/2 - 1)]
           · push Not at hx1
             have h1: x^(s.re/2 - 1)≤ x^(b/2 - 1):=rpow_le_rpow_of_exponent_le hx1.le (by linarith)
             linarith [rpow_nonneg hx.le (a/2 - 1)]
         calc x^(s.re/2 - 1)*‖P.f_modif x‖
            ≤ (x^(a/2 - 1)+x^(b/2 - 1))*‖P.f_modif x‖:=mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
           _ = x^(a/2 - 1)*‖P.f_modif x‖+x^(b/2 - 1)*‖P.f_modif x‖:=by ring
 linarith
lemma q74 {z: ℂ} (hre: 0 < z.re) (him: z.im < 0) :
   log (I*z) - log z=((Real.pi/2:ℝ):ℂ)*I:=by
 have hz0: z≠0:=by intro h; rw [h,Complex.zero_re] at hre; linarith
 have harg_abs: |z.arg| < Real.pi/2:=q12 hre
 have harg_neg: z.arg < 0:=by
   have hsin: Real.sin z.arg < 0:=by
     rw [Complex.sin_arg]
     exact div_neg_of_neg_of_pos him (norm_pos_iff.mpr hz0)
   by_contra h
   push Not at h
   have hnn: 0≤ Real.sin z.arg:=Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [(abs_lt.mp harg_abs).2,pi_pos])
   linarith
 have hexp: exp (log z+((Real.pi/2:ℝ):ℂ)*I)=I*z:=by
   rw [Complex.exp_add,Complex.exp_log hz0,Complex.exp_mul_I]
   simp [Complex.cos_pi_div_two,Complex.sin_pi_div_two,mul_comm]
 have him_gt: -Real.pi < (log z+((Real.pi/2:ℝ):ℂ)*I).im:=by
   simp only [Complex.add_im,Complex.log_im,Complex.mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
   linarith [(abs_lt.mp harg_abs).1,pi_pos]
 have him_le: (log z+((Real.pi/2:ℝ):ℂ)*I).im≤ Real.pi:=by
   simp only [Complex.add_im,Complex.log_im,Complex.mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
   linarith [harg_neg,pi_pos]
 have hlog: log (I*z)=log z+((Real.pi/2:ℝ):ℂ)*I:=by rw [← hexp,Complex.log_exp him_gt him_le]
 rw [hlog]; ring
lemma q75 {a b c d: ℝ} {p: ℂ}
   (ha: a < p.re) (hb: p.re < b) (hc: c < p.im) (hd: p.im < d) :
   (((∫ x in a..b,((x:ℂ)+(c:ℂ)*I - p)⁻¹) -
       ∫ x in a..b,((x:ℂ)+(d:ℂ)*I - p)⁻¹) +
     I*∫ y in c..d,((b:ℂ)+(y:ℂ)*I - p)⁻¹) -
     I*∫ y in c..d,((a:ℂ)+(y:ℂ)*I - p)⁻¹ =
     2*(Real.pi:ℂ)*I:=by
 have hab: a≤ b:=le_of_lt (ha.trans hb)
 have hcd: c≤ d:=le_of_lt (hc.trans hd)
 let z₁:ℂ:=(b:ℂ)+(c:ℂ)*I - p
 let z₂:ℂ:=(b:ℂ)+(d:ℂ)*I - p
 let z₃:ℂ:=(a:ℂ)+(d:ℂ)*I - p
 let z₄:ℂ:=(a:ℂ)+(c:ℂ)*I - p
 have hbot: ∫ x in a..b,((x:ℂ)+(c:ℂ)*I - p)⁻¹ =
     log (I*z₁) - log (I*z₄):=by
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>log (I*((x:ℂ)+(c:ℂ)*I - p))) ?_ ?_
   · intro x _
     have hre: 0 < (I*((x:ℂ)+(c:ℂ)*I - p)).re:=by simp [mul_re]; linarith
     have hslit: I*((x:ℂ)+(c:ℂ)*I - p)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hre)
     have hlin: HasDerivAt (fun u:ℂ=>I*(u+(c:ℂ)*I - p)) I (x:ℂ):=by simpa using (((hasDerivAt_id (x:ℂ)).add_const ((c:ℂ)*I)).sub_const p).const_mul I
     have hcomp:=((Complex.hasDerivAt_log hslit).comp (x:ℂ) hlin).comp_ofReal
     have hne: (x:ℂ)+(c:ℂ)*I - p≠0:=by intro h0; rw [h0,mul_zero,Complex.zero_re] at hre; linarith
     have heq: (I*((x:ℂ)+(c:ℂ)*I - p))⁻¹*I =
         ((x:ℂ)+(c:ℂ)*I - p)⁻¹:=by
       rw [mul_inv,mul_comm (I⁻¹),mul_assoc,inv_mul_cancel₀ Complex.I_ne_zero,mul_one]
     rwa [heq] at hcomp
   · refine ContinuousOn.intervalIntegrable ?_
     intro x _
     have hne: (x:ℂ)+(c:ℂ)*I - p≠0:=by
       intro h0
       have:=congr_arg Complex.im h0
       simp at this; linarith
     fun_prop (disch:=exact hne)
 have htop: ∫ x in a..b,((x:ℂ)+(d:ℂ)*I - p)⁻¹ =
     log (-I*z₂) - log (-I*z₃):=by
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>log (-I*((x:ℂ)+(d:ℂ)*I - p))) ?_ ?_
   · intro x _
     have hre: 0 < (-I*((x:ℂ)+(d:ℂ)*I - p)).re:=by simp [mul_re]; linarith
     have hslit: -I*((x:ℂ)+(d:ℂ)*I - p)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hre)
     have hlin: HasDerivAt (fun u:ℂ=>-I*(u+(d:ℂ)*I - p)) (-I) (x:ℂ):=by simpa using (((hasDerivAt_id (x:ℂ)).add_const ((d:ℂ)*I)).sub_const p).const_mul (-I)
     have hcomp:=((Complex.hasDerivAt_log hslit).comp (x:ℂ) hlin).comp_ofReal
     have heq: (-I*((x:ℂ)+(d:ℂ)*I - p))⁻¹*(-I) =
         ((x:ℂ)+(d:ℂ)*I - p)⁻¹:=by
       rw [mul_inv,mul_comm ((-I)⁻¹),mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero),mul_one]
     rwa [heq] at hcomp
   · refine ContinuousOn.intervalIntegrable ?_
     intro x _
     have hne: (x:ℂ)+(d:ℂ)*I - p≠0:=by
       intro h0
       have:=congr_arg Complex.im h0
       simp at this; linarith
     fun_prop (disch:=exact hne)
 have hright: I*∫ y in c..d,((b:ℂ)+(y:ℂ)*I - p)⁻¹ =
     log z₂ - log z₁:=by
   rw [← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y:ℝ=>log ((b:ℂ)+(y:ℂ)*I - p)) ?_ ?_
   · intro y _
     have hre: 0 < ((b:ℂ)+(y:ℂ)*I - p).re:=by simp; linarith
     have hslit: (b:ℂ)+(y:ℂ)*I - p∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hre)
     have hlin: HasDerivAt (fun u:ℂ=>(b:ℂ)+u*I - p) I (y:ℂ):=by simpa using (((hasDerivAt_id (y:ℂ)).mul_const I).const_add (b:ℂ)).sub_const p
     have hcomp:=((Complex.hasDerivAt_log hslit).comp (y:ℂ) hlin).comp_ofReal
     rwa [mul_comm] at hcomp
   · refine ContinuousOn.intervalIntegrable ?_
     intro y _
     have hne: (b:ℂ)+(y:ℂ)*I - p≠0:=by
       intro h0
       have:=congr_arg Complex.re h0
       simp at this; linarith
     fun_prop (disch:=exact hne)
 have hleft: I*∫ y in c..d,((a:ℂ)+(y:ℂ)*I - p)⁻¹ =
     log (-z₃) - log (-z₄):=by
   rw [← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y:ℝ=>log (-((a:ℂ)+(y:ℂ)*I - p))) ?_ ?_
   · intro y _
     have hre: 0 < (-((a:ℂ)+(y:ℂ)*I - p)).re:=by simp; linarith
     have hslit: -((a:ℂ)+(y:ℂ)*I - p)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hre)
     have hlin: HasDerivAt (fun u:ℂ=>-((a:ℂ)+u*I - p)) (-I) (y:ℂ):=by
       have h0:=((((hasDerivAt_id (y:ℂ)).mul_const I).const_add (a:ℂ)).sub_const p).neg
       simpa [Pi.neg_def,one_mul] using h0
     have hcomp:=((Complex.hasDerivAt_log hslit).comp (y:ℂ) hlin).comp_ofReal
     have heq: (-((a:ℂ)+(y:ℂ)*I - p))⁻¹*(-I) =
         I*((a:ℂ)+(y:ℂ)*I - p)⁻¹:=by
       rw [inv_neg,neg_mul_neg,mul_comm]
     rwa [heq] at hcomp
   · refine ContinuousOn.intervalIntegrable ?_
     intro y _
     have hne: (a:ℂ)+(y:ℂ)*I - p≠0:=by
       intro h0
       have:=congr_arg Complex.re h0
       simp at this; linarith
     fun_prop (disch:=exact hne)
 rw [hbot,htop,hright,hleft]
 have hc1: log (I*z₁) - log z₁=((Real.pi/2:ℝ):ℂ)*I:=q74 (by simp [z₁]; linarith) (by simp [z₁]; linarith)
 have hc2: log z₂ - log (-I*z₂)=((Real.pi/2:ℝ):ℂ)*I:=by
   have h:=q74 (z:=-I*z₂) (by simp [z₂,mul_re]; linarith)
     (by simp [z₂,Complex.mul_im]; linarith)
   have hmul: I*(-I*z₂)=z₂:=by rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
   rwa [hmul] at h
 have hc3: log (-I*z₃) - log (-z₃)=((Real.pi/2:ℝ):ℂ)*I:=by
   have h:=q74 (z:=-z₃) (by simp [z₃]; linarith) (by simp [z₃]; linarith)
   have hmul: I*(-z₃)=-I*z₃:=by ring
   rwa [hmul] at h
 have hc4: log (-z₄) - log (I*z₄)=((Real.pi/2:ℝ):ℂ)*I:=by
   have h:=q74 (z:=I*z₄) (by simp [z₄,mul_re]; linarith)
     (by simp [z₄,Complex.mul_im]; linarith)
   have hmul: I*(I*z₄)=-z₄:=by rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
   rwa [hmul] at h
 have hsum: (log (I*z₁) - log (I*z₄)) -
     (log (-I*z₂) - log (-I*z₃)) +
     (log z₂ - log z₁) - (log (-z₃) - log (-z₄)) =
     (log (I*z₁) - log z₁) +
     (log z₂ - log (-I*z₂)) +
     (log (-I*z₃) - log (-z₃)) +
     (log (-z₄) - log (I*z₄)):=by ring
 rw [hsum,hc1,hc2,hc3,hc4]
 push_cast; ring
lemma q76 {a b c d: ℝ} {p: ℂ}
   (ha: a < p.re) (hb: p.re < b) (hc: c < p.im) (hd: p.im < d) :
   (((∫ x in a..b,(((x:ℂ)+(c:ℂ)*I - p)⁻¹)^2) -
       ∫ x in a..b,(((x:ℂ)+(d:ℂ)*I - p)⁻¹)^2) +
     I*∫ y in c..d,(((b:ℂ)+(y:ℂ)*I - p)⁻¹)^2) -
     I*∫ y in c..d,(((a:ℂ)+(y:ℂ)*I - p)⁻¹)^2=0:=by
 have h_horiz: ∀ y₀:ℝ,y₀≠p.im ->
     ∫ x in a..b,(((x:ℂ)+(y₀:ℂ)*I - p)⁻¹)^2 =
       -(((b:ℂ)+(y₀:ℂ)*I - p)⁻¹) - (-(((a:ℂ)+(y₀:ℂ)*I - p)⁻¹)):=by
   intro y₀ hy₀
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>-(((x:ℂ)+(y₀:ℂ)*I - p)⁻¹)) ?_ ?_
   · intro x _
     have hne: (x:ℂ)+(y₀:ℂ)*I - p≠0:=by intro h0; have:=congr_arg Complex.im h0; simp at this; exact hy₀ (by linarith)
     have h1: HasDerivAt (fun u:ℂ=>u+(y₀:ℂ)*I - p) 1 (x:ℂ):=by simpa using ((hasDerivAt_id (x:ℂ)).add_const ((y₀:ℂ)*I)).sub_const p
     have h2:=((h1.inv hne).neg).comp_ofReal
     have heq: -(-1/((x:ℂ)+(y₀:ℂ)*I - p)^2) =
         (((x:ℂ)+(y₀:ℂ)*I - p)⁻¹)^2:=by
       rw [neg_div,neg_neg,one_div,inv_pow]
     exact h2.congr_deriv heq
   · refine ContinuousOn.intervalIntegrable ?_
     intro x _
     have hne: (x:ℂ)+(y₀:ℂ)*I - p≠0:=by intro h0; have:=congr_arg Complex.im h0; simp at this; exact hy₀ (by linarith)
     fun_prop (disch:=exact hne)
 have h_vert: ∀ x₀:ℝ,x₀≠p.re ->
     I*∫ y in c..d,(((x₀:ℂ)+(y:ℂ)*I - p)⁻¹)^2 =
       -(((x₀:ℂ)+(d:ℂ)*I - p)⁻¹) - (-(((x₀:ℂ)+(c:ℂ)*I - p)⁻¹)):=by
   intro x₀ hx₀
   rw [← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y:ℝ=>-(((x₀:ℂ)+(y:ℂ)*I - p)⁻¹)) ?_ ?_
   · intro y _
     have hne: (x₀:ℂ)+(y:ℂ)*I - p≠0:=by intro h0; have:=congr_arg Complex.re h0; simp at this; exact hx₀ (by linarith)
     have h1: HasDerivAt (fun u:ℂ=>(x₀:ℂ)+u*I - p) I (y:ℂ):=by simpa using (((hasDerivAt_id (y:ℂ)).mul_const I).const_add (x₀:ℂ)).sub_const p
     have h2:=((h1.inv hne).neg).comp_ofReal
     have heq: -(-I/((x₀:ℂ)+(y:ℂ)*I - p)^2) =
         I*(((x₀:ℂ)+(y:ℂ)*I - p)⁻¹)^2:=by
       rw [neg_div,neg_neg,div_eq_mul_inv,inv_pow]
     exact h2.congr_deriv heq
   · refine ContinuousOn.intervalIntegrable ?_
     intro y _
     have hne: (x₀:ℂ)+(y:ℂ)*I - p≠0:=by intro h0; have:=congr_arg Complex.re h0; simp at this; exact hx₀ (by linarith)
     fun_prop (disch:=exact hne)
 rw [h_horiz c hc.ne,h_horiz d hd.ne',h_vert b hb.ne',h_vert a ha.ne]
 ring
lemma q77 {a b: ℝ} (hab: a < b)
   (F g:ℂ->ℂ) (S₁ S₂: Finset (ℂ × ℂ))
   (hg: DifferentiableOn ℂ g {u: ℂ | a≤ u.re∧u.re≤ b})
   (hS₁: ∀ x∈S₁,a < x.1.re∧x.1.re < b)
   (hS₂: ∀ x∈S₂,a < x.1.re∧x.1.re < b)
   (hF_eq: ∀ u:ℂ,a≤ u.re->u.re≤ b ->
     (∀ x∈S₁,u≠x.1)->(∀ x∈S₂,u≠x.1) ->
     F u=g u+(∑ x∈S₁,x.2*(u - x.1)⁻¹)+(∑ x∈S₂,x.2*((u - x.1)⁻¹)^2))
   (hInt_a: Integrable (fun v:ℝ=>F ((a:ℂ)+(v:ℂ)*I)))
   (hInt_b: Integrable (fun v:ℝ=>F ((b:ℂ)+(v:ℂ)*I)))
   (hTop: Tendsto (fun R:ℝ=>∫ x in a..b,F ((x:ℂ)+(R:ℂ)*I)) atTop (𝓝 0))
   (hBot: Tendsto (fun R:ℝ=>∫ x in a..b,F ((x:ℂ)+((-R:ℝ):ℂ)*I)) atTop (𝓝 0)) :
   (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((b:ℂ)+(v:ℂ)*I)) -
     (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((a:ℂ)+(v:ℂ)*I)) =
     ∑ x∈S₁,x.2:=by
 let R₀:ℝ:=1+(∑ x∈S₁,|x.1.im|)+(∑ x∈S₂,|x.1.im|)
 have hrect: ∀ R:ℝ,R₀ < R ->
     (((∫ x in a..b,F ((x:ℂ)+((-R:ℝ):ℂ)*I)) -
         ∫ x in a..b,F ((x:ℂ)+(R:ℂ)*I)) +
       I*∫ y in (-R)..R,F ((b:ℂ)+(y:ℂ)*I)) -
       I*∫ y in (-R)..R,F ((a:ℂ)+(y:ℂ)*I) =
     2*(Real.pi:ℂ)*I*∑ x∈S₁,x.2:=by
   intro R hR
   have hp1_im: ∀ x∈S₁,-R < x.1.im∧x.1.im < R:=by
     intro x hx
     have hle: |x.1.im|≤ ∑ y∈S₁,|y.1.im|:=Finset.single_le_sum (fun y _=>abs_nonneg y.1.im) hx
     have hnn: 0≤ ∑ y∈S₂,|y.1.im|:=sum_nonneg fun y _=>abs_nonneg y.1.im
     have hlt: |x.1.im| < R:=by dsimp [R₀] at hR; linarith
     exact abs_lt.mp hlt
   have hp2_im: ∀ x∈S₂,-R < x.1.im∧x.1.im < R:=by
     intro x hx
     have hle: |x.1.im|≤ ∑ y∈S₂,|y.1.im|:=Finset.single_le_sum (fun y _=>abs_nonneg y.1.im) hx
     have hnn: 0≤ ∑ y∈S₁,|y.1.im|:=sum_nonneg fun y _=>abs_nonneg y.1.im
     have hlt: |x.1.im| < R:=by dsimp [R₀] at hR; linarith
     exact abs_lt.mp hlt
   have hRpos: 0 < R:=by
     have h1: 0≤ ∑ y∈S₁,|y.1.im|:=sum_nonneg fun y _=>abs_nonneg y.1.im
     have h2: 0≤ ∑ y∈S₂,|y.1.im|:=sum_nonneg fun y _=>abs_nonneg y.1.im
     dsimp [R₀] at hR; linarith
   have hg_rect: (((∫ x in a..b,g ((x:ℂ)+((-R:ℝ):ℂ)*I)) -
         ∫ x in a..b,g ((x:ℂ)+(R:ℂ)*I)) +
       I*∫ y in (-R)..R,g ((b:ℂ)+(y:ℂ)*I)) -
       I*∫ y in (-R)..R,g ((a:ℂ)+(y:ℂ)*I)=0:=by
     have hsub: Set.uIcc a b ×ℂ Set.uIcc (-R) R ⊆ {u: ℂ | a≤ u.re∧u.re≤ b}:=by
       intro u hu
       rw [Set.uIcc_of_le hab.le] at hu
       exact hu.1
     have h0:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
       ((a:ℂ)+((-R:ℝ):ℂ)*I) ((b:ℂ)+(R:ℂ)*I)
       (hg.mono (by simpa using hsub))
     simpa [smul_eq_mul] using h0
   have h_edge_split: ∀ (u:ℝ->ℂ) (α β:ℝ),
       (∀ t∈Set.uIcc α β,a≤ (u t).re∧(u t).re≤ b ∧
         (∀ x∈S₁,u t≠x.1)∧(∀ x∈S₂,u t≠x.1)) ->
       ContinuousOn u (Set.uIcc α β) ->
       ∫ t in α..β,F (u t) =
         (∫ t in α..β,g (u t)) +
         (∑ x∈S₁,x.2*∫ t in α..β,(u t - x.1)⁻¹) +
         (∑ x∈S₂,x.2*∫ t in α..β,((u t - x.1)⁻¹)^2):=by
     intro u α β hu hcu
     have hcongr: ∫ t in α..β,F (u t) =
         ∫ t in α..β,(g (u t)+(∑ x∈S₁,x.2*(u t - x.1)⁻¹)+(∑ x∈S₂,x.2*((u t - x.1)⁻¹)^2)) :=
       intervalIntegral.integral_congr fun t ht=>by
         obtain ⟨h1,h2,h3,h4⟩:=hu t ht
         exact hF_eq (u t) h1 h2 h3 h4
     rw [hcongr]
     have hg_int: IntervalIntegrable (fun t=>g (u t)) volume α β:=(hg.continuousOn.comp hcu fun t ht=>⟨(hu t ht).1,(hu t ht).2.1⟩).intervalIntegrable
     have h1_int: ∀ x∈S₁,IntervalIntegrable (fun t=>x.2*(u t - x.1)⁻¹) volume α β:=by
       intro x hx
       refine ContinuousOn.intervalIntegrable ?_
       intro t ht
       have hne: u t - x.1≠0:=sub_ne_zero.mpr ((hu t ht).2.2.1 x hx)
       exact (continuousOn_const.mul ((hcu.sub continuousOn_const).inv₀ fun s hs=>sub_ne_zero.mpr ((hu s hs).2.2.1 x hx))) t ht
     have h2_int: ∀ x∈S₂,IntervalIntegrable (fun t=>x.2*((u t - x.1)⁻¹)^2) volume α β:=by
       intro x hx
       refine ContinuousOn.intervalIntegrable ?_
       intro t ht
       exact (continuousOn_const.mul (((hcu.sub continuousOn_const).inv₀ fun s hs=>sub_ne_zero.mpr ((hu s hs).2.2.2 x hx)).pow 2)) t ht
     have hfin_int: ∀ (S: Finset (ℂ × ℂ)) (F₀: ℂ × ℂ->ℝ->ℂ),
         (∀ x∈S,IntervalIntegrable (F₀ x) volume α β) ->
         IntervalIntegrable (fun t=>∑ x∈S,F₀ x t) volume α β:=by
       intro S F₀ hF₀
       induction S using Finset.induction_on with
       | empty=>simp
       | @insert a s ha ih =>
         have heq: (fun t=>∑ x∈insert a s,F₀ x t)=fun t=>F₀ a t+∑ x∈s,F₀ x t:=by ext t; exact Finset.sum_insert ha
         rw [heq]
         exact (hF₀ a (Finset.mem_insert_self _ _)).add
           (ih fun x hx=>hF₀ x (Finset.mem_insert_of_mem hx))
     have hS1_int: IntervalIntegrable (fun t=>∑ x∈S₁,x.2*(u t - x.1)⁻¹) volume α β:=hfin_int S₁ _ h1_int
     have hS2_int: IntervalIntegrable (fun t=>∑ x∈S₂,x.2*((u t - x.1)⁻¹)^2) volume α β:=hfin_int S₂ _ h2_int
     rw [intervalIntegral.integral_add (hg_int.add hS1_int) hS2_int,
       intervalIntegral.integral_add hg_int hS1_int,
       intervalIntegral.integral_finsetSum h1_int,
       intervalIntegral.integral_finsetSum h2_int]
     congr 1
     · congr 1
       exact sum_congr rfl fun x _=>intervalIntegral.integral_const_mul _ _
     · exact sum_congr rfl fun x _=>intervalIntegral.integral_const_mul _ _
   have hbot_sp:=h_edge_split (fun x:ℝ=>(x:ℂ)+((-R:ℝ):ℂ)*I) a b
     (fun x hx=>by
       rw [Set.uIcc_of_le hab.le] at hx
       refine ⟨by simp [hx.1],by simp [hx.2],fun y hy h0=>?_,fun y hy h0=>?_⟩
       · have:=congr_arg Complex.im h0; simp at this; linarith [(hp1_im y hy).1]
       · have:=congr_arg Complex.im h0; simp at this; linarith [(hp2_im y hy).1])
     (by fun_prop)
   have htop_sp:=h_edge_split (fun x:ℝ=>(x:ℂ)+(R:ℂ)*I) a b
     (fun x hx=>by
       rw [Set.uIcc_of_le hab.le] at hx
       refine ⟨by simp [hx.1],by simp [hx.2],fun y hy h0=>?_,fun y hy h0=>?_⟩
       · have:=congr_arg Complex.im h0; simp at this; linarith [(hp1_im y hy).2]
       · have:=congr_arg Complex.im h0; simp at this; linarith [(hp2_im y hy).2])
     (by fun_prop)
   have hright_sp:=h_edge_split (fun y:ℝ=>(b:ℂ)+(y:ℂ)*I) (-R) R
     (fun y _=>by
       refine ⟨by simp [hab.le],by simp,fun x hx h0=>?_,fun x hx h0=>?_⟩
       · have:=congr_arg Complex.re h0; simp at this; linarith [(hS₁ x hx).2]
       · have:=congr_arg Complex.re h0; simp at this; linarith [(hS₂ x hx).2])
     (by fun_prop)
   have hleft_sp:=h_edge_split (fun y:ℝ=>(a:ℂ)+(y:ℂ)*I) (-R) R
     (fun y _=>by
       refine ⟨by simp,by simp [hab.le],fun x hx h0=>?_,fun x hx h0=>?_⟩
       · have:=congr_arg Complex.re h0; simp at this; linarith [(hS₁ x hx).1]
       · have:=congr_arg Complex.re h0; simp at this; linarith [(hS₂ x hx).1])
     (by fun_prop)
   rw [hbot_sp,htop_sp,hright_sp,hleft_sp]
   have h1_tot :
       (((∑ x∈S₁,x.2*∫ x_1 in a..b,((x_1:ℂ)+((-R:ℝ):ℂ)*I - x.1)⁻¹) -
           ∑ x∈S₁,x.2*∫ x_1 in a..b,((x_1:ℂ)+(R:ℂ)*I - x.1)⁻¹) +
         I*∑ x∈S₁,x.2*∫ y in (-R)..R,((b:ℂ)+(y:ℂ)*I - x.1)⁻¹) -
         I*∑ x∈S₁,x.2*∫ y in (-R)..R,((a:ℂ)+(y:ℂ)*I - x.1)⁻¹ =
       2*(Real.pi:ℂ)*I*∑ x∈S₁,x.2:=by
     rw [mul_sum,mul_sum,mul_sum,← Finset.sum_sub_distrib,← sum_add_distrib,← Finset.sum_sub_distrib]
     refine sum_congr rfl fun x hx=>?_
     have hpole:=q75 (hS₁ x hx).1 (hS₁ x hx).2 (hp1_im x hx).1 (hp1_im x hx).2
     linear_combination x.2*hpole
   have h2_tot :
       (((∑ x∈S₂,x.2*∫ x_1 in a..b,(((x_1:ℂ)+((-R:ℝ):ℂ)*I - x.1)⁻¹)^2) -
           ∑ x∈S₂,x.2*∫ x_1 in a..b,(((x_1:ℂ)+(R:ℂ)*I - x.1)⁻¹)^2) +
         I*∑ x∈S₂,x.2*∫ y in (-R)..R,(((b:ℂ)+(y:ℂ)*I - x.1)⁻¹)^2) -
         I*∑ x∈S₂,x.2*∫ y in (-R)..R,(((a:ℂ)+(y:ℂ)*I - x.1)⁻¹)^2=0:=by
     rw [mul_sum,mul_sum,← Finset.sum_sub_distrib,← sum_add_distrib,← Finset.sum_sub_distrib]
     refine Finset.sum_eq_zero fun x hx=>?_
     have hpole:=q76 (hS₂ x hx).1 (hS₂ x hx).2 (hp2_im x hx).1 (hp2_im x hx).2
     linear_combination x.2*hpole
   linear_combination hg_rect+h1_tot+h2_tot
 have hlim_b: Tendsto (fun R:ℝ=>∫ y in (-R)..R,F ((b:ℂ)+(y:ℂ)*I)) atTop
     (𝓝 (∫ v:ℝ,F ((b:ℂ)+(v:ℂ)*I))) :=
   intervalIntegral_tendsto_integral hInt_b tendsto_neg_atTop_atBot tendsto_id
 have hlim_a: Tendsto (fun R:ℝ=>∫ y in (-R)..R,F ((a:ℂ)+(y:ℂ)*I)) atTop
     (𝓝 (∫ v:ℝ,F ((a:ℂ)+(v:ℂ)*I))) :=
   intervalIntegral_tendsto_integral hInt_a tendsto_neg_atTop_atBot tendsto_id
 have hlim_lhs: Tendsto (fun R: ℝ =>
     (((∫ x in a..b,F ((x:ℂ)+((-R:ℝ):ℂ)*I)) -
         ∫ x in a..b,F ((x:ℂ)+(R:ℂ)*I)) +
       I*∫ y in (-R)..R,F ((b:ℂ)+(y:ℂ)*I)) -
       I*∫ y in (-R)..R,F ((a:ℂ)+(y:ℂ)*I)) atTop
     (𝓝 ((((0:ℂ) - 0)+I*∫ v:ℝ,F ((b:ℂ)+(v:ℂ)*I)) -
       I*∫ v:ℝ,F ((a:ℂ)+(v:ℂ)*I))) :=
   ((hBot.sub hTop).add (hlim_b.const_mul I)).sub (hlim_a.const_mul I)
 have hlim_const: Tendsto (fun R: ℝ =>
     (((∫ x in a..b,F ((x:ℂ)+((-R:ℝ):ℂ)*I)) -
         ∫ x in a..b,F ((x:ℂ)+(R:ℂ)*I)) +
       I*∫ y in (-R)..R,F ((b:ℂ)+(y:ℂ)*I)) -
       I*∫ y in (-R)..R,F ((a:ℂ)+(y:ℂ)*I)) atTop
     (𝓝 (2*(Real.pi:ℂ)*I*∑ x∈S₁,x.2)) :=
   tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop R₀).mono fun R hR=>(hrect R hR).symm)
 have heq:=tendsto_nhds_unique hlim_lhs hlim_const
 simp only [sub_self,zero_add] at heq
 have h2piI: 2*(Real.pi:ℂ)*I≠0:=by
   refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
   exact_mod_cast Real.pi_ne_zero
 have hpi: (2*(Real.pi:ℂ))≠0:=mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
 have hdiv: ∀ A B:ℂ,(1/(2*(Real.pi:ℂ)))*A - (1/(2*(Real.pi:ℂ)))*B =
     (I*A - I*B)/(2*(Real.pi:ℂ)*I):=fun A B=>by
   field_simp [hpi,Complex.I_ne_zero]
 rw [hdiv,heq,mul_div_cancel_left₀ _ h2piI]
lemma q78 (c v:ℝ) :
   ‖exp (((c:ℂ)+(v:ℂ)*I)^2)‖=Real.exp (c^2 - v^2):=by
 rw [norm_exp]
 congr 1
 simp [sq,mul_re]
lemma q79 (A:ℝ) :
   Integrable (fun v:ℝ=>Real.exp (A*|v| - v^2)):=by
 have h1: Integrable (fun v:ℝ=>Real.exp (-(1/2:ℝ)*v^2)):=integrable_exp_neg_mul_sq (by norm_num)
 refine Integrable.mono' (h1.const_mul (Real.exp (A^2/2)))
   (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v=>?_)
 rw [norm_of_nonneg (exp_pos _).le,← Real.exp_add]
 apply exp_le_exp.mpr
 nlinarith [sq_nonneg (|v| - A),sq_abs v]
lemma q80 (A:ℝ) :
   Integrable (fun v:ℝ=>(1+|v|^2)*Real.exp (A*|v| - v^2)):=by
 have hbase:=q79 (A+2)
 refine Integrable.mono' (hbase.const_mul 4)
   (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v=>?_)
 rw [norm_of_nonneg (by positivity)]
 have hpoly: 1+|v|^2≤ 4*Real.exp (2*|v|):=by
   have h1: 1+2*|v|+(2*|v|)^2/2≤ Real.exp (2*|v|):=by
     have h2:=Real.sum_le_exp_of_nonneg (by positivity: 0≤ 2*|v|) 3
     simp [sum_range_succ,Nat.factorial] at h2
     linarith
   nlinarith [abs_nonneg v]
 calc (1+|v|^2)*Real.exp (A*|v| - v^2)
    ≤ (4*Real.exp (2*|v|))*Real.exp (A*|v| - v^2):=mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
   _ = 4*(Real.exp (2*|v|)*Real.exp (A*|v| - v^2)):=by ring
   _ = 4*Real.exp ((A+2)*|v| - v^2):=by rw [← Real.exp_add]; congr 2; ring
noncomputable def q81 (k:ℕ) (s:ℂ): ℂ :=
 (1/(2*(Real.pi:ℂ))) *
   ∫ v:ℝ,riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k *
     q30 k s ((2:ℂ)+(v:ℂ)*I) *
     exp (((2:ℂ)+(v:ℂ)*I)^2) /
     ((2:ℂ)+(v:ℂ)*I)
noncomputable def q82 (k n:ℕ) (c:ℝ) (s:ℂ): ℂ :=
 (1/(2*(Real.pi:ℂ))) *
   ∫ v:ℝ,(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I)) *
     q30 k s ((c:ℂ)+(v:ℂ)*I) *
     exp (((c:ℂ)+(v:ℂ)*I)^2) /
     ((c:ℂ)+(v:ℂ)*I)
noncomputable def q83 (k n:ℕ) (s:ℂ):ℂ:=q82 k n 2 s
noncomputable def q84 (k n:ℕ):ℂ:=if k=1 then (if n=0 then 0 else 1) else (n.divisors.card:ℂ)
lemma q85 (k:ℕ): q84 k 0=0:=by unfold q84; split_ifs <;> simp_all
lemma q86 (k:ℕ) (s:ℂ) :
   q81 k (starRingEnd ℂ s)=starRingEnd ℂ (q81 k s):=by
 unfold q81
 rw [map_mul,map_div₀,map_one,map_mul,map_ofNat,Complex.conj_ofReal]
 congr 1
 have hconj_int: starRingEnd ℂ (∫ v:ℝ,riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k *
     q30 k s ((2:ℂ)+(v:ℂ)*I) *
     exp (((2:ℂ)+(v:ℂ)*I)^2) /
     ((2:ℂ)+(v:ℂ)*I)) =
     ∫ v:ℝ,starRingEnd ℂ (riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k *
       q30 k s ((2:ℂ)+(v:ℂ)*I) *
       exp (((2:ℂ)+(v:ℂ)*I)^2) /
       ((2:ℂ)+(v:ℂ)*I)) :=
   (Complex.conjCLE.integral_comp_comm _).symm
 rw [hconj_int,← integral_neg_eq_self (fun v: ℝ =>
     riemannZeta (starRingEnd ℂ s+(2:ℂ)+(v:ℂ)*I)^k *
     q30 k (starRingEnd ℂ s) ((2:ℂ)+(v:ℂ)*I) *
     exp (((2:ℂ)+(v:ℂ)*I)^2) /
     ((2:ℂ)+(v:ℂ)*I)) volume]
 refine integral_congr_ae (Eventually.of_forall fun v=>?_)
 have hu: (2:ℂ)+((-v:ℝ):ℂ)*I=starRingEnd ℂ ((2:ℂ)+(v:ℂ)*I):=by simp [map_add,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
 dsimp only
 rw [hu]
 have hsum: starRingEnd ℂ s+(2:ℂ)+((-v:ℝ):ℂ)*I =
     starRingEnd ℂ (s+(2:ℂ)+(v:ℂ)*I):=by
   rw [add_assoc,hu,← map_add,add_assoc]
 rw [hsum,riemannZeta_conj]
 unfold q30
 rw [← map_add,q31,q31,← map_div₀,← map_pow,← map_pow,← map_pow,Complex.exp_conj,← map_mul,← map_mul,← map_div₀]
noncomputable def q87 (k:ℕ) (s:ℂ): ℂ :=
 if k=1 then
   s⁻¹*exp (s^2)+(1 - s)⁻¹*exp ((1 - s)^2)
 else
   ((-s)⁻¹*(2 - 2*completedRiemannZeta₀ 0) - ((-s)⁻¹)^2+2)*exp (s^2) +
   ((1 - s)⁻¹*(2*completedRiemannZeta₀ 1 - 2) - ((1 - s)⁻¹)^2+2)*exp ((1 - s)^2)
lemma q88 (k:ℕ) (hk: k=1∨k=2) {t: ℝ} (ht: 4≤ t) :
   let s:ℂ:=(1/2:ℂ)+(t:ℂ)*I
   riemannZeta s^k=q81 k s+chi s^k*q81 k (1 - s) -
     q87 k s/s.Gammaℝ^k:=by
 dsimp only
 set s:ℂ:=(1/2:ℂ)+(t:ℂ)*I
 have hs_ne: s≠0:=by intro h; have:=congr_arg Complex.im h; simp [s] at this; linarith
 have h1s_ne: 1 - s≠0:=by intro h; have:=congr_arg Complex.im h; simp [s] at this; linarith
 have hgam_ne: s.Gammaℝ≠0:=by
   rw [Gammaℝ_def]
   refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]))
   rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
   exact exp_ne_zero _
 have hgam1_ne: (1 - s).Gammaℝ≠0:=by
   rw [Gammaℝ_def]
   refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]; norm_num))
   rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
   exact exp_ne_zero _
 let F:ℂ->ℂ:=fun u=>completedRiemannZeta (s+u)^k*exp (u^2)/u
 obtain ⟨M0,hM0,hstrip⟩:=q73 (-3) 3 (by norm_num)
 have hF_bound: ∀ c∈Set.Icc (-2:ℝ) 2,∀ v:ℝ,t+1≤ |v| ->
     ‖F ((c:ℂ)+(v:ℂ)*I)‖≤ (M0+2)^k*Real.exp (4 - v^2):=by
   intro c hc v hv
   set u:ℂ:=(c:ℂ)+(v:ℂ)*I
   have hre: -3≤ (s+u).re∧(s+u).re≤ 3:=by simp [s,u]; constructor <;> linarith [hc.1,hc.2]
   have hsu_norm: 1≤ ‖s+u‖:=by
     have him: |(s+u).im|=|t+v|:=by simp [s,u]
     have h1: 1≤ |t+v|:=by
       rcases le_or_gt 0 v with hv0 | hv0
       · rw [abs_of_nonneg (by linarith)]; linarith
       · rw [abs_of_neg hv0] at hv
         rw [abs_of_neg (by linarith)]; linarith
     calc (1:ℝ)≤ |(s+u).im|:=by rwa [him]
       _ ≤ ‖s+u‖:=abs_im_le_norm _
   have h1su_norm: 1≤ ‖1 - (s+u)‖:=by
     have him: |(1 - (s+u)).im|=|t+v|:=by
       simp [s,u]
       rw [show -v+-t=-(t+v) by ring,abs_neg]
     have h1: 1≤ |t+v|:=by
       rcases le_or_gt 0 v with hv0 | hv0
       · rw [abs_of_nonneg (by linarith)]; linarith
       · rw [abs_of_neg hv0] at hv
         rw [abs_of_neg (by linarith)]; linarith
     calc (1:ℝ)≤ |(1 - (s+u)).im|:=by rwa [him]
       _ ≤ ‖1 - (s+u)‖:=abs_im_le_norm _
   have hLam: ‖completedRiemannZeta (s+u)‖≤ M0+2:=by
     rw [completedRiemannZeta_eq]
     calc ‖completedRiemannZeta₀ (s+u) - 1/(s+u) - 1/(1 - (s+u))‖
        ≤ ‖completedRiemannZeta₀ (s+u)‖+‖1/(s+u)‖+‖1/(1 - (s+u))‖:=(norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
       _ ≤ M0+1+1:=by
           have h1: ‖1/(s+u)‖≤ 1:=by rw [norm_div,norm_one]; exact div_le_one_of_le₀ hsu_norm (by positivity)
           have h2: ‖1/(1 - (s+u))‖≤ 1:=by rw [norm_div,norm_one]; exact div_le_one_of_le₀ h1su_norm (by positivity)
           linarith [hstrip (s+u) hre.1 hre.2]
       _ = M0+2:=by ring
   have hu_ge: 1≤ ‖u‖:=by
     have: |v|=|u.im|:=by simp [u]
     calc (1:ℝ)≤ |v|:=by linarith
       _ ≤ ‖u‖:=by rw [this]; exact abs_im_le_norm _
   have hexp: ‖exp (u^2)‖≤ Real.exp (4 - v^2):=by
     rw [q78 c v]
     apply exp_le_exp.mpr
     have: c^2≤ 4:=by nlinarith [hc.1,hc.2]
     linarith
   dsimp [F]
   rw [norm_div,norm_mul,norm_pow]
   calc ‖completedRiemannZeta (s+u)‖^k*‖exp (u^2)‖ / ‖u‖
      ≤ ‖completedRiemannZeta (s+u)‖^k*‖exp (u^2)‖:=div_le_self (by positivity) hu_ge
     _ ≤ (M0+2)^k*Real.exp (4 - v^2):=mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hLam k) hexp (norm_nonneg _) (by positivity)
 have hInt_vert: ∀ c:ℝ,(c=-2∨c=2)->Integrable (fun v:ℝ=>F ((c:ℂ)+(v:ℂ)*I)):=by
   intro c hc
   have hcont: Continuous (fun v:ℝ=>F ((c:ℂ)+(v:ℂ)*I)):=by
     have hre_ne: ∀ v:ℝ,s+((c:ℂ)+(v:ℂ)*I)≠0 ∧
         1 - (s+((c:ℂ)+(v:ℂ)*I))≠0 ∧
         (c:ℂ)+(v:ℂ)*I≠0:=by
       intro v
       refine ⟨?_,?_,?_⟩
       · intro h0; have:=congr_arg Complex.re h0; simp [s] at this; rcases hc with rfl | rfl <;> linarith
       · intro h0; have:=congr_arg Complex.re h0; simp [s] at this; rcases hc with rfl | rfl <;> linarith
       · intro h0; have:=congr_arg Complex.re h0; simp at this; rcases hc with rfl | rfl <;> linarith
     rw [continuous_iff_continuousAt]
     intro v
     obtain ⟨h1,h2,h3⟩:=hre_ne v
     have hlam: ContinuousAt (fun v:ℝ=>completedRiemannZeta (s+((c:ℂ)+(v:ℂ)*I))) v:=by
       have hcomp: (fun v:ℝ=>completedRiemannZeta (s+((c:ℂ)+(v:ℂ)*I))) =
           fun v:ℝ=>completedRiemannZeta₀ (s+((c:ℂ)+(v:ℂ)*I)) -
             1/(s+((c:ℂ)+(v:ℂ)*I)) -
             1/(1 - (s+((c:ℂ)+(v:ℂ)*I))):=by
         ext w; exact completedRiemannZeta_eq _
       rw [hcomp]
       have hd0: ContinuousAt (fun w:ℝ=>completedRiemannZeta₀ (s+((c:ℂ)+(w:ℂ)*I))) v:=(differentiable_completedZeta₀.continuous.comp (by continuity)).continuousAt
       have hd1: ContinuousAt (fun w:ℝ=>1/(s+((c:ℂ)+(w:ℂ)*I))) v:=by fun_prop (disch:=exact h1)
       have hd2: ContinuousAt (fun w:ℝ=>1/(1 - (s+((c:ℂ)+(w:ℂ)*I)))) v:=by fun_prop (disch:=exact h2)
       exact (hd0.sub hd1).sub hd2
     have hexp_c: ContinuousAt (fun w:ℝ=>exp (((c:ℂ)+(w:ℂ)*I)^2)) v:=by fun_prop
     have hden_c: ContinuousAt (fun w:ℝ=>(c:ℂ)+(w:ℂ)*I) v:=by fun_prop
     exact ((hlam.pow k).mul hexp_c).div hden_c h3
   obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn
     (hcont.continuousOn (s:=Set.Icc (-(t+1)) (t+1)))
   have hgauss: Integrable (fun v:ℝ=>Real.exp (-v^2)):=by simpa using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
   let C:ℝ:=(|B|+1)*Real.exp ((t+1)^2)+(M0+2)^k*Real.exp 4
   refine Integrable.mono' (hgauss.const_mul C) hcont.aestronglyMeasurable (Eventually.of_forall fun v=>?_)
   by_cases hv: |v|≤ t+1
   · have hmem: v∈Set.Icc (-(t+1)) (t+1):=abs_le.mp hv
     have h1: ‖F ((c:ℂ)+(v:ℂ)*I)‖≤ |B|+1:=(hB v hmem).trans (by linarith [le_abs_self B])
     have h2: 1≤ Real.exp ((t+1)^2)*Real.exp (-v^2):=by rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [sq_abs v,abs_nonneg v])
     have h3: 0≤ (M0+2)^k*Real.exp 4*Real.exp (-v^2):=by positivity
     calc ‖F ((c:ℂ)+(v:ℂ)*I)‖≤ |B|+1:=h1
       _ ≤ (|B|+1)*(Real.exp ((t+1)^2)*Real.exp (-v^2)):=le_mul_of_one_le_right (by positivity) h2
       _ ≤ C*Real.exp (-v^2):=by dsimp [C]; linarith
   · push Not at hv
     have hc_mem: c∈Set.Icc (-2:ℝ) 2:=by rcases hc with rfl | rfl <;> norm_num
     have h1:=hF_bound c hc_mem v hv.le
     rw [show (4:ℝ) - v^2=4+(-v^2) by ring,Real.exp_add] at h1
     have h2: 0≤ (|B|+1)*Real.exp ((t+1)^2)*Real.exp (-v^2):=by positivity
     calc ‖F ((c:ℂ)+(v:ℂ)*I)‖≤ (M0+2)^k*(Real.exp 4*Real.exp (-v^2)):=h1
       _ ≤ C*Real.exp (-v^2):=by dsimp [C]; linarith
 have hHoriz: ∀ σ_sign:ℝ,(σ_sign=1∨σ_sign=-1) ->
     Tendsto (fun R:ℝ=>∫ x in (-2:ℝ)..2,F ((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I)) atTop (𝓝 0):=by
   intro σ_sign hsig
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have hdom: Tendsto (fun R:ℝ=>4*((M0+2)^k*Real.exp (4 - R^2))) atTop (𝓝 0):=by
     have hexp0: Tendsto (fun R:ℝ=>Real.exp (4 - R^2)) atTop (𝓝 0):=by
       refine Real.tendsto_exp_atBot.comp ?_
       rw [tendsto_atTop_atBot]
       intro b
       refine ⟨max 1 (Real.sqrt (max 0 (4 - b))+1),fun R hR=>?_⟩
       have h1: Real.sqrt (max 0 (4 - b))+1≤ R:=(le_max_right _ _).trans hR
       have h2: max 0 (4 - b)≤ R^2:=by
         have hnn: 0≤ Real.sqrt (max 0 (4 - b)):=sqrt_nonneg _
         have hsq:=Real.sq_sqrt (le_max_left (0:ℝ) (4 - b))
         nlinarith
       linarith [le_max_right (0:ℝ) (4 - b)]
     simpa using (hexp0.const_mul ((M0+2)^k)).const_mul 4
   refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hdom
   filter_upwards [Filter.eventually_ge_atTop (t+1)] with R hR
   have habs: |σ_sign*R|=R:=by
     rcases hsig with rfl | rfl
     · simp [abs_of_pos (by linarith: 0 < R)]
     · simp [abs_of_pos (by linarith: 0 < R)]
   have hbound_int: ∀ x∈Set.Ioc (-2:ℝ) 2,
       ‖F ((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I)‖≤ (M0+2)^k*Real.exp (4 - R^2):=by
     intro x hx
     have h1:=hF_bound x ⟨hx.1.le,hx.2⟩ (σ_sign*R) (by rw [habs]; exact hR)
     have hsq: (σ_sign*R)^2=R^2:=by rcases hsig with rfl | rfl <;> ring
     rwa [hsq] at h1
   have hle:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=-2) (b:=2)
     (f:=fun x:ℝ=>F ((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I))
     (C:=(M0+2)^k*Real.exp (4 - R^2))
     (fun x hx=>by
       rw [Set.uIoc_of_le (by norm_num: (-2:ℝ)≤ 2)] at hx
       exact hbound_int x hx)
   have h4: |(2:ℝ) - (-2)|=4:=by norm_num
   exact hle.trans_eq (by rw [h4]; ring)
 have hshift: (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((2:ℂ)+(v:ℂ)*I)) -
     (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((-2:ℂ)+(v:ℂ)*I)) =
     completedRiemannZeta s^k+q87 k s:=by
   let p₁:ℂ:=-s
   let p₂:ℂ:=1 - s
   let e:ℂ->ℂ:=fun u=>exp (u^2)
   have he_diff: Differentiable ℂ e:=fun u=>by dsimp [e]; fun_prop
   have hLam0_diff: Differentiable ℂ (fun u=>completedRiemannZeta₀ (s+u)):=differentiable_completedZeta₀.comp (differentiable_const s |>.add differentiable_id)
   have hp1_re: (-2:ℝ) < p₁.re∧p₁.re < 2:=by simp [p₁,s]; norm_num
   have hp2_re: (-2:ℝ) < p₂.re∧p₂.re < 2:=by simp [p₂,s]; norm_num
   have hp0_re: (-2:ℝ) < (0:ℂ).re∧(0:ℂ).re < 2:=by simp
   have h_dslope_diff: ∀ (f:ℂ->ℂ) (p:ℂ),Differentiable ℂ f->Differentiable ℂ (dslope f p):=by
     intro f p hf
     rw [← differentiableOn_univ] at hf ⊢
     exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf
   have h_dslope_eq: ∀ (f:ℂ->ℂ) (p u:ℂ),u≠p ->
       f u*(u - p)⁻¹=dslope f p u+f p*(u - p)⁻¹:=by
     intro f p u hu
     have h:=sub_smul_dslope f p u
     rw [smul_eq_mul] at h
     have hne: u - p≠0:=sub_ne_zero.mpr hu
     calc f u*(u - p)⁻¹=((u - p)*dslope f p u+f p)*(u - p)⁻¹:=by
           congr 1; linear_combination -h
       _ = dslope f p u+f p*(u - p)⁻¹:=by field_simp [hne]
   have h_dslope2_eq: ∀ (f:ℂ->ℂ) (p u:ℂ),u≠p ->
       f u*((u - p)⁻¹)^2 =
         dslope (dslope f p) p u+deriv f p*(u - p)⁻¹+f p*((u - p)⁻¹)^2:=by
     intro f p u hu
     have h1:=h_dslope_eq f p u hu
     have h2:=h_dslope_eq (dslope f p) p u hu
     rw [dslope_same] at h2
     have hne: u - p≠0:=sub_ne_zero.mpr hu
     calc f u*((u - p)⁻¹)^2=(f u*(u - p)⁻¹)*(u - p)⁻¹:=by ring
       _ = (dslope f p u+f p*(u - p)⁻¹)*(u - p)⁻¹:=by rw [h1]
       _ = dslope f p u*(u - p)⁻¹+f p*((u - p)⁻¹)^2:=by ring
       _ = dslope (dslope f p) p u+deriv f p*(u - p)⁻¹+f p*((u - p)⁻¹)^2:=by rw [h2]
   have hderiv_e: ∀ p:ℂ,deriv e p=2*p*exp (p^2):=by
     intro p
     have h1: HasDerivAt (fun u:ℂ=>u^2) (2*p) p:=by simpa using hasDerivAt_pow 2 p
     have h2: HasDerivAt e (exp (p^2)*(2*p)) p:=(Complex.hasDerivAt_exp (p^2)).comp p h1
     rw [h2.deriv]; ring
   have hTop': Tendsto (fun R:ℝ=>∫ x in (-2:ℝ)..2,F ((x:ℂ)+(R:ℂ)*I)) atTop (𝓝 0):=by simpa using hHoriz 1 (Or.inl rfl)
   have hBot': Tendsto (fun R:ℝ=>∫ x in (-2:ℝ)..2,F ((x:ℂ)+((-R:ℝ):ℂ)*I)) atTop (𝓝 0):=by simpa using hHoriz (-1) (Or.inr rfl)
   have h0_ne_p1: (0:ℂ)≠p₁:=by intro h; exact hs_ne (neg_eq_zero.mp h.symm)
   have h0_ne_p2: (0:ℂ)≠p₂:=h1s_ne.symm
   have hp1_ne_p2: p₁≠p₂:=by intro h; have:=congr_arg Complex.re h; simp [p₁,p₂,s] at this; norm_num at this
   rcases hk with rfl | rfl
   ·
     let N₀:ℂ->ℂ:=fun u=>(completedRiemannZeta₀ (s+u) - s⁻¹ - (1 - s)⁻¹)*e u
     have hN0_diff: Differentiable ℂ N₀:=((hLam0_diff.sub (differentiable_const _)).sub (differentiable_const _)).mul he_diff
     let g:ℂ->ℂ:=fun u=>dslope N₀ 0 u+s⁻¹*dslope e p₁ u+(1 - s)⁻¹*dslope e p₂ u
     have hg_diff: DifferentiableOn ℂ g {u: ℂ | (-2:ℝ)≤ u.re∧u.re≤ 2} :=
       (((h_dslope_diff N₀ 0 hN0_diff).add
         ((differentiable_const _).mul (h_dslope_diff e p₁ he_diff))).add
         ((differentiable_const _).mul (h_dslope_diff e p₂ he_diff))).differentiableOn
     let S₁: Finset (ℂ × ℂ) :=
       {((0:ℂ),completedRiemannZeta s),(p₁,s⁻¹*exp (s^2)),(p₂,(1 - s)⁻¹*exp ((1 - s)^2))}
     have hS₁_re: ∀ x∈S₁,(-2:ℝ) < x.1.re∧x.1.re < 2:=by
       intro x hx
       simp only [S₁,Finset.mem_insert,Finset.mem_singleton] at hx
       rcases hx with rfl | rfl | rfl
       · exact hp0_re
       · exact hp1_re
       · exact hp2_re
     have hsum_S1: ∑ x∈S₁,x.2=completedRiemannZeta s^1+q87 1 s:=by
       have hne1: ((0:ℂ),completedRiemannZeta s) ∉
           ({(p₁,s⁻¹*exp (s^2)),(p₂,(1 - s)⁻¹*exp ((1 - s)^2))}: Finset (ℂ × ℂ)):=by
         simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or]
         exact ⟨fun h=>h0_ne_p1 h.1,fun h=>h0_ne_p2 h.1⟩
       have hne2: (p₁,s⁻¹*exp (s^2)) ∉
           ({(p₂,(1 - s)⁻¹*exp ((1 - s)^2))}: Finset (ℂ × ℂ)):=by
         simp only [Finset.mem_singleton,Prod.mk.injEq]
         exact fun h=>hp1_ne_p2 h.1
       dsimp only [S₁]
       rw [Finset.sum_insert hne1,Finset.sum_insert hne2,Finset.sum_singleton]
       simp [q87]
     have hF_split: ∀ u:ℂ,(-2:ℝ)≤ u.re->u.re≤ 2 ->
         (∀ x∈S₁,u≠x.1)->(∀ x∈(∅: Finset (ℂ × ℂ)),u≠x.1) ->
         F u=g u+(∑ x∈S₁,x.2*(u - x.1)⁻¹)+(∑ x∈(∅: Finset (ℂ × ℂ)),x.2*((u - x.1)⁻¹)^2):=by
       intro u _ _ hne _
       have hu0: u≠0:=hne ((0:ℂ),completedRiemannZeta s) (by simp [S₁])
       have hup1: u≠p₁:=hne (p₁,s⁻¹*exp (s^2)) (by simp [S₁])
       have hup2: u≠p₂:=hne (p₂,(1 - s)⁻¹*exp ((1 - s)^2)) (by simp [S₁])
       have hne1: ((0:ℂ),completedRiemannZeta s) ∉
           ({(p₁,s⁻¹*exp (s^2)),(p₂,(1 - s)⁻¹*exp ((1 - s)^2))}: Finset (ℂ × ℂ)):=by
         simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or]
         exact ⟨fun h=>h0_ne_p1 h.1,fun h=>h0_ne_p2 h.1⟩
       have hne2: (p₁,s⁻¹*exp (s^2)) ∉
           ({(p₂,(1 - s)⁻¹*exp ((1 - s)^2))}: Finset (ℂ × ℂ)):=by
         simp only [Finset.mem_singleton,Prod.mk.injEq]
         exact fun h=>hp1_ne_p2 h.1
       dsimp only [S₁]
       rw [Finset.sum_insert hne1,Finset.sum_insert hne2,Finset.sum_singleton,Finset.sum_empty,add_zero]
       have h0:=h_dslope_eq N₀ 0 u hu0
       have h1:=h_dslope_eq e p₁ u hup1
       have h2:=h_dslope_eq e p₂ u hup2
       have hN0_0: N₀ 0=completedRiemannZeta s:=by
         simp only [N₀,add_zero,e,zero_pow two_ne_zero,Complex.exp_zero,mul_one,completedRiemannZeta_eq,one_div]
       have hep1: e p₁=exp (s^2):=by simp [e,p₁]
       have hep2: e p₂=exp ((1 - s)^2):=by simp [e,p₂]
       have hsu_ne: s+u≠0:=by intro h0; exact hup1 (eq_neg_of_add_eq_zero_right h0)
       have h1su_ne: 1 - (s+u)≠0:=by intro h0; exact hup2 (by linear_combination -h0)
       have hup1_eq: u - p₁=s+u:=by dsimp [p₁]; ring
       have hup2_eq: u - p₂=-(1 - (s+u)):=by dsimp [p₂]; ring
       have hF_alg: F u=N₀ u*(u - 0)⁻¹+s⁻¹*(e u*(u - p₁)⁻¹)+(1 - s)⁻¹*(e u*(u - p₂)⁻¹):=by
         dsimp [F,N₀,e]
         rw [pow_one,completedRiemannZeta_eq,hup1_eq,hup2_eq,sub_zero]
         field_simp [hu0,hs_ne,h1s_ne,hsu_ne,h1su_ne]
         ring
       rw [hF_alg,h0,h1,h2,hN0_0,hep1,hep2]
       dsimp only [g]
       ring
     have hres:=q77 (by norm_num: (-2:ℝ) < 2) F g S₁ ∅
       hg_diff hS₁_re (by simp) hF_split (hInt_vert (-2) (Or.inl rfl)) (hInt_vert 2 (Or.inr rfl))
       hTop' hBot'
     simpa only [Complex.ofReal_ofNat,ofReal_neg,hsum_S1] using hres
   ·
     let N₀:ℂ->ℂ:=fun u =>
       (completedRiemannZeta₀ (s+u)^2 - p₁⁻¹*(2 - 2*completedRiemannZeta₀ (s+u)) -
         p₂⁻¹*(2*completedRiemannZeta₀ (s+u) - 2)+p₁⁻¹^2+p₂⁻¹^2)*e u
     let N₁:ℂ->ℂ:=fun u=>(p₁⁻¹*(2 - 2*completedRiemannZeta₀ (s+u)) - p₁⁻¹^2)*e u
     let N₂:ℂ->ℂ:=fun u=>(p₂⁻¹*(2*completedRiemannZeta₀ (s+u) - 2) - p₂⁻¹^2)*e u
     have hN0_diff: Differentiable ℂ N₀:=by
       dsimp [N₀]
       refine (((((hLam0_diff.pow 2).sub
         ((differentiable_const _).mul ((differentiable_const _).sub ((differentiable_const _).mul hLam0_diff)))).sub
         ((differentiable_const _).mul (((differentiable_const _).mul hLam0_diff).sub (differentiable_const _)))).add
         (differentiable_const _)).add (differentiable_const _)).mul he_diff
     have hN1_diff: Differentiable ℂ N₁:=by
       dsimp [N₁]
       refine (((differentiable_const _).mul ((differentiable_const _).sub ((differentiable_const _).mul hLam0_diff))).sub
         (differentiable_const _)).mul he_diff
     have hN2_diff: Differentiable ℂ N₂:=by
       dsimp [N₂]
       refine (((differentiable_const _).mul (((differentiable_const _).mul hLam0_diff).sub (differentiable_const _))).sub
         (differentiable_const _)).mul he_diff
     let g:ℂ->ℂ:=fun u =>
       dslope N₀ 0 u+dslope N₁ p₁ u+dslope N₂ p₂ u+p₁⁻¹*dslope (dslope e p₁) p₁ u+p₂⁻¹*dslope (dslope e p₂) p₂ u
     have hg_diff: DifferentiableOn ℂ g {u: ℂ | (-2:ℝ)≤ u.re∧u.re≤ 2} :=
       (((((h_dslope_diff N₀ 0 hN0_diff).add (h_dslope_diff N₁ p₁ hN1_diff)).add
         (h_dslope_diff N₂ p₂ hN2_diff)).add
         ((differentiable_const _).mul (h_dslope_diff _ p₁ (h_dslope_diff e p₁ he_diff)))).add
         ((differentiable_const _).mul (h_dslope_diff _ p₂ (h_dslope_diff e p₂ he_diff)))).differentiableOn
     let r₁:ℂ:=((-s)⁻¹*(2 - 2*completedRiemannZeta₀ 0) - ((-s)⁻¹)^2+2)*exp (s^2)
     let r₂:ℂ:=((1 - s)⁻¹*(2*completedRiemannZeta₀ 1 - 2) - ((1 - s)⁻¹)^2+2)*exp ((1 - s)^2)
     let S₁: Finset (ℂ × ℂ):={((0:ℂ),completedRiemannZeta s^2),(p₁,r₁),(p₂,r₂)}
     let S₂: Finset (ℂ × ℂ):={(p₁,p₁⁻¹*exp (s^2)),(p₂,p₂⁻¹*exp ((1 - s)^2))}
     have hS₁_re: ∀ x∈S₁,(-2:ℝ) < x.1.re∧x.1.re < 2:=by
       intro x hx
       simp only [S₁,Finset.mem_insert,Finset.mem_singleton] at hx
       rcases hx with rfl | rfl | rfl
       · exact hp0_re
       · exact hp1_re
       · exact hp2_re
     have hS₂_re: ∀ x∈S₂,(-2:ℝ) < x.1.re∧x.1.re < 2:=by
       intro x hx
       simp only [S₂,Finset.mem_insert,Finset.mem_singleton] at hx
       rcases hx with rfl | rfl
       · exact hp1_re
       · exact hp2_re
     have hne1: ((0:ℂ),completedRiemannZeta s^2) ∉ ({(p₁,r₁),(p₂,r₂)}: Finset (ℂ × ℂ)):=by
       simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or]
       exact ⟨fun h=>h0_ne_p1 h.1,fun h=>h0_ne_p2 h.1⟩
     have hne2: (p₁,r₁) ∉ ({(p₂,r₂)}: Finset (ℂ × ℂ)):=by
       simp only [Finset.mem_singleton,Prod.mk.injEq]
       exact fun h=>hp1_ne_p2 h.1
     have hne3: (p₁,p₁⁻¹*exp (s^2)) ∉
         ({(p₂,p₂⁻¹*exp ((1 - s)^2))}: Finset (ℂ × ℂ)):=by
       simp only [Finset.mem_singleton,Prod.mk.injEq]
       exact fun h=>hp1_ne_p2 h.1
     have hsum_S1: ∑ x∈S₁,x.2=completedRiemannZeta s^2+q87 2 s:=by
       dsimp only [S₁]
       rw [Finset.sum_insert hne1,Finset.sum_insert hne2,Finset.sum_singleton]
       simp [q87,r₁,r₂]
     have hF_split: ∀ u:ℂ,(-2:ℝ)≤ u.re->u.re≤ 2 ->
         (∀ x∈S₁,u≠x.1)->(∀ x∈S₂,u≠x.1) ->
         F u=g u+(∑ x∈S₁,x.2*(u - x.1)⁻¹)+(∑ x∈S₂,x.2*((u - x.1)⁻¹)^2):=by
       intro u _ _ hne _
       have hu0: u≠0:=hne ((0:ℂ),completedRiemannZeta s^2) (by simp [S₁])
       have hup1: u≠p₁:=hne (p₁,r₁) (by simp [S₁])
       have hup2: u≠p₂:=hne (p₂,r₂) (by simp [S₁])
       dsimp only [S₁,S₂]
       rw [Finset.sum_insert hne1,Finset.sum_insert hne2,Finset.sum_singleton,Finset.sum_insert hne3,Finset.sum_singleton]
       have h0:=h_dslope_eq N₀ 0 u hu0
       have h1:=h_dslope_eq N₁ p₁ u hup1
       have h2:=h_dslope_eq N₂ p₂ u hup2
       have h3:=h_dslope2_eq e p₁ u hup1
       have h4:=h_dslope2_eq e p₂ u hup2
       have hp1_ne: p₁≠0:=neg_ne_zero.mpr hs_ne
       have hp2_ne: p₂≠0:=h1s_ne
       have hN0_0: N₀ 0=completedRiemannZeta s^2:=by
         simp only [N₀,add_zero,e,zero_pow two_ne_zero,Complex.exp_zero,mul_one,completedRiemannZeta_eq,p₁,p₂,one_div]
         field_simp [hs_ne,h1s_ne]
         ring
       have hN1_p1: N₁ p₁+p₁⁻¹*deriv e p₁=r₁:=by
         rw [hderiv_e p₁]
         dsimp [N₁,e,r₁,p₁]
         rw [add_neg_cancel]
         have hneg: (-s)^2=s^2:=neg_sq s
         rw [hneg]
         field_simp [hs_ne]
       have hN2_p2: N₂ p₂+p₂⁻¹*deriv e p₂=r₂:=by
         rw [hderiv_e p₂]
         dsimp [N₂,e,r₂,p₂]
         have hs1: s+(1 - s)=1:=by ring
         rw [hs1]
         field_simp [h1s_ne]
       have hep1: e p₁=exp (s^2):=by simp [e,p₁]
       have hep2: e p₂=exp ((1 - s)^2):=by simp [e,p₂]
       have hsu_ne: s+u≠0:=by intro h0; exact hup1 (eq_neg_of_add_eq_zero_right h0)
       have h1su_ne: 1 - (s+u)≠0:=by intro h0; exact hup2 (by linear_combination -h0)
       have hup1_eq: u - p₁=s+u:=by dsimp [p₁]; ring
       have hup2_eq: u - p₂=-(1 - (s+u)):=by dsimp [p₂]; ring
       have hF_alg: F u =
           N₀ u*(u - 0)⁻¹+N₁ u*(u - p₁)⁻¹+N₂ u*(u - p₂)⁻¹+p₁⁻¹*(e u*((u - p₁)⁻¹)^2)+p₂⁻¹*(e u*((u - p₂)⁻¹)^2):=by
         dsimp [F,N₀,N₁,N₂,e]
         rw [completedRiemannZeta_eq,hup1_eq,hup2_eq,sub_zero]
         have hp1_def: p₁=-s:=rfl
         have hp2_def: p₂=1 - s:=rfl
         rw [hp1_def,hp2_def]
         field_simp [hu0,hs_ne,h1s_ne,hsu_ne,h1su_ne]
         ring
       rw [hF_alg,h0,h1,h2,h3,h4,hN0_0,hep1,hep2]
       dsimp only [g]
       linear_combination hN1_p1*(u - p₁)⁻¹+hN2_p2*(u - p₂)⁻¹
     have hres:=q77 (by norm_num: (-2:ℝ) < 2) F g S₁ S₂
       hg_diff hS₁_re hS₂_re hF_split (hInt_vert (-2) (Or.inl rfl)) (hInt_vert 2 (Or.inr rfl))
       hTop' hBot'
     simpa only [Complex.ofReal_ofNat,ofReal_neg,hsum_S1] using hres
 have hRight: (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((2:ℂ)+(v:ℂ)*I)) =
     s.Gammaℝ^k*q81 k s:=by
   unfold q81
   rw [← mul_assoc,mul_comm (s.Gammaℝ^k),mul_assoc]
   congr 1
   rw [← integral_const_mul]
   refine integral_congr_ae (Eventually.of_forall fun v=>?_)
   have hsu_ne: s+((2:ℂ)+(v:ℂ)*I)≠0:=by intro h0; have:=congr_arg Complex.re h0; simp [s] at this; linarith
   have hlam: completedRiemannZeta (s+((2:ℂ)+(v:ℂ)*I)) =
       (s+((2:ℂ)+(v:ℂ)*I)).Gammaℝ*riemannZeta (s+((2:ℂ)+(v:ℂ)*I)):=by
     rw [riemannZeta_def_of_ne_zero hsu_ne]
     have hne: (s+((2:ℂ)+(v:ℂ)*I)).Gammaℝ≠0:=by
       rw [Gammaℝ_def]
       refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]; norm_num))
       rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
       exact exp_ne_zero _
     exact (mul_div_cancel₀ _ hne).symm
   dsimp [F]
   unfold q30
   rw [add_assoc s (2:ℂ),hlam,mul_pow,div_pow]
   field_simp [hgam_ne]
 have hLeft: -(1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((-2:ℂ)+(v:ℂ)*I)) =
     (1 - s).Gammaℝ^k*q81 k (1 - s):=by
   unfold q81
   have hneg: ∫ v:ℝ,F ((-2:ℂ)+(v:ℂ)*I) =
       ∫ v:ℝ,F ((-2:ℂ)+((-v:ℝ):ℂ)*I) :=
     (integral_neg_eq_self (fun v:ℝ=>F ((-2:ℂ)+(v:ℂ)*I)) volume).symm
   rw [hneg,neg_mul,← mul_neg,← integral_neg,← mul_assoc,mul_comm ((1 - s).Gammaℝ^k),mul_assoc]
   congr 1
   rw [← integral_const_mul]
   refine integral_congr_ae (Eventually.of_forall fun v=>?_)
   have harg: (-2:ℂ)+((-v:ℝ):ℂ)*I=-((2:ℂ)+(v:ℂ)*I):=by push_cast; ring
   have hfe: completedRiemannZeta (s+(-((2:ℂ)+(v:ℂ)*I))) =
       completedRiemannZeta (1 - s+((2:ℂ)+(v:ℂ)*I)):=by
     rw [← completedRiemannZeta_one_sub]
     congr 1; ring
   have h1su_ne: 1 - s+((2:ℂ)+(v:ℂ)*I)≠0:=by intro h0; have:=congr_arg Complex.re h0; simp [s] at this; linarith
   have hlam: completedRiemannZeta (1 - s+((2:ℂ)+(v:ℂ)*I)) =
       (1 - s+((2:ℂ)+(v:ℂ)*I)).Gammaℝ*riemannZeta (1 - s+((2:ℂ)+(v:ℂ)*I)):=by
     rw [riemannZeta_def_of_ne_zero h1su_ne]
     have hne: (1 - s+((2:ℂ)+(v:ℂ)*I)).Gammaℝ≠0:=by
       rw [Gammaℝ_def]
       refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]; norm_num))
       rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
       exact exp_ne_zero _
     exact (mul_div_cancel₀ _ hne).symm
   dsimp [F]
   unfold q30
   rw [harg,hfe,neg_sq,div_neg,neg_neg,add_assoc (1 - s) (2:ℂ),hlam,mul_pow,div_pow]
   field_simp [hgam1_ne]
 have hLhs_eq: (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((2:ℂ)+(v:ℂ)*I)) -
     (1/(2*(Real.pi:ℂ)))*(∫ v:ℝ,F ((-2:ℂ)+(v:ℂ)*I)) =
     s.Gammaℝ^k*q81 k s+(1 - s).Gammaℝ^k*q81 k (1 - s):=by
   linear_combination hRight+hLeft
 rw [hLhs_eq] at hshift
 have hzeta_s: completedRiemannZeta s=s.Gammaℝ*riemannZeta s:=by rw [riemannZeta_def_of_ne_zero hs_ne,mul_div_cancel₀ _ hgam_ne]
 rw [hzeta_s,mul_pow] at hshift
 unfold chi
 rw [div_pow]
 have hgk_ne: s.Gammaℝ^k≠0:=pow_ne_zero k hgam_ne
 field_simp [hgk_ne]
 linear_combination -hshift
lemma q89 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ t:ℝ,20≤ t ->
     ‖q87 k ((1/2:ℂ)+(t:ℂ)*I) /
       ((1/2:ℂ)+(t:ℂ)*I).Gammaℝ^k‖≤ C*Real.exp (-t^2/2):=by
 obtain ⟨C0,hC0,hinv⟩:=q33
 let M:ℝ:=10+4*‖completedRiemannZeta₀ 0‖+4*‖completedRiemannZeta₀ 1‖
 let C:ℝ:=M*Real.exp 1*(max 1 C0)^2
 refine ⟨C,by positivity,fun t ht=>?_⟩
 set s:ℂ:=(1/2:ℂ)+(t:ℂ)*I
 have hs_ge: 1≤ ‖s‖:=by
   have: t=|s.im|:=by simp [s,abs_of_pos (by linarith: 0 < t)]
   calc (1:ℝ)≤ t:=by linarith
     _ ≤ ‖s‖:=by rw [this]; exact abs_im_le_norm s
 have h1s_ge: 1≤ ‖1 - s‖:=by
   have: t=|(1 - s).im|:=by simp [s,abs_of_pos (by linarith: 0 < t)]
   calc (1:ℝ)≤ t:=by linarith
     _ ≤ ‖1 - s‖:=by rw [this]; exact abs_im_le_norm (1 - s)
 have hexp_s: ‖exp (s^2)‖=Real.exp (1/4 - t^2):=by
   have hs': s=((1/2:ℝ):ℂ)+(t:ℂ)*I:=by simp [s]
   rw [hs',q78]; ring_nf
 have hexp_1s: ‖exp ((1 - s)^2)‖=Real.exp (1/4 - t^2):=by
   have h1s': 1 - s=((1/2:ℝ):ℂ)+((-t:ℝ):ℂ)*I:=by
     apply Complex.ext
     · simp [s]; norm_num
     · simp [s]
   rw [h1s',q78]; ring_nf
 have hres_le: ‖q87 k s‖≤ M*Real.exp (1/4 - t^2):=by
   rcases hk with rfl | rfl
   · simp only [q87,↓reduceIte]
     calc ‖s⁻¹*exp (s^2)+(1 - s)⁻¹*exp ((1 - s)^2)‖
        ≤ ‖s⁻¹‖*‖exp (s^2)‖+‖(1 - s)⁻¹‖*‖exp ((1 - s)^2)‖:=(norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
       _ ≤ 1*Real.exp (1/4 - t^2)+1*Real.exp (1/4 - t^2):=by
           rw [hexp_s,hexp_1s,norm_inv,norm_inv]
           gcongr
           · exact inv_le_one_of_one_le₀ hs_ge
           · exact inv_le_one_of_one_le₀ h1s_ge
       _ ≤ M*Real.exp (1/4 - t^2):=by
           have: (2:ℝ)≤ M:=by dsimp [M]; linarith [norm_nonneg (completedRiemannZeta₀ 0),norm_nonneg (completedRiemannZeta₀ 1)]
           nlinarith [exp_pos (1/4 - t^2)]
   · simp only [q87,show (2:ℕ)≠1 by decide,↓reduceIte]
     have hinv1: ‖(-s)⁻¹‖≤ 1:=by rw [norm_inv,norm_neg]; exact inv_le_one_of_one_le₀ hs_ge
     have hinv2: ‖(1 - s)⁻¹‖≤ 1:=by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1s_ge
     have hb1: ‖(-s)⁻¹*(2 - 2*completedRiemannZeta₀ 0) - ((-s)⁻¹)^2+2‖ ≤
         5+2*‖completedRiemannZeta₀ 0‖:=by
       calc _ ≤ ‖(-s)⁻¹*(2 - 2*completedRiemannZeta₀ 0)‖+‖((-s)⁻¹)^2‖+‖(2:ℂ)‖ :=
             (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
         _ ≤ 1*(2+2*‖completedRiemannZeta₀ 0‖)+1^2+2:=by
             rw [norm_mul,norm_pow,norm_ofNat]
             have hsub: ‖2 - 2*completedRiemannZeta₀ 0‖≤ 2+2*‖completedRiemannZeta₀ 0‖:=by
               calc _ ≤ ‖(2:ℂ)‖+‖2*completedRiemannZeta₀ 0‖:=norm_sub_le _ _
                 _ = 2+2*‖completedRiemannZeta₀ 0‖:=by rw [norm_mul,norm_ofNat]
             exact add_le_add (add_le_add (mul_le_mul hinv1 hsub (norm_nonneg _) zero_le_one)
               (pow_le_pow_left₀ (norm_nonneg _) hinv1 2)) le_rfl
         _ = 5+2*‖completedRiemannZeta₀ 0‖:=by ring
     have hb2: ‖(1 - s)⁻¹*(2*completedRiemannZeta₀ 1 - 2) - ((1 - s)⁻¹)^2+2‖ ≤
         5+2*‖completedRiemannZeta₀ 1‖:=by
       calc _ ≤ ‖(1 - s)⁻¹*(2*completedRiemannZeta₀ 1 - 2)‖+‖((1 - s)⁻¹)^2‖+‖(2:ℂ)‖ :=
             (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
         _ ≤ 1*(2*‖completedRiemannZeta₀ 1‖+2)+1^2+2:=by
             rw [norm_mul,norm_pow,norm_ofNat]
             have hsub: ‖2*completedRiemannZeta₀ 1 - 2‖≤ 2*‖completedRiemannZeta₀ 1‖+2:=by
               calc _ ≤ ‖2*completedRiemannZeta₀ 1‖+‖(2:ℂ)‖:=norm_sub_le _ _
                 _ = 2*‖completedRiemannZeta₀ 1‖+2:=by rw [norm_mul,norm_ofNat]
             exact add_le_add (add_le_add (mul_le_mul hinv2 hsub (norm_nonneg _) zero_le_one)
               (pow_le_pow_left₀ (norm_nonneg _) hinv2 2)) le_rfl
         _ = 5+2*‖completedRiemannZeta₀ 1‖:=by ring
     calc _ ≤ ‖((-s)⁻¹*(2 - 2*completedRiemannZeta₀ 0) - ((-s)⁻¹)^2+2)*exp (s^2)‖ +
           ‖((1 - s)⁻¹*(2*completedRiemannZeta₀ 1 - 2) - ((1 - s)⁻¹)^2+2)*exp ((1 - s)^2)‖ :=
           norm_add_le _ _
       _ = _*Real.exp (1/4 - t^2)+_*Real.exp (1/4 - t^2):=by rw [norm_mul,norm_mul,hexp_s,hexp_1s]
       _ ≤ (5+2*‖completedRiemannZeta₀ 0‖)*Real.exp (1/4 - t^2)+(5+2*‖completedRiemannZeta₀ 1‖)*Real.exp (1/4 - t^2):=by gcongr
       _ ≤ M*Real.exp (1/4 - t^2):=by
           dsimp [M]; nlinarith [exp_pos (1/4 - t^2),norm_nonneg (completedRiemannZeta₀ 0),norm_nonneg (completedRiemannZeta₀ 1)]
 have hgam_inv: ‖s.Gammaℝ‖⁻¹^k≤ (max 1 C0)^2*Real.exp (Real.pi*t):=by
   have h1:=hinv (1/2) (by norm_num) t (by linarith)
   have h1': ‖s.Gammaℝ‖⁻¹≤ max 1 C0*Real.exp (Real.pi*t/2):=by
     have hs_eq: ((1/2:ℝ):ℂ)+(t:ℂ)*I=s:=by simp [s]
     rw [← hs_eq]
     exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
   have hge1: 1≤ max 1 C0*Real.exp (Real.pi*t/2):=by
     have:=Real.one_le_exp (show 0≤ Real.pi*t/2 by positivity)
     nlinarith [le_max_left (1:ℝ) C0]
   have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
   calc ‖s.Gammaℝ‖⁻¹^k≤ (max 1 C0*Real.exp (Real.pi*t/2))^k :=
         pow_le_pow_left₀ (by positivity) h1' k
     _ ≤ (max 1 C0*Real.exp (Real.pi*t/2))^2:=pow_le_pow_right₀ hge1 hk2
     _ = (max 1 C0)^2*Real.exp (Real.pi*t):=by rw [mul_pow,← Real.exp_nat_mul]; congr 2; push_cast; ring
 rw [norm_div,norm_pow,div_eq_mul_inv,← inv_pow]
 calc ‖q87 k s‖*‖s.Gammaℝ‖⁻¹^k
    ≤ (M*Real.exp (1/4 - t^2))*((max 1 C0)^2*Real.exp (Real.pi*t)):=mul_le_mul hres_le hgam_inv (by positivity) (by positivity)
   _ = M*(max 1 C0)^2*Real.exp (1/4 - t^2+Real.pi*t):=by rw [Real.exp_add]; ring
   _ ≤ M*(max 1 C0)^2*Real.exp (1+(-t^2/2)):=by
       refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
       have hpi4: Real.pi≤ 4:=Real.pi_lt_four.le
       nlinarith [pi_pos]
   _ = C*Real.exp (-t^2/2):=by rw [Real.exp_add]; dsimp [C]; ring
lemma q90 (k:ℕ) (hk: k=1∨k=2) {σ t: ℝ}
   (hσ: σ∈Set.Icc (3/8:ℝ) (1/2)) (ht: 20≤ t) :
   let s:ℂ:=(σ:ℂ)+(t:ℂ)*I
   q81 k s=∑' n:ℕ,(q84 k n/(n:ℂ)^s)*q83 k n s:=by
 dsimp only
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨C1,hC1,hgam_s⟩:=q37 k hk2
 obtain ⟨C2,hC2,hgam_l⟩:=q38 k hk2
 let K:ℝ:=max (C1*t^(k:ℝ)) C2
 have hgam_all: ∀ v:ℝ,
     ‖q30 k s ((2:ℂ)+(v:ℂ)*I) *
       exp (((2:ℂ)+(v:ℂ)*I)^2) /
       ((2:ℂ)+(v:ℂ)*I)‖ ≤
     K*Real.exp 4*Real.exp (20*|v| - v^2):=by
   intro v
   have hden: 1≤ ‖(2:ℂ)+(v:ℂ)*I‖:=by
     have: (2:ℝ)=((2:ℂ)+(v:ℂ)*I).re:=by simp
     calc (1:ℝ)≤ 2:=by norm_num
       _ ≤ ‖(2:ℂ)+(v:ℂ)*I‖:=by rw [this]; exact Complex.re_le_norm _
   have hgam: ‖q30 k s ((2:ℂ)+(v:ℂ)*I)‖≤ K*Real.exp (20*|v|):=by
     by_cases hv: |v|≤ t/4
     · have h:=hgam_s σ hσ 2 (by norm_num) t ht v hv
       have hexp_k: (k:ℝ)*2/2=(k:ℝ):=by ring
       rw [hexp_k] at h
       exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
     · push Not at hv
       have h:=hgam_l σ hσ 2 (by norm_num) t ht v hv.le
       exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
   rw [norm_div,norm_mul,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,q78 2 v]
   calc ‖q30 k s ((2:ℂ)+(v:ℂ)*I)‖*Real.exp (2^2 - v^2) /
         ‖(2:ℂ)+(v:ℂ)*I‖
      ≤ ‖q30 k s ((2:ℂ)+(v:ℂ)*I)‖*Real.exp (2^2 - v^2):=div_le_self (by positivity) hden
     _ ≤ (K*Real.exp (20*|v|))*Real.exp (2^2 - v^2):=mul_le_mul_of_nonneg_right hgam (exp_pos _).le
     _ = K*Real.exp 4*Real.exp (20*|v| - v^2):=by rw [mul_assoc K,← Real.exp_add,mul_assoc K,← Real.exp_add]; congr 2; ring
 have hzeta_tsum: ∀ v:ℝ,
     riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k =
       ∑' n:ℕ,(q84 k n/(n:ℂ)^s)*(n:ℂ)^(-((2:ℂ)+(v:ℂ)*I)):=by
   intro v
   set z:ℂ:=s+(2:ℂ)+(v:ℂ)*I
   have hz_re: 1 < z.re:=by simp [z,s]; linarith [hσ.1]
   have hbase: riemannZeta z^k=∑' n:ℕ,q84 k n/(n:ℂ)^z:=by
     rcases hk with rfl | rfl
     · rw [pow_one,zeta_eq_tsum_one_div_nat_cpow hz_re]
       congr 1; ext n
       by_cases hn: n=0
       · subst hn
         have hz0: z≠0:=by intro h; rw [h,Complex.zero_re] at hz_re; linarith
         simp [q84,Complex.zero_cpow hz0]
       · simp [q84,hn]
     · rw [q65 hz_re]
       simp [q84]
   rw [hbase]
   congr 1; ext n
   by_cases hn: n=0
   · subst hn; simp [q85]
   · have hn_pos: (0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn
     have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
     have hcpow: (n:ℂ)^z=(n:ℂ)^s*(n:ℂ)^((2:ℂ)+(v:ℂ)*I):=by
       rw [← cpow_add _ _ hn0]
       dsimp [z]
       rw [add_assoc]
     rw [hcpow,cpow_neg]
     field_simp [cpow_ne_zero_iff.mpr (Or.inl hn0)]
 let G:ℂ->ℂ:=fun u=>q30 k s u*exp (u^2)/u
 have hG_cont: Continuous (fun v:ℝ=>G ((2:ℂ)+(v:ℂ)*I)):=by
   rw [continuous_iff_continuousAt]
   intro v
   have hne_u: (2:ℂ)+(v:ℂ)*I≠0:=by intro h0; have:=congr_arg Complex.re h0; simp at this
   have hgam_c: ContinuousAt (fun w:ℝ=>q30 k s ((2:ℂ)+(w:ℂ)*I)) v:=by
     unfold q30
     have hsu: ContinuousAt (fun w:ℝ=>(s+((2:ℂ)+(w:ℂ)*I)).Gammaℝ) v:=by
       have hre: ∀ w:ℝ,0 < ((s+((2:ℂ)+(w:ℂ)*I))/2).re:=by intro w; simp [s]; linarith [hσ.1]
       have h1: ContinuousAt (fun w:ℝ=>Gamma ((s+((2:ℂ)+(w:ℂ)*I))/2)) v:=by
         have hd:=differentiableAt_Gamma ((s+((2:ℂ)+(v:ℂ)*I))/2) (fun m hm=>by
           have:=congr_arg Complex.re hm; simp [s] at this; linarith [hσ.1,cast_nonneg (α:=ℝ) m])
         have harg: ContinuousAt (fun w:ℝ=>(s+((2:ℂ)+(w:ℂ)*I))/2) v :=
           (continuousAt_const.add (continuousAt_const.add
             (continuous_ofReal.continuousAt.mul continuousAt_const))).div_const 2
         exact ContinuousAt.comp (f:=fun w:ℝ=>(s+((2:ℂ)+(w:ℂ)*I))/2)
           hd.continuousAt harg
       have h2: ContinuousAt (fun w:ℝ=>(Real.pi:ℂ)^(-(s+((2:ℂ)+(w:ℂ)*I))/2)) v:=by
         have hpi: (Real.pi:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl pi_pos)
         have harg: ContinuousAt (fun w:ℝ=>-(s+((2:ℂ)+(w:ℂ)*I))/2) v :=
           ((continuousAt_const.add (continuousAt_const.add
             (continuous_ofReal.continuousAt.mul continuousAt_const))).neg).div_const 2
         exact ContinuousAt.cpow continuousAt_const harg hpi
       have hGR: ContinuousAt (fun w:ℝ=>(s+((2:ℂ)+(w:ℂ)*I)).Gammaℝ) v:=by
         have heq: (fun w:ℝ=>(s+((2:ℂ)+(w:ℂ)*I)).Gammaℝ) =
             fun w:ℝ=>(Real.pi:ℂ)^(-(s+((2:ℂ)+(w:ℂ)*I))/2)*Gamma ((s+((2:ℂ)+(w:ℂ)*I))/2):=by
           ext w; exact Gammaℝ_def _
         rw [heq]
         exact h2.mul h1
       exact hGR
     exact (hsu.div_const s.Gammaℝ).pow k
   have hexp_c: ContinuousAt (fun w:ℝ=>exp (((2:ℂ)+(w:ℂ)*I)^2)) v:=by fun_prop
   exact (hgam_c.mul hexp_c).div (by fun_prop) hne_u
 let f:ℕ->ℝ->ℂ:=fun n v =>
   (q84 k n/(n:ℂ)^s)*(n:ℂ)^(-((2:ℂ)+(v:ℂ)*I))*G ((2:ℂ)+(v:ℂ)*I)
 have hf_meas: ∀ n:ℕ,AEStronglyMeasurable (f n) volume:=by
   intro n
   by_cases hn: n=0
   · subst hn; simp [f,q85]; exact aestronglyMeasurable_const
   · have hcont_n: Continuous (fun v:ℝ=>(n:ℂ)^(-((2:ℂ)+(v:ℂ)*I))):=by
       have hslit: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast Nat.pos_of_ne_zero hn))
       rw [continuous_iff_continuousAt]
       intro v
       exact ContinuousAt.cpow continuousAt_const (by fun_prop) hslit
     exact ((continuous_const.mul hcont_n).mul hG_cont).aestronglyMeasurable
 have hsum_coeff: Summable (fun n:ℕ=>‖q84 k n‖ / (n:ℝ)^(σ+2)):=by
   have h1: Summable (fun n:ℕ=>2*((n:ℝ)^(15/8:ℝ))⁻¹):=(Real.summable_nat_rpow_inv.mpr (by norm_num: (1:ℝ) < 15/8)).mul_left 2
   refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_) h1
   by_cases hn: n=0
   · subst hn; simp [q85]
   · have hn1: (1:ℝ)≤ n:=by exact_mod_cast Nat.pos_of_ne_zero hn
     have hn_pos: (0:ℝ) < n:=by linarith
     have hc_le: ‖q84 k n‖≤ 2*(n:ℝ)^(1/2:ℝ):=by
       rcases hk with rfl | rfl
       · simp only [q84,↓reduceIte,hn,norm_one]
         have: (1:ℝ)≤ (n:ℝ)^(1/2:ℝ):=one_le_rpow hn1 (by norm_num)
         linarith
       · simp only [q84,show (2:ℕ)≠1 by decide,↓reduceIte,Complex.norm_natCast]
         rw [← Real.sqrt_eq_rpow]
         exact q62 n
     have hpow_le: (n:ℝ)^(1/2:ℝ)/(n:ℝ)^(σ+2)≤ ((n:ℝ)^(15/8:ℝ))⁻¹:=by
       rw [← Real.rpow_sub hn_pos,← rpow_neg hn_pos.le]
       exact rpow_le_rpow_of_exponent_le hn1 (by linarith [hσ.1])
     calc ‖q84 k n‖ / (n:ℝ)^(σ+2)
        ≤ (2*(n:ℝ)^(1/2:ℝ))/(n:ℝ)^(σ+2):=by gcongr
       _ = 2*((n:ℝ)^(1/2:ℝ)/(n:ℝ)^(σ+2)):=by ring
       _ ≤ 2*((n:ℝ)^(15/8:ℝ))⁻¹:=by gcongr
 have hI_int: Integrable (fun v:ℝ=>K*Real.exp 4*Real.exp (20*|v| - v^2)):=(q79 20).const_mul _
 have htsum_ne_top: (∑' n:ℕ,∫⁻ v:ℝ,‖f n v‖ₑ)≠⊤:=by
   have hle_n: ∀ n:ℕ,∫⁻ v:ℝ,‖f n v‖ₑ ≤
       ENNReal.ofReal ((‖q84 k n‖ / (n:ℝ)^(σ+2))*∫ v:ℝ,K*Real.exp 4*Real.exp (20*|v| - v^2)):=by
     intro n
     by_cases hn: n=0
     · subst hn; simp [f,q85]
     · have hn_pos: (0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn
       have hpt: ∀ v:ℝ,‖f n v‖≤ (‖q84 k n‖ / (n:ℝ)^(σ+2)) *
           (K*Real.exp 4*Real.exp (20*|v| - v^2)):=by
         intro v
         dsimp [f]
         rw [norm_mul,norm_mul,norm_div,
           show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,
           norm_cpow_eq_rpow_re_of_pos hn_pos,
           norm_cpow_eq_rpow_re_of_pos hn_pos]
         have hre1: s.re=σ:=by simp [s]
         have hre2: (-((2:ℂ)+(v:ℂ)*I)).re=-2:=by simp
         rw [hre1,hre2,rpow_neg hn_pos.le]
         have hcomb: ‖q84 k n‖ / (n:ℝ)^σ*((n:ℝ)^(2:ℝ))⁻¹ =
             ‖q84 k n‖ / (n:ℝ)^(σ+2):=by
           rw [rpow_add hn_pos]; ring
         rw [hcomb]
         exact mul_le_mul_of_nonneg_left (hgam_all v) (by positivity)
       have hlint_eq:=ofReal_integral_eq_lintegral_ofReal
         (hI_int.const_mul (‖q84 k n‖ / (n:ℝ)^(σ+2)))
         (Eventually.of_forall fun v=>by positivity)
       rw [integral_const_mul] at hlint_eq
       rw [hlint_eq]
       refine lintegral_mono fun v=>?_
       rw [← ofReal_norm]
       exact ENNReal.ofReal_le_ofReal (hpt v)
   have hsum_le: (∑' n:ℕ,∫⁻ v:ℝ,‖f n v‖ₑ) ≤
       ENNReal.ofReal ((∑' n:ℕ,‖q84 k n‖ / (n:ℝ)^(σ+2))*∫ v:ℝ,K*Real.exp 4*Real.exp (20*|v| - v^2)):=by
     have hI_nn: 0≤ ∫ v:ℝ,K*Real.exp 4*Real.exp (20*|v| - v^2):=integral_nonneg fun v=>by positivity
     calc ∑' n:ℕ,∫⁻ v:ℝ,‖f n v‖ₑ
        ≤ ∑' n:ℕ,ENNReal.ofReal ((‖q84 k n‖ / (n:ℝ)^(σ+2))*∫ v:ℝ,K*Real.exp 4*Real.exp (20*|v| - v^2)):=ENNReal.tsum_le_tsum hle_n
       _ = ENNReal.ofReal (∑' n:ℕ,(‖q84 k n‖ / (n:ℝ)^(σ+2)) *
             ∫ v:ℝ,K*Real.exp 4*Real.exp (20*|v| - v^2)) :=
           (ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) (hsum_coeff.mul_right _)).symm
       _ = ENNReal.ofReal ((∑' n:ℕ,‖q84 k n‖ / (n:ℝ)^(σ+2))*∫ v:ℝ,K*Real.exp 4*Real.exp (20*|v| - v^2)):=by rw [tsum_mul_right]
   exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
 unfold q81 q83 q82
 have hint_eq: ∫ v:ℝ,riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k *
       q30 k s ((2:ℂ)+(v:ℂ)*I) *
       exp (((2:ℂ)+(v:ℂ)*I)^2) /
       ((2:ℂ)+(v:ℂ)*I) =
     ∫ v:ℝ,∑' n:ℕ,f n v:=by
   refine integral_congr_ae (Eventually.of_forall fun v=>?_)
   dsimp only
   rw [hzeta_tsum v,mul_assoc,mul_div_assoc,← tsum_mul_right]
 rw [hint_eq,integral_tsum hf_meas htsum_ne_top,← tsum_mul_left]
 congr 1; ext n
 dsimp [f,G]
 have hfactor: ∫ v:ℝ,(q84 k n/(n:ℂ)^s)*(n:ℂ)^(-((2:ℂ)+(v:ℂ)*I)) *
     (q30 k s ((2:ℂ)+(v:ℂ)*I)*exp (((2:ℂ)+(v:ℂ)*I)^2)/((2:ℂ)+(v:ℂ)*I)) =
     (q84 k n/(n:ℂ)^s)*∫ v:ℝ,(n:ℂ)^(-((2:ℂ)+(v:ℂ)*I)) *
       q30 k s ((2:ℂ)+(v:ℂ)*I) *
       exp (((2:ℂ)+(v:ℂ)*I)^2)/((2:ℂ)+(v:ℂ)*I):=by
   rw [← integral_const_mul]
   congr 1; ext v; ring
 rw [hfactor]; ring
lemma q91 (k n:ℕ) (hk: k≤ 2) (hn: 1≤ n) {σ t: ℝ}
   (hσ: σ∈Set.Icc (3/8:ℝ) (1/2)) (ht: 20≤ t) :
   let s:ℂ:=(σ:ℂ)+(t:ℂ)*I
   q83 k n s=q82 k n 4 s ∧
   q83 k n s=1+q82 k n (-1/4) s:=by
 dsimp only
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
 have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
 have hslit_n: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hn_pos)
 let N:ℂ->ℂ:=fun u=>(n:ℂ)^(-u)*q30 k s u*exp (u^2)
 let F:ℂ->ℂ:=fun u=>N u/u
 have hN_diff: DifferentiableOn ℂ N {u: ℂ | (-1/4:ℝ)≤ u.re∧u.re≤ 4}:=by
   intro u hu
   have hsu_re: 0 < ((s+u)/2).re:=by simp [s]; linarith [hσ.1,hu.1]
   have h1: DifferentiableAt ℂ (fun w:ℂ=>(n:ℂ)^(-w)) u:=(differentiableAt_const _).cpow (differentiableAt_id.neg) hslit_n
   have h2: DifferentiableAt ℂ (fun w:ℂ=>q30 k s w) u:=by
     unfold q30
     have hgam: DifferentiableAt ℂ (fun w:ℂ=>Gamma ((s+w)/2)) u :=
       (differentiableAt_Gamma ((s+u)/2) fun m hm=>by
         have:=congr_arg Complex.re hm; simp at this
         simp only [div_ofNat_re,add_re] at hsu_re
         linarith [hsu_re,cast_nonneg (α:=ℝ) m]).comp u
         (((differentiableAt_const s).add differentiableAt_id).div_const 2)
     have hpi: DifferentiableAt ℂ (fun w:ℂ=>(Real.pi:ℂ)^(-(s+w)/2)) u :=
       (differentiableAt_const _).cpow
         ((((differentiableAt_const s).add differentiableAt_id).neg).div_const 2)
         (mem_slitPlane_iff.mpr (Or.inl pi_pos))
     have hGR: DifferentiableAt ℂ (fun w:ℂ=>(s+w).Gammaℝ) u:=by
       have heq: (fun w:ℂ=>(s+w).Gammaℝ) =
           fun w:ℂ=>(Real.pi:ℂ)^(-(s+w)/2)*Gamma ((s+w)/2):=by
         ext w; exact Gammaℝ_def _
       rw [heq]
       exact hpi.mul hgam
     exact (hGR.div_const s.Gammaℝ).pow k
   have h3: DifferentiableAt ℂ (fun w:ℂ=>exp (w^2)) u:=by fun_prop
   exact ((h1.mul h2).mul h3).differentiableWithinAt
 obtain ⟨C1,hC1,hgam_s⟩:=q37 k hk
 obtain ⟨C2,hC2,hgam_l⟩:=q38 k hk
 let K:ℝ:=max (C1*t^(4:ℝ)) C2*(n:ℝ)^(1/4:ℝ)*Real.exp 16
 have hN_bound: ∀ c∈Set.Icc (-1/4:ℝ) 4,∀ v:ℝ,
     ‖N ((c:ℂ)+(v:ℂ)*I)‖≤ K*Real.exp (20*|v| - v^2):=by
   intro c hc v
   have hnc: ‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I))‖≤ (n:ℝ)^(1/4:ℝ):=by
     rw [show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]
     have hre: (-((c:ℂ)+(v:ℂ)*I)).re=-c:=by simp
     rw [hre]
     exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [hc.1])
   have hgam: ‖q30 k s ((c:ℂ)+(v:ℂ)*I)‖ ≤
       max (C1*t^(4:ℝ)) C2*Real.exp (20*|v|):=by
     by_cases hv: |v|≤ t/4
     · have h:=hgam_s σ hσ c hc t ht v hv
       have ht_le: t^((k:ℝ)*c/2)≤ t^(4:ℝ):=by
         apply rpow_le_rpow_of_exponent_le (by linarith)
         have hk_le: (k:ℝ)≤ 2:=by exact_mod_cast hk
         nlinarith [hc.2,cast_nonneg (α:=ℝ) k]
       exact h.trans (mul_le_mul_of_nonneg_right
         ((mul_le_mul_of_nonneg_left ht_le hC1.le).trans (le_max_left _ _)) (exp_pos _).le)
     · push Not at hv
       have h:=hgam_l σ hσ c hc t ht v hv.le
       exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
   have hexp: ‖exp (((c:ℂ)+(v:ℂ)*I)^2)‖≤ Real.exp 16*Real.exp (-v^2):=by
     rw [q78 c v,← Real.exp_add]
     apply exp_le_exp.mpr
     have: c^2≤ 16:=by nlinarith [hc.1,hc.2]
     linarith
   dsimp [N]
   rw [norm_mul,norm_mul]
   calc ‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I))‖ *
         ‖q30 k s ((c:ℂ)+(v:ℂ)*I)‖ *
         ‖exp (((c:ℂ)+(v:ℂ)*I)^2)‖
      ≤ (n:ℝ)^(1/4:ℝ)*(max (C1*t^(4:ℝ)) C2*Real.exp (20*|v|)) *
         (Real.exp 16*Real.exp (-v^2)):=by
         gcongr
     _ = K*Real.exp (20*|v| - v^2):=by
         dsimp [K]
         have: Real.exp (20*|v|)*Real.exp (-v^2)=Real.exp (20*|v| - v^2):=by rw [← Real.exp_add]; ring_nf
         linear_combination max (C1*t^(4:ℝ)) C2*(n:ℝ)^(1/4:ℝ)*Real.exp 16*this
 have hInt_c: ∀ c∈Set.Icc (-1/4:ℝ) 4,c≠0 ->
     Integrable (fun v:ℝ=>F ((c:ℂ)+(v:ℂ)*I)):=by
   intro c hc hc0
   have hcont: Continuous (fun v:ℝ=>F ((c:ℂ)+(v:ℂ)*I)):=by
     have hN_c: Continuous (fun v:ℝ=>N ((c:ℂ)+(v:ℂ)*I)):=hN_diff.continuousOn.comp_continuous (by fun_prop) fun v=>by simp [hc.1,hc.2]
     exact hN_c.div (by fun_prop) fun v=>by intro h0; have:=congr_arg Complex.re h0; simp at this; exact hc0 this
   refine Integrable.mono' ((q79 20).const_mul (K / |c|))
     hcont.aestronglyMeasurable (Eventually.of_forall fun v=>?_)
   dsimp [F]
   rw [norm_div]
   have hden: |c|≤ ‖(c:ℂ)+(v:ℂ)*I‖:=by
     have: |c|=|((c:ℂ)+(v:ℂ)*I).re|:=by simp
     rw [this]; exact abs_re_le_norm _
   calc ‖N ((c:ℂ)+(v:ℂ)*I)‖ / ‖(c:ℂ)+(v:ℂ)*I‖
      ≤ (K*Real.exp (20*|v| - v^2)) / |c|:=div_le_div₀ (by positivity) (hN_bound c hc v) (abs_pos.mpr hc0) hden
     _ = K / |c| *Real.exp (20*|v| - v^2):=by ring
 have hHoriz: ∀ a b:ℝ,(-1/4:ℝ)≤ a->a < b->b≤ 4 ->
     ∀ σ_sign:ℝ,(σ_sign=1∨σ_sign=-1) ->
     Tendsto (fun R:ℝ=>∫ x in a..b,F ((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I)) atTop (𝓝 0):=by
   intro a b ha hab hb σ_sign hsig
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have hdom: Tendsto (fun R:ℝ=>|b - a| *(K*Real.exp (20*R - R^2))) atTop (𝓝 0):=by
     have hexp0: Tendsto (fun R:ℝ=>Real.exp (20*R - R^2)) atTop (𝓝 0):=by
       refine Real.tendsto_exp_atBot.comp ?_
       rw [tendsto_atTop_atBot]
       intro B
       refine ⟨max 21 (|B|+21),fun R hR=>?_⟩
       have h1: 21≤ R:=(le_max_left _ _).trans hR
       have h2: |B|+21≤ R:=(le_max_right _ _).trans hR
       nlinarith [le_abs_self B,neg_le_abs B]
     simpa using (hexp0.const_mul K).const_mul |b - a|
   refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hdom
   filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with R hR
   have habs: |σ_sign*R|=R:=by
     rcases hsig with rfl | rfl
     · simp [abs_of_pos (by linarith: 0 < R)]
     · simp [abs_of_pos (by linarith: 0 < R)]
   have hle:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
     (f:=fun x:ℝ=>F ((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I))
     (C:=K*Real.exp (20*R - R^2))
     (fun x hx=>by
       rw [Set.uIoc_of_le hab.le] at hx
       have hden: 1≤ ‖(x:ℂ)+((σ_sign*R:ℝ):ℂ)*I‖:=by
         have him: |((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I).im|=R:=by simp [habs]
         calc (1:ℝ)≤ R:=hR
           _ = |((x:ℂ)+((σ_sign*R:ℝ):ℂ)*I).im|:=him.symm
           _ ≤ ‖(x:ℂ)+((σ_sign*R:ℝ):ℂ)*I‖:=abs_im_le_norm _
       dsimp [F]
       rw [norm_div]
       have h1:=hN_bound x ⟨ha.trans hx.1.le,hx.2.trans hb⟩ (σ_sign*R)
       have hsq: (σ_sign*R)^2=R^2:=by rcases hsig with rfl | rfl <;> ring
       rw [habs,hsq] at h1
       exact (div_le_self (norm_nonneg _) hden).trans h1)
   simpa [mul_comm] using hle
 constructor
 ·
   have hF_diff: DifferentiableOn ℂ F {u: ℂ | (2:ℝ)≤ u.re∧u.re≤ 4}:=by
     intro u hu
     have hne: u≠0:=by intro h0; subst h0; simp at hu; norm_num at hu
     exact (hN_diff u ⟨by linarith [hu.1],hu.2⟩).mono (fun w hw=>⟨by linarith [hw.1],hw.2⟩) |>.div
       differentiableWithinAt_id hne
   have hres:=q77 (by norm_num: (2:ℝ) < 4) F F ∅ ∅ hF_diff
     (by simp) (by simp) (fun _ _ _ _ _=>by simp)
     (hInt_c 2 (by norm_num) (by norm_num)) (hInt_c 4 (by norm_num) (by norm_num))
     (by simpa using hHoriz 2 4 (by norm_num) (by norm_num) le_rfl 1 (Or.inl rfl))
     (by simpa using hHoriz 2 4 (by norm_num) (by norm_num) le_rfl (-1) (Or.inr rfl))
   simp only [Finset.sum_empty,sub_eq_zero] at hres
   exact hres.symm
 ·
   have hN0: N 0=1:=by
     have hgam_ne: s.Gammaℝ≠0:=by
       rw [Gammaℝ_def]
       refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]; linarith [hσ.1]))
       rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
       exact exp_ne_zero _
     simp [N,q30,div_self hgam_ne]
   have hdslope_diff: DifferentiableOn ℂ (dslope N 0) {u: ℂ | (-1/4:ℝ)≤ u.re∧u.re≤ 2}:=by
     have hopen: {u: ℂ | (-1/4:ℝ) < u.re∧u.re < 4}∈nhds (0:ℂ):=by
       have ho: IsOpen {u: ℂ | (-1/4:ℝ) < u.re∧u.re < 4} :=
         (isOpen_lt continuous_const continuous_re).inter
           (isOpen_lt continuous_re continuous_const)
       exact ho.mem_nhds (by simp; norm_num)
     have h1: DifferentiableOn ℂ (dslope N 0) {u: ℂ | (-1/4:ℝ) < u.re∧u.re < 4}:=(Complex.differentiableOn_dslope hopen).mpr (hN_diff.mono fun w hw=>⟨hw.1.le,hw.2.le⟩)
     intro u hu
     by_cases hu0: u=0
     · subst hu0
       exact ((h1 0 (by simp; norm_num)).differentiableAt hopen).differentiableWithinAt
     · have hloc: ∀ᶠ w in nhds u,dslope N 0 w=(N w - N 0)/w:=by
         filter_upwards [isOpen_ne.mem_nhds hu0] with w hw
         rw [dslope_of_ne _ hw,slope_def_field,sub_zero]
       have hdN: DifferentiableWithinAt ℂ N {u: ℂ | (-1/4:ℝ)≤ u.re∧u.re≤ 2} u:=(hN_diff u ⟨hu.1,by linarith [hu.2]⟩).mono fun w hw=>⟨hw.1,by linarith [hw.2]⟩
       have hdq: DifferentiableWithinAt ℂ (fun w=>(N w - N 0)/w) {u: ℂ | (-1/4:ℝ)≤ u.re∧u.re≤ 2} u:=(hdN.sub (differentiableWithinAt_const _)).div differentiableWithinAt_id hu0
       exact hdq.congr_of_eventuallyEq (nhdsWithin_le_nhds hloc) (by rw [dslope_of_ne _ hu0,slope_def_field,sub_zero])
   have hF_split: ∀ u:ℂ,(-1/4:ℝ)≤ u.re->u.re≤ 2 ->
       (∀ x∈({((0:ℂ),(1:ℂ))}: Finset (ℂ × ℂ)),u≠x.1) ->
       (∀ x∈(∅: Finset (ℂ × ℂ)),u≠x.1) ->
       F u=dslope N 0 u+(∑ x∈({((0:ℂ),(1:ℂ))}: Finset (ℂ × ℂ)),x.2*(u - x.1)⁻¹)+(∑ x∈(∅: Finset (ℂ × ℂ)),x.2*((u - x.1)⁻¹)^2):=by
     intro u _ _ hne _
     have hu0: u≠0:=hne ((0:ℂ),1) (by simp)
     simp only [Finset.sum_singleton,Finset.sum_empty,add_zero,one_mul,sub_zero]
     have h:=sub_smul_dslope N 0 u
     rw [sub_zero,smul_eq_mul,hN0] at h
     calc F u=N u/u:=rfl
       _ = (u*dslope N 0 u+1)/u:=by congr 1; linear_combination -h
       _ = dslope N 0 u+u⁻¹:=by field_simp [hu0]
   have hres:=q77 (by norm_num: (-1/4:ℝ) < 2) F (dslope N 0)
     {((0:ℂ),(1:ℂ))} ∅ hdslope_diff (by simp; norm_num) (by simp) hF_split
     (hInt_c (-1/4) (by norm_num) (by norm_num)) (hInt_c 2 (by norm_num) (by norm_num))
     (by simpa using hHoriz (-1/4) 2 le_rfl (by norm_num) (by norm_num) 1 (Or.inl rfl))
     (by simpa using hHoriz (-1/4) 2 le_rfl (by norm_num) (by norm_num) (-1) (Or.inr rfl))
   simp only [Finset.sum_singleton] at hres
   have hres': q83 k n s - q82 k n (-1/4) s=1:=hres
   linear_combination hres'
lemma q92 :
   Integrable (fun v:ℝ=>(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by
 have hb: Integrable (fun v:ℝ=>Real.exp (-(1/8:ℝ)*v^2)):=integrable_exp_neg_mul_sq (by norm_num)
 refine Integrable.mono' (hb.const_mul 16)
   (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v=>?_)
 rw [norm_of_nonneg (by positivity)]
 have hpoly: 1+|v|^2≤ 16*Real.exp ((1/8:ℝ)*v^2):=by
   have h1: 1+(1/8:ℝ)*v^2≤ Real.exp ((1/8:ℝ)*v^2):=by linarith [Real.add_one_le_exp ((1/8:ℝ)*v^2)]
   rw [sq_abs]
   nlinarith [sq_nonneg v]
 calc (1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)
    ≤ (16*Real.exp ((1/8:ℝ)*v^2))*Real.exp (-(1/4:ℝ)*v^2):=mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
   _ = 16*Real.exp (-(1/8:ℝ)*v^2):=by rw [mul_assoc,← Real.exp_add]; congr 2; ring
lemma q93 {k: ℕ} (hk: k≤ 2) {c τ v: ℝ}
   (hc: c=-1/4∨c=4) (hτ: 160≤ τ) (hv: τ / 4≤ |v|) :
   Real.exp (20*|v| - v^2) ≤
     64*τ^((k:ℝ)*c/2) / τ*Real.exp (-(1/4:ℝ)*v^2):=by
 have hquad: 20*|v| - v^2≤ -(τ^2/64)+(-(1/4:ℝ)*v^2):=by
   have hv40: 40≤ |v|:=by linarith
   have hsq: v^2=|v|^2:=(sq_abs v).symm
   rw [hsq]
   have h1: τ^2/64≤ |v|^2/4:=by nlinarith
   nlinarith
 have hdecay: Real.exp (-(τ^2/64))≤ 64 / τ^2:=by
   rw [Real.exp_neg,le_div_iff₀ (by positivity)]
   have h1: τ^2/64≤ Real.exp (τ^2/64):=by linarith [Real.add_one_le_exp (τ^2/64)]
   calc (Real.exp (τ^2/64))⁻¹*τ^2=τ^2/Real.exp (τ^2/64):=by ring
     _ ≤ 64:=by rw [div_le_iff₀ (exp_pos _)]; linarith
 have hpow_ge: τ⁻¹≤ τ^((k:ℝ)*c/2):=by
   rw [← Real.rpow_neg_one]
   apply rpow_le_rpow_of_exponent_le (by linarith)
   have hk2: (k:ℝ)≤ 2:=by exact_mod_cast hk
   have hk0: (0:ℝ)≤ (k:ℝ):=cast_nonneg k
   rcases hc with rfl | rfl <;> nlinarith
 have h64: 64 / τ^2≤ 64*τ^((k:ℝ)*c/2) / τ:=by
   have h1: 64 / τ^2=64*τ⁻¹ / τ:=by field_simp [show τ≠0 by linarith]
   rw [h1]; gcongr
 calc Real.exp (20*|v| - v^2)
    ≤ Real.exp (-(τ^2/64)+(-(1/4:ℝ)*v^2)):=exp_le_exp.mpr hquad
   _ = Real.exp (-(τ^2/64))*Real.exp (-(1/4:ℝ)*v^2):=Real.exp_add _ _
   _ ≤ (64*τ^((k:ℝ)*c/2) / τ)*Real.exp (-(1/4:ℝ)*v^2):=mul_le_mul_of_nonneg_right (hdecay.trans h64) (exp_pos _).le
lemma q94 {k n: ℕ} (hn: 1≤ n) {σ c τ: ℝ}
   (hσ: σ∈Set.Icc (3/8:ℝ) (1/2)) (hc: c=-1/4∨c=4) :
   Continuous (fun v: ℝ =>
     (n:ℂ)^(-((c:ℂ)+(v:ℂ)*I)) *
       q30 k ((σ:ℂ)+(τ:ℂ)*I) ((c:ℂ)+(v:ℂ)*I) *
       exp (((c:ℂ)+(v:ℂ)*I)^2) /
       ((c:ℂ)+(v:ℂ)*I)):=by
 have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
 have hc_mem: c∈Set.Icc (-1/4:ℝ) 4:=by rcases hc with rfl | rfl <;> norm_num
 rw [continuous_iff_continuousAt]
 intro v
 have hne_u: (c:ℂ)+(v:ℂ)*I≠0:=by intro h0; have:=congr_arg Complex.re h0; simp at this; rcases hc with rfl | rfl <;> norm_num at this
 have hslit_n: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hn_pos)
 have h1: ContinuousAt (fun w:ℝ=>(n:ℂ)^(-((c:ℂ)+(w:ℂ)*I))) v:=ContinuousAt.cpow continuousAt_const (by fun_prop) hslit_n
 have h2: ContinuousAt (fun w: ℝ =>
     q30 k ((σ:ℂ)+(τ:ℂ)*I) ((c:ℂ)+(w:ℂ)*I)) v:=by
   unfold q30
   have harg1: ContinuousAt (fun w:ℝ=>(((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2) v :=
     (continuousAt_const.add (continuousAt_const.add
       (continuous_ofReal.continuousAt.mul continuousAt_const))).div_const 2
   have hgam: ContinuousAt (fun w: ℝ =>
       Gamma ((((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2)) v:=by
     have hd:=differentiableAt_Gamma
       ((((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(v:ℂ)*I))/2)
       (fun m hm=>by
         have:=congr_arg Complex.re hm; simp at this
         linarith [hσ.1,hc_mem.1,cast_nonneg (α:=ℝ) m])
     exact ContinuousAt.comp (f:=fun w:ℝ=>(((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2) hd.continuousAt harg1
   have harg2: ContinuousAt (fun w:ℝ=>-(((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2) v :=
     ((continuousAt_const.add (continuousAt_const.add
       (continuous_ofReal.continuousAt.mul continuousAt_const))).neg).div_const 2
   have hpi: ContinuousAt (fun w: ℝ =>
       (Real.pi:ℂ)^(-(((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2)) v :=
     ContinuousAt.cpow continuousAt_const harg2 (mem_slitPlane_iff.mpr (Or.inl pi_pos))
   have hGR: ContinuousAt (fun w: ℝ =>
       (((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I)).Gammaℝ) v:=by
     have heq: (fun w:ℝ=>(((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I)).Gammaℝ) =
         fun w:ℝ=>(Real.pi:ℂ)^(-(((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2)*Gamma ((((σ:ℂ)+(τ:ℂ)*I)+((c:ℂ)+(w:ℂ)*I))/2):=by
       ext w; exact Gammaℝ_def _
     rw [heq]; exact hpi.mul hgam
   exact (hGR.div_const _).pow k
 exact ((h1.mul h2).mul (by fun_prop)).div (by fun_prop) hne_u
lemma q95 (k:ℕ) (hk: k≤ 2) (c:ℝ) (hc: c=-1/4∨c=4) :
   ∃ C:ℝ,0 < C∧∀ n:ℕ,1≤ n->∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ t:ℝ,160≤ t ->
     ‖q82 k n c ((σ:ℂ)+(t:ℂ)*I)‖≤ C*(t^((k:ℝ)/2)/(n:ℝ))^c:=by
 obtain ⟨C1,hC1,hgam_s⟩:=q37 k hk
 obtain ⟨C2,hC2,hgam_l⟩:=q38 k hk
 have hc_mem: c∈Set.Icc (-1/4:ℝ) 4:=by rcases hc with rfl | rfl <;> norm_num
 have hc_abs: (1/4:ℝ)≤ |c|:=by rcases hc with rfl | rfl <;> norm_num
 have hc2: c^2≤ 16:=by rcases hc with rfl | rfl <;> norm_num
 have hI0: Integrable (fun v:ℝ=>Real.exp (20*|v| - v^2)):=q79 20
 have hIq: Integrable (fun v:ℝ=>Real.exp (-(1/4:ℝ)*v^2)):=integrable_exp_neg_mul_sq (by norm_num)
 let I_val:ℝ:=1+(∫ v:ℝ,Real.exp (20*|v| - v^2))+(∫ v:ℝ,Real.exp (-(1/4:ℝ)*v^2))
 have hI_pos: 0 < I_val:=by
   have h1: 0≤ ∫ v:ℝ,Real.exp (20*|v| - v^2):=integral_nonneg fun _=>(exp_pos _).le
   have h2: 0≤ ∫ v:ℝ,Real.exp (-(1/4:ℝ)*v^2):=integral_nonneg fun _=>(exp_pos _).le
   dsimp [I_val]; linarith
 refine ⟨4*Real.exp 16*(C1+64*C2)*I_val,by positivity,fun n hn σ hσ t ht=>?_⟩
 have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
 have hscale: (t^((k:ℝ)/2)/(n:ℝ))^c=(n:ℝ)^(-c)*t^((k:ℝ)*c/2):=by
   rw [div_rpow (by positivity) hn_pos.le,← rpow_mul (by linarith),rpow_neg hn_pos.le,div_eq_mul_inv,mul_comm]
   congr 2; ring
 have h2pi_ge1: (1:ℝ)≤ ‖(2*(Real.pi:ℂ))‖:=by
   rw [norm_mul,norm_ofNat,norm_real,norm_of_nonneg pi_pos.le]
   linarith [pi_gt_three]
 have hpt: ∀ v:ℝ,
     ‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I)) *
       q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I) *
       exp (((c:ℂ)+(v:ℂ)*I)^2) /
       ((c:ℂ)+(v:ℂ)*I)‖ ≤
     4*Real.exp 16*(n:ℝ)^(-c)*t^((k:ℝ)*c/2)*(C1+64*C2)*(Real.exp (20*|v| - v^2)+Real.exp (-(1/4:ℝ)*v^2)):=by
   intro v
   have hden: (1/4:ℝ)≤ ‖(c:ℂ)+(v:ℂ)*I‖:=hc_abs.trans (by rw [show |c|=|((c:ℂ)+(v:ℂ)*I).re| by simp]; exact abs_re_le_norm _)
   have hnc: ‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I))‖=(n:ℝ)^(-c):=by rw [show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
   have hdiv4: ∀ x:ℝ,0≤ x->x / ‖(c:ℂ)+(v:ℂ)*I‖≤ 4*x:=fun x hx=>by rw [div_le_iff₀ (by linarith)]; nlinarith
   have hexp_sp: Real.exp (c^2 - v^2)≤ Real.exp 16*Real.exp (-v^2):=by rw [← Real.exp_add]; exact exp_le_exp.mpr (by linarith)
   rw [norm_div,norm_mul,norm_mul,hnc,q78 c v]
   have hgam_exp: ‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖ *
       Real.exp (-v^2) ≤
       t^((k:ℝ)*c/2)*(C1+64*C2)*(Real.exp (20*|v| - v^2)+Real.exp (-(1/4:ℝ)*v^2)):=by
     by_cases hv: |v|≤ t/4
     · have h1:=hgam_s σ hσ c hc_mem t (by linarith) v hv
       calc _ ≤ (C1*t^((k:ℝ)*c/2)*Real.exp (20*|v|))*Real.exp (-v^2):=by gcongr
         _ = t^((k:ℝ)*c/2)*(C1*Real.exp (20*|v| - v^2)):=by
             rw [show Real.exp (20*|v| - v^2)=Real.exp (20*|v|)*Real.exp (-v^2) by rw [← Real.exp_add]; ring_nf]; ring
         _ ≤ t^((k:ℝ)*c/2)*((C1+64*C2)*(Real.exp (20*|v| - v^2)+Real.exp (-(1/4:ℝ)*v^2))):=by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             have ea:=(exp_pos (20*|v| - v^2)).le
             have eb:=(exp_pos (-(1/4:ℝ)*v^2)).le
             nlinarith
         _ = _:=by ring
     · push Not at hv
       have h1:=hgam_l σ hσ c hc_mem t (by linarith) v hv.le
       have htail:=(q93 hk hc ht hv.le).trans
         (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith: (1:ℝ)≤ t)) (exp_pos _).le)
       calc _ ≤ (C2*Real.exp (20*|v|))*Real.exp (-v^2):=by gcongr
         _ = C2*Real.exp (20*|v| - v^2):=by
             rw [show Real.exp (20*|v| - v^2)=Real.exp (20*|v|)*Real.exp (-v^2) by rw [← Real.exp_add]; ring_nf]; ring
         _ ≤ C2*(64*t^((k:ℝ)*c/2)*Real.exp (-(1/4:ℝ)*v^2)):=by gcongr
         _ = t^((k:ℝ)*c/2)*(64*C2*Real.exp (-(1/4:ℝ)*v^2)):=by ring
         _ ≤ t^((k:ℝ)*c/2)*((C1+64*C2)*(Real.exp (20*|v| - v^2)+Real.exp (-(1/4:ℝ)*v^2))):=by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             have ea:=(exp_pos (20*|v| - v^2)).le
             have eb:=(exp_pos (-(1/4:ℝ)*v^2)).le
             nlinarith
         _ = _:=by ring
   calc _ ≤ 4*((n:ℝ)^(-c)*‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖ *
           Real.exp (c^2 - v^2)):=hdiv4 _ (by positivity)
     _ ≤ 4*((n:ℝ)^(-c)*‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖*(Real.exp 16*Real.exp (-v^2))):=by gcongr
     _ = 4*Real.exp 16*(n:ℝ)^(-c)*(‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖*Real.exp (-v^2)):=by ring
     _ ≤ 4*Real.exp 16*(n:ℝ)^(-c) *
           (t^((k:ℝ)*c/2)*(C1+64*C2)*(Real.exp (20*|v| - v^2)+Real.exp (-(1/4:ℝ)*v^2))):=by gcongr
     _ = _:=by ring
 unfold q82
 rw [norm_mul,norm_div,norm_one,hscale]
 have hinv_le1: (1:ℝ) / ‖2*(Real.pi:ℂ)‖≤ 1:=div_le_one_of_le₀ h2pi_ge1 (by positivity)
 calc 1 / ‖2*(Real.pi:ℂ)‖*‖∫ v:ℝ,_‖
    ≤ 1*∫ v:ℝ,‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I)) *
         q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I) *
         exp (((c:ℂ)+(v:ℂ)*I)^2) /
         ((c:ℂ)+(v:ℂ)*I)‖ :=
       mul_le_mul hinv_le1 (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
   _ ≤ ∫ v:ℝ,4*Real.exp 16*(n:ℝ)^(-c)*t^((k:ℝ)*c/2)*(C1+64*C2) *
         (Real.exp (20*|v| - v^2)+Real.exp (-(1/4:ℝ)*v^2)):=by
       rw [one_mul]
       exact integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
         ((hI0.add hIq).const_mul _) (Eventually.of_forall hpt)
   _ = 4*Real.exp 16*(n:ℝ)^(-c)*t^((k:ℝ)*c/2)*(C1+64*C2) *
         ((∫ v:ℝ,Real.exp (20*|v| - v^2))+(∫ v:ℝ,Real.exp (-(1/4:ℝ)*v^2))):=by
       rw [integral_const_mul,integral_add hI0 hIq]
   _ ≤ 4*Real.exp 16*(n:ℝ)^(-c)*t^((k:ℝ)*c/2)*(C1+64*C2)*I_val:=by
       apply mul_le_mul_of_nonneg_left _ (by positivity)
       dsimp [I_val]; linarith
   _ = _:=by ring
noncomputable def q96 (k n:ℕ) (σ c τ v:ℝ): ℂ :=
 let sτ:ℂ:=(σ:ℂ)+(τ:ℂ)*I
 let u:ℂ:=(c:ℂ)+(v:ℂ)*I
 (n:ℂ)^(-u) *
   (q30 k sτ u*((k:ℂ)*(I/2) *
     (u/2 / (sτ / 2) +
       ∑' m:ℕ,(u/2)*(1 - u/2) /
         ((sτ / 2+(m:ℂ))*(sτ / 2+(m:ℂ)+1)*(sτ / 2+u/2+(m:ℂ)))))) *
   exp (u^2)/u
lemma q97 (k:ℕ) (hk: k≤ 2) (c:ℝ) (hc: c=-1/4∨c=4) :
   ∃ K:ℝ,0 < K∧∀ n:ℕ,1≤ n->∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ τ:ℝ,160≤ τ->∀ v:ℝ,
     ‖q96 k n σ c τ v‖ ≤
       K*(n:ℝ)^(-c)*(τ^((k:ℝ)*c/2) / τ) *
         ((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by
 obtain ⟨C1,hC1,hgam_s⟩:=q37 k hk
 obtain ⟨C2,hC2,hgam_l⟩:=q38 k hk
 obtain ⟨Cd,hCd,hgam_d⟩:=q39 k hk
 have hc_mem: c∈Set.Icc (-1/4:ℝ) 4:=by rcases hc with rfl | rfl <;> norm_num
 have hc_abs: (1/4:ℝ)≤ |c|:=by rcases hc with rfl | rfl <;> norm_num
 have hc2: c^2≤ 16:=by rcases hc with rfl | rfl <;> norm_num
 refine ⟨4*Real.exp 16*Cd*(C1+64*C2),by positivity,fun n hn σ hσ τ hτ v=>?_⟩
 have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
 have hden_ge: (1/4:ℝ)≤ ‖(c:ℂ)+(v:ℂ)*I‖:=hc_abs.trans (by rw [show |c|=|((c:ℂ)+(v:ℂ)*I).re| by simp]; exact abs_re_le_norm _)
 have hnc_eq: ‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I))‖=(n:ℝ)^(-c):=by rw [show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
 obtain ⟨D₀,hD₀,hsmall,hlarge⟩:=hgam_d σ hσ c hc_mem τ (by linarith) v
 have hD_eq: D₀=q30 k ((σ:ℂ)+(τ:ℂ)*I) ((c:ℂ)+(v:ℂ)*I) *
     ((k:ℂ)*(I/2) *
       (((c:ℂ)+(v:ℂ)*I)/2 / (((σ:ℂ)+(τ:ℂ)*I)/2) +
         ∑' m:ℕ,(((c:ℂ)+(v:ℂ)*I)/2)*(1 - ((c:ℂ)+(v:ℂ)*I)/2) /
           ((((σ:ℂ)+(τ:ℂ)*I)/2+(m:ℂ)) *
             (((σ:ℂ)+(τ:ℂ)*I)/2+(m:ℂ)+1) *
             (((σ:ℂ)+(τ:ℂ)*I)/2+((c:ℂ)+(v:ℂ)*I)/2+(m:ℂ))))) :=
   hD₀.unique (q36 k (by linarith [hσ.1]) (by linarith [hσ.1,hc_mem.1]))
 have hnorm_G': ‖q96 k n σ c τ v‖ ≤
     4*Real.exp 16*(n:ℝ)^(-c)*(‖D₀‖*Real.exp (-v^2)):=by
   unfold q96
   dsimp only
   rw [← hD_eq,norm_div,norm_mul,norm_mul,hnc_eq,q78 c v]
   have hdiv4: ∀ x:ℝ,0≤ x->x / ‖(c:ℂ)+(v:ℂ)*I‖≤ 4*x:=fun x hx=>by rw [div_le_iff₀ (by linarith [hden_ge])]; nlinarith [hden_ge]
   have hexp_sp: Real.exp (c^2 - v^2)≤ Real.exp 16*Real.exp (-v^2):=by rw [← Real.exp_add]; exact exp_le_exp.mpr (by linarith)
   calc _ ≤ 4*((n:ℝ)^(-c)*‖D₀‖*Real.exp (c^2 - v^2)):=hdiv4 _ (by positivity)
     _ ≤ 4*((n:ℝ)^(-c)*‖D₀‖*(Real.exp 16*Real.exp (-v^2))):=by gcongr
     _ = _:=by ring
 have hD_exp: ‖D₀‖*Real.exp (-v^2) ≤
     Cd*(τ^((k:ℝ)*c/2) / τ)*(C1+64*C2) *
       ((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by
   have ha: 0≤ (1+|v|^2)*Real.exp (20*|v| - v^2):=by positivity
   have hb: 0≤ (1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2):=by positivity
   by_cases hv: |v|≤ τ / 4
   · have hd1:=hsmall hv
     have hg1:=hgam_s σ hσ c hc_mem τ (by linarith) v hv
     have hstep: C1*((1+|v|^2)*Real.exp (20*|v| - v^2)) ≤
         (C1+64*C2)*((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by nlinarith
     calc ‖D₀‖*Real.exp (-v^2)
        ≤ (Cd*(1+|v|^2) / τ*(C1*τ^((k:ℝ)*c/2)*Real.exp (20*|v|)))*Real.exp (-v^2):=by gcongr; exact hd1.trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
       _ = Cd*(τ^((k:ℝ)*c/2) / τ)*(C1*((1+|v|^2)*Real.exp (20*|v| - v^2))):=by
           rw [show Real.exp (20*|v| - v^2)=Real.exp (20*|v|)*Real.exp (-v^2) by rw [← Real.exp_add]; ring_nf]; ring
       _ ≤ Cd*(τ^((k:ℝ)*c/2) / τ) *
             ((C1+64*C2)*((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2))) :=
           mul_le_mul_of_nonneg_left hstep (by positivity)
       _ = _:=by ring
   · push Not at hv
     have hd1:=hlarge hv.le
     have hg1:=hgam_l σ hσ c hc_mem τ (by linarith) v hv.le
     have htail:=q93 hk hc hτ hv.le
     have hstep: 64*C2*((1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)) ≤
         (C1+64*C2)*((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by nlinarith
     calc ‖D₀‖*Real.exp (-v^2)
        ≤ (Cd*(1+|v|^2)*(C2*Real.exp (20*|v|)))*Real.exp (-v^2):=by gcongr; exact hd1.trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
       _ = Cd*C2*(1+|v|^2)*Real.exp (20*|v| - v^2):=by
           rw [show Real.exp (20*|v| - v^2)=Real.exp (20*|v|)*Real.exp (-v^2) by rw [← Real.exp_add]; ring_nf]; ring
       _ ≤ Cd*C2*(1+|v|^2)*(64*τ^((k:ℝ)*c/2) / τ*Real.exp (-(1/4:ℝ)*v^2)):=by gcongr
       _ = Cd*(τ^((k:ℝ)*c/2) / τ)*(64*C2*((1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2))):=by ring
       _ ≤ Cd*(τ^((k:ℝ)*c/2) / τ) *
             ((C1+64*C2)*((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2))) :=
           mul_le_mul_of_nonneg_left hstep (by positivity)
       _ = _:=by ring
 exact hnorm_G'.trans ((mul_le_mul_of_nonneg_left hD_exp (by positivity)).trans_eq (by ring))
lemma q98 (k:ℕ) (hk: k≤ 2) (c:ℝ) (hc: c=-1/4∨c=4) :
   ∃ C:ℝ,0 < C∧∀ n:ℕ,1≤ n->∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ t:ℝ,200≤ t ->
     ∃ D:ℂ,HasDerivAt (fun τ:ℝ=>q82 k n c ((σ:ℂ)+(τ:ℂ)*I)) D t ∧
       ‖D‖≤ C/t*(t^((k:ℝ)/2)/(n:ℝ))^c:=by
 obtain ⟨C1,hC1,hgam_s⟩:=q37 k hk
 obtain ⟨C2,hC2,hgam_l⟩:=q38 k hk
 obtain ⟨K,hK,hG'_bound⟩:=q97 k hk c hc
 have hc_mem: c∈Set.Icc (-1/4:ℝ) 4:=by rcases hc with rfl | rfl <;> norm_num
 have hc_abs: (1/4:ℝ)≤ |c|:=by rcases hc with rfl | rfl <;> norm_num
 have hc2: c^2≤ 16:=by rcases hc with rfl | rfl <;> norm_num
 have hI1: Integrable (fun v:ℝ=>(1+|v|^2)*Real.exp (20*|v| - v^2)):=q80 20
 have hI2: Integrable (fun v:ℝ=>(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=q92
 let I_val:ℝ:=1+(∫ v:ℝ,(1+|v|^2)*Real.exp (20*|v| - v^2))+(∫ v:ℝ,(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2))
 have hI_pos: 0 < I_val:=by
   have h1: 0≤ ∫ v:ℝ,(1+|v|^2)*Real.exp (20*|v| - v^2):=integral_nonneg fun _=>by positivity
   have h2: 0≤ ∫ v:ℝ,(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2):=integral_nonneg fun _=>by positivity
   dsimp [I_val]; linarith
 refine ⟨K*I_val,by positivity,fun n hn σ hσ t ht=>?_⟩
 have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
 have hscale: (t^((k:ℝ)/2)/(n:ℝ))^c=(n:ℝ)^(-c)*t^((k:ℝ)*c/2):=by
   rw [div_rpow (by positivity) hn_pos.le,← rpow_mul (by linarith),rpow_neg hn_pos.le,div_eq_mul_inv,mul_comm]
   congr 2; ring
 have hden_ge: ∀ v:ℝ,(1/4:ℝ)≤ ‖(c:ℂ)+(v:ℂ)*I‖:=fun v=>hc_abs.trans (by rw [show |c|=|((c:ℂ)+(v:ℂ)*I).re| by simp]; exact abs_re_le_norm _)
 have hnc_eq: ∀ v:ℝ,‖(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I))‖=(n:ℝ)^(-c):=fun v=>by rw [show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
 let G:ℝ->ℝ->ℂ:=fun τ v =>
   (n:ℂ)^(-((c:ℂ)+(v:ℂ)*I)) *
     q30 k ((σ:ℂ)+(τ:ℂ)*I) ((c:ℂ)+(v:ℂ)*I) *
     exp (((c:ℂ)+(v:ℂ)*I)^2) /
     ((c:ℂ)+(v:ℂ)*I)
 let G':ℝ->ℝ->ℂ:=fun τ v=>q96 k n σ c τ v
 have hG_deriv: ∀ τ:ℝ,20≤ τ->∀ v:ℝ,HasDerivAt (fun x:ℝ=>G x v) (G' τ v) τ:=by
   intro τ _ v
   dsimp only [G,G']
   unfold q96
   dsimp only
   have hd:=q36 (σ:=σ) (t:=τ) (c:=c) (v:=v) k
     (by linarith [hσ.1]) (by linarith [hσ.1,hc_mem.1])
   exact (((hd.const_mul _).mul_const _).div_const _)
 have hG_int_t: Integrable (fun v:ℝ=>G t v):=by
   have hdom: Integrable (fun v: ℝ =>
       4*Real.exp 16*(n:ℝ)^(-c)*max (C1*t^(4:ℝ)) C2*Real.exp (20*|v| - v^2)) :=
     (q79 20).const_mul _
   refine Integrable.mono' hdom (q94 hn hσ hc).aestronglyMeasurable
     (Eventually.of_forall fun v=>?_)
   dsimp [G]
   rw [norm_div,norm_mul,norm_mul,hnc_eq v,q78 c v]
   have hdiv4: ∀ x:ℝ,0≤ x->x / ‖(c:ℂ)+(v:ℂ)*I‖≤ 4*x:=fun x hx=>by rw [div_le_iff₀ (by linarith [hden_ge v])]; nlinarith [hden_ge v]
   have hgam: ‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖ ≤
       max (C1*t^(4:ℝ)) C2*Real.exp (20*|v|):=by
     by_cases hv: |v|≤ t/4
     · have h1:=hgam_s σ hσ c hc_mem t (by linarith) v hv
       have ht_le: t^((k:ℝ)*c/2)≤ t^(4:ℝ):=by
         apply rpow_le_rpow_of_exponent_le (by linarith)
         have hk2: (k:ℝ)≤ 2:=by exact_mod_cast hk
         nlinarith [hc_mem.2,cast_nonneg (α:=ℝ) k]
       exact h1.trans (mul_le_mul_of_nonneg_right
         ((mul_le_mul_of_nonneg_left ht_le hC1.le).trans (le_max_left _ _)) (exp_pos _).le)
     · push Not at hv
       exact (hgam_l σ hσ c hc_mem t (by linarith) v hv.le).trans
         (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
   have hexp_sp: Real.exp (c^2 - v^2)≤ Real.exp 16*Real.exp (-v^2):=by rw [← Real.exp_add]; exact exp_le_exp.mpr (by linarith)
   calc _ ≤ 4*((n:ℝ)^(-c)*‖q30 k ((σ:ℂ)+(t:ℂ)*I) ((c:ℂ)+(v:ℂ)*I)‖ *
           Real.exp (c^2 - v^2)):=hdiv4 _ (by positivity)
     _ ≤ 4*((n:ℝ)^(-c)*(max (C1*t^(4:ℝ)) C2*Real.exp (20*|v|))*(Real.exp 16*Real.exp (-v^2))):=by gcongr
     _ = _:=by
         rw [show Real.exp (20*|v| - v^2)=Real.exp (20*|v|)*Real.exp (-v^2) by rw [← Real.exp_add]; ring_nf]; ring
 have hG'_meas: AEStronglyMeasurable (G' t) volume:=by
   have hlim: ∀ v:ℝ,Tendsto (fun m: ℕ =>
       (((m+1:ℕ):ℝ):ℂ)*(G (t+1/((m+1:ℕ):ℝ)) v - G t v)) atTop (𝓝 (G' t v)):=by
     intro v
     have hd:=hG_deriv t (by linarith) v
     rw [hasDerivAt_iff_tendsto_slope_zero] at hd
     have hseq: Tendsto (fun m:ℕ=>(1:ℝ)/((m+1:ℕ):ℝ)) atTop (𝓝[≠] (0:ℝ)):=by
       rw [tendsto_nhdsWithin_iff]
       refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun m=>by push_cast; rfl),Eventually.of_forall fun m=>?_⟩
       simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
       positivity
     exact (hd.comp hseq).congr fun m=>by simp [one_div,Complex.real_smul]
   refine aestronglyMeasurable_of_tendsto_ae atTop (fun m=>?_) (Eventually.of_forall hlim)
   exact (continuous_const.mul ((q94 hn hσ hc).sub
     (q94 hn hσ hc))).aestronglyMeasurable
 let B_loc:ℝ:=K*(n:ℝ)^(-c)*((t+1)^(4:ℝ)/160)
 have hbound_loc: ∀ᵐ v ∂volume,∀ τ∈Set.Ioo (t - 1) (t+1),
     ‖G' τ v‖≤ B_loc*((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by
   refine Eventually.of_forall fun v τ hτ=>?_
   have hτ160: 160≤ τ:=by linarith [hτ.1]
   refine (hG'_bound n hn σ hσ τ hτ160 v).trans ?_
   have hpow_le: τ^((k:ℝ)*c/2)≤ (t+1)^(4:ℝ):=by
     have h1: τ^((k:ℝ)*c/2)≤ τ^(4:ℝ):=by
       apply rpow_le_rpow_of_exponent_le (by linarith)
       have hk2: (k:ℝ)≤ 2:=by exact_mod_cast hk
       rcases hc with rfl | rfl <;> nlinarith [cast_nonneg (α:=ℝ) k]
     exact h1.trans (rpow_le_rpow (by linarith) hτ.2.le (by norm_num))
   have hdiv_le: τ^((k:ℝ)*c/2) / τ≤ (t+1)^(4:ℝ)/160:=div_le_div₀ (by positivity) hpow_le (by norm_num) hτ160
   dsimp [B_loc]
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (by positivity)
 have hderiv_int:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F:=G) (F':=G') (s:=Set.Ioo (t - 1) (t+1)) (x₀:=t)
   (Ioo_mem_nhds (by linarith) (by linarith))
   (Eventually.of_forall fun τ=>(q94 hn hσ hc).aestronglyMeasurable)
   hG_int_t hG'_meas hbound_loc ((hI1.add hI2).const_mul B_loc)
   (Eventually.of_forall fun v τ hτ=>hG_deriv τ (by linarith [hτ.1]) v)).2
 have h2pi_ge1: (1:ℝ)≤ ‖(2*(Real.pi:ℂ))‖:=by
   rw [norm_mul,norm_ofNat,norm_real,norm_of_nonneg pi_pos.le]
   linarith [pi_gt_three]
 refine ⟨(1/(2*(Real.pi:ℂ)))*∫ v:ℝ,G' t v,?_,?_⟩
 · exact hderiv_int.const_mul _
 · rw [norm_mul,norm_div,norm_one,hscale]
   have hinv_le1: (1:ℝ) / ‖2*(Real.pi:ℂ)‖≤ 1:=div_le_one_of_le₀ h2pi_ge1 (by positivity)
   calc 1 / ‖2*(Real.pi:ℂ)‖*‖∫ v:ℝ,G' t v‖
      ≤ 1*∫ v:ℝ,‖G' t v‖:=mul_le_mul hinv_le1 (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
     _ ≤ ∫ v:ℝ,K*(n:ℝ)^(-c)*(t^((k:ℝ)*c/2)/t) *
           ((1+|v|^2)*Real.exp (20*|v| - v^2)+(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2)):=by
         rw [one_mul]
         exact integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
           ((hI1.add hI2).const_mul _) (Eventually.of_forall (hG'_bound n hn σ hσ t (by linarith)))
     _ = K*(n:ℝ)^(-c)*(t^((k:ℝ)*c/2)/t) *
           ((∫ v:ℝ,(1+|v|^2)*Real.exp (20*|v| - v^2))+(∫ v:ℝ,(1+|v|^2)*Real.exp (-(1/4:ℝ)*v^2))):=by
         rw [integral_const_mul,integral_add hI1 hI2]
     _ ≤ K*(n:ℝ)^(-c)*(t^((k:ℝ)*c/2)/t)*I_val:=by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         dsimp [I_val]; linarith
     _ = _:=by ring
lemma q99 (k:ℕ) (hk: k≤ 2) (c:ℝ) (hc: c=-1/4∨c=4) :
   ∃ C:ℝ,0 < C∧∀ n:ℕ,1≤ n->∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ t:ℝ,200≤ t ->
     let s:ℂ:=(σ:ℂ)+(t:ℂ)*I
     ‖q82 k n c s‖≤ C*(t^((k:ℝ)/2)/(n:ℝ))^c ∧
     ∃ D:ℂ,HasDerivAt (fun τ:ℝ=>q82 k n c ((σ:ℂ)+(τ:ℂ)*I)) D t ∧
       ‖D‖≤ C/t*(t^((k:ℝ)/2)/(n:ℝ))^c:=by
 obtain ⟨C1,hC1,hb1⟩:=q95 k hk c hc
 obtain ⟨C2,hC2,hb2⟩:=q98 k hk c hc
 refine ⟨max C1 C2,lt_of_lt_of_le hC1 (le_max_left _ _),fun n hn σ hσ t ht=>?_⟩
 dsimp only
 obtain ⟨D,hD,hDle⟩:=hb2 n hn σ hσ t ht
 refine ⟨(hb1 n hn σ hσ t (by linarith)).trans
     (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
   D,hD,hDle.trans (mul_le_mul_of_nonneg_right
     (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)) (by positivity))⟩
end KSAFE

namespace KSCross
open Complex KSGamma KSMVT KSDiv KSAFE
open Real (rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
def q100: Set ℂ:={s: ℂ | (5/16:ℝ) < s.re∧s.re < 9/16∧10 < s.im}
lemma q101: IsOpen q100 :=
 (isOpen_lt continuous_const continuous_re).inter
   ((isOpen_lt continuous_re continuous_const).inter
     (isOpen_lt continuous_const continuous_im))
lemma q102 {σ t: ℝ} (hσ: σ∈Set.Icc (3/8:ℝ) (1/2)) (ht: 20≤ t) :
   ((σ:ℂ)+(t:ℂ)*I)∈q100:=by
 simp only [q100,Set.mem_ofPred_eq,add_re,ofReal_re,mul_re,
   I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,
   Complex.add_im,Complex.mul_im,zero_add]
 refine ⟨by linarith [hσ.1],by linarith [hσ.2],by linarith⟩
lemma q103 {z: ℂ} (hz: 2≤ z.re): ‖riemannZeta z‖≤ 2:=by
 have hz1: 1 < z.re:=by linarith
 rw [zeta_eq_tsum_one_div_nat_cpow hz1]
 have hsum2: Summable (fun n:ℕ=>(1:ℝ)/(n:ℝ)^2):=hasSum_zeta_two.summable
 have hle: ∀ n:ℕ,‖(1:ℂ)/(n:ℂ)^z‖≤ (1:ℝ)/(n:ℝ)^2:=by
   intro n
   by_cases hn: n=0
   · subst hn
     have hz0: z≠0:=by intro h; rw [h,Complex.zero_re] at hz; linarith
     simp [Complex.zero_cpow hz0]
   · have hn1: (1:ℝ)≤ n:=by exact_mod_cast Nat.pos_of_ne_zero hn
     have hn_pos: (0:ℝ) < n:=by linarith
     rw [norm_div,norm_one,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]
     apply one_div_le_one_div_of_le (by positivity)
     rw [← rpow_natCast (n:ℝ) 2]
     exact rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast hz)
 have hsum_norm: Summable (fun n:ℕ=>‖(1:ℂ)/(n:ℂ)^z‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hle hsum2
 calc ‖∑' n:ℕ,(1:ℂ)/(n:ℂ)^z‖
    ≤ ∑' n:ℕ,‖(1:ℂ)/(n:ℂ)^z‖:=norm_tsum_le_tsum_norm hsum_norm
   _ ≤ ∑' n:ℕ,(1:ℝ)/(n:ℝ)^2:=Summable.tsum_le_tsum hle hsum_norm hsum2
   _ = Real.pi^2/6:=hasSum_zeta_two.tsum_eq
   _ ≤ 2:=by nlinarith [Real.pi_lt_d4,pi_pos]
lemma q104 (k:ℕ) (hk: k≤ 2) (c:ℝ)
   (hc: c∈Set.Icc (-1/4:ℝ) 4) (hc0: c≠0)
   (g:ℂ->ℝ->ℂ)
   (hg_diff: ∀ v:ℝ,DifferentiableOn ℂ (fun s=>g s v)
     {s: ℂ | (1/4:ℝ)≤ s.re∧s.re≤ 3/4∧4≤ s.im})
   (hg_cont: ∀ s:ℂ,(1/4:ℝ)≤ s.re->s.re≤ 3/4->4≤ s.im->Continuous (fun v:ℝ=>g s v))
   (M_g:ℝ) (hMg: 0≤ M_g)
   (hg_bound: ∀ s:ℂ,(1/4:ℝ)≤ s.re->s.re≤ 3/4->4≤ s.im->∀ v:ℝ,‖g s v‖≤ M_g) :
   DifferentiableOn ℂ (fun s: ℂ =>
     (1/(2*(Real.pi:ℂ))) *
       ∫ v:ℝ,g s v*q30 k s ((c:ℂ)+(v:ℂ)*I) *
         exp (((c:ℂ)+(v:ℂ)*I)^2) /
         ((c:ℂ)+(v:ℂ)*I)) q100:=by
 obtain ⟨C0,hC0,hinv⟩:=q33
 have hcont_gam: ContinuousOn Real.Gamma (Set.Icc (1/64:ℝ) 3):=by
   intro x hx
   exact (Real.differentiableAt_Gamma fun m hm=>by linarith [hx.1,cast_nonneg (α:=ℝ) m]).continuousAt.continuousWithinAt
 obtain ⟨Mγ,hMγ⟩:=isCompact_Icc.exists_bound_of_continuousOn hcont_gam
 let H:ℂ->ℝ->ℂ:=fun s v =>
   g s v*q30 k s ((c:ℂ)+(v:ℂ)*I) *
     exp (((c:ℂ)+(v:ℂ)*I)^2) /
     ((c:ℂ)+(v:ℂ)*I)
 intro s₀ hs₀
 refine DifferentiableAt.differentiableWithinAt ?_
 have hball_sub: ∀ s∈Metric.closedBall s₀ (1/32:ℝ),
     (9/32:ℝ)≤ s.re∧s.re≤ 19/32∧9≤ s.im∧s.im≤ s₀.im+1:=by
   intro s hs
   have hd: ‖s - s₀‖≤ 1/32:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hs
   have hre: |s.re - s₀.re|≤ 1/32:=(abs_re_le_norm (s - s₀)).trans hd
   have him: |s.im - s₀.im|≤ 1/32:=(abs_im_le_norm (s - s₀)).trans hd
   refine ⟨by linarith [(abs_le.mp hre).1,hs₀.1],by linarith [(abs_le.mp hre).2,hs₀.2.1],by linarith [(abs_le.mp him).1,hs₀.2.2],by linarith [(abs_le.mp him).2]⟩
 have hH_diff_ball: ∀ v:ℝ,DifferentiableOn ℂ (fun s=>H s v) (Metric.closedBall s₀ (1/32:ℝ)):=by
   intro v s hs
   obtain ⟨h1,h2,h3,_⟩:=hball_sub s hs
   have hsub_strip: Metric.closedBall s₀ (1/32:ℝ) ⊆
       {w: ℂ | (1/4:ℝ)≤ w.re∧w.re≤ 3/4∧4≤ w.im}:=by
     intro w hw
     obtain ⟨w1,w2,w3,_⟩:=hball_sub w hw
     exact ⟨by linarith,by linarith,by linarith⟩
   have hg_d: DifferentiableWithinAt ℂ (fun w=>g w v) (Metric.closedBall s₀ (1/32:ℝ)) s:=(hg_diff v s (hsub_strip hs)).mono hsub_strip
   have hgam_d: DifferentiableAt ℂ (fun w=>q30 k w ((c:ℂ)+(v:ℂ)*I)) s:=by
     unfold q30
     have hGR_su: DifferentiableAt ℂ (fun w=>(w+((c:ℂ)+(v:ℂ)*I)).Gammaℝ) s:=by
       have hre: 0 < ((s+((c:ℂ)+(v:ℂ)*I))/2).re:=by simp; linarith [hc.1]
       have hG1: DifferentiableAt ℂ (fun w=>Gamma ((w+((c:ℂ)+(v:ℂ)*I))/2)) s :=
         (differentiableAt_Gamma _ fun m hm=>by
           have:=congr_arg Complex.re hm; simp at this hre
           linarith [hre,cast_nonneg (α:=ℝ) m]).comp s
           ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
       have hP1: DifferentiableAt ℂ (fun w=>(Real.pi:ℂ)^(-(w+((c:ℂ)+(v:ℂ)*I))/2)) s :=
         (differentiableAt_const _).cpow
           (((differentiableAt_id.add (differentiableAt_const _)).neg).div_const 2)
           (mem_slitPlane_iff.mpr (Or.inl pi_pos))
       have heq: (fun w=>(w+((c:ℂ)+(v:ℂ)*I)).Gammaℝ) =
           fun w=>(Real.pi:ℂ)^(-(w+((c:ℂ)+(v:ℂ)*I))/2)*Gamma ((w+((c:ℂ)+(v:ℂ)*I))/2):=by
         ext w; exact Gammaℝ_def _
       rw [heq]; exact hP1.mul hG1
     have hGR_s: DifferentiableAt ℂ (fun w=>w.Gammaℝ) s:=by
       have hre: 0 < (s/2).re:=by simp; linarith
       have hG1: DifferentiableAt ℂ (fun w=>Gamma (w/2)) s :=
         (differentiableAt_Gamma _ fun m hm=>by
           have:=congr_arg Complex.re hm; simp at this
           simp only [div_ofNat_re] at hre
           linarith [hre,cast_nonneg (α:=ℝ) m]).comp s (differentiableAt_id.div_const 2)
       have hP1: DifferentiableAt ℂ (fun w=>(Real.pi:ℂ)^(-w/2)) s :=
         (differentiableAt_const _).cpow (differentiableAt_id.neg.div_const 2)
           (mem_slitPlane_iff.mpr (Or.inl pi_pos))
       have heq: (fun w=>w.Gammaℝ)=fun w=>(Real.pi:ℂ)^(-w/2)*Gamma (w/2):=by ext w; exact Gammaℝ_def _
       rw [heq]; exact hP1.mul hG1
     have hGR_ne: s.Gammaℝ≠0:=by
       rw [Gammaℝ_def]
       refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp; linarith))
       rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
       exact exp_ne_zero _
     exact (hGR_su.div hGR_s hGR_ne).pow k
   exact (((hg_d.mul hgam_d.differentiableWithinAt).mul (differentiableWithinAt_const _)).div_const _)
 let B₀:ℝ:=max 1 (Real.pi^(1/2:ℝ)*(|Mγ|+1)*C0*Real.exp (Real.pi*(s₀.im+1)/2))
 let M_tot:ℝ:=M_g*B₀^2*Real.exp 16 / |c|
 have hH_bound: ∀ s∈Metric.closedBall s₀ (1/32:ℝ),∀ v:ℝ,
     ‖H s v‖≤ M_tot*Real.exp (-v^2):=by
   intro s hs v
   obtain ⟨h1,h2,h3,h4⟩:=hball_sub s hs
   have hsu_re: ((s+((c:ℂ)+(v:ℂ)*I))/2).re∈Set.Icc (1/64:ℝ) 3:=by
     simp only [div_ofNat_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,Set.mem_Icc]
     constructor <;> linarith [hc.1,hc.2]
   have hgam_su: ‖Gamma ((s+((c:ℂ)+(v:ℂ)*I))/2)‖≤ |Mγ|+1:=by
     calc ‖Gamma ((s+((c:ℂ)+(v:ℂ)*I))/2)‖
        ≤ Real.Gamma ((s+((c:ℂ)+(v:ℂ)*I))/2).re:=q29 (by linarith [hsu_re.1])
       _ ≤ ‖Real.Gamma ((s+((c:ℂ)+(v:ℂ)*I))/2).re‖:=le_abs_self _
       _ ≤ Mγ:=hMγ _ hsu_re
       _ ≤ |Mγ|+1:=by linarith [le_abs_self Mγ]
   have hpi_su: ‖(Real.pi:ℂ)^(-(s+((c:ℂ)+(v:ℂ)*I))/2)‖≤ Real.pi^(1/2:ℝ):=by
     rw [norm_cpow_eq_rpow_re_of_pos pi_pos]
     have hre: (-(s+((c:ℂ)+(v:ℂ)*I))/2).re=-(s.re+c)/2:=by simp
     rw [hre]
     exact rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) (by linarith [hc.1])
   have hinv_s: ‖s.Gammaℝ‖⁻¹≤ C0*Real.exp (Real.pi*(s₀.im+1)/2):=by
     have hs_eq: ((s.re:ℂ)+(s.im:ℂ)*I)=s:=re_add_im s
     rw [← hs_eq]
     have hle:=hinv s.re ⟨by linarith,by linarith⟩ s.im (by linarith)
     exact hle.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [pi_pos])) hC0.le)
   have hbase: ‖(s+((c:ℂ)+(v:ℂ)*I)).Gammaℝ/s.Gammaℝ‖≤ B₀:=by
     rw [norm_div,div_eq_mul_inv,Gammaℝ_def,norm_mul]
     calc ‖(Real.pi:ℂ)^(-(s+((c:ℂ)+(v:ℂ)*I))/2)‖ *
           ‖Gamma ((s+((c:ℂ)+(v:ℂ)*I))/2)‖*‖s.Gammaℝ‖⁻¹
        ≤ Real.pi^(1/2:ℝ)*(|Mγ|+1)*(C0*Real.exp (Real.pi*(s₀.im+1)/2)):=by gcongr
       _ = Real.pi^(1/2:ℝ)*(|Mγ|+1)*C0*Real.exp (Real.pi*(s₀.im+1)/2):=by ring
       _ ≤ B₀:=le_max_right _ _
   have hgam_k: ‖q30 k s ((c:ℂ)+(v:ℂ)*I)‖≤ B₀^2:=by
     unfold q30; rw [norm_pow]
     exact (pow_le_pow_left₀ (norm_nonneg _) hbase k).trans (pow_le_pow_right₀ (le_max_left 1 _) hk)
   have hexp: ‖exp (((c:ℂ)+(v:ℂ)*I)^2)‖≤ Real.exp 16*Real.exp (-v^2):=by
     rw [q78 c v,← Real.exp_add]
     apply exp_le_exp.mpr
     have: c^2≤ 16:=by nlinarith [hc.1,hc.2]
     linarith
   have hden: |c|≤ ‖(c:ℂ)+(v:ℂ)*I‖:=by rw [show |c|=|((c:ℂ)+(v:ℂ)*I).re| by simp]; exact abs_re_le_norm _
   have hg_le: ‖g s v‖≤ M_g:=hg_bound s (by linarith) (by linarith) (by linarith) v
   dsimp [H,M_tot]
   rw [norm_div,norm_mul,norm_mul]
   calc ‖g s v‖*‖q30 k s ((c:ℂ)+(v:ℂ)*I)‖ *
         ‖exp (((c:ℂ)+(v:ℂ)*I)^2)‖ / ‖(c:ℂ)+(v:ℂ)*I‖
      ≤ (M_g*B₀^2*(Real.exp 16*Real.exp (-v^2))) / |c|:=div_le_div₀ (by positivity) (by gcongr) (abs_pos.mpr hc0) hden
     _ = M_g*B₀^2*Real.exp 16 / |c| *Real.exp (-v^2):=by ring
 have hH_cont_v: ∀ s∈Metric.closedBall s₀ (1/32:ℝ),Continuous (fun v:ℝ=>H s v):=by
   intro s hs
   obtain ⟨h1,h2,h3,_⟩:=hball_sub s hs
   have hg_c: Continuous (fun v:ℝ=>g s v):=hg_cont s (by linarith) (by linarith) (by linarith)
   have hgam_c: Continuous (fun v:ℝ=>q30 k s ((c:ℂ)+(v:ℂ)*I)):=by
     rw [continuous_iff_continuousAt]
     intro v
     unfold q30
     have harg1: ContinuousAt (fun w:ℝ=>(s+((c:ℂ)+(w:ℂ)*I))/2) v :=
       (continuousAt_const.add (continuousAt_const.add
         (continuous_ofReal.continuousAt.mul continuousAt_const))).div_const 2
     have hgam: ContinuousAt (fun w:ℝ=>Gamma ((s+((c:ℂ)+(w:ℂ)*I))/2)) v:=by
       have hd:=differentiableAt_Gamma ((s+((c:ℂ)+(v:ℂ)*I))/2) (fun m hm=>by
         have:=congr_arg Complex.re hm; simp at this; linarith [hc.1,cast_nonneg (α:=ℝ) m])
       exact ContinuousAt.comp (f:=fun w:ℝ=>(s+((c:ℂ)+(w:ℂ)*I))/2) hd.continuousAt harg1
     have harg2: ContinuousAt (fun w:ℝ=>-(s+((c:ℂ)+(w:ℂ)*I))/2) v :=
       ((continuousAt_const.add (continuousAt_const.add
         (continuous_ofReal.continuousAt.mul continuousAt_const))).neg).div_const 2
     have hpi: ContinuousAt (fun w:ℝ=>(Real.pi:ℂ)^(-(s+((c:ℂ)+(w:ℂ)*I))/2)) v:=ContinuousAt.cpow continuousAt_const harg2 (mem_slitPlane_iff.mpr (Or.inl pi_pos))
     have hGR: ContinuousAt (fun w:ℝ=>(s+((c:ℂ)+(w:ℂ)*I)).Gammaℝ) v:=by
       have heq: (fun w:ℝ=>(s+((c:ℂ)+(w:ℂ)*I)).Gammaℝ) =
           fun w:ℝ=>(Real.pi:ℂ)^(-(s+((c:ℂ)+(w:ℂ)*I))/2)*Gamma ((s+((c:ℂ)+(w:ℂ)*I))/2):=by
         ext w; exact Gammaℝ_def _
       rw [heq]; exact hpi.mul hgam
     exact (hGR.div_const _).pow k
   have hden_ne: ∀ v:ℝ,(c:ℂ)+(v:ℂ)*I≠0:=fun v h0=>by
     have:=congr_arg Complex.re h0; simp at this; exact hc0 this
   exact ((hg_c.mul hgam_c).mul (by fun_prop)).div (by fun_prop) hden_ne
 let H':ℂ->ℝ->ℂ:=fun s v=>deriv (fun z=>H z v) s
 have hH_deriv: ∀ v:ℝ,∀ s∈Metric.ball s₀ (1/64:ℝ),HasDerivAt (fun z=>H z v) (H' s v) s:=by
   intro v s hs
   have hsub: Metric.ball s₀ (1/64:ℝ) ⊆ Metric.closedBall s₀ (1/32:ℝ):=(Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall
   have hd: DifferentiableAt ℂ (fun z=>H z v) s :=
     (hH_diff_ball v s (hsub hs)).differentiableAt
       (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs) hsub)
   exact hd.hasDerivAt
 have hH'_bound: ∀ v:ℝ,∀ s∈Metric.ball s₀ (1/64:ℝ),
     ‖H' s v‖≤ (64*M_tot)*Real.exp (-v^2):=by
   intro v s hs
   have hsub_cl: Metric.closedBall s (1/64:ℝ) ⊆ Metric.closedBall s₀ (1/32:ℝ):=by
     intro w hw
     simp only [Metric.mem_closedBall,Metric.mem_ball] at hs hw ⊢
     calc dist w s₀≤ dist w s+dist s s₀:=dist_triangle w s s₀
       _ ≤ 1/64+1/64:=by linarith
       _ = 1/32:=by norm_num
   have hdiff_cl: DiffContOnCl ℂ (fun z=>H z v) (Metric.ball s (1/64:ℝ)):=by
     have hcl: closure (Metric.ball s (1/64:ℝ)) ⊆ Metric.closedBall s (1/64:ℝ):=Metric.closure_ball_subset_closedBall
     exact ⟨(hH_diff_ball v).mono (Metric.ball_subset_closedBall.trans hsub_cl),(hH_diff_ball v).continuousOn.mono (hcl.trans hsub_cl)⟩
   have hle:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=s) (R:=1/64)
     (C:=M_tot*Real.exp (-v^2)) (by norm_num) hdiff_cl fun z hz =>
     hH_bound z (hsub_cl (Metric.sphere_subset_closedBall hz)) v
   calc ‖H' s v‖≤ M_tot*Real.exp (-v^2)/(1/64):=hle
     _ = (64*M_tot)*Real.exp (-v^2):=by ring
 have hgauss: Integrable (fun v:ℝ=>Real.exp (-v^2)):=by simpa using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
 have hH_int_s0: Integrable (fun v:ℝ=>H s₀ v) :=
   Integrable.mono' (hgauss.const_mul M_tot)
     (hH_cont_v s₀ (Metric.mem_closedBall_self (by norm_num))).aestronglyMeasurable
     (Eventually.of_forall (hH_bound s₀ (Metric.mem_closedBall_self (by norm_num))))
 have hH'_meas: AEStronglyMeasurable (H' s₀) volume:=by
   have hlim: ∀ v:ℝ,Tendsto (fun m: ℕ =>
       (((m+64:ℕ):ℝ):ℂ)*(H (s₀+((1/((m+64:ℕ):ℝ):ℝ):ℂ)) v - H s₀ v))
       atTop (𝓝 (H' s₀ v)):=by
     intro v
     have hd:=hH_deriv v s₀ (Metric.mem_ball_self (by norm_num))
     rw [hasDerivAt_iff_tendsto_slope_zero] at hd
     have hseq: Tendsto (fun m:ℕ=>((1/((m+64:ℕ):ℝ):ℝ):ℂ)) atTop (𝓝[≠] (0:ℂ)):=by
       rw [tendsto_nhdsWithin_iff]
       refine ⟨?_,Eventually.of_forall fun m=>?_⟩
       · have h1: Tendsto (fun m:ℕ=>(1:ℝ)/((m+64:ℕ):ℝ)) atTop (𝓝 0) :=
           (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 63)).congr
             (fun m=>by simp only [Function.comp_apply]; push_cast; ring)
         have h2: Tendsto (fun m:ℕ=>((1/((m+64:ℕ):ℝ):ℝ):ℂ)) atTop (𝓝 ((0:ℝ):ℂ)):=(continuous_ofReal.tendsto 0).comp h1
         rwa [Complex.ofReal_zero] at h2
       · simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Complex.ofReal_eq_zero]
         positivity
     exact (hd.comp hseq).congr fun m=>by simp only [Function.comp_apply,one_div,smul_eq_mul,← Complex.ofReal_inv,inv_inv]
   refine aestronglyMeasurable_of_tendsto_ae atTop (fun m=>?_) (Eventually.of_forall hlim)
   have hmem: s₀+((1/((m+64:ℕ):ℝ):ℝ):ℂ)∈Metric.closedBall s₀ (1/32:ℝ):=by
     rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_real,norm_of_nonneg (by positivity)]
     rw [div_le_div_iff₀ (by positivity) (by norm_num)]
     push_cast; linarith [cast_nonneg (α:=ℝ) m]
   exact (continuous_const.mul ((hH_cont_v _ hmem).sub
     (hH_cont_v s₀ (Metric.mem_closedBall_self (by norm_num))))).aestronglyMeasurable
 have hmeas_near: ∀ᶠ s in 𝓝 s₀,AEStronglyMeasurable (H s) volume:=by
   filter_upwards [Metric.closedBall_mem_nhds s₀ (by norm_num: (0:ℝ) < 1/32)] with s hs
   exact (hH_cont_v s hs).aestronglyMeasurable
 have hderiv:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F:=H) (F':=H') (s:=Metric.ball s₀ (1/64:ℝ)) (x₀:=s₀)
   (Metric.ball_mem_nhds s₀ (by norm_num)) hmeas_near hH_int_s0 hH'_meas
   (Eventually.of_forall hH'_bound) (hgauss.const_mul (64*M_tot))
   (Eventually.of_forall hH_deriv)).2
 exact (hderiv.const_mul _).differentiableAt
lemma q105 (k:ℕ) (hk: k≤ 2) :
   DifferentiableOn ℂ (q81 k) q100:=by
 have h:=q104 k hk 2 (by norm_num) (by norm_num)
   (fun s v=>riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k)
   (fun v s hs=>by
     have hne1: s+(2:ℂ)+(v:ℂ)*I≠1:=by intro h0; have:=congr_arg Complex.re h0; simp at this; linarith [hs.1]
     exact ((differentiableAt_riemannZeta hne1).comp s
       ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))).pow k
       |>.differentiableWithinAt)
   (fun s h1 _ _=>by
     rw [continuous_iff_continuousAt]
     intro v
     have hne1: s+(2:ℂ)+(v:ℂ)*I≠1:=by intro h0; have:=congr_arg Complex.re h0; simp at this; linarith
     have hd:=differentiableAt_riemannZeta hne1
     have harg: ContinuousAt (fun w:ℝ=>s+(2:ℂ)+(w:ℂ)*I) v:=continuousAt_const.add (continuous_ofReal.continuousAt.mul continuousAt_const)
     exact (ContinuousAt.comp (f:=fun w:ℝ=>s+(2:ℂ)+(w:ℂ)*I) hd.continuousAt harg).pow k)
   4 (by norm_num)
   (fun s h1 _ _ v=>by
     rw [norm_pow]
     have hz: 2≤ (s+(2:ℂ)+(v:ℂ)*I).re:=by simp; linarith
     exact (pow_le_pow_left₀ (norm_nonneg _) (q103 hz) k).trans
       (pow_le_pow_right₀ (by norm_num) hk |>.trans (by norm_num)))
 have heq: (fun s: ℂ =>
     (1/(2*(Real.pi:ℂ))) *
       ∫ v:ℝ,riemannZeta (s+(2:ℂ)+(v:ℂ)*I)^k *
         q30 k s (((2:ℝ):ℂ)+(v:ℂ)*I) *
         exp ((((2:ℝ):ℂ)+(v:ℂ)*I)^2) /
         (((2:ℝ):ℂ)+(v:ℂ)*I))=q81 k:=by
   ext s; unfold q81; simp
 rwa [heq] at h
lemma q106 (k n:ℕ) (hk: k≤ 2) (hn: 1≤ n) (c:ℝ)
   (hc: c∈Set.Icc (-1/4:ℝ) 4) (hc0: c≠0) :
   DifferentiableOn ℂ (q82 k n c) q100:=by
 have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
 have h:=q104 k hk c hc hc0
   (fun _ v=>(n:ℂ)^(-((c:ℂ)+(v:ℂ)*I)))
   (fun v=>differentiableOn_const _)
   (fun _ _ _ _=>by
     have hslit: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hn_pos)
     rw [continuous_iff_continuousAt]
     intro v
     exact ContinuousAt.cpow continuousAt_const (by fun_prop) hslit)
   ((n:ℝ)^(-c)) (by positivity)
   (fun _ _ _ _ v=>by
     rw [show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos]
     simp)
 exact h
lemma q107 (k n:ℕ) (hk: k≤ 2) (hn: 1≤ n)
   (c:ℝ) (hc: c∈Set.Icc (-1/4:ℝ) 4) (hc0: c≠0)
   {σ T: ℝ} (hσ: σ∈Set.Icc (3/8:ℝ) (1/2)) (hT: 20≤ T) :
   ContinuousOn (fun t:ℝ=>deriv (fun τ:ℝ=>q82 k n c ((σ:ℂ)+(τ:ℂ)*I)) t)
     (Set.Icc T (2*T)):=by
 have hdiff:=q106 k n hk hn c hc hc0
 have hd_cont: ContinuousOn (deriv (q82 k n c)) q100:=(hdiff.deriv q101).continuousOn
 have heq: Set.EqOn
     (fun t:ℝ=>deriv (fun τ:ℝ=>q82 k n c ((σ:ℂ)+(τ:ℂ)*I)) t)
     (fun t:ℝ=>I*deriv (q82 k n c) ((σ:ℂ)+(t:ℂ)*I))
     (Set.Icc T (2*T)):=by
   intro t ht
   have hmem: ((σ:ℂ)+(t:ℂ)*I)∈q100:=q102 hσ (by linarith [ht.1])
   have hd1: HasDerivAt (q82 k n c) (deriv (q82 k n c) ((σ:ℂ)+(t:ℂ)*I))
       ((σ:ℂ)+(t:ℂ)*I) :=
     (hdiff.differentiableAt (q101.mem_nhds hmem)).hasDerivAt
   have hd2: HasDerivAt (fun τ:ℂ=>(σ:ℂ)+τ*I) I (t:ℂ):=by simpa using ((hasDerivAt_id (t:ℂ)).mul_const I).const_add (σ:ℂ)
   have hcomp: HasDerivAt (fun τ:ℝ=>q82 k n c ((σ:ℂ)+(τ:ℂ)*I))
       (deriv (q82 k n c) ((σ:ℂ)+(t:ℂ)*I)*I) t:=by
     simpa [Function.comp_def] using (HasDerivAt.comp (t:ℂ) hd1 hd2).comp_ofReal
   dsimp only
   rw [hcomp.deriv,mul_comm]
 refine (continuousOn_const.mul (hd_cont.comp (by fun_prop) fun t ht=>q102 hσ (by linarith [ht.1]))).congr heq
lemma q108 {X: ℝ} (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)≤ X*(Real.log X+1):=by
 have hsp:=q57 1 X hX (fun _=>(1:ℝ)) (fun _ _ _ _=>by simp)
 have hL: ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ) =
     ∑ n∈Icc 1 ⌊X⌋₊,(divK 2 n:ℝ)*(1:ℝ) :=
   sum_congr rfl fun n _=>by rw [q56,mul_one]
 rw [hL,hsp]
 calc ∑ a∈Icc 1 ⌊X⌋₊,(1:ℝ)*∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK 1 r:ℝ)*1
    =∑ a∈Icc 1 ⌊X⌋₊,(⌊X/(a:ℝ)⌋₊:ℝ):=by
       refine sum_congr rfl fun a _=>?_
       rw [one_mul]
       have h1: ∑ r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(divK 1 r:ℝ)*1 =
           ∑ _r∈Icc 1 ⌊X/(a:ℝ)⌋₊,(1:ℝ) :=
         sum_congr rfl fun r hr=>by rw [q55 (mem_Icc.mp hr).1,cast_one,mul_one]
       rw [h1,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
   _ ≤ ∑ a∈Icc 1 ⌊X⌋₊,X/(a:ℝ):=sum_le_sum fun a _=>floor_le (by positivity)
   _ = X*∑ a∈Icc 1 ⌊X⌋₊,(1:ℝ)/(a:ℝ):=by rw [mul_sum]; refine sum_congr rfl fun a _=>by ring
   _ ≤ X*(Real.log X+1):=mul_le_mul_of_nonneg_left (q51 hX) (by linarith)
lemma q109 {X: ℝ} (hX: 1≤ X) :
   ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2≤ 4*X*(Real.log X+1)^3:=by
 have h1:=q72 hX
 have hle: ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2 ≤
     X^(3/4:ℝ)*∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ)^(3/4:ℝ):=by
   rw [mul_sum]
   refine sum_le_sum fun n hn=>?_
   have hn1: (1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
   have hnX: (n:ℝ)≤ X:=(le_floor_iff (by linarith)).mp (mem_Icc.mp hn).2
   have hpow: (n:ℝ)^(3/4:ℝ)≤ X^(3/4:ℝ):=rpow_le_rpow (by linarith) hnX (by norm_num)
   rw [mul_div_assoc',le_div_iff₀ (by positivity),mul_comm (X^(3/4:ℝ))]
   exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
 calc ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2
    ≤ X^(3/4:ℝ)*(4*X^(1/4:ℝ)*(Real.log X+1)^3):=hle.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
   _ = 4*(X^(3/4:ℝ)*X^(1/4:ℝ))*(Real.log X+1)^3:=by ring
   _ = 4*X*(Real.log X+1)^3:=by rw [← rpow_add (by linarith)]; norm_num
lemma q110 {f:ℕ->ℂ} (hf: Summable (fun n=>‖f n‖)) (N:ℕ) (hN: 1≤ N) :
   Summable (fun j:ℕ=>‖∑ n∈Ioc (2^j*N) (2^(j+1)*N),f n‖) ∧
   (∑' n:ℕ,if N < n then f n else 0) =
     ∑' j:ℕ,∑ n∈Ioc (2^j*N) (2^(j+1)*N),f n:=by
 have hpart: ∀ (g:ℕ->ℝ) (J:ℕ),
     ∑ j∈range J,∑ n∈Ioc (2^j*N) (2^(j+1)*N),g n =
     ∑ n∈Ioc N (2^J*N),g n:=by
   intro g J
   induction J with
   | zero=>simp
   | succ J ih =>
     rw [sum_range_succ,ih]
     have hdisj: Disjoint (Ioc N (2^J*N)) (Ioc (2^J*N) (2^(J+1)*N)):=by
       rw [Finset.disjoint_left]
       intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; omega
     have hunion: Ioc N (2^J*N) ∪ Ioc (2^J*N) (2^(J+1)*N) =
         Ioc N (2^(J+1)*N):=by
       ext x; simp only [Finset.mem_union,mem_Ioc]
       have hle1: N≤ 2^J*N:=Nat.le_mul_of_pos_left N (by positivity)
       have hle2: 2^J*N≤ 2^(J+1)*N:=by rw [pow_succ]; nlinarith
       omega
     rw [← sum_union hdisj,hunion]
 have hpartC: ∀ J:ℕ,
     ∑ j∈range J,∑ n∈Ioc (2^j*N) (2^(j+1)*N),f n =
     ∑ n∈Ioc N (2^J*N),f n:=by
   intro J
   induction J with
   | zero=>simp
   | succ J ih =>
     rw [sum_range_succ,ih]
     have hdisj: Disjoint (Ioc N (2^J*N)) (Ioc (2^J*N) (2^(J+1)*N)):=by
       rw [Finset.disjoint_left]
       intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; omega
     have hunion: Ioc N (2^J*N) ∪ Ioc (2^J*N) (2^(J+1)*N) =
         Ioc N (2^(J+1)*N):=by
       ext x; simp only [Finset.mem_union,mem_Ioc]
       have hle1: N≤ 2^J*N:=Nat.le_mul_of_pos_left N (by positivity)
       have hle2: 2^J*N≤ 2^(J+1)*N:=by rw [pow_succ]; nlinarith
       omega
     rw [← sum_union hdisj,hunion]
 have hsum_norm_j: Summable (fun j:ℕ=>‖∑ n∈Ioc (2^j*N) (2^(j+1)*N),f n‖):=by
   refine summable_of_sum_range_le (fun _=>norm_nonneg _) (c:=∑' n:ℕ,‖f n‖) fun J=>?_
   calc ∑ j∈range J,‖∑ n∈Ioc (2^j*N) (2^(j+1)*N),f n‖
      ≤ ∑ j∈range J,∑ n∈Ioc (2^j*N) (2^(j+1)*N),‖f n‖:=sum_le_sum fun _ _=>norm_sum_le _ _
     _ = ∑ n∈Ioc N (2^J*N),‖f n‖:=hpart (fun n=>‖f n‖) J
     _ ≤ ∑' n:ℕ,‖f n‖:=hf.sum_le_tsum _ (fun _ _=>norm_nonneg _)
 refine ⟨hsum_norm_j,?_⟩
 have hsum_tail: Summable (fun n:ℕ=>if N < n then f n else 0) :=
   (Summable.of_norm hf).indicator {n: ℕ | N < n} |>.congr fun n=>by
     by_cases h: N < n <;> simp [Set.indicator,h]
 have hIoc_eq: ∀ M:ℕ,N≤ M ->
     ∑ n∈Ioc N M,f n=∑ n∈range (M+1),(if N < n then f n else 0):=by
   intro M hNM
   rw [← Finset.sum_filter]
   congr 1; ext n; simp only [mem_Ioc,mem_filter,Finset.mem_range]; omega
 have htend_M: Tendsto (fun J:ℕ=>2^J*N+1) atTop atTop:=by
   rw [tendsto_atTop_atTop]
   intro b
   refine ⟨b,fun J hJ=>?_⟩
   have h2: J < 2^J:=Nat.lt_two_pow_self
   nlinarith
 have htend: Tendsto (fun J: ℕ =>
     ∑ j∈range J,∑ n∈Ioc (2^j*N) (2^(j+1)*N),f n)
     atTop (𝓝 (∑' n:ℕ,if N < n then f n else 0)):=by
   refine (hsum_tail.hasSum.tendsto_sum_nat.comp htend_M).congr fun J=>?_
   rw [Function.comp_apply,hpartC J,hIoc_eq (2^J*N) (Nat.le_mul_of_pos_left N (by positivity))]
 exact (HasSum.tsum_eq ((hasSum_iff_tendsto_nat_of_summable_norm hsum_norm_j).mpr htend)).symm
lemma q111 {f:ℕ->ℂ} (hf: Summable f) (hf0: f 0=0) (N:ℕ) :
   ∑' n:ℕ,f n=(∑ n∈Icc 1 N,f n)+∑' n:ℕ,if N < n then f n else 0:=by
 have hsplit:=hf.sum_add_tsum_nat_add (N+1)
 have hhead: ∑ n∈range (N+1),f n=∑ n∈Icc 1 N,f n:=by
   rw [Finset.sum_range_succ',hf0,add_zero]
   refine Finset.sum_nbij' (·+1) (· - 1) ?_ ?_ ?_ ?_ ?_
   · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
   · intro x hx; simp only [Finset.mem_range,mem_Icc] at hx ⊢; omega
   · intro x _; omega
   · intro x hx; simp only [mem_Icc] at hx; omega
   · intro _ _; rfl
 have htail: ∑' n:ℕ,f (n+(N+1))=∑' n:ℕ,if N < n then f n else 0:=by
   have hsum_ind: Summable (fun n:ℕ=>if N < n then f n else 0) :=
     (hf.indicator {n: ℕ | N < n}).congr fun n=>by
       by_cases h: N < n <;> simp [Set.indicator,h]
   have h1:=hsum_ind.sum_add_tsum_nat_add (N+1)
   have hzero: ∑ n∈range (N+1),(if N < n then f n else 0)=0:=Finset.sum_eq_zero fun n hn=>if_neg (by simp only [Finset.mem_range] at hn; omega)
   rw [hzero,zero_add] at h1
   rw [← h1]
   congr 1; ext n; rw [if_pos (by omega)]
 rw [← hsplit,hhead,htail]
lemma q112 (k:ℕ) (hk: k=1∨k=2) {σ t: ℝ}
   (hσ: σ∈Set.Icc (3/8:ℝ) (1/2)) (ht: 200≤ t) :
   let s:ℂ:=(σ:ℂ)+(t:ℂ)*I
   Summable (fun n:ℕ=>‖(q84 k n/(n:ℂ)^s)*q83 k n s‖):=by
 dsimp only
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨C4,hC4,hW4⟩:=q95 k hk2 4 (Or.inr rfl)
 have hsum2: Summable (fun n:ℕ=>(2*C4*t^(2*(k:ℝ)))*((n:ℝ)^(2:ℝ))⁻¹):=(Real.summable_nat_rpow_inv.mpr (by norm_num: (1:ℝ) < 2)).mul_left _
 refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) hsum2
 by_cases hn: n=0
 · subst hn; simp [q85]
 · have hn1: 1≤ n:=Nat.pos_of_ne_zero hn
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
   rw [(q91 k n hk2 hn1 hσ (t:=t) (by linarith)).1,norm_mul,norm_div,
     show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,
     norm_cpow_eq_rpow_re_of_pos hn_pos,show s.re=σ by simp [s]]
   have hW:=hW4 n hn1 σ hσ t (by linarith)
   have hpow4: (t^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)=t^(2*(k:ℝ))/(n:ℝ)^(4:ℝ):=by
     rw [div_rpow (by positivity) hn_pos.le,← rpow_mul (by linarith)]
     congr 2; ring
   rw [hpow4] at hW
   have hc_le: ‖q84 k n‖≤ 2*(n:ℝ)^(1/2:ℝ):=by
     rcases hk with rfl | rfl
     · simp only [q84,↓reduceIte,hn,norm_one]
       have: (1:ℝ)≤ (n:ℝ)^(1/2:ℝ):=one_le_rpow (by exact_mod_cast hn1) (by norm_num)
       linarith
     · simp only [q84,show (2:ℕ)≠1 by decide,↓reduceIte,Complex.norm_natCast]
       rw [← Real.sqrt_eq_rpow]; exact q62 n
   have hden_le: (n:ℝ)^(1/2:ℝ)/(n:ℝ)^σ / (n:ℝ)^(4:ℝ)≤ ((n:ℝ)^(2:ℝ))⁻¹:=by
     rw [div_div,← rpow_add hn_pos,← Real.rpow_sub hn_pos,← rpow_neg hn_pos.le]
     exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith [hσ.1])
   calc ‖q84 k n‖ / (n:ℝ)^σ*‖q82 k n 4 s‖
      ≤ (2*(n:ℝ)^(1/2:ℝ))/(n:ℝ)^σ*(C4*(t^(2*(k:ℝ))/(n:ℝ)^(4:ℝ))):=by gcongr
     _ = (2*C4*t^(2*(k:ℝ)))*((n:ℝ)^(1/2:ℝ)/(n:ℝ)^σ / (n:ℝ)^(4:ℝ)):=by ring
     _ ≤ (2*C4*t^(2*(k:ℝ)))*((n:ℝ)^(2:ℝ))⁻¹:=by gcongr
lemma q113 (j:ℕ): ((j:ℝ)+2)≤ 2*(2:ℝ)^j:=by
 have h: j+1≤ 2^j:=Nat.lt_two_pow_self
 have hr: (j:ℝ)+1≤ (2:ℝ)^j:=by exact_mod_cast h
 have h1: (1:ℝ)≤ (2:ℝ)^j:=one_le_pow₀ (by norm_num)
 linarith
lemma q114 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ t:ℝ,200≤ t ->
     ‖q81 k ((σ:ℂ)+(t:ℂ)*I)‖ ≤
       C*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨Cm,hCm,hWm⟩:=q95 k hk2 (-1/4) (Or.inl rfl)
 obtain ⟨C4,hC4,hW4⟩:=q95 k hk2 4 (Or.inr rfl)
 refine ⟨4*(1+Cm)+512*C4,by positivity,fun σ hσ t ht=>?_⟩
 set s:ℂ:=(σ:ℂ)+(t:ℂ)*I
 have hX_ge: 1≤ t^((k:ℝ)/2):=one_le_rpow (by linarith) (by positivity)
 let N:ℕ:=⌊t^((k:ℝ)/2)⌋₊
 have hN1: 1≤ N:=q48 hX_ge
 have hN_ge: t^((k:ℝ)/2)/2≤ (N:ℝ):=by
   have h1: t^((k:ℝ)/2) < (N:ℝ)+1:=lt_floor_add_one _
   have h2: (1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN1
   linarith
 have hN_le: (N:ℝ)≤ t^((k:ℝ)/2):=floor_le (by positivity)
 let term:ℕ->ℂ:=fun n=>(q84 k n/(n:ℂ)^s)*q83 k n s
 have hterm_norm: Summable (fun n=>‖term n‖):=q112 k hk hσ ht
 have hterm0: term 0=0:=by simp [term,q85]
 have hsplit: q81 k s=(∑ n∈Icc 1 N,term n)+∑' n:ℕ,if N < n then term n else 0:=by
   rw [q90 k hk hσ (by linarith)]
   exact q111 (Summable.of_norm hterm_norm) hterm0 N
 have hhead: ‖∑ n∈Icc 1 N,term n‖ ≤
     4*(1+Cm)*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by
   have hterm_le: ∀ n∈Icc 1 N,
       ‖term n‖≤ (1+Cm)*(‖q84 k n‖*(n:ℝ)^(-σ)):=by
     intro n hn
     have hn1: 1≤ n:=(mem_Icc.mp hn).1
     have hnN: (n:ℝ)≤ t^((k:ℝ)/2):=(le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have hsh:=(q91 k n hk2 hn1 hσ (t:=t) (by linarith)).2
     have hW_le: ‖q83 k n s‖≤ 1+Cm:=by
       rw [hsh]
       have h1:=hWm n hn1 σ hσ t (by linarith)
       have hratio: (t^((k:ℝ)/2)/(n:ℝ))^(-1/4:ℝ)≤ 1:=by
         rw [show (-1/4:ℝ)=-(1/4:ℝ) by ring,rpow_neg (by positivity)]
         exact inv_le_one_of_one_le₀ (one_le_rpow ((one_le_div hn_pos).mpr hnN) (by norm_num))
       calc ‖(1:ℂ)+q82 k n (-1/4) s‖
          ≤ ‖(1:ℂ)‖+‖q82 k n (-1/4) s‖:=norm_add_le _ _
         _ ≤ 1+Cm*1:=by rw [norm_one]; exact add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left hratio hCm.le))
         _ = 1+Cm:=by ring
     dsimp [term]
     rw [norm_mul,norm_div,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,
       norm_cpow_eq_rpow_re_of_pos hn_pos,show s.re=σ by simp [s],
       div_eq_mul_inv,← rpow_neg hn_pos.le]
     calc ‖q84 k n‖*(n:ℝ)^(-σ)*‖q83 k n s‖
        ≤ ‖q84 k n‖*(n:ℝ)^(-σ)*(1+Cm):=mul_le_mul_of_nonneg_left hW_le (by positivity)
       _ = (1+Cm)*(‖q84 k n‖*(n:ℝ)^(-σ)):=by ring
   have hsum_dir: ∑ n∈Icc 1 N,‖q84 k n‖*(n:ℝ)^(-σ) ≤
       2*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by
     have h1s_le: 1/(1 - σ)≤ 2:=by rw [div_le_iff₀ (by linarith [hσ.2])]; linarith [hσ.2]
     rcases hk with rfl | rfl
     · simp only [cast_one,one_mul,tsub_self,pow_zero,mul_one]
       have heq: ∑ n∈Icc 1 N,‖q84 1 n‖*(n:ℝ)^(-σ) =
           ∑ n∈Icc 1 N,(n:ℝ)^(-σ) :=
         sum_congr rfl fun n hn=>by
           have hn0: n≠0:=by have:=(mem_Icc.mp hn).1; omega
           simp [q84,hn0]
       rw [heq]
       have hle:=q70 (α:=σ) (by linarith [hσ.1]) (by linarith [hσ.2]) hX_ge
       rw [← rpow_mul (by linarith)] at hle
       have hexp: ((1:ℕ):ℝ)/2*(1 - σ)=(1 - σ)/2:=by norm_num; ring
       rw [hexp] at hle
       exact hle.trans (mul_le_mul_of_nonneg_right h1s_le (by positivity))
     · have heq: ∑ n∈Icc 1 N,‖q84 2 n‖*(n:ℝ)^(-σ) =
           ∑ n∈Icc 1 N,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) :=
         sum_congr rfl fun n _=>by simp [q84]
       rw [heq]
       have hX2: t^((2:ℝ)/2)=t:=by norm_num
       have hN_eq: N=⌊t⌋₊:=by dsimp [N]; rw [hX2]
       rw [hN_eq]
       have hle:=q71 (σ:=σ) (by linarith [hσ.1]) (by linarith [hσ.2]) (by linarith: 1≤ t)
       have hpow: t^((2:ℕ)*(1 - σ)/2:ℝ)=t^(1 - σ):=by congr 1; push_cast; ring
       rw [hpow]
       simp only [show 2 - 1=1 by decide,pow_one]
       have hnn: 0≤ t^(1 - σ)*(Real.log t+1):=mul_nonneg (by positivity) (by linarith [log_nonneg (by linarith: (1:ℝ)≤ t)])
       exact hle.trans (by nlinarith [h1s_le,hnn])
   calc ‖∑ n∈Icc 1 N,term n‖
      ≤ ∑ n∈Icc 1 N,‖term n‖:=norm_sum_le _ _
     _ ≤ ∑ n∈Icc 1 N,(1+Cm)*(‖q84 k n‖*(n:ℝ)^(-σ)):=sum_le_sum hterm_le
     _ = (1+Cm)*∑ n∈Icc 1 N,‖q84 k n‖*(n:ℝ)^(-σ):=(mul_sum _ _ _).symm
     _ ≤ (1+Cm)*(2*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1)):=mul_le_mul_of_nonneg_left hsum_dir (by positivity)
     _ ≤ 4*(1+Cm)*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by
         have hnn: 0≤ (1+Cm)*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=mul_nonneg (by positivity) (pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ t)]) _)
         nlinarith
 have htail: ‖∑' n:ℕ,if N < n then term n else 0‖ ≤
     512*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by
   obtain ⟨hsum_j,hdyad⟩:=q110 hterm_norm N hN1
   rw [hdyad]
   have hblock: ∀ j:ℕ,‖∑ n∈Ioc (2^j*N) (2^(j+1)*N),term n‖ ≤
       (256*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1))*(1/2:ℝ)^j:=by
     intro j
     let M:ℕ:=2^j*N
     have hM_ge1: (1:ℝ)≤ (M:ℝ):=by exact_mod_cast Nat.mul_pos (by positivity) hN1
     have hM_pos: (0:ℝ) < M:=by linarith
     have hM_ge_t: (2:ℝ)^j*(t^((k:ℝ)/2)/2)≤ (M:ℝ):=by
       dsimp [M]; push_cast
       exact mul_le_mul_of_nonneg_left hN_ge (by positivity)
     have hterm_b: ∀ n∈Ioc M (2*M),
         ‖term n‖≤ C4*t^(2*(k:ℝ))*(M:ℝ)^(-(4+σ))*‖q84 k n‖:=by
       intro n hn
       have hnM: M < n:=(mem_Ioc.mp hn).1
       have hn1: 1≤ n:=by have: 1≤ M:=Nat.mul_pos (by positivity) hN1; omega
       have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
       have hMn: (M:ℝ)≤ (n:ℝ):=by exact_mod_cast hnM.le
       have hsh:=(q91 k n hk2 hn1 hσ (t:=t) (by linarith)).1
       have hW:=hW4 n hn1 σ hσ t (by linarith)
       have hpow4: (t^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)=t^(2*(k:ℝ))/(n:ℝ)^(4:ℝ):=by rw [div_rpow (by positivity) hn_pos.le,← rpow_mul (by linarith)]; congr 2; ring
       rw [hpow4] at hW
       have hden: ((n:ℝ)^σ)⁻¹*((n:ℝ)^(4:ℝ))⁻¹≤ (M:ℝ)^(-(4+σ)):=by
         rw [← rpow_neg hn_pos.le,← rpow_neg hn_pos.le,← rpow_add hn_pos,show -σ+-(4:ℝ)=-(4+σ) by ring,rpow_neg hn_pos.le,rpow_neg hM_pos.le]
         exact inv_anti₀ (by positivity) (rpow_le_rpow hM_pos.le hMn (by linarith [hσ.1]))
       dsimp [term]
       rw [hsh,norm_mul,norm_div,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,norm_cpow_eq_rpow_re_of_pos hn_pos,show s.re=σ by simp [s]]
       calc ‖q84 k n‖ / (n:ℝ)^σ*‖q82 k n 4 s‖
          ≤ ‖q84 k n‖ / (n:ℝ)^σ*(C4*(t^(2*(k:ℝ))/(n:ℝ)^(4:ℝ))):=by gcongr
         _ = C4*t^(2*(k:ℝ))*(((n:ℝ)^σ)⁻¹*((n:ℝ)^(4:ℝ))⁻¹)*‖q84 k n‖:=by ring
         _ ≤ C4*t^(2*(k:ℝ))*(M:ℝ)^(-(4+σ))*‖q84 k n‖:=by gcongr
     have hIoc_eq: Ioc (2^j*N) (2^(j+1)*N)=Ioc M (2*M):=by dsimp [M]; rw [pow_succ]; ring_nf
     rw [hIoc_eq]
     have hsum_dir_b: ∑ n∈Ioc M (2*M),‖q84 k n‖ ≤
         2*(M:ℝ)*(((j:ℝ)+2)*(Real.log t+1))^(k - 1):=by
       have hsub: Ioc M (2*M) ⊆ Icc 1 (2*M):=fun n hn=>by
         simp only [mem_Ioc,mem_Icc] at hn ⊢
         have: 1≤ M:=Nat.mul_pos (by positivity) hN1; omega
       rcases hk with rfl | rfl
       · simp only [tsub_self,pow_zero,mul_one]
         have hle1: ∑ n∈Ioc M (2*M),‖q84 1 n‖≤ ∑ _n∈Ioc M (2*M),(1:ℝ):=by
           refine sum_le_sum fun n hn=>?_
           have hn0: n≠0:=by have:=(mem_Ioc.mp hn).1; omega
           simp [q84,hn0]
         rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one] at hle1
         have hcard: ((2*M - M:ℕ):ℝ)=(M:ℝ):=by
           have: 2*M - M=M:=by omega
           rw [this]
         rw [hcard] at hle1; linarith
       · simp only [show 2 - 1=1 by decide,pow_one]
         have h2M_ge: (1:ℝ)≤ ((2*M:ℕ):ℝ):=by
           have: 1≤ M:=Nat.mul_pos (by positivity) hN1; exact_mod_cast (show 1≤ 2*M by omega)
         have hfl: ⌊((2*M:ℕ):ℝ)⌋₊=2*M:=Nat.floor_natCast (2*M)
         have hle1: ∑ n∈Ioc M (2*M),‖q84 2 n‖ ≤
             ∑ n∈Icc 1 ⌊((2*M:ℕ):ℝ)⌋₊,(n.divisors.card:ℝ):=by
           rw [hfl]
           refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>norm_nonneg _).trans_eq ?_
           exact sum_congr rfl fun n _=>by simp [q84]
         have hlog_2M: Real.log ((2*M:ℕ):ℝ)+1≤ ((j:ℝ)+2)*(Real.log t+1):=by
           have h2M_le: ((2*M:ℕ):ℝ)≤ (2:ℝ)^(j+1)*t:=by
             have hN_t: (N:ℝ)≤ t:=by
               have hX2: t^((2:ℕ)/2:ℝ)=t:=by norm_num
               rwa [hX2] at hN_le
             calc ((2*M:ℕ):ℝ)=(2:ℝ)^(j+1)*(N:ℝ):=by dsimp [M]; push_cast; rw [pow_succ]; ring
               _ ≤ (2:ℝ)^(j+1)*t:=mul_le_mul_of_nonneg_left hN_t (by positivity)
           have hlog_le: Real.log ((2*M:ℕ):ℝ)≤ ((j:ℝ)+1)*Real.log 2+Real.log t:=by
             calc Real.log ((2*M:ℕ):ℝ)≤ Real.log ((2:ℝ)^(j+1)*t) :=
                   log_le_log (by linarith) h2M_le
               _ = ((j+1:ℕ):ℝ)*Real.log 2+Real.log t:=by rw [Real.log_mul (by positivity) (by linarith),log_pow]
               _ = ((j:ℝ)+1)*Real.log 2+Real.log t:=by push_cast; ring
           have hlog2: Real.log 2≤ 1:=by
             have h:=log_le_sub_one_of_pos (by norm_num: (0:ℝ) < 2); linarith
           have hlogt: 0≤ Real.log t:=log_nonneg (by linarith)
           nlinarith [cast_nonneg (α:=ℝ) j]
         calc ∑ n∈Ioc M (2*M),‖q84 2 n‖
            ≤ ((2*M:ℕ):ℝ)*(Real.log ((2*M:ℕ):ℝ)+1):=hle1.trans (q108 h2M_ge)
           _ ≤ ((2*M:ℕ):ℝ)*(((j:ℝ)+2)*(Real.log t+1)):=mul_le_mul_of_nonneg_left hlog_2M (by positivity)
           _ = 2*(M:ℝ)*(((j:ℝ)+2)*(Real.log t+1)):=by push_cast; ring
     have hM_pow: (M:ℝ)^(-(4+σ))*(M:ℝ) ≤
         16*(1/8:ℝ)^j*t^(-(k:ℝ)*(3+σ)/2):=by
       have hcomb: (M:ℝ)^(-(4+σ))*(M:ℝ)=(M:ℝ)^(-(3+σ)):=by
         calc (M:ℝ)^(-(4+σ))*(M:ℝ)=(M:ℝ)^(-(4+σ))*(M:ℝ)^(1:ℝ):=by rw [rpow_one]
           _ = (M:ℝ)^(-(3+σ)):=by rw [← rpow_add hM_pos]; congr 1; ring
       rw [hcomb,rpow_neg hM_pos.le]
       have hbase_pos: 0 < (2:ℝ)^j*(t^((k:ℝ)/2)/2):=by positivity
       have h1: ((M:ℝ)^(3+σ))⁻¹≤ (((2:ℝ)^j*(t^((k:ℝ)/2)/2))^(3+σ))⁻¹:=inv_anti₀ (by positivity) (rpow_le_rpow hbase_pos.le hM_ge_t (by linarith [hσ.1]))
       have h2: (((2:ℝ)^j*(t^((k:ℝ)/2)/2))^(3+σ))⁻¹ =
           ((2:ℝ)^j)^(-(3+σ))*(2:ℝ)^(3+σ)*t^(-(k:ℝ)*(3+σ)/2):=by
         rw [mul_rpow (by positivity) (by positivity),
           div_rpow (by positivity) (by norm_num),
           ← rpow_mul (by linarith),mul_inv,div_eq_mul_inv,mul_inv,inv_inv,
           ← rpow_neg (by positivity),← rpow_neg (by linarith)]
         have hexp: -((k:ℝ)/2*(3+σ))=-(k:ℝ)*(3+σ)/2:=by ring
         rw [hexp]; ring
       have h2j: ((2:ℝ)^j)^(-(3+σ))≤ (1/8:ℝ)^j:=by
         rw [rpow_neg (by positivity),← rpow_natCast (2:ℝ) j,← rpow_mul (by norm_num)]
         have h8: (1/8:ℝ)^j=((2:ℝ)^((j:ℝ)*3))⁻¹:=by
           rw [one_div,inv_pow,← rpow_natCast (8:ℝ) j,show (8:ℝ)=(2:ℝ)^(3:ℝ) by norm_num,← rpow_mul (by norm_num)]
           congr 2; ring
         rw [h8]
         exact inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le (by norm_num)
           (by nlinarith [cast_nonneg (α:=ℝ) j,hσ.1]))
       have h2c: (2:ℝ)^(3+σ)≤ 16:=by
         have: (2:ℝ)^(3+σ)≤ (2:ℝ)^(4:ℝ):=rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ.2])
         norm_num at this; exact this
       calc ((M:ℝ)^(3+σ))⁻¹
          ≤ ((2:ℝ)^j)^(-(3+σ))*(2:ℝ)^(3+σ)*t^(-(k:ℝ)*(3+σ)/2):=h1.trans_eq h2
         _ ≤ (1/8:ℝ)^j*16*t^(-(k:ℝ)*(3+σ)/2):=by gcongr
         _ = 16*(1/8:ℝ)^j*t^(-(k:ℝ)*(3+σ)/2):=by ring
     have hj_pow: ((j:ℝ)+2)^(k - 1)*(1/8:ℝ)^j≤ 2*(1/2:ℝ)^j:=by
       rcases hk with rfl | rfl
       · simp only [tsub_self,pow_zero,one_mul]
         have h1: (1/8:ℝ)^j≤ (1/2:ℝ)^j:=pow_le_pow_left₀ (by norm_num) (by norm_num) j
         linarith [pow_nonneg (by norm_num: (0:ℝ)≤ 1/2) j]
       · simp only [show 2 - 1=1 by decide,pow_one]
         calc ((j:ℝ)+2)*(1/8:ℝ)^j
            ≤ (2*(2:ℝ)^j)*(1/8:ℝ)^j:=mul_le_mul_of_nonneg_right (q113 j) (by positivity)
           _ = 2*((2:ℝ)*(1/8:ℝ))^j:=by rw [mul_assoc,← mul_pow]
           _ ≤ 2*(1/2:ℝ)^j:=by gcongr; norm_num
     have ht_exp: t^(2*(k:ℝ))*t^(-(k:ℝ)*(3+σ)/2)=t^((k:ℝ)*(1 - σ)/2):=by rw [← rpow_add (by linarith)]; congr 1; ring
     calc ‖∑ n∈Ioc M (2*M),term n‖
        ≤ ∑ n∈Ioc M (2*M),‖term n‖:=norm_sum_le _ _
       _ ≤ ∑ n∈Ioc M (2*M),C4*t^(2*(k:ℝ))*(M:ℝ)^(-(4+σ))*‖q84 k n‖:=sum_le_sum hterm_b
       _ = C4*t^(2*(k:ℝ))*(M:ℝ)^(-(4+σ))*∑ n∈Ioc M (2*M),‖q84 k n‖:=(mul_sum _ _ _).symm
       _ ≤ C4*t^(2*(k:ℝ))*(M:ℝ)^(-(4+σ))*(2*(M:ℝ)*(((j:ℝ)+2)*(Real.log t+1))^(k - 1)):=by gcongr
       _ = 2*C4*t^(2*(k:ℝ))*((M:ℝ)^(-(4+σ))*(M:ℝ))*((j:ℝ)+2)^(k - 1)*(Real.log t+1)^(k - 1):=by rw [mul_pow]; ring
       _ ≤ 2*C4*t^(2*(k:ℝ))*(16*(1/8:ℝ)^j*t^(-(k:ℝ)*(3+σ)/2)) *
             ((j:ℝ)+2)^(k - 1)*(Real.log t+1)^(k - 1):=by
           have hlog_nn: 0≤ (Real.log t+1)^(k - 1):=pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ t)]) _
           gcongr
       _ = 32*C4*(t^(2*(k:ℝ))*t^(-(k:ℝ)*(3+σ)/2))*(((j:ℝ)+2)^(k - 1)*(1/8:ℝ)^j)*(Real.log t+1)^(k - 1):=by ring
       _ ≤ 32*C4*t^((k:ℝ)*(1 - σ)/2)*(2*(1/2:ℝ)^j)*(Real.log t+1)^(k - 1):=by
           rw [ht_exp]
           have hlog_nn: 0≤ (Real.log t+1)^(k - 1):=pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ t)]) _
           gcongr
       _ ≤ (256*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1))*(1/2:ℝ)^j:=by
           have hnn: 0≤ C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1)*(1/2:ℝ)^j :=
             mul_nonneg (mul_nonneg (by positivity)
               (pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ t)]) _)) (by positivity)
           nlinarith
   have hgeom: Summable (fun j: ℕ =>
       (256*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1))*(1/2:ℝ)^j) :=
     summable_geometric_two.mul_left _
   calc ‖∑' j:ℕ,∑ n∈Ioc (2^j*N) (2^(j+1)*N),term n‖
      ≤ ∑' j:ℕ,‖∑ n∈Ioc (2^j*N) (2^(j+1)*N),term n‖:=norm_tsum_le_tsum_norm hsum_j
     _ ≤ ∑' j:ℕ,(256*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1))*(1/2:ℝ)^j:=Summable.tsum_le_tsum hblock hsum_j hgeom
     _ = (256*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1))*∑' j:ℕ,(1/2:ℝ)^j:=tsum_mul_left
     _ = 512*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by rw [tsum_geometric_two]; ring
 rw [hsplit]
 calc ‖(∑ n∈Icc 1 N,term n)+∑' n:ℕ,if N < n then term n else 0‖
    ≤ ‖∑ n∈Icc 1 N,term n‖+‖∑' n:ℕ,if N < n then term n else 0‖:=norm_add_le _ _
   _ ≤ 4*(1+Cm)*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1)+512*C4*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=add_le_add hhead htail
   _ = (4*(1+Cm)+512*C4)*t^((k:ℝ)*(1 - σ)/2)*(Real.log t+1)^(k - 1):=by ring
lemma q115 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ T:ℝ,200≤ T ->
     let N:ℕ:=⌊T^((k:ℝ)/2)⌋₊
     ∫ t in T..(2*T),
       ‖∑' n:ℕ,if N < n then
         (q84 k n/(n:ℂ)^((σ:ℂ)+(t:ℂ)*I))*q83 k n ((σ:ℂ)+(t:ℂ)*I) else 0‖^2 ≤
       C*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨C4,hC4,hW4⟩:=q99 k hk2 4 (Or.inr rfl)
 refine ⟨2^40*C4^2,by positivity,fun σ hσ T hT=>?_⟩
 dsimp only
 have hT_le: T≤ 2*T:=by linarith
 have hX_ge: 1≤ T^((k:ℝ)/2):=one_le_rpow (by linarith) (by positivity)
 let N:ℕ:=⌊T^((k:ℝ)/2)⌋₊
 have hN1: 1≤ N:=q48 hX_ge
 have hN_ge: T^((k:ℝ)/2)/2≤ (N:ℝ):=by
   have h1: T^((k:ℝ)/2) < (N:ℝ)+1:=lt_floor_add_one _
   have h2: (1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN1
   linarith
 have hN_le: (N:ℝ)≤ T^((k:ℝ)/2):=floor_le (by positivity)
 let block:ℕ->ℝ->ℂ:=fun j t =>
   ∑ n∈Ioc (2^j*N) (2^(j+1)*N),
     (q84 k n/(n:ℂ)^((σ:ℂ)+(t:ℂ)*I))*q83 k n ((σ:ℂ)+(t:ℂ)*I)
 let tail:ℝ->ℂ:=fun t =>
   ∑' n:ℕ,if N < n then
     (q84 k n/(n:ℂ)^((σ:ℂ)+(t:ℂ)*I))*q83 k n ((σ:ℂ)+(t:ℂ)*I) else 0
 have htail_cont: ContinuousOn tail (Set.Icc T (2*T)):=by
   have heq: Set.EqOn tail (fun t=>q81 k ((σ:ℂ)+(t:ℂ)*I) -
       ∑ n∈Icc 1 N,(q84 k n/(n:ℂ)^((σ:ℂ)+(t:ℂ)*I))*q83 k n ((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)):=by
     intro t ht
     have hterm:=q112 k hk hσ (t:=t) (by linarith [ht.1])
     have hsp:=q111 (Summable.of_norm hterm) (by simp [q85]) N
     have hafe:=q90 k hk hσ (t:=t) (by linarith [ht.1])
     dsimp only [tail]
     rw [hafe,hsp]
     ring
   have hafe_c: ContinuousOn (fun t:ℝ=>q81 k ((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
     (q105 k hk2).continuousOn.comp (by fun_prop) fun t ht=>q102 hσ (by linarith [ht.1])
   have hhead_c: ContinuousOn (fun t:ℝ=>∑ n∈Icc 1 N,
       (q84 k n/(n:ℂ)^((σ:ℂ)+(t:ℂ)*I))*q83 k n ((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)):=by
     refine continuousOn_finsetSum _ fun n hn=>?_
     have hn1: 1≤ n:=(mem_Icc.mp hn).1
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have hcpow_c: ContinuousOn (fun t:ℝ=>(n:ℂ)^((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)):=by
       have hslit: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hn_pos)
       intro t _
       exact (ContinuousAt.cpow continuousAt_const (by fun_prop) hslit).continuousWithinAt
     have hne: ∀ t∈Set.Icc T (2*T),(n:ℂ)^((σ:ℂ)+(t:ℂ)*I)≠0:=fun t _=>cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn_pos.ne'))
     have hW_c: ContinuousOn (fun t:ℝ=>q83 k n ((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
       (q106 k n hk2 hn1 2 (by norm_num) (by norm_num)).continuousOn.comp
         (by fun_prop) fun t ht=>q102 hσ (by linarith [ht.1])
     exact (continuousOn_const.div hcpow_c hne).mul hW_c
   exact (hafe_c.sub hhead_c).congr heq
 have hblock_L2: ∀ j:ℕ,
     ∫ t in T..(2*T),‖block j t‖^2 ≤
       (2^36*C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1))*(1/4:ℝ)^j:=by
   intro j
   let S: Finset ℕ:=Ioc (2^j*N) (2^(j+1)*N)
   let M:ℕ:=2^j*N
   have hM1: 1≤ M:=Nat.mul_pos (by positivity) hN1
   have hM_pos: (0:ℝ) < M:=by exact_mod_cast hM1
   have hS1: ∀ n∈S,1≤ n:=fun n hn=>by have:=(mem_Ioc.mp hn).1; omega
   let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^σ:ℝ):ℂ)
   let w:ℕ->ℝ->ℂ:=fun n t=>q82 k n 4 ((σ:ℂ)+(t:ℂ)*I)
   let w':ℕ->ℝ->ℂ:=fun n t=>deriv (w n) t
   let B:ℕ->ℝ:=fun n=>C4*((2*T)^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)
   have hblock_eq: ∀ t∈Set.Icc T (2*T),
       block j t=∑ n∈S,c_coeff n*w n t*(n:ℂ)^(-(t:ℂ)*I):=by
     intro t ht
     refine sum_congr rfl fun n hn=>?_
     have hn1: 1≤ n:=hS1 n hn
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
     rw [(q91 k n hk2 hn1 hσ (t:=t) (by linarith [ht.1])).1]
     dsimp only [c_coeff,w]
     have hcpow: (n:ℂ)^((σ:ℂ)+(t:ℂ)*I) =
         (((n:ℝ)^σ:ℝ):ℂ)*(n:ℂ)^((t:ℂ)*I):=by
       rw [cpow_add _ _ hn0,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,ofReal_cpow hn_pos.le]
     have hinv: ((n:ℂ)^((t:ℂ)*I))⁻¹=(n:ℂ)^(-(t:ℂ)*I):=by rw [← cpow_neg]; congr 1; ring
     rw [hcpow,div_mul_eq_div_div,div_eq_mul_inv (q84 k n/_),hinv]
     ring
   have hmvt:=q44 (T:=T) (by linarith) S hS1 c_coeff w w' B
     (fun n _=>by positivity)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,_⟩:=hW4 n (hS1 n hn) σ hσ t (by linarith [ht.1])
       rwa [← hD.deriv] at hD)
     (fun n hn=>q107 k n hk2 (hS1 n hn) 4 (by norm_num) (by norm_num) hσ (T:=T) (by linarith))
     (fun n hn=>by
       obtain ⟨h1,_⟩:=hW4 n (hS1 n hn) σ hσ T (by linarith)
       refine h1.trans ?_
       dsimp [B]
       have hT2: T≤ 2*T:=by linarith
       gcongr)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,hDle⟩:=hW4 n (hS1 n hn) σ hσ t (by linarith [ht.1])
       dsimp [w']; rw [hD.deriv]
       refine hDle.trans ?_
       dsimp [B]
       have ht_pos: 0 < t:=by linarith [ht.1]
       have ht2: t≤ 2*T:=ht.2
       have h1: C4/t≤ C4/T:=div_le_div_of_nonneg_left hC4.le (by linarith) ht.1
       have h2: (t^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)≤ ((2*T)^((k:ℝ)/2)/(n:ℝ))^(4:ℝ):=by gcongr
       calc C4/t*(t^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)
          ≤ C4/T*((2*T)^((k:ℝ)/2)/(n:ℝ))^(4:ℝ):=mul_le_mul h1 h2 (by positivity) (by positivity)
         _ = C4*((2*T)^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)/T:=by ring)
   have hint_eq: ∫ t in T..(2*T),‖block j t‖^2 =
       ∫ t in T..(2*T),‖∑ n∈S,c_coeff n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2 :=
     intervalIntegral.integral_congr fun t ht=>by rw [Set.uIcc_of_le hT_le] at ht; rw [hblock_eq t ht]
   rw [hint_eq]
   have hM_ge_T: (2:ℝ)^j*(T^((k:ℝ)/2)/2)≤ (M:ℝ):=by dsimp [M]; push_cast; exact mul_le_mul_of_nonneg_left hN_ge (by positivity)
   have hS_eq: S=Ioc M (2*M):=by dsimp [S,M]; rw [pow_succ]; ring_nf
   have hTn_le: ∀ n∈S,T+(n:ℝ)≤ 4*(2:ℝ)^j*T:=by
     intro n hn
     have hn_le: n≤ 2^(j+1)*N:=(mem_Ioc.mp hn).2
     have hn_r: (n:ℝ)≤ (2:ℝ)^(j+1)*T:=by
       have h1: (n:ℝ)≤ ((2^(j+1)*N:ℕ):ℝ):=by exact_mod_cast hn_le
       push_cast at h1
       have hNT: (N:ℝ)≤ T:=hN_le.trans (by
         rcases hk with rfl | rfl
         · exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num) |>.trans_eq (rpow_one T)
         · norm_num)
       exact h1.trans (mul_le_mul_of_nonneg_left hNT (by positivity))
     have h2j: (1:ℝ)≤ (2:ℝ)^j:=one_le_pow₀ (by norm_num)
     rw [pow_succ] at hn_r
     nlinarith
   have hterm_s: ∀ n∈S,‖c_coeff n‖^2*(B n)^2*(T+(n:ℝ)) ≤
       (1024*C4^2*T^(4*(k:ℝ))*(4*(2:ℝ)^j*T)*(M:ℝ)^(-(8+2*σ)))*‖q84 k n‖^2:=by
     intro n hn
     have hn1: 1≤ n:=hS1 n hn
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have hMn: (M:ℝ)≤ (n:ℝ):=by exact_mod_cast (mem_Ioc.mp hn).1.le
     have hc_norm: ‖c_coeff n‖^2=‖q84 k n‖^2*(n:ℝ)^(-(2*σ)):=by
       dsimp [c_coeff]
       rw [norm_div,norm_real,norm_of_nonneg (by positivity),div_pow,
         ← rpow_natCast ((n:ℝ)^σ) 2,← rpow_mul hn_pos.le,
         div_eq_mul_inv,← rpow_neg hn_pos.le]
       congr 2; push_cast; ring
     have hB_sq: (B n)^2≤ 1024*C4^2*T^(4*(k:ℝ))*(n:ℝ)^(-(8:ℝ)):=by
       dsimp [B]
       rw [mul_pow,← rpow_natCast (((2*T)^((k:ℝ)/2)/(n:ℝ))^(4:ℝ)) 2,
         ← rpow_mul (by positivity),
         div_rpow (by positivity) hn_pos.le,← rpow_mul (by linarith),
         mul_rpow (by norm_num) (by linarith),div_eq_mul_inv,← rpow_neg hn_pos.le]
       have he1: ((k:ℝ)/2)*(4*(2:ℕ))=4*(k:ℝ):=by push_cast; ring
       have he2: (4:ℝ)*(2:ℕ)=8:=by norm_num
       rw [he1,he2]
       have h2pow: (2:ℝ)^(4*(k:ℝ))≤ 1024:=by
         have hk_r: (k:ℝ)≤ 2:=by exact_mod_cast hk2
         have hle8: (2:ℝ)^(4*(k:ℝ))≤ (2:ℝ)^(8:ℝ):=rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         norm_num at hle8; linarith
       calc C4^2*((2:ℝ)^(4*(k:ℝ))*T^(4*(k:ℝ))*(n:ℝ)^(-(8:ℝ)))
          ≤ C4^2*(1024*T^(4*(k:ℝ))*(n:ℝ)^(-(8:ℝ))):=by gcongr
         _ = 1024*C4^2*T^(4*(k:ℝ))*(n:ℝ)^(-(8:ℝ)):=by ring
     have hden_le: (n:ℝ)^(-(2*σ))*(n:ℝ)^(-(8:ℝ))≤ (M:ℝ)^(-(8+2*σ)):=by
       rw [← rpow_add hn_pos,show -(2*σ)+-(8:ℝ)=-(8+2*σ) by ring,rpow_neg hn_pos.le,rpow_neg hM_pos.le]
       exact inv_anti₀ (by positivity) (rpow_le_rpow hM_pos.le hMn (by linarith [hσ.1]))
     calc ‖c_coeff n‖^2*(B n)^2*(T+(n:ℝ))
        ≤ (‖q84 k n‖^2*(n:ℝ)^(-(2*σ))) *
             (1024*C4^2*T^(4*(k:ℝ))*(n:ℝ)^(-(8:ℝ)))*(4*(2:ℝ)^j*T):=by
           rw [← hc_norm]; gcongr; exact hTn_le n hn
       _ = 1024*C4^2*T^(4*(k:ℝ))*(4*(2:ℝ)^j*T)*((n:ℝ)^(-(2*σ))*(n:ℝ)^(-(8:ℝ)))*‖q84 k n‖^2:=by ring
       _ ≤ _:=by gcongr
   have hsum_dir_sq: ∑ n∈S,‖q84 k n‖^2 ≤
       8*(M:ℝ)*(((j:ℝ)+2)*(Real.log T+1))^(k^2 - 1):=by
     rw [hS_eq]
     have hsub: Ioc M (2*M) ⊆ Icc 1 (2*M):=fun n hn=>by simp only [mem_Ioc,mem_Icc] at hn ⊢; omega
     rcases hk with rfl | rfl
     · simp only [one_pow,tsub_self,pow_zero,mul_one]
       have hle1: ∑ n∈Ioc M (2*M),‖q84 1 n‖^2≤ ∑ _n∈Ioc M (2*M),(1:ℝ):=by
         refine sum_le_sum fun n hn=>?_
         have hn0: n≠0:=by have:=(mem_Ioc.mp hn).1; omega
         simp [q84,hn0]
       rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one] at hle1
       have hcard: ((2*M - M:ℕ):ℝ)=(M:ℝ):=by rw [show 2*M - M=M by omega]
       rw [hcard] at hle1; linarith
     · simp only [show 2^2 - 1=3 by decide]
       have h2M_ge: (1:ℝ)≤ ((2*M:ℕ):ℝ):=by exact_mod_cast (show 1≤ 2*M by omega)
       have hfl: ⌊((2*M:ℕ):ℝ)⌋₊=2*M:=Nat.floor_natCast (2*M)
       have hle1: ∑ n∈Ioc M (2*M),‖q84 2 n‖^2 ≤
           ∑ n∈Icc 1 ⌊((2*M:ℕ):ℝ)⌋₊,(n.divisors.card:ℝ)^2:=by
         rw [hfl]
         refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>sq_nonneg _).trans_eq ?_
         exact sum_congr rfl fun n _=>by simp [q84]
       have hlog_2M: Real.log ((2*M:ℕ):ℝ)+1≤ ((j:ℝ)+2)*(Real.log T+1):=by
         have h2M_le: ((2*M:ℕ):ℝ)≤ (2:ℝ)^(j+1)*T:=by
           have hNT: (N:ℝ)≤ T:=by
             have hX2: T^(((2:ℕ):ℝ)/2)=T:=by norm_num
             rwa [hX2] at hN_le
           calc ((2*M:ℕ):ℝ)=(2:ℝ)^(j+1)*(N:ℝ):=by dsimp [M]; push_cast; rw [pow_succ]; ring
             _ ≤ (2:ℝ)^(j+1)*T:=mul_le_mul_of_nonneg_left hNT (by positivity)
         have hlog_le: Real.log ((2*M:ℕ):ℝ)≤ ((j:ℝ)+1)*Real.log 2+Real.log T:=by
           calc Real.log ((2*M:ℕ):ℝ)≤ Real.log ((2:ℝ)^(j+1)*T) :=
                 log_le_log (by linarith) h2M_le
             _ = ((j+1:ℕ):ℝ)*Real.log 2+Real.log T:=by rw [Real.log_mul (by positivity) (by linarith),log_pow]
             _ = ((j:ℝ)+1)*Real.log 2+Real.log T:=by push_cast; ring
         have hlog2: Real.log 2≤ 1:=by
           have h:=log_le_sub_one_of_pos (by norm_num: (0:ℝ) < 2); linarith
         have hlogT: 0≤ Real.log T:=log_nonneg (by linarith)
         nlinarith [cast_nonneg (α:=ℝ) j]
       calc ∑ n∈Ioc M (2*M),‖q84 2 n‖^2
          ≤ 4*((2*M:ℕ):ℝ)*(Real.log ((2*M:ℕ):ℝ)+1)^3:=hle1.trans (q109 h2M_ge)
         _ ≤ 4*((2*M:ℕ):ℝ)*(((j:ℝ)+2)*(Real.log T+1))^3:=by
             have hnn: 0≤ Real.log ((2*M:ℕ):ℝ)+1:=by linarith [log_nonneg h2M_ge]
             gcongr
         _ = 8*(M:ℝ)*(((j:ℝ)+2)*(Real.log T+1))^3:=by push_cast; ring
   have hM_pow: (M:ℝ)^(-(8+2*σ))*(M:ℝ) ≤
       256*(1/128:ℝ)^j*T^(-(k:ℝ)*(7+2*σ)/2):=by
     have hcomb: (M:ℝ)^(-(8+2*σ))*(M:ℝ)=(M:ℝ)^(-(7+2*σ)):=by
       calc (M:ℝ)^(-(8+2*σ))*(M:ℝ)
          =(M:ℝ)^(-(8+2*σ))*(M:ℝ)^(1:ℝ):=by rw [rpow_one]
         _ = (M:ℝ)^(-(8+2*σ)+1):=(rpow_add hM_pos _ _).symm
         _ = (M:ℝ)^(-(7+2*σ)):=by congr 1; ring
     rw [hcomb,rpow_neg hM_pos.le]
     have hbase_pos: 0 < (2:ℝ)^j*(T^((k:ℝ)/2)/2):=by positivity
     have h1: ((M:ℝ)^(7+2*σ))⁻¹≤ (((2:ℝ)^j*(T^((k:ℝ)/2)/2))^(7+2*σ))⁻¹:=inv_anti₀ (by positivity) (rpow_le_rpow hbase_pos.le hM_ge_T (by linarith [hσ.1]))
     have h2: (((2:ℝ)^j*(T^((k:ℝ)/2)/2))^(7+2*σ))⁻¹ =
         ((2:ℝ)^j)^(-(7+2*σ))*(2:ℝ)^(7+2*σ)*T^(-(k:ℝ)*(7+2*σ)/2):=by
       rw [mul_rpow (by positivity) (by positivity),
         div_rpow (by positivity) (by norm_num),
         ← rpow_mul (by linarith),mul_inv,div_eq_mul_inv,mul_inv,inv_inv,
         ← rpow_neg (by positivity),← rpow_neg (by linarith)]
       have hexp: -((k:ℝ)/2*(7+2*σ))=-(k:ℝ)*(7+2*σ)/2:=by ring
       rw [hexp]; ring
     have h2j: ((2:ℝ)^j)^(-(7+2*σ))≤ (1/128:ℝ)^j:=by
       rw [rpow_neg (by positivity),← rpow_natCast (2:ℝ) j,← rpow_mul (by norm_num)]
       have h128: (1/128:ℝ)^j=((2:ℝ)^((j:ℝ)*7))⁻¹:=by
         rw [one_div,inv_pow,← rpow_natCast (128:ℝ) j,show (128:ℝ)=(2:ℝ)^(7:ℝ) by norm_num,← rpow_mul (by norm_num)]
         congr 2; ring
       rw [h128]
       exact inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le (by norm_num)
         (by nlinarith [cast_nonneg (α:=ℝ) j,hσ.1]))
     have h2c: (2:ℝ)^(7+2*σ)≤ 256:=by
       have: (2:ℝ)^(7+2*σ)≤ (2:ℝ)^(8:ℝ):=rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ.2])
       norm_num at this; exact this
     calc ((M:ℝ)^(7+2*σ))⁻¹
        ≤ ((2:ℝ)^j)^(-(7+2*σ))*(2:ℝ)^(7+2*σ)*T^(-(k:ℝ)*(7+2*σ)/2):=h1.trans_eq h2
       _ ≤ (1/128:ℝ)^j*256*T^(-(k:ℝ)*(7+2*σ)/2):=by gcongr
       _ = 256*(1/128:ℝ)^j*T^(-(k:ℝ)*(7+2*σ)/2):=by ring
   have hj_pow: (2:ℝ)^j*((j:ℝ)+2)^(k^2 - 1)*(1/128:ℝ)^j≤ 8*(1/4:ℝ)^j:=by
     have hpow_le: ((j:ℝ)+2)^(k^2 - 1)≤ 8*(8:ℝ)^j:=by
       rcases hk with rfl | rfl
       · simp only [one_pow,tsub_self,pow_zero]
         have: (1:ℝ)≤ (8:ℝ)^j:=one_le_pow₀ (by norm_num)
         linarith
       · simp only [show 2^2 - 1=3 by decide]
         calc ((j:ℝ)+2)^3≤ (2*(2:ℝ)^j)^3 :=
               pow_le_pow_left₀ (by positivity) (q113 j) 3
           _ = 8*((2:ℝ)^3)^j:=by rw [mul_pow,← pow_mul,mul_comm j 3,pow_mul]; ring
           _ = 8*(8:ℝ)^j:=by norm_num
     calc (2:ℝ)^j*((j:ℝ)+2)^(k^2 - 1)*(1/128:ℝ)^j
        ≤ (2:ℝ)^j*(8*(8:ℝ)^j)*(1/128:ℝ)^j:=by gcongr
       _ = 8*((2:ℝ)*8*(1/128:ℝ))^j:=by rw [mul_pow,mul_pow]; ring
       _ ≤ 8*(1/4:ℝ)^j:=by gcongr; norm_num
   have hT_exp: T^(4*(k:ℝ))*T*T^(-(k:ℝ)*(7+2*σ)/2) =
       T^(1+(k:ℝ)*(1 - 2*σ)/2):=by
     calc T^(4*(k:ℝ))*T*T^(-(k:ℝ)*(7+2*σ)/2)
        =T^(4*(k:ℝ))*T^(1:ℝ)*T^(-(k:ℝ)*(7+2*σ)/2):=by rw [rpow_one]
       _ = T^(4*(k:ℝ)+1+-(k:ℝ)*(7+2*σ)/2):=by rw [← rpow_add (by linarith),← rpow_add (by linarith)]
       _ = T^(1+(k:ℝ)*(1 - 2*σ)/2):=by congr 1; ring
   have hlog_nn: 0≤ (Real.log T+1)^(k^2 - 1):=pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)]) _
   calc ∫ t in T..(2*T),‖∑ n∈S,c_coeff n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2
      ≤ 400*∑ n∈S,‖c_coeff n‖^2*(B n)^2*(T+(n:ℝ)):=hmvt
     _ ≤ 400*∑ n∈S,(1024*C4^2*T^(4*(k:ℝ))*(4*(2:ℝ)^j*T)*(M:ℝ)^(-(8+2*σ))) *
           ‖q84 k n‖^2 :=
         mul_le_mul_of_nonneg_left (sum_le_sum fun n hn=>hterm_s n hn) (by norm_num)
     _ = 400*(1024*C4^2*T^(4*(k:ℝ))*(4*(2:ℝ)^j*T)*(M:ℝ)^(-(8+2*σ)))*∑ n∈S,‖q84 k n‖^2:=by rw [← mul_sum]; ring
     _ ≤ 400*(1024*C4^2*T^(4*(k:ℝ))*(4*(2:ℝ)^j*T)*(M:ℝ)^(-(8+2*σ)))*(8*(M:ℝ)*(((j:ℝ)+2)*(Real.log T+1))^(k^2 - 1)):=by gcongr
     _ = 400*1024*32*C4^2*(T^(4*(k:ℝ))*T)*((M:ℝ)^(-(8+2*σ))*(M:ℝ))*((2:ℝ)^j*((j:ℝ)+2)^(k^2 - 1))*(Real.log T+1)^(k^2 - 1):=by rw [mul_pow]; ring
     _ ≤ 400*1024*32*C4^2*(T^(4*(k:ℝ))*T) *
           (256*(1/128:ℝ)^j*T^(-(k:ℝ)*(7+2*σ)/2)) *
           ((2:ℝ)^j*((j:ℝ)+2)^(k^2 - 1))*(Real.log T+1)^(k^2 - 1):=by gcongr
     _ = 400*1024*32*256*C4^2*(T^(4*(k:ℝ))*T*T^(-(k:ℝ)*(7+2*σ)/2))*((2:ℝ)^j*((j:ℝ)+2)^(k^2 - 1)*(1/128:ℝ)^j)*(Real.log T+1)^(k^2 - 1):=by ring
     _ ≤ 400*1024*32*256*C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(8*(1/4:ℝ)^j)*(Real.log T+1)^(k^2 - 1):=by rw [hT_exp]; gcongr
     _ ≤ (2^36*C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1)) *
           (1/4:ℝ)^j:=by
         have hnn: 0≤ C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1)*(1/4:ℝ)^j:=by positivity
         have hnum: (400*1024*32*256*8:ℝ)≤ (2^36:ℝ):=by norm_num
         nlinarith
 have hblock_cont: ∀ j:ℕ,ContinuousOn (block j) (Set.Icc T (2*T)):=by
   intro j
   refine continuousOn_finsetSum _ fun n hn=>?_
   have hn1: 1≤ n:=by have:=(mem_Ioc.mp hn).1; have: 1≤ 2^j*N:=Nat.mul_pos (by positivity) hN1; omega
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
   have hcpow_c: ContinuousOn (fun t:ℝ=>(n:ℂ)^((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)):=by
     have hslit: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hn_pos)
     intro t _
     exact (ContinuousAt.cpow continuousAt_const (by fun_prop) hslit).continuousWithinAt
   have hne: ∀ t∈Set.Icc T (2*T),(n:ℂ)^((σ:ℂ)+(t:ℂ)*I)≠0:=fun t _=>cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn_pos.ne'))
   have hW_c: ContinuousOn (fun t:ℝ=>q83 k n ((σ:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
     (q106 k n hk2 hn1 2 (by norm_num) (by norm_num)).continuousOn.comp
       (by fun_prop) fun t ht=>q102 hσ (by linarith [ht.1])
   exact (continuousOn_const.div hcpow_c hne).mul hW_c
 have hpt_en: ∀ t∈Set.Ioc T (2*T),
     ENNReal.ofReal (‖tail t‖^2) ≤
       ENNReal.ofReal 2*∑' j:ℕ,ENNReal.ofReal ((2:ℝ)^j*‖block j t‖^2):=by
   intro t ht
   have hterm:=q112 k hk hσ (t:=t) (by linarith [ht.1])
   obtain ⟨hsum_j,hdyad⟩:=q110 hterm N hN1
   have htend: Tendsto (fun J:ℕ=>ENNReal.ofReal (‖∑ j∈range J,block j t‖^2))
       atTop (𝓝 (ENNReal.ofReal (‖tail t‖^2))):=by
     have h1: Tendsto (fun J:ℕ=>∑ j∈range J,block j t) atTop (𝓝 (tail t)):=by
       rw [show tail t=∑' j:ℕ,block j t from hdyad]
       exact (Summable.of_norm hsum_j).hasSum.tendsto_sum_nat
     exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((continuous_norm.pow 2).continuousAt.tendsto.comp h1)
   refine le_of_tendsto htend (Eventually.of_forall fun J=>?_)
   have hcs: ‖∑ j∈range J,block j t‖^2 ≤
       2*∑ j∈range J,(2:ℝ)^j*‖block j t‖^2:=by
     have h1: ‖∑ j∈range J,block j t‖ ≤
         ∑ j∈range J,((1/2:ℝ)^j)^(1/2:ℝ)*(((2:ℝ)^j)^(1/2:ℝ)*‖block j t‖):=by
       refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _=>?_)
       rw [← mul_assoc,← mul_rpow (by positivity) (by positivity)]
       have: (1/2:ℝ)^j*(2:ℝ)^j=1:=by rw [← mul_pow]; norm_num
       rw [this,Real.one_rpow,one_mul]
     have h2:=Finset.sum_mul_sq_le_sq_mul_sq (range J)
       (fun j=>((1/2:ℝ)^j)^(1/2:ℝ))
       (fun j=>((2:ℝ)^j)^(1/2:ℝ)*‖block j t‖)
     have hsq_a: ∑ j∈range J,(((1/2:ℝ)^j)^(1/2:ℝ))^2≤ 2:=by
       have heq: ∑ j∈range J,(((1/2:ℝ)^j)^(1/2:ℝ))^2 =
           ∑ j∈range J,(1/2:ℝ)^j:=by
         refine sum_congr rfl fun j _=>?_
         rw [← rpow_natCast _ 2,← rpow_mul (by positivity)]; norm_num
       rw [heq]
       exact (summable_geometric_two.sum_le_tsum (range J) (fun _ _=>by positivity)).trans_eq
         tsum_geometric_two
     have hsq_b: ∑ j∈range J,(((2:ℝ)^j)^(1/2:ℝ)*‖block j t‖)^2 =
         ∑ j∈range J,(2:ℝ)^j*‖block j t‖^2:=by
       refine sum_congr rfl fun j _=>?_
       rw [mul_pow,← rpow_natCast _ 2,← rpow_mul (by positivity)]; norm_num
     rw [hsq_b] at h2
     calc ‖∑ j∈range J,block j t‖^2
        ≤ (∑ j∈range J,((1/2:ℝ)^j)^(1/2:ℝ)*(((2:ℝ)^j)^(1/2:ℝ)*‖block j t‖))^2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
       _ ≤ (∑ j∈range J,(((1/2:ℝ)^j)^(1/2:ℝ))^2)*(∑ j∈range J,(2:ℝ)^j*‖block j t‖^2):=h2
       _ ≤ 2*∑ j∈range J,(2:ℝ)^j*‖block j t‖^2:=mul_le_mul_of_nonneg_right hsq_a (sum_nonneg fun _ _=>by positivity)
   calc ENNReal.ofReal (‖∑ j∈range J,block j t‖^2)
      ≤ ENNReal.ofReal (2*∑ j∈range J,(2:ℝ)^j*‖block j t‖^2):=ENNReal.ofReal_le_ofReal hcs
     _ = ENNReal.ofReal 2*∑ j∈range J,ENNReal.ofReal ((2:ℝ)^j*‖block j t‖^2):=by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_sum_of_nonneg fun _ _=>by positivity]
     _ ≤ ENNReal.ofReal 2*∑' j:ℕ,ENNReal.ofReal ((2:ℝ)^j*‖block j t‖^2):=by gcongr; exact ENNReal.sum_le_tsum (range J)
 have htail_int: IntegrableOn (fun t:ℝ=>‖tail t‖^2) (Set.Ioc T (2*T)) volume:=(htail_cont.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
 let M_L2:ℝ:=2^36*C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1)
 have hM_nn: 0≤ M_L2:=mul_nonneg (by positivity) (pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)]) _)
 have hlhs_en: ENNReal.ofReal (∫ t in T..(2*T),‖tail t‖^2)≤ ENNReal.ofReal (4*M_L2):=by
   rw [intervalIntegral.integral_of_le hT_le,ofReal_integral_eq_lintegral_ofReal htail_int (Eventually.of_forall fun _=>sq_nonneg _)]
   calc ∫⁻ t in Set.Ioc T (2*T),ENNReal.ofReal (‖tail t‖^2)
      ≤ ∫⁻ t in Set.Ioc T (2*T),ENNReal.ofReal 2*∑' j:ℕ,ENNReal.ofReal ((2:ℝ)^j*‖block j t‖^2):=setLIntegral_mono' measurableSet_Ioc hpt_en
     _ = ENNReal.ofReal 2*∫⁻ t in Set.Ioc T (2*T),∑' j:ℕ,ENNReal.ofReal ((2:ℝ)^j*‖block j t‖^2) :=
         lintegral_const_mul'' _ (AEMeasurable.tsum fun j =>
           ((continuousOn_const.mul ((hblock_cont j).norm.pow 2)).mono Set.Ioc_subset_Icc_self
             |>.aemeasurable measurableSet_Ioc).ennreal_ofReal)
     _ = ENNReal.ofReal 2*∑' j:ℕ,∫⁻ t in Set.Ioc T (2*T),ENNReal.ofReal ((2:ℝ)^j*‖block j t‖^2):=by
         congr 1
         exact lintegral_tsum fun j =>
           ((continuousOn_const.mul ((hblock_cont j).norm.pow 2)).mono Set.Ioc_subset_Icc_self
             |>.aemeasurable measurableSet_Ioc).ennreal_ofReal
     _ ≤ ENNReal.ofReal 2*∑' j:ℕ,ENNReal.ofReal (M_L2*(1/2:ℝ)^j):=by
         gcongr with j
         have hbj_int: IntegrableOn (fun t:ℝ=>(2:ℝ)^j*‖block j t‖^2) (Set.Ioc T (2*T)) volume:=((continuousOn_const.mul ((hblock_cont j).norm.pow 2)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
         rw [← ofReal_integral_eq_lintegral_ofReal hbj_int (Eventually.of_forall fun _=>by positivity),integral_const_mul,← intervalIntegral.integral_of_le hT_le]
         refine ENNReal.ofReal_le_ofReal ?_
         calc (2:ℝ)^j*∫ t in T..(2*T),‖block j t‖^2
            ≤ (2:ℝ)^j*(M_L2*(1/4:ℝ)^j):=mul_le_mul_of_nonneg_left (hblock_L2 j) (by positivity)
           _ = M_L2*((2:ℝ)*(1/4:ℝ))^j:=by rw [mul_pow]; ring
           _ = M_L2*(1/2:ℝ)^j:=by norm_num
     _ = ENNReal.ofReal (4*M_L2):=by
         rw [← ENNReal.ofReal_tsum_of_nonneg (fun j=>by positivity) (summable_geometric_two.mul_left M_L2),tsum_mul_left,tsum_geometric_two,← ENNReal.ofReal_mul (by norm_num)]
         congr 1; ring
 have hreal:=(ENNReal.ofReal_le_ofReal_iff (by linarith: 0≤ 4*M_L2)).mp hlhs_en
 calc ∫ t in T..(2*T),‖tail t‖^2≤ 4*M_L2:=hreal
   _ = 4*2^36*C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1):=by dsimp [M_L2]; ring
   _ ≤ 2^40*C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1):=by
       have hnn: 0≤ C4^2*T^(1+(k:ℝ)*(1 - 2*σ)/2)*(Real.log T+1)^(k^2 - 1):=mul_nonneg (by positivity) (pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)]) _)
       nlinarith
lemma q116 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ T:ℝ,200≤ T ->
     ∫ t in T..(2*T),‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2 ≤
       C*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨Cm,hCm,hWm⟩:=q99 k hk2 (-1/4) (Or.inl rfl)
 obtain ⟨Ct,hCt,htail_L2⟩:=q115 k hk
 refine ⟨2*(3200*(1+Cm)^2+Ct),by positivity,fun T hT=>?_⟩
 have hT_le: T≤ 2*T:=by linarith
 have hσ: (3/8:ℝ)∈Set.Icc (3/8:ℝ) (1/2):=by norm_num
 have hX_ge: 1≤ T^((k:ℝ)/2):=one_le_rpow (by linarith) (by positivity)
 let N:ℕ:=⌊T^((k:ℝ)/2)⌋₊
 have hN1: 1≤ N:=q48 hX_ge
 let head:ℝ->ℂ:=fun t =>
   ∑ n∈Icc 1 N,(q84 k n/(n:ℂ)^((3/8:ℂ)+(t:ℂ)*I))*q83 k n ((3/8:ℂ)+(t:ℂ)*I)
 let tail:ℝ->ℂ:=fun t =>
   ∑' n:ℕ,if N < n then
     (q84 k n/(n:ℂ)^((3/8:ℂ)+(t:ℂ)*I))*q83 k n ((3/8:ℂ)+(t:ℂ)*I) else 0
 have hhead_L2: ∫ t in T..(2*T),‖head t‖^2 ≤
     3200*(1+Cm)^2*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1):=by
   let S: Finset ℕ:=Icc 1 N
   have hS1: ∀ n∈S,1≤ n:=fun n hn=>(mem_Icc.mp hn).1
   let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^(3/8:ℝ):ℝ):ℂ)
   let w:ℕ->ℝ->ℂ:=fun n t=>1+q82 k n (-1/4) ((3/8:ℂ)+(t:ℂ)*I)
   let w':ℕ->ℝ->ℂ:=fun n t=>deriv (fun τ:ℝ=>q82 k n (-1/4) ((3/8:ℂ)+(τ:ℂ)*I)) t
   let B:ℕ->ℝ:=fun _=>1+Cm
   have hhead_eq: ∀ t∈Set.Icc T (2*T),
       head t=∑ n∈S,c_coeff n*w n t*(n:ℂ)^(-(t:ℂ)*I):=by
     intro t ht
     refine sum_congr rfl fun n hn=>?_
     have hn1: 1≤ n:=hS1 n hn
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
     have hsh:=(q91 k n hk2 hn1 hσ (t:=t) (by linarith [ht.1])).2
     have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
     rw [h38] at hsh
     rw [hsh]
     dsimp only [c_coeff,w]
     have hcpow: (n:ℂ)^((3/8:ℂ)+(t:ℂ)*I) =
         (((n:ℝ)^(3/8:ℝ):ℝ):ℂ)*(n:ℂ)^((t:ℂ)*I):=by
       rw [cpow_add _ _ hn0,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,← h38,ofReal_cpow hn_pos.le]
     have hinv: ((n:ℂ)^((t:ℂ)*I))⁻¹=(n:ℂ)^(-(t:ℂ)*I):=by rw [← cpow_neg]; congr 1; ring
     rw [hcpow,div_mul_eq_div_div,div_eq_mul_inv (q84 k n/_),hinv]
     ring
   have hratio_le1: ∀ n∈S,∀ t∈Set.Icc T (2*T),
       (t^((k:ℝ)/2)/(n:ℝ))^(-1/4:ℝ)≤ 1:=by
     intro n hn t ht
     have hn1: 1≤ n:=hS1 n hn
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have ht_pos: 0 < t:=by linarith [ht.1]
     have hn_le: (n:ℝ)≤ t^((k:ℝ)/2) :=
       ((le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2).trans
         (rpow_le_rpow (by linarith) ht.1 (by positivity))
     rw [show (-1/4:ℝ)=-(1/4:ℝ) by ring,rpow_neg (by positivity)]
     exact inv_le_one_of_one_le₀ (one_le_rpow ((one_le_div hn_pos).mpr hn_le) (by norm_num))
   have hmvt:=q44 (T:=T) (by linarith) S hS1 c_coeff w w' B
     (fun _ _=>by positivity)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,_⟩:=hWm n (hS1 n hn) (3/8) hσ t (by linarith [ht.1])
       have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
       rw [h38] at hD
       have h1: HasDerivAt (w n) D t:=by simpa [w] using hD.const_add (1:ℂ)
       dsimp [w']; rwa [hD.deriv])
     (fun n hn=>by
       have hc:=q107 k n hk2 (hS1 n hn) (-1/4) (by norm_num) (by norm_num) hσ (T:=T) (by linarith)
       have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
       simpa only [w',h38] using hc)
     (fun n hn=>by
       obtain ⟨h1,_⟩:=hWm n (hS1 n hn) (3/8) hσ T (by linarith)
       have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
       rw [h38] at h1
       dsimp [w,B]
       calc ‖(1:ℂ)+q82 k n (-1/4) ((3/8:ℂ)+(T:ℂ)*I)‖
          ≤ 1+‖q82 k n (-1/4) ((3/8:ℂ)+(T:ℂ)*I)‖:=(norm_add_le _ _).trans_eq (by rw [norm_one])
         _ ≤ 1+Cm*1:=add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left
             (hratio_le1 n hn T ⟨le_rfl,hT_le⟩) hCm.le))
         _ = 1+Cm:=by ring)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,hDle⟩:=hWm n (hS1 n hn) (3/8) hσ t (by linarith [ht.1])
       have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
       rw [h38] at hD
       dsimp [w',B]; rw [hD.deriv]
       have ht_pos: 0 < t:=by linarith [ht.1]
       have h1: Cm/t≤ (1+Cm)/T:=by
         calc Cm/t≤ Cm/T:=div_le_div_of_nonneg_left hCm.le (by linarith) ht.1
           _ ≤ (1+Cm)/T:=div_le_div_of_nonneg_right (by linarith) (by linarith)
       exact hDle.trans ((mul_le_of_le_one_right (by positivity) (hratio_le1 n hn t ht)).trans h1))
   have hint_eq: ∫ t in T..(2*T),‖head t‖^2 =
       ∫ t in T..(2*T),‖∑ n∈S,c_coeff n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2 :=
     intervalIntegral.integral_congr fun t ht=>by rw [Set.uIcc_of_le hT_le] at ht; rw [hhead_eq t ht]
   rw [hint_eq]
   have hTn: ∀ n∈S,T+(n:ℝ)≤ 2*T:=by
     intro n hn
     have hn_le: (n:ℝ)≤ T^((k:ℝ)/2):=(le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2
     have hNT: T^((k:ℝ)/2)≤ T:=by
       rcases hk with rfl | rfl
       · exact (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one T)
       · norm_num
     linarith
   have hsum_dir: ∑ n∈S,‖c_coeff n‖^2≤ 4*T^((k:ℝ)/8)*(Real.log T+1)^(k^2 - 1):=by
     have hterm_c: ∀ n∈S,‖c_coeff n‖^2=‖q84 k n‖^2/(n:ℝ)^(3/4:ℝ):=by
       intro n hn
       have hn_pos: (0:ℝ) < n:=by exact_mod_cast hS1 n hn
       dsimp [c_coeff]
       rw [norm_div,norm_real,norm_of_nonneg (by positivity),div_pow,← rpow_natCast ((n:ℝ)^(3/8:ℝ)) 2,← rpow_mul hn_pos.le]
       norm_num
     rw [sum_congr rfl hterm_c]
     rcases hk with rfl | rfl
     · simp only [cast_one,one_pow,tsub_self,pow_zero,mul_one]
       have heq: ∑ n∈S,‖q84 1 n‖^2/(n:ℝ)^(3/4:ℝ) =
           ∑ n∈Icc 1 ⌊T^(1/2:ℝ)⌋₊,(n:ℝ)^(-(3/4:ℝ)):=by
         have hS_eq: S=Icc 1 ⌊T^(1/2:ℝ)⌋₊:=by dsimp [S,N]; norm_num
         rw [hS_eq]
         refine sum_congr rfl fun n hn=>?_
         have hn0: n≠0:=by have:=(mem_Icc.mp hn).1; omega
         simp [q84,hn0,rpow_neg (cast_nonneg n),div_eq_mul_inv]
       rw [heq]
       have hle:=q70 (α:=3/4) (by norm_num) (by norm_num)
         (one_le_rpow (by linarith) (by norm_num): 1≤ T^(1/2:ℝ))
       rw [← rpow_mul (by linarith)] at hle
       norm_num at hle
       exact hle
     · have hS_eq: S=Icc 1 ⌊T⌋₊:=by dsimp [S,N]; norm_num
       rw [hS_eq]
       have heq: ∑ n∈Icc 1 ⌊T⌋₊,‖q84 2 n‖^2/(n:ℝ)^(3/4:ℝ) =
           ∑ n∈Icc 1 ⌊T⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ)^(3/4:ℝ) :=
         sum_congr rfl fun n _=>by simp [q84]
       rw [heq]
       have hle:=q72 (by linarith: 1≤ T)
       have hexp: ((2:ℕ):ℝ)/8=1/4:=by norm_num
       rw [hexp,show 2^2 - 1=3 by decide]
       exact hle
   calc ∫ t in T..(2*T),‖∑ n∈S,c_coeff n*w n t*(n:ℂ)^(-(t:ℂ)*I)‖^2
      ≤ 400*∑ n∈S,‖c_coeff n‖^2*(1+Cm)^2*(T+(n:ℝ)):=hmvt
     _ ≤ 400*∑ n∈S,‖c_coeff n‖^2*(1+Cm)^2*(2*T):=by gcongr with n hn; exact hTn n hn
     _ = 800*(1+Cm)^2*T*∑ n∈S,‖c_coeff n‖^2:=by rw [← sum_mul,← sum_mul]; ring
     _ ≤ 800*(1+Cm)^2*T*(4*T^((k:ℝ)/8)*(Real.log T+1)^(k^2 - 1)):=by gcongr
     _ = 3200*(1+Cm)^2*(T*T^((k:ℝ)/8))*(Real.log T+1)^(k^2 - 1):=by ring
     _ = 3200*(1+Cm)^2*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1):=by
         have hTpow: T*T^((k:ℝ)/8)=T^(1+(k:ℝ)/8):=by
           calc T*T^((k:ℝ)/8)=T^(1:ℝ)*T^((k:ℝ)/8):=by rw [rpow_one]
             _ = T^(1+(k:ℝ)/8):=(rpow_add (by linarith) _ _).symm
         rw [hTpow]
 have hafe_cont: ContinuousOn (fun t:ℝ=>q81 k ((3/8:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
   (q105 k hk2).continuousOn.comp (by fun_prop) fun t ht=>by
     have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
     rw [← h38]; exact q102 hσ (by linarith [ht.1])
 have hhead_cont: ContinuousOn head (Set.Icc T (2*T)):=by
   refine continuousOn_finsetSum _ fun n hn=>?_
   have hn1: 1≤ n:=(mem_Icc.mp hn).1
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
   have hcpow_c: ContinuousOn (fun t:ℝ=>(n:ℂ)^((3/8:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)):=by
     have hslit: (n:ℂ)∈Complex.slitPlane:=mem_slitPlane_iff.mpr (Or.inl hn_pos)
     intro t _; exact (ContinuousAt.cpow continuousAt_const (by fun_prop) hslit).continuousWithinAt
   have hne: ∀ t∈Set.Icc T (2*T),(n:ℂ)^((3/8:ℂ)+(t:ℂ)*I)≠0:=fun t _=>cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn_pos.ne'))
   have hW_c: ContinuousOn (fun t:ℝ=>q83 k n ((3/8:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
     (q106 k n hk2 hn1 2 (by norm_num) (by norm_num)).continuousOn.comp
       (by fun_prop) fun t ht=>by
         have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
         rw [← h38]; exact q102 hσ (by linarith [ht.1])
   exact (continuousOn_const.div hcpow_c hne).mul hW_c
 have hsplit_pt: ∀ t∈Set.Icc T (2*T),
     q81 k ((3/8:ℂ)+(t:ℂ)*I)=head t+tail t:=by
   intro t ht
   have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
   have h1:=q90 k hk hσ (t:=t) (by linarith [ht.1])
   have h2:=q111 (Summable.of_norm (q112 k hk hσ (t:=t) (by linarith [ht.1])))
     (by simp [q85]) N
   rw [h38] at h1 h2
   exact h1.trans h2
 have htail_cont: ContinuousOn tail (Set.Icc T (2*T)):=(hafe_cont.sub hhead_cont).congr fun t ht=>by dsimp only [Pi.sub_apply]; linear_combination -(hsplit_pt t ht)
 have hpt_sq: ∀ t∈Set.Icc T (2*T),
     ‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2≤ 2*‖head t‖^2+2*‖tail t‖^2:=by
   intro t ht
   rw [hsplit_pt t ht]
   have h1:=norm_add_le (head t) (tail t)
   nlinarith [sq_nonneg (‖head t‖ - ‖tail t‖),norm_nonneg (head t),norm_nonneg (tail t),norm_nonneg (head t+tail t)]
 have htail_bd:=htail_L2 (3/8) hσ T hT
 have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
 simp only [h38,show (1:ℝ)+(k:ℝ)*(1 - 2*(3/8:ℝ))/2=1+(k:ℝ)/8 by ring] at htail_bd
 calc ∫ t in T..(2*T),‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2
    ≤ ∫ t in T..(2*T),(2*‖head t‖^2+2*‖tail t‖^2) :=
       intervalIntegral.integral_mono_on hT_le
         ((hafe_cont.norm.pow 2).intervalIntegrable_of_Icc hT_le)
         (((continuousOn_const.mul (hhead_cont.norm.pow 2)).add
           (continuousOn_const.mul (htail_cont.norm.pow 2))).intervalIntegrable_of_Icc hT_le)
         hpt_sq
   _ = 2*(∫ t in T..(2*T),‖head t‖^2)+2*(∫ t in T..(2*T),‖tail t‖^2):=by
       have hi1: IntervalIntegrable (fun t:ℝ=>2*‖head t‖^2) volume T (2*T):=(continuousOn_const.mul (hhead_cont.norm.pow 2)).intervalIntegrable_of_Icc hT_le
       have hi2: IntervalIntegrable (fun t:ℝ=>2*‖tail t‖^2) volume T (2*T):=(continuousOn_const.mul (htail_cont.norm.pow 2)).intervalIntegrable_of_Icc hT_le
       rw [intervalIntegral.integral_add hi1 hi2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
   _ ≤ 2*(3200*(1+Cm)^2*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1)) +
       2*(Ct*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1)) :=
       add_le_add (mul_le_mul_of_nonneg_left hhead_L2 (by norm_num))
         (mul_le_mul_of_nonneg_left htail_bd (by norm_num))
   _ = 2*(3200*(1+Cm)^2+Ct)*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1):=by ring
lemma q117 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ T:ℝ,200≤ T ->
     ‖∫ t in T..(2*T),(chi ((1/2:ℂ)+(t:ℂ)*I)^k)⁻¹ *
       q81 k ((1/2:ℂ)+(t:ℂ)*I)^2‖ ≤
       C*T*(Real.log T+1)^(k^2 - 1):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨Cχ,hCχ,hchi⟩:=q34
 obtain ⟨Cpt,hCpt,hpt⟩:=q114 k hk
 obtain ⟨C38,hC38,h38_L2⟩:=q116 k hk
 let C_vert:ℝ:=max 1 Cχ^2*C38
 let C_horiz:ℝ:=16*max 1 Cχ^2*Cpt^2
 refine ⟨C_vert+2*C_horiz,by positivity,fun T hT=>?_⟩
 have hT_le: T≤ 2*T:=by linarith
 let f:ℂ->ℂ:=fun s=>(chi s^k)⁻¹*q81 k s^2
 have hf_diff: DifferentiableOn ℂ f q100:=by
   have hchi_inv_diff: DifferentiableOn ℂ (fun s:ℂ=>(chi s)⁻¹) q100:=by
     intro s hs
     have hGR_s: DifferentiableAt ℂ (fun w:ℂ=>w.Gammaℝ) s:=by
       have hre: 0 < (s/2).re:=by simp; linarith [hs.1]
       have hG1: DifferentiableAt ℂ (fun w=>Gamma (w/2)) s :=
         (differentiableAt_Gamma _ fun m hm=>by
           have:=congr_arg Complex.re hm; simp at this
           simp only [div_ofNat_re] at hre
           linarith [hre,cast_nonneg (α:=ℝ) m]).comp s (differentiableAt_id.div_const 2)
       have hP1: DifferentiableAt ℂ (fun w=>(Real.pi:ℂ)^(-w/2)) s :=
         (differentiableAt_const _).cpow (differentiableAt_id.neg.div_const 2)
           (mem_slitPlane_iff.mpr (Or.inl pi_pos))
       have heq: (fun w:ℂ=>w.Gammaℝ)=fun w=>(Real.pi:ℂ)^(-w/2)*Gamma (w/2):=by ext w; exact Gammaℝ_def _
       rw [heq]; exact hP1.mul hG1
     have hGR_1s: DifferentiableAt ℂ (fun w:ℂ=>(1 - w).Gammaℝ) s:=by
       have hre: 0 < ((1 - s)/2).re:=by simp; linarith [hs.2.1]
       have hG1: DifferentiableAt ℂ (fun w=>Gamma ((1 - w)/2)) s :=
         (differentiableAt_Gamma _ fun m hm=>by
           have:=congr_arg Complex.re hm; simp at this
           simp only [div_ofNat_re,sub_re,one_re] at hre
           linarith [hre,cast_nonneg (α:=ℝ) m]).comp s
           (((differentiableAt_const (1:ℂ)).sub differentiableAt_id).div_const 2)
       have hP1: DifferentiableAt ℂ (fun w=>(Real.pi:ℂ)^(-(1 - w)/2)) s :=
         (differentiableAt_const _).cpow
           ((((differentiableAt_const (1:ℂ)).sub differentiableAt_id).neg).div_const 2)
           (mem_slitPlane_iff.mpr (Or.inl pi_pos))
       have heq: (fun w:ℂ=>(1 - w).Gammaℝ) =
           fun w=>(Real.pi:ℂ)^(-(1 - w)/2)*Gamma ((1 - w)/2):=by
         ext w; exact Gammaℝ_def _
       rw [heq]; exact hP1.mul hG1
     have h1s_ne: (1 - s).Gammaℝ≠0:=by
       rw [Gammaℝ_def]
       refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp; linarith [hs.2.1]))
       rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
       exact exp_ne_zero _
     have heq_chi: (fun w:ℂ=>(chi w)⁻¹)=fun w=>w.Gammaℝ/(1 - w).Gammaℝ:=by ext w; unfold chi; rw [inv_div]
     rw [heq_chi]
     exact (hGR_s.div hGR_1s h1s_ne).differentiableWithinAt
   have hpow: DifferentiableOn ℂ (fun s:ℂ=>(chi s^k)⁻¹) q100:=by
     have heq: (fun s:ℂ=>(chi s^k)⁻¹)=fun s=>(chi s)⁻¹^k:=by ext s; rw [inv_pow]
     rw [heq]; exact hchi_inv_diff.pow k
   exact hpow.mul ((q105 k hk2).pow 2)
 have hrect_sub: Set.uIcc (3/8:ℝ) (1/2) ×ℂ Set.uIcc T (2*T) ⊆ q100:=by
   intro s hs
   rw [Set.uIcc_of_le (by norm_num: (3/8:ℝ)≤ 1/2),Set.uIcc_of_le hT_le] at hs
   exact ⟨by linarith [hs.1.1],by linarith [hs.1.2],by linarith [hs.2.1]⟩
 have hcauchy:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
   ((3/8:ℂ)+(T:ℂ)*I) ((1/2:ℂ)+((2*T:ℝ):ℂ)*I)
   (hf_diff.mono (by
     have hre1: ((3/8:ℂ)+(T:ℂ)*I).re=3/8:=by simp
     have hre2: ((1/2:ℂ)+((2*T:ℝ):ℂ)*I).re=1/2:=by simp
     have him1: ((3/8:ℂ)+(T:ℂ)*I).im=T:=by simp
     have him2: ((1/2:ℂ)+((2*T:ℝ):ℂ)*I).im=2*T:=by simp
     simpa [hre1,hre2,him1,him2] using hrect_sub))
 have hre1: ((3/8:ℂ)+(T:ℂ)*I).re=3/8:=by simp
 have hre2: ((1/2:ℂ)+((2*T:ℝ):ℂ)*I).re=1/2:=by simp
 have him1: ((3/8:ℂ)+(T:ℂ)*I).im=T:=by simp
 have him2: ((1/2:ℂ)+((2*T:ℝ):ℂ)*I).im=2*T:=by simp
 simp only [hre1,hre2,him1,him2,smul_eq_mul] at hcauchy
 have hhalf_eq: I*(∫ t in T..(2*T),f ((1/2:ℂ)+(t:ℂ)*I)) =
     I*(∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I)) -
     (∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+(T:ℂ)*I)) +
     (∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+((2*T:ℝ):ℂ)*I)):=by
   have hc1: ((1/2:ℝ):ℂ)=(1/2:ℂ):=by push_cast; rfl
   have hc2: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
   rw [hc1,hc2] at hcauchy
   linear_combination hcauchy
 have hchi_k_le: ∀ σ∈Set.Icc (3/8:ℝ) (1/2),∀ t:ℝ,200≤ t ->
     ‖(chi ((σ:ℂ)+(t:ℂ)*I)^k)⁻¹‖ ≤
       max 1 Cχ^2*t^((k:ℝ)*(σ - 1/2)):=by
   intro σ hσ t ht
   have h1:=hchi σ hσ t (by linarith)
   rw [norm_inv,norm_pow,← inv_pow]
   have hC_ge: 1≤ max 1 Cχ:=le_max_left _ _
   have hC_le: Cχ≤ max 1 Cχ:=le_max_right _ _
   have hC_pow: Cχ^k≤ max 1 Cχ^2:=(pow_le_pow_left₀ hCχ.le hC_le k).trans (pow_le_pow_right₀ hC_ge hk2)
   calc (‖chi ((σ:ℂ)+(t:ℂ)*I)‖⁻¹)^k
      =‖(chi ((σ:ℂ)+(t:ℂ)*I))⁻¹‖^k:=by rw [norm_inv]
     _ ≤ (Cχ*t^(σ - 1/2))^k:=pow_le_pow_left₀ (norm_nonneg _) h1 k
     _ = Cχ^k*(t^(σ - 1/2))^k:=mul_pow _ _ _
     _ = Cχ^k*t^((k:ℝ)*(σ - 1/2)):=by
         rw [← rpow_natCast (t^(σ - 1/2)) k,← rpow_mul (by linarith)]
         congr 2; ring
     _ ≤ max 1 Cχ^2*t^((k:ℝ)*(σ - 1/2)):=mul_le_mul_of_nonneg_right hC_pow (by positivity)
 have hleft_bound: ‖∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I)‖ ≤
     C_vert*T*(Real.log T+1)^(k^2 - 1):=by
   have hcont_l: ContinuousOn (fun t:ℝ=>‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2)
       (Set.Icc T (2*T)) :=
     ((q105 k hk2).continuousOn.comp (by fun_prop) fun t ht=>by
       have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
       rw [← h38]; exact q102 (by norm_num) (by linarith [ht.1])).norm.pow 2
   have hpt_l: ∀ t∈Set.Ioc T (2*T),
       ‖f ((3/8:ℂ)+(t:ℂ)*I)‖ ≤
         (max 1 Cχ^2*T^(-(k:ℝ)/8))*‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2:=by
     intro t ht
     dsimp [f]
     rw [norm_mul,norm_pow]
     have h1:=hchi_k_le (3/8) (by norm_num) t (by linarith [ht.1])
     have h38: ((3/8:ℝ):ℂ)=(3/8:ℂ):=by push_cast; rfl
     rw [h38] at h1
     have hpow_le: t^((k:ℝ)*(3/8 - 1/2:ℝ))≤ T^(-(k:ℝ)/8):=by
       have heq: (k:ℝ)*(3/8 - 1/2:ℝ)=-(k:ℝ)/8:=by ring
       rw [heq,show -(k:ℝ)/8=-((k:ℝ)/8) by ring,rpow_neg (by linarith [ht.1]),rpow_neg (by linarith)]
       exact inv_anti₀ (by positivity) (rpow_le_rpow (by linarith) ht.1.le (by positivity))
     exact mul_le_mul_of_nonneg_right
       (h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))) (sq_nonneg _)
   calc ‖∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I)‖
      ≤ ∫ t in T..(2*T),(max 1 Cχ^2*T^(-(k:ℝ)/8)) *
           ‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2 :=
         intervalIntegral.norm_integral_le_of_norm_le hT_le (Eventually.of_forall hpt_l)
           ((continuousOn_const.mul hcont_l).intervalIntegrable_of_Icc hT_le)
     _ = (max 1 Cχ^2*T^(-(k:ℝ)/8)) *
           ∫ t in T..(2*T),‖q81 k ((3/8:ℂ)+(t:ℂ)*I)‖^2 :=
         intervalIntegral.integral_const_mul _ _
     _ ≤ (max 1 Cχ^2*T^(-(k:ℝ)/8)) *
           (C38*T^(1+(k:ℝ)/8)*(Real.log T+1)^(k^2 - 1)) :=
         mul_le_mul_of_nonneg_left (h38_L2 T hT) (by positivity)
     _ = C_vert*(T^(-(k:ℝ)/8)*T^(1+(k:ℝ)/8))*(Real.log T+1)^(k^2 - 1):=by dsimp [C_vert]; ring
     _ = C_vert*T*(Real.log T+1)^(k^2 - 1):=by rw [← rpow_add (by linarith),show -(k:ℝ)/8+(1+(k:ℝ)/8)=1 by ring,rpow_one]
 have hhoriz_bound: ∀ t₀:ℝ,T≤ t₀->t₀≤ 2*T ->
     ‖∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+(t₀:ℂ)*I)‖ ≤
       C_horiz*T*(Real.log T+1)^(k^2 - 1):=by
   intro t₀ ht0_ge ht0_le
   have hpt_h: ∀ σ∈Set.uIoc (3/8:ℝ) (1/2),
       ‖f ((σ:ℂ)+(t₀:ℂ)*I)‖≤ C_horiz*T*(Real.log T+1)^(k^2 - 1):=by
     intro σ hσ_u
     rw [Set.uIoc_of_le (by norm_num: (3/8:ℝ)≤ 1/2)] at hσ_u
     have hσ: σ∈Set.Icc (3/8:ℝ) (1/2):=⟨hσ_u.1.le,hσ_u.2⟩
     have h1:=hchi_k_le σ hσ t₀ (by linarith)
     have h2:=hpt σ hσ t₀ (by linarith)
     have hpow_comb: t₀^((k:ℝ)*(σ - 1/2))*(t₀^((k:ℝ)*(1 - σ)/2))^2=t₀^((k:ℝ)/2):=by
       rw [← rpow_natCast _ 2,← rpow_mul (by linarith),← rpow_add (by linarith)]
       congr 1; push_cast; ring
     have ht0_pow: t₀^((k:ℝ)/2)≤ 2*T:=by
       have hle1: t₀^((k:ℝ)/2)≤ t₀:=by
         rcases hk with rfl | rfl
         · exact (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one t₀)
         · norm_num
       linarith
     have hlog_pow: ((Real.log t₀+1)^(k - 1))^2≤ 4*(Real.log T+1)^(k^2 - 1):=by
       rcases hk with rfl | rfl
       · norm_num
       · simp only [show 2 - 1=1 by decide,pow_one,show 2^2 - 1=3 by decide]
         have hlog2: Real.log 2≤ 1:=by
           have:=log_le_sub_one_of_pos (by norm_num: (0:ℝ) < 2); linarith
         have hlog_le: Real.log t₀+1≤ 2*(Real.log T+1):=by
           have h1: Real.log t₀≤ Real.log (2*T):=log_le_log (by linarith) ht0_le
           rw [Real.log_mul (by norm_num) (by linarith)] at h1
           have hlogT: 0≤ Real.log T:=log_nonneg (by linarith)
           linarith
         have hsq: (Real.log t₀+1)^2≤ 4*(Real.log T+1)^2:=by
           calc (Real.log t₀+1)^2≤ (2*(Real.log T+1))^2 :=
                 pow_le_pow_left₀ (by linarith [log_nonneg (by linarith: (1:ℝ)≤ t₀)]) hlog_le 2
             _ = 4*(Real.log T+1)^2:=by ring
         have hcub: (Real.log T+1)^2≤ (Real.log T+1)^3:=pow_le_pow_right₀ (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)]) (by norm_num)
         linarith
     have ht0_pos: 0 < t₀:=by linarith
     dsimp [f]
     rw [norm_mul,norm_pow]
     calc ‖(chi ((σ:ℂ)+(t₀:ℂ)*I)^k)⁻¹‖*‖q81 k ((σ:ℂ)+(t₀:ℂ)*I)‖^2
        ≤ (max 1 Cχ^2*t₀^((k:ℝ)*(σ - 1/2))) *
             (Cpt*t₀^((k:ℝ)*(1 - σ)/2)*(Real.log t₀+1)^(k - 1))^2 :=
           mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (by positivity)
       _ = max 1 Cχ^2*Cpt^2 *
             (t₀^((k:ℝ)*(σ - 1/2))*(t₀^((k:ℝ)*(1 - σ)/2))^2) *
             ((Real.log t₀+1)^(k - 1))^2:=by ring
       _ = max 1 Cχ^2*Cpt^2*t₀^((k:ℝ)/2)*((Real.log t₀+1)^(k - 1))^2:=by rw [hpow_comb]
       _ ≤ max 1 Cχ^2*Cpt^2*(2*T)*(4*(Real.log T+1)^(k^2 - 1)):=by
           have hnn_log: 0≤ ((Real.log t₀+1)^(k - 1))^2:=sq_nonneg _
           gcongr
       _ ≤ C_horiz*T*(Real.log T+1)^(k^2 - 1):=by
           dsimp [C_horiz]
           have hnn: 0≤ max 1 Cχ^2*Cpt^2*T*(Real.log T+1)^(k^2 - 1):=mul_nonneg (by positivity) (pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)]) _)
           nlinarith
   have hle:=intervalIntegral.norm_integral_le_of_norm_le_const hpt_h
   have hlen: |(1/2:ℝ) - 3/8|≤ 1:=by norm_num
   have hC_nn: 0≤ C_horiz*T*(Real.log T+1)^(k^2 - 1):=mul_nonneg (by positivity) (pow_nonneg (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)]) _)
   exact hle.trans (mul_le_of_le_one_right hC_nn hlen)
 have hnorm_I: ‖∫ t in T..(2*T),f ((1/2:ℂ)+(t:ℂ)*I)‖ =
     ‖I*∫ t in T..(2*T),f ((1/2:ℂ)+(t:ℂ)*I)‖:=by
   rw [norm_mul,norm_I,one_mul]
 rw [show (∫ t in T..(2*T),(chi ((1/2:ℂ)+(t:ℂ)*I)^k)⁻¹ *
     q81 k ((1/2:ℂ)+(t:ℂ)*I)^2) =
     ∫ t in T..(2*T),f ((1/2:ℂ)+(t:ℂ)*I) from rfl,hnorm_I,hhalf_eq]
 have htri: ‖I*(∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I)) -
       (∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+(T:ℂ)*I)) +
       (∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+((2*T:ℝ):ℂ)*I))‖ ≤
     ‖∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I)‖ +
     ‖∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+(T:ℂ)*I)‖ +
     ‖∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+((2*T:ℝ):ℂ)*I)‖:=by
   calc _ ≤ ‖I*(∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I)) -
             (∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+(T:ℂ)*I))‖ +
           ‖∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+((2*T:ℝ):ℂ)*I)‖:=norm_add_le _ _
     _ ≤ ‖I*(∫ t in T..(2*T),f ((3/8:ℂ)+(t:ℂ)*I))‖ +
           ‖∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+(T:ℂ)*I)‖ +
           ‖∫ σ in (3/8:ℝ)..(1/2),f ((σ:ℂ)+((2*T:ℝ):ℂ)*I)‖ :=
           add_le_add (norm_sub_le _ _) le_rfl
     _ = _:=by rw [norm_mul,norm_I,one_mul]
 calc _ ≤ C_vert*T*(Real.log T+1)^(k^2 - 1) +
       C_horiz*T*(Real.log T+1)^(k^2 - 1) +
       C_horiz*T*(Real.log T+1)^(k^2 - 1) :=
       htri.trans (add_le_add (add_le_add hleft_bound (hhoriz_bound T le_rfl hT_le))
         (hhoriz_bound (2*T) hT_le le_rfl))
   _ = (C_vert+2*C_horiz)*T*(Real.log T+1)^(k^2 - 1):=by ring
end KSCross

namespace KSMain
open Complex (I norm_cpow_eq_rpow_re_of_pos mem_slitPlane_iff norm_real norm_exp norm_conj norm_I ofReal_cpow ofReal_re ofReal_im ofReal_mul ofReal_add ofReal_sub ofReal_neg cpow_add cpow_neg cpow_def_of_ne_zero cpow_ne_zero_iff abs_im_le_norm abs_re_le_norm Gammaℝ_def Gamma_ne_zero_of_re_pos differentiableAt_Gamma normSq_eq_norm_sq conj_conj mul_conj div_ofNat_re add_re mul_re I_re I_im sub_re one_re continuous_ofReal continuous_re continuous_im continuous_conj exp_ne_zero re_add_im norm_ofNat)
open Real (log exp sqrt rpow_add rpow_mul rpow_neg rpow_one rpow_natCast rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow mul_rpow div_rpow rpow_pos_of_pos rpow_nonneg log_nonneg log_le_log log_pos log_pow log_rpow log_le_sub_one_of_pos exp_pos exp_le_exp sqrt_mul sqrt_sq sqrt_pos sqrt_nonneg sqrt_le_sqrt mul_self_sqrt one_le_sqrt pi_pos pi_gt_three norm_of_nonneg norm_eq_abs dist_eq tendsto_log_atTop)
open KSWork KSGamma KSMVT KSDiv KSAFE KSCross
open Finset (Icc Ioc range sum_congr sum_le_sum mem_Icc mem_Ioc mem_filter sum_mul mul_sum sum_add_distrib sum_div sum_nonneg sum_union sum_le_sum_of_subset_of_nonneg sum_const sum_range_succ abs_sum_le_sum_abs sum_comm)
open Nat (cast_nonneg cast_one cast_zero cast_mul cast_add floor_le lt_floor_add_one le_floor_iff floor_pos floor_mono one_le_iff_ne_zero succ_le_of_lt)
noncomputable def q118 (k:ℕ):ℝ:=if k=1 then 1 else 1/(2*Real.pi^2)
lemma q119 (k:ℕ): 0 < q118 k:=by
 unfold q118
 split_ifs
 · norm_num
 · positivity
lemma q120 {x: ℝ} (hx: 0 < x): log x≤ 16*x^(1/16:ℝ):=by
 have h1:=log_le_sub_one_of_pos (rpow_pos_of_pos hx (1/16:ℝ))
 rw [log_rpow hx] at h1
 linarith
lemma q121 {x: ℝ} (hx: 0 < x): log x≤ 2*sqrt x:=by
 have h1:=log_le_sub_one_of_pos (sqrt_pos.mpr hx)
 rw [Real.log_sqrt hx.le] at h1
 linarith
lemma q122 :
   Continuous (fun t:ℝ=>riemannZeta ((1/2:ℂ)+(t:ℂ)*I)):=by
 rw [continuous_iff_continuousAt]
 intro t
 have hne1: ((1/2:ℂ)+(t:ℂ)*I)≠1:=by intro h; have:=congr_arg Complex.re h; simp at this
 have hc: Continuous (fun τ:ℝ=>(1/2:ℂ)+(τ:ℂ)*I):=by fun_prop
 have hcomp:=(differentiableAt_riemannZeta hne1).continuousAt.comp
   (g:=riemannZeta) (f:=fun τ:ℝ=>(1/2:ℂ)+(τ:ℂ)*I) hc.continuousAt
 simpa [Function.comp_def] using hcomp
lemma q123 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ X:ℝ,1≤ X ->
     |∑ n∈Icc 1 ⌊X⌋₊,‖q84 k n‖^2/(n:ℝ) -
       (q118 k/2)*(log X)^(k^2)*(if k=1 then 2 else 1)| ≤
       C*(log X+1)^(k^2 - 1):=by
 rcases hk with rfl | rfl
 · refine ⟨2,by norm_num,fun X hX=>?_⟩
   simp only [q118,↓reduceIte,one_pow,pow_one,tsub_self,pow_zero,mul_one]
   have hcoeff: ∑ n∈Icc 1 ⌊X⌋₊,‖q84 1 n‖^2/(n:ℝ) =
       ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ):=by
     refine sum_congr rfl fun n hn=>?_
     have hn0: n≠0:=by have:=(mem_Icc.mp hn).1; omega
     simp [q84,hn0]
   rw [hcoeff]
   have hN1: 1≤ ⌊X⌋₊:=one_le_iff_ne_zero.mpr (floor_pos.mpr hX).ne'
   have hup: ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ)≤ log X+1:=by
     have h1:=q45 ⌊X⌋₊ hN1
     have h2: log (⌊X⌋₊:ℝ)≤ log X:=log_le_log (by exact_mod_cast hN1) (floor_le (by linarith))
     linarith
   have hlo: log X≤ ∑ n∈Icc 1 ⌊X⌋₊,(1:ℝ)/(n:ℝ):=by
     have h1:=q46 ⌊X⌋₊ hN1
     push_cast at h1
     have h2: log X≤ log ((⌊X⌋₊:ℝ)+1):=log_le_log (by linarith) (lt_floor_add_one X).le
     linarith
   have hsimp: (1:ℝ)/2*log X*2=log X:=by ring
   rw [hsimp,abs_le]
   constructor <;> linarith
 · obtain ⟨C,hC,hasymp⟩:=q69
   refine ⟨C,hC,fun X hX=>?_⟩
   simp only [q118,show (2:ℕ)≠1 by decide,↓reduceIte,mul_one,show 2^2=4 by decide,show 4 - 1=3 by decide]
   have hcoeff: ∑ n∈Icc 1 ⌊X⌋₊,‖q84 2 n‖^2/(n:ℝ) =
       ∑ n∈Icc 1 ⌊X⌋₊,(n.divisors.card:ℝ)^2/(n:ℝ) :=
     sum_congr rfl fun n _=>by simp [q84]
   rw [hcoeff]
   have hconst: 1/(2*Real.pi^2)/2*log X^4=log X^4/(4*Real.pi^2):=by ring
   rw [hconst]
   exact hasymp X hX
lemma q124 {a b: ℝ} (hab: a≤ b) {u v:ℝ->ℝ}
   (hu: ContinuousOn u (Set.Icc a b)) (hv: ContinuousOn v (Set.Icc a b))
   (hu0: ∀ t∈Set.Icc a b,0≤ u t) (hv0: ∀ t∈Set.Icc a b,0≤ v t) :
   ∫ t in a..b,u t*v t ≤
     sqrt (∫ t in a..b,u t^2)*sqrt (∫ t in a..b,v t^2):=by
 set A:=∫ t in a..b,u t^2
 set B:=∫ t in a..b,u t*v t
 set C:=∫ t in a..b,v t^2
 have hiu2: IntervalIntegrable (fun t=>u t^2) volume a b:=(hu.pow 2).intervalIntegrable_of_Icc hab
 have hiv2: IntervalIntegrable (fun t=>v t^2) volume a b:=(hv.pow 2).intervalIntegrable_of_Icc hab
 have hiuv: IntervalIntegrable (fun t=>u t*v t) volume a b:=(hu.mul hv).intervalIntegrable_of_Icc hab
 have hA0: 0≤ A:=intervalIntegral.integral_nonneg hab fun t _=>sq_nonneg (u t)
 have hB0: 0≤ B:=intervalIntegral.integral_nonneg hab fun t ht=>mul_nonneg (hu0 t ht) (hv0 t ht)
 have hC0: 0≤ C:=intervalIntegral.integral_nonneg hab fun t _=>sq_nonneg (v t)
 have hquad: ∀ r:ℝ,0≤ r^2*A - 2*r*B+C:=by
   intro r
   have hnn: 0≤ ∫ t in a..b,(r*u t - v t)^2:=intervalIntegral.integral_nonneg hab fun t _=>sq_nonneg _
   have hexp: ∫ t in a..b,(r*u t - v t)^2=r^2*A - 2*r*B+C:=by
     have hpt: ∀ t,(r*u t - v t)^2=r^2*u t^2 - 2*r*(u t*v t)+v t^2:=fun t=>by ring
     simp_rw [hpt]
     have h1: IntervalIntegrable (fun t=>r^2*u t^2) volume a b:=hiu2.const_mul (r^2)
     have h2: IntervalIntegrable (fun t=>2*r*(u t*v t)) volume a b:=hiuv.const_mul (2*r)
     rw [intervalIntegral.integral_add (h1.sub h2) hiv2,intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
   linarith
 have hBsq: B^2≤ A*C:=by
   by_cases hA: A=0
   · by_contra hlt
     push Not at hlt
     rw [hA,zero_mul] at hlt
     have hBpos: 0 < B:=by nlinarith only [hB0,hlt]
     have hq:=hquad ((C+1)/(2*B))
     rw [hA,mul_zero,zero_sub] at hq
     have hsimp: 2*((C+1)/(2*B))*B=C+1:=by field_simp [hBpos.ne']
     linarith
   · have hApos: 0 < A:=lt_of_le_of_ne hA0 (Ne.symm hA)
     have hq:=hquad (B/A)
     have hmul: 0≤ A*((B/A)^2*A - 2*(B/A)*B+C):=mul_nonneg hA0 hq
     have hsimp: A*((B/A)^2*A - 2*(B/A)*B+C)=A*C - B^2:=by field_simp [hApos.ne']; ring
     linarith
 calc B=sqrt (B^2):=(sqrt_sq hB0).symm
   _ ≤ sqrt (A*C):=sqrt_le_sqrt hBsq
   _ = sqrt A*sqrt C:=sqrt_mul hA0 C
lemma q125 {a b: ℝ} (hab: a≤ b) {f g:ℝ->ℂ}
   (hf: ContinuousOn f (Set.Icc a b)) (hg: ContinuousOn g (Set.Icc a b)) :
   |(∫ t in a..b,‖f t+g t‖^2) - (∫ t in a..b,‖f t‖^2)| ≤
     2*sqrt (∫ t in a..b,‖f t‖^2)*sqrt (∫ t in a..b,‖g t‖^2)+∫ t in a..b,‖g t‖^2:=by
 have hif: IntervalIntegrable (fun t=>‖f t‖^2) volume a b:=(hf.norm.pow 2).intervalIntegrable_of_Icc hab
 have hig: IntervalIntegrable (fun t=>‖g t‖^2) volume a b:=(hg.norm.pow 2).intervalIntegrable_of_Icc hab
 have hifg: IntervalIntegrable (fun t=>‖f t+g t‖^2) volume a b:=((hf.add hg).norm.pow 2).intervalIntegrable_of_Icc hab
 have hics: IntervalIntegrable (fun t=>2*(‖f t‖*‖g t‖)+‖g t‖^2) volume a b:=((continuousOn_const.mul (hf.norm.mul hg.norm)).add (hg.norm.pow 2)).intervalIntegrable_of_Icc hab
 have hpt: ∀ t∈Set.Icc a b,|‖f t+g t‖^2 - ‖f t‖^2|≤ 2*(‖f t‖*‖g t‖)+‖g t‖^2:=by
   intro t _
   have h1: ‖f t+g t‖≤ ‖f t‖+‖g t‖:=norm_add_le _ _
   have h2: ‖f t‖≤ ‖f t+g t‖+‖g t‖:=by
     have:=norm_sub_le (f t+g t) (g t)
     simpa using this
   rw [abs_le]
   constructor <;> nlinarith only [h1,h2,norm_nonneg (f t),norm_nonneg (g t),norm_nonneg (f t+g t)]
 have hsub: (∫ t in a..b,‖f t+g t‖^2) - (∫ t in a..b,‖f t‖^2) =
     ∫ t in a..b,(‖f t+g t‖^2 - ‖f t‖^2):=(intervalIntegral.integral_sub hifg hif).symm
 rw [hsub]
 have habs: |∫ t in a..b,(‖f t+g t‖^2 - ‖f t‖^2)| ≤
     ∫ t in a..b,(2*(‖f t‖*‖g t‖)+‖g t‖^2):=by
   have h1:=intervalIntegral.norm_integral_le_of_norm_le hab
     (Eventually.of_forall fun t ht=>by rw [norm_eq_abs]; exact hpt t ⟨ht.1.le,ht.2⟩)
     hics
   rwa [norm_eq_abs] at h1
 have hsplit: ∫ t in a..b,(2*(‖f t‖*‖g t‖)+‖g t‖^2) =
     2*(∫ t in a..b,‖f t‖*‖g t‖)+∫ t in a..b,‖g t‖^2:=by
   have hi1: IntervalIntegrable (fun t=>2*(‖f t‖*‖g t‖)) volume a b:=(continuousOn_const.mul (hf.norm.mul hg.norm)).intervalIntegrable_of_Icc hab
   rw [intervalIntegral.integral_add hi1 hig,intervalIntegral.integral_const_mul]
 have hcs:=q124 hab hf.norm hg.norm
   (fun t _=>norm_nonneg _) (fun t _=>norm_nonneg _)
 linarith
lemma q126 (k:ℕ) (hk: k=1∨k=2) {T: ℝ} (hT: (17:ℝ)^16≤ T) :
   1≤ T^((k:ℝ)/2)/(log T+1)^4:=by
 have hT200: 200≤ T:=by
   have h17: (200:ℝ)≤ (17:ℝ)^16:=by norm_num
   linarith
 have hT_pos: 0 < T:=by linarith
 have hlogT_nn: 0≤ log T:=log_nonneg (by linarith)
 have hL_pos: 0 < log T+1:=by linarith
 rw [one_le_div (by positivity)]
 have hlog_bd: log T+1≤ 17*T^(1/16:ℝ):=by
   have h1:=q120 hT_pos
   have h2: (1:ℝ)≤ T^(1/16:ℝ):=one_le_rpow (by linarith) (by norm_num)
   linarith
 have hpow4: (log T+1)^4≤ (17:ℝ)^4*T^(1/4:ℝ):=by
   calc (log T+1)^4≤ (17*T^(1/16:ℝ))^4 :=
         pow_le_pow_left₀ hL_pos.le hlog_bd 4
     _ = (17:ℝ)^4*(T^(1/16:ℝ))^4:=mul_pow _ _ _
     _ = (17:ℝ)^4*T^(1/4:ℝ):=by
         rw [← rpow_natCast (T^(1/16:ℝ)) 4,← rpow_mul hT_pos.le]
         norm_num
 have h17_le: (17:ℝ)^4≤ T^(1/4:ℝ):=by
   have h1: ((17:ℝ)^16)^(1/4:ℝ)≤ T^(1/4:ℝ):=rpow_le_rpow (by positivity) hT (by norm_num)
   have h2: ((17:ℝ)^16)^(1/4:ℝ)=(17:ℝ)^4:=by
     rw [← rpow_natCast (17:ℝ) 16,← rpow_mul (by norm_num)]
     norm_num
   rwa [h2] at h1
 have hmul: (17:ℝ)^4*T^(1/4:ℝ)≤ T^(1/2:ℝ):=by
   calc (17:ℝ)^4*T^(1/4:ℝ)≤ T^(1/4:ℝ)*T^(1/4:ℝ) :=
         mul_le_mul_of_nonneg_right h17_le (by positivity)
     _ = T^(1/2:ℝ):=by rw [← rpow_add hT_pos]; norm_num
 have hX_ge: T^(1/2:ℝ)≤ T^((k:ℝ)/2):=by
   refine rpow_le_rpow_of_exponent_le (by linarith) ?_
   rcases hk with rfl | rfl <;> norm_num
 linarith
lemma q127 (k:ℕ) (hk: k=1∨k=2) {T: ℝ} (hT: (17:ℝ)^16≤ T) :
   let X₁:=T^((k:ℝ)/2)/(log T+1)^4
   |(q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1) -
     (q118 k/2)*log T^(k^2)| ≤
     8*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
 dsimp only
 have h17_200: (200:ℝ)≤ (17:ℝ)^16:=by norm_num
 have hT200: 200≤ T:=by linarith
 have hT_pos: 0 < T:=by linarith
 have hlogT_nn: 0≤ log T:=log_nonneg (by linarith)
 have hL_pos: 0 < log T+1:=by linarith
 have hX1_ge1: 1≤ T^((k:ℝ)/2)/(log T+1)^4:=q126 k hk hT
 have hlogX1_nn: 0≤ log (T^((k:ℝ)/2)/(log T+1)^4):=log_nonneg hX1_ge1
 have hlogX1_eq: log (T^((k:ℝ)/2)/(log T+1)^4) =
     ((k:ℝ)/2)*log T - 4*log (log T+1):=by
   rw [Real.log_div (by positivity) (by positivity),log_rpow hT_pos,log_pow]
   push_cast; ring
 have hloglog_le: log (log T+1)≤ 2*sqrt (log T+1):=q121 hL_pos
 rcases hk with rfl | rfl
 · simp only [q118,↓reduceIte,one_pow,pow_one,tsub_self,pow_zero,mul_one]
   have heq: (1:ℝ)/2*log (T^((1:ℕ)/2:ℝ)/(log T+1)^4)*2 -
       1/2*log T=-(4*log (log T+1)):=by
     rw [hlogX1_eq]; norm_num; ring
   rw [heq,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith)))]
   linarith
 · simp only [q118,show (2:ℕ)≠1 by decide,↓reduceIte,mul_one,
     show 2^2=4 by decide,show 4 - 1=3 by decide]
   set a:=log T
   set b:=4*log (log T+1)
   have hx1_eq: log (T^(((2:ℕ):ℝ)/2)/(log T+1)^4)=a - b:=by rw [hlogX1_eq]; dsimp [a,b]; norm_num
   rw [hx1_eq]
   have hb_nn: 0≤ b:=mul_nonneg (by norm_num) (log_nonneg (by linarith))
   have hab_nn: 0≤ a - b:=by rw [← hx1_eq]; exact hlogX1_nn
   have hdiff4: |((a - b)^4 - a^4)|≤ 4*b*a^3:=by
     have hfac: (a - b)^4 - a^4=-(b*(a^3+a^2*(a - b)+a*(a - b)^2+(a - b)^3)):=by ring
     rw [hfac,abs_neg,abs_of_nonneg (mul_nonneg hb_nn (by positivity))]
     have h1: a - b≤ a:=by linarith
     have h2: a^2*(a - b)≤ a^3:=mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
     have h3: a*(a - b)^2≤ a^3:=by
       have hsq: (a - b)^2≤ a^2:=pow_le_pow_left₀ hab_nn h1 2
       calc a*(a - b)^2≤ a*a^2:=mul_le_mul_of_nonneg_left hsq hlogT_nn
         _ = a^3:=by ring
     have h4: (a - b)^3≤ a^3:=pow_le_pow_left₀ hab_nn h1 3
     have hsum: a^3+a^2*(a - b)+a*(a - b)^2+(a - b)^3≤ 4*a^3:=by linarith
     calc b*(a^3+a^2*(a - b)+a*(a - b)^2+(a - b)^3)
        ≤ b*(4*a^3):=mul_le_mul_of_nonneg_left hsum hb_nn
       _ = 4*b*a^3:=by ring
   have hpi: 1/(2*Real.pi^2)/2≤ 1/4:=by
     have hpi3: (3:ℝ) < Real.pi:=pi_gt_three
     have hpi2: 4≤ Real.pi^2:=by nlinarith only [hpi3]
     rw [div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
     linarith
   have ha3: a^3≤ (a+1)^3:=pow_le_pow_left₀ hlogT_nn (by linarith) 3
   have hfactor: 1/(2*Real.pi^2)/2*(a - b)^4 - 1/(2*Real.pi^2)/2*a^4 =
       (1/(2*Real.pi^2)/2)*((a - b)^4 - a^4):=by ring
   rw [hfactor,abs_mul,abs_of_pos (by positivity)]
   calc (1/(2*Real.pi^2)/2)*|(a - b)^4 - a^4|
      ≤ (1/4)*(4*b*a^3):=mul_le_mul hpi hdiff4 (abs_nonneg _) (by norm_num)
     _ = b*a^3:=by ring
     _ ≤ (8*sqrt (a+1))*(a+1)^3:=mul_le_mul (by dsimp [b]; linarith) ha3 (by positivity) (by positivity)
lemma q128 (k:ℕ) (hk: k=1∨k=2) :
   ∃ K_M K_dir:ℝ,0 < K_M∧0 < K_dir∧∀ T:ℝ,(17:ℝ)^16≤ T ->
     let N₁:=⌊T^((k:ℝ)/2)/(log T+1)^4⌋₊
     let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^(1/2:ℝ):ℝ):ℂ)
     (∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ)≤ K_dir*(log T+1)^(k^2)) ∧
     |(∫ t in T..(2*T),‖∑ n∈Icc 1 N₁,c_coeff n*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
       (q118 k/2)*T*log T^(k^2)| ≤
       K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
 obtain ⟨Cd,hCd,hdir⟩:=q123 k hk
 let K_dir:ℝ:=2+Cd
 let K_M:ℝ:=4*K_dir+16+Cd
 refine ⟨K_M,K_dir,by positivity,by positivity,fun T hT=>?_⟩
 dsimp only
 have h17_200: (200:ℝ)≤ (17:ℝ)^16:=by norm_num
 have hT200: 200≤ T:=by linarith
 have hT_pos: 0 < T:=by linarith
 have hlogT_nn: 0≤ log T:=log_nonneg (by linarith)
 have hL_pos: 0 < log T+1:=by linarith
 have hX_le_T: T^((k:ℝ)/2)≤ T:=by
   rcases hk with rfl | rfl
   · exact (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one T)
   · norm_num
 let X₁:ℝ:=T^((k:ℝ)/2)/(log T+1)^4
 have hX1_ge1: 1≤ X₁:=q126 k hk hT
 have hX1_le_T: X₁≤ T:=(div_le_self (by positivity) (one_le_pow₀ (by linarith))).trans hX_le_T
 let N₁:ℕ:=⌊X₁⌋₊
 have hN1_ge1: 1≤ N₁:=one_le_iff_ne_zero.mpr (floor_pos.mpr hX1_ge1).ne'
 have hlogX1_nn: 0≤ log X₁:=log_nonneg hX1_ge1
 have hlogX1_le: log X₁≤ log T:=log_le_log (by linarith) hX1_le_T
 have hsum_N1_asymp:=hdir X₁ hX1_ge1
 have hsum_N1_le: ∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) ≤
     K_dir*(log T+1)^(k^2):=by
   have h1:=(abs_le.mp hsum_N1_asymp).2
   have hpow_le: (log X₁+1)^(k^2 - 1)≤ (log T+1)^(k^2) :=
     (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
       (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
   have hc_le: (q118 k/2)*(if k=1 then 2 else 1)≤ 2:=by
     rcases hk with rfl | rfl
     · simp [q118]
     · simp only [q118,show (2:ℕ)≠1 by decide,↓reduceIte,mul_one]
       have hpi3: (3:ℝ) < Real.pi:=pi_gt_three
       have hpi2: 1≤ Real.pi^2:=by nlinarith only [hpi3]
       rw [div_div,div_le_iff₀ (by positivity)]; linarith
   have hlp: log X₁^(k^2)≤ (log T+1)^(k^2):=pow_le_pow_left₀ hlogX1_nn (by linarith) _
   have hmain_le: (q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1) ≤
       2*(log T+1)^(k^2):=by
     calc (q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1)
        =((q118 k/2)*(if k=1 then 2 else 1))*log X₁^(k^2):=by ring
       _ ≤ 2*(log T+1)^(k^2):=mul_le_mul hc_le hlp (by positivity) (by norm_num)
   have hcd_le: Cd*(log X₁+1)^(k^2 - 1)≤ Cd*(log T+1)^(k^2):=mul_le_mul_of_nonneg_left hpow_le hCd.le
   dsimp [K_dir]
   linarith
 refine ⟨hsum_N1_le,?_⟩
 let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^(1/2:ℝ):ℝ):ℂ)
 have hmvt:=q47 (T:=T) (by linarith) N₁ hN1_ge1 c_coeff
 have hdiag_eq: ∑ n∈Icc 1 N₁,‖c_coeff n‖^2 =
     ∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ):=by
   refine sum_congr rfl fun n hn=>?_
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast (mem_Icc.mp hn).1
   dsimp [c_coeff]
   rw [norm_div,norm_real,norm_of_nonneg (by positivity),div_pow,← rpow_natCast ((n:ℝ)^(1/2:ℝ)) 2,← rpow_mul hn_pos.le]
   norm_num
 rw [hdiag_eq] at hmvt
 have hN1_le_X1: (N₁:ℝ)≤ X₁:=floor_le (by positivity)
 have hlogN1_le: log (N₁:ℝ)+1≤ log T+1:=by linarith [log_le_log (by exact_mod_cast hN1_ge1) (hN1_le_X1.trans hX1_le_T)]
 have hmvt_err: 4*(N₁:ℝ)*(log (N₁:ℝ)+1) *
     ∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) ≤
     4*K_dir*T*(log T+1)^(k^2 - 1):=by
   have hN1_bd: (N₁:ℝ)*(log (N₁:ℝ)+1)≤ T/(log T+1)^3:=by
     have h1: (N₁:ℝ)≤ T/(log T+1)^4:=hN1_le_X1.trans (div_le_div_of_nonneg_right hX_le_T (by positivity))
     calc (N₁:ℝ)*(log (N₁:ℝ)+1)
        ≤ (T/(log T+1)^4)*(log T+1) :=
           mul_le_mul h1 hlogN1_le (by linarith [log_nonneg (by exact_mod_cast hN1_ge1: (1:ℝ)≤ N₁)])
             (by positivity)
       _ = T/(log T+1)^3:=by field_simp [hL_pos.ne']
   have hpow_div: (log T+1)^(k^2)/(log T+1)^3≤ (log T+1)^(k^2 - 1):=by
     rw [div_le_iff₀ (by positivity)]
     have hge1: (1:ℝ)≤ (log T+1)^2:=one_le_pow₀ (by linarith)
     have hexp: (log T+1)^(k^2 - 1)*(log T+1)^3 =
         (log T+1)^(k^2)*(log T+1)^2:=by
       rcases hk with rfl | rfl <;> ring
     rw [hexp]
     exact le_mul_of_one_le_right (by positivity) hge1
   calc 4*(N₁:ℝ)*(log (N₁:ℝ)+1)*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ)
      ≤ 4*(T/(log T+1)^3)*(K_dir*(log T+1)^(k^2)):=mul_le_mul (by linarith) hsum_N1_le (sum_nonneg fun _ _=>by positivity) (by positivity)
     _ = 4*K_dir*T*((log T+1)^(k^2)/(log T+1)^3):=by ring
     _ ≤ 4*K_dir*T*(log T+1)^(k^2 - 1):=mul_le_mul_of_nonneg_left hpow_div (by positivity)
 have hmain_diff:=q127 k hk hT
 have hsq_ge1: 1≤ sqrt (log T+1):=one_le_sqrt.mpr (by linarith)
 have hdiag_err: |T*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) -
     (q118 k/2)*T*log T^(k^2)| ≤
     (Cd+8)*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
   have hfac: T*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) -
       (q118 k/2)*T*log T^(k^2) =
       T*((∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) -
           (q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1)) +
         ((q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1) -
           (q118 k/2)*log T^(k^2))):=by ring
   rw [hfac,abs_mul,abs_of_pos hT_pos]
   have h1: |∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) -
       (q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1)| ≤
       Cd*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
     have hp: (log X₁+1)^(k^2 - 1)≤ (log T+1)^(k^2 - 1):=pow_le_pow_left₀ (by linarith) (by linarith) _
     calc _ ≤ Cd*(log X₁+1)^(k^2 - 1):=hsum_N1_asymp
       _ ≤ Cd*(log T+1)^(k^2 - 1):=mul_le_mul_of_nonneg_left hp hCd.le
       _ ≤ Cd*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
           have hle: Cd*(log T+1)^(k^2 - 1)*1 ≤
               Cd*(log T+1)^(k^2 - 1)*sqrt (log T+1) :=
             mul_le_mul_of_nonneg_left hsq_ge1 (by positivity)
           linarith
   calc T*|_+_|
      ≤ T*(|∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) -
           (q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1)| +
         |(q118 k/2)*log X₁^(k^2)*(if k=1 then 2 else 1) -
           (q118 k/2)*log T^(k^2)|) :=
         mul_le_mul_of_nonneg_left (abs_add_le _ _) hT_pos.le
     _ ≤ T*(Cd*sqrt (log T+1)*(log T+1)^(k^2 - 1) +
         8*sqrt (log T+1)*(log T+1)^(k^2 - 1)) :=
         mul_le_mul_of_nonneg_left (add_le_add h1 hmain_diff) hT_pos.le
     _ = (Cd+8)*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by ring
 have htri: |(∫ t in T..(2*T),‖∑ n∈Icc 1 N₁,c_coeff n*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
       (q118 k/2)*T*log T^(k^2)| ≤
     |(∫ t in T..(2*T),‖∑ n∈Icc 1 N₁,c_coeff n*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
       T*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ)| +
     |T*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) - (q118 k/2)*T*log T^(k^2)|:=by
   have:=abs_add_le
     ((∫ t in T..(2*T),‖∑ n∈Icc 1 N₁,c_coeff n*(n:ℂ)^(-(t:ℂ)*I)‖^2) -
       T*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ))
     (T*∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ) - (q118 k/2)*T*log T^(k^2))
   simpa using this
 have h1sq: 4*K_dir*T*(log T+1)^(k^2 - 1) ≤
     4*K_dir*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
   have hle:=mul_le_mul_of_nonneg_left hsq_ge1 (show 0≤ 4*K_dir*T*(log T+1)^(k^2 - 1) by positivity)
   linarith
 have hfinal: (4*K_dir+(Cd+8))*(T*sqrt (log T+1)*(log T+1)^(k^2 - 1)) ≤
     K_M*(T*sqrt (log T+1)*(log T+1)^(k^2 - 1)) :=
   mul_le_mul_of_nonneg_right (by dsimp [K_M]; linarith) (by positivity)
 linarith [htri,hmvt.trans hmvt_err,hdiag_err,h1sq,hfinal]
lemma q129 (k:ℕ) (hk: k=1∨k=2) :
   ∃ K1 K2:ℝ,0 < K1∧0 < K2∧∀ T:ℝ,(17:ℝ)^16≤ T ->
     let N:=⌊T^((k:ℝ)/2)⌋₊
     let N₁:=⌊T^((k:ℝ)/2)/(log T+1)^4⌋₊
     let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^(1/2:ℝ):ℝ):ℂ)
     (∫ t in T..(2*T),‖∑ n∈Icc 1 N₁,c_coeff n *
         q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I)*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
       K1*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)) ∧
     (∫ t in T..(2*T),‖∑ n∈Ioc N₁ N,c_coeff n *
         (1+q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I))*(n:ℂ)^(-(t:ℂ)*I)‖^2 ≤
       K2*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨Cd,hCd,hdir⟩:=q123 k hk
 obtain ⟨_,K_dir,_,hKdir_pos,hM⟩:=q128 k hk
 obtain ⟨Cm,hCm,hWm⟩:=q99 k hk2 (-1/4) (Or.inl rfl)
 let K1:ℝ:=800*Cm^2*K_dir
 let K2:ℝ:=800*(1+Cm)^2*(16+2*Cd)
 refine ⟨K1,K2,by positivity,by positivity,fun T hT=>?_⟩
 dsimp only
 have h17_200: (200:ℝ)≤ (17:ℝ)^16:=by norm_num
 have hT200: 200≤ T:=by linarith
 have hT_le: T≤ 2*T:=by linarith
 have hT_pos: 0 < T:=by linarith
 have hlogT_nn: 0≤ log T:=log_nonneg (by linarith)
 have hL_pos: 0 < log T+1:=by linarith
 have hσ: (1/2:ℝ)∈Set.Icc (3/8:ℝ) (1/2):=by norm_num
 have h12: ((1/2:ℝ):ℂ)=(1/2:ℂ):=by push_cast; rfl
 let X:ℝ:=T^((k:ℝ)/2)
 let X₁:ℝ:=X/(log T+1)^4
 have hX_le_T: X≤ T:=by
   dsimp [X]; rcases hk with rfl | rfl
   · exact (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one T)
   · norm_num
 have hX1_ge1: 1≤ X₁:=q126 k hk hT
 have hX1_le_X: X₁≤ X:=div_le_self (by positivity) (one_le_pow₀ (by linarith))
 have hX_ge1: 1≤ X:=hX1_ge1.trans hX1_le_X
 let N:ℕ:=⌊X⌋₊
 let N₁:ℕ:=⌊X₁⌋₊
 have hN1_le_N: N₁≤ N:=floor_mono hX1_le_X
 let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^(1/2:ℝ):ℝ):ℂ)
 have hc_sq: ∀ n:ℕ,1≤ n->‖c_coeff n‖^2=‖q84 k n‖^2/(n:ℝ):=by
   intro n hn
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn
   dsimp [c_coeff]
   rw [norm_div,norm_real,norm_of_nonneg (by positivity),div_pow,← rpow_natCast ((n:ℝ)^(1/2:ℝ)) 2,← rpow_mul hn_pos.le]
   norm_num
 have hsum_N1_le:=(hM T hT).1
 constructor
 ·
   let S1: Finset ℕ:=Icc 1 N₁
   have hS1: ∀ n∈S1,1≤ n:=fun n hn=>(mem_Icc.mp hn).1
   let w1:ℕ->ℝ->ℂ:=fun n t=>q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I)
   let w1':ℕ->ℝ->ℂ:=fun n t=>deriv (w1 n) t
   let B1:ℕ->ℝ:=fun _=>Cm/(log T+1)
   have hratio: ∀ n∈S1,∀ t∈Set.Icc T (2*T),
       (t^((k:ℝ)/2)/(n:ℝ))^(-1/4:ℝ)≤ 1/(log T+1):=by
     intro n hn t ht
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hS1 n hn
     have ht_pos: 0 < t:=by linarith [ht.1]
     have hn_le: (n:ℝ)≤ X₁:=(le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2
     have hdiv_ge: (log T+1)^4≤ t^((k:ℝ)/2)/(n:ℝ):=by
       rw [le_div_iff₀ hn_pos]
       calc (log T+1)^4*(n:ℝ)≤ (log T+1)^4*X₁ :=
             mul_le_mul_of_nonneg_left hn_le (by positivity)
         _ = X:=by dsimp [X₁]; field_simp [hL_pos.ne']
         _ ≤ t^((k:ℝ)/2):=rpow_le_rpow hT_pos.le ht.1 (by positivity)
     rw [show (-1/4:ℝ)=-(1/4:ℝ) by ring,rpow_neg (by positivity),one_div (log T+1)]
     refine inv_anti₀ hL_pos ?_
     have h4: ((log T+1)^4)^(1/4:ℝ)=log T+1:=by rw [← rpow_natCast (log T+1) 4,← rpow_mul hL_pos.le]; norm_num
     rw [← h4]
     exact rpow_le_rpow (by positivity) hdiv_ge (by norm_num)
   have hmvt:=q44 (T:=T) (by linarith) S1 hS1 c_coeff w1 w1' B1
     (fun _ _=>by positivity)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,_⟩:=hWm n (hS1 n hn) (1/2) hσ t (by linarith [ht.1])
       rw [h12] at hD; dsimp [w1,w1']; rwa [← hD.deriv] at hD)
     (fun n hn=>by
       have hc:=q107 k n hk2 (hS1 n hn) (-1/4) (by norm_num) (by norm_num) hσ (T:=T) (by linarith)
       simpa only [w1,w1',h12] using hc)
     (fun n hn=>by
       obtain ⟨h1,_⟩:=hWm n (hS1 n hn) (1/2) hσ T (by linarith)
       rw [h12] at h1; dsimp [w1,B1]
       exact h1.trans ((mul_le_mul_of_nonneg_left (hratio n hn T ⟨le_rfl,hT_le⟩) hCm.le).trans_eq (by ring)))
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,hDle⟩:=hWm n (hS1 n hn) (1/2) hσ t (by linarith [ht.1])
       rw [h12] at hD; dsimp [w1,w1',B1]; rw [hD.deriv]
       have ht_pos: 0 < t:=by linarith [ht.1]
       have h1: Cm/t≤ Cm/T:=div_le_div_of_nonneg_left hCm.le hT_pos ht.1
       calc ‖D‖≤ Cm/t*(t^((k:ℝ)/2)/(n:ℝ))^(-1/4:ℝ):=hDle
         _ ≤ Cm/T*(1/(log T+1)):=mul_le_mul h1 (hratio n hn t ht) (by positivity) (by positivity)
         _ = Cm/(log T+1)/T:=by ring)
   have hTn: ∀ n∈S1,T+(n:ℝ)≤ 2*T:=fun n hn=>by
     have: (n:ℝ)≤ T:=((le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2).trans (hX1_le_X.trans hX_le_T)
     linarith
   have hdiag_eq: ∑ n∈S1,‖c_coeff n‖^2=∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ):=sum_congr rfl fun n hn=>hc_sq n (hS1 n hn)
   have hpow_cancel: (log T+1)^(k^2)/(log T+1)^2 ≤
       sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
     have h1: (log T+1)^(k^2)/(log T+1)^2≤ (log T+1)^(k^2 - 1):=by
       rw [div_le_iff₀ (by positivity)]
       have hexp: (log T+1)^(k^2 - 1)*(log T+1)^2 =
           (log T+1)^(k^2)*(log T+1):=by rcases hk with rfl | rfl <;> ring
       rw [hexp]; exact le_mul_of_one_le_right (by positivity) (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)])
     exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_sqrt.mpr (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)])))
   calc ∫ t in T..(2*T),‖∑ n∈S1,c_coeff n*w1 n t*(n:ℂ)^(-(t:ℂ)*I)‖^2
      ≤ 400*∑ n∈S1,‖c_coeff n‖^2*(Cm/(log T+1))^2*(T+(n:ℝ)):=hmvt
     _ ≤ 400*∑ n∈S1,‖c_coeff n‖^2*(Cm/(log T+1))^2*(2*T):=by gcongr with n hn; exact hTn n hn
     _ = 800*Cm^2*T/(log T+1)^2*∑ n∈S1,‖c_coeff n‖^2:=by rw [← sum_mul,← sum_mul,div_pow]; ring
     _ ≤ 800*Cm^2*T/(log T+1)^2*(K_dir*(log T+1)^(k^2)):=by rw [hdiag_eq]; exact mul_le_mul_of_nonneg_left hsum_N1_le (by positivity)
     _ = K1*T*((log T+1)^(k^2)/(log T+1)^2):=by dsimp [K1]; ring
     _ ≤ K1*T*(sqrt (log T+1)*(log T+1)^(k^2 - 1)):=mul_le_mul_of_nonneg_left hpow_cancel (by positivity)
     _ = K1*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by ring
 ·
   let S2: Finset ℕ:=Ioc N₁ N
   have hS2: ∀ n∈S2,1≤ n:=fun n hn=>by have:=(mem_Ioc.mp hn).1; omega
   let w2:ℕ->ℝ->ℂ:=fun n t=>1+q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I)
   let w2':ℕ->ℝ->ℂ:=fun n t=>deriv (fun τ:ℝ=>q82 k n (-1/4) ((1/2:ℂ)+(τ:ℂ)*I)) t
   let B2:ℕ->ℝ:=fun _=>1+Cm
   have hratio1: ∀ n∈S2,∀ t∈Set.Icc T (2*T),
       (t^((k:ℝ)/2)/(n:ℝ))^(-1/4:ℝ)≤ 1:=by
     intro n hn t ht
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hS2 n hn
     have ht_pos: 0 < t:=by linarith [ht.1]
     have hn_le: (n:ℝ)≤ t^((k:ℝ)/2) :=
       ((le_floor_iff (by positivity)).mp (mem_Ioc.mp hn).2).trans
         (rpow_le_rpow hT_pos.le ht.1 (by positivity))
     rw [show (-1/4:ℝ)=-(1/4:ℝ) by ring,rpow_neg (by positivity)]
     exact inv_le_one_of_one_le₀ (one_le_rpow ((one_le_div hn_pos).mpr hn_le) (by norm_num))
   have hmvt:=q44 (T:=T) (by linarith) S2 hS2 c_coeff w2 w2' B2
     (fun _ _=>by positivity)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,_⟩:=hWm n (hS2 n hn) (1/2) hσ t (by linarith [ht.1])
       rw [h12] at hD
       have h1: HasDerivAt (w2 n) D t:=by simpa [w2] using hD.const_add (1:ℂ)
       dsimp [w2']; rwa [hD.deriv])
     (fun n hn=>by
       have hc:=q107 k n hk2 (hS2 n hn) (-1/4) (by norm_num) (by norm_num) hσ (T:=T) (by linarith)
       simpa only [w2',h12] using hc)
     (fun n hn=>by
       obtain ⟨h1,_⟩:=hWm n (hS2 n hn) (1/2) hσ T (by linarith)
       rw [h12] at h1; dsimp [w2,B2]
       calc ‖(1:ℂ)+q82 k n (-1/4) ((1/2:ℂ)+(T:ℂ)*I)‖
          ≤ 1+‖q82 k n (-1/4) ((1/2:ℂ)+(T:ℂ)*I)‖:=(norm_add_le _ _).trans_eq (by rw [norm_one])
         _ ≤ 1+Cm*1:=add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left (hratio1 n hn T ⟨le_rfl,hT_le⟩) hCm.le))
         _ = 1+Cm:=by ring)
     (fun n hn t ht=>by
       obtain ⟨_,D,hD,hDle⟩:=hWm n (hS2 n hn) (1/2) hσ t (by linarith [ht.1])
       rw [h12] at hD; dsimp [w2',B2]; rw [hD.deriv]
       have ht_pos: 0 < t:=by linarith [ht.1]
       have h1: Cm/t≤ (1+Cm)/T:=(div_le_div_of_nonneg_left hCm.le hT_pos ht.1).trans (div_le_div_of_nonneg_right (by linarith) hT_pos.le)
       exact hDle.trans ((mul_le_of_le_one_right (by positivity) (hratio1 n hn t ht)).trans h1))
   have hTn: ∀ n∈S2,T+(n:ℝ)≤ 2*T:=fun n hn=>by
     have: (n:ℝ)≤ T:=((le_floor_iff (by positivity)).mp (mem_Ioc.mp hn).2).trans hX_le_T
     linarith
   have hdiff_sum: ∑ n∈S2,‖c_coeff n‖^2 ≤
       (16+2*Cd)*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
     have hunion: Icc 1 N=Icc 1 N₁ ∪ S2:=by ext n; simp only [S2,mem_Icc,Finset.mem_union,mem_Ioc]; omega
     have hdisj: Disjoint (Icc 1 N₁) S2:=by
       rw [Finset.disjoint_left]; intro n h1 h2
       simp only [S2,mem_Icc,mem_Ioc] at h1 h2; omega
     have hsum_sub: ∑ n∈S2,‖c_coeff n‖^2 =
         (∑ n∈Icc 1 N,‖q84 k n‖^2/(n:ℝ)) -
         (∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ)):=by
       have h1: ∑ n∈S2,‖c_coeff n‖^2=∑ n∈S2,‖q84 k n‖^2/(n:ℝ):=sum_congr rfl fun n hn=>hc_sq n (hS2 n hn)
       rw [h1,hunion,sum_union hdisj]; ring
     rw [hsum_sub]
     have hmain_X: (q118 k/2)*log X^(k^2)*(if k=1 then 2 else 1) =
         (q118 k/2)*log T^(k^2):=by
       have hlogX: log X=((k:ℝ)/2)*log T:=log_rpow hT_pos _
       rcases hk with rfl | rfl
       · simp only [q118,↓reduceIte,one_pow,pow_one,hlogX,cast_one]; ring
       · simp only [q118,show (2:ℕ)≠1 by decide,↓reduceIte,mul_one,hlogX]; norm_num
     have hsq_ge1: 1≤ sqrt (log T+1):=one_le_sqrt.mpr (by linarith [log_nonneg (by linarith: (1:ℝ)≤ T)])
     have hlogX_le: log X≤ log T:=log_le_log (by linarith) hX_le_T
     have hlogX1_le: log X₁≤ log T:=log_le_log (by linarith) (hX1_le_X.trans hX_le_T)
     have h1: (∑ n∈Icc 1 N,‖q84 k n‖^2/(n:ℝ)) -
         (q118 k/2)*log T^(k^2) ≤
         Cd*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
       rw [← hmain_X]
       have hle:=(abs_le.mp (hdir X hX_ge1)).2
       have hp: (log X+1)^(k^2 - 1)≤ (log T+1)^(k^2 - 1):=pow_le_pow_left₀ (by linarith [log_nonneg hX_ge1]) (by linarith) _
       have h2: Cd*(log X+1)^(k^2 - 1)≤ Cd*(log T+1)^(k^2 - 1):=mul_le_mul_of_nonneg_left hp hCd.le
       have h3:=mul_le_mul_of_nonneg_left hsq_ge1 (show 0≤ Cd*(log T+1)^(k^2 - 1) by positivity)
       linarith
     have h2: (q118 k/2)*log T^(k^2) -
         (∑ n∈Icc 1 N₁,‖q84 k n‖^2/(n:ℝ)) ≤
         (Cd+8)*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
       have hle1:=(abs_le.mp (hdir X₁ hX1_ge1)).1
       have hle2:=(abs_le.mp (q127 k hk hT)).1
       have hp: (log X₁+1)^(k^2 - 1)≤ (log T+1)^(k^2 - 1):=pow_le_pow_left₀ (by linarith [log_nonneg hX1_ge1]) (by linarith) _
       have hcd1: Cd*(log X₁+1)^(k^2 - 1)≤ Cd*(log T+1)^(k^2 - 1):=mul_le_mul_of_nonneg_left hp hCd.le
       have hcd2:=mul_le_mul_of_nonneg_left hsq_ge1 (show 0≤ Cd*(log T+1)^(k^2 - 1) by positivity)
       linarith
     have hnn: 0≤ sqrt (log T+1)*(log T+1)^(k^2 - 1):=by positivity
     linarith
   calc ∫ t in T..(2*T),‖∑ n∈S2,c_coeff n*w2 n t*(n:ℂ)^(-(t:ℂ)*I)‖^2
      ≤ 400*∑ n∈S2,‖c_coeff n‖^2*(1+Cm)^2*(T+(n:ℝ)):=hmvt
     _ ≤ 400*∑ n∈S2,‖c_coeff n‖^2*(1+Cm)^2*(2*T):=by gcongr with n hn; exact hTn n hn
     _ = 800*(1+Cm)^2*T*∑ n∈S2,‖c_coeff n‖^2:=by rw [← sum_mul,← sum_mul]; ring
     _ ≤ 800*(1+Cm)^2*T*((16+2*Cd)*sqrt (log T+1)*(log T+1)^(k^2 - 1)):=mul_le_mul_of_nonneg_left hdiff_sum (by positivity)
     _ = K2*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by dsimp [K2]; ring
lemma q130 (k:ℕ) (hk: k=1∨k=2) :
   ∃ C:ℝ,0 < C∧∀ T:ℝ,(17:ℝ)^16≤ T ->
     |(∫ t in T..(2*T),‖q81 k ((1/2:ℂ)+(t:ℂ)*I)‖^2) -
       (q118 k/2)*T*(log T)^(k^2)| ≤
       C*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨K_M,_,hKM_pos,_,hM_res⟩:=q128 k hk
 obtain ⟨K1,K2,hK1_pos,hK2_pos,hE12_res⟩:=q129 k hk
 obtain ⟨Ct,hCt,htail_L2⟩:=q115 k hk
 let K_E:ℝ:=3*(K1+K2+Ct)
 let K_Mtot:ℝ:=q118 k/2+K_M
 let C_fin:ℝ:=K_M+2*sqrt K_Mtot*sqrt K_E+K_E
 have hKE_pos: 0 < K_E:=by positivity
 have hKMtot_pos: 0 < K_Mtot:=add_pos (div_pos (q119 k) (by norm_num)) hKM_pos
 refine ⟨C_fin,by positivity,fun T hT=>?_⟩
 have h17_200: (200:ℝ)≤ (17:ℝ)^16:=by norm_num
 have hT200: 200≤ T:=by linarith
 have hT_le: T≤ 2*T:=by linarith
 have hT_pos: 0 < T:=by linarith
 have hlogT_nn: 0≤ log T:=log_nonneg (by linarith)
 have hL_pos: 0 < log T+1:=by linarith
 have hσ: (1/2:ℝ)∈Set.Icc (3/8:ℝ) (1/2):=by norm_num
 have h12: ((1/2:ℝ):ℂ)=(1/2:ℂ):=by push_cast; rfl
 let N:ℕ:=⌊T^((k:ℝ)/2)⌋₊
 let N₁:ℕ:=⌊T^((k:ℝ)/2)/(log T+1)^4⌋₊
 have hN1_le_N: N₁≤ N:=floor_mono (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
 let c_coeff:ℕ->ℂ:=fun n=>q84 k n/(((n:ℝ)^(1/2:ℝ):ℝ):ℂ)
 let M:ℝ->ℂ:=fun t=>∑ n∈Icc 1 N₁,c_coeff n*(n:ℂ)^(-(t:ℂ)*I)
 let E₁:ℝ->ℂ:=fun t =>
   ∑ n∈Icc 1 N₁,c_coeff n*q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I)*(n:ℂ)^(-(t:ℂ)*I)
 let E₂:ℝ->ℂ:=fun t =>
   ∑ n∈Ioc N₁ N,c_coeff n*(1+q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I))*(n:ℂ)^(-(t:ℂ)*I)
 let E₃:ℝ->ℂ:=fun t =>
   ∑' n:ℕ,if N < n then
     (q84 k n/(n:ℂ)^((1/2:ℂ)+(t:ℂ)*I))*q83 k n ((1/2:ℂ)+(t:ℂ)*I) else 0
 let E:ℝ->ℂ:=fun t=>E₁ t+E₂ t+E₃ t
 have hsplit_pt: ∀ t∈Set.Icc T (2*T),
     q81 k ((1/2:ℂ)+(t:ℂ)*I)=M t+E t:=by
   intro t ht
   have hterm:=q112 k hk hσ (t:=t) (by linarith [ht.1])
   have hsp:=q111 (Summable.of_norm hterm) (by simp [q85]) N
   have hafe:=q90 k hk hσ (t:=t) (by linarith [ht.1])
   rw [h12] at hsp hafe
   have hrew: ∀ n:ℕ,1≤ n ->
       (q84 k n/(n:ℂ)^((1/2:ℂ)+(t:ℂ)*I))*q83 k n ((1/2:ℂ)+(t:ℂ)*I) =
       c_coeff n*(1+q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I))*(n:ℂ)^(-(t:ℂ)*I):=by
     intro n hn1
     have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
     have hn0: (n:ℂ)≠0:=by exact_mod_cast hn_pos.ne'
     have hsh:=(q91 k n hk2 hn1 hσ (t:=t) (by linarith [ht.1])).2
     rw [h12] at hsh; rw [hsh]; dsimp only [c_coeff]
     have hcpow: (n:ℂ)^((1/2:ℂ)+(t:ℂ)*I) =
         (((n:ℝ)^(1/2:ℝ):ℝ):ℂ)*(n:ℂ)^((t:ℂ)*I):=by
       rw [cpow_add _ _ hn0,show (n:ℂ)=(((n:ℝ):ℂ)) by push_cast; rfl,← h12,ofReal_cpow hn_pos.le]
     have hinv: ((n:ℂ)^((t:ℂ)*I))⁻¹=(n:ℂ)^(-(t:ℂ)*I):=by rw [← cpow_neg]; congr 1; ring
     rw [hcpow,div_mul_eq_div_div,div_eq_mul_inv (q84 k n/_),hinv]; ring
   have hunion: Icc 1 N=Icc 1 N₁ ∪ Ioc N₁ N:=by ext n; simp only [mem_Icc,Finset.mem_union,mem_Ioc]; omega
   have hdisj: Disjoint (Icc 1 N₁) (Ioc N₁ N):=by rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc,mem_Ioc] at h1 h2; omega
   have hhead_eq: ∑ n∈Icc 1 N,
       (q84 k n/(n:ℂ)^((1/2:ℂ)+(t:ℂ)*I))*q83 k n ((1/2:ℂ)+(t:ℂ)*I)=M t+E₁ t+E₂ t:=by
     rw [hunion,sum_union hdisj]
     have h1: ∑ n∈Icc 1 N₁,
         (q84 k n/(n:ℂ)^((1/2:ℂ)+(t:ℂ)*I))*q83 k n ((1/2:ℂ)+(t:ℂ)*I)=M t+E₁ t:=by
       dsimp only [M,E₁]; rw [← sum_add_distrib]
       exact sum_congr rfl fun n hn=>by rw [hrew n (mem_Icc.mp hn).1]; ring
     have h2: ∑ n∈Ioc N₁ N,
         (q84 k n/(n:ℂ)^((1/2:ℂ)+(t:ℂ)*I))*q83 k n ((1/2:ℂ)+(t:ℂ)*I)=E₂ t :=
       sum_congr rfl fun n hn=>hrew n (by have:=(mem_Ioc.mp hn).1; omega)
     rw [h1,h2]
   dsimp only [E,E₃]; rw [hafe,hsp,hhead_eq]; ring
 have hcpow_cont: ∀ n:ℕ,1≤ n ->
     ContinuousOn (fun t:ℝ=>(n:ℂ)^(-(t:ℂ)*I)) (Set.Icc T (2*T)):=by
   intro n hn1
   have hn_pos: (0:ℝ) < n:=by exact_mod_cast hn1
   intro t _
   exact (ContinuousAt.cpow continuousAt_const (by fun_prop)
     (mem_slitPlane_iff.mpr (Or.inl hn_pos))).continuousWithinAt
 have hM_cont: ContinuousOn M (Set.Icc T (2*T)):=continuousOn_finsetSum _ fun n hn=>continuousOn_const.mul (hcpow_cont n (mem_Icc.mp hn).1)
 have hW_cont: ∀ n:ℕ,1≤ n ->
     ContinuousOn (fun t:ℝ=>q82 k n (-1/4) ((1/2:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
   fun n hn1=>(q106 k n hk2 hn1 (-1/4) (by norm_num) (by norm_num)).continuousOn.comp
     (by fun_prop) fun t ht=>by rw [← h12]; exact q102 hσ (by linarith [ht.1])
 have hE1_cont: ContinuousOn E₁ (Set.Icc T (2*T)) :=
   continuousOn_finsetSum _ fun n hn=>(continuousOn_const.mul (hW_cont n (mem_Icc.mp hn).1)).mul (hcpow_cont n (mem_Icc.mp hn).1)
 have hE2_cont: ContinuousOn E₂ (Set.Icc T (2*T)) :=
   continuousOn_finsetSum _ fun n hn =>
     have hn1: 1≤ n:=by have:=(mem_Ioc.mp hn).1; omega
     (continuousOn_const.mul (continuousOn_const.add (hW_cont n hn1))).mul (hcpow_cont n hn1)
 have hafe_cont: ContinuousOn (fun t:ℝ=>q81 k ((1/2:ℂ)+(t:ℂ)*I)) (Set.Icc T (2*T)) :=
   (q105 k hk2).continuousOn.comp (by fun_prop) fun t ht=>by rw [← h12]; exact q102 hσ (by linarith [ht.1])
 have hE3_cont: ContinuousOn E₃ (Set.Icc T (2*T)) :=
   (((hafe_cont.sub hM_cont).sub hE1_cont).sub hE2_cont).congr fun t ht=>by dsimp only [Pi.sub_apply]; have hsp:=hsplit_pt t ht; dsimp only [E] at hsp; linear_combination -hsp
 have hE_cont: ContinuousOn E (Set.Icc T (2*T)):=(hE1_cont.add hE2_cont).add hE3_cont
 have hM_asymp: |(∫ t in T..(2*T),‖M t‖^2) - (q118 k/2)*T*log T^(k^2)| ≤
     K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=(hM_res T hT).2
 have hE1_L2: ∫ t in T..(2*T),‖E₁ t‖^2 ≤
     K1*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=(hE12_res T hT).1
 have hE2_L2: ∫ t in T..(2*T),‖E₂ t‖^2 ≤
     K2*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=(hE12_res T hT).2
 have hE3_L2: ∫ t in T..(2*T),‖E₃ t‖^2 ≤
     Ct*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
   have h1:=htail_L2 (1/2) hσ T hT200
   simp only [h12,show (1:ℝ)+(k:ℝ)*(1 - 2*(1/2:ℝ))/2=1 by ring,rpow_one] at h1
   have hsq_ge1: 1≤ sqrt (log T+1):=one_le_sqrt.mpr (by linarith)
   have h2:=mul_le_mul_of_nonneg_left hsq_ge1 (show 0≤ Ct*T*(log T+1)^(k^2 - 1) by positivity)
   linarith
 have hE_L2: ∫ t in T..(2*T),‖E t‖^2 ≤
     K_E*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by
   have hpt3: ∀ t∈Set.Icc T (2*T),‖E t‖^2≤ 3*‖E₁ t‖^2+3*‖E₂ t‖^2+3*‖E₃ t‖^2:=by
     intro t _
     have h1: ‖E t‖≤ ‖E₁ t‖+‖E₂ t‖+‖E₃ t‖:=(norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
     nlinarith only [h1,norm_nonneg (E t),norm_nonneg (E₁ t),norm_nonneg (E₂ t),norm_nonneg (E₃ t),sq_nonneg (‖E₁ t‖ - ‖E₂ t‖),sq_nonneg (‖E₁ t‖ - ‖E₃ t‖),sq_nonneg (‖E₂ t‖ - ‖E₃ t‖)]
   have hi1: IntervalIntegrable (fun t=>3*‖E₁ t‖^2) volume T (2*T):=(continuousOn_const.mul (hE1_cont.norm.pow 2)).intervalIntegrable_of_Icc hT_le
   have hi2: IntervalIntegrable (fun t=>3*‖E₂ t‖^2) volume T (2*T):=(continuousOn_const.mul (hE2_cont.norm.pow 2)).intervalIntegrable_of_Icc hT_le
   have hi3: IntervalIntegrable (fun t=>3*‖E₃ t‖^2) volume T (2*T):=(continuousOn_const.mul (hE3_cont.norm.pow 2)).intervalIntegrable_of_Icc hT_le
   calc ∫ t in T..(2*T),‖E t‖^2
      ≤ ∫ t in T..(2*T),(3*‖E₁ t‖^2+3*‖E₂ t‖^2+3*‖E₃ t‖^2) :=
         intervalIntegral.integral_mono_on hT_le ((hE_cont.norm.pow 2).intervalIntegrable_of_Icc hT_le)
           ((hi1.add hi2).add hi3) hpt3
     _ = 3*(∫ t in T..(2*T),‖E₁ t‖^2)+3*(∫ t in T..(2*T),‖E₂ t‖^2) +
           3*(∫ t in T..(2*T),‖E₃ t‖^2):=by
         rw [intervalIntegral.integral_add (hi1.add hi2) hi3,intervalIntegral.integral_add hi1 hi2,
           intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const_mul]
     _ ≤ 3*(K1*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)) +
         3*(K2*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)) +
         3*(Ct*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)):=by
         linarith [hE1_L2,hE2_L2,hE3_L2]
     _ = K_E*T*sqrt (log T+1)*(log T+1)^(k^2 - 1):=by dsimp [K_E]; ring
 have hM_upper: ∫ t in T..(2*T),‖M t‖^2≤ K_Mtot*T*(log T+1)^(k^2):=by
   have h1:=(abs_le.mp hM_asymp).2
   have hlog_pow: log T^(k^2)≤ (log T+1)^(k^2):=pow_le_pow_left₀ hlogT_nn (by linarith) _
   have hsq_le: sqrt (log T+1)*(log T+1)^(k^2 - 1)≤ (log T+1)^(k^2):=by
     have hsq: sqrt (log T+1)≤ log T+1:=by
       calc sqrt (log T+1)≤ sqrt ((log T+1)^2):=by
             refine sqrt_le_sqrt ?_
             have hL1: (1:ℝ)≤ log T+1:=by linarith
             nlinarith only [hL1]
         _ = log T+1:=sqrt_sq hL_pos.le
     have hexp: (log T+1)*(log T+1)^(k^2 - 1)=(log T+1)^(k^2):=by
       rcases hk with rfl | rfl <;> ring
     exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq hexp
   have hA: (q118 k/2)*T*log T^(k^2)≤ (q118 k/2)*T*(log T+1)^(k^2):=mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg (div_nonneg (q119 k).le (by norm_num)) hT_pos.le)
   have hB: K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1) ≤
       K_M*T*(log T+1)^(k^2):=by
     calc K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)
        =(K_M*T)*(sqrt (log T+1)*(log T+1)^(k^2 - 1)):=by ring
       _ ≤ (K_M*T)*(log T+1)^(k^2):=mul_le_mul_of_nonneg_left hsq_le (by positivity)
       _ = K_M*T*(log T+1)^(k^2):=by ring
   dsimp [K_Mtot]
   linarith
 have hint_eq: ∫ t in T..(2*T),‖q81 k ((1/2:ℂ)+(t:ℂ)*I)‖^2 =
     ∫ t in T..(2*T),‖M t+E t‖^2 :=
   intervalIntegral.integral_congr fun t ht=>by rw [Set.uIcc_of_le hT_le] at ht; rw [hsplit_pt t ht]
 rw [hint_eq]
 have hpert:=q125 hT_le hM_cont hE_cont
 have hpow_half: sqrt (log T+1)*(log T+1)^(k^2 - 1) =
     (log T+1)^(k^2)/(log T+1)^(1/2:ℝ):=by
   rw [Real.sqrt_eq_rpow,eq_div_iff (by positivity)]
   have h1: (log T+1)^(1/2:ℝ)*(log T+1)^(1/2:ℝ)=log T+1:=by rw [← rpow_add hL_pos]; norm_num
   have hexp: (log T+1)*(log T+1)^(k^2 - 1)=(log T+1)^(k^2):=by
     rcases hk with rfl | rfl <;> ring
   calc (log T+1)^(1/2:ℝ)*(log T+1)^(k^2 - 1)*(log T+1)^(1/2:ℝ)
      =((log T+1)^(1/2:ℝ)*(log T+1)^(1/2:ℝ))*(log T+1)^(k^2 - 1):=by ring
     _ = (log T+1)^(k^2):=by rw [h1,hexp]
 have hpow_quarter: sqrt (log T+1)*(log T+1)^(k^2 - 1) ≤
     (log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
   rw [hpow_half]
   exact div_le_div_of_nonneg_left (by positivity) (by positivity)
     (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
 have hsqrt_prod: sqrt (∫ t in T..(2*T),‖M t‖^2)*sqrt (∫ t in T..(2*T),‖E t‖^2) ≤
     sqrt K_Mtot*sqrt K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
   have hsM: sqrt (∫ t in T..(2*T),‖M t‖^2) ≤
       sqrt K_Mtot*sqrt T*sqrt ((log T+1)^(k^2)):=by
     calc _ ≤ sqrt (K_Mtot*T*(log T+1)^(k^2)):=sqrt_le_sqrt hM_upper
       _ = sqrt (K_Mtot*T)*sqrt ((log T+1)^(k^2)):=sqrt_mul (by positivity) _
       _ = sqrt K_Mtot*sqrt T*sqrt ((log T+1)^(k^2)):=by rw [sqrt_mul hKMtot_pos.le]
   have hsE: sqrt (∫ t in T..(2*T),‖E t‖^2) ≤
       sqrt K_E*sqrt T*sqrt ((log T+1)^(k^2))/(log T+1)^(1/4:ℝ):=by
     have hE_rew: K_E*T*sqrt (log T+1)*(log T+1)^(k^2 - 1) =
         (K_E*T*(log T+1)^(k^2))/(log T+1)^(1/2:ℝ):=by
       calc K_E*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)
          =K_E*T*(sqrt (log T+1)*(log T+1)^(k^2 - 1)):=by ring
         _ = K_E*T*((log T+1)^(k^2)/(log T+1)^(1/2:ℝ)):=by rw [hpow_half]
         _ = (K_E*T*(log T+1)^(k^2))/(log T+1)^(1/2:ℝ):=by ring
     rw [hE_rew] at hE_L2
     have hsq12: sqrt ((log T+1)^(1/2:ℝ))=(log T+1)^(1/4:ℝ):=by rw [Real.sqrt_eq_rpow,← rpow_mul hL_pos.le]; norm_num
     calc _ ≤ sqrt ((K_E*T*(log T+1)^(k^2))/(log T+1)^(1/2:ℝ)) :=
           sqrt_le_sqrt hE_L2
       _ = sqrt (K_E*T*(log T+1)^(k^2))/sqrt ((log T+1)^(1/2:ℝ)):=Real.sqrt_div (by positivity) _
       _ = sqrt K_E*sqrt T*sqrt ((log T+1)^(k^2))/(log T+1)^(1/4:ℝ):=by rw [hsq12,sqrt_mul (by positivity),sqrt_mul hKE_pos.le]
   calc sqrt (∫ t in T..(2*T),‖M t‖^2)*sqrt (∫ t in T..(2*T),‖E t‖^2)
      ≤ (sqrt K_Mtot*sqrt T*sqrt ((log T+1)^(k^2))) *
           (sqrt K_E*sqrt T*sqrt ((log T+1)^(k^2))/(log T+1)^(1/4:ℝ)) :=
         mul_le_mul hsM hsE (sqrt_nonneg _) (by positivity)
     _ = sqrt K_Mtot*sqrt K_E*(sqrt T*sqrt T) *
           (sqrt ((log T+1)^(k^2))*sqrt ((log T+1)^(k^2))) /
           (log T+1)^(1/4:ℝ):=by ring
     _ = sqrt K_Mtot*sqrt K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by rw [mul_self_sqrt hT_pos.le,mul_self_sqrt (by positivity)]
 have htri_fin: |(∫ t in T..(2*T),‖M t+E t‖^2) - (q118 k/2)*T*log T^(k^2)| ≤
     |(∫ t in T..(2*T),‖M t+E t‖^2) - (∫ t in T..(2*T),‖M t‖^2)| +
     |(∫ t in T..(2*T),‖M t‖^2) - (q118 k/2)*T*log T^(k^2)|:=by
   have:=abs_add_le
     ((∫ t in T..(2*T),‖M t+E t‖^2) - (∫ t in T..(2*T),‖M t‖^2))
     ((∫ t in T..(2*T),‖M t‖^2) - (q118 k/2)*T*log T^(k^2))
   simpa using this
 have hM_q: K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1) ≤
     K_M*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
   calc K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)
      =K_M*T*(sqrt (log T+1)*(log T+1)^(k^2 - 1)):=by ring
     _ ≤ K_M*T*((log T+1)^(k^2)/(log T+1)^(1/4:ℝ)):=mul_le_mul_of_nonneg_left hpow_quarter (by positivity)
     _ = K_M*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by ring
 have hE_q: K_E*T*sqrt (log T+1)*(log T+1)^(k^2 - 1) ≤
     K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
   calc K_E*T*sqrt (log T+1)*(log T+1)^(k^2 - 1)
      =K_E*T*(sqrt (log T+1)*(log T+1)^(k^2 - 1)):=by ring
     _ ≤ K_E*T*((log T+1)^(k^2)/(log T+1)^(1/4:ℝ)):=mul_le_mul_of_nonneg_left hpow_quarter (by positivity)
     _ = K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by ring
 calc |(∫ t in T..(2*T),‖M t+E t‖^2) - (q118 k/2)*T*log T^(k^2)|
    ≤ (2*sqrt (∫ t in T..(2*T),‖M t‖^2)*sqrt (∫ t in T..(2*T),‖E t‖^2) +
         ∫ t in T..(2*T),‖E t‖^2) +
       K_M*T*sqrt (log T+1)*(log T+1)^(k^2 - 1) :=
       htri_fin.trans (add_le_add hpert hM_asymp)
   _ ≤ (2*(sqrt K_Mtot*sqrt K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)) +
         K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)) +
       K_M*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
       have h1: 2*sqrt (∫ t in T..(2*T),‖M t‖^2)*sqrt (∫ t in T..(2*T),‖E t‖^2) ≤
           2*(sqrt K_Mtot*sqrt K_E*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)):=by
         rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_prod (by norm_num)
       linarith [h1,hE_L2.trans hE_q,hM_q]
   _ = C_fin*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by dsimp [C_fin]; ring
lemma q131 (k:ℕ) (hk: k=1∨k=2) :
   Tendsto (fun T: ℝ =>
     (∫ t in T..(2*T),‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)) /
       (q118 k*T*(log T)^(k^2))) atTop (𝓝 1):=by
 have hk2: k≤ 2:=by rcases hk with rfl | rfl <;> omega
 obtain ⟨Cmain,hCmain,hmain⟩:=q130 k hk
 obtain ⟨Ccross,hCcross,hcross⟩:=q117 k hk
 obtain ⟨Cres,hCres,hres⟩:=q89 k hk
 have hC_pos: 0 < q118 k:=q119 k
 let K_f:ℝ:=2*Cmain+2*Ccross
 let K_tot:ℝ:=q118 k+K_f*2^(k^2)
 let K_all:ℝ:=(K_f+2*sqrt K_tot*Cres+Cres^2)*(2^(k^2)/q118 k)
 have hKF_pos: 0 < K_f:=by positivity
 have hKtot_pos: 0 < K_tot:=by positivity
 have hbound: ∀ T:ℝ,(17:ℝ)^16≤ T ->
     |(∫ t in T..(2*T),‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)) /
       (q118 k*T*(log T)^(k^2)) - 1| ≤
     K_all/(log T+1)^(1/4:ℝ):=by
   intro T hT
   have h17_200: (200:ℝ)≤ (17:ℝ)^16:=by norm_num
   have hT200: 200≤ T:=by linarith
   have hT_le: T≤ 2*T:=by linarith
   have hT_pos: 0 < T:=by linarith
   have hlogT_ge1: 1≤ log T:=by
     have he3: exp 1≤ 3:=Real.exp_one_lt_d9.le.trans (by norm_num)
     have heT: exp 1≤ T:=by linarith
     calc (1:ℝ)=log (exp 1):=(Real.log_exp 1).symm
       _ ≤ log T:=log_le_log (exp_pos 1) heT
   have hL_pos: 0 < log T+1:=by linarith
   have hLpow_le: (log T+1)^(k^2)≤ 2^(k^2)*log T^(k^2):=by
     calc (log T+1)^(k^2)≤ (2*log T)^(k^2) :=
           pow_le_pow_left₀ hL_pos.le (by linarith) _
       _ = 2^(k^2)*log T^(k^2):=mul_pow _ _ _
   have hσ: (1/2:ℝ)∈Set.Icc (3/8:ℝ) (1/2):=by norm_num
   have h12: ((1/2:ℝ):ℂ)=(1/2:ℂ):=by push_cast; rfl
   let s:ℝ->ℂ:=fun t=>(1/2:ℂ)+(t:ℂ)*I
   let f:ℝ->ℂ:=fun t=>q81 k (s t)+chi (s t)^k*q81 k (1 - s t)
   let g:ℝ->ℂ:=fun t=>-(q87 k (s t)/(s t).Gammaℝ^k)
   have hafe_cont: ContinuousOn (fun t:ℝ=>q81 k (s t)) (Set.Icc T (2*T)) :=
     (q105 k hk2).continuousOn.comp (by fun_prop) fun t ht=>by dsimp [s]; rw [← h12]; exact q102 hσ (by linarith [ht.1])
   have hchi_cont: ContinuousOn (fun t:ℝ=>chi (s t)) (Set.Icc T (2*T)):=by
     have hGR1: ContinuousOn (fun t:ℝ=>(s t).Gammaℝ) (Set.Icc T (2*T)):=by
       intro t _
       have hG: ContinuousAt (fun τ:ℝ=>Complex.Gamma (s τ / 2)) t :=
         (differentiableAt_Gamma _ fun m hm=>by
           have:=congr_arg Complex.re hm; simp [s] at this
           linarith [cast_nonneg (α:=ℝ) m]).continuousAt.comp (by fun_prop)
       have hP: ContinuousAt (fun τ:ℝ=>(Real.pi:ℂ)^(-(s τ)/2)) t :=
         ContinuousAt.cpow continuousAt_const (by fun_prop)
           (mem_slitPlane_iff.mpr (Or.inl pi_pos))
       have heq: (fun τ:ℝ=>(s τ).Gammaℝ)=fun τ=>(Real.pi:ℂ)^(-(s τ)/2)*Complex.Gamma (s τ / 2):=by ext τ; exact Gammaℝ_def _
       rw [heq]; exact (hP.mul hG).continuousWithinAt
     have hGR2: ContinuousOn (fun t:ℝ=>(1 - s t).Gammaℝ) (Set.Icc T (2*T)):=by
       intro t _
       have hG: ContinuousAt (fun τ:ℝ=>Complex.Gamma ((1 - s τ)/2)) t :=
         (differentiableAt_Gamma _ fun m hm=>by
           have:=congr_arg Complex.re hm; simp [s] at this
           linarith [cast_nonneg (α:=ℝ) m]).continuousAt.comp (by fun_prop)
       have hP: ContinuousAt (fun τ:ℝ=>(Real.pi:ℂ)^(-(1 - s τ)/2)) t :=
         ContinuousAt.cpow continuousAt_const (by fun_prop)
           (mem_slitPlane_iff.mpr (Or.inl pi_pos))
       have heq: (fun τ:ℝ=>(1 - s τ).Gammaℝ) =
           fun τ=>(Real.pi:ℂ)^(-(1 - s τ)/2)*Complex.Gamma ((1 - s τ)/2):=by
         ext τ; exact Gammaℝ_def _
       rw [heq]; exact (hP.mul hG).continuousWithinAt
     have hne: ∀ t∈Set.Icc T (2*T),(s t).Gammaℝ≠0:=fun t _=>by
       rw [Gammaℝ_def]
       refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simp [s]))
       rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
       exact exp_ne_zero _
     have heq: (fun t:ℝ=>chi (s t))=fun t=>(1 - s t).Gammaℝ/(s t).Gammaℝ:=rfl
     rw [heq]; exact hGR2.div hGR1 hne
   have hconj_eq: ∀ t:ℝ,q81 k (1 - s t)=starRingEnd ℂ (q81 k (s t)):=fun t=>by
     have h1s: 1 - s t=starRingEnd ℂ (s t):=by
       apply Complex.ext
       · simp [s]; norm_num
       · simp [s]
     rw [h1s,q86]
   have hf_cont: ContinuousOn f (Set.Icc T (2*T)):=by
     have heq: Set.EqOn f (fun t=>q81 k (s t)+chi (s t)^k*starRingEnd ℂ (q81 k (s t)))
         (Set.Icc T (2*T)):=fun t _=>by dsimp [f]; rw [hconj_eq t]
     exact (hafe_cont.add ((hchi_cont.pow k).mul (continuous_conj.comp_continuousOn hafe_cont))).congr heq
   have hzeta_cont: ContinuousOn (fun t:ℝ=>riemannZeta (s t)^k) (Set.Icc T (2*T)):=(q122.pow k).continuousOn
   have hfg_eq: ∀ t∈Set.Icc T (2*T),riemannZeta (s t)^k=f t+g t:=by
     intro t ht
     have hafe:=q88 k hk (t:=t) (by linarith [ht.1])
     dsimp only [f,g,s]
     rw [hafe]; ring
   have hg_cont: ContinuousOn g (Set.Icc T (2*T)) :=
     (hzeta_cont.sub hf_cont).congr fun t ht=>by dsimp only [Pi.sub_apply]; rw [hfg_eq t ht]; ring
   have hf_sq: ∀ t:ℝ,‖f t‖^2 =
       2*‖q81 k (s t)‖^2+2*((chi (s t)^k)⁻¹*q81 k (s t)^2).re:=by
     intro t
     set A:=q81 k (s t)
     set u:=chi (s t)^k
     have hu1: ‖u‖=1:=by dsimp [u]; rw [norm_pow,q32 t,one_pow]
     have hu_inv: starRingEnd ℂ u=u⁻¹:=by
       have hmul: u*starRingEnd ℂ u=1:=by rw [mul_conj,normSq_eq_norm_sq,hu1]; simp
       exact eq_inv_of_mul_eq_one_right hmul
     have hf_eq: f t=A+u*starRingEnd ℂ A:=by dsimp [f,A,u]; rw [hconj_eq t]
     rw [hf_eq]
     have h1: ‖A+u*starRingEnd ℂ A‖^2 =
         ‖A‖^2+‖u*starRingEnd ℂ A‖^2+2*(A*starRingEnd ℂ (u*starRingEnd ℂ A)).re:=by
       rw [← normSq_eq_norm_sq,Complex.normSq_add,normSq_eq_norm_sq,normSq_eq_norm_sq]
     have h2: ‖u*starRingEnd ℂ A‖=‖A‖:=by rw [norm_mul,hu1,one_mul,norm_conj]
     have h3: A*starRingEnd ℂ (u*starRingEnd ℂ A)=u⁻¹*A^2:=by rw [map_mul,hu_inv,conj_conj]; ring
     rw [h1,h2,h3]; ring
   have hf_int_eq: ∫ t in T..(2*T),‖f t‖^2 =
       2*(∫ t in T..(2*T),‖q81 k (s t)‖^2) +
       2*(∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re:=by
     have hcross_cont: ContinuousOn (fun t:ℝ=>(chi (s t)^k)⁻¹*q81 k (s t)^2) (Set.Icc T (2*T)):=by
       have hne: ∀ t∈Set.Icc T (2*T),chi (s t)^k≠0:=fun t _=>by
         have h1: ‖chi (s t)^k‖=1:=by rw [norm_pow,q32,one_pow]
         intro h0; rw [h0,norm_zero] at h1; norm_num at h1
       exact ((hchi_cont.pow k).inv₀ hne).mul (hafe_cont.pow 2)
     have hre_int: ∫ t in T..(2*T),((chi (s t)^k)⁻¹*q81 k (s t)^2).re =
         (∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re :=
       Complex.reCLM.intervalIntegral_comp_comm (hcross_cont.intervalIntegrable_of_Icc hT_le)
     have hi1: IntervalIntegrable (fun t=>2*‖q81 k (s t)‖^2) volume T (2*T):=(continuousOn_const.mul (hafe_cont.norm.pow 2)).intervalIntegrable_of_Icc hT_le
     have hi2: IntervalIntegrable (fun t=>2*((chi (s t)^k)⁻¹*q81 k (s t)^2).re) volume T (2*T):=(continuousOn_const.mul (continuous_re.comp_continuousOn hcross_cont)).intervalIntegrable_of_Icc hT_le
     simp_rw [hf_sq]
     rw [intervalIntegral.integral_add hi1 hi2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hre_int]
   have hf_asymp: |(∫ t in T..(2*T),‖f t‖^2) - q118 k*T*log T^(k^2)| ≤
       K_f*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
     rw [hf_int_eq]
     have hsub: 2*(∫ t in T..(2*T),‖q81 k (s t)‖^2) +
           2*(∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re -
           q118 k*T*log T^(k^2) =
         2*((∫ t in T..(2*T),‖q81 k (s t)‖^2) -
           (q118 k/2)*T*log T^(k^2)) +
         2*(∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re:=by ring
     rw [hsub]
     have h1:=hmain T hT
     have h2: |(∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re| ≤
         Ccross*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
       have hcr:=(abs_re_le_norm _).trans (hcross T hT200)
       have hpow_le: (log T+1)^(k^2 - 1) ≤
           (log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
         rw [le_div_iff₀ (by positivity)]
         have hq: (log T+1)^(1/4:ℝ)≤ log T+1:=(rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one _)
         have hexp: (log T+1)^(k^2 - 1)*(log T+1)=(log T+1)^(k^2):=by
           rcases hk with rfl | rfl <;> ring
         exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq hexp
       calc _ ≤ Ccross*T*(log T+1)^(k^2 - 1):=hcr
         _ ≤ Ccross*T*((log T+1)^(k^2)/(log T+1)^(1/4:ℝ)):=mul_le_mul_of_nonneg_left hpow_le (by positivity)
         _ = Ccross*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by ring
     calc |2*_+2*_|
        ≤ |2*((∫ t in T..(2*T),‖q81 k (s t)‖^2) -
             (q118 k/2)*T*log T^(k^2))| +
           |2*(∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re|:=abs_add_le _ _
       _ = 2*|(∫ t in T..(2*T),‖q81 k (s t)‖^2) -
             (q118 k/2)*T*log T^(k^2)| +
           2*|(∫ t in T..(2*T),(chi (s t)^k)⁻¹*q81 k (s t)^2).re|:=by
           rw [abs_mul,abs_mul,abs_of_pos (by norm_num: (0:ℝ) < 2)]
       _ ≤ 2*(Cmain*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ))+2*(Ccross*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)):=by linarith
       _ = K_f*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by dsimp [K_f]; ring
   have hg_L2: ∫ t in T..(2*T),‖g t‖^2 ≤
       Cres^2*T*(log T+1)^(k^2)/(log T+1)^(1/2:ℝ):=by
     have hpt_g: ∀ t∈Set.Icc T (2*T),‖g t‖^2≤ Cres^2*exp (-T^2):=by
       intro t ht
       have hng: ‖g t‖≤ Cres*exp (-t^2/2):=by dsimp [g,s]; rw [norm_neg]; exact hres t (by linarith [ht.1])
       have hsq: ‖g t‖^2≤ Cres^2*exp (-t^2):=by
         calc ‖g t‖^2≤ (Cres*exp (-t^2/2))^2:=pow_le_pow_left₀ (norm_nonneg _) hng 2
           _ = Cres^2*(exp (-t^2/2)*exp (-t^2/2)):=by ring
           _ = Cres^2*exp (-t^2):=by rw [← Real.exp_add]; congr 2; ring
       have hexp: exp (-t^2)≤ exp (-T^2):=exp_le_exp.mpr (by nlinarith only [ht.1,hT_pos])
       exact hsq.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
     have hexp_le: exp (-T^2)≤ (log T+1)^(k^2)/(log T+1)^(1/2:ℝ):=by
       have h1: exp (-T^2)≤ 1:=Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg T])
       have h2: (1:ℝ)≤ (log T+1)^(k^2)/(log T+1)^(1/2:ℝ):=by
         rw [one_le_div (by positivity)]
         have hq: (log T+1)^(1/2:ℝ)≤ log T+1:=(rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one _)
         have hp: log T+1≤ (log T+1)^(k^2):=by
           have:=pow_le_pow_right₀ (by linarith: (1:ℝ)≤ log T+1)
             (show 1≤ k^2 by rcases hk with rfl | rfl <;> decide)
           simpa using this
         exact hq.trans hp
       exact h1.trans h2
     calc ∫ t in T..(2*T),‖g t‖^2
        ≤ ∫ _t in T..(2*T),Cres^2*exp (-T^2) :=
           intervalIntegral.integral_mono_on hT_le ((hg_cont.norm.pow 2).intervalIntegrable_of_Icc hT_le)
             intervalIntegrable_const hpt_g
       _ = (2*T - T)*(Cres^2*exp (-T^2)):=by rw [intervalIntegral.integral_const,smul_eq_mul]
       _ = Cres^2*T*exp (-T^2):=by ring
       _ ≤ Cres^2*T*((log T+1)^(k^2)/(log T+1)^(1/2:ℝ)):=mul_le_mul_of_nonneg_left hexp_le (by positivity)
       _ = Cres^2*T*(log T+1)^(k^2)/(log T+1)^(1/2:ℝ):=by ring
   have hzeta_int_eq: ∫ t in T..(2*T),‖riemannZeta (s t)‖^(2*k) =
       ∫ t in T..(2*T),‖f t+g t‖^2:=by
     refine intervalIntegral.integral_congr fun t ht=>?_
     rw [Set.uIcc_of_le hT_le] at ht
     rw [← hfg_eq t ht,norm_pow,← pow_mul,mul_comm]
   rw [show (∫ t in T..(2*T),‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)) =
     ∫ t in T..(2*T),‖riemannZeta (s t)‖^(2*k) from rfl,hzeta_int_eq]
   have hpert:=q125 hT_le hf_cont hg_cont
   have hf_upper: ∫ t in T..(2*T),‖f t‖^2≤ K_tot*T*(log T+1)^(k^2):=by
     have h1:=(abs_le.mp hf_asymp).2
     have h2: K_f*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ) ≤
         K_f*T*(log T+1)^(k^2) :=
       div_le_self (by positivity) (one_le_rpow (by linarith) (by norm_num))
     have h3: q118 k*T*log T^(k^2)≤ q118 k*T*(log T+1)^(k^2):=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
     have h4: K_f*T*(log T+1)^(k^2)≤ K_f*2^(k^2)*T*(log T+1)^(k^2):=by
       have h2ge: (1:ℝ)≤ 2^(k^2):=one_le_pow₀ (by norm_num)
       have hle:=mul_le_mul_of_nonneg_left h2ge (show 0≤ K_f*T*(log T+1)^(k^2) by positivity)
       linarith
     dsimp [K_tot]
     linarith
   have hsqrt_fg: sqrt (∫ t in T..(2*T),‖f t‖^2)*sqrt (∫ t in T..(2*T),‖g t‖^2) ≤
       sqrt K_tot*Cres*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
     have hsf: sqrt (∫ t in T..(2*T),‖f t‖^2) ≤
         sqrt K_tot*sqrt T*sqrt ((log T+1)^(k^2)):=by
       calc _ ≤ sqrt (K_tot*T*(log T+1)^(k^2)):=sqrt_le_sqrt hf_upper
         _ = sqrt (K_tot*T)*sqrt ((log T+1)^(k^2)):=sqrt_mul (by positivity) _
         _ = sqrt K_tot*sqrt T*sqrt ((log T+1)^(k^2)):=by rw [sqrt_mul hKtot_pos.le]
     have hsg: sqrt (∫ t in T..(2*T),‖g t‖^2) ≤
         Cres*sqrt T*sqrt ((log T+1)^(k^2))/(log T+1)^(1/4:ℝ):=by
       have hsq12: sqrt ((log T+1)^(1/2:ℝ))=(log T+1)^(1/4:ℝ):=by rw [Real.sqrt_eq_rpow,← rpow_mul hL_pos.le]; norm_num
       calc _ ≤ sqrt (Cres^2*T*(log T+1)^(k^2)/(log T+1)^(1/2:ℝ)) :=
             sqrt_le_sqrt hg_L2
         _ = sqrt (Cres^2*T*(log T+1)^(k^2))/sqrt ((log T+1)^(1/2:ℝ)):=Real.sqrt_div (by positivity) _
         _ = Cres*sqrt T*sqrt ((log T+1)^(k^2))/(log T+1)^(1/4:ℝ):=by rw [hsq12,sqrt_mul (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq hCres.le]
     calc sqrt (∫ t in T..(2*T),‖f t‖^2)*sqrt (∫ t in T..(2*T),‖g t‖^2)
        ≤ (sqrt K_tot*sqrt T*sqrt ((log T+1)^(k^2))) *
             (Cres*sqrt T*sqrt ((log T+1)^(k^2))/(log T+1)^(1/4:ℝ)) :=
           mul_le_mul hsf hsg (sqrt_nonneg _) (by positivity)
       _ = sqrt K_tot*Cres*(sqrt T*sqrt T) *
             (sqrt ((log T+1)^(k^2))*sqrt ((log T+1)^(k^2))) /
             (log T+1)^(1/4:ℝ):=by ring
       _ = sqrt K_tot*Cres*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by rw [mul_self_sqrt hT_pos.le,mul_self_sqrt (by positivity)]
   have hg_q: ∫ t in T..(2*T),‖g t‖^2 ≤
       Cres^2*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ) :=
     hg_L2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
       (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
   have htri: |(∫ t in T..(2*T),‖f t+g t‖^2) - q118 k*T*log T^(k^2)| ≤
       (K_f+2*sqrt K_tot*Cres+Cres^2)*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by
     have h1: |(∫ t in T..(2*T),‖f t+g t‖^2) - q118 k*T*log T^(k^2)| ≤
         |(∫ t in T..(2*T),‖f t+g t‖^2) - (∫ t in T..(2*T),‖f t‖^2)| +
         |(∫ t in T..(2*T),‖f t‖^2) - q118 k*T*log T^(k^2)|:=by
       have:=abs_add_le
         ((∫ t in T..(2*T),‖f t+g t‖^2) - (∫ t in T..(2*T),‖f t‖^2))
         ((∫ t in T..(2*T),‖f t‖^2) - q118 k*T*log T^(k^2))
       simpa using this
     have h2: 2*sqrt (∫ t in T..(2*T),‖f t‖^2)*sqrt (∫ t in T..(2*T),‖g t‖^2) ≤
         2*(sqrt K_tot*Cres*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)):=by
       rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_fg (by norm_num)
     calc |(∫ t in T..(2*T),‖f t+g t‖^2) - q118 k*T*log T^(k^2)|
        ≤ (2*(sqrt K_tot*Cres*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)) +
             Cres^2*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)) +
           K_f*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by linarith [h1,hpert,hf_asymp,h2,hg_q]
       _ = (K_f+2*sqrt K_tot*Cres+Cres^2)*T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ):=by ring
   have hden_pos: 0 < q118 k*T*log T^(k^2):=by positivity
   rw [show (∫ t in T..(2*T),‖f t+g t‖^2)/(q118 k*T*log T^(k^2)) - 1 =
       ((∫ t in T..(2*T),‖f t+g t‖^2) - q118 k*T*log T^(k^2)) /
       (q118 k*T*log T^(k^2)) by field_simp [hden_pos.ne'],
     abs_div,abs_of_pos hden_pos]
   calc |(∫ t in T..(2*T),‖f t+g t‖^2) - q118 k*T*log T^(k^2)| /
         (q118 k*T*log T^(k^2))
      ≤ ((K_f+2*sqrt K_tot*Cres+Cres^2) *
           T*(log T+1)^(k^2)/(log T+1)^(1/4:ℝ)) /
         (q118 k*T*log T^(k^2)):=div_le_div_of_nonneg_right htri hden_pos.le
     _ ≤ ((K_f+2*sqrt K_tot*Cres+Cres^2) *
           T*(2^(k^2)*log T^(k^2))/(log T+1)^(1/4:ℝ)) /
         (q118 k*T*log T^(k^2)):=by gcongr
     _ = K_all/(log T+1)^(1/4:ℝ):=by dsimp [K_all]; field_simp [hC_pos.ne',hT_pos.ne',(pow_pos (by linarith: 0 < log T) (k^2)).ne']
 have hzero: Tendsto (fun T:ℝ=>K_all/(log T+1)^(1/4:ℝ)) atTop (𝓝 0):=by
   have h1: Tendsto (fun T:ℝ=>(log T+1)^(1/4:ℝ)) atTop atTop :=
     (tendsto_rpow_atTop (by norm_num: (0:ℝ) < 1/4)).comp
       (tendsto_log_atTop.atTop_add tendsto_const_nhds)
   simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul K_all
 rw [Metric.tendsto_atTop]
 intro ε hε
 obtain ⟨T₁,hT₁⟩:=(Metric.tendsto_atTop.mp hzero) ε hε
 refine ⟨max ((17:ℝ)^16) T₁,fun T hT=>?_⟩
 have hT_ge17: (17:ℝ)^16≤ T:=le_trans (le_max_left _ _) hT
 have h1:=hbound T hT_ge17
 have h2:=hT₁ T (le_trans (le_max_right _ _) hT)
 have h17_ge1: (1:ℝ)≤ (17:ℝ)^16:=by norm_num
 have hT_ge1: (1:ℝ)≤ T:=le_trans h17_ge1 hT_ge17
 have hlog_nn: 0≤ log T:=log_nonneg hT_ge1
 rw [dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h2
 rw [dist_eq]
 exact lt_of_le_of_lt h1 h2
lemma q132 (k:ℕ) (hk: k=1∨k=2) :
   Tendsto (fun T: ℝ =>
     (∫ t in (0:ℝ)..T,‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)) /
       (q118 k*T*(log T)^(k^2))) atTop (𝓝 1):=by
 have hdyad:=q131 k hk
 have hC_pos: 0 < q118 k:=q119 k
 let g:ℝ->ℝ:=fun t=>‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)
 have hg_cont: Continuous g:=q122.norm.pow (2*k)
 have hg_nn: ∀ t:ℝ,0≤ g t:=fun t=>pow_nonneg (norm_nonneg _) _
 let F:ℝ->ℝ:=fun T=>∫ t in (0:ℝ)..T,g t
 have hF_add: ∀ a b:ℝ,F b - F a=∫ t in a..b,g t:=fun a b=>by
   dsimp [F]
   have h1:=intervalIntegral.integral_add_adjacent_intervals
     (hg_cont.intervalIntegrable (μ:=volume) 0 a) (hg_cont.intervalIntegrable (μ:=volume) a b)
   linarith
 have hF_mono: ∀ a b:ℝ,a≤ b->F a≤ F b:=fun a b hab=>by
   have h1:=intervalIntegral.integral_nonneg (μ:=volume) hab fun t _=>hg_nn t
   linarith [hF_add a b]
 have hF_nn: ∀ T:ℝ,0≤ T->0≤ F T:=fun T hT=>intervalIntegral.integral_nonneg hT fun t _=>hg_nn t
 have hF_dyad_sum: ∀ (T:ℝ) (m:ℕ),
     F T=F (T/(2:ℝ)^m)+∑ j∈range m,(F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1))):=by
   intro T m
   induction m with
   | zero=>simp
   | succ m ih=>rw [sum_range_succ]; linarith
 rw [Metric.tendsto_atTop]
 intro ε hε
 let δ:ℝ:=min (ε / 4) (1/4)
 have hδ_pos: 0 < δ:=lt_min (by linarith) (by norm_num)
 have hδ_lt: δ≤ 1/4:=min_le_right _ _
 have hδ_eps: 4*δ≤ ε:=by linarith [min_le_left (ε / 4) (1/4)]
 obtain ⟨U₁,hU₁⟩:=(Metric.tendsto_atTop.mp hdyad) δ hδ_pos
 let U₀:ℝ:=max U₁ 4
 have hU₀_ge4: 4≤ U₀:=le_max_right _ _
 have hU₀_dyad: ∀ U:ℝ,U₀≤ U ->
     (1 - δ)*(q118 k*U*log U^(k^2))≤ F (2*U) - F U ∧
     F (2*U) - F U≤ (1+δ)*(q118 k*U*log U^(k^2)):=by
   intro U hU
   have h1:=hU₁ U (le_trans (le_max_left _ _) hU)
   rw [dist_eq,abs_lt] at h1
   have hU_pos: 0 < U:=by linarith
   have hlog_pos: 0 < log U:=log_pos (by linarith)
   have hden_pos: 0 < q118 k*U*log U^(k^2):=by positivity
   rw [hF_add U (2*U)]
   have h1lo: 1 - δ < (∫ t in U..(2*U),g t)/(q118 k*U*log U^(k^2)):=by dsimp [g]; linarith [h1.1]
   have h1hi: (∫ t in U..(2*U),g t)/(q118 k*U*log U^(k^2)) < 1+δ:=by dsimp [g]; linarith [h1.2]
   exact ⟨((lt_div_iff₀ hden_pos).mp h1lo).le,((div_lt_iff₀ hden_pos).mp h1hi).le⟩
 have hgeom_zero: Tendsto (fun J:ℕ=>(1/2:ℝ)^J) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 obtain ⟨J,hJ⟩:=Filter.eventually_atTop.mp (hgeom_zero.eventually (gt_mem_nhds hδ_pos))
 have hJ_le: (1/2:ℝ)^J≤ δ:=(hJ J le_rfl).le
 have hconst_zero: Tendsto (fun T:ℝ=>F (2*U₀)/(q118 k*T*log T^(k^2))) atTop (𝓝 0):=by
   have hden: Tendsto (fun T:ℝ=>q118 k*T*log T^(k^2)) atTop atTop :=
     (Tendsto.const_mul_atTop hC_pos tendsto_id).atTop_mul_atTop₀
       ((tendsto_pow_atTop (by rcases hk with rfl | rfl <;> decide)).comp tendsto_log_atTop)
   simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (F (2*U₀))
 obtain ⟨T_c,hT_c⟩:=Filter.eventually_atTop.mp (hconst_zero.eventually (gt_mem_nhds hδ_pos))
 have hlog_ratio: Tendsto (fun T:ℝ=>(1 - ((J:ℝ)*log 2)/log T)^(k^2)) atTop (𝓝 1):=by
   have h1: Tendsto (fun T:ℝ=>((J:ℝ)*log 2)/log T) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul ((J:ℝ)*log 2)
   simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub h1).pow (k^2)
 obtain ⟨T_l,hT_l⟩:=Filter.eventually_atTop.mp (hlog_ratio.eventually (lt_mem_nhds (by linarith: 1 - δ < 1)))
 let T_fin:ℝ:=max (max (2*(2:ℝ)^J*U₀) T_c) (max T_l (exp (2*(J:ℝ)*log 2+2)))
 refine ⟨T_fin,fun T hT=>?_⟩
 have hT_U: 2*(2:ℝ)^J*U₀≤ T:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
 have hT_Tc: T_c≤ T:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
 have hT_Tl: T_l≤ T:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
 have hT_exp: exp (2*(J:ℝ)*log 2+2)≤ T:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
 have hT_pos: 0 < T:=by
   have hpos: 0 < (2:ℝ)^J*U₀:=by positivity
   linarith
 have hlog2_pos: 0 < log 2:=log_pos (by norm_num)
 have hlogT_ge: 2*(J:ℝ)*log 2+2≤ log T:=by
   calc 2*(J:ℝ)*log 2+2=log (exp (2*(J:ℝ)*log 2+2)) :=
         (Real.log_exp _).symm
     _ ≤ log T:=log_le_log (exp_pos _) hT_exp
 have hlogT_pos: 0 < log T:=by
   have: 0≤ (J:ℝ)*log 2:=mul_nonneg (cast_nonneg J) hlog2_pos.le
   linarith
 have hden_pos: 0 < q118 k*T*log T^(k^2):=by positivity
 have hT_ge_2U0: 2*U₀≤ T:=by
   have h2J: (1:ℝ)≤ (2:ℝ)^J:=one_le_pow₀ (by norm_num)
   have hmul: 2*1*U₀≤ 2*(2:ℝ)^J*U₀:=by
     have: 2*1≤ 2*(2:ℝ)^J:=by linarith
     exact mul_le_mul_of_nonneg_right this (by linarith)
   linarith
 let m:ℕ:=⌊log (T/U₀)/log 2⌋₊
 have hm_nonneg: 0≤ log (T/U₀)/log 2:=div_nonneg (log_nonneg ((one_le_div (by linarith)).mpr (by linarith))) hlog2_pos.le
 have h2m_le: (2:ℝ)^m≤ T/U₀:=by
   have h1: (m:ℝ)*log 2≤ log (T/U₀):=(le_div_iff₀ hlog2_pos).mp (floor_le hm_nonneg)
   calc (2:ℝ)^m=exp ((m:ℝ)*log 2):=by
         rw [← rpow_natCast (2:ℝ) m,Real.rpow_def_of_pos (by norm_num: (0:ℝ) < 2),mul_comm]
     _ ≤ exp (log (T/U₀)):=exp_le_exp.mpr h1
     _ = T/U₀:=Real.exp_log (by positivity)
 have h2m_gt: T/(2*U₀) < (2:ℝ)^m:=by
   have h1: log (T/U₀) < ((m:ℝ)+1)*log 2:=(div_lt_iff₀ hlog2_pos).mp (lt_floor_add_one _)
   have h2: T/U₀ < (2:ℝ)^(m+1):=by
     calc T/U₀=exp (log (T/U₀)):=(Real.exp_log (by positivity)).symm
       _ < exp (((m:ℝ)+1)*log 2):=Real.exp_lt_exp.mpr h1
       _ = (2:ℝ)^(m+1):=by
           rw [← rpow_natCast (2:ℝ) (m+1),Real.rpow_def_of_pos (by norm_num: (0:ℝ) < 2)]
           push_cast; ring_nf
   rw [pow_succ] at h2
   rw [div_lt_iff₀ (by positivity)]
   have h3:=(div_lt_iff₀ (by linarith: 0 < U₀)).mp h2
   linarith
 have hTm_le: T/(2:ℝ)^m≤ 2*U₀:=by
   rw [div_le_iff₀ (by positivity)]
   have:=(div_lt_iff₀ (by positivity)).mp h2m_gt
   linarith
 have hupper: F T/(q118 k*T*log T^(k^2))≤ 1+2*δ:=by
   have hsum_up: ∑ j∈range m,(F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1))) ≤
       (1+δ)*(q118 k*T*log T^(k^2)):=by
     have hterm: ∀ j∈range m,
         F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1)) ≤
           ((1+δ)*(q118 k*T*log T^(k^2)))*((1/2:ℝ)^j/2):=by
       intro j hj
       have hjm: j+1≤ m:=succ_le_of_lt (Finset.mem_range.mp hj)
       let U:=T/(2:ℝ)^(j+1)
       have h2U: 2*U=T/(2:ℝ)^j:=by dsimp [U]; rw [pow_succ]; field_simp
       have hU_ge: U₀≤ U:=by
         dsimp [U]
         rw [le_div_iff₀ (by positivity)]
         have hpow: (2:ℝ)^(j+1)≤ (2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) hjm
         have h1:=(le_div_iff₀ (by linarith: 0 < U₀)).mp h2m_le
         exact (mul_le_mul_of_nonneg_left hpow (by linarith)).trans (by linarith)
       have hU_le_T: U≤ T:=div_le_self hT_pos.le (one_le_pow₀ (by norm_num))
       have hlogU: log U^(k^2)≤ log T^(k^2):=pow_le_pow_left₀ (log_nonneg (by linarith)) (log_le_log (by linarith) hU_le_T) _
       have hdy:=(hU₀_dyad U hU_ge).2
       rw [h2U] at hdy
       calc F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1))
          ≤ (1+δ)*(q118 k*U*log U^(k^2)):=hdy
         _ ≤ (1+δ)*(q118 k*U*log T^(k^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogU (by positivity)) (by linarith)
         _ = ((1+δ)*(q118 k*T*log T^(k^2)))*((1/2:ℝ)^j/2):=by dsimp [U]; rw [pow_succ,one_div,inv_pow]; ring
     have hgeom: ∑ j∈range m,((1/2:ℝ)^j/2)≤ 1:=by
       rw [← sum_div]
       have h1:=(summable_geometric_two.sum_le_tsum (range m) (fun _ _=>by positivity)).trans_eq
         tsum_geometric_two
       linarith
     calc ∑ j∈range m,(F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1)))
        ≤ ∑ j∈range m,((1+δ)*(q118 k*T*log T^(k^2)))*((1/2:ℝ)^j/2):=sum_le_sum hterm
       _ = ((1+δ)*(q118 k*T*log T^(k^2)))*∑ j∈range m,((1/2:ℝ)^j/2):=by rw [← mul_sum]
       _ ≤ (1+δ)*(q118 k*T*log T^(k^2)):=mul_le_of_le_one_right (by positivity) hgeom
   have hFT_le: F T≤ F (2*U₀)+(1+δ)*(q118 k*T*log T^(k^2)):=by
     rw [hF_dyad_sum T m]
     exact add_le_add (hF_mono _ _ hTm_le) hsum_up
   have hfc:=(hT_c T hT_Tc).le
   calc F T/(q118 k*T*log T^(k^2))
      ≤ (F (2*U₀)+(1+δ)*(q118 k*T*log T^(k^2))) /
           (q118 k*T*log T^(k^2)) :=
         div_le_div_of_nonneg_right hFT_le hden_pos.le
     _ = F (2*U₀)/(q118 k*T*log T^(k^2))+(1+δ):=by rw [add_div,mul_div_cancel_right₀ _ hden_pos.ne']
     _ ≤ 1+2*δ:=by linarith
 have hlower: 1 - 3*δ≤ F T/(q118 k*T*log T^(k^2)):=by
   have hFT_ge: ∑ j∈range J,(F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1)))≤ F T:=by
     have h1:=hF_dyad_sum T J
     have h2: 0≤ F (T/(2:ℝ)^J):=hF_nn _ (by positivity)
     linarith
   have hterm_lo: ∀ j∈range J,
       ((1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2)))*((1/2:ℝ)^j/2) ≤
         F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1)):=by
     intro j hj
     have hjJ: j+1≤ J:=succ_le_of_lt (Finset.mem_range.mp hj)
     let U:=T/(2:ℝ)^(j+1)
     have h2U: 2*U=T/(2:ℝ)^j:=by dsimp [U]; rw [pow_succ]; field_simp
     have hU_ge: U₀≤ U:=by
       dsimp [U]
       rw [le_div_iff₀ (by positivity)]
       have hpow: (2:ℝ)^(j+1)≤ (2:ℝ)^J:=pow_le_pow_right₀ (by norm_num) hjJ
       have h1: U₀*(2:ℝ)^(j+1)≤ U₀*(2:ℝ)^J:=mul_le_mul_of_nonneg_left hpow (by linarith)
       have h2: U₀*(2:ℝ)^J≤ 2*(2:ℝ)^J*U₀:=by
         have: 0≤ (2:ℝ)^J*U₀:=by positivity
         linarith
       linarith
     have hlogU_ge: log T - (J:ℝ)*log 2≤ log U:=by
       dsimp [U]
       rw [Real.log_div hT_pos.ne' (by positivity),log_pow]
       have hcast: ((j+1:ℕ):ℝ)≤ (J:ℝ):=by exact_mod_cast hjJ
       have hmul:=mul_le_mul_of_nonneg_right hcast hlog2_pos.le
       linarith
     have hlog_sub_nn: 0≤ log T - (J:ℝ)*log 2:=by
       have: 0≤ (J:ℝ)*log 2:=mul_nonneg (cast_nonneg J) hlog2_pos.le
       linarith
     have hpow_lo: (log T - (J:ℝ)*log 2)^(k^2)≤ log U^(k^2):=pow_le_pow_left₀ hlog_sub_nn hlogU_ge _
     have hdy:=(hU₀_dyad U hU_ge).1
     rw [h2U] at hdy
     calc ((1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2)))*((1/2:ℝ)^j/2)
        =(1 - δ)*(q118 k*U*(log T - (J:ℝ)*log 2)^(k^2)):=by dsimp [U]; rw [pow_succ,one_div,inv_pow]; ring
       _ ≤ (1 - δ)*(q118 k*U*log U^(k^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_lo (by positivity)) (by linarith)
       _ ≤ F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1)):=hdy
   have hgeom_eq: ∑ j∈range J,((1/2:ℝ)^j/2)=1 - (1/2:ℝ)^J:=by
     rw [← sum_div,geom_sum_eq (by norm_num: (1/2:ℝ)≠1)]
     ring
   have hsum_lo: (1 - δ)*(1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2))≤ F T:=by
     have h1: (1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2))*(1 - (1/2:ℝ)^J) ≤
         ∑ j∈range J,(F (T/(2:ℝ)^j) - F (T/(2:ℝ)^(j+1))):=by
       rw [← hgeom_eq,mul_sum]
       exact sum_le_sum hterm_lo
     have hlog_sub_nn: 0≤ log T - (J:ℝ)*log 2:=by
       have: 0≤ (J:ℝ)*log 2:=mul_nonneg (cast_nonneg J) hlog2_pos.le
       linarith
     have hnn: 0≤ (1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2)):=by
       have: 0≤ 1 - δ:=by linarith
       positivity
     have h2: (1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2))*(1 - δ) ≤
         (1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2))*(1 - (1/2:ℝ)^J) :=
       mul_le_mul_of_nonneg_left (by linarith [hJ_le]) hnn
     have heq: (1 - δ)*(1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2)) =
         (1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2))*(1 - δ):=by ring
     rw [heq]
     exact h2.trans (h1.trans hFT_ge)
   have hrat_eq: (q118 k*T*(log T - (J:ℝ)*log 2)^(k^2)) /
       (q118 k*T*log T^(k^2)) =
       (1 - ((J:ℝ)*log 2)/log T)^(k^2):=by
     rw [mul_div_mul_left _ _ (mul_pos hC_pos hT_pos).ne',← div_pow,sub_div,div_self hlogT_pos.ne']
   have hlr: 1 - δ≤ (1 - ((J:ℝ)*log 2)/log T)^(k^2):=(hT_l T hT_Tl).le
   have hcube: 1 - 3*δ≤ (1 - δ)*(1 - δ)*(1 - δ):=by
     have: (1 - δ)*(1 - δ)*(1 - δ) - (1 - 3*δ)=δ^2*(3 - δ):=by ring
     have hnn: 0≤ δ^2*(3 - δ):=mul_nonneg (sq_nonneg δ) (by linarith)
     linarith
   calc 1 - 3*δ≤ (1 - δ)*(1 - δ)*(1 - δ):=hcube
     _ ≤ (1 - δ)*(1 - δ)*(1 - ((J:ℝ)*log 2)/log T)^(k^2):=mul_le_mul_of_nonneg_left hlr (mul_nonneg (by linarith) (by linarith))
     _ = ((1 - δ)*(1 - δ)*(q118 k*T*(log T - (J:ℝ)*log 2)^(k^2))) /
           (q118 k*T*log T^(k^2)):=by
         rw [mul_div_assoc ((1 - δ)*(1 - δ)),hrat_eq]
     _ ≤ F T/(q118 k*T*log T^(k^2)):=div_le_div_of_nonneg_right hsum_lo hden_pos.le
 rw [dist_eq,abs_lt]
 constructor <;> linarith
lemma q133 (k:ℕ) (hk: k=1∨k=2)
   (hk1: (k:ℝ)=1->arithmeticFactor (k:ℝ)=1) :
   arithmeticFactor (k:ℝ)*exp
     (2*logBarnesOnePlus (k:ℝ) - logBarnesOnePlus (2*(k:ℝ)))=q118 k:=by
 rcases hk with rfl | rfl
 · have ha1: arithmeticFactor 1=1:=by
     have h:=hk1 (by norm_num)
     simpa using h
   simp only [cast_one,mul_one,q118,↓reduceIte]
   rw [ha1,logBarnesOnePlus_one,logBarnesOnePlus_two]
   norm_num
 · simp only [Nat.cast_ofNat,q118,show (2:ℕ)≠1 by decide,if_false]
   have h22: (2:ℝ)*2=4:=by norm_num
   rw [h22,arithmeticFactor_two,logBarnesOnePlus_two,logBarnesOnePlus_four]
   rw [mul_zero,zero_sub,Real.exp_neg,Real.exp_log (by norm_num: (0:ℝ) < 12)]
   ring
lemma moment_tendsto_one (k:ℕ) (hk: k=1∨k=2)
   (hk1: (k:ℝ)=1->arithmeticFactor (k:ℝ)=1) :
   let C:=arithmeticFactor (k:ℝ)*exp
     (2*logBarnesOnePlus (k:ℝ) - logBarnesOnePlus (2*(k:ℝ)))
   Tendsto (fun T: ℝ =>
     (∫⁻ t in Set.Icc 0 T,
       ENNReal.ofReal (‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*(k:ℝ)))) /
       ENNReal.ofReal (T*C*log T^((k:ℝ)^2))) atTop (𝓝 1):=by
 dsimp only
 rw [q133 k hk hk1]
 have hreal:=q132 k hk
 have henn: Tendsto (fun T: ℝ =>
     ENNReal.ofReal ((∫ t in (0:ℝ)..T,‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)) /
       (q118 k*T*(log T)^(k^2)))) atTop (𝓝 1):=by
   have hcomp:=(ENNReal.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.comp hreal
   simpa [Function.comp_def,ENNReal.ofReal_one] using hcomp
 refine henn.congr' ?_
 filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with T hT
 have hT0: 0≤ T:=by linarith
 have hlogT: 0 < log T:=log_pos hT
 have hC: 0 < q118 k:=q119 k
 have hden_pos: 0 < q118 k*T*log T^(k^2):=by positivity
 have hden_eq: T*q118 k*log T^((k:ℝ)^2) =
     q118 k*T*log T^(k^2):=by
   have hpow: log T^((k:ℝ)^2)=log T^(k^2):=by
     have: ((k:ℝ)^2)=((k^2:ℕ):ℝ):=by push_cast; rfl
     rw [this,rpow_natCast]
   rw [hpow]; ring
 rw [hden_eq,ENNReal.ofReal_div_of_pos hden_pos]
 congr 1
 have hg_cont: Continuous (fun t:ℝ=>‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k)):=q122.norm.pow (2*k)
 rw [intervalIntegral.integral_of_le hT0,
   ofReal_integral_eq_lintegral_ofReal (hg_cont.integrableOn_Ioc)
     (Eventually.of_forall fun _=>pow_nonneg (norm_nonneg _) _),
   setLIntegral_congr Ioc_ae_eq_Icc]
 refine setLIntegral_congr_fun measurableSet_Icc (fun t _=>?_)
 have hpow: ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*(k:ℝ)) =
     ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*I)‖^(2*k):=by
   have: (2:ℝ)*(k:ℝ)=((2*k:ℕ):ℝ):=by push_cast; rfl
   rw [this,rpow_natCast]
 rw [hpow]
end KSMain


theorem OMA.solution : OMA.R_wp_keating_snaith_conjecture_R1.H1 := by
  intro k hk _ hk1
  rcases hk with rfl | rfl
  · simpa only [OMA.S_wp_keating_snaith_conjecture.moment, Nat.cast_one] using
      KSMain.moment_tendsto_one 1 (Or.inl rfl) (by simpa using hk1)
  · simpa only [OMA.S_wp_keating_snaith_conjecture.moment, Nat.cast_ofNat] using
      KSMain.moment_tendsto_one 2 (Or.inr rfl) (by intro h; norm_num at h)
