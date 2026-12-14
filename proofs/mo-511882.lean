import OMAStatements.S_mo_511882

/-!
The positive solutions are constructed by a convergent Volterra series.
The Euler bound follows from the sign of the derivative of
exp(-3 log(x)/2) times (u+2xu'). Consequently x*u(x)^2 ≤ d.
The derivative of the two-solution Wronskian is -a^3*x^2*u(x)*U(x).
Combining its change with the Euler bound gives the explicit separation.
For fixed input, variation of constants gives the exact integral equations
for both rows of a reference fundamental matrix. Two integral bounds
estimate the first omitted term and propagate its error through division.
-/

noncomputable section
namespace OMA.S_mo_511882

section
open Set MeasureTheory intervalIntegral

theorem scaled_potential (a e x : ℝ) (hx : 0 < x) :
    x^2*potential a e x = 5/16+5*x/8-3/4*(a*x)^2-5/8*x^2+
        17/8*(a*x)^2*x+15/32*x^3+e*(a*x)^3*x := by
  unfold potential reference remainderTerm
  field_simp
  ring

theorem potential_bounds {a e x : ℝ} (ha : 8 ≤ a) (he : e ∈ Icc (0:ℝ) 1)
    (hx : 0 < x) (hxd : x ≤ 1/(4*a)) :
    0 ≤ potential a e x ∧ potential a e x ≤ 3/(4*x^2) := by
  have han : 0 < a := by linarith
  have hh := (le_div_iff₀ (show 0 < 4*a by positivity)).mp hxd
  have hax : a*x ≤ 1/4 := by linarith
  have hx' : x ≤ 1/32 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx.le]
  have ha' : 0 ≤ a*x := by positivity
  have h2 : (a*x)^2 ≤ (1/4:ℝ)^2 := by gcongr
  have h3 : (a*x)^3 ≤ (1/4:ℝ)^3 := by gcongr
  have hx2 : x^2 ≤ (1/32:ℝ)^2 := by gcongr
  have hx3 : x^3 ≤ (1/32:ℝ)^3 := by gcongr
  have h2x : (a*x)^2*x ≤ (1/4:ℝ)^2*(1/32) := by gcongr
  have h3x : e*(a*x)^3*x ≤ 1*((1/4:ℝ)^3)*(1/32) := by gcongr; exact he.2
  have eh := he.1
  have hG : 0 ≤ e*(a*x)^3*x := by positivity
  have ht : 0 ≤ (a*x)^2*x := by positivity
  have hs := scaled_potential a e x hx
  constructor
  · apply nonneg_of_mul_nonneg_right (a := x^2) _ (by positivity)
    nlinarith [pow_nonneg hx.le 3]
  · apply (le_div_iff₀ (show 0 < 4*x^2 by positivity)).2
    nlinarith [sq_nonneg (a*x),sq_nonneg x]

theorem endpoint_sizes {a : ℝ} (ha : 8 ≤ a) :
    0 < 1/a^3 ∧ 1/a^3 ≤ (1/(4*a))/2 := by
  have h : 0 < a := by linarith
  constructor
  · positivity
  · rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ a*(a-8) by positivity) (show 0 ≤ a+8 by linarith)]

theorem perturbation_integral {a l d : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hd : d=1/(4*a))
    (hld : l ≤ d/2) :
    (1/512 : ℝ) ≤ ∫ x in l..d, a^3*x^2 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have dp : 0 < d := by rw [hd]; positivity
  have hc : l^3 ≤ (d/2)^3 := by gcongr
  have hscale : a^3*d^3=1/64 := by rw [hd]; field_simp; ring
  nlinarith [mul_nonneg (show 0 ≤ a^3 by positivity) (sub_nonneg.mpr hc)]

end

section
open Set MeasureTheory intervalIntegral

noncomputable def coefficient (q : ℝ → ℝ) (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 else q t

noncomputable def iteratedTerm (q : ℝ → ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => if b then 1 else 0
  | n+1, b, x => ∫ t in 0..x, coefficient q b t * iteratedTerm q n (!b) t

theorem coefficient_continuous {q : ℝ → ℝ} (hq : Continuous q) (b : Bool) :
    Continuous (coefficient q b) := by
  cases b
  · exact hq
  · exact continuous_const

theorem term_continuous {q : ℝ → ℝ} (hq : Continuous q) (n : ℕ) (b : Bool) :
    Continuous (iteratedTerm q n b) := by
  induction n generalizing b with
  | zero => cases b <;> exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive
      (fun a c => ((coefficient_continuous hq b).mul (ih (!b))).intervalIntegrable a c) 0

theorem term_bounds {q : ℝ → ℝ} (hq : Continuous q) {D K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ x ∈ Icc 0 D, q x ∈ Icc 0 K) (n : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc 0 D) :
    0 ≤ iteratedTerm q n b x ∧ iteratedTerm q n b x ≤ (K*x)^n/(n.factorial : ℝ) := by
  have hK0 : 0 ≤ K := by linarith
  induction n generalizing x b with
  | zero => cases b <;> norm_num [iteratedTerm]
  | succ n ih =>
    have hcoeff (t : ℝ) (ht : t ∈ Icc 0 x) : coefficient q b t ∈ Icc 0 K := by
      cases b
      · exact hQ t ⟨ht.1,ht.2.trans hx.2⟩
      · exact ⟨zero_le_one,hK⟩
    have hterm (t : ℝ) (ht : t ∈ Icc 0 x) := ih (!b) (show t ∈ Icc 0 D from ⟨ht.1,ht.2.trans hx.2⟩)
    change 0 ≤ ∫ t in 0..x, coefficient q b t * iteratedTerm q n (!b) t
      ∧ (∫ t in 0..x, coefficient q b t * iteratedTerm q n (!b) t) ≤ _
    constructor
    · apply intervalIntegral.integral_nonneg hx.1
      exact fun t ht => mul_nonneg (hcoeff t ht).1 (hterm t ht).1
    · calc
        _ ≤ ∫ t in 0..x, (K^(n+1)/(n.factorial : ℝ))*t^n := by
          apply intervalIntegral.integral_mono_on hx.1
            (((coefficient_continuous hq b).mul (term_continuous hq n (!b))).intervalIntegrable 0 x)
            ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 x)
          intro t ht
          change coefficient q b t * iteratedTerm q n (!b) t ≤ (K^(n+1)/(n.factorial : ℝ))*t^n
          calc
            _ ≤ K*((K*t)^n/(n.factorial : ℝ)) :=
              mul_le_mul (hcoeff t ht).2 (hterm t ht).2 (hterm t ht).1 hK0
            _ = _ := by rw [mul_pow, pow_succ]; ring
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, mul_pow]
          push_cast
          simp only [zero_pow (Nat.succ_ne_zero n),sub_zero]
          field_simp

end

section
open Set MeasureTheory intervalIntegral TopologicalSpace

noncomputable def pathSum (q : ℝ → ℝ) (b : Bool) (x : ℝ) : ℝ :=
  ∑' n : ℕ, iteratedTerm q n b x

theorem majorize_term {q : ℝ → ℝ} (hq : Continuous q) {D K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ x ∈ Icc 0 D, q x ∈ Icc 0 K) (n : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc 0 D) :
    ‖iteratedTerm q n b x‖ ≤ (K*D)^n/(n.factorial : ℝ) := by
  have hp := term_bounds hq hK hQ n b hx
  rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
  apply hp.2.trans
  have hK0 : 0 ≤ K := by linarith
  have hp0 : 0 ≤ x := hx.1
  gcongr
  exact hx.2

theorem sum_continuous {q : ℝ → ℝ} (hq : Continuous q) {D K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ x ∈ Icc 0 D, q x ∈ Icc 0 K) (b : Bool) :
    ContinuousOn (pathSum q b) (Icc 0 D) :=
  continuousOn_tsum (fun n => (term_continuous hq n b).continuousOn)
    (Real.summable_pow_div_factorial (K*D)) (fun n _ hx => majorize_term hq hK hQ n b hx)

theorem integral_equation {q : ℝ → ℝ} (hq : Continuous q) {D K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ x ∈ Icc 0 D, q x ∈ Icc 0 K) (b : Bool) {x : ℝ} (hx : x ∈ Icc 0 D) :
    pathSum q b x = (if b then 1 else 0) + ∫ t in 0..x, coefficient q b t * pathSum q (!b) t := by
  have hK0 : 0 ≤ K := by linarith
  have hD : 0 ≤ D := hx.1.trans hx.2
  let f (n : ℕ) : C(ℝ,ℝ) := ⟨fun t => coefficient q b t * iteratedTerm q n (!b) t,
    (coefficient_continuous hq b).mul (term_continuous hq n (!b))⟩
  have summ : Summable fun n : ℕ => ‖(f n).restrict (⟨uIcc 0 x, isCompact_uIcc⟩ : Compacts ℝ)‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun n : ℕ => K * ((K*D)^n/(n.factorial : ℝ))) _
      ((Real.summable_pow_div_factorial (K*D)).mul_left K)
    intro n
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have ht0 : (t : ℝ) ∈ Icc 0 x := by simpa only [uIcc_of_le hx.1] using (show (t : ℝ) ∈ uIcc 0 x from t.property)
    have ht : (t : ℝ) ∈ Icc 0 D := ⟨ht0.1,ht0.2.trans hx.2⟩
    have c : ‖coefficient q b t‖ ≤ K := by
      cases b
      · simpa [coefficient,Real.norm_eq_abs,abs_of_nonneg (hQ t ht).1] using (hQ t ht).2
      · simpa [coefficient] using hK
    change ‖coefficient q b t * iteratedTerm q n (!b) t‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul c (majorize_term hq hK hQ n (!b) ht) (norm_nonneg _) hK0
  have hs : Summable (fun n : ℕ => iteratedTerm q n b x) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (K*D)) (fun n => majorize_term hq hK hQ n b hx)
  rw [pathSum,hs.tsum_eq_zero_add]
  congr 1
  change (∑' n : ℕ, ∫ t in 0..x, f n t) = _
  rw [intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm summ]
  apply intervalIntegral.integral_congr
  intro t ht
  change (∑' n : ℕ, coefficient q b t * iteratedTerm q n (!b) t) = _
  rw [tsum_mul_left]
  rfl

theorem path_positive {q : ℝ → ℝ} (hq : Continuous q) {D K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ x ∈ Icc 0 D, q x ∈ Icc 0 K) (b : Bool) {x : ℝ} (hx : x ∈ Icc 0 D) :
    (if b then 1 else 0 : ℝ) ≤ pathSum q b x := by
  have hs : Summable (fun n : ℕ => iteratedTerm q n b x) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (K*D)) (fun n => majorize_term hq hK hQ n b hx)
  exact hs.le_tsum (i := 0) (fun n _ => (term_bounds hq hK hQ n b hx).1)

end

section
open Set MeasureTheory intervalIntegral Filter
open scoped Topology

theorem sum_deriv {q : ℝ → ℝ} (hq : Continuous q) {D K : ℝ} (hK : 1 ≤ K)
    (hQ : ∀ x ∈ Icc 0 D, q x ∈ Icc 0 K) (b : Bool) {s : ℝ} (hs : s ∈ Ioo 0 D) :
    HasDerivAt (pathSum q b) (coefficient q b s * pathSum q (!b) s) s := by
  let F := fun t => coefficient q b t * pathSum q (!b) t
  have hc : ContinuousOn F (Icc 0 D) := (coefficient_continuous hq b).continuousOn.mul
    (sum_continuous hq hK hQ (!b))
  have mem := Icc_mem_nhds hs.1 hs.2
  have hi : IntervalIntegrable F volume 0 s :=
    (hc.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
  have hm : StronglyMeasurableAtFilter F (𝓝 s) volume :=
    ⟨Icc 0 D,mem,hc.aestronglyMeasurable measurableSet_Icc⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm
    (hc.continuousAt mem)
  have hEq : pathSum q b =ᶠ[𝓝 s] (fun t => (if b then (1:ℝ) else 0) + ∫ v in 0..t, F v) := by
    filter_upwards [mem] with t ht using integral_equation hq hK hQ b ht
  simpa only [zero_add] using (((hasDerivAt_const s (if b then (1:ℝ) else 0)).add hd).congr_of_eventuallyEq hEq)

theorem normalized_exists {Q : ℝ → ℝ} {l d K : ℝ} (hld : l < d)
    (hK : 1 ≤ K) (hc : ContinuousOn Q (Icc l d))
    (hb : ∀ x ∈ Icc l d, Q x ∈ Icc 0 K) : ∃ u v, NormalizedPair Q l d u v := by
  let clip := fun s => max l (min d (d-s))
  have clip_mem (s : ℝ) : clip s ∈ Icc l d :=
    ⟨le_max_left _ _,max_le hld.le (min_le_left _ _)⟩
  have cc : Continuous clip := continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  let q := Q ∘ clip
  have qc : Continuous q := hc.comp_continuous cc clip_mem
  have qb (s : ℝ) (_ : s ∈ Icc 0 (d-l)) : q s ∈ Icc 0 K := hb _ (clip_mem s)
  let u := fun x => pathSum q true (d-x)
  let v := fun x => -pathSum q false (d-x)
  have hm : MapsTo (fun x => d-x) (Icc l d) (Icc 0 (d-l)) := fun x hx =>
    ⟨sub_nonneg.mpr hx.2,sub_le_sub_left hx.1 _⟩
  have go (x : ℝ) (hx : x ∈ Ioo l d) : d-x ∈ Ioo 0 (d-l) :=
    ⟨sub_pos.mpr hx.2,sub_lt_sub_left hx.1 _⟩
  have z : (0:ℝ) ∈ Icc 0 (d-l) := ⟨le_rfl,sub_nonneg.mpr hld.le⟩
  have zu := integral_equation qc hK qb true z
  have zv := integral_equation qc hK qb false z
  refine ⟨u,v,⟨(sum_continuous qc hK qb true).comp (continuous_const.sub continuous_id).continuousOn hm,
    ((sum_continuous qc hK qb false).comp (continuous_const.sub continuous_id).continuousOn hm).neg,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    have H := (sum_deriv qc hK qb true (go x hx)).comp x ((hasDerivAt_const x d).sub (hasDerivAt_id x))
    simpa [u,v,coefficient,Function.comp_def] using H
  · intro x hx
    have eqx : clip (d-x)=x := by simp [clip,min_eq_right hx.2.le,max_eq_right hx.1.le]
    have H := ((sum_deriv qc hK qb false (go x hx)).comp x ((hasDerivAt_const x d).sub (hasDerivAt_id x))).neg
    simpa [u,v,coefficient,Function.comp_def,q,eqx,Pi.neg_def] using H
  · simpa [u] using zu
  · simpa [v] using congrArg Neg.neg zv
  · intro x hx
    exact path_positive qc hK qb true (hm hx)

end

section
open Set

theorem euler_bound {Q u v : ℝ → ℝ} {l d : ℝ} (hl : 0 < l) (hld : l ≤ d)
    (H : NormalizedPair Q l d u v)
    (hq : ∀ x ∈ Icc l d, Q x ≤ 3/(4*x^2)) {x : ℝ} (hx : x ∈ Icc l d) :
    x*(u x)^2 ≤ d := by
  let w := fun t : ℝ => Real.exp ((-3/2)*Real.log t)
  let z := fun t : ℝ => u t + 2*t*v t
  have wn (t : ℝ) : 0 < w t := Real.exp_pos _
  have wd (t : ℝ) (ht : 0 < t) : HasDerivAt w ((-3/(2*t))*w t) t := by
    have hw := ((Real.hasDerivAt_log ht.ne').const_mul (-3/2)).exp
    convert hw using 1 <;> first | rfl | (dsimp [w]; field_simp <;> ring)
  have zd (t : ℝ) (ht : t ∈ Ioo l d) :
      HasDerivAt z (3*v t+2*t*(Q t*u t)) t := by
    have Ht := (H.du t ht).add (((hasDerivAt_id t).const_mul 2).mul (H.dv t ht))
    convert Ht using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have zc : ContinuousOn z (Icc l d) :=
    H.uc.add ((continuous_const.mul continuous_id).continuousOn.mul H.vc)
  have wc : ContinuousOn w (Icc l d) := fun t ht =>
    (wd t (hl.trans_le ht.1)).continuousAt.continuousWithinAt
  have de (t : ℝ) (ht : t ∈ Ioo l d) :
      HasDerivAt (fun s => w s*z s) (w t*u t*((2*t)*Q t-3/(2*t))) t := by
    have ht0 : 0 < t := hl.trans ht.1
    have Hd := (wd t ht0).mul (zd t ht)
    convert Hd using 1 <;> first | rfl | (dsimp [z]; field_simp; ring)
  have anti : AntitoneOn (fun t => w t*z t) (Icc l d) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => w t*u t*((2*t)*Q t-3/(2*t)))
      (convex_Icc _ _) (wc.mul zc)
    · intro t ht
      exact (de t (by simpa [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hm : t ∈ Icc l d := ⟨ht.1.le,ht.2.le⟩
      have t0 := hl.trans ht.1
      have a := (le_div_iff₀ (show 0 < 4*t^2 by positivity)).mp (hq t hm)
      apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (wn t).le (by linarith [H.positive t hm]))
      apply sub_nonpos.mpr
      apply (le_div_iff₀ (by positivity)).2
      nlinarith
  have zz (t : ℝ) (ht : t ∈ Icc l d) : 0 ≤ z t := by
    have h := anti ht (right_mem_Icc.mpr hld) ht.2
    have atd : z d=1 := by simp [z,H.ud,H.vd]
    change w d*z d ≤ w t*z t at h
    rw [atd,mul_one] at h
    exact nonneg_of_mul_nonneg_right ((wn d).le.trans h) (wn t)
  have incr : MonotoneOn (fun t => t*(u t)^2) (Icc l d) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => u t*z t)
      (convex_Icc _ _) (continuous_id.continuousOn.mul (H.uc.pow 2))
    · intro t ht
      rw [interior_Icc] at ht
      have D := (hasDerivAt_id t).mul ((H.du t ht).pow 2)
      have DD : HasDerivAt (fun s => s*(u s)^2) (u t*z t) t := by
        convert D using 1 <;> first | rfl | (dsimp [z]; ring)
      exact DD.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hm : t ∈ Icc l d := ⟨ht.1.le,ht.2.le⟩
      exact mul_nonneg (by linarith [H.positive t hm]) (zz t hm)
  simpa [H.ud] using incr hx (right_mem_Icc.mpr hld) hx.2

end

section
open Set MeasureTheory intervalIntegral

theorem wronskian_lower {a l d : ℝ} (ha : 0 < a) (hl : 0 < l) (hd : d=1/(4*a))
    (hld : l ≤ d/2) {u v U V : ℝ → ℝ}
    (H : NormalizedPair (potential a 0) l d u v)
    (G : NormalizedPair (potential a 1) l d U V) :
    (1/512 : ℝ) ≤ v l*U l-u l*V l := by
  let W := fun t => v t*U t-u t*V t
  let F := fun t => W t+(a^3/3)*t^3
  have dp : 0 < d := by rw [hd]; positivity
  have ld : l ≤ d := by linarith
  have wc : ContinuousOn W (Icc l d) := (H.vc.mul G.uc).sub (H.uc.mul G.vc)
  have fc : ContinuousOn F (Icc l d) := wc.add (continuous_const.mul (continuous_id.pow 3)).continuousOn
  have de (t : ℝ) (ht : t ∈ Ioo l d) : HasDerivAt F (a^3*t^2*(1-u t*U t)) t := by
    have DW := ((H.dv t ht).mul (G.du t ht)).sub ((H.du t ht).mul (G.dv t ht))
    have DF := DW.add (((hasDerivAt_id t).pow 3).const_mul (a^3/3))
    convert DF using 1 <;> first | rfl | (simp only [id_eq,potential,remainderTerm]; ring)
  have anti : AntitoneOn F (Icc l d) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => a^3*t^2*(1-u t*U t))
      (convex_Icc _ _) fc
    · intro t ht
      exact (de t (by simpa [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hm : t ∈ Icc l d := ⟨ht.1.le,ht.2.le⟩
      have prod : 1*1 ≤ u t*U t := mul_le_mul (H.positive t hm) (G.positive t hm) zero_le_one
        (by linarith [H.positive t hm])
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have cmp := anti (left_mem_Icc.mpr ld) (right_mem_Icc.mpr ld) ld
  simp only [F,W,H.ud,H.vd,G.ud,G.vd,mul_one,one_mul,sub_self,zero_add] at cmp
  have I := perturbation_integral ha hl.le hd hld
  rw [intervalIntegral.integral_const_mul,integral_pow] at I
  norm_num at I
  linarith

theorem separated_logs {a : ℝ} (ha : 8 ≤ a) {u v U V : ℝ → ℝ}
    (H : NormalizedPair (potential a 0) (1/a^3) (1/(4*a)) u v)
    (G : NormalizedPair (potential a 1) (1/a^3) (1/(4*a)) U V) :
    1/(128*a^2) ≤ v (1/a^3)/u (1/a^3)-V (1/a^3)/U (1/a^3) := by
  let l := 1/a^3
  let d := 1/(4*a)
  have ap : 0 < a := by linarith
  have dp : 0 < d := by dsimp [d]; positivity
  obtain ⟨hl,hld⟩ := endpoint_sizes ha
  have ld : l ≤ d := by change l ≤ d/2 at hld; linarith
  have hmem := left_mem_Icc.mpr ld
  have b0 := euler_bound hl ld H (fun t ht => (potential_bounds ha (e := 0) (by norm_num)
    (hl.trans_le ht.1) ht.2).2) hmem
  have b1 := euler_bound hl ld G (fun t ht => (potential_bounds ha (e := 1) (by norm_num)
    (hl.trans_le ht.1) ht.2).2) hmem
  have w := wronskian_lower ap hl rfl hld H G
  change 1/512 ≤ v l*U l-u l*V l at w
  change l*(u l)^2 ≤ d at b0
  change l*(U l)^2 ≤ d at b1
  have bp : l*(u l*U l) ≤ d := by
    nlinarith [mul_nonneg hl.le (sq_nonneg (u l-U l))]
  have ub : u l*U l ≤ a^2/4 := by
    have r : d=l*(a^2/4) := by dsimp [l,d]; field_simp
    rw [r] at bp
    exact le_of_mul_le_mul_left bp hl
  have u0 : 0 < u l := by linarith [H.positive l hmem]
  have U0 : 0 < U l := by linarith [G.positive l hmem]
  change 1/(128*a^2) ≤ v l/u l-V l/U l
  apply (div_le_iff₀ (show 0 < 128*a^2 by positivity)).2
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 128*a^2 by positivity) (sub_nonneg.mpr w)]

end

section
open Set MeasureTheory intervalIntegral

theorem boundary_derivative {Q u v : ℝ → ℝ} {l d : ℝ} (ld : l ≤ d) (H : NormalizedPair Q l d u v) :
    HasDerivWithinAt u (v l) (Icc l d) l := by
  have z := left_mem_Icc.mpr ld
  have fact : Fact (l ∈ Icc l d) := ⟨z⟩
  have D := intervalIntegral.integral_hasDerivWithinAt_right (a := l) (b := l) (s := Icc l d) (t := Icc l d)
    (show IntervalIntegrable v volume l l from IntervalIntegrable.refl) (H.vc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc l) (H.vc _ z)
  apply (D.const_add (u l)).congr_of_mem _ z
  intro x hx
  have sub : Icc l x ⊆ Icc l d := Icc_subset_Icc_right hx.2
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (H.uc.mono sub)
    (fun t ht => H.du t ⟨ht.1,ht.2.trans_le hx.2⟩) ((H.vc.mono sub).intervalIntegrable_of_Icc hx.1)
  linarith

theorem remainder_data {a e : ℝ} (ha : 8 ≤ a) (he : e ∈ Icc (0:ℝ) 1) :
    (∀ x : ℝ, |remainderTerm a e x-(17*a^2/8+15/32)*x| ≤ a^4*x^2) ∧
    (1/a ≤ remainderTerm a e (1/a^3) ∧ remainderTerm a e (1/a^3) ≤ 4/a) ∧
    (1/64 ≤ ∫ x in 1/a^3..1/(4*a), remainderTerm a e x) ∧
    (∫ x in 1/a^3..1/(4*a), remainderTerm a e x) ≤ 1 := by
  let l := 1/a^3
  let d := 1/(4*a)
  have ap : 0 < a := by linarith
  have dp : 0 < d := by dsimp [d]; positivity
  obtain ⟨lp,ld⟩ := endpoint_sizes ha
  change 0 < l at lp
  change l ≤ d/2 at ld
  have h1 := he.1
  have h2 := he.2
  have a2 : 1 ≤ a^2 := by nlinarith [sq_nonneg (a-1)]
  have a3 : a^3 ≤ a^4 := by nlinarith [mul_nonneg (show 0 ≤ a^3 by positivity) (show 0 ≤ a-1 by linarith)]
  refine ⟨?_,?_,?_⟩
  · intro x
    simp only [remainderTerm,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ e*a^3*x^2 by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ a^3*x^2 by positivity) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr a3) (sq_nonneg x)]
  · unfold remainderTerm
    constructor <;> field_simp <;> nlinarith [mul_nonneg (show 0 ≤ a^2-1 by linarith) (show 0 ≤ a^3 by positivity)]
  have intEq : (∫ x in l..d, remainderTerm a e x) =
      (17*a^2/8+15/32)*((d^2-l^2)/2)+e*a^3*((d^3-l^3)/3) := by
    unfold remainderTerm
    rw [intervalIntegral.integral_add (f := fun t => (17*a^2/8+15/32)*t) (g := fun t => e*a^3*t^2) ((continuous_const.mul continuous_id).intervalIntegrable l d)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable l d),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
    ring
  have a2d2 : a^2*d^2=1/16 := by dsimp [d]; field_simp; norm_num
  have a3d3 : a^3*d^3=1/64 := by dsimp [d]; field_simp; norm_num
  have dsmall : d ≤ 1/32 := by dsimp [d]; apply (div_le_div_iff₀ (by positivity) (by positivity)).2; linarith
  have d2s : d^2 ≤ (1/32:ℝ)^2 := by gcongr
  have l2s : l^2 ≤ (d/2)^2 := by gcongr
  have l3s : l^3 ≤ d^3 := by gcongr; linarith
  have e3 : 0 ≤ e*a^3 := by positivity
  have upper : e*a^3*(d^3-l^3) ≤ a^3*d^3 := by
    calc
      _ ≤ e*a^3*d^3 := by gcongr; nlinarith [pow_nonneg lp.le 3]
      _ ≤ 1*a^3*d^3 := by gcongr
      _ = _ := by ring
  change 1/64 ≤ ∫ x in l..d, remainderTerm a e x ∧ (∫ x in l..d, remainderTerm a e x) ≤ 1
  rw [intEq]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr l2s),mul_nonneg e3 (sub_nonneg.mpr l3s)]
  · nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg l),sq_nonneg l]

end

section
open Set MeasureTheory intervalIntegral

theorem uniform_integral_bound {g : ℝ → ℝ} {B x : ℝ} (hx : 0 ≤ x)
    (hg : ContinuousOn g (Icc 0 x)) (hb : ∀ t ∈ Icc 0 x, |g t| ≤ B) :
    |∫ t in 0..x, g t| ≤ B*x := by
  calc
    _ ≤ ∫ t in 0..x, |g t| := intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ _ in (0:ℝ)..x, B := intervalIntegral.integral_mono_on hx
      (hg.abs.intervalIntegrable_of_Icc hx) (intervalIntegrable_const) hb
    _ = _ := by simp; ring

theorem first_correction_bound {K J : ℝ → ℝ → ℝ} {y f : ℝ → ℝ} {x M N Z : ℝ}
    (hx : 0 ≤ x) (hM : 0 ≤ M) (hN : 0 ≤ N) (hZ : 0 ≤ Z)
    (hy : ContinuousOn y (Icc 0 x)) (hf : ContinuousOn f (Icc 0 x))
    (hK : ∀ s ∈ Icc 0 x, ContinuousOn (K s) (Icc 0 s))
    (hJ : ContinuousOn (J x) (Icc 0 x))
    (bK : ∀ s ∈ Icc 0 x, ∀ t ∈ Icc 0 s, |K s t| ≤ M)
    (bJ : ∀ t ∈ Icc 0 x, |J x t| ≤ N)
    (byval : ∀ t ∈ Icc 0 x, |y t| ≤ Z)
    (eqn : ∀ s ∈ Icc 0 x, y s = f s + ∫ t in 0..s, K s t*y t) :
    |(∫ t in 0..x, J x t*y t) - (∫ t in 0..x, J x t*f t)| ≤ N*M*Z*x^2/2 := by
  have hb (s : ℝ) (hs : s ∈ Icc 0 x) : |y s-f s| ≤ (M*Z)*s := by
    rw [eqn s hs, add_sub_cancel_left]
    have sub : Icc 0 s ⊆ Icc 0 x := Icc_subset_Icc_right hs.2
    apply uniform_integral_bound hs.1 ((hK s hs).mul (hy.mono sub))
    intro t ht
    change |K s t * y t| ≤ M*Z
    rw [abs_mul]
    exact mul_le_mul (bK s hs t ht) (byval t (sub ht)) (abs_nonneg _) hM
  have hc := hJ.mul (hy.sub hf)
  rw [← intervalIntegral.integral_sub (f := fun t => J x t*y t) (g := fun t => J x t*f t) ((hJ.mul hy).intervalIntegrable_of_Icc hx)
    ((hJ.mul hf).intervalIntegrable_of_Icc hx)]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∫ t in 0..x, |J x t*(y t-f t)| := intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ t in 0..x, (N*M*Z)*t := by
      apply intervalIntegral.integral_mono_on hx (hc.abs.intervalIntegrable_of_Icc hx)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 x)
      intro t ht
      change |J x t * (y t - f t)| ≤ N*M*Z*t

      rw [abs_mul]
      calc
        _ ≤ N*((M*Z)*t) := mul_le_mul (bJ t ht) (hb t ht) (abs_nonneg _) hN
        _ = _ := by ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem quotient_error {u v U V δ ε : ℝ} (hδ : |u-U| ≤ δ) (hε : |v-V| ≤ ε)
    (hsep : δ < |U|) :
    |v/u-V/U| ≤ (ε+|V/U| * δ)/(|U|-δ) := by
  have hδ0 := (abs_nonneg _).trans hδ
  have hU0 : U ≠ 0 := by intro H; simp [H] at hsep; linarith
  have hlow : |U|-δ ≤ |u| := by
    have h := abs_add_le u (U-u)
    rw [show u+(U-u)=U by ring, abs_sub_comm U u] at h
    linarith
  have hu0 : u ≠ 0 := by intro H; simp [H] at hlow; linarith
  have H : v/u-V/U = ((v-V)-(V/U)*(u-U))/u := by field_simp; ring
  rw [H, abs_div]
  have htop : |(v-V)-(V/U)*(u-U)| ≤ ε+|V/U| * δ := by
    calc
      _ ≤ |v-V|+|(V/U)*(u-U)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  exact div_le_div₀ ((abs_nonneg _).trans htop) htop (by linarith) hlow

end

section
open Set MeasureTheory intervalIntegral

theorem green_formula {q r y v h j k m : ℝ → ℝ} {D x : ℝ} (hx : x ∈ Icc 0 D)
    (hr : ContinuousOn r (Icc 0 D)) (Y : SolvesODE (fun t => q t+r t) y v D)
    (H : SolvesODE q h j D) (K : SolvesODE q k m D)
    (unitW : h x*m x-j x*k x=1) :
    let A := y 0*m 0-v 0*k 0
    let B := h 0*v 0-j 0*y 0
    (y x=h x*A+k x*B+∫ t in 0..x, ((k x*h t-h x*k t)*r t)*y t) ∧
    (v x=j x*A+m x*B+∫ t in 0..x, ((m x*h t-j x*k t)*r t)*y t) := by
  let α := fun t => y t*m t-v t*k t
  let β := fun t => h t*v t-j t*y t
  let P := fun t => h t*r t*y t
  let N := fun t => k t*r t*y t
  have sub : Icc 0 x ⊆ Icc 0 D := Icc_subset_Icc_right hx.2
  have ac : ContinuousOn α (Icc 0 x) := ((Y.uc.mul K.vc).sub (Y.vc.mul K.uc)).mono sub
  have bc : ContinuousOn β (Icc 0 x) := ((H.uc.mul Y.vc).sub (H.vc.mul Y.uc)).mono sub
  have pc : ContinuousOn P (Icc 0 x) := ((H.uc.mul hr).mul Y.uc).mono sub
  have nc : ContinuousOn N (Icc 0 x) := ((K.uc.mul hr).mul Y.uc).mono sub
  have da (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt α (-N t) t := by
    have hm : t ∈ Ioo 0 D := ⟨ht.1,ht.2.trans_le hx.2⟩
    have A := ((Y.du t hm).mul (K.dv t hm)).sub ((Y.dv t hm).mul (K.du t hm))
    convert A using 1 <;> first | rfl | (dsimp [N]; ring)
  have db (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt β (P t) t := by
    have hm : t ∈ Ioo 0 D := ⟨ht.1,ht.2.trans_le hx.2⟩
    have B := ((H.du t hm).mul (Y.dv t hm)).sub ((H.dv t hm).mul (Y.du t hm))
    convert B using 1 <;> first | rfl | (dsimp [P]; ring)
  have ia := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ac da
      (nc.neg.intervalIntegrable_of_Icc hx.1)
  have ib := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 bc db
      (pc.intervalIntegrable_of_Icc hx.1)
  rw [intervalIntegral.integral_neg] at ia
  have formula (c d : ℝ) : (∫ t in 0..x, ((d*h t-c*k t)*r t)*y t) =
      d*(∫ t in 0..x, P t)-c*(∫ t in 0..x, N t) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (f := fun t => d*P t) (g := fun t => c*N t)
        ((continuousOn_const.mul pc).intervalIntegrable_of_Icc hx.1)
        ((continuousOn_const.mul nc).intervalIntegrable_of_Icc hx.1)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [P,N]
    ring
  dsimp [α,β] at ia ib
  dsimp only
  rw [formula,formula]
  constructor
  · linear_combination y x * (-unitW) - h x * ia - k x * ib
  · linear_combination v x * (-unitW) - j x * ia - m x * ib

end

section
open Set MeasureTheory intervalIntegral

theorem pair_exists {a e : ℝ} (ha : 8 ≤ a) (he : e ∈ Icc (0:ℝ) 1) :
    ∃ u v, NormalizedPair (potential a e) (1/a^3) (1/(4*a)) u v := by
  let l := 1/a^3
  let d := 1/(4*a)
  have ap : 0 < a := by linarith
  obtain ⟨lp,ld⟩ := endpoint_sizes ha
  change 0 < l at lp
  change l ≤ d/2 at ld
  have dp : 0 < d := by dsimp [d]; positivity
  apply normalized_exists (K := 1+3/(4*l^2)) (show l < d by linarith)
  · have : 0 < 3/(4*l^2) := by positivity
    linarith
  · intro x hx
    have xp := lp.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    unfold potential reference remainderTerm
    fun_prop (disch := positivity)
  · intro x hx
    have xp := lp.trans_le hx.1
    have b := potential_bounds ha he xp hx.2
    refine ⟨b.1,b.2.trans ?_⟩
    have r : 3/(4*x^2) ≤ 3/(4*l^2) := by gcongr; exact hx.1
    linarith

theorem uniform_obstruction (C : ℝ) (hc : 0 ≤ C) :
    ∃ a : ℝ, 8 ≤ a ∧ ∃ u v U V : ℝ → ℝ,
      NormalizedPair (potential a 0) (1/a^3) (1/(4*a)) u v ∧
      NormalizedPair (potential a 1) (1/a^3) (1/(4*a)) U V ∧
      ∀ estimate : ℝ, C/a^3 < |v (1/a^3)/u (1/a^3)-estimate| ∨
        C/a^3 < |V (1/a^3)/U (1/a^3)-estimate| := by
  let a := 256*C+8
  have ha : 8 ≤ a := by dsimp [a]; linarith
  have ap : 0 < a := by linarith
  obtain ⟨u,v,H⟩ := pair_exists ha (e := 0) (by norm_num)
  obtain ⟨U,V,G⟩ := pair_exists ha (e := 1) (by norm_num)
  refine ⟨a,ha,u,v,U,V,H,G,?_⟩
  intro est
  by_contra! bad
  have h := separated_logs ha H G
  have h0 := le_abs_self (v (1/a^3)/u (1/a^3)-est)
  have h1 := neg_abs_le (V (1/a^3)/U (1/a^3)-est)
  have close : 1/(128*a^2) ≤ 2*C/a^3 := by
    rw [show 2*C/a^3=2*(C/a^3) by ring]
    linarith only [h,h0,h1,bad.1,bad.2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at close
  have aa : a-256*C=8 := by dsimp [a]; ring
  nlinarith [mul_pos (show 0 < a-256*C by linarith) (sq_pos_of_pos ap)]

end

end OMA.S_mo_511882

open OMA.S_mo_511882 MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_511882.main := by
  refine ⟨?_,uniform_obstruction,@green_formula,@first_correction_bound,@quotient_error⟩
  intro a ha
  obtain ⟨u,v,H⟩ := pair_exists ha (e := 0) (by norm_num)
  obtain ⟨U,V,G⟩ := pair_exists ha (e := 1) (by norm_num)
  obtain ⟨lp,ld⟩ := endpoint_sizes ha
  have ap : 0 < a := by linarith
  have dp : 0 < 1/(4*a) := by positivity
  have hld : 1/a^3 ≤ 1/(4*a) := by linarith
  exact ⟨remainder_data ha (by norm_num),remainder_data ha (by norm_num),u,v,U,V,H,G,
    boundary_derivative hld H,boundary_derivative hld G,separated_logs ha H G⟩
