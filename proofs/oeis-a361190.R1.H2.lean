import OMAReductions.R_oeis_a361190_R1
import Mathlib


/- The proof splits a quadrant excursion into three pieces. Positive harmonic functions
for the forward and reversed walks control excursions near the walls. The middle
transition density converges on compact subsets of the interior, and the limiting
endpoint laws give a positive normalized return limit along multiples of three.
An adjacent-return ratio extends the limit to every index. -/

section

namespace LatticeHarmonicProfile
open Real Complex Filter Set InnerProductSpace
open scoped Topology

noncomputable def theta : ℝ := Real.arctan (Real.sqrt 2)
noncomputable def order : ℝ := Real.pi/theta
noncomputable def point (h j : ℝ) : ℂ := ⟨(h+j)/2,Real.sqrt 2*h/2⟩
noncomputable def profile (z : ℂ) : ℝ := (z ^ (order:ℂ)).im

theorem theta_pos : 0<theta := Real.arctan_pos.mpr (by positivity)
theorem order_pos : 0<order := div_pos Real.pi_pos theta_pos
theorem order_angle : theta*order=Real.pi := by unfold order; field_simp [theta_pos.ne']

theorem order_bounds : 3<order ∧ order<4 := by
  have lo : Real.pi/4<theta := by
    rw [←Real.arctan_one]; apply Real.arctan_strictMono; exact Real.one_lt_sqrt_two
  have hi : theta<Real.pi/3 := by
    rw [←Real.arctan_sqrt_three]; apply Real.arctan_strictMono; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨(lt_div_iff₀ theta_pos).mpr (by linarith),(div_lt_iff₀ theta_pos).mpr (by linarith)⟩

theorem polar (z : ℂ) : profile z=‖z‖^order*Real.sin (z.arg*order) := Complex.cpow_ofReal_im ..

theorem analytic_power {z : ℂ} (hz : z∈Complex.slitPlane) :
    AnalyticAt ℂ (fun w : ℂ => w^(order:ℂ)) z := by
  apply DifferentiableOn.analyticOnNhd (s := Complex.slitPlane) _ Complex.isOpen_slitPlane z hz
  intro w hw
  exact ((Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt).differentiableWithinAt

theorem harmonic_extension {z : ℂ} (hz : 0<z.re) : HarmonicAt profile z :=
  (analytic_power (Or.inl hz)).harmonicAt_im

theorem homogeneity (z : ℂ) {r : ℝ} (hr : 0<r) :
    profile ((r:ℂ)*z)=r^order*profile z := by
  rw [polar,polar,Complex.arg_real_mul _ hr,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _),mul_assoc]

private theorem angle_of_point {h j : ℝ} (hp : 0<h+j) :
    (point h j).arg=Real.arctan (Real.sqrt 2*h/(h+j)) := by
  have hRe : 0<(point h j).re := by change 0<(h+j)/2; positivity
  have ha := Complex.tan_arg (point h j)
  have lo := (Complex.neg_pi_div_two_lt_arg_iff).2 (Or.inl hRe)
  have hi := (Complex.arg_lt_pi_div_two_iff).2 (Or.inl hRe)
  rw [← Real.arctan_tan lo hi,ha]
  congr 1
  change Real.sqrt 2*h/2/((h+j)/2)=_
  field_simp [hp.ne']

theorem positive_inside {h j : ℝ} (hh : 0<h) (hj : 0<j) : 0<profile (point h j) := by
  have hp : 0<h+j := by linarith
  have argp : 0<(point h j).arg := by rw [angle_of_point hp]; apply Real.arctan_pos.mpr; positivity
  have argu : (point h j).arg<theta := by
    rw [angle_of_point hp]; apply Real.arctan_strictMono
    apply (div_lt_iff₀ hp).2; nlinarith [mul_pos (by positivity : 0<Real.sqrt 2) hj]
  have hn : point h j ≠ 0 := by
    intro he; simpa [he] using argp
  rw [polar]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos argp order_pos) (order_angle ▸ mul_lt_mul_of_pos_right argu order_pos))

theorem wall_values {t : ℝ} (ht : 0≤t) : profile (point t 0)=0 ∧ profile (point 0 t)=0 := by
  rcases ht.eq_or_lt with v|v
  · subst t
    have e : point 0 0=0 := by apply Complex.ext <;> simp [point]
    simp [e,polar]
  have a := angle_of_point (h:=t) (j:=0) (by simpa)
  have b := angle_of_point (h:=0) (j:=t) (by simpa)
  simp [v.ne',theta] at a b
  constructor
  · rw [polar,a,←show theta=Real.arctan (Real.sqrt 2) by rfl, order_angle,Real.sin_pi,mul_zero]
  · rw [polar,b]; simp

noncomputable def falling (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => falling s n * (s-n)

theorem derivative_formula (s : ℝ) (k : ℕ) {z : ℂ} (hz : z∈Complex.slitPlane) :
    iteratedDeriv k (fun w : ℂ => w^(s:ℂ)) z =
      (falling s k:ℂ) * z^((s:ℂ)-k) := by
  induction k generalizing z with
  | zero => simp [falling]
  | succ k ih =>
    have e : iteratedDeriv k (fun w : ℂ => w^(s:ℂ)) =ᶠ[𝓝 z]
        (fun w : ℂ => (falling s k:ℂ)*w^((s:ℂ)-k)) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ,e.deriv_eq,
      ((Complex.hasStrictDerivAt_cpow_const (c:=(s:ℂ)-k) hz).hasDerivAt.const_mul (falling s k:ℂ)).deriv]
    simp only [falling,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [sub_add_eq_sub_sub]; ring

theorem derivative_size (s : ℝ) (k : ℕ) {z : ℂ} (hz : z∈Complex.slitPlane) :
    ‖iteratedDeriv k (fun w : ℂ => w^(s:ℂ)) z‖ = |falling s k| * ‖z‖^(s-k) := by
  rw [derivative_formula s k hz,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real]
  simp
end LatticeHarmonicProfile

namespace LatticeAngularTaylor
open Real Complex Set Metric
open LatticeHarmonicProfile (falling derivative_size derivative_formula)
noncomputable def jetAt (q : ℝ) (k : ℕ) (w : ℂ) : ℂ := (falling q k:ℂ)*w^((q:ℂ)-k)
variable (q : ℝ)
private theorem jet_hasDeriv (k : ℕ) {w : ℂ} (hw : w∈Complex.slitPlane) :
    HasDerivAt ((jetAt q) k) ((jetAt q) (k+1) w) w := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (q:ℂ)-k) hw).hasDerivAt.const_mul (falling q k:ℂ)
  convert! h using 1
  unfold jetAt
  simp only [falling,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
  rw [sub_add_eq_sub_sub]; ring

noncomputable def quadraticAt (z v : ℂ) := (jetAt q) 0 z + v*(jetAt q) 1 z + v^2/2*(jetAt q) 2 z
private theorem translated_deriv (b w : ℂ) (hw : 0<w.re) :
    HasDerivAt (fun t => (quadraticAt q) t (b-t)) ((b-w)^2/2*(jetAt q) 3 w) w := by
  have h := (hasDerivAt_const w b).sub (hasDerivAt_id w)
  have s : w∈Complex.slitPlane := Or.inl hw
  have q := ((jet_hasDeriv q 0 s).add (h.mul (jet_hasDeriv q 1 s))).add
    (((h.pow 2).div_const 2).mul (jet_hasDeriv q 2 s))
  convert! q using 1
  simp; ring

theorem local_taylor (hq : 3 ≤ q) (z v : ℂ) (inside : ‖v‖<z.re) :
    ‖(z+v)^(q:ℂ) - (quadraticAt q) z v‖ ≤
      2*|falling q 3| * (2*‖z‖)^(q-3)*‖v‖^3 := by
  let b := z+v
  let F := fun w => (quadraticAt q) w (b-w)
  let C := (2*‖v‖)^2/2 * (|falling q 3| * (2*‖z‖)^(q-3))
  have he (w : ℂ) (hw : w∈closedBall z ‖v‖) : ‖w-z‖≤‖v‖ := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have re (w : ℂ) (hw : w∈closedBall z ‖v‖) : 0<w.re := by
    have := (Complex.re_le_norm (z-w)).trans ((norm_sub_rev z w) ▸ he w hw)
    simp only [Complex.sub_re] at this; linarith
  have hbound (w : ℂ) (hw : w∈closedBall z ‖v‖) : ‖(b-w)^2/2*(jetAt q) 3 w‖≤C := by
    have hbw : ‖b-w‖≤2*‖v‖ := by
      have t := norm_add_le v (z-w)
      rw [norm_sub_rev z w] at t
      have eq : b-w=v+(z-w) := by dsimp [b]; ring
      rw [eq]; linarith [he w hw]
    have hnorm : ‖w‖≤2*‖z‖ := by
      have t := norm_add_le (w-z) z
      rw [sub_add_cancel] at t
      linarith [he w hw,Complex.re_le_norm z]
    have hh : ‖(jetAt q) 3 w‖ = |falling q 3| * ‖w‖^(q-3) := by
      have h := derivative_size q 3 (Or.inl (re w hw))
      rw [derivative_formula q 3 (Or.inl (re w hw))] at h
      simpa [jetAt] using h
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hh,C]
    gcongr
  have M := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F)
    (fun w hw => (translated_deriv q b w (re w hw)).differentiableAt)
    (fun w hw => (translated_deriv q b w (re w hw)).deriv ▸ hbound w hw)
    (mem_closedBall_self (norm_nonneg v)) (y:=b) (by simp [b,mem_closedBall,dist_eq_norm])
  have f0 : F z=(quadraticAt q) z v := by simp [F,b]
  have f1 : F b=b^(q:ℂ) := by simp [F,quadraticAt,jetAt,falling]
  rw [f0,f1] at M
  simpa only [b,add_sub_cancel_left] using (M.trans_eq (by dsimp [C,b]; rw [add_sub_cancel_left]; ring))
private theorem jet_norm (k : ℕ) (z : ℂ) : ‖(jetAt q) k z‖ = |falling q k| * ‖z‖^(q-k) := by
  simp only [jetAt,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real,
    Complex.norm_real,Real.norm_eq_abs]

private theorem far_term (k : ℕ) (hk : (k:ℝ)≤q) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (ht : 0<x+y) :
    y^k*x^(q-k) ≤ (x+y)^q := by
  calc
    _ ≤ (x+y)^k*(x+y)^(q-k) := by gcongr <;> linarith
    _ = (x+y)^q := by
      rw [←Real.rpow_natCast,←Real.rpow_add ht]; ring_nf

private theorem far_taylor (hq : 3 ≤ q) (z v : ℂ) (large : ‖z‖≤2*‖v‖) (ht : 0<‖z‖+‖v‖) :
    ‖(z+v)^(q:ℂ)-(quadraticAt q) z v‖ ≤
    (1+|falling q 0|+|falling q 1|+|falling q 2|) * 3^q*‖v‖^q := by
  let t := ‖z‖+‖v‖
  have step0 := far_term q 0 (by simpa using (show 0 ≤ q by linarith)) (norm_nonneg z) (norm_nonneg v) ht
  have step1 := far_term q 1 (by norm_num; linarith [hq]) (norm_nonneg z) (norm_nonneg v) ht
  have step2 := far_term q 2 (by norm_num; linarith [hq]) (norm_nonneg z) (norm_nonneg v) ht
  have j0 : ‖(jetAt q) 0 z‖ ≤ |falling q 0| * t^q := by
    rw [jet_norm]; gcongr; simpa [t] using step0
  have j1 : ‖v*(jetAt q) 1 z‖ ≤ |falling q 1| * t^q := by
    rw [norm_mul,jet_norm]
    calc
      _ = |falling q 1| * (‖v‖ * ‖z‖^(q-(1:ℕ))) := by ring
      _ ≤ _ := by gcongr; simpa [t] using step1
  have j2 : ‖v^2/2*(jetAt q) 2 z‖ ≤ |falling q 2| * t^q := by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,jet_norm]
    calc
      _ ≤ |falling q 2| * (‖v‖^2 * ‖z‖^(q-(2:ℕ))) := by
        calc
          _ ≤ ‖v‖^2 * (|falling q 2| * ‖z‖^(q-((2:ℕ):ℝ))) :=
            mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by gcongr
  have base : ‖(z+v)^(q:ℂ)‖≤t^q := by
    rw [Complex.norm_cpow_real]; exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (show 0 ≤ q by linarith)
  have scale : t^q ≤ 3^q*‖v‖^q := by
    rw [←Real.mul_rpow (by norm_num) (norm_nonneg _)]
    apply Real.rpow_le_rpow (by dsimp [t]; positivity) _ (show 0 ≤ q by linarith)
    dsimp [t]; linarith
  calc
    _ ≤ ‖(z+v)^(q:ℂ)‖ + ‖(quadraticAt q) z v‖ := norm_sub_le ..
    _ ≤ (1+|falling q 0|+|falling q 1|+|falling q 2|)*t^q := by
      unfold quadraticAt
      linarith only [base,j0,j1,j2,norm_add_le ((jetAt q) 0 z) (v*(jetAt q) 1 z),
        norm_add_le ((jetAt q) 0 z+v*(jetAt q) 1 z) (v^2/2*(jetAt q) 2 z)]
    _ ≤ _ := by rw [mul_assoc]; gcongr

noncomputable def smallConstantAt : ℝ := 2*|falling q 3| * (2:ℝ)^(q-3)
noncomputable def largeConstantAt : ℝ := (1+|falling q 0|+|falling q 1|+|falling q 2|) * (3:ℝ)^q

theorem all_jumps (hq : 3 ≤ q) (z v : ℂ) (hcone : ‖z‖≤2*z.re) (hz : 0<‖z‖) :
    ‖(z+v)^(q:ℂ)-(quadraticAt q) z v‖ ≤
    (smallConstantAt q)*‖z‖^(q-3)*‖v‖^3 + (largeConstantAt q)*‖v‖^q := by
  by_cases h : ‖v‖<z.re
  · have ht := local_taylor q hq z v h
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg _)] at ht
    have b : 0≤(largeConstantAt q)*‖v‖^q := by unfold largeConstantAt; positivity
    unfold smallConstantAt
    linarith only [b,ht]
  · have far := far_taylor q hq z v (by linarith) (by linarith [norm_nonneg v])
    have b : 0 ≤ (smallConstantAt q)*‖z‖^(q-3)*‖v‖^3 := by unfold smallConstantAt; positivity
    exact far.trans (le_add_of_nonneg_left b)
end LatticeAngularTaylor

namespace LatticeHarmonicProfile
open Real Complex Set Metric

noncomputable def jet (k : ℕ) (w : ℂ) : ℂ := (falling order k:ℂ)*w^((order:ℂ)-k)
noncomputable def quadratic (z v : ℂ) := jet 0 z + v*jet 1 z + v^2/2*jet 2 z

end LatticeHarmonicProfile

namespace LatticeHarmonicProfile
open Real Complex Filter

noncomputable def smallConstant := 2*|falling order 3| * (2:ℝ)^(order-3)
noncomputable def largeConstant := (1+|falling order 0|+|falling order 1|+|falling order 2|) * (3:ℝ)^order

theorem all_jumps (z v : ℂ) (hcone : ‖z‖≤2*z.re) (hz : 0<‖z‖) :
    ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤
    smallConstant*‖z‖^(order-3)*‖v‖^3 + largeConstant*‖v‖^order := by
  exact LatticeAngularTaylor.all_jumps order order_bounds.1.le z v hcone hz
end LatticeHarmonicProfile

namespace LatticeHarmonicProfile
open Real Complex
theorem point_margin {h j : ℝ} (hh : 0≤h) (hj : 0≤j) :
    ‖point h j‖≤2*(point h j).re := by
  have e := Complex.sq_norm_sub_sq_re (point h j)
  change ‖point h j‖^2-((h+j)/2)^2=(Real.sqrt 2*h/2)^2 at e
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at e
  change ‖point h j‖≤2*((h+j)/2)
  nlinarith [norm_nonneg (point h j),sq_nonneg h,sq_nonneg j,mul_nonneg hh hj]

end LatticeHarmonicProfile

namespace LatticeWalkGreen
open Finset Filter
open scoped Topology
abbrev Site := ℕ × ℕ
abbrev Field := Site → ℝ

noncomputable def T (f : Field) (x : Site) : ℝ :=
  f (x.1+1,x.2)/4 + (if x.1=0 then 0 else f (x.1-1,x.2+2))/4 +
    (if x.2=0 then 0 else f (x.1,x.2-1))/2

noncomputable def iter : ℕ → Field → Field
  | 0,f => f
  | n+1,f => T (iter n f)

theorem mono {f g : Field} (h : ∀ x, f x ≤ g x) (x) : T f x  ≤  T g x := by
  dsimp only [T]; split_ifs <;> gcongr <;> apply h

theorem pos {f : Field} (h : ∀ x, 0 ≤ f x) (x) : 0 ≤ T f x := by
  have := mono (f:=fun _ => 0) h x
  simpa [T] using this

theorem add (f g : Field) (x) : T (fun y => f y+g y) x=T f x+T g x := by
  unfold T; split_ifs <;> ring

theorem smul (a : ℝ) (f : Field) (x) : T (fun y => a*f y) x=a*T f x := by
  unfold T; split_ifs <;> ring

theorem iter_mono {f g : Field} (h : ∀ x, f x ≤ g x) (n x) : iter n f x ≤ iter n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact mono ih x

theorem iter_pos {f : Field} (h : ∀ x, 0 ≤ f x) (n x) : 0 ≤ iter n f x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact pos ih x

theorem iter_add (n : ℕ) (f g : Field) (x : Site) :
    iter n (fun y => f y+g y) x=iter n f x+iter n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => change T _ x=T _ x+T _ x; rw [funext ih,add]

theorem iter_smul (n : ℕ) (a : ℝ) (f : Field) (x : Site) :
    iter n (fun y => a*f y) x=a*iter n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => change T _ x=a*T _ x; rw [funext ih,smul]

theorem iterate_step (n : ℕ) (f : Field) : iter n (T f)=iter (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => change T (iter n (T f))=T (iter (n+1) f); rw [ih]

def barrier (a b : ℝ) := a*b*(7*a+4*b)
def V (x : Site) : ℝ := barrier ((x.1:ℝ)+1) ((x.2:ℝ)+1)
noncomputable def cost (x : Site) : ℝ := ((x.1:ℝ)+1)+(((x.2:ℝ)+1)+1)/2

theorem V_nonneg (x : Site) : 0 ≤ V x := by unfold V barrier; positivity
theorem cost_pos (x : Site) : 0<cost x := by unfold cost; positivity

private theorem polynomial_step (a b : ℝ) :
    barrier (a+1) b/4+barrier (a-1) (b+2)/4+barrier a (b-1)/2=
      barrier a b-(a+(b+1)/2) := by unfold barrier; ring

theorem barrier_step (x : Site) : T V x=V x-cost x := by
  rcases x with ⟨i,j⟩
  have e := polynomial_step ((i:ℝ)+1) ((j:ℝ)+1)
  cases i <;> cases j <;> simp [T,V,cost,barrier,Nat.cast_add] at * <;> ring

theorem green_finite (n : ℕ) (x : Site) :
    (∑ k ∈ range n, iter k cost x) + iter n V x = V x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [sum_range_succ]
    have e : V = fun y => cost y + T V y := by funext y; rw [barrier_step]; ring
    have step := iter_add n cost (T V) x
    rw [←e,iterate_step] at step
    linarith

theorem green_cost (x : Site) :
    Summable (fun n => iter n cost x) ∧ (∑' n, iter n cost x)  ≤  V x := by
  have positive (n) := iter_pos (fun y => (cost_pos y).le) n x
  have upper (n) : ∑ k ∈ range n, iter k cost x  ≤  V x := by
    linarith only [green_finite n x,iter_pos V_nonneg n x]
  have sm := summable_of_sum_range_le positive upper
  exact ⟨sm,le_of_tendsto' sm.hasSum.tendsto_sum_nat upper⟩

private theorem abs_iter {f : Field} {D : ℝ} (h : ∀ x, |f x|  ≤  D*cost x) (n x) :
    |iter n f x|  ≤  D*iter n cost x := by
  have up := iter_mono (fun y => (abs_le.mp (h y)).2) n x
  have lo := iter_mono (f:=fun y => (-D)*cost y) (g:=f) (fun y => by linarith only [(abs_le.mp (h y)).1]) n x
  rw [iter_smul] at up lo
  exact abs_le.mpr ⟨by linarith,up⟩

theorem harmonic_limit (u : Field) (D : ℝ) (hD : 0 ≤ D)
    (drift : ∀ x, |T u x-u x|  ≤  D*cost x) :
    ∃ v : Field, (∀ x, Tendsto (fun n => iter n u x) atTop (𝓝 (v x))) ∧
      (∀ x, T v x=v x) ∧ (∀ x, |v x-u x|  ≤  D*V x) := by
  let d : Field := fun x => T u x-u x
  have telesc (n x) : iter n u x=u x+∑ i ∈ range n, iter i d x := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have e : T u=fun x => u x+d x := by funext y; dsimp [d]; ring
      have s := iter_add n u d x
      rw [←e,iterate_step] at s
      rw [s,ih,sum_range_succ]; ring
  have bound (n x) : ‖iter n d x‖ ≤ D*iter n cost x := abs_iter drift n x
  have sa (x) := ((green_cost x).1.mul_left D).of_norm_bounded (fun n => bound n x)
  let v : Field := fun x => u x+∑' n, iter n d x
  have lim (x) : Tendsto (fun n => iter n u x) atTop (𝓝 (v x)) := by
    simp_rw [telesc]; exact tendsto_const_nhds.add (sa x).hasSum.tendsto_sum_nat
  refine ⟨v,lim,?_,?_⟩
  · intro x
    have shifted := (lim x).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique _ shifted
    change Tendsto (fun n => T (iter n u) x) atTop (𝓝 (T v x))
    dsimp [T]; split_ifs <;> apply_rules [Filter.Tendsto.add,Filter.Tendsto.div_const,lim,tendsto_const_nhds]
  · intro x
    change |u x+_ - u x| ≤ _
    rw [add_sub_cancel_left]
    have S := (green_cost x).1.mul_left D
    have N : Summable (fun n => ‖iter n d x‖) := Summable.of_nonneg_of_le
      (fun i => norm_nonneg _) (fun n => bound n x) S
    have h := (norm_tsum_le_tsum_norm N).trans (N.tsum_le_tsum (fun n => bound n x) S)
    calc
      _  ≤  _ := h
      _ = D*(∑' n, iter n cost x) := ((green_cost x).1.hasSum.mul_left D).tsum_eq
      _  ≤  _ := mul_le_mul_of_nonneg_left (green_cost x).2 hD
end LatticeWalkGreen

namespace LatticeDiscreteProfile
open Real Complex Filter LatticeHarmonicProfile LatticeWalkGreen
open scoped Topology
noncomputable def z (x : Site) := point ((x.1:ℝ)+1) ((x.2:ℝ)+1)
noncomputable def u (x : Site) := profile (z x)
noncomputable def up : ℂ := point 1 0
noncomputable def down : ℂ := point (-1) 2
noncomputable def leftStep : ℂ := point 0 (-1)

private theorem point_add (a b c d : ℝ) : point (a+c) (b+d)=point a b+point c d := by
  apply Complex.ext <;> simp [point] <;> ring

private theorem drift_cancel :
    up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem quadratic_avg (w : ℂ) :
    quadratic w up/4+quadratic w down/4+quadratic w leftStep/2=w^(order:ℂ) := by
  have a := drift_cancel.1
  have b := drift_cancel.2
  have j0 : jet 0 w=w^(order:ℂ) := by simp [jet,falling]
  unfold quadratic
  rw [j0]
  linear_combination (jet 1 w/4)*a+(jet 2 w/8)*b

theorem step_eq (x : Site) : T u x=profile (z x+up)/4+profile (z x+down)/4+profile (z x+leftStep)/2 := by
  rcases x with ⟨i,j⟩
  dsimp only [T,u,z,up,down,leftStep,Prod.fst,Prod.snd]
  rw [←point_add,←point_add,←point_add]
  have wallL (b : ℝ) (hb : 0 ≤ b) : profile (point 0 b)=0 := (wall_values hb).2
  have wallR (a : ℝ) (ha : 0 ≤ a) : profile (point a 0)=0 := (wall_values ha).1
  cases i <;> cases j <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [wallL,wallR]

private noncomputable def err (x : Site) (v : ℂ) := profile (z x+v)-(quadratic (z x) v).im
private noncomputable def coefficient (v : ℂ) := 2*smallConstant*‖v‖^3+largeConstant*‖v‖^order
private theorem coef_nonneg (v : ℂ) : 0 ≤ coefficient v := by unfold coefficient smallConstant largeConstant; positivity

private theorem err_bd (x : Site) (v : ℂ) : |err x v|  ≤  coefficient v * cost x := by
  have a : 0 ≤ (x.1:ℝ)+1 := by positivity
  have b : 0 ≤ (x.2:ℝ)+1 := by positivity
  have hm : ‖z x‖ ≤ 2*(z x).re := point_margin a b
  have re := Complex.re_le_norm (z x)
  have hc : 1 ≤ cost x := by unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hr : 1 ≤ ‖z x‖ := by
    change ((x.1:ℝ)+1+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hsize : ‖z x‖ ≤ 2*cost x := by
    change _  ≤  2*((x.1+1+(x.2+1:ℝ))/2) at hm
    unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have r : ‖z x‖^(order-3) ≤ 2*cost x := by
    apply le_trans _ hsize
    rw [←Real.rpow_one ‖z x‖]; conv_lhs => rw [Real.rpow_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [order_bounds.2])
  have h := (Complex.abs_im_le_norm ((z x+v)^(order:ℂ)-quadratic (z x) v)).trans
    (all_jumps (z x) v hm (by linarith))
  change |err x v|  ≤  _ at h
  have sm : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have lg : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r sm) (pow_nonneg (norm_nonneg v) 3)
  have h2 := mul_nonneg (mul_nonneg lg (Real.rpow_nonneg (norm_nonneg v) order)) (sub_nonneg.mpr hc)
  unfold coefficient
  linarith only [h,h1,h2]

theorem drift_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |T u x-u x| ≤  D*cost x := by
  refine ⟨coefficient up/4+coefficient down/4+coefficient leftStep/2,?_,?_⟩
  · linarith [coef_nonneg up,coef_nonneg down,coef_nonneg leftStep]
  intro x
  have q := congrArg Complex.im (quadratic_avg (z x))
  simp [Complex.div_ofNat_im] at q
  have eq : T u x-u x=err x up/4 + err x down/4 + err x leftStep/2 := by
    rw [step_eq]; unfold u err profile; linarith only [q]
  rw [eq]
  have t := abs_add_le (err x up/4 + err x down/4) (err x leftStep/2)
  have t' := abs_add_le (err x up/4) (err x down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at t t'
  linarith only [t,t',err_bd x up,err_bd x down,err_bd x leftStep]

theorem approx_harmonic : ∃ D : ℝ, 0 ≤ D ∧ ∃ H : Field,
    (∀ x, Tendsto (fun n => iter n u x) atTop (𝓝 (H x))) ∧
    (∀ x, T H x=H x) ∧ (∀ x, |H x-u x| ≤ D*V x) := by
  obtain ⟨D,hD,bd⟩ := drift_bound
  exact ⟨D,hD,harmonic_limit u D hD bd⟩
end LatticeDiscreteProfile

namespace LatticeDiscreteProfile
open LatticeHarmonicProfile LatticeWalkGreen Filter Real
open scoped Topology

private theorem neighbours {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x)
    (harm : ∀ x,T H x=H x) {i j : ℕ} (zero : H (i,j)=0) :
    H (i+1,j)=0 ∧ (0 < i → H (i-1,j+2)=0) ∧ (0 < j → H (i,j-1)=0) := by
  have e := (harm (i,j)).trans zero
  dsimp [T] at e
  split_ifs at e <;> refine ⟨?_,?_,?_⟩
  all_goals try intro h
  all_goals first | omega | linarith [pos (i+1,j),pos (i-1,j+2),pos (i,j-1)]

private theorem zero_at_origin {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x)
    (harm : ∀ x,T H x=H x) {i j : ℕ} (zero : H (i,j)=0) : H (0,0)=0 := by
  have west (m) (h : H (0,m)=0) : H (0,0)=0 := by
    induction m with
    | zero => exact h
    | succ m ih => exact ih ((neighbours pos harm h).2.2 (by omega))
  induction i generalizing j with
  | zero => exact west j zero
  | succ i ih => exact ih ((neighbours pos harm zero).2.1 (by omega))

private theorem zero_diagonal {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x)
    (harm : ∀ x,T H x=H x) (zero : H (0,0)=0) (n) : H (n,n)=0 := by
  have upAll (m : ℕ) : H (m,0)=0 := by
    induction m with
    | zero => exact zero
    | succ m ih => exact (neighbours pos harm ih).1
  have downAll (k i j : ℕ) (h : H (i+k,j)=0) : H (i,j+2*k)=0 := by
    induction k generalizing j with
    | zero => simpa using h
    | succ k ih =>
      have h' := (neighbours pos harm h).2.1 (by omega)
      have v := ih (j+2) (by simpa using h')
      simpa only [show j+2+2*k=j+2*(k+1) by omega] using v
  have west (k i j : ℕ) (h : H (i,j+k)=0) : H (i,j)=0 := by
    induction k with
    | zero => simpa using h
    | succ k ih => exact ih ((neighbours pos harm h).2.2 (by omega))
  apply west n n n
  simpa [two_mul] using downAll n n 0 (upAll (n+n))

private theorem diag_u (n : ℕ) : u (n,n)=((n:ℝ)+1)^order*profile (point 1 1) := by
  have eq : z (n,n)=(((n:ℝ)+1:ℝ):ℂ)*point 1 1 := by
    apply Complex.ext <;> simp [z,point,Complex.mul_re,Complex.mul_im] <;> ring
  unfold u; rw [eq,homogeneity _ (by positivity)]

private theorem diag_V (n : ℕ) : V (n,n)=11*((n:ℝ)+1)^3 := by unfold V barrier; dsimp; ring

private theorem diagonal_limit {H : LatticeWalkGreen.Field} {D : ℝ} (hD : 0 ≤ D)
    (est : ∀ x, |H x-u x| ≤ D*V x) :
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have base : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have dec := (tendsto_rpow_neg_atTop (by linarith [order_bounds.1] : 0 < order-3)).comp base
  have upper : Tendsto (fun n : ℕ => (D*11)*((n:ℝ)+1)^(-(order-3))) atTop (𝓝 0) := by
    simpa using dec.const_mul (D*11)
  apply squeeze_zero (fun n => dist_nonneg) _ upper
  intro n
  have h := est (n,n)
  rw [diag_u,diag_V] at h
  let b := (n:ℝ)+1
  have bp : 0<b := by dsimp [b]; positivity
  have pow_pos := Real.rpow_pos_of_pos bp order
  rw [Real.dist_eq]
  change |H (n,n)/b^order-profile (point 1 1)| ≤ (D*11)*b^(-(order-3))
  have div : H (n,n)/b^order-profile (point 1 1)=(H (n,n)-b^order*profile (point 1 1))/b^order := by field_simp <;> ring
  rw [div,abs_div,abs_of_pos pow_pos]
  apply (div_le_iff₀ pow_pos).2
  rw [mul_assoc,←Real.rpow_add bp, show -(order-3)+order=3 by ring]
  norm_num
  simpa only [b,mul_assoc,mul_left_comm,mul_comm] using h

theorem positive_harmonic : ∃ H : LatticeWalkGreen.Field, (∀ x, 0<H x) ∧ (∀ x,T H x=H x) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |H x-u x| ≤ D*V x) ∧
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  obtain ⟨D,hD,H,lim,harm,bd⟩ := approx_harmonic
  have nonneg (x) : 0 ≤ H x := ge_of_tendsto' (lim x)
    (fun n => iter_pos (fun y => (positive_inside (h:=(y.1:ℝ)+1) (j:=(y.2:ℝ)+1) (by positivity) (by positivity)).le) n x)
  have normal := diagonal_limit hD bd
  refine ⟨H,?_,harm,⟨D,hD,bd⟩,normal⟩
  intro x
  by_contra! h
  obtain ⟨i,j⟩ := x
  have h0 := zero_at_origin nonneg harm (le_antisymm h (nonneg _))
  have same : (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) = fun _ => 0 := by
    funext n; rw [zero_diagonal nonneg harm h0 n,zero_div]
  rw [same] at normal
  have eq := tendsto_nhds_unique normal (tendsto_const_nhds (x:=(0:ℝ)))
  exact (positive_inside (h:=1) (j:=1) (by norm_num) (by norm_num)).ne' eq
end LatticeDiscreteProfile

end

section
namespace LatticeDualBarrier
open LatticeWalkGreen

noncomputable def R (f : LatticeWalkGreen.Field) (x : Site) : ℝ :=
  (if x.1=0 then 0 else f (x.1-1,x.2))/4 +
  (if 2≤x.2 then f (x.1+1,x.2-2) else 0)/4 + f (x.1,x.2+1)/2

def B (a b s : ℝ) := barrier a b + a^2*(1-s)
noncomputable def Vdual (x : Site) := B ((x.1:ℝ)+1) ((x.2:ℝ)+2) ((1/2:ℝ)^(x.2+2))
noncomputable def Wdual (x : Site) := (x.1:ℝ)+1+((x.2:ℝ)+2)/2-1+
    (1/2:ℝ)^(x.2+2)*(((x.1:ℝ)+1)^2/2+3*((x.1:ℝ)+1)/2+5/4)

theorem unrestricted (a b s : ℝ) :
    B a b s - (B (a-1) b s/4+B (a+1) (b-2) (4*s)/4+B a (b+1) (s/2)/2) =
      a+b/2-1+s*(a^2/2+3*a/2+5/4) := by unfold B barrier; ring

theorem B_nonneg {a b s : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : s≤1) : 0≤B a b s := by
  unfold B barrier
  positivity [sub_nonneg.mpr hs]

theorem loss (x : Site) : Wdual x+R Vdual x ≤ Vdual x := by
  rcases x with ⟨i,j⟩
  let a := (i:ℝ)+1
  let b := (j:ℝ)+2
  let s := (1/2:ℝ)^(j+2)
  have a0 : 0 ≤ a+1 := by dsimp [a]; positivity
  have u := unrestricted a b s
  have west : (if i=0 then 0 else Vdual (i-1,j)) ≤ B (a-1) b s := by
    cases i with
    | zero => simp [a,B,barrier]
    | succ i => simp [Vdual,a,b,s]
  have down : (if 2≤j then Vdual (i+1,j-2) else 0) ≤ B (a+1) (b-2) (4*s) := by
    cases j with
    | zero => simp [b,s]; apply B_nonneg <;> first | exact a0 | norm_num
    | succ j =>
      cases j with
      | zero => norm_num [b,s]; apply B_nonneg <;> first | exact a0 | norm_num
      | succ j =>
        simp [Vdual,a,b,s,pow_succ]
        apply le_of_eq
        congr 1 <;> ring
  have north : Vdual (i,j+1)=B a (b+1) (s/2) := by
    unfold Vdual; dsimp [a,b,s]; push_cast
    rw [show j+1+2=j+2+1 by omega,pow_succ]
    congr 1 <;> ring
  change _ + ((if i=0 then 0 else Vdual (i-1,j))/4+
    (if 2≤j then Vdual (i+1,j-2) else 0)/4+Vdual (i,j+1)/2)≤B a b s
  change (a+b/2-1+s*(a^2/2+3*a/2+5/4)) + _ ≤ _
  rw [north]
  linarith only [u,west,down]
end LatticeDualBarrier

namespace LatticeDualCoordinates
open LatticeHarmonicProfile LatticeDiscreteProfile

noncomputable def parityTerm (j : ℕ) : ℝ := (-1/2:ℝ)^j
noncomputable def ordinate (j : ℕ) : ℝ := j+4/3+parityTerm j/6
noncomputable def reverseSouth (j : ℕ) := if 2≤j then ordinate (j-2) else 0

theorem parity_abs (j : ℕ) : |parityTerm j| = (1/2:ℝ)^j := by unfold parityTerm; rw [abs_pow]; congr 1; norm_num
theorem parity_le (j : ℕ) : |parityTerm j| ≤ 1 := by rw [parity_abs]; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem ordinate_pos (j : ℕ) : (j:ℝ)+1 ≤ ordinate j := by
  have h := (abs_le.mp (parity_le j)).1
  unfold ordinate; linarith

theorem north_diff (j : ℕ) : ordinate (j+1)-ordinate j=1-parityTerm j/4 := by
  unfold ordinate parityTerm; rw [pow_succ]; push_cast; ring

theorem south_diff (j : ℕ) : reverseSouth j-ordinate j= -2+parityTerm j/2 := by
  cases j with
  | zero => norm_num [reverseSouth,ordinate,parityTerm]
  | succ j =>
    cases j with
    | zero => norm_num [reverseSouth,ordinate,parityTerm]
    | succ j => simp [reverseSouth,ordinate,parityTerm,pow_succ]; ring

noncomputable def revDown (s : ℝ) : ℂ := -down+s/4
noncomputable def revLeft (s : ℝ) : ℂ := -leftStep-s/8
noncomputable def second (s : ℝ) : ℂ := (s:ℂ)*((leftStep-down)/8+3*s/128)

private theorem ideal : up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem corrected_moments (s : ℝ) :
    (-up)/4+revDown s/4+revLeft s/2=0 ∧
    (-up)^2/4+(revDown s)^2/4+(revLeft s)^2/2=second s := by
  unfold revDown revLeft second
  constructor
  · linear_combination (-1/4:ℂ)*ideal.1
  · linear_combination (1/4:ℂ)*ideal.2

theorem second_bound (j : ℕ) :
    ‖second (parityTerm j)‖ ≤ (1/2:ℝ)^j*(‖leftStep-down‖/8+3/128) := by
  unfold second
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,parity_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  linarith only [parity_le j]
end LatticeDualCoordinates

namespace LatticeDualGreen
open Filter Finset LatticeWalkGreen LatticeDualBarrier
open scoped Topology
abbrev F := LatticeWalkGreen.Field

theorem green_limit {ι : Type*} (Q : Module.End ℝ (ι → ℝ)) (mono : Monotone Q)
    (cont : ∀ (f : ℕ → ι → ℝ) (v : ι → ℝ), (∀ x,Tendsto (fun n => f n x) atTop (𝓝 (v x))) →
      ∀ x,Tendsto (fun n => Q (f n) x) atTop (𝓝 (Q v x)))
    (V W u : ι → ℝ) (hV : 0 ≤ V) (hW : 0 ≤ W) (loss : W+Q V ≤ V)
    {D : ℝ} (hD : 0 ≤ D) (drift : ∀ x, |Q u x-u x| ≤ D*W x) :
    ∃ H : ι → ℝ, (∀ x,Tendsto (fun n : ℕ => (Q^n) u x) atTop (𝓝 (H x))) ∧
      Q H=H ∧ (∀ x, |H x-u x| ≤ D*V x) := by
  have powmono (n : ℕ) : Monotone ((Q^n) : Module.End ℝ (ι → ℝ)) := by
    induction n with
    | zero => intro f g h; simpa using h
    | succ n ih => rw [pow_succ']; exact mono.comp ih
  have positive (n : ℕ) {f : ι → ℝ} (hf : 0 ≤ f) : 0 ≤ (Q^n) f := by
    simpa using (powmono n hf)
  have finite (n x) : (∑ k ∈ range n, (Q^k) W x) + (Q^n) V x ≤ V x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := powmono n loss x
      rw [map_add,Pi.add_apply] at step
      rw [sum_range_succ,pow_succ]
      change _ + (Q^n) (Q V) x ≤ _
      linarith
  have green (x) : Summable (fun n : ℕ => (Q^n) W x) ∧ (∑' n : ℕ,(Q^n) W x) ≤ V x := by
    have up (n) : ∑ k ∈ range n,(Q^k) W x ≤ V x := (le_add_of_nonneg_right (show 0 ≤ (Q^n) V x from positive n hV x)).trans (finite n x)
    have sum := summable_of_sum_range_le (fun n => positive n hW x) up
    exact ⟨sum,le_of_tendsto' sum.hasSum.tendsto_sum_nat up⟩
  let d := Q u-u
  have bounds (n : ℕ) (x : ι) : ‖(Q^n) d x‖ ≤ D*((Q^n) W x) := by
    have hi := powmono n (a:=d) (b:=D • W) (fun y => (abs_le.mp (drift y)).2) x
    have lo := powmono n (a:=(-D) • W) (b:=d) (fun y => by
      change -D*W y ≤ Q u y-u y
      linarith only [(abs_le.mp (drift y)).1]) x
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hi lo
    exact abs_le.mpr ⟨by linarith,hi⟩
  have sm (x) := ((green x).1.mul_left D).of_norm_bounded (fun n => bounds n x)
  have telesc (n : ℕ) (x) : (Q^n) u x = u x+∑ k ∈ range n,(Q^k) d x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : (Q^n) d x=(Q^n) (Q u) x-(Q^n) u x := by simp [d]
      rw [pow_succ,sum_range_succ]
      change (Q^n) (Q u) x = _
      linarith
  let H := fun x => u x+∑' n : ℕ,(Q^n) d x
  have lim (x) : Tendsto (fun n : ℕ => (Q^n) u x) atTop (𝓝 (H x)) := by
    simp_rw [telesc]; exact tendsto_const_nhds.add (sm x).hasSum.tendsto_sum_nat
  refine ⟨H,lim,?_,?_⟩
  · funext x
    apply tendsto_nhds_unique (cont (fun n => (Q^n) u) H lim x)
    simpa only [Function.comp_def,pow_succ',Module.End.mul_apply] using (lim x).comp (tendsto_add_atTop_nat 1)
  · intro x
    dsimp only [H]; rw [add_sub_cancel_left]
    have S := (green x).1.mul_left D
    have N : Summable (fun n : ℕ => ‖(Q^n) d x‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bounds n x) S
    calc
      _ ≤ _ := (norm_tsum_le_tsum_norm N).trans (N.tsum_le_tsum (fun n => bounds n x) S)
      _ = D*∑' n : ℕ,(Q^n) W x := ((green x).1.hasSum.mul_left D).tsum_eq
      _ ≤ _ := mul_le_mul_of_nonneg_left (green x).2 hD

noncomputable def op : Module.End ℝ F where
  toFun := R
  map_add' _ _ := by funext x; dsimp [R]; split_ifs <;> ring
  map_smul' _ _ := by funext x; dsimp [R]; split_ifs <;> ring

theorem monotone_op : Monotone op := by
  intro f g h x
  change R f x ≤ R g x
  unfold R; split_ifs <;> gcongr <;> apply h

theorem continual (f : ℕ → F) (v : F) (lim : ∀ x,Tendsto (fun n => f n x) atTop (𝓝 (v x))) (x) :
    Tendsto (fun n => op (f n) x) atTop (𝓝 (op v x)) := by
  dsimp [op,R]; split_ifs <;> apply_rules [Filter.Tendsto.add,Filter.Tendsto.div_const,lim,tendsto_const_nhds]

theorem barrier_nn (x : Site) : 0 ≤ Vdual x := B_nonneg (by positivity) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
theorem cost_one (x : Site) : 1 ≤ Wdual x := by
  unfold Wdual
  have a : 0 ≤ (x.1:ℝ) := Nat.cast_nonneg _
  have b : 0 ≤ (x.2:ℝ) := Nat.cast_nonneg _
  have v : 0 ≤ (1/2:ℝ)^(x.2+2)*(((x.1:ℝ)+1)^2/2+3*((x.1:ℝ)+1)/2+5/4) := by positivity
  linarith
end LatticeDualGreen

namespace LatticeDualGeometry
open Real Complex LatticeDualBarrier LatticeDualCoordinates LatticeWalkGreen LatticeHarmonicProfile LatticeDiscreteProfile
noncomputable def z (x : Site) := point (x.1+1) (ordinate x.2)
noncomputable def u (x : Site) := profile (z x)

theorem steps (x : Site) :
    R u x=profile (z x-up)/4+profile (z x+revDown (parityTerm x.2))/4+
      profile (z x+revLeft (parityTerm x.2))/2 := by
  rcases x with ⟨i,j⟩
  have west : z (i,j)-up=point (i:ℝ) (ordinate j) := by
    apply Complex.ext <;> simp [z,up,point] <;> ring
  have south : z (i,j)+revDown (parityTerm j)=point ((i:ℝ)+2) (reverseSouth j) := by
    have e := south_diff j
    apply Complex.ext <;> simp [z,revDown,down,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> linarith
  have north : z (i,j)+revLeft (parityTerm j)=point ((i:ℝ)+1) (ordinate (j+1)) := by
    have e := north_diff j
    apply Complex.ext <;> simp [z,revLeft,leftStep,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> linarith
  dsimp only [R,Prod.fst,Prod.snd]
  rw [west,south,north]
  have posj : 0 ≤ ordinate j := by linarith [ordinate_pos j,Nat.cast_nonneg (α:=ℝ) j]
  have hw : (if i=0 then 0 else u (i-1,j))=profile (point (i:ℝ) (ordinate j)) := by
    cases i with
    | zero => simp [(wall_values posj).2]
    | succ i => simp [u,z]
  have hs : (if 2 ≤ j then u (i+1,j-2) else 0)=profile (point ((i:ℝ)+2) (reverseSouth j)) := by
    by_cases h : 2 ≤ j
    · norm_num [u,z,reverseSouth,h,Nat.cast_add,add_assoc]
    · simp [reverseSouth,h,(wall_values (t:=(i:ℝ)+2) (by positivity)).1]
  rw [hw,hs]
  rfl

theorem ordinate_upper (j : ℕ) : ordinate j ≤ (j:ℝ)+2 := by
  have h := (abs_le.mp (parity_le j)).2
  unfold ordinate; linarith

theorem geom (x : Site) : 1 ≤ ‖z x‖ ∧ ‖z x‖ ≤ 2*(z x).re ∧
    ‖z x‖ ≤ 4*Wdual x ∧ (1/2:ℝ)^x.2*‖z x‖^2 ≤ 24*Wdual x := by
  let a := (x.1:ℝ)+1
  let b := (x.2:ℝ)+2
  let q := (1/2:ℝ)^x.2
  have a1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have b2 : 2 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have q0 : 0 ≤ q := by positivity
  have y0 : 1 ≤ ordinate x.2 := by linarith [ordinate_pos x.2,Nat.cast_nonneg (α:=ℝ) x.2]
  have margin := point_margin (h:=a) (j:=ordinate x.2) (by linarith) (by linarith)
  have leRe := Complex.re_le_norm (z x)
  change (a+ordinate x.2)/2 ≤ ‖z x‖ at leRe
  refine ⟨by linarith,margin,?_⟩
  change ‖z x‖ ≤ 2*((a+ordinate x.2)/2) at margin
  have sum : ‖z x‖ ≤ a+b := by linarith only [margin,ordinate_upper x.2,show b=(x.2:ℝ)+2 by rfl]
  have cost_eq : Wdual x=a+b/2-1+q/4*(a^2/2+3*a/2+5/4) := by
    unfold Wdual; dsimp [a,b,q]; rw [pow_add]; ring
  have extra : 0 ≤ q/4*(a^2/2+3*a/2+5/4) := by positivity
  have small (n : ℕ) : (1/2:ℝ)^n*((n:ℝ)+2) ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]; push_cast
      have h := pow_le_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (n:=n)
      linarith
  have qb : q*b ≤ 2 := small _
  have sqs : ‖z x‖^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_le_sq₀ (norm_nonneg _) (by linarith) |>.2 sum,sq_nonneg (a-b)]
  have qbb := mul_le_mul_of_nonneg_right qb (by linarith : 0≤b)
  have qaa : q*a^2 ≤ 8*Wdual x := by
    rw [cost_eq]; nlinarith [mul_nonneg q0 (by linarith : 0≤a)]
  constructor
  · rw [cost_eq]; linarith
  · nlinarith only [mul_le_mul_of_nonneg_left sqs q0,qbb,qaa,
      show b≤2*Wdual x by rw [cost_eq]; linarith]
end LatticeDualGeometry

namespace LatticeDualDrift
open Real Complex LatticeWalkGreen LatticeDualCoordinates LatticeDualBarrier LatticeDualGreen
open LatticeHarmonicProfile LatticeDiscreteProfile

private noncomputable def M := ‖up‖+‖down‖+‖leftStep‖+2
private theorem bounded_jumps (j : ℕ) :
    ‖-up‖ ≤ M ∧ ‖revDown (parityTerm j)‖ ≤ M ∧ ‖revLeft (parityTerm j)‖ ≤ M := by
  have a := norm_nonneg up
  have b := norm_nonneg down
  have c := norm_nonneg leftStep
  have h := parity_le j
  unfold M revDown revLeft
  refine ⟨by rw [norm_neg]; linarith, (norm_add_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩
  all_goals simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]; linarith

private noncomputable def E := 4*smallConstant*M^3+largeConstant*M^order
private noncomputable def J := ‖leftStep-down‖/8+3/128
private noncomputable def C2 := 12*|falling order 2| * J
private noncomputable def remn (x : Site) (v : ℂ) := profile (LatticeDualGeometry.z x+v)-(quadratic (LatticeDualGeometry.z x) v).im

private theorem remainder_bd (x : Site) (v : ℂ) (hv : ‖v‖≤M) : |remn x v| ≤ E * Wdual x := by
  obtain ⟨hr,margin,wr,_⟩ := LatticeDualGeometry.geom x
  have wc := cost_one x
  have nonSM : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have nonLG : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have w0 : 0 ≤ Wdual x := by linarith
  have r1 : ‖LatticeDualGeometry.z x‖^(order-3) ≤ 4*Wdual x := by
    apply le_trans _ wr
    calc
      _ ≤ ‖LatticeDualGeometry.z x‖^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith [order_bounds.2])
      _ = _ := Real.rpow_one _
  have h := (Complex.abs_im_le_norm ((LatticeDualGeometry.z x+v)^(order:ℂ)-quadratic (LatticeDualGeometry.z x) v)).trans
    (all_jumps (LatticeDualGeometry.z x) v margin (by linarith))
  change |remn x v| ≤ _ at h
  calc
    _ ≤ _ := h
    _ ≤ smallConstant*(4*Wdual x)*M^3+largeConstant*M^order*Wdual x := by
      apply add_le_add
      · gcongr
      · calc
          _ ≤ largeConstant*M^order := by gcongr; exact order_pos.le
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg nonLG (Real.rpow_nonneg ((norm_nonneg v).trans hv) _)) wc
    _ = _ := by unfold E; ring

private theorem quadratic_avg (w : ℂ) (s : ℝ) :
    quadratic w (-up)/4+quadratic w (revDown s)/4+quadratic w (revLeft s)/2 =
      w^(order:ℂ)+jet 2 w/2*second s := by
  unfold quadratic; rw [show jet 0 w=w^(order:ℂ) by simp [jet,falling]]
  linear_combination (jet 1 w)*(corrected_moments s).1+(jet 2 w/2)*(corrected_moments s).2

private theorem curvature_bd (x : Site) : |(jet 2 (LatticeDualGeometry.z x)/2*second (parityTerm x.2)).im| ≤ C2*Wdual x := by
  obtain ⟨hr,_,_,bound⟩ := LatticeDualGeometry.geom x
  have size : ‖jet 2 (LatticeDualGeometry.z x)‖=|falling order 2| * ‖LatticeDualGeometry.z x‖^(order-(2:ℝ)) := by
    have e (k : ℕ) (z : ℂ) : ‖jet k z‖=|falling order k| * ‖z‖^(order-k) := by
      simp only [jet,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs]
    simpa using e 2 (LatticeDualGeometry.z x)
  have rn : ‖LatticeDualGeometry.z x‖^(order-(2:ℝ)) ≤ ‖LatticeDualGeometry.z x‖^2 := by
    calc
      _ ≤ ‖LatticeDualGeometry.z x‖^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith [order_bounds.2])
      _ = _ := by norm_num
  have s := second_bound x.2
  change ‖second (parityTerm x.2)‖ ≤ (1/2:ℝ)^x.2*J at s
  have j0 : 0 ≤ J := by unfold J; positivity
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul,norm_div,size,Complex.norm_ofNat]
  calc
    _ ≤ (|falling order 2| * ‖LatticeDualGeometry.z x‖^2/2)*((1/2:ℝ)^x.2*J) := by gcongr
    _ = (|falling order 2| * J/2)*((1/2:ℝ)^x.2*‖LatticeDualGeometry.z x‖^2) := by ring
    _ ≤ (|falling order 2| * J/2)*(24*Wdual x) := by gcongr
    _ = _ := by unfold C2; ring

theorem drift_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |R LatticeDualGeometry.u x-LatticeDualGeometry.u x| ≤ D*Wdual x := by
  refine ⟨E+C2,?_,?_⟩
  · unfold E C2 J M smallConstant largeConstant; positivity
  intro x
  let s := parityTerm x.2
  have q := congrArg Complex.im (quadratic_avg (LatticeDualGeometry.z x) s)
  simp only [Complex.add_im,Complex.div_ofNat_im] at q
  let e1 := remn x (-up)
  let e2 := remn x (revDown s)
  let e3 := remn x (revLeft s)
  let cur := (jet 2 (LatticeDualGeometry.z x)/2*second s).im
  have eq : R LatticeDualGeometry.u x-LatticeDualGeometry.u x=e1/4+e2/4+e3/2+cur := by
    rw [LatticeDualGeometry.steps,sub_eq_add_neg (LatticeDualGeometry.z x) up]
    dsimp only [e1,e2,e3,cur,s,remn,LatticeDualGeometry.u,profile] at *
    linarith only [q]
  obtain ⟨b1,b2,b3⟩ := bounded_jumps x.2
  have h1 : |e1| ≤ _ := remainder_bd x _ b1
  have h2 : |e2| ≤ _ := remainder_bd x _ b2
  have h3 : |e3| ≤ _ := remainder_bd x _ b3
  have h4 : |cur| ≤ _ := curvature_bd x
  rw [eq]; apply abs_le.mpr
  have l1 := abs_le.mp h1; have l2 := abs_le.mp h2
  have l3 := abs_le.mp h3; have l4 := abs_le.mp h4
  constructor <;> linarith only [l1.1,l1.2,l2.1,l2.2,l3.1,l3.2,l4.1,l4.2]
end LatticeDualDrift

namespace LatticeDualPositive
open Real Complex Filter LatticeDualCoordinates LatticeDualBarrier LatticeDualGreen LatticeHarmonicProfile LatticeWalkGreen
open scoped Topology

private theorem diagonal_u : Tendsto (fun n : ℕ => LatticeDualGeometry.u (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  let b (n : ℕ) : ℝ := n+1
  have hp (n) : 0<b n := by dsimp [b]; positivity
  have htop : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have inv := tendsto_inv_atTop_zero.comp htop
  have upper : Tendsto (fun n => 1+(b n)⁻¹) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add inv
  have ratio : Tendsto (fun n => ordinate n / b n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    · intro n; exact (one_le_div (hp n)).2 (ordinate_pos n)
    · intro n; apply (div_le_iff₀ (hp n)).2
      rw [add_mul,one_mul,inv_mul_cancel₀ (hp n).ne']; dsimp [b]; linarith [LatticeDualGeometry.ordinate_upper n]
  have pc : Continuous (fun t : ℝ => point 1 t) := by
    have eq (t : ℝ) : point 1 t = (((1+t)/2:ℝ):ℂ)+((Real.sqrt 2/2:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [point]
    simp_rw [eq]
    fun_prop
  have cc : ContinuousAt profile (point 1 1) := by
    exact (harmonic_extension (z:=point 1 1) (by norm_num [point])).1.continuousAt
  have limit := cc.tendsto.comp ((pc.continuousAt.tendsto).comp ratio)
  apply limit.congr
  intro n
  have eq : LatticeDualGeometry.z (n,n) = ((b n:ℝ):ℂ)*point 1 (ordinate n/b n) := by
    apply Complex.ext <;> simp [LatticeDualGeometry.z,point,Complex.mul_re,Complex.mul_im]
    all_goals change _ = _; dsimp [b]; field_simp <;> ring
  change _ = profile (LatticeDualGeometry.z (n,n))/(b n)^order
  rw [eq,homogeneity _ (hp n),mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hp n) _).ne']
  rfl

private theorem V_diag (n : ℕ) : Vdual (n,n) ≤ 40*((n:ℝ)+1)^3 := by
  let a := (n:ℝ)+1
  have ap : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 ≤ (1/2:ℝ)^(n+2) := by positivity
  change a*((n:ℝ)+2)*(7*a+4*((n:ℝ)+2)) + a^2*(1-(1/2:ℝ)^(n+2)) ≤ 40*a^3
  have b : (n:ℝ)+2 ≤ 2*a := by dsimp [a]; linarith
  have v : a*((n:ℝ)+2)*(7*a+4*((n:ℝ)+2)) ≤ a*(2*a)*(7*a+4*(2*a)) := by gcongr
  have w : a^2*(1-(1/2:ℝ)^(n+2)) ≤ a^2 := by nlinarith [mul_nonneg (sq_nonneg a) hp]
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ap)]

private theorem diag {H : F} {D : ℝ} (hD : 0 ≤ D) (bd : ∀ x, |H x-LatticeDualGeometry.u x| ≤ D*Vdual x) :
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have decay := (tendsto_rpow_neg_atTop (by linarith [order_bounds.1] : 0<order-3)).comp htop
  have ub : Tendsto (fun n : ℕ => (D*40)*((n:ℝ)+1)^(-(order-3))) atTop (𝓝 0) := by
    simpa using decay.const_mul (D*40)
  apply diagonal_u.congr_dist
  apply squeeze_zero (fun n => dist_nonneg) _ ub
  intro n
  let a := (n:ℝ)+1
  have hp : 0<a := by dsimp [a]; positivity
  rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp order)).2
  change _ ≤ (D*40)*a^(-(order-3))*a^order
  rw [mul_assoc,←Real.rpow_add hp,show -(order-3)+order=3 by ring]
  norm_num
  have h := (bd (n,n)).trans (mul_le_mul_of_nonneg_left (V_diag n) hD)
  first | simpa [a,mul_assoc,mul_left_comm,mul_comm] using h |
    simpa [abs_sub_comm,a,mul_assoc,mul_left_comm,mul_comm] using h

private theorem propagate {H : F} (nn : ∀ x,0 ≤ H x) (harm : ∀ x,R H x=H x) {i j : ℕ} (h : H (i,j)=0) :
    (0 < i → H (i-1,j)=0) ∧ (2 ≤ j → H (i+1,j-2)=0) ∧ H (i,j+1)=0 := by
  have e := (harm (i,j)).trans h
  dsimp [R] at e
  split_ifs at e <;> refine ⟨?_,?_,?_⟩
  all_goals try intro h'
  all_goals first | omega | linarith [nn (i-1,j),nn (i+1,j-2),nn (i,j+1)]

private theorem reach_diag {H : F} (nn : ∀ x,0 ≤ H x) (harm : ∀ x,R H x=H x) {i j : ℕ} (h : H (i,j)=0) :
    ∀ n, j ≤ n → H (n,n)=0 := by
  have west : H (0,j)=0 := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih ((propagate nn harm h).1 (by omega))
  have north (k) : H (0,j+k)=0 := by
    induction k with
    | zero => simpa using west
    | succ k ih => exact (propagate nn harm ih).2.2
  have south (k a b : ℕ) (hz : H (a,b+2*k)=0) : H (a+k,b)=0 := by
    induction k generalizing a with
    | zero => simpa using hz
    | succ k ih =>
      have s := (propagate nn harm hz).2.1 (by omega)
      have v := ih (a+1) (by simpa [show b+2*(k+1)-2=b+2*k by omega] using s)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v
  intro n hn
  have start := north (3*n-j)
  rw [show j+(3*n-j)=n+2*n by omega] at start
  simpa using south n 0 n start

theorem positive_reverse : ∃ H : F, (∀ x,0<H x) ∧ (∀ x,R H x=H x) ∧
    (∃ D : ℝ,0 ≤ D ∧ ∀ x,|H x-LatticeDualGeometry.u x| ≤ D*Vdual x) ∧
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  obtain ⟨D,hD,bd⟩ := LatticeDualDrift.drift_bound
  obtain ⟨H,lim,harm,est⟩ := green_limit op monotone_op continual Vdual Wdual LatticeDualGeometry.u barrier_nn
    (fun x => (cost_one x).trans' zero_le_one) loss hD bd
  have hp (n : ℕ) : 0 ≤ (op^n) LatticeDualGeometry.u := by
    induction n with
    | zero =>
      intro x
      apply (positive_inside _ _).le
      · positivity
      · linarith [ordinate_pos x.2,Nat.cast_nonneg (α:=ℝ) x.2]
    | succ n ih =>
      rw [pow_succ']
      intro x
      have h := monotone_op ih x
      rw [map_zero] at h
      exact h
  have nn (x) : 0 ≤ H x := ge_of_tendsto' (lim x) (fun n => hp n x)
  have har (x) : R H x=H x := congrFun harm x
  have d := diag hD est
  refine ⟨H,?_,har,⟨D,hD,est⟩,d⟩
  intro x; by_contra! hi
  rcases x with ⟨i,j⟩
  have zero := reach_diag nn har (le_antisymm hi (nn _))
  have same : (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop j] with n hn; rw [zero n hn,zero_div]
  have eq := tendsto_nhds_unique (d.congr' same) (tendsto_const_nhds (x:=(0:ℝ)))
  exact (positive_inside (h:=1) (j:=1) (by norm_num) (by norm_num)).ne' eq
end LatticeDualPositive

end

section

namespace LatticeTiltBarrier
open Real Complex
open LatticeDiscreteProfile (up down leftStep)
open LatticeHarmonicProfile (point point_margin)
open LatticeWalkGreen (barrier)

abbrev Site := ℤ × ℤ
def good (x : Site) : Prop := 0≤x.1 ∧ 0≤x.2
instance (x : Site) : Decidable (good x) := by unfold good; infer_instance
def sign (rev : Bool) : ℤ := if rev then -1 else 1
noncomputable def free (rev : Bool) (f : Site → ℝ) (x : Site) : ℝ :=
  let d := sign rev
  f (x.1+d,x.2)/4+f (x.1-d,x.2+2*d)/4+f (x.1,x.2-d)/2
noncomputable def Q (rev : Bool) (f : Site → ℝ) (x : Site) : ℝ := if good x then free rev f x else 0

end LatticeTiltBarrier

namespace LatticeStripStop
open LatticeTiltBarrier
abbrev Field := Site → ℝ

theorem free_mono (rev : Bool) {f g : Field} (h : ∀ x,f x≤g x) (x) : free rev f x≤free rev g x := by
  dsimp only [free]; gcongr <;> apply h

theorem free_add (rev : Bool) (f g : Field) (x) : free rev (fun y => f y+g y) x=free rev f x+free rev g x := by
  unfold free; ring

theorem free_scale (rev : Bool) (a : ℝ) (f : Field) (x) : free rev (fun y => a*f y) x=a*free rev f x := by
  unfold free; ring

noncomputable def power (A : Site → Prop) [DecidablePred A] (rev : Bool) (f : Field) : ℕ → Field
  | 0 => f
  | n+1 => fun x => if A x then free rev (power A rev f n) x else 0

noncomputable def live (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) :=
  power A rev (fun x => if A x then 1 else 0) n

theorem live_step (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) (x) :
    live A rev (n+1) x=if A x then free rev (live A rev n) x else 0 := rfl

theorem bounds (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) (x) : 0≤live A rev n x ∧ live A rev n x≤1 := by
  induction n generalizing x with
  | zero => change _ ≤ (if A x then 1 else 0:ℝ) ∧ _; by_cases h : A x <;> simp [live,power,h]
  | succ n ih =>
    rw [live_step]; split
    · have lo := free_mono rev (f:=fun _ => 0) (fun y => (ih y).1) x
      have hi := free_mono rev (g:=fun _ => 1) (fun y => (ih y).2) x
      exact ⟨by simpa [free] using lo,by norm_num [free] at hi ⊢; exact hi⟩
    · norm_num

end LatticeStripStop

namespace LatticeStripTail
open LatticeTiltBarrier LatticeStripStop

theorem power_mono (A : Site → Prop) [DecidablePred A] (rev : Bool) {f g : Field} (h : ∀ x,f x≤g x) (n : ℕ) (x) :
    power A rev f n x≤power A rev g n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => simp only [power]; split <;> first | apply free_mono rev ih | rfl

theorem power_scale (A : Site → Prop) [DecidablePred A] (rev : Bool) (c : ℝ) (f : Field) (n : ℕ) (x) :
    power A rev (fun y => c*f y) n x=c*power A rev f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [power,funext ih,free_scale]; split <;> simp

theorem composition (A : Site → Prop) [DecidablePred A] (rev : Bool) (m n : ℕ) (x) :
    power A rev (live A rev m) n x=live A rev (m+n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [power,Nat.add_succ,live_step,funext ih]

theorem live_off (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) {x} (h : ¬A x) :
    live A rev n x=0 := by cases n <;> simp [live,power,h]

end LatticeStripTail

end

section
namespace LatticeWallGrowth
open Real Complex LatticeHarmonicProfile
abbrev Site := LatticeWalkGreen.Site
def depth (x : Site) : ℝ := min ((x.1:ℝ)+1) ((x.2:ℝ)+2)
def size (x : Site) : ℝ := (x.1:ℝ)+x.2+4

end LatticeWallGrowth

namespace LatticeHarmonicLift
open LatticeTiltBarrier
open LatticeHarmonicProfile (order order_pos order_bounds)
open LatticeStripStop (Field power)
noncomputable def lift (h : LatticeWalkGreen.Field) (x : Site) : ℝ :=
  if good x then h (x.1.toNat,x.2.toNat) else 0

end LatticeHarmonicLift

namespace LatticeGaussian
open LatticeTiltBarrier LatticeStripStop LatticeStripTail Real

theorem power_add (A : Site → Prop) [DecidablePred A] (r : Bool) (f g : Field) (n : ℕ) (x) :
    power A r (fun y => f y+g y) n x=power A r f n x+power A r g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [power,funext ih,free_add]; split <;> simp

end LatticeGaussian

end

section
namespace LatticeCanonicalHarmonics
open Real LatticeTiltBarrier LatticeHarmonicLift LatticeGaussian LatticeHarmonicProfile
abbrev Field := LatticeWalkGreen.Field
noncomputable def operator (r : Bool) (f : Field) := if r then LatticeDualBarrier.R f else LatticeWalkGreen.T f
noncomputable def mainTerm (r : Bool) := if r then LatticeDualGeometry.u else LatticeDiscreteProfile.u
noncomputable def errorWeight (r : Bool) := if r then LatticeDualBarrier.Vdual else LatticeWalkGreen.V

lemma step (r : Bool) (H : Field) (i j : ℕ) : Q r (lift H) (i,j) = operator r H (i,j) := by
  rcases j with _ | (_ | j)
  all_goals cases i <;> cases r
  all_goals simp (disch := omega) [operator,Q,free,lift,LatticeTiltBarrier.sign,good,LatticeWalkGreen.T,LatticeDualBarrier.R]
  all_goals try split_ifs <;> try omega
  all_goals congr 8 <;> omega

lemma lifted {r : Bool} {H : Field} (har : ∀ y, operator r H y=H y) (x : Site) : Q r (lift H) x=lift H x := by
  by_cases hx : good x
  · obtain ⟨i,j⟩ := x
    obtain ⟨hi,hj⟩ := hx
    lift i to ℕ using hi
    lift j to ℕ using hj
    rw [step,har]; simp [lift,good]
  · simp [Q,lift,hx]

def normalized (r : Bool) (H : Field) := (∀ y,operator r H y=H y) ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ y, |H y-mainTerm r y| ≤ D*errorWeight r y

end LatticeCanonicalHarmonics

end

section
namespace LatticeWedgeDistance
open Real LatticeHarmonicProfile
lemma angle {a b : ℝ} (ap : 0 < a) (bp : 0 < b) : 0 ≤ (point a b).arg ∧ (point a b).arg ≤ theta := by
  have re : 0 < (point a b).re := by change 0 < (a+b)/2; positivity
  have eq : (point a b).arg=arctan (sqrt 2*a/(a+b)) := by
    rw [←Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl re)) (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl re)),Complex.tan_arg]
    congr 1; change sqrt 2*a/2/((a+b)/2)=_; field_simp
  rw [eq]; refine ⟨Real.arctan_nonneg.mpr (by positivity),?_⟩
  apply Real.arctan_strictMono.monotone
  apply (div_le_iff₀ (add_pos ap bp)).2; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) bp.le]

lemma sine_lower {a b : ℝ} (ap : 0 < a) (bp : 0 < b) :
    min a b/4 ≤ ‖point a b‖*sin ((point a b).arg*order) := by
  let z := point a b
  let t := z.arg
  let r := ‖z‖
  have rp : 0 < r := lt_of_lt_of_le (show 0 < z.re by change 0 < (a+b)/2; positivity) (Complex.re_le_norm _)
  obtain ⟨t0,t1⟩ := angle ap bp
  change 0 ≤ t at t0; change t ≤ theta at t1
  have p1 : 1 ≤ order := by linarith [order_bounds.1]
  have st : r*sin t=sqrt 2*a/2 := Complex.norm_mul_sin_arg _
  have ct : r*cos t=(a+b)/2 := Complex.norm_mul_cos_arg _
  change min a b/4 ≤ r*sin (t*order)
  by_cases lo : t*order ≤ π/2
  · have l := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(π/2) ≤ t) lo
      (by nlinarith [mul_le_mul_of_nonneg_left p1 t0] : t≤t*order)
    nlinarith only [mul_le_mul_of_nonneg_left l rp.le,st,min_le_left a b,mul_le_mul_of_nonneg_right Real.one_lt_sqrt_two.le ap.le,ap]
  · have d : 0 ≤ theta-t := sub_nonneg.mpr t1
    have hi : (theta-t)*order ≤ π/2 := by nlinarith only [order_angle,not_le.mp lo]
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(π/2) ≤ theta-t) hi
      (by nlinarith [mul_le_mul_of_nonneg_left p1 d] : theta-t ≤ (theta-t)*order)
    rw [sub_mul,order_angle,Real.sin_pi_sub] at h
    have stheta : sin theta=cos theta*sqrt 2 := by rw [theta,Real.sin_arctan,Real.cos_arctan]; ring
    have ctpos : 1/2 ≤ cos theta := by
      rw [theta,Real.cos_arctan,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (1/2:ℝ)*2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (by norm_num)
        _ = _ := by norm_num
    have sc : 1/2 ≤ cos theta*sqrt 2 := by nlinarith [mul_le_mul_of_nonneg_left Real.one_lt_sqrt_two.le (show 0 ≤ cos theta by linarith)]
    have v : r*sin (theta-t)=cos theta*sqrt 2*b/2 := by
      rw [Real.sin_sub,stheta]; linear_combination (cos theta*sqrt 2)*ct - cos theta*st
    linarith only [mul_le_mul_of_nonneg_left h rp.le,v,mul_le_mul_of_nonneg_right sc bp.le,min_le_right a b]

theorem lower {a b : ℝ} (ap : 0<a) (bp : 0<b) :
    min a b/4*‖point a b‖^(order-1) ≤ profile (point a b) := by
  have rp := lt_of_lt_of_le (show 0 < (point a b).re by change 0 < (a+b)/2; positivity) (Complex.re_le_norm _)
  have h := mul_le_mul_of_nonneg_right (sine_lower ap bp) (Real.rpow_nonneg rp.le (order-1))
  rw [polar]
  calc
    _ ≤ _ := h
    _ = _ := by
      have e := Real.rpow_add_one (x:=‖point a b‖) (y:=order-1) rp.ne'
      rw [sub_add_cancel] at e
      rw [e]; ring
end LatticeWedgeDistance

end

section
namespace LatticeDyadicSurvival
open Real
theorem bound {S : ℕ → ℝ} {a B D : ℝ} (an : 0≤a) (four : (2:ℝ)^a ≤ 4)
    (bp : 0 ≤ B) (dp : 0 ≤ D) (init : S 1 ≤ D) (sn : ∀ n,0 ≤ S n) (anti : Antitone S)
    (step : ∀ n : ℕ, 0<n → S (n+n) ≤ B/(n:ℝ)^a+(1/16:ℝ)*S n) (n : ℕ) (np : 0<n) :
    (n:ℝ)^a*S n ≤ 4*(8*B+D) := by
  let K := 8*B+D
  have kp : 0 ≤ K := by dsimp [K]; positivity
  have dy (k : ℕ) : ((2^k:ℕ):ℝ)^a*S (2^k) ≤ K := by
    induction k with
    | zero => simpa [K] using (init.trans (show D ≤ 8*B+D by linarith))
    | succ k ih =>
      let m : ℕ := 2^k
      have mp : 0 < m := by dsimp [m]; positivity
      have den : 0 < (m:ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast mp) _
      have e : 2^(k+1)=m+m := by dsimp [m]; rw [pow_succ]; omega
      rw [e]
      have sc : ((m+m:ℕ):ℝ)^a=(2:ℝ)^a*(m:ℝ)^a := by push_cast; rw [←two_mul,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      rw [sc,mul_assoc]
      have w := mul_le_mul_of_nonneg_left (step m mp) den.le
      have z : (m:ℝ)^a*(B/(m:ℝ)^a+(1/16:ℝ)*S m)=B+((m:ℝ)^a*S m)/16 := by field_simp
      rw [z] at w
      have v : 0 ≤ (m:ℝ)^a*S (m+m) := mul_nonneg den.le (sn _)
      apply (mul_le_mul_of_nonneg_right four v).trans
      change (m:ℝ)^a*S m ≤ K at ih
      dsimp only [K] at ih ⊢; linarith
  let k := Nat.log 2 n
  let m : ℕ := 2^k
  have lo : m≤n := Nat.pow_log_le_self _ np.ne'
  have hi : n≤2*m := by
    have b := Nat.lt_pow_succ_log_self (b:=2) (by norm_num) n
    change n ≤ 2*2^k; rw [←pow_succ']; exact b.le
  have mpos : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have nh : (n:ℝ)^a ≤ (2:ℝ)^a*(m:ℝ)^a := by
    rw [←Real.mul_rpow (by norm_num) mpos]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ an; exact_mod_cast hi
  have h := mul_le_mul nh (anti lo) (sn _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg mpos _))
  apply h.trans; rw [mul_assoc]
  exact mul_le_mul four (dy k) (mul_nonneg (Real.rpow_nonneg mpos _) (sn _)) (by norm_num)
end LatticeDyadicSurvival

end

section
namespace LatticeWallCoercivity
open Real Filter LatticeHarmonicProfile LatticeWallGrowth LatticeCanonicalHarmonics
open scoped Topology
noncomputable def coefficient : ℝ := (1/4:ℝ)^(order-1)/8
lemma coeff_pos : 0 < coefficient := by dsimp [coefficient]; positivity
lemma geom (x : Site) : 1 ≤ depth x ∧ 1 ≤ size x := by
  have i := Nat.cast_nonneg (α:=ℝ) x.1; have j := Nat.cast_nonneg (α:=ℝ) x.2
  refine ⟨le_min (by linarith) (by linarith),?_⟩; unfold size; linarith

theorem main (rev : Bool) (x : Site) :
    coefficient*depth x*(size x)^(order-1) ≤ mainTerm rev x := by
  let a := (x.1:ℝ)+1
  let b := if rev then LatticeDualCoordinates.ordinate x.2 else (x.2:ℝ)+1
  have ap : 0 < a := by dsimp [a]; positivity
  have bl : (x.2:ℝ)+1 ≤ b := by cases rev <;> simp [b,LatticeDualCoordinates.ordinate_pos]
  have bp : 0 < b := by linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have ma : depth x ≤ a := min_le_left ..
  have mb : depth x ≤ (x.2:ℝ)+2 := min_le_right ..
  have dep : depth x/2 ≤ min a b := le_min (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) x.2])
  have sn : 0 ≤ size x := zero_le_one.trans (geom x).2
  have dn : 0 ≤ depth x := zero_le_one.trans (geom x).1
  have re := Complex.re_le_norm (point a b)
  change (a+b)/2 ≤ ‖point a b‖ at re
  have rad : (1/4:ℝ)*size x ≤ ‖point a b‖ := by
    dsimp only [size,a] at *; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have t := Real.rpow_le_rpow (mul_nonneg (by norm_num) sn) rad (show 0 ≤ order-1 by linarith [order_bounds.1])
  rw [Real.mul_rpow (by norm_num) sn] at t
  have u := mul_le_mul (show depth x/8 ≤ min a b/4 by linarith) t (by positivity) (by positivity)
  have eq : mainTerm rev x=profile (point a b) := by cases rev <;> rfl
  rw [eq]; unfold coefficient
  apply le_trans _ (LatticeWedgeDistance.lower ap bp)
  linarith only [u]

theorem remainder (rev : Bool) (x : Site) : errorWeight rev x ≤ 12*depth x*size x^2 := by
  let a := (x.1:ℝ)+1
  let b := (x.2:ℝ)+2
  let s := size x
  let d := depth x
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have aT : a ≤ s := by dsimp [a,s,size]; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have bT : b ≤ s := by dsimp [b,s,size]; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have d1 : 1 ≤ d := (geom x).1
  have sn : 0 ≤ s := ap.trans aT
  have ab : a*b ≤ d*s := by
    change a*b ≤ min a b * s
    rcases le_total a b with l|l
    · rw [min_eq_left l]; gcongr
    · rw [min_eq_right l,mul_comm a b]; gcongr
  have poly : LatticeWalkGreen.barrier a b ≤ 11*d*s^2 := by
    unfold LatticeWalkGreen.barrier
    calc
      _ ≤ (d*s)*(7*s+4*s) := by gcongr
      _ = _ := by ring
  have extra : a^2*(1-(1/2:ℝ)^(x.2+2)) ≤ d*s^2 := by
    calc
      _ ≤ a^2*1 := by gcongr; linarith [show 0 ≤ (1/2:ℝ)^(x.2+2) by positivity]
      _ ≤ d*s^2 := by rw [mul_comm d]; gcongr
  cases rev
  · have mono : LatticeWalkGreen.V x ≤ LatticeWalkGreen.barrier a b := by
      unfold LatticeWalkGreen.V LatticeWalkGreen.barrier; dsimp only [a,b]; gcongr <;> linarith
    change _ ≤ 12*d*s^2
    change LatticeWalkGreen.V x ≤ _
    linarith only [mono,poly,mul_nonneg (zero_le_one.trans d1) (sq_nonneg s)]
  · change LatticeWalkGreen.barrier a b+a^2*(1-(1/2:ℝ)^(x.2+2)) ≤ 12*d*s^2
    linarith only [poly,extra]

theorem far {r : Bool} {H : Field} (hm : normalized r H) :
    ∃ R : ℝ, ∀ x : Site, R ≤ size x → (coefficient/2)*depth x*(size x)^(order-1) ≤ H x := by
  obtain ⟨D,dp,bd⟩ := hm.2
  have lim := (tendsto_rpow_atTop (show 0<order-3 by linarith [order_bounds.1])).eventually_ge_atTop (24*D/coefficient)
  obtain ⟨R,hR⟩ := eventually_atTop.mp lim
  refine ⟨R,?_⟩; intro x hx
  have sp := lt_of_lt_of_le zero_lt_one (geom x).2
  have dn := zero_le_one.trans (geom x).1
  have h := (div_le_iff₀ coeff_pos).mp (hR (size x) hx)
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg dn (sq_nonneg (size x)))
  have p : (size x)^(order-1) = (size x)^(order-3)*(size x)^2 := by
    rw [show order-1=order-3+2 by ring,Real.rpow_add sp,Real.rpow_ofNat]
  have a := main r x
  have b := (abs_le.mp (bd x)).1
  have e := mul_le_mul_of_nonneg_left (remainder r x) dp
  rw [p] at a ⊢
  change 24*D ≤ (size x)^(order-3)*coefficient at h
  linarith only [a,b,e,h']
end LatticeWallCoercivity

end

section
namespace LatticeGlobalWallBound
open Real Finset LatticeHarmonicProfile LatticeCanonicalHarmonics LatticeWallGrowth
noncomputable def weight (x : Site) := depth x*(size x)^(order-1)
theorem global {r : Bool} {H : Field} (hp : ∀ x,0 < H x) (hm : normalized r H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Site, weight x ≤ C*H x := by
  obtain ⟨R,far⟩ := LatticeWallCoercivity.far hm
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let f (i j : ℕ) := weight (i,j)/H (i,j)
  have nn (i j : ℕ) : 0 ≤ f i j := by
    dsimp [f,weight]; exact div_nonneg (mul_nonneg (zero_le_one.trans (LatticeWallCoercivity.geom _).1)
      (Real.rpow_nonneg (zero_le_one.trans (LatticeWallCoercivity.geom _).2) _)) (hp _).le
  let A := ∑ i ∈ range (N+1),∑ j ∈ range (N+1),f i j
  let c := LatticeWallCoercivity.coefficient/2
  have cp : 0 < c := by dsimp [c]; positivity [LatticeWallCoercivity.coeff_pos]
  refine ⟨max c⁻¹ A,lt_of_lt_of_le (inv_pos.mpr cp) (le_max_left ..),?_⟩
  rintro ⟨i,j⟩
  by_cases h : R ≤ size (i,j)
  · have a := far (i,j) h
    change c*depth (i,j)*size (i,j)^(order-1) ≤ H (i,j) at a
    have b : weight (i,j) ≤ c⁻¹*H (i,j) := by
      rw [←div_eq_inv_mul]; apply (le_div_iff₀ cp).2
      dsimp only [weight]; linarith only [a]
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hp _).le)
  · have s : (i:ℝ)+j+4 < N := lt_of_lt_of_le (lt_of_not_ge h) hN
    have il : i ∈ range (N+1) := by
      have hreal : (i:ℝ)<N := by linarith [Nat.cast_nonneg j (α:=ℝ)]
      have hi : i<N := by exact_mod_cast hreal
      exact mem_range.mpr (by omega)
    have jl : j ∈ range (N+1) := by
      have hreal : (j:ℝ)<N := by linarith [Nat.cast_nonneg i (α:=ℝ)]
      have hj : j<N := by exact_mod_cast hreal
      exact mem_range.mpr (by omega)
    have a := single_le_sum (f:=f i) (fun k _ => nn i k) jl
    have b := single_le_sum (f:=fun u => ∑ v ∈ range (N+1),f u v) (fun u _ => sum_nonneg (fun v _ => nn u v)) il
    have v : weight (i,j)/H (i,j) ≤ max c⁻¹ A := (a.trans b).trans (le_max_right ..)
    exact (div_le_iff₀ (hp _)).mp v
end LatticeGlobalWallBound

end

section
namespace LatticeSingleWallSurvival
open Real LatticeTiltBarrier LatticeStripStop
open scoped Classical
def coord (snd : Bool) (x : Site) : ℝ := if snd then x.2 else x.1
noncomputable def poly (R a : ℝ) (t : ℕ) := 2*(a+2)*(R+2-a)+(t:ℝ)*((a+2)/(R+2))
noncomputable def potential (R : ℝ) (snd : Bool) (t : ℕ) (x : Site) :=
  if good x then if coord snd x < R then poly R (coord snd x) t else (t:ℝ)*((coord snd x+2)/(R+2)) else 0

lemma drift (R : ℝ) (snd rev : Bool) (t : ℕ) (x : Site) :
    free rev (fun y => poly R (coord snd y) t) x ≤ poly R (coord snd x) t - 1 := by
  cases snd <;> cases rev <;> simp [coord,free,LatticeTiltBarrier.sign,poly] <;> push_cast <;> ring_nf <;> linarith

theorem estimate {R : ℝ} (r : 0 < R) (snd rev : Bool) (n : ℕ) (x : Site) :
    (n:ℝ)*live good rev n x ≤ potential R snd n x := by
  have qpos (y : Site) (h : good y) : 0 ≤ coord snd y := by cases snd <;> simp [coord] <;> exact_mod_cast (by first | exact h.1 | exact h.2)
  have rr : 0 < R+2 := by linarith
  have pnn (a : ℝ) (t : ℕ) (lo : -2 ≤ a) (hi : a ≤ R+2) : 0 ≤ poly R a t := by
    have a' : 0 ≤ a+2 := by linarith
    have b : 0 ≤ R+2-a := by linarith
    unfold poly; positivity
  have nn (y : Site) (t : ℕ) : 0 ≤ potential R snd t y := by
    by_cases h : good y
    · by_cases a : coord snd y < R
      · simpa [potential,h,a] using pnn _ t (by linarith [qpos y h]) (by linarith)
      · simp only [potential,if_pos h,if_neg a]
        have q := qpos y h; positivity
    · simp [potential,h]
  induction n generalizing x with
  | zero => simpa using nn x 0
  | succ n ih =>
    by_cases g : good x
    · by_cases a : coord snd x < R
      · have q := qpos x g
        have localBound (z : Site) (lo : coord snd x-2 ≤ coord snd z) (hi : coord snd z ≤ coord snd x+2) :
            potential R snd n z ≤ poly R (coord snd z) n := by
          have lp : 0 ≤ coord snd z+2 := by linarith
          have top : 0 ≤ R+2-coord snd z := by linarith
          by_cases gz : good z
          · by_cases bz : coord snd z < R
            · simp [potential,gz,bz]
            · simp only [potential,if_pos gz,if_neg bz,poly]; linarith only [mul_nonneg lp top]
          · simp only [potential,if_neg gz]; exact pnn _ _ (by linarith) (by linarith)
        have f : free rev (potential R snd n) x ≤ free rev (fun y => poly R (coord snd y) n) x := by
          dsimp only [free]
          gcongr <;> apply localBound <;> cases snd <;> cases rev <;> simp [coord,LatticeTiltBarrier.sign] <;> push_cast <;> linarith
        have ind := free_mono rev (f:=fun z => (n:ℝ)*live good rev n z) (g:=potential R snd n) ih x
        rw [free_scale] at ind
        have h := (ind.trans f).trans (drift R snd rev n x)
        have cap := (bounds good rev (n+1) x).2
        rw [live_step,if_pos g] at cap ⊢
        simp only [potential,if_pos g,if_pos a,Nat.cast_succ]
        unfold poly at h ⊢
        have non : 0 ≤ (coord snd x+2)/(R+2) := by positivity
        push_cast
        linarith only [h,cap,non]
      · simp only [potential,if_pos g,if_neg a]
        have z : 1 ≤ (coord snd x+2)/(R+2) := (one_le_div rr).2 (by linarith only [le_of_not_gt a])
        exact mul_le_mul_of_nonneg_left ((bounds good rev (n+1) x).2.trans z) (by positivity)
    · simp [potential,live_step,g]

theorem boundary {n : ℕ} (hn : 0 < n) (snd rev : Bool) (x : Site) (gx : good x) :
    Real.sqrt n*live good rev n x ≤ 7*(coord snd x+2) := by
  let R := Real.sqrt n
  have r : 0 < R := by dsimp [R]; positivity
  have big : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have sq : R^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have q : 0 ≤ coord snd x := by cases snd <;> simp [coord] <;> exact_mod_cast (by first | exact gx.1 | exact gx.2)
  have c := estimate r snd rev n x
  change R*live good rev n x ≤ _
  by_cases h : coord snd x < R
  · simp only [potential,if_pos gx,if_pos h,poly] at c
    have eq : (n:ℝ)*((coord snd x+2)/(R+2))=((n:ℝ)/(R+2))*(coord snd x+2) := by ring
    have k : (n:ℝ)/(R+2) ≤ R := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [sq,r])
    rw [eq] at c
    apply le_of_mul_le_mul_left (a:=R) _ r
    rw [←sq] at c k
    nlinarith only [c,mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ coord snd x+2),mul_le_mul_of_nonneg_right big (by linarith : 0 ≤ coord snd x+2),sq_nonneg (coord snd x),q]
  · have le := mul_le_mul_of_nonneg_left (bounds good rev n x).2 r.le
    linarith
end LatticeSingleWallSurvival

end

section
namespace LatticeSurvivalContraction
open Real LatticeHarmonicProfile LatticeStripStop LatticeStripTail LatticeTiltBarrier LatticeHarmonicLift
open LatticeGlobalWallBound (weight)
open LatticeCanonicalHarmonics (normalized)
noncomputable def expo := order/2
noncomputable def legal (x : Site) : ℝ := if good x then 1 else 0

lemma depth_power (y : LatticeWalkGreen.Site) :
    (LatticeWallGrowth.depth y)^order ≤ weight y := by
  let d := LatticeWallGrowth.depth y
  let s := LatticeWallGrowth.size y
  have dn : 0 < d := zero_lt_one.trans_le (LatticeWallCoercivity.geom y).1
  have ds : d ≤ s := by
    apply (min_le_left ..).trans; dsimp [s,LatticeWallGrowth.size]; linarith [Nat.cast_nonneg y.2 (α:=ℝ)]
  change d^order ≤ d*s^(order-1)
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dn.le ds (show 0 ≤ order-1 by linarith [order_bounds.1])) dn.le
  rw [show d*d^(order-1)=d^order by rw [mul_comm,←Real.rpow_add_one dn.ne',sub_add_cancel]] at h
  exact h

lemma single (r : Bool) (n : ℕ) (np : 0<n) (i j : ℕ) :
    sqrt n*live good r n (i,j) ≤ 14*LatticeWallGrowth.depth (i,j) := by
  have g : good ((i:ℤ),(j:ℤ)) := by simp [good]
  have a := LatticeSingleWallSurvival.boundary np false r _ g
  have b := LatticeSingleWallSurvival.boundary np true r _ g
  simp only [LatticeSingleWallSurvival.coord,if_true,Bool.false_eq_true,if_false,Int.cast_natCast] at a b
  unfold LatticeWallGrowth.depth; dsimp only [Prod.fst,Prod.snd] at *
  rcases le_total ((i:ℝ)+1) ((j:ℝ)+2) with lo|hi
  · rw [min_eq_left lo]; linarith [Nat.cast_nonneg i (α:=ℝ)]
  · rw [min_eq_right hi]; linarith [Nat.cast_nonneg j (α:=ℝ)]

theorem one_block {r : Bool} {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x)
    {C : ℝ} (cp : 0 < C) (bd : ∀ x,weight x ≤ C*H x) (m : ℕ) (mp : 0 < m) (y : Site) :
    live good r m y ≤ (((256:ℝ)^order*C)/(m:ℝ)^expo)*lift H y+(1/16:ℝ)*legal y := by
  by_cases gy : good y
  · obtain ⟨i,j⟩ := y; obtain ⟨ii,jj⟩ := gy
    lift i to ℕ using ii; lift j to ℕ using jj
    simp only [lift,legal,good,Nat.cast_nonneg,Int.toNat_natCast,and_self,if_true,mul_one]
    let d := LatticeWallGrowth.depth (i,j)
    have dr : 0 ≤ d := zero_le_one.trans (LatticeWallCoercivity.geom _).1
    have ep := Real.rpow_pos_of_pos (by exact_mod_cast mp : 0 < (m:ℝ)) expo
    have sp : 0 < sqrt (m:ℝ) := by positivity
    have pos : 0 ≤ ((256:ℝ)^order*C/(m:ℝ)^expo)*H (i,j) := by positivity [hp (i,j)]
    by_cases near : 256*d ≤ sqrt m
    · have b := single r m mp i j
      change sqrt (m:ℝ)*live good r m (i,j) ≤ 14*d at b
      have l : live good r m (i,j) ≤ 1/16 := by
        apply le_of_mul_le_mul_left (a:=sqrt (m:ℝ)) _ sp; linarith
      linarith
    · have den : (sqrt (m:ℝ))^order=(m:ℝ)^expo := by rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _)]; unfold expo; congr 1; ring
      have b := Real.rpow_le_rpow sp.le (le_of_not_ge near) order_pos.le
      rw [den,Real.mul_rpow (by norm_num) dr] at b
      have b' := mul_le_mul_of_nonneg_left ((depth_power (i,j)).trans (bd _)) (by positivity : 0 ≤ (256:ℝ)^order)
      change _ ≤ (256:ℝ)^order*(C*H (i,j)) at b'
      have l : 1 ≤ ((256:ℝ)^order*C/(m:ℝ)^expo)*H (i,j) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ ep]; dsimp only [d] at b; linarith only [b,b']
      linarith only [l,(bounds good r m ((i:ℤ),(j:ℤ))).2]
  · simp [live_off good r m gy,lift,legal,gy]

lemma conserved {r : Bool} {H : LatticeWalkGreen.Field} (hm : normalized r H) (n : ℕ) :
    power good r (lift H) n=lift H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    simp only [power,ih]
    exact LatticeCanonicalHarmonics.lifted hm.1 y

theorem twice {r : Bool} {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : normalized r H)
    {C : ℝ} (cp : 0 < C) (bd : ∀ x,weight x ≤ C*H x) (n : ℕ) (np : 0<n) (x : Site) :
    live good r (n+n) x ≤ (((256:ℝ)^order*C)/(n:ℝ)^expo)*lift H x+(1/16:ℝ)*live good r n x := by
  have a := power_mono good r (one_block (r:=r) hp cp bd n np) n x
  rw [composition,LatticeGaussian.power_add,power_scale,power_scale,conserved hm] at a
  exact a
end LatticeSurvivalContraction

end

section
namespace LatticeCriticalSurvival
open Real LatticeHarmonicProfile LatticeStripStop LatticeStripTail LatticeTiltBarrier LatticeHarmonicLift LatticeSurvivalContraction
open LatticeGlobalWallBound (weight)
open LatticeCanonicalHarmonics (normalized)
lemma anti (r : Bool) (x : Site) : Antitone (fun n => live good r n x) := by
  apply antitone_nat_of_succ_le; intro n
  have h (y : Site) : live good r 1 y ≤ legal y := by
    by_cases gy : good y
    · simpa [legal,gy] using (bounds good r 1 y).2
    · simp [live_off good r 1 gy,legal,gy]
  have b := power_mono good r h n x
  rw [composition,Nat.one_add] at b
  exact b

lemma lift_nn {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (x : Site) : 0 ≤ lift H x := by
  by_cases g : good x <;> simp [lift,g,(hp _).le]

theorem uniform {r : Bool} {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : normalized r H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 0 < n → ∀ x : Site, (n:ℝ)^expo*live good r n x ≤ A*lift H x := by
  obtain ⟨C,cp,bd⟩ := LatticeGlobalWallBound.global hp hm
  let B := (256:ℝ)^order*C
  have bp : 0 < B := by dsimp [B]; positivity
  refine ⟨4*(8*B+C),by positivity,?_⟩; intro n np x
  have hx := lift_nn hp x
  have init : live good r 1 x ≤ C*lift H x := by
    by_cases gx : good x
    · obtain ⟨i,j⟩ := x; obtain ⟨ii,jj⟩ := gx
      lift i to ℕ using ii; lift j to ℕ using jj
      have b := Real.one_le_rpow (LatticeWallCoercivity.geom (i,j)).1 order_pos.le
      have h := (bounds good r 1 ((i:ℤ),(j:ℤ))).2.trans (b.trans ((depth_power (i,j)).trans (bd _)))
      simpa only [lift,good,Nat.cast_nonneg,Int.toNat_natCast,and_self,if_true] using h
    · simp [live_off good r 1 gx,lift,gx]
  have four : (2:ℝ)^expo ≤ 4 := by
    have s := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show expo ≤ 2 by dsimp [expo]; linarith [order_bounds.2])
    exact s.trans_eq (by norm_num)
  have recurBound (m : ℕ) (mp : 0 < m) :
      live good r (m+m) x ≤ (B*lift H x)/(m:ℝ)^expo+(1/16:ℝ)*live good r m x := by
    simpa only [B,div_mul_eq_mul_div] using twice hp hm cp bd m mp x
  have b := LatticeDyadicSurvival.bound (show 0 ≤ expo by dsimp [expo]; positivity [order_pos]) four
    (mul_nonneg bp.le hx) (mul_nonneg cp.le hx) init (fun t => (bounds good r t x).1) (anti r x) recurBound n np
  linarith only [b]
end LatticeCriticalSurvival

end

namespace LatticeSurvivalShortcut
open Real LatticeHarmonicProfile LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeHarmonicLift
lemma exists_harmonic (r : Bool) : ∃ H : LatticeWalkGreen.Field,(∀ x,0 < H x) ∧ LatticeCanonicalHarmonics.normalized r H := by
  cases r
  · obtain ⟨H,h,harm,bd,_⟩ := LatticeDiscreteProfile.positive_harmonic
    exact ⟨H,h,harm,bd⟩
  · obtain ⟨H,h,harm,bd,_⟩ := LatticeDualPositive.positive_reverse
    exact ⟨H,h,harm,bd⟩
theorem upper {t : ℝ} (_ht : 0 < t) (less : 2*t<order) (r : Bool) (x : Site) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,4 ≤ n → (n:ℝ)^t*live good r n x ≤ C := by
  obtain ⟨H,hp,hm⟩ := exists_harmonic r
  obtain ⟨A,ap,b⟩ := LatticeCriticalSurvival.uniform hp hm
  refine ⟨A*lift H x,mul_nonneg ap.le (LatticeCriticalSurvival.lift_nn hp x),?_⟩
  intro n hn
  apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (show t ≤ LatticeSurvivalContraction.expo by unfold LatticeSurvivalContraction.expo; linarith)) (LatticeStripStop.bounds good r n x).1).trans
  exact b n (by omega) x
end LatticeSurvivalShortcut

section

namespace LatticeSurvivalRate
open Real Filter LatticeStripStop LatticeStripTail LatticeTiltBarrier
open scoped Topology

theorem survival_upper {t : ℝ} (ht : 0<t) (less : 2*t<LatticeHarmonicProfile.order) (rev : Bool) (x : Site) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 4≤n → (n:ℝ)^t * live good rev n x ≤ C := by
  exact LatticeSurvivalShortcut.upper ht less rev x
end LatticeSurvivalRate

end

section

namespace LatticeHarmonicLift
open LatticeTiltBarrier
open LatticeHarmonicProfile (order order_pos order_bounds)
open LatticeStripStop (Field power)
def size (x : Site) : ℝ := x.1+x.2+4

theorem size_pos {x} (hx : good x) : 1 ≤ size x := by
  have a : (0:ℝ) ≤ x.1 := by exact_mod_cast hx.1
  have b : (0:ℝ) ≤ x.2 := by exact_mod_cast hx.2
  unfold size; linarith

end LatticeHarmonicLift

namespace LatticeGaussian
open LatticeTiltBarrier LatticeStripStop LatticeStripTail Real
def level (x : Site) : ℝ := x.1+x.2+4
noncomputable def tilt (b : ℝ) (x : Site) := Real.exp (b*level x)

theorem free_tilt (r : Bool) (b : ℝ) (x : Site) :
    free r (tilt b) x = Real.cosh b * tilt b x := by
  let d := sign r
  have u : level (x.1+d,x.2)=level x+d := by unfold level; push_cast; ring
  have v : level (x.1-d,x.2+2*d)=level x+d := by unfold level; push_cast; ring
  have w : level (x.1,x.2-d)=level x-d := by unfold level; push_cast; ring
  change tilt b (x.1+d,x.2)/4+tilt b (x.1-d,x.2+2*d)/4+tilt b (x.1,x.2-d)/2=_
  rw [tilt,tilt,tilt,u,v,w,mul_add,mul_sub,Real.exp_add,Real.exp_sub,Real.cosh_eq]
  cases r <;> norm_num [tilt,d,LatticeTiltBarrier.sign,Real.exp_neg] <;> ring

theorem power_tilt (r : Bool) (b : ℝ) (n : ℕ) (x) :
    power good r (tilt b) n x  ≤  Real.exp ((n:ℝ)*b^2/2)*tilt b x := by
  induction n generalizing x with
  | zero => simp [power]
  | succ n ih =>
    simp only [power]; split
    · apply (free_mono r ih x).trans
      rw [free_scale,free_tilt,show ((n+1:ℕ):ℝ)*b^2/2=(n:ℝ)*b^2/2+b^2/2 by push_cast; ring,Real.exp_add]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq b) (Real.exp_pos _).le) (Real.exp_pos _).le
    · unfold tilt; positivity

noncomputable def beyond (B : ℝ) (f : Field) (x : Site) := if good x ∧ B<level x then f x else 0

theorem weighted_tail {f : Field} {C : ℝ} (hc : 0 ≤ C) (bound : ∀ y, good y → f y ≤ C*level y^4)
    (x : Site) (r : Bool) (n : ℕ) {b : ℝ} (hb : 0<b) (B : ℝ) :
    power good r (beyond B f) n x  ≤  (384*C/b^4)*Real.exp ((n:ℝ)*b^2/2+b*level x-b*B/2) := by
  let a := (384*C/b^4)*Real.exp (-(b*B/2))
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have bd (y : Site) : beyond B f y  ≤  a*tilt b y := by
    unfold beyond; split
    · rename_i h
      have j : 0 ≤ level y := by
        unfold level; linarith [show (0:ℝ) ≤ y.1 by exact_mod_cast h.1.1,show (0:ℝ) ≤ y.2 by exact_mod_cast h.1.2]
      have e := Real.pow_div_factorial_le_exp _ (mul_nonneg (half_pos hb).le j) 4
      norm_num at e
      have vv : level y^4  ≤  384/b^4*Real.exp (b/2*level y) := by
        rw [div_mul_eq_mul_div]; apply (le_div_iff₀ (by positivity)).2
        linear_combination 384*e
      have ex : Real.exp (b/2*level y)  ≤  Real.exp (b*level y-b*B/2) := by
        apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left h.2.le hb.le]
      calc
        _  ≤  _ := bound y h.1
        _  ≤  C*(384/b^4*Real.exp (b*level y-b*B/2)) := by gcongr; exact vv.trans (by gcongr)
        _ = _ := by dsimp [a,tilt]; rw [Real.exp_sub,Real.exp_neg]; ring
    · unfold tilt; positivity
  apply (power_mono good r bd n x).trans
  rw [power_scale]
  apply (mul_le_mul_of_nonneg_left (power_tilt r b n x) ap).trans_eq
  dsimp [a,tilt]; rw [show (n:ℝ)*b^2/2+b*level x-b*B/2= -(b*B/2)+((n:ℝ)*b^2/2+b*level x) by ring,Real.exp_add,Real.exp_add]; ring
end LatticeGaussian

namespace LatticeRadialTail
open LatticeGaussian LatticeTiltBarrier LatticeStripStop Real Filter
open scoped Topology

noncomputable def cutoff (n : ℕ) : ℝ := 8*(Real.sqrt n)*Real.sqrt (Real.log n)

theorem tail {f : Field} {C : ℝ} (hc : 0 ≤ C) (bound : ∀ y, good y → f y ≤ C*level y^4)
    (x : Site) (hx : good x) (r : Bool) (n : ℕ) (hn : 0<n) (logn : 1 ≤ Real.log n) :
    power good r (beyond (cutoff n) f) n x ≤ 384*C*Real.exp (level x)/(n:ℝ) := by
  let v := Real.sqrt (n:ℝ)
  let l := Real.sqrt (Real.log n)
  let b := l/v
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have lp : 0<l := Real.sqrt_pos.mpr (by linarith)
  have vp : 0<v := Real.sqrt_pos.mpr np
  have bp : 0<b := div_pos lp vp
  have vv : v^2=(n:ℝ) := Real.sq_sqrt np.le
  have ll : l^2=Real.log n := Real.sq_sqrt (by linarith)
  have l1 : 1 ≤ l := by nlinarith
  have b1 : b ≤ 1 := by
    apply (div_le_one vp).2
    exact Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos np])
  have sx : 0 ≤ level x := by dsimp [level]; linarith [show (0:ℝ) ≤ x.1 by exact_mod_cast hx.1,show (0:ℝ) ≤ x.2 by exact_mod_cast hx.2]
  have nb : (n:ℝ)*b^2=Real.log n := by dsimp [b]; rw [div_pow,vv,ll]; field_simp
  have br : b*cutoff n/2=4*Real.log n := by
    change l/v*(8*v*l)/2=_; rw [←ll]; field_simp <;> ring
  have ex : Real.exp ((n:ℝ)*b^2/2+b*level x-b*cutoff n/2) ≤ Real.exp (level x)/(n:ℝ)^3 := by
    rw [←Real.exp_log np,←Real.exp_nat_mul,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log np,nb,br]
    nlinarith [mul_le_mul_of_nonneg_right b1 sx]
  have coeff : 384*C/b^4 ≤ 384*C*(n:ℝ)^2 := by
    have eq : (n:ℝ)^2*b^4=l^4 := by
      dsimp [b]; rw [←vv]; field_simp <;> ring
    apply (div_le_iff₀ (pow_pos bp 4)).2
    rw [mul_assoc,eq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1)
  apply (weighted_tail hc bound x r n bp (cutoff n)).trans
  calc
    _ ≤ (384*C*(n:ℝ)^2)*(Real.exp (level x)/(n:ℝ)^3) := mul_le_mul coeff ex (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp <;> ring

theorem cutoff_le {e : ℝ} (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, cutoff n ≤ 8*(n:ℝ)^(1/2+e) := by
  have h := (isLittleO_log_rpow_atTop (show 0<2*e by positivity)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n hn n1
  have np : 0<(n:ℝ) := by exact_mod_cast n1
  have l : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast n1)
  simp only [Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg l,one_mul,abs_of_nonneg (Real.rpow_nonneg np.le _)] at hn
  have ub := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_eq_rpow ((n:ℝ)^(2*e)),←Real.rpow_mul np.le,show (2*e)*(1/2)=e by ring] at ub
  dsimp [cutoff]; rw [Real.rpow_add np,Real.sqrt_eq_rpow]; nlinarith only [mul_le_mul_of_nonneg_left ub (Real.rpow_nonneg np.le (1/2))]
end LatticeRadialTail

namespace LatticeSurvivalLower
open LatticeHarmonicLift LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticeHarmonicProfile (order order_bounds order_pos)
open Real Filter
open scoped Topology

theorem log_ready : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)

end LatticeSurvivalLower

end

section
namespace LatticeRadialPolynomial
noncomputable def linear (p : ℂ) (k : ℕ) (a b : ℂ) := (p+k)*a+k*b
noncomputable def second (p : ℂ) (k : ℕ) (a b : ℂ) :=
  (p+k)*(p+k-1)/2*a^2+(k:ℂ)*(p+k)*a*b+(k:ℂ)*(k-1)/2*b^2
noncomputable def jet (p : ℂ) (k : ℕ) (a b : ℂ) := 1+linear p k a b+second p k a b
noncomputable def product (p : ℂ) (k : ℕ) (a b : ℂ) :=
  (1+p*a+p*(p-1)/2*a^2)*((1+a)*(1+b))^k

theorem step (p : ℂ) (k : ℕ) (a b : ℂ) :
    jet p k a b*((1+a)*(1+b))-jet p (k+1) a b =
      linear p k a b*(a*b)+second p k a b*(a+b+a*b) := by
  simp only [jet,linear,second,Nat.cast_succ]; ring

theorem error (p : ℂ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℂ) {s : ℝ},
    ‖a‖ ≤ s → ‖b‖ ≤ s → s ≤ 1 → ‖product p k a b-jet p k a b‖ ≤ C*s^3 := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩; intro a b s _ _ _
    simp [product,jet,linear,second]
  | succ k ih =>
    obtain ⟨C,cp,ih⟩ := ih
    let L := ‖p+k‖+‖(k:ℂ)‖
    let A := (p+k)*(p+k-1)/2
    let B := (k:ℂ)*(p+k)
    let D := (k:ℂ)*(k-1)/2
    let Q := ‖A‖+‖B‖+‖D‖
    have lp : 0 ≤ L := by dsimp [L]; positivity
    have qp : 0 ≤ Q := by dsimp [Q]; positivity
    refine ⟨4*C+L+3*Q,by positivity,?_⟩
    intro a b s ha hb s1
    have sp : 0 ≤ s := (norm_nonneg a).trans ha
    have ab : ‖a*b‖ ≤ s^2 := by rw [norm_mul,pow_two]; gcongr
    have s2 : s^2 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left s1 sp]
    have lin : ‖linear p k a b‖ ≤ L*s := by
      unfold linear L; apply (norm_add_le ..).trans
      rw [norm_mul,norm_mul,add_mul]; gcongr
    have quad : ‖second p k a b‖ ≤ Q*s^2 := by
      change ‖A*a^2+B*a*b+D*b^2‖ ≤ Q*s^2
      have h₁ := norm_add_le (A*a^2+B*a*b) (D*b^2)
      have h₂ := norm_add_le (A*a^2) (B*a*b)
      rw [mul_assoc B] at h₁ h₂
      simp only [norm_mul,norm_pow] at h₁ h₂ ab
      have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha 2) (norm_nonneg A)
      have v := mul_le_mul_of_nonneg_left ab (norm_nonneg B)
      have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb 2) (norm_nonneg D)
      rw [mul_assoc B]
      dsimp [Q]; linarith only [h₁,h₂,u,v,w]
    have hsum : ‖a+b+a*b‖ ≤ 3*s := by linarith only [norm_add_le (a+b) (a*b),norm_add_le a b,ha,hb,ab,s2]
    have hfac : ‖(1+a)*(1+b)‖ ≤ 4 := by
      rw [norm_mul]
      have x : ‖1+a‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one]; linarith)
      have y : ‖1+b‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one]; linarith)
      exact (mul_le_mul x y (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have algebra : product p (k+1) a b-jet p (k+1) a b =
        (product p k a b-jet p k a b)*((1+a)*(1+b))+(linear p k a b*(a*b)+second p k a b*(a+b+a*b)) := by
      rw [←step,product,product,pow_succ]; ring
    rw [algebra]
    apply (norm_add_le ..).trans
    have h := norm_add_le (linear p k a b*(a*b)) (second p k a b*(a+b+a*b))
    simp only [norm_mul] at h ⊢
    have P := mul_le_mul (ih a b ha hb s1) hfac (norm_nonneg _) (by positivity)
    have J := mul_le_mul lin ab (norm_nonneg _) (by positivity)
    have F := mul_le_mul quad hsum (norm_nonneg _) (by positivity)
    simp only [norm_mul] at P J
    linarith only [h,P,J,F]
end LatticeRadialPolynomial

end

section
namespace LatticeRadialJet
open Complex Real LatticeHarmonicProfile LatticeDiscreteProfile
open scoped ComplexConjugate
noncomputable def average (f : ℂ → ℂ) := f up/4+f down/4+f leftStep/2
noncomputable def model (z A B C v : ℂ) := (Complex.normSq (z+v):ℂ)*(A+v*B+v^2/2*C)

theorem polynomial (z A B C : ℂ) :
    average (model z A B C) = (Complex.normSq z:ℂ)*A + A/2 + z*B/2 +
      B/8 + ((z-3*conj z)/16-1/32)*C := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,s]; norm_num
  apply Complex.ext <;> simp [average,model,up,down,leftStep,point,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,pow_two] <;> ring_nf <;> simp only [s,s4] <;> ring

theorem product {z : ℂ} (hz : z ≠ 0) : z*jet 1 z=(order:ℂ)*z^(order:ℂ) := by
  have eq := Complex.cpow_add (x:=z) (y:=(order:ℂ)-1) (z:=1) hz
  simp only [sub_add_cancel,Complex.cpow_one] at eq
  simp only [jet,falling,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one]
  rw [eq]; ring

noncomputable def residual (z : ℂ) := jet 1 z/8+((z-3*conj z)/16-1/32)*jet 2 z

theorem leading {z : ℂ} (hz : z ≠ 0) :
    average (fun v => (Complex.normSq (z+v):ℂ)*quadratic z v) =
      (Complex.normSq z:ℂ)*z^(order:ℂ)+((order+1:ℝ):ℂ)/2*z^(order:ℂ)+residual z := by
  have p := polynomial z (jet 0 z) (jet 1 z) (jet 2 z)
  change average (model z (jet 0 z) (jet 1 z) (jet 2 z))=_
  rw [p,product hz,show jet 0 z=z^(order:ℂ) by simp [jet,falling]]
  dsimp only [residual]; push_cast; ring
end LatticeRadialJet

end

section
namespace LatticeRadialJetAverage
open Real Complex LatticeRadialJet LatticeDiscreteProfile LatticeHarmonicProfile
open scoped ComplexConjugate

lemma moments : average id=0 ∧ average (fun v => v^2)=0 ∧ average (fun v => v*conj v)=1/2 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [average,up,down,leftStep,point,Complex.mul_re,Complex.mul_im,pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im] <;>
    ring_nf <;> simp only [s] <;> ring

lemma mean (p : ℂ) (k : ℕ) (z : ℂ) :
    average (fun v => LatticeRadialPolynomial.jet p k (v/z) (conj (v/z))) =
      1+((k:ℂ)*(p+k)/(z*conj z))/2 := by
  have u := moments.1
  have v := moments.2.1
  have w := moments.2.2
  have cu := congrArg (conj : ℂ → ℂ) u
  have cv := congrArg (conj : ℂ → ℂ) v
  simp only [average,id_eq,map_add,map_div₀,map_ofNat,map_pow,map_zero] at u v w cu cv
  simp only [average,LatticeRadialPolynomial.jet,LatticeRadialPolynomial.linear,LatticeRadialPolynomial.second,
    map_mul,map_inv₀,div_eq_mul_inv,mul_inv_rev] at *
  linear_combination ((p+k)*z⁻¹)*u + ((k:ℂ)*(conj z)⁻¹)*cu +
    ((p+k)*(p+k-1)/2*(z⁻¹)^2)*v + ((k:ℂ)*(k-1)/2*((conj z)⁻¹)^2)*cv +
    ((k:ℂ)*(p+k)*z⁻¹*(conj z)⁻¹)*w

lemma relative_quadratic (z v : ℂ) (hz : z ≠ 0) :
    quadratic z v = z^(order:ℂ)*(1+(order:ℂ)*(v/z)+(order:ℂ)*((order:ℂ)-1)/2*(v/z)^2) := by
  have b := LatticeRadialJet.product hz
  have c : z^2*jet 2 z=(order:ℂ)*((order:ℂ)-1)*z^(order:ℂ) := by
    have eq := Complex.cpow_add ((order:ℂ)-2) 2 hz
    rw [sub_add_cancel,Complex.cpow_ofNat] at eq
    simp only [jet,falling,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [eq]; ring
  simp only [quadratic,show jet 0 z=z^(order:ℂ) by simp [jet,falling]]
  field_simp
  linear_combination 2*z*v*b + v^2*c

lemma rescale (k : ℕ) (z v : ℂ) (hz : z ≠ 0) :
    (Complex.normSq (z+v):ℂ)^k*quadratic z v =
    ((Complex.normSq z:ℂ)^k*z^(order:ℂ))*LatticeRadialPolynomial.product (order:ℂ) k (v/z) (conj (v/z)) := by
  have split : z+v=z*(1+v/z) := by field_simp
  have q : (Complex.normSq (z+v):ℂ)=(Complex.normSq z:ℂ)*((1+v/z)*(1+conj (v/z))) := by
    conv_lhs => rw [split,Complex.normSq_mul,Complex.ofReal_mul]
    rw [←Complex.mul_conj (1+v/z)]; simp
  rw [relative_quadratic z v hz,q,mul_pow,LatticeRadialPolynomial.product]; ring
end LatticeRadialJetAverage

end

section
namespace LatticeRadialArbitraryError
open Real Complex LatticeHarmonicProfile
open scoped ComplexConjugate
noncomputable def value (k : ℕ) (z : ℂ) := (Complex.normSq z:ℂ)^k*z^(order:ℂ)
noncomputable def approx (k : ℕ) (z v : ℂ) :=
  value k z*LatticeRadialPolynomial.jet (order:ℂ) k (v/z) (conj (v/z))

theorem error (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z v : ℂ), 1 ≤ ‖z‖ → ‖z‖ ≤ 2*z.re → ‖v‖ ≤ 1 →
    ‖value (k+1) (z+v)-approx (k+1) z v‖ ≤ C*‖z‖^(2*k+3) := by
  obtain ⟨D,dp,hD⟩ := LatticeRadialPolynomial.error (order:ℂ) (k+1)
  let A := smallConstant+largeConstant
  have sm : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have bg : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have ap : 0 ≤ A := add_nonneg sm bg
  refine ⟨(2:ℝ)^(2*(k+1))*A+D,by positivity,?_⟩
  intro z v one cone v1
  let r := ‖z‖
  have rp : 0 < r := zero_lt_one.trans_le one
  have nz : z ≠ 0 := norm_pos_iff.mp rp
  have scale : ‖v/z‖ ≤ 1/r := by rw [norm_div]; exact div_le_div_of_nonneg_right v1 rp.le
  have inv : 1/r ≤ 1 := (div_le_one rp).mpr one
  have small := hD (v/z) (conj (v/z)) scale (by simpa using scale) inv
  have growth : ‖z‖^order ≤ r^4 := by simpa using Real.rpow_le_rpow_of_exponent_le one order_bounds.2.le
  have ratio : r^(order-3) ≤ r := by simpa using Real.rpow_le_rpow_of_exponent_le one (show order-3 ≤ 1 by linarith [order_bounds.2])
  have h := all_jumps z v cone rp
  have vr : ‖v‖^order ≤ 1 := Real.rpow_le_one (norm_nonneg _) v1 order_pos.le
  have u : ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤ A*r := by
    have s := mul_le_mul (mul_le_mul_of_nonneg_left ratio sm) (pow_le_one₀ (norm_nonneg v) v1 (n:=3)) (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_left vr bg
    dsimp [A]; linarith only [s,b,h,le_mul_of_one_le_right bg one]
  have rad : ‖z+v‖ ≤ 2*r := (norm_add_le ..).trans (by linarith only [v1,one,show r=‖z‖ from rfl])
  let c := (Complex.normSq (z+v):ℂ)^(k+1)
  have cn : ‖c‖ ≤ ((2:ℝ)*r)^(2*(k+1)) := by
    dsimp [c]; rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) rad _
  have main : ‖value (k+1) z‖ ≤ r^(2*(k+1))*r^4 := by
    dsimp [value]; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,
      ←pow_mul,Complex.norm_cpow_real]
    exact mul_le_mul_of_nonneg_left growth (by positivity)
  have eq : value (k+1) (z+v)-approx (k+1) z v =
      c*((z+v)^(order:ℂ)-quadratic z v)+value (k+1) z*
        (LatticeRadialPolynomial.product (order:ℂ) (k+1) (v/z) (conj (v/z))-
          LatticeRadialPolynomial.jet (order:ℂ) (k+1) (v/z) (conj (v/z))) := by
    have f := LatticeRadialJetAverage.rescale (k+1) z v nz
    change c*quadratic z v=value (k+1) z*_ at f
    unfold approx; change c*_ - _ = _
    rw [mul_sub,mul_sub,←f]; ring
  rw [eq]; apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul cn u (norm_nonneg _) (by positivity)) (mul_le_mul main small (norm_nonneg _) (by positivity))).trans_eq
  rw [mul_pow,show 2*(k+1)=2*k+2 by omega,pow_add,pow_add]
  field_simp
  ring
end LatticeRadialArbitraryError

end

section
namespace LatticeRadialError
open Complex Real LatticeHarmonicProfile LatticeDiscreteProfile LatticeRadialJet
open scoped ComplexConjugate

noncomputable def errConst (v : ℂ) := (1+‖v‖)^2*(smallConstant*‖v‖^3+largeConstant*‖v‖^order)
noncomputable def jetConst := |falling order 1|+2*|falling order 2|

lemma small_error {z : ℂ} (cone : ‖z‖ ≤ 2*z.re) (hz : 1 ≤ ‖z‖) (v : ℂ) :
    ‖(Complex.normSq (z+v):ℂ)*((z+v)^(order:ℂ)-quadratic z v)‖ ≤ errConst v * ‖z‖^3 := by
  have h := all_jumps z v cone (zero_lt_one.trans_le hz)
  have sub : ‖z‖^(order-3) ≤ ‖z‖ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hz (show order-3≤1 by linarith [order_bounds.2])
  have sm : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have bg : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have e : ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤ (smallConstant*‖v‖^3+largeConstant*‖v‖^order)*‖z‖ := by
    apply h.trans
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sub sm) (pow_nonneg (norm_nonneg v) 3)
    have q := le_mul_of_one_le_right (mul_nonneg bg (Real.rpow_nonneg (norm_nonneg v) order)) hz
    linarith only [p,q]
  have r : ‖z+v‖ ≤ (1+‖v‖)*‖z‖ := (norm_add_le ..).trans (by nlinarith only [le_mul_of_one_le_right (norm_nonneg v) hz])
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) r 2) e (norm_nonneg _) (sq_nonneg _)).trans_eq
  unfold errConst; ring

lemma residual {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖LatticeRadialJet.residual z‖ ≤ jetConst*‖z‖^3 := by
  have coeff : ‖(z-3*conj z)/16-1/32‖ ≤ 2*‖z‖ := by
    have a := norm_sub_le z (3*conj z)
    have b := norm_sub_le ((z-3*conj z)/16) (1/32:ℂ)
    simp only [norm_mul,Complex.norm_conj,Complex.norm_ofNat,norm_div,norm_one] at a b
    linarith only [a,b,hz]
  have jetbd (k m : ℕ) (le : order-k ≤ m) : ‖jet k z‖ ≤ |falling order k| * ‖z‖^m := by
    have eq : ‖jet k z‖ = |falling order k| * ‖z‖^(order-k) := by
      simp only [jet,norm_mul,Complex.norm_real,Real.norm_eq_abs,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real]
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hz le) (abs_nonneg _)
  have a := jetbd 1 3 (by push_cast; linarith [order_bounds.2])
  have b := jetbd 2 2 (by push_cast; linarith [order_bounds.2])
  unfold LatticeRadialJet.residual
  apply (norm_add_le ..).trans
  rw [norm_div,Complex.norm_ofNat,norm_mul]
  have ub := mul_le_mul coeff b (norm_nonneg _) (by positivity)
  unfold jetConst
  nlinarith only [a,ub,norm_nonneg (jet 1 z)]
end LatticeRadialError

end

section
namespace LatticeRadialDrift
open Real Complex LatticeHarmonicProfile LatticeDiscreteProfile LatticeWalkGreen LatticeRadialJet LatticeRadialError

noncomputable def radialValue (z : ℂ) := Complex.normSq z*profile z
noncomputable def moment (x : Site) := radialValue (z x)
noncomputable def size (x : Site) : ℝ := (x.1:ℝ)+x.2+4
noncomputable def constant := (errConst up/4+errConst down/4+errConst leftStep/2)+jetConst

lemma step_eq (x : Site) : T moment x =
    radialValue (z x+up)/4+radialValue (z x+down)/4+radialValue (z x+leftStep)/2 := by
  have add (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
    apply Complex.ext <;> simp [point] <;> ring
  have left (b : ℝ) (hb : 0 ≤ b) : radialValue (point 0 b)=0 := by simp [radialValue,(wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : radialValue (point a 0)=0 := by simp [radialValue,(wall_values ha).1]
  obtain ⟨i,j⟩ := x
  dsimp only [T,moment,z,up,down,leftStep,Prod.fst,Prod.snd]
  rw [add,add,add]
  cases i <;> cases j <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [left,right]

theorem bound (x : Site) :
    |T moment x-moment x-((order+1)/2)*u x| ≤ constant*(size x)^3 := by
  let Z := z x
  have cone : ‖Z‖ ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ ‖Z‖ := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : ‖Z‖ ≤ size x := by
    change _ ≤ 2 * ((((x.1:ℝ)+1) + ((x.2:ℝ)+1)) / 2) at cone
    dsimp [size]; linarith
  let E (v : ℂ) := (Complex.normSq (Z+v):ℂ)*((Z+v)^(order:ℂ)-quadratic Z v)
  have defect : T moment x-moment x-((order+1)/2)*u x =
      (E up).im/4+(E down).im/4+(E leftStep).im/2+(LatticeRadialJet.residual Z).im := by
    have p := congrArg Complex.im (leading (z:=Z) (norm_pos_iff.mp (zero_lt_one.trans_le one)))
    simp only [average,Complex.add_im,Complex.div_ofNat_im,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.div_ofNat_re,zero_div,zero_mul,add_zero] at p
    rw [step_eq]
    simp only [E,moment,u,radialValue,profile,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.sub_im]
    dsimp only [Z] at *
    linarith only [p]
  rw [defect]
  have eb (v : ℂ) : |(E v).im| ≤ errConst v*‖Z‖^3 := (Complex.abs_im_le_norm _).trans (small_error cone one v)
  have ub := (Complex.abs_im_le_norm _).trans (LatticeRadialError.residual one)
  have tri := abs_add_le ((E up).im/4+(E down).im/4+(E leftStep).im/2) (LatticeRadialJet.residual Z).im
  have tri' := abs_add_le ((E up).im/4+(E down).im/4) ((E leftStep).im/2)
  have tri'' := abs_add_le ((E up).im/4) ((E down).im/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at tri' tri''
  have nn (v : ℂ) : 0 ≤ errConst v := by unfold errConst smallConstant largeConstant; positivity
  have cn : 0 ≤ constant := by dsimp [constant,jetConst]; positivity [nn up,nn down,nn leftStep]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Z) hi 3) cn)
  unfold constant
  linarith only [eb up,eb down,eb leftStep,ub,tri,tri',tri'']
end LatticeRadialDrift

end

section
namespace LatticeSubcriticalGrowth
open Real Filter LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticeHarmonicProfile (order order_bounds order_pos)
open scoped Topology
noncomputable def radial (q : ℝ) (y : Site) := if good y then level y^q else 0

theorem decay {q : ℝ} (hq : 0 ≤ q) (less : q < order) (r : Bool) (x : Site) (hx : good x) :
    Tendsto (fun n => power good r (radial q) n x) atTop (𝓝 0) := by
  let e := (order-q)/32
  let t := (order+q)/4
  let δ := t-(1/2+e)*q
  have ep : 0 < e := by dsimp [e]; linarith
  have tp : 0 < t := by dsimp [t]; linarith [order_pos]
  have gap : 2*t<order := by dsimp [t]; linarith
  have dp : 0 < δ := by
    have z := mul_lt_mul_of_pos_right (less.trans order_bounds.2) ep
    dsimp [δ,t,e] at *; nlinarith only [z,less]
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp gap r x
  have pos (y : Site) : 0 ≤ radial q y := by unfold radial; split <;> first | rfl | exact Real.rpow_nonneg (le_trans zero_le_one (LatticeHarmonicLift.size_pos (by assumption))) _
  have bd (y : Site) (hy : good y) : radial q y ≤ 1*level y^4 := by
    simp only [radial,if_pos hy,one_mul]
    rw [←Real.rpow_natCast (level y) 4]
    exact Real.rpow_le_rpow_of_exponent_le (show 1 ≤ level y from LatticeHarmonicLift.size_pos hy) (less.trans order_bounds.2).le
  have pospow (n : ℕ) : 0 ≤ power good r (radial q) n x := by
    have z := power_scale good r 0 (radial q) n x
    simp only [zero_mul] at z
    rw [←z]; exact power_mono good r pos n x
  have split (n : ℕ) (p : 0 ≤ cutoff n) :
      power good r (radial q) n x ≤ (cutoff n)^q*live good r n x+power good r (beyond (cutoff n) (radial q)) n x := by
    have ub (y : Site) : radial q y ≤ (cutoff n)^q*(if good y then 1 else 0)+beyond (cutoff n) (radial q) y := by
      by_cases hy : good y
      · by_cases low : level y ≤ cutoff n
        · simp only [radial,beyond,hy,not_lt.mpr low,and_false,if_false,if_true,mul_one,add_zero]
          exact Real.rpow_le_rpow (le_trans zero_le_one (LatticeHarmonicLift.size_pos hy)) low hq
        · simp [beyond,hy,lt_of_not_ge low,Real.rpow_nonneg p q]
      · simp [radial,beyond,hy]
    simpa only [power_add,power_scale,live] using power_mono good r ub n x
  have d := (((tendsto_rpow_neg_atTop dp).comp tendsto_natCast_atTop_atTop).const_mul ((8:ℝ)^q*C)).add
    ((tendsto_const_nhds (x:=384*Real.exp (level x))).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall pospow) _ (by simpa only [mul_zero,add_zero] using d)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn limit hn
  have np : 0<(n:ℝ) := by positivity
  have cut0 : 0 ≤ cutoff n := by dsimp [cutoff]; positivity
  have u := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow cut0 limit hq) (bounds good r n x).1
  have id : (8*(n:ℝ)^(1/2+e))^q=(8:ℝ)^q*((n:ℝ)^(-δ)*(n:ℝ)^t) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (Real.rpow_nonneg np.le _),←Real.rpow_mul np.le,←Real.rpow_add np]
    rw [show -δ+t=(1/2+e)*q by dsimp [δ]; ring]
  rw [id,mul_assoc,mul_assoc] at u
  have small : cutoff n^q * live good r n x ≤ (8:ℝ)^q*C*(n:ℝ)^(-δ) := by
    calc
      _ ≤ _ := u
      _ ≤ (8:ℝ)^q*((n:ℝ)^(-δ)*C) := by gcongr; exact hc n hn
      _ = _ := by ring
  apply (split n cut0).trans
  exact add_le_add small (by simpa using LatticeRadialTail.tail (by norm_num : (0:ℝ) ≤ 1) bd x hx r n (by omega) logn)
end LatticeSubcriticalGrowth

end

section
namespace LatticeHarmonicUniqueness
open Real Filter LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeSubcriticalGrowth
open LatticeHarmonicProfile (order order_bounds)
open scoped Topology

theorem decay_of_bound {q : ℝ} (hq : 0 ≤ q) (less : q < order) (r : Bool) (x : Site) (hx : good x)
    {f : Field} {C : ℝ} (bd : ∀ y, |f y| ≤ C*radial q y) :
    Tendsto (fun n => power good r f n x) atTop (𝓝 0) := by
  have limit := (decay hq less r x hx).const_mul C
  simp only [mul_zero] at limit
  have lower := limit.neg
  rw [neg_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower limit
  · intro n
    have a (y : Site) : (-C)*radial q y ≤ f y := by linarith only [(abs_le.mp (bd y)).1]
    have b := power_mono good r a n x
    rw [power_scale] at b
    simpa only [neg_mul] using b
  · intro n
    simpa only [power_scale] using power_mono good r (fun y => (abs_le.mp (bd y)).2) n x

theorem liouville {q : ℝ} (hq : 0 ≤ q) (less : q < order) {r : Bool} {H : Field} {C : ℝ}
    (harm : ∀ x,Q r H x=H x) (bound : ∀ x, good x → |H x| ≤ C*level x^q) : ∀ x,H x=0 := by
  have off (x : Site) (hx : ¬good x) : H x=0 := by simpa [Q,hx] using (harm x).symm
  have bd (x : Site) : |H x| ≤ C*radial q x := by
    by_cases hx : good x
    · simpa [radial,hx] using bound x hx
    · simp [off x hx,radial,hx]
  have fixed (n : ℕ) (x : Site) : power good r H n x = H x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [power,funext ih,Q] using harm x
  intro x
  by_cases hx : good x
  · have l := decay_of_bound hq less r x hx bd
    simp only [fixed] at l
    exact tendsto_nhds_unique tendsto_const_nhds l
  · exact off x hx

theorem unique {q : ℝ} (hq : 0 ≤ q) (less : q < order) {r : Bool} {H G : Field} {C : ℝ}
    (hh : ∀ x,Q r H x=H x) (hg : ∀ x,Q r G x=G x) (bd : ∀ x,good x → |H x-G x| ≤ C*level x^q) : H=G := by
  have harmonic (x : Site) : Q r (fun y => H y-G y) x=H x-G x := by
    rw [←hh x,←hg x]
    unfold Q; split
    · unfold free; ring
    · simp
  funext x
  exact sub_eq_zero.mp (liouville hq less harmonic bd x)
end LatticeHarmonicUniqueness

end

section
namespace LatticeCanonicalHarmonics
open Real LatticeTiltBarrier LatticeHarmonicLift LatticeGaussian LatticeHarmonicProfile

lemma cubic_bound (r : Bool) (i j : ℕ) : errorWeight r (i,j) ≤ 12*level (i,j)^3 := by
  let s := level ((i:ℤ),(j:ℤ))
  have a : (i:ℝ)+1 ≤ s := by dsimp [s,level]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have b : (j:ℝ)+2 ≤ s := by dsimp [s,level]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have sp : 1 ≤ s := by dsimp [s,level]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have poly {u v : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v) (us : u ≤ s) (vs : v ≤ s) :
      LatticeWalkGreen.barrier u v ≤ 11*s^3 := by
    unfold LatticeWalkGreen.barrier
    calc
      _ ≤ s*s*(7*s+4*s) := by gcongr
      _ = _ := by ring
  have sq : ((i:ℝ)+1)^2 ≤ s^3 := (pow_le_pow_left₀ (by positivity) a 2).trans (pow_le_pow_right₀ sp (by decide))
  have cu : 0 ≤ s^3 := pow_nonneg (zero_le_one.trans sp) 3
  cases r
  · have v := poly (by positivity : (0:ℝ) ≤ i+1) (by positivity : (0:ℝ) ≤ j+1) a (by linarith : (j:ℝ)+1 ≤ s)
    change LatticeWalkGreen.barrier _ _ ≤ 12*s^3
    linarith
  · have v := poly (by positivity : (0:ℝ) ≤ i+1) (by positivity : (0:ℝ) ≤ j+2) a b
    have h := mul_le_mul_of_nonneg_left (show 1-(1/2:ℝ)^(j+2) ≤ 1 by linarith [show 0 ≤ (1/2:ℝ)^(j+2) by positivity]) (sq_nonneg ((i:ℝ)+1))
    change LatticeWalkGreen.barrier _ _ + ((i:ℝ)+1)^2*(1-(1/2:ℝ)^(j+2)) ≤ 12*s^3
    linarith

theorem unique (r : Bool) : ∃! H : Field, normalized r H := by
  have existsH : ∃ H : Field, normalized r H := by
    cases r
    · obtain ⟨H,_,har,bd,_⟩ := LatticeDiscreteProfile.positive_harmonic
      exact ⟨H,har,bd⟩
    · obtain ⟨H,_,har,bd,_⟩ := LatticeDualPositive.positive_reverse
      exact ⟨H,har,bd⟩
  obtain ⟨H,hH⟩ := existsH
  refine ⟨H,hH,?_⟩
  intro G hG
  obtain ⟨gg,D,d,gb⟩ := hG
  obtain ⟨hh,E,e,hb⟩ := hH
  have eq : lift G=lift H := by
    apply LatticeHarmonicUniqueness.unique (q:=3) (by norm_num) order_bounds.1 (lifted gg) (lifted hh) (C:=12*(D+E))
    intro z hz
    obtain ⟨i,j⟩ := z
    obtain ⟨hi,hj⟩ := hz
    lift i to ℕ using hi
    lift j to ℕ using hj
    have diff : |mainTerm r (i,j)-H (i,j)| ≤ E*errorWeight r (i,j) := by rw [abs_sub_comm]; exact hb _
    have b := (abs_sub_le (G (i,j)) (mainTerm r (i,j)) (H (i,j))).trans (add_le_add (gb _) diff)
    have c := mul_le_mul_of_nonneg_left (cubic_bound r i j) (add_nonneg d e)
    simp only [lift,good,Nat.cast_nonneg,Int.toNat_natCast,and_self,if_true,Real.rpow_ofNat]
    linarith only [b,c]
  funext y
  obtain ⟨i,j⟩ := y
  simpa [lift,good] using congrFun eq ((i:ℤ),(j:ℤ))
end LatticeCanonicalHarmonics

end

section
namespace LatticeFixedSiteMoments
open Filter Real Finset LatticeWalkGreen LatticeHarmonicProfile LatticeDiscreteProfile
open LatticeHarmonicLift LatticeRadialDrift
open scoped Topology

lemma lifted_iter (f : LatticeWalkGreen.Field) (n : ℕ) :
    LatticeStripStop.power LatticeTiltBarrier.good false (lift f) n=lift (iter n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    change (if LatticeTiltBarrier.good x then LatticeTiltBarrier.free false _ x else 0)=_
    rw [ih]
    change LatticeTiltBarrier.Q false (lift (iter n f)) x=lift (T (iter n f)) x
    by_cases hx : LatticeTiltBarrier.good x
    · obtain ⟨i,j⟩ := x; obtain ⟨a,b⟩ := hx
      lift i to ℕ using a; lift j to ℕ using b
      rw [LatticeCanonicalHarmonics.step]; simp [lift,LatticeTiltBarrier.good,LatticeCanonicalHarmonics.operator]
    · simp [LatticeTiltBarrier.Q,lift,hx]

lemma cubic_decay {f : LatticeWalkGreen.Field} {C : ℝ} (bd : ∀ q, |f q| ≤ C*(LatticeRadialDrift.size q)^3)
    (x : LatticeWalkGreen.Site) : Tendsto (fun n => iter n f x) atTop (𝓝 0) := by
  have bound (y : LatticeTiltBarrier.Site) : |lift f y| ≤ C*LatticeSubcriticalGrowth.radial 3 y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨i,j⟩ := y; obtain ⟨a,b⟩ := gy
      lift i to ℕ using a; lift j to ℕ using b
      simpa [lift,LatticeTiltBarrier.good,LatticeSubcriticalGrowth.radial,LatticeRadialDrift.size,LatticeGaussian.level]
        using bd (i,j)
    · simp [lift,gy,LatticeSubcriticalGrowth.radial]
  obtain ⟨i,j⟩ := x
  have l := LatticeHarmonicUniqueness.decay_of_bound (by norm_num : (0:ℝ) ≤ 3) order_bounds.1 false
    ((i:ℤ),(j:ℤ)) (by simp [LatticeTiltBarrier.good]) bound
  simpa [lifted_iter,lift,LatticeTiltBarrier.good] using l

theorem second_moment {H : LatticeWalkGreen.Field}
    (hu : ∀ x,Tendsto (fun n => iter n u x) atTop (𝓝 (H x))) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n moment x / n) atTop (𝓝 (((order+1)/2)*H x)) := by
  let c := (order+1)/2
  let d (y : LatticeWalkGreen.Site) := T moment y-moment y
  let e (y : LatticeWalkGreen.Site) := d y-c*u y
  have small := cubic_decay (f:=e) (C:=LatticeRadialDrift.constant) LatticeRadialDrift.bound x
  have identity : d=fun y => c*u y+e y := by funext y; dsimp [e]; ring
  have dr : Tendsto (fun n => iter n d x) atTop (𝓝 (c*H x)) := by
    have l := ((hu x).const_mul c).add small
    simp only [add_zero] at l
    apply l.congr; intro n
    rw [identity,iter_add,iter_smul]
  have telesc (n : ℕ) : iter n moment x=moment x+∑ k ∈ range n, iter k d x := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have st : T moment=fun y => moment y+d y := by funext y; dsimp [d]; ring
      rw [←congrFun (iterate_step n moment) x,st,iter_add,ih,sum_range_succ]; ring
  have init : Tendsto (fun n : ℕ => moment x/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := init.add dr.cesaro
  simp only [zero_add] at lim
  apply lim.congr; intro n; rw [telesc,add_div]; ring

theorem entrance : ∃ H : LatticeWalkGreen.Field, (∀ x,0 < H x) ∧ LatticeCanonicalHarmonics.normalized false H ∧
    (∀ x, Tendsto (fun n : ℕ => iter n u x) atTop (𝓝 (H x))) ∧
    (∀ x,Tendsto (fun n : ℕ => iter n moment x / n) atTop (𝓝 (((order+1)/2)*H x))) := by
  obtain ⟨D,d,G,lim,har,bd⟩ := approx_harmonic
  obtain ⟨H,pos,hH,bH,_⟩ := positive_harmonic
  obtain ⟨U,_,unique⟩ := LatticeCanonicalHarmonics.unique false
  have same := (unique G ⟨har,D,d,bd⟩).trans (unique H ⟨hH,bH⟩).symm
  subst G
  exact ⟨H,pos,⟨hH,bH⟩,lim,second_moment lim⟩
end LatticeFixedSiteMoments

end

section
namespace LatticeRadialRecursion
open Real Complex LatticeDiscreteProfile LatticeWalkGreen LatticeHarmonicProfile LatticeRadialArbitraryError LatticeRadialJet
open scoped ComplexConjugate
noncomputable def radial (k : ℕ) (x : Site) := (value k (z x)).im
noncomputable def factor (k : ℕ) : ℝ := (k+1:ℝ)*(order+(k+1:ℝ))/2

lemma mean (k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    average (approx (k+1) z) = value (k+1) z+(factor k:ℂ)*value k z := by
  have linear (m : ℂ) (f : ℂ → ℂ) : average (fun v => m*f v)=m*average f := by unfold average; ring
  unfold approx; rw [linear,LatticeRadialJetAverage.mean,Complex.mul_conj]
  have nz : (Complex.normSq z:ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hz).ne'
  dsimp only [value,factor]; push_cast; rw [pow_succ]; field_simp

lemma radial_step (k : ℕ) (x : Site) : T (radial k) x = (average (fun v => value k (z x+v))).im := by
  have add (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
    apply Complex.ext <;> simp [point] <;> ring
  have repr (w : ℂ) : (value k w).im=Complex.normSq w^k*profile w := by
    simp [value,←Complex.ofReal_pow,Complex.mul_im,profile]
  let F (w : ℂ) := (value k w).im
  have left (b : ℝ) (hb : 0 ≤ b) : F (point 0 b)=0 := by simp [F,repr,(wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : F (point a 0)=0 := by simp [F,repr,(wall_values ha).1]
  obtain ⟨i,j⟩ := x
  simp only [average,Complex.add_im,Complex.div_ofNat_im]
  change T (fun y => F (z y)) (i,j)=F (z (i,j)+up)/4+F (z (i,j)+down)/4+F (z (i,j)+leftStep)/2
  dsimp only [T,z,up,down,leftStep,Prod.fst,Prod.snd]; rw [add,add,add]
  cases i <;> cases j <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [left,right]

lemma units : ‖up‖ ≤ 1 ∧ ‖down‖ ≤ 1 ∧ ‖leftStep‖ ≤ 1 := by
  have unit {v : ℂ} (h : Complex.normSq v ≤ 1) : ‖v‖ ≤ 1 := by rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg v]
  refine ⟨unit ?_,unit ?_,unit ?_⟩ <;> simp [up,down,leftStep,point,Complex.normSq_apply] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem drift (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
    |T (radial (k+1)) x-radial (k+1) x-factor k*radial k x| ≤ C*(LatticeRadialDrift.size x)^(2*k+3) := by
  obtain ⟨C,cp,err⟩ := error k
  refine ⟨C,cp,?_⟩; intro x
  let Z := z x
  have cone : ‖Z‖ ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ ‖Z‖ := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : ‖Z‖ ≤ LatticeRadialDrift.size x := by
    change _ ≤ 2 * ((((x.1:ℝ)+1) + ((x.2:ℝ)+1)) / 2) at cone
    dsimp [LatticeRadialDrift.size]; linarith
  let e (v : ℂ) := (value (k+1) (Z+v)-approx (k+1) Z v).im
  have b (v : ℂ) (hv : ‖v‖ ≤ 1) : |e v| ≤ C*‖Z‖^(2*k+3) := (Complex.abs_im_le_norm _).trans (err Z v one cone hv)
  have defeq : T (radial (k+1)) x - radial (k+1) x - factor k*radial k x = e up/4+e down/4+e leftStep/2 := by
    have μ := congrArg Complex.im (mean k Z (norm_pos_iff.mp (zero_lt_one.trans_le one)))
    simp only [average,Complex.add_im,Complex.div_ofNat_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at μ
    rw [radial_step]; simp only [radial,average,Complex.add_im,Complex.div_ofNat_im,e,Complex.sub_im]
    dsimp only [Z] at μ ⊢; linarith only [μ]
  rw [defeq]
  have a := abs_add_le (e up/4+e down/4) (e leftStep/2)
  have d := abs_add_le (e up/4) (e down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Z) hi (2*k+3)) cp)
  linarith only [a,d,b up units.1,b down units.2.1,b leftStep units.2.2]
end LatticeRadialRecursion

end

section
namespace LatticeAngularDrift
open Real Complex LatticeWalkGreen LatticeHarmonicProfile LatticeDiscreteProfile
open LatticeAngularTaylor (quadraticAt jetAt smallConstantAt largeConstantAt)
noncomputable def exponent (j : ℕ) : ℝ := j*order
noncomputable def profileAt (j : ℕ) (w : ℂ) := (w^(exponent j:ℂ)).im
noncomputable def mode (j : ℕ) (x : Site) := profileAt j (z x)
lemma wall (j : ℕ) {w : ℂ} (h : profile w=0) : profileAt j w=0 := by
  have e : w^(order:ℂ)=((w^(order:ℂ)).re:ℂ) := by apply Complex.ext <;> simp [←h,profile]
  simp only [profileAt,exponent,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.cpow_nat_mul]
  rw [e,←Complex.ofReal_pow,Complex.ofReal_im]
private theorem point_add (a b c d : ℝ) : point (a+c) (b+d)=point a b+point c d := by
  apply Complex.ext <;> simp [point] <;> ring

private theorem drift_cancel :
    up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem quadratic_avg (q : ℝ) (w : ℂ) :
    quadraticAt q w up/4+quadraticAt q w down/4+quadraticAt q w leftStep/2=w^(q:ℂ) := by
  have a := drift_cancel.1
  have b := drift_cancel.2
  have j0 : jetAt q 0 w=w^(q:ℂ) := by simp [jetAt,falling]
  unfold quadraticAt
  rw [j0]
  linear_combination (jetAt q 1 w/4)*a+(jetAt q 2 w/8)*b

theorem step_eq (j : ℕ) (x : Site) : T (mode j) x=profileAt j (z x+up)/4+profileAt j (z x+down)/4+profileAt j (z x+leftStep)/2 := by
  rcases x with ⟨i,b⟩
  dsimp only [T,mode,z,up,down,leftStep,Prod.fst,Prod.snd]
  rw [←point_add,←point_add,←point_add]
  have wallL (b : ℝ) (hb : 0 ≤ b) : profileAt j (point 0 b)=0 := wall j (wall_values hb).2
  have wallR (a : ℝ) (ha : 0 ≤ a) : profileAt j (point a 0)=0 := wall j (wall_values ha).1
  cases i <;> cases b <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [wallL,wallR]

theorem drift (j : ℕ) (jq : 3 ≤ exponent j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    |T (mode j) x-mode j x| ≤ C*(LatticeRadialDrift.size x)^(exponent j-3) := by
  let q := exponent j
  let A := smallConstantAt q
  let B := largeConstantAt q
  have ap : 0 ≤ A := by dsimp [A,smallConstantAt]; positivity
  have bp : 0 ≤ B := by dsimp [B,largeConstantAt]; positivity
  refine ⟨A+B,by positivity,?_⟩; intro x
  let Z := z x
  let r := ‖Z‖
  have cone : r ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ r := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ r at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : r ≤ LatticeRadialDrift.size x := by
    change r ≤ 2 * (((x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1)) / 2) at cone
    dsimp [LatticeRadialDrift.size]; linarith
  let e (v : ℂ) := profileAt j (Z+v)-(quadraticAt q Z v).im
  have b (v : ℂ) (v1 : ‖v‖ ≤ 1) : |e v| ≤ (A+B)*r^(q-3) := by
    have h := LatticeAngularTaylor.all_jumps q jq Z v cone (zero_lt_one.trans_le one)
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) v1 (n:=3))
      (show 0 ≤ A*r^(q-3) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_one (norm_nonneg v) v1 (show 0 ≤ q by linarith)) bp
    have h₃ := mul_le_mul_of_nonneg_left (Real.one_le_rpow one (sub_nonneg.mpr jq)) bp
    have w := (Complex.abs_im_le_norm ((Z+v)^(q:ℂ)-quadraticAt q Z v)).trans h
    change |e v| ≤ A*r^(q-3)*‖v‖^3+B*‖v‖^q at w
    linarith only [w,h₁,h₂,h₃]
  have eq : T (mode j) x-mode j x=e up/4+e down/4+e leftStep/2 := by
    have h := congrArg Complex.im (quadratic_avg q Z)
    simp only [Complex.add_im,Complex.div_ofNat_im] at h
    rw [step_eq]; dsimp only [mode,e,Z,profileAt,q] at h ⊢; linarith only [h]
  rw [eq]
  have a := abs_add_le (e up/4+e down/4) (e leftStep/2)
  have d := abs_add_le (e up/4) (e down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg Z) hi (sub_nonneg.mpr jq)) (add_nonneg ap bp))
  have u := LatticeRadialRecursion.units
  linarith only [a,d,b up u.1,b down u.2.1,b leftStep u.2.2]
end LatticeAngularDrift

end

section
namespace LatticeFifthMoment
open Real Filter LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticeHarmonicProfile (order order_bounds)
open scoped Topology
lemma finite_speed (r : Bool) (n : ℕ) (x : Site) {f g : Field}
    (bd : ∀ y, level y ≤ level x+n → f y ≤ g y) : power good r f n x ≤ power good r g n x := by
  induction n generalizing x with
  | zero => exact bd x (by simp)
  | succ n ih =>
    simp only [power]
    split
    · unfold free; dsimp only
      gcongr <;> apply ih <;> intro y reach <;> apply bd y
      all_goals
        rcases x with ⟨i,j⟩; cases r <;> simp [level,LatticeTiltBarrier.sign] at reach ⊢ <;> linarith
    · rfl

noncomputable def moment (k : ℕ) (y : Site) := if good y then level y^k else 0

end LatticeFifthMoment

end

section
namespace LatticePolynomialTails
open Filter Real LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open scoped Topology
noncomputable def radius (m n : ℕ) := (m+2:ℝ)*cutoff n

theorem far (r : Bool) (x : Site) (hx : good x) (m n : ℕ) (hn : 0 < n) (logn : 1 ≤ Real.log n) :
    power good r (beyond (radius m n) (LatticeFifthMoment.moment m)) n x ≤
      (1+level x)^m*Real.exp (level x)/n := by
  let S := Real.sqrt (n:ℝ)
  let l := Real.sqrt (Real.log n)
  let b := l/S
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have sp : 0 < S := Real.sqrt_pos.mpr np
  have lp : 0 < l := Real.sqrt_pos.mpr (by linarith)
  have bp : 0 < b := div_pos lp sp
  have b1 : b ≤ 1 := (div_le_one sp).mpr (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos np]))
  have ss : S^2=(n:ℝ) := Real.sq_sqrt np.le
  have ll : l^2=Real.log n := Real.sq_sqrt (by linarith)
  have nb : (n:ℝ)*b^2=Real.log n := by dsimp [b]; rw [div_pow,ss,ll]; field_simp
  have br : b*radius m n=8*((m:ℝ)+2)*Real.log n := by
    change l/S*((m+2:ℝ)*(8*S*l))=_; rw [←ll]; field_simp
  have lx : 0 ≤ level x := zero_le_one.trans (LatticeHarmonicLift.size_pos hx)
  let A := ((level x+n)^m)*Real.exp (-(b*radius m n))
  have an : 0 ≤ A := by dsimp [A]; positivity
  have bound (y : Site) (reach : level y ≤ level x+n) :
      beyond (radius m n) (LatticeFifthMoment.moment m) y ≤ A*tilt b y := by
    unfold beyond; split
    · rename_i yes
      have ny : 0 ≤ level y := zero_le_one.trans (LatticeHarmonicLift.size_pos yes.1)
      have ex : 1 ≤ Real.exp (-(b*radius m n)+b*level y) := Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left yes.2.le bp.le])
      simp only [LatticeFifthMoment.moment,if_pos yes.1,A,tilt,mul_assoc,←Real.exp_add]
      exact (pow_le_pow_left₀ ny reach m).trans (le_mul_of_one_le_right (by positivity) ex)
    · unfold tilt; positivity
  have u := LatticeFifthMoment.finite_speed r n x bound
  rw [power_scale] at u
  apply u.trans
  apply (mul_le_mul_of_nonneg_left (power_tilt r b n x) an).trans
  have boundExp : Real.exp (-(b*radius m n)+((n:ℝ)*b^2/2+b*level x)) ≤ Real.exp (level x)/(n:ℝ)^(m+1) := by
    rw [←Real.exp_log np,←Real.exp_nat_mul,←Real.exp_sub,Real.exp_log np,nb,br]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right b1 lx,logn,mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (show 0 ≤ Real.log n by linarith)]
  have geom : level x+(n:ℝ) ≤ (1+level x)*n := by nlinarith only [le_mul_of_one_le_right lx n1]
  change ((level x+n)^m*Real.exp _)*(Real.exp _*Real.exp _) ≤ _
  rw [mul_assoc,←Real.exp_add,←Real.exp_add]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) geom m) boundExp (Real.exp_pos _).le (by positivity)).trans_eq
  rw [mul_pow,pow_succ]
  field_simp
end LatticePolynomialTails

end

section
namespace LatticeMomentHierarchy
open Filter Real LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticePolynomialTails LatticeFifthMoment LatticeHarmonicProfile
open scoped Topology

theorem below (r : Bool) (x : Site) (hx : good x) (k : ℕ) :
    Tendsto (fun n : ℕ => power good r (moment (2*k+3)) n x/(n:ℝ)^k) atTop (𝓝 0) := by
  let m := 2*k+3
  let d := (order-3)/8
  let e := d/(m:ℝ)
  let t := (order+3)/4
  have mp : 0 < (m:ℝ) := by dsimp [m]; positivity
  have dp : 0 < d := by dsimp [d]; linarith [order_bounds.1]
  have ep : 0 < e := div_pos dp mp
  have tp : 0 < t := by dsimp [t]; positivity [order_pos]
  have gap : 2*t < order := by dsimp [t]; linarith [order_bounds.1]
  have rel : (1/2+e)*(m:ℝ) = -d+t+k := by
    rw [add_mul,show e*(m:ℝ)=d from div_mul_cancel₀ d mp.ne']
    dsimp only [m,t,d]; push_cast; ring
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp gap r x
  let A := (((m:ℝ)+2)*8)^m
  let J := (1+level x)^m*Real.exp (level x)
  have lx : 0 ≤ level x := zero_le_one.trans (LatticeHarmonicLift.size_pos hx)
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have jp : 0 ≤ J := by dsimp [J]; positivity
  have pos (y : Site) : 0 ≤ moment m y := by
    unfold moment; split <;> first | rfl | exact pow_nonneg (le_trans zero_le_one (LatticeHarmonicLift.size_pos (by assumption))) _
  have pospow (n : ℕ) : 0 ≤ power good r (moment m) n x := by
    have z := power_scale good r 0 (moment m) n x
    simp only [zero_mul] at z; rw [←z]; exact power_mono good r pos n x
  have l := (((tendsto_rpow_neg_atTop dp).comp tendsto_natCast_atTop_atTop).const_mul (A*C)).add
    ((tendsto_const_nhds (x:=J)).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pospow n) (by positivity)) _ (by simpa only [mul_zero,add_zero] using l)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn cn hn
  have np : 0 < (n:ℝ) := by positivity
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let R := LatticePolynomialTails.radius m n
  have rp : 0 ≤ R := by dsimp [R,LatticePolynomialTails.radius,cutoff]; positivity
  have split : power good r (moment m) n x ≤ R^m*live good r n x+power good r (beyond R (moment m)) n x := by
    have bd (y : Site) : moment m y ≤ R^m*(if good y then 1 else 0)+beyond R (moment m) y := by
      by_cases gy : good y
      · by_cases low : level y ≤ R
        · simpa [moment,beyond,gy,not_lt.mpr low] using pow_le_pow_left₀ (show 0 ≤ level y from zero_le_one.trans (LatticeHarmonicLift.size_pos gy)) low m
        · simp [beyond,gy,lt_of_not_ge low,pow_nonneg rp m]
      · simp [moment,beyond,gy]
    simpa only [power_add,power_scale,live] using power_mono good r bd n x
  have rad : R ≤ ((m:ℝ)+2)*8*(n:ℝ)^(1/2+e) := by
    dsimp only [R,LatticePolynomialTails.radius]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cn (by positivity)
  have mass := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp rad m) (bounds good r n x).1
  have id : (((m:ℝ)+2)*8*(n:ℝ)^(1/2+e))^m=A*((n:ℝ)^(-d)*(n:ℝ)^t)*(n:ℝ)^k := by
    rw [mul_pow,←Real.rpow_mul_natCast np.le,rel,Real.rpow_add np,Real.rpow_add np,Real.rpow_natCast]
    dsimp [A]; ring
  rw [id] at mass
  have inner : R^m*live good r n x ≤ A*C*(n:ℝ)^(-d)*n^k := by
    apply mass.trans
    have bd := mul_le_mul_of_nonneg_left (hc n hn) (show 0 ≤ A*(n:ℝ)^(-d)*n^k by positivity)
    linarith only [bd]
  have outer : power good r (beyond R (moment m)) n x ≤ (J/n)*n^k :=
    (far r x hx m n (by omega) logn).trans (le_mul_of_one_le_right (div_nonneg jp np.le) (one_le_pow₀ n1))
  apply (div_le_iff₀ (pow_pos np k)).mpr
  change _ ≤ (A*C*(n:ℝ)^(-d)+J/n)*n^k
  rw [add_mul]; exact split.trans (add_le_add inner outer)
end LatticeMomentHierarchy

end

section
namespace LatticeFractionalGrowth
open Filter Real LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticePolynomialTails LatticeFifthMoment LatticeHarmonicProfile
open scoped Topology
noncomputable def weight (q : ℝ) (y : Site) := if good y then (level y)^q else 0

theorem negligible (r : Bool) (x : Site) (hx : good x) {q β : ℝ} (qn : 0 ≤ q) (bn : 0 ≤ β)
    (gap : q < 2*β+order) :
    Tendsto (fun n : ℕ => power good r (weight q) n x/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := exists_nat_ge q
  let d := min (order/8) ((2*β+order-q)/8)
  let e := d/(q+1)
  let t := order/2-d
  have dp : 0 < d := lt_min (by positivity [order_pos]) (by linarith)
  have d₁ : d ≤ order/8 := min_le_left ..
  have d₂ : d ≤ (2*β+order-q)/8 := min_le_right ..
  have ep : 0 < e := div_pos dp (by linarith)
  have tp : 0 < t := by dsimp [t]; linarith [order_pos]
  have rel : (1/2+e)*q ≤ -d+t+β := by
    have ee : e*(q+1)=d := div_mul_cancel₀ d (by linarith)
    dsimp [t]; nlinarith
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp (show 2*t<order by dsimp [t]; linarith) r x
  let A := (((m:ℝ)+2)*8)^q
  let J := (1+level x)^m*Real.exp (level x)
  have lx : 0 ≤ level x := zero_le_one.trans (LatticeHarmonicLift.size_pos hx)
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have jp : 0 ≤ J := by dsimp [J]; positivity
  have pos (y : Site) : 0 ≤ weight q y := by
    unfold weight; split <;> first | rfl | exact Real.rpow_nonneg (zero_le_one.trans (LatticeHarmonicLift.size_pos (by assumption))) _
  have pospow (n : ℕ) : 0 ≤ power good r (weight q) n x := by
    have z := power_scale good r 0 (weight q) n x
    simp only [zero_mul] at z; rw [←z]; exact power_mono good r pos n x
  have l := (((tendsto_rpow_neg_atTop dp).comp tendsto_natCast_atTop_atTop).const_mul (A*C)).add
    ((tendsto_const_nhds (x:=J)).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pospow n) (by positivity)) _ (by simpa only [mul_zero,add_zero] using l)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn cn hn
  have np : 0 < (n:ℝ) := by positivity
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let R := LatticePolynomialTails.radius m n
  have rp : 0 ≤ R := by dsimp [R,LatticePolynomialTails.radius,cutoff]; positivity
  have split : power good r (weight q) n x ≤ R^q*live good r n x+power good r (beyond R (moment m)) n x := by
    have bd (y : Site) : weight q y ≤ R^q*(if good y then 1 else 0)+beyond R (moment m) y := by
      by_cases gy : good y
      · have one : (1:ℝ) ≤ level y := LatticeHarmonicLift.size_pos gy
        by_cases low : level y ≤ R
        · simpa [weight,beyond,gy,not_lt.mpr low] using Real.rpow_le_rpow (zero_le_one.trans one) low qn
        · have cmp := Real.rpow_le_rpow_of_exponent_le one hm
          rw [Real.rpow_natCast] at cmp
          simp only [weight,moment,beyond,gy,lt_of_not_ge low,and_self,if_true,mul_one]
          linarith [Real.rpow_nonneg rp q]
      · simp [weight,beyond,gy]
    simpa only [power_add,power_scale,live] using power_mono good r bd n x
  have rad : R ≤ ((m:ℝ)+2)*8*(n:ℝ)^(1/2+e) := by
    dsimp only [R,LatticePolynomialTails.radius]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cn (by positivity)
  have scale : R^q ≤ A*((n:ℝ)^(-d)*(n:ℝ)^t)*(n:ℝ)^β := by
    apply (Real.rpow_le_rpow rp rad qn).trans
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul np.le,
      mul_assoc,←Real.rpow_add np,←Real.rpow_add np]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by linarith only [rel])) ap
  have mass := mul_le_mul_of_nonneg_right scale (bounds good r n x).1
  have inner : R^q*live good r n x ≤ A*C*(n:ℝ)^(-d)*(n:ℝ)^β := by
    apply mass.trans
    have bd := mul_le_mul_of_nonneg_left (hc n hn) (show 0 ≤ A*(n:ℝ)^(-d)*(n:ℝ)^β by positivity)
    linarith only [bd]
  have outer : power good r (beyond R (moment m)) n x ≤ (J/n)*(n:ℝ)^β :=
    (far r x hx m n (by omega) logn).trans (le_mul_of_one_le_right (div_nonneg jp np.le) (Real.one_le_rpow n1 bn))
  apply (div_le_iff₀ (Real.rpow_pos_of_pos np β)).mpr
  change _ ≤ (A*C*(n:ℝ)^(-d)+J/n)*(n:ℝ)^β
  rw [add_mul]; exact split.trans (add_le_add inner outer)
end LatticeFractionalGrowth

end

section
namespace LatticeMomentSummation
open Real Filter Finset Asymptotics
open scoped Topology
noncomputable def increment (k n : ℕ) : ℝ := ((n:ℝ)+1)^(k+1)-(n:ℝ)^(k+1)

lemma scale (k : ℕ) : Tendsto (fun n : ℕ => increment k n/(n:ℝ)^k) atTop (𝓝 ((k:ℝ)+1)) := by
  induction k with
  | zero => simpa [increment] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
  | succ k ih =>
    have one : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have l := (((one.const_add 1).mul ih).add_const 1)
    simp only [add_zero,one_mul,Nat.cast_succ]
    simp only [add_zero,one_mul] at l
    apply l.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (n:ℝ) ≠ 0 := by positivity
    dsimp [increment]; simp only [pow_succ]; field_simp; ring

lemma sum (k n : ℕ) : ∑ j ∈ range n, increment k j = (n:ℝ)^(k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,increment,Nat.cast_succ]; ring

theorem integrate {f : ℕ → ℝ} {k : ℕ} {L : ℝ}
    (der : Tendsto (fun n : ℕ => (f (n+1)-f n)/(n:ℝ)^k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f n/(n:ℝ)^(k+1)) atTop (𝓝 (L/((k:ℝ)+1))) := by
  let c := L/((k:ℝ)+1)
  let err (n : ℕ) := (f (n+1)-f n)-c*increment k n
  have pos (n : ℕ) : 0 < increment k n :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith : (n:ℝ)<n+1) (Nat.cast_nonneg n) (by omega))
  have l : Tendsto (fun n : ℕ => (f (n+1)-f n)/increment k n) atTop (𝓝 c) := by
    apply (der.div (scale k) (by positivity)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn; exact div_div_div_cancel_right₀ (by positivity) _ _
  have e : err =o[atTop] increment k := by
    apply isLittleO_of_tendsto (fun n eq => False.elim ((pos n).ne' eq))
    have h := l.sub_const c
    simp only [sub_self] at h
    apply h.congr; intro n
    simp [err,sub_div,(pos n).ne']
  have big : Tendsto (fun n : ℕ => (n:ℝ)^(k+1)) atTop atTop := (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  have es := e.sum_range (fun n => (pos n).le) (by simpa only [sum] using big)
  simp only [sum] at es
  have o := es.tendsto_div_nhds_zero
  have prefixSum (n : ℕ) : ∑ j ∈ range n,err j=f n-f 0-c*(n:ℝ)^(k+1) := by
    unfold err
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,sum,Finset.sum_range_sub]
  have offset : Tendsto (fun n : ℕ => f 0/(n:ℝ)^(k+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
  have z := (o.add offset).add_const c
  simp only [add_zero,zero_add] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [prefixSum]; field_simp; ring
end LatticeMomentSummation

end

section
namespace LatticeAllRadialMoments
open Real Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeHarmonicLift
open LatticeFixedSiteMoments LatticeRadialRecursion
open scoped Topology

lemma negligible (k : ℕ) {f : LatticeWalkGreen.Field} {C : ℝ}
    (bd : ∀ q, |f q| ≤ C*(LatticeRadialDrift.size q)^(2*k+3)) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n f x/(n:ℝ)^k) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good false
  let m := 2*k+3
  have bound (y) : |lift f y| ≤ C*LatticeFifthMoment.moment m y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFifthMoment.moment,LatticeRadialDrift.size,LatticeGaussian.level,m] using bd (a,b)
    · simp [lift,gy,LatticeFifthMoment.moment]
  have ab (n : ℕ) : |iter n f (i,j)| ≤ C*P (LatticeFifthMoment.moment m) n X := by
    have a (y) : (-C)*LatticeFifthMoment.moment m y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good false a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good false (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,lifted_iter] at lo hi
    have eq : lift (iter n f) X=iter n f (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeMomentHierarchy.below false X (by simp [X,LatticeTiltBarrier.good]) k).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n (α:=ℝ)) k),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (by positivity)

noncomputable def coefficient : ℕ → ℝ
  | 0 => 1
  | k+1 => (order+(k+1:ℝ))/2*coefficient k

lemma continuum_weight {H : LatticeWalkGreen.Field} (h : ∀ x,Tendsto (fun n => iter n u x) atTop (𝓝 (H x)))
    (x : LatticeWalkGreen.Site) (k : ℕ) :
    Tendsto (fun n : ℕ => iter n (radial k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
  induction k with
  | zero =>
    have eq : radial 0 = u := by funext y; simp [radial,LatticeRadialArbitraryError.value,u,profile]
    simpa [eq,coefficient] using h x
  | succ k ih =>
    let e (y : LatticeWalkGreen.Site) := T (radial (k+1)) y-radial (k+1) y-factor k*radial k y
    obtain ⟨C,_,bd⟩ := drift k
    have small := negligible k (f:=e) bd x
    have eq : T (radial (k+1)) = fun y => (radial (k+1) y+factor k*radial k y)+e y := by funext y; dsimp [e]; ring
    let f (n : ℕ) := iter n (radial (k+1)) x
    have d : Tendsto (fun n : ℕ => (f (n+1)-f n)/(n:ℝ)^k) atTop (𝓝 (factor k*(coefficient k*H x))) := by
      have l := (ih.const_mul (factor k)).add small
      simp only [add_zero] at l
      apply l.congr; intro n
      dsimp only [f]
      rw [←congrFun (iterate_step n (radial (k+1))) x,eq,iter_add,iter_add,iter_smul]
      ring
    have mean := LatticeMomentSummation.integrate d
    convert mean using 2
    dsimp only [coefficient,factor]; field_simp [show (k:ℝ)+1 ≠ 0 by positivity]

noncomputable def weighted (H : LatticeWalkGreen.Field) (k : ℕ) (x : LatticeWalkGreen.Site) :=
  Complex.normSq (z x)^k*H x

theorem all_moments {H : LatticeWalkGreen.Field} (pos : ∀ x,0 < H x) (normal : LatticeCanonicalHarmonics.normalized false H)
    (x : LatticeWalkGreen.Site) (k : ℕ) :
    Tendsto (fun n : ℕ => iter n (weighted H k) x/(n:ℝ)^k/H x) atTop (𝓝 (coefficient k)) := by
  obtain ⟨G,_,nG,lim,_⟩ := entrance
  obtain ⟨U,_,unique⟩ := LatticeCanonicalHarmonics.unique false
  have eq := (unique G nG).trans (unique H normal).symm
  subst G
  obtain ⟨_,D,dp,bd⟩ := normal
  let e (q : LatticeWalkGreen.Site) := weighted H k q-radial k q
  have err (q : LatticeWalkGreen.Site) : |e q| ≤ 12*D*(LatticeRadialDrift.size q)^(2*k+3) := by
    obtain ⟨i,j⟩ := q
    let Z := z (i,j)
    let s := LatticeRadialDrift.size (i,j)
    have b := (bd (i,j)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound false i j) dp)
    change |H (i,j)-u (i,j)| ≤ D*(12*s^3) at b
    have sm : ‖Z‖ ≤ s := by
      have v := point_margin (show (0:ℝ) ≤ i+1 by positivity) (show (0:ℝ) ≤ j+1 by positivity)
      change ‖Z‖ ≤ 2 * ((((i:ℝ)+1) + ((j:ℝ)+1)) / 2) at v
      dsimp [s,LatticeRadialDrift.size]; linarith only [v]
    have repr : radial k (i,j)=Complex.normSq Z^k*u (i,j) := by
      simp [radial,LatticeRadialArbitraryError.value,←Complex.ofReal_pow,Complex.mul_im,Z,u,profile]
    change |Complex.normSq Z^k*H (i,j)-radial k (i,j)| ≤ 12*D*s^(2*k+3)
    rw [repr,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),Complex.normSq_eq_norm_sq,←pow_mul,pow_add]
    have ub := mul_le_mul (pow_le_pow_left₀ (norm_nonneg Z) sm (2*k)) b (abs_nonneg _) (pow_nonneg ((norm_nonneg Z).trans sm) _)
    linarith only [ub]
  have l := (negligible k err x).add (continuum_weight lim x k)
  simp only [zero_add] at l
  have tot : Tendsto (fun n : ℕ => iter n (weighted H k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
    apply l.congr; intro n
    have a : weighted H k=fun y => e y+radial k y := by funext y; dsimp [e]; ring
    rw [a,iter_add,add_div]
  simpa only [mul_div_cancel_right₀ _ (pos x).ne'] using tot.div_const (H x)
end LatticeAllRadialMoments

end

section
namespace LatticeAngularSummation
open Real Filter Finset LatticeWalkGreen LatticeHarmonicProfile LatticeHarmonicLift LatticeFixedSiteMoments
open scoped Topology
lemma field_negligible {q β : ℝ} (qn : 0 ≤ q) (bn : 0 ≤ β) (gap : q < 2*β+order) {f : LatticeWalkGreen.Field} {C : ℝ}
    (bd : ∀ y, |f y| ≤ C*(LatticeRadialDrift.size y)^q) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n f x/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good false
  have bound (y) : |lift f y| ≤ C*LatticeFractionalGrowth.weight q y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFractionalGrowth.weight,LatticeRadialDrift.size,LatticeGaussian.level] using bd (a,b)
    · simp [lift,gy,LatticeFractionalGrowth.weight]
  have ab (n : ℕ) : |iter n f (i,j)| ≤ C*P (LatticeFractionalGrowth.weight q) n X := by
    have a (y) : (-C)*LatticeFractionalGrowth.weight q y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good false a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good false (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,lifted_iter] at lo hi
    have eq : lift (iter n f) X=iter n f (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeFractionalGrowth.negligible false X (by simp [X,LatticeTiltBarrier.good]) qn bn gap).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n (α:=ℝ)) β),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (by positivity)

theorem sum_small {f : ℕ → ℝ} {β : ℝ} (bn : 0 ≤ β)
    (h : Tendsto (fun n : ℕ => (f (n+1)-f n)/(n:ℝ)^β) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => f n/(n:ℝ)^(β+1)) atTop (𝓝 0) := by
  let b (j : ℕ) := |(f (j+1)-f j)/(max 1 (j:ℝ))^β|
  have l : Tendsto b atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ => |(f (n+1)-f n)/(n:ℝ)^β|) atTop (𝓝 0) by simpa using h.abs).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [b]; rw [max_eq_right (by exact_mod_cast hn : 1 ≤ (n:ℝ))]
  have o : Tendsto (fun n : ℕ => |f 0|/(n:ℝ)^(β+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by simpa only [zero_add] using o.add l.cesaro)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have bound (j : ℕ) (hj : j ∈ range n) : |f (j+1)-f j| ≤ (n:ℝ)^β*b j := by
    have jle : (j:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj).le
    have jp : 0 < max 1 (j:ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have pj := Real.rpow_pos_of_pos jp β
    have e : |f (j+1)-f j| = (max 1 (j:ℝ))^β*b j := by dsimp [b]; rw [abs_div,abs_of_pos pj]; field_simp
    rw [e]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact Real.rpow_le_rpow jp.le (max_le n1 jle) bn
  have s := Finset.sum_le_sum bound
  rw [←Finset.mul_sum] at s
  have tel := Finset.abs_sum_le_sum_abs (fun j => f (j+1)-f j) (range n)
  rw [Finset.sum_range_sub] at tel
  have a : |f n| ≤ |f 0|+(n:ℝ)^β*(∑ j ∈ range n,b j) := by
    have v := abs_add_le (f 0) (f n-f 0); rw [add_sub_cancel] at v <;> linarith
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Real.rpow_pos_of_pos np _)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos np _)).2
  apply a.trans_eq
  rw [Real.rpow_add_one np.ne']; field_simp [(Real.rpow_pos_of_pos np β).ne']
end LatticeAngularSummation

end

section
namespace LatticeAngularModes
open Real Complex Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeAngularDrift LatticeAngularSummation
open scoped Topology

set_option maxHeartbeats 900000 in
theorem killed (j : ℕ) (hj : 1 ≤ j) (x : Site) :
    Tendsto (fun n : ℕ => iter n (mode (j+1)) x/(n:ℝ)^(exponent j/2)) atTop (𝓝 0) := by
  have one : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have p := order_bounds.1
  have pj : order ≤ exponent j := by dsimp [exponent]; nlinarith [mul_le_mul_of_nonneg_right one order_pos.le]
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  let b := exponent j/2-1
  have bn : 0 ≤ b := by dsimp [b]; linarith
  let f := mode (j+1)
  let e (y : Site) := T f y-f y
  obtain ⟨C,_,bd⟩ := drift (j+1) (by rw [succ]; linarith)
  have small := field_negligible (q:=exponent (j+1)-3) (β:=b) (by rw [succ]; linarith) bn
    (by rw [succ]; dsimp [b]; linarith) (f:=e) bd x
  have d : Tendsto (fun n : ℕ => (iter (n+1) f x-iter n f x)/(n:ℝ)^b) atTop (𝓝 0) := by
    apply small.congr; intro n
    have eq : T f=fun y => f y+e y := by funext y; dsimp [e]; ring
    rw [←congrFun (iterate_step n f) x,eq,iter_add]; ring
  simpa only [show b+1=exponent j/2 by dsimp [b]; ring] using sum_small (f:=fun n => iter n f x) bn d

lemma power_im (w : ℂ) (j : ℕ) :
    |(w^(j+1)).im| ≤ (j+1:ℝ)*‖w‖^j*|w.im| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (n:=j+1),Complex.mul_im]
    have a := abs_add_le ((w^(j+1)).re*w.im) ((w^(j+1)).im*w.re)
    rw [abs_mul,abs_mul] at a
    have t1 := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (w^(j+1))) (abs_nonneg w.im)
    rw [norm_pow] at t1
    have t2 := mul_le_mul ih (Complex.abs_re_le_norm w) (abs_nonneg w.re)
      (by positivity)
    push_cast
    simp only [pow_succ ‖w‖ j] at t1 ⊢
    nlinarith only [a,t1,t2]

noncomputable def angular (j : ℕ) (y : Site) := mode (j+1) y/u y
lemma polar_form (j : ℕ) (y : Site) : angular j y =
    ‖z y‖^(exponent j)*(Real.sin ((z y).arg*exponent (j+1))/Real.sin ((z y).arg*order)) := by
  have zp : 0 < ‖z y‖ := by
    apply norm_pos_iff.mpr; intro h
    have h₁ := congrArg Complex.re h
    simp [z,point] at h₁
    linarith [Nat.cast_nonneg y.1 (α:=ℝ),Nat.cast_nonneg y.2 (α:=ℝ)]
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  unfold angular mode profileAt u
  rw [Complex.cpow_ofReal_im,polar,succ,Real.rpow_add zp]
  field_simp [(Real.rpow_pos_of_pos zp order).ne']
lemma bound (j : ℕ) (y : Site) : |angular j y| ≤ (j+1:ℝ)*(LatticeRadialDrift.size y)^(exponent j) := by
  let w := (z y)^(order:ℂ)
  have up : 0 < u y := positive_inside (by positivity) (by positivity)
  have rep : mode (j+1) y = (w^(j+1)).im := by
    unfold mode profileAt exponent; push_cast; rw [←Complex.cpow_nat_mul]; push_cast; rfl
  have hi : ‖z y‖ ≤ LatticeRadialDrift.size y := by
    have v := point_margin (show (0:ℝ) ≤ y.1+1 by positivity) (show (0:ℝ) ≤ y.2+1 by positivity)
    change ‖z y‖ ≤ 2 * (((y.1 : ℝ) + 1 + ((y.2 : ℝ) + 1)) / 2) at v
    dsimp [LatticeRadialDrift.size]; linarith
  have transfer : ‖w‖^j ≤ (LatticeRadialDrift.size y)^(exponent j) := by
    dsimp only [w]; rw [Complex.norm_cpow_real,←Real.rpow_mul_natCast (norm_nonneg _)]
    rw [exponent,mul_comm (j:ℝ)]; exact Real.rpow_le_rpow (norm_nonneg _) hi (by positivity [order_pos])
  rw [angular,abs_div,abs_of_pos up,rep]
  apply (div_le_iff₀ up).2
  have a := power_im w j
  change |(w^(j+1)).im| ≤ _*|u y| at a
  rw [abs_of_pos up] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left transfer (by positivity)) up.le)

end LatticeAngularModes

end

section
namespace LatticeAngularRescale
open Real Complex LatticeHarmonicProfile LatticeAngularTaylor
open scoped ComplexConjugate
lemma relative (p : ℝ) (z v : ℂ) (hz : z ≠ 0) :
    quadraticAt p z v=z^(p:ℂ)*(1+(p:ℂ)*(v/z)+(p:ℂ)*((p:ℂ)-1)/2*(v/z)^2) := by
  have b : z*jetAt p 1 z=(p:ℂ)*z^(p:ℂ) := by
    have eq := Complex.cpow_add (x:=z) (y:=(p:ℂ)-1) (z:=1) hz
    simp only [sub_add_cancel,Complex.cpow_one] at eq
    simp only [jetAt,falling,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one]
    rw [eq]; ring
  have c : z^2*jetAt p 2 z=(p:ℂ)*((p:ℂ)-1)*z^(p:ℂ) := by
    have eq := Complex.cpow_add ((p:ℂ)-2) 2 hz
    rw [sub_add_cancel,Complex.cpow_ofNat] at eq
    simp only [jetAt,falling,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [eq]; ring
  simp only [quadraticAt,show jetAt p 0 z=z^(p:ℂ) by simp [jetAt,falling]]
  field_simp
  linear_combination 2*z*v*b+v^2*c
lemma rescale (p : ℝ) (k : ℕ) (z v : ℂ) (hz : z ≠ 0) :
    (Complex.normSq (z+v):ℂ)^k*quadraticAt p z v =
    ((Complex.normSq z:ℂ)^k*z^(p:ℂ))*LatticeRadialPolynomial.product (p:ℂ) k (v/z) (conj (v/z)) := by
  have split : z+v=z*(1+v/z) := by field_simp
  have q : (Complex.normSq (z+v):ℂ)=(Complex.normSq z:ℂ)*((1+v/z)*(1+conj (v/z))) := by
    conv_lhs => rw [split,Complex.normSq_mul,Complex.ofReal_mul]
    rw [←Complex.mul_conj (1+v/z)]; simp
  rw [relative p z v hz,q,mul_pow,LatticeRadialPolynomial.product]; ring
end LatticeAngularRescale

end

section
namespace LatticeMixedJet
open Real Complex LatticeAngularTaylor
open scoped ComplexConjugate
noncomputable def value (p : ℝ) (k : ℕ) (z : ℂ) := (Complex.normSq z:ℂ)^k*z^(p:ℂ)
noncomputable def approx (p : ℝ) (k : ℕ) (z v : ℂ) :=
  value p k z*LatticeRadialPolynomial.jet (p:ℂ) k (v/z) (conj (v/z))

theorem error (p : ℝ) (hp : 3 ≤ p) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z v : ℂ), 1 ≤ ‖z‖ → ‖z‖ ≤ 2*z.re → ‖v‖ ≤ 1 →
    ‖value p k (z+v)-approx p k z v‖ ≤ C*‖z‖^(2*(k:ℝ)+p-3) := by
  obtain ⟨D,dp,hD⟩ := LatticeRadialPolynomial.error (p:ℂ) k
  let A := smallConstantAt p+largeConstantAt p
  have sm : 0 ≤ smallConstantAt p := by unfold smallConstantAt; positivity
  have bg : 0 ≤ largeConstantAt p := by unfold largeConstantAt; positivity
  have ap : 0 ≤ A := add_nonneg sm bg
  refine ⟨(2:ℝ)^(2*k)*A+D,by positivity,?_⟩
  intro z v one cone v1
  let r := ‖z‖
  have rp : 0 < r := zero_lt_one.trans_le one
  have nz := norm_pos_iff.mp rp
  have scale : ‖v/z‖ ≤ 1/r := by rw [norm_div]; exact div_le_div_of_nonneg_right v1 rp.le
  have small := hD (v/z) (conj (v/z)) scale (by simpa using scale) ((div_le_one rp).mpr one)
  have h := LatticeAngularTaylor.all_jumps p hp z v cone rp
  have q : ‖(z+v)^(p:ℂ)-quadraticAt p z v‖ ≤ A*r^(p-3) := by
    have a := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) v1 (n:=3))
      (show 0 ≤ smallConstantAt p*r^(p-3) by positivity)
    have b := mul_le_mul_of_nonneg_left (Real.rpow_le_one (norm_nonneg v) v1 (by linarith : 0 ≤ p)) bg
    have c := mul_le_mul_of_nonneg_left (Real.one_le_rpow one (sub_nonneg.mpr hp)) bg
    change _ ≤ smallConstantAt p*r^(p-3)*‖v‖^3+largeConstantAt p*‖v‖^p at h
    dsimp only [A]; linarith only [h,a,b,c]
  let c := (Complex.normSq (z+v):ℂ)^k
  have cn : ‖c‖ ≤ ((2:ℝ)*r)^(2*k) := by
    dsimp [c]; rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ..).trans (by linarith only [v1,one,show r=‖z‖ from rfl])) _
  have main : ‖value p k z‖ = r^(2*k)*r^p := by
    dsimp [value]; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul,Complex.norm_cpow_real]
  have eq : value p k (z+v)-approx p k z v =
      c*((z+v)^(p:ℂ)-quadraticAt p z v)+value p k z*
        (LatticeRadialPolynomial.product (p:ℂ) k (v/z) (conj (v/z))-
          LatticeRadialPolynomial.jet (p:ℂ) k (v/z) (conj (v/z))) := by
    have f := LatticeAngularRescale.rescale p k z v nz
    change c*quadraticAt p z v=value p k z*_ at f
    unfold approx; change c*_ - _ = _
    rw [mul_sub,mul_sub,←f]; ring
  rw [eq]; apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,main]
  apply (add_le_add (mul_le_mul cn q (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left small (by positivity))).trans_eq
  have sc : r^(2*(k:ℝ)+p-3)=r^(2*k)*r^p/r^3 := by
    rw [Real.rpow_sub rp,Real.rpow_add rp,Real.rpow_ofNat,←Real.rpow_natCast r (2*k)]
    push_cast; rfl
  rw [sc,Real.rpow_sub rp,Real.rpow_ofNat,mul_pow]
  field_simp
end LatticeMixedJet

end

section
namespace LatticeMixedDrift
open Real Complex LatticeDiscreteProfile LatticeWalkGreen LatticeHarmonicProfile LatticeMixedJet LatticeRadialJet
open LatticeAngularDrift (exponent profileAt wall)
open scoped ComplexConjugate
noncomputable def radial (j k : ℕ) (x : Site) := (value (exponent j) k (z x)).im
noncomputable def factor (j k : ℕ) : ℝ := (k+1:ℝ)*(exponent j+(k+1:ℝ))/2

lemma mean (j k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    average (approx (exponent j) (k+1) z) = value (exponent j) (k+1) z+(factor j k:ℂ)*value (exponent j) k z := by
  have linear (m : ℂ) (f : ℂ → ℂ) : average (fun v => m*f v)=m*average f := by unfold average; ring
  unfold approx; rw [linear,LatticeRadialJetAverage.mean,Complex.mul_conj]
  have nz : (Complex.normSq z:ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hz).ne'
  dsimp only [value,factor]; push_cast; rw [pow_succ]; field_simp

lemma radial_step (j k : ℕ) (x : Site) : T (radial j k) x = (average (fun v => value (exponent j) k (z x+v))).im := by
  have add (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
    apply Complex.ext <;> simp [point] <;> ring
  have repr (w : ℂ) : (value (exponent j) k w).im=Complex.normSq w^k*profileAt j w := by
    simp [value,←Complex.ofReal_pow,Complex.mul_im,profileAt]
  let F (w : ℂ) := (value (exponent j) k w).im
  have left (b : ℝ) (hb : 0 ≤ b) : F (point 0 b)=0 := by simp [F,repr,wall j (wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : F (point a 0)=0 := by simp [F,repr,wall j (wall_values ha).1]
  obtain ⟨i,l⟩ := x
  simp only [average,Complex.add_im,Complex.div_ofNat_im]
  change T (fun y => F (z y)) (i,l)=F (z (i,l)+up)/4+F (z (i,l)+down)/4+F (z (i,l)+leftStep)/2
  dsimp only [T,z,up,down,leftStep,Prod.fst,Prod.snd]; rw [add,add,add]
  cases i <;> cases l <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [left,right]

theorem drift (j k : ℕ) (jq : 3 ≤ exponent j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
    |T (radial j (k+1)) x-radial j (k+1) x-factor j k*radial j k x| ≤ C*(LatticeRadialDrift.size x)^(2*((k:ℝ)+1)+exponent j-3) := by
  obtain ⟨C,cp,err⟩ := LatticeMixedJet.error (exponent j) jq (k+1)
  refine ⟨C,cp,?_⟩; intro x
  let Z := z x
  have cone : ‖Z‖ ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ ‖Z‖ := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : ‖Z‖ ≤ LatticeRadialDrift.size x := by
    change _ ≤ 2 * ((((x.1:ℝ)+1) + ((x.2:ℝ)+1)) / 2) at cone
    dsimp [LatticeRadialDrift.size]; linarith
  let e (v : ℂ) := (value (exponent j) (k+1) (Z+v)-approx (exponent j) (k+1) Z v).im
  have b (v : ℂ) (hv : ‖v‖ ≤ 1) : |e v| ≤ C*‖Z‖^(2*((k:ℝ)+1)+exponent j-3) := (Complex.abs_im_le_norm _).trans (by simpa only [Nat.cast_succ] using err Z v one cone hv)
  have defeq : T (radial j (k+1)) x - radial j (k+1) x - factor j k*radial j k x = e up/4+e down/4+e leftStep/2 := by
    have μ := congrArg Complex.im (mean j k Z (norm_pos_iff.mp (zero_lt_one.trans_le one)))
    simp only [average,Complex.add_im,Complex.div_ofNat_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at μ
    rw [radial_step]; simp only [radial,average,Complex.add_im,Complex.div_ofNat_im,e,Complex.sub_im]
    dsimp only [Z] at μ ⊢; linarith only [μ]
  rw [defeq]
  have a := abs_add_le (e up/4+e down/4) (e leftStep/2)
  have d := abs_add_le (e up/4) (e down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg Z) hi (by linarith [Nat.cast_nonneg k (α:=ℝ)] : 0 ≤ 2*((k:ℝ)+1)+exponent j-3)) cp)
  linarith only [a,d,b up LatticeRadialRecursion.units.1,b down LatticeRadialRecursion.units.2.1,b leftStep LatticeRadialRecursion.units.2.2]
end LatticeMixedDrift

end

section
namespace LatticeMixedModes
open Real Complex Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeAngularDrift LatticeAngularSummation
open LatticeAngularModes (angular)
open LatticeMixedDrift (radial factor)
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem killed (j : ℕ) (hj : 1 ≤ j) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => iter n (radial (j+1) k) x/(n:ℝ)^((k:ℝ)+exponent j/2)) atTop (𝓝 0) := by
  have sp : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  induction k with
  | zero =>
    have eq : radial (j+1) 0 = mode (j+1) := by funext y; simp [radial,LatticeMixedJet.value,mode,profileAt]
    simpa only [eq,Nat.cast_zero,zero_add] using LatticeAngularModes.killed j hj x
  | succ k ih =>
    let f := radial (j+1) (k+1)
    let g := radial (j+1) k
    let c := factor (j+1) k
    let b := (k:ℝ)+exponent j/2
    let e (y : Site) := T f y-f y-c*g y
    have bn : 0 ≤ b := by dsimp [b]; positivity
    obtain ⟨C,_,bd⟩ := LatticeMixedDrift.drift (j+1) k (by rw [succ]; linarith [order_bounds.1])
    have small := field_negligible (q:=2*((k:ℝ)+1)+exponent (j+1)-3) (β:=b)
      (by rw [succ]; linarith [order_bounds.1,Nat.cast_nonneg k (α:=ℝ)]) bn
      (by rw [succ]; dsimp [b]; linarith) (f:=e) bd x
    have eq : T f=fun y => (f y+c*g y)+e y := by funext y; dsimp [e]; ring
    have d : Tendsto (fun n : ℕ => (iter (n+1) f x-iter n f x)/(n:ℝ)^b) atTop (𝓝 0) := by
      have l := (ih.const_mul c).add small
      simp only [mul_zero,zero_add] at l
      apply l.congr; intro n
      rw [←congrFun (iterate_step n f) x,eq,iter_add,iter_add,iter_smul]
      dsimp [b,g]; ring
    simpa only [Nat.cast_succ,show b+1=(k:ℝ)+1+exponent j/2 by dsimp [b]; ring] using sum_small (f:=fun n => iter n f x) bn d

theorem doob {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => iter n (fun y => H y*(Complex.normSq (z y)^k*angular j y)) x/
      (n:ℝ)^((k:ℝ)+exponent j/2)/H x) atTop (𝓝 0) := by
  obtain ⟨_,D,dp,bd⟩ := hm
  let e (y : Site) := (H y-u y)*(Complex.normSq (z y)^k*angular j y)
  have sig : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  let q := 3+(2*(k:ℝ)+exponent j)
  have err (y : Site) : |e y| ≤ (12*D*(j+1:ℝ))*LatticeRadialDrift.size y^q := by
    obtain ⟨i,l⟩ := y
    let s := LatticeRadialDrift.size (i,l)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    have b := (bd (i,l)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound false i l) dp)
    change |H (i,l)-u (i,l)| ≤ D*(12*s^3) at b
    have sm : ‖z (i,l)‖ ≤ s := by
      have v := point_margin (show (0:ℝ) ≤ i+1 by positivity) (show (0:ℝ) ≤ l+1 by positivity)
      change ‖z (i,l)‖ ≤ 2 * (((i : ℝ) + 1 + ((l : ℝ) + 1)) / 2) at v
      dsimp [s,LatticeRadialDrift.size]; linarith
    have pr := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sm (2*k)) (LatticeAngularModes.bound j (i,l)) (abs_nonneg _) (pow_nonneg sp.le _)
    have h := mul_le_mul b pr (mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _)) (by positivity)
    dsimp only [e]; rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),Complex.normSq_eq_norm_sq,←pow_mul]
    change _ ≤ _*s^q
    dsimp only [q]; rw [Real.rpow_add sp,Real.rpow_ofNat,Real.rpow_add sp,
      show s^(2*(k:ℝ))=s^(2*k) by rw [←Real.rpow_natCast s (2*k)]; push_cast; rfl]
    change _ ≤ _ * (s^3*(s^(2*k)*s^(exponent j)))
    change _ ≤ D*(12*s^3)*(s^(2*k)*((j+1:ℝ)*s^(exponent j))) at h
    linarith only [h]
  let b := (k:ℝ)+exponent j/2
  have small := field_negligible (q:=q) (β:=b) (by dsimp [q]; positivity) (by dsimp [b]; positivity)
    (by dsimp [q,b]; linarith [order_bounds.1]) err x
  have eq : (fun y => H y*(Complex.normSq (z y)^k*angular j y)) = fun y => e y+radial (j+1) k y := by
    funext y; have up : 0 < u y := positive_inside (by positivity) (by positivity)
    have repr : radial (j+1) k y=Complex.normSq (z y)^k*mode (j+1) y := by
      simp [radial,LatticeMixedJet.value,mode,profileAt,←Complex.ofReal_pow,Complex.mul_im]
    rw [repr]; dsimp only [e,angular]; field_simp [up.ne']; ring
  simp_rw [eq,iter_add,add_div]
  simpa [add_div,b] using (small.add (killed j hj x k)).div_const (H x)
end LatticeMixedModes

end

section
namespace LatticeReverseJumps
open Real Complex LatticeDiscreteProfile LatticeDualCoordinates LatticeHarmonicProfile
open scoped ComplexConjugate
noncomputable def avg (s : ℝ) (f : ℂ → ℂ) : ℂ := f (-up)/4+f (revDown s)/4+f (revLeft s)/2
noncomputable def traceError (s : ℝ) : ℂ :=
  (s:ℂ)*((leftStep-down+conj (leftStep-down))/16+3*s/128)

theorem trace (s : ℝ) : avg s (fun v => v*conj v)=1/2+traceError s := by
  have h := LatticeRadialJetAverage.moments.2.2
  dsimp only [LatticeRadialJet.average] at h
  simp only [avg,revDown,revLeft,traceError,map_neg,map_add,map_sub,map_div₀,map_ofNat,conj_ofReal]
  linear_combination h

theorem trace_bound (j : ℕ) :
    ‖traceError (parityTerm j)‖ ≤ (1/2:ℝ)^j*(‖leftStep-down+conj (leftStep-down)‖/16+3/128) := by
  unfold traceError; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,parity_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le ..).trans
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  linarith only [parity_le j]

theorem units (j : ℕ) : ‖-up‖ ≤ 1 ∧ ‖revDown (parityTerm j)‖ ≤ 1 ∧ ‖revLeft (parityTerm j)‖ ≤ 1 := by
  let s := parityTerm j
  have hi : s ≤ 1 := (abs_le.mp (parity_le j)).2
  have lo : -(1/2:ℝ) ≤ s := by
    cases j with
    | zero => norm_num [s,parityTerm]
    | succ n =>
      have v := (abs_le.mp (parity_le n)).2
      change -(1/2:ℝ) ≤ (-1/2:ℝ)^(n+1)
      rw [pow_succ]; change -(1/2:ℝ) ≤ parityTerm n*(-1/2); linarith
  have sq (v : ℂ) (b : Complex.normSq v ≤ 1) : ‖v‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at b; nlinarith [norm_nonneg v]
  refine ⟨by simpa using LatticeRadialRecursion.units.1,sq _ ?_,sq _ ?_⟩
  · change Complex.normSq (revDown s) ≤ 1
    have h : (-1/2+s/4)^2 ≤ (5/8:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ 5/8+(-1/2+s/4) by linarith) (show 0 ≤ 5/8-(-1/2+s/4) by linarith)]
    simp [revDown,down,point,Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  · change Complex.normSq (revLeft s) ≤ 1
    simp [revLeft,leftStep,point,Complex.normSq_apply]
    nlinarith [mul_nonneg (show 0 ≤ 1-(1/2-s/8) by linarith) (show 0 ≤ 1+(1/2-s/8) by linarith)]
end LatticeReverseJumps

end

section
namespace LatticeReverseJetMean
open Real Complex LatticeReverseJumps LatticeDualCoordinates LatticeDiscreteProfile LatticeRadialJet
open scoped ComplexConjugate
noncomputable def ca (p : ℂ) (k : ℕ) := (p+k)*(p+k-1)/2
noncomputable def cb (p : ℂ) (k : ℕ) := (k:ℂ)*(p+k)
noncomputable def cc (k : ℕ) := (k:ℂ)*(k-1)/2
noncomputable def delta (s : ℝ) (p : ℂ) (k : ℕ) (z : ℂ) :=
  ca p k*(z⁻¹)^2*second s + cc k*((conj z)⁻¹)^2*conj (second s)+
    cb p k*z⁻¹*(conj z)⁻¹*traceError s

lemma mean (s : ℝ) (p : ℂ) (k : ℕ) (z : ℂ) :
    avg s (fun v => LatticeRadialPolynomial.jet p k (v/z) (conj (v/z))) =
    average (fun v => LatticeRadialPolynomial.jet p k (v/z) (conj (v/z)))+delta s p k z := by
  rw [LatticeRadialJetAverage.mean]
  have u := (corrected_moments s).1
  have v := (corrected_moments s).2
  have w := trace s
  have cu := congrArg (conj : ℂ → ℂ) u
  have cv := congrArg (conj : ℂ → ℂ) v
  simp only [avg,id_eq,map_add,map_div₀,map_ofNat,map_pow,map_zero] at u v w cu cv
  simp only [delta,ca,cb,cc,avg,LatticeRadialPolynomial.jet,LatticeRadialPolynomial.linear,LatticeRadialPolynomial.second,
    map_mul,map_inv₀,div_eq_mul_inv,mul_inv_rev] at *
  linear_combination ((p+k)*z⁻¹)*u + ((k:ℂ)*(conj z)⁻¹)*cu +
    ((p+k)*(p+k-1)/2*(z⁻¹)^2)*v + ((k:ℂ)*(k-1)/2*((conj z)⁻¹)^2)*cv +
    ((k:ℂ)*(p+k)*z⁻¹*(conj z)⁻¹)*w

theorem bound (p : ℂ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j z,
    ‖delta (parityTerm j) p k z‖ ≤ C*((1/2:ℝ)^j)/‖z‖^2 := by
  let D := ‖leftStep-down‖/8+3/128
  let E := ‖leftStep-down+conj (leftStep-down)‖/16+3/128
  refine ⟨‖ca p k‖*D+‖cc k‖*D+‖cb p k‖*E,by dsimp [D,E]; positivity,?_⟩
  intro j z
  let s := parityTerm j
  have v : ‖second s‖ ≤ (1/2:ℝ)^j*D := second_bound j
  have w : ‖traceError s‖ ≤ (1/2:ℝ)^j*E := trace_bound j
  have a := mul_le_mul_of_nonneg_left v (show 0 ≤ ‖ca p k‖*(‖z‖⁻¹)^2 by positivity)
  have b := mul_le_mul_of_nonneg_left v (show 0 ≤ ‖cc k‖*(‖z‖⁻¹)^2 by positivity)
  have c := mul_le_mul_of_nonneg_left w (show 0 ≤ ‖cb p k‖*‖z‖⁻¹*‖z‖⁻¹ by positivity)
  have h := (norm_add_le (ca p k*z⁻¹^2*second s+cc k*(conj z)⁻¹^2*conj (second s)) (cb p k*z⁻¹*(conj z)⁻¹*traceError s)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_mul,norm_pow,norm_inv,RCLike.norm_conj] at h
  apply h.trans
  simp only [div_eq_mul_inv,←inv_pow]
  linarith only [a,b,c]
end LatticeReverseJetMean

end

section
namespace LatticeReverseOccupation
open Filter Finset LatticeDualBarrier LatticeDualGreen LatticeWalkGreen
open scoped Topology
lemma powmono (n : ℕ) : Monotone (op^n) := by
  induction n with
  | zero => intro f g h; simpa using h
  | succ n ih => rw [pow_succ']; exact monotone_op.comp ih
lemma finite (n : ℕ) (x : Site) :
    (∑ k ∈ range n, (op^k) Wdual x)+(op^n) Vdual x ≤ Vdual x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := powmono n (show Wdual+op Vdual ≤ Vdual from loss) x
    rw [map_add,Pi.add_apply] at b
    rw [sum_range_succ,pow_succ]
    change _ + (op^n) (op Vdual) x ≤ _
    linarith
theorem green (x : Site) : Summable (fun n : ℕ => (op^n) Wdual x) ∧
    ∀ n, (∑ k ∈ range n, (op^k) Wdual x) ≤ Vdual x := by
  have pos (n : ℕ) {f : LatticeWalkGreen.Field} (hn : 0 ≤ f) : 0 ≤ (op^n) f := by simpa using powmono n hn
  have bound (n : ℕ) := (le_add_of_nonneg_right (show 0 ≤ (op^n) Vdual x from pos n barrier_nn x)).trans (finite n x)
  exact ⟨summable_of_sum_range_le (fun n => pos n (fun y => zero_le_one.trans (cost_one y)) x) bound,bound⟩
end LatticeReverseOccupation

end

section
namespace LatticeReverseLift
open LatticeWalkGreen LatticeDualGreen LatticeHarmonicLift LatticeDualBarrier
theorem lift_power (f : LatticeWalkGreen.Field) (n : ℕ) :
    LatticeStripStop.power LatticeTiltBarrier.good true (lift f) n=lift ((op^n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x; rw [pow_succ']
    change (if LatticeTiltBarrier.good x then LatticeTiltBarrier.free true _ x else 0)=_
    rw [ih]
    change LatticeTiltBarrier.Q true (lift ((op^n) f)) x=lift (op ((op^n) f)) x
    by_cases hx : LatticeTiltBarrier.good x
    · obtain ⟨i,j⟩ := x; obtain ⟨a,b⟩ := hx
      lift i to ℕ using a; lift j to ℕ using b
      rw [LatticeCanonicalHarmonics.step]; simp [lift,LatticeTiltBarrier.good,LatticeCanonicalHarmonics.operator,op]
    · simp [LatticeTiltBarrier.Q,lift,hx]
lemma cost_bound (y : Site) : Wdual y ≤ 5*(LatticeRadialDrift.size y)^2 := by
  let a := (y.1:ℝ)+1
  let b := (y.2:ℝ)+2
  let s := LatticeRadialDrift.size y
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have sp : 1 ≤ s := by dsimp [s,LatticeRadialDrift.size]; linarith [Nat.cast_nonneg (α:=ℝ) y.1,Nat.cast_nonneg (α:=ℝ) y.2]
  have a1 : a ≤ s := by dsimp [s,a,LatticeRadialDrift.size]; linarith [Nat.cast_nonneg y.2 (α:=ℝ)]
  have b1 : b ≤ s := by dsimp [s,b,LatticeRadialDrift.size]; linarith [Nat.cast_nonneg y.1 (α:=ℝ)]
  have t := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=y.2+2)) (show 0 ≤ a^2/2+3*a/2+5/4 by positivity)
  change a+b/2-1+(1/2:ℝ)^(y.2+2)*(a^2/2+3*a/2+5/4) ≤ 5*s^2
  nlinarith [pow_le_pow_left₀ an a1 2,mul_le_mul_of_nonneg_left sp (zero_le_one.trans sp)]
end LatticeReverseLift

end

section
namespace LatticeOccupationSummation
open Filter Finset Real
open scoped Topology

theorem negligible {u v e : ℕ → ℝ} {A B α β : ℝ} (ap : 0 ≤ A) (an : 0 ≤ α) (gap : α < β)
    (b1 : 1 ≤ β) (vn : ∀ k,0 ≤ v k) (mass : ∀ n,(∑ k ∈ range n,v k) ≤ B)
    (small : Tendsto e atTop (𝓝 0))
    (bd : ∀ᶠ n : ℕ in atTop, |u n| ≤ A*(n:ℝ)^α*v n+e n) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n,u k)/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp bd
  let w (k : ℕ) := if N ≤ k then |e k| else |u k|
  have wl : Tendsto w atTop (𝓝 0) := by
    apply (show Tendsto (fun n => |e n|) atTop (𝓝 0) by simpa using small.abs).congr'
    filter_upwards [eventually_ge_atTop N] with k hk; simp [w,hk]
  have ub (n : ℕ) : |∑ k ∈ range n,u k| ≤ A*(n:ℝ)^α*B+∑ k ∈ range n,w k := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have step (k : ℕ) (hk : k ∈ range n) : |u k| ≤ (A*(n:ℝ)^α)*v k+w k := by
      have np : 0 ≤ A*(n:ℝ)^α*v k := mul_nonneg (by positivity) (vn _)
      by_cases nk : N ≤ k
      · have inc := Real.rpow_le_rpow (Nat.cast_nonneg k) (show (k:ℝ) ≤ n by exact_mod_cast (mem_range.mp hk).le) an
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inc ap) (vn k)
        dsimp only [w]; rw [if_pos nk]; linarith only [hN k nk,h,le_abs_self (e k)]
      · simp [w,nk,np]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (mass n) (by positivity : 0 ≤ A*(n:ℝ)^α)) le_rfl
  have l₁ : Tendsto (fun n : ℕ => A*B*(n:ℝ)^(-(β-α))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr gap)).comp tendsto_natCast_atTop_atTop).const_mul (A*B)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) _ (by simpa only [zero_add] using l₁.add wl.cesaro)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le n1
  have pp := Real.rpow_pos_of_pos np β
  have h : A*(n:ℝ)^α*B/(n:ℝ)^β=A*B*(n:ℝ)^(-(β-α)) := by
    rw [neg_sub,Real.rpow_sub np]; ring
  have cmp : (n:ℝ) ≤ (n:ℝ)^β := by simpa using Real.rpow_le_rpow_of_exponent_le n1 b1
  have wn (k : ℕ) : 0 ≤ w k := by dsimp [w]; split <;> exact abs_nonneg _
  have t := div_le_div_of_nonneg_right (ub n) pp.le
  rw [add_div,h] at t
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pp]
  apply t.trans; apply add_le_add le_rfl
  simpa only [div_eq_inv_mul] using div_le_div_of_nonneg_left (Finset.sum_nonneg (s:=range n) (fun k _ => wn k)) np cmp
end LatticeOccupationSummation

end

section
namespace LatticeReverseBoundarySum
open Real Filter Finset LatticeDualGreen LatticeDualBarrier LatticeHarmonicLift LatticeReverseLift
open LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticePolynomialTails LatticeFifthMoment
open scoped Topology
lemma positive (f : LatticeWalkGreen.Field) (h : 0 ≤ f) (n : ℕ) : 0 ≤ (op^n) f := by
  simpa using LatticeReverseOccupation.powmono n h
theorem weighted {f : LatticeWalkGreen.Field} {q β C : ℝ} (qn : 0 ≤ q) (b1 : 1 ≤ β) (gap : q/2 < β) (cp : 0 ≤ C)
    (bd : ∀ y, |f y| ≤ C*Wdual y*LatticeRadialDrift.size y^q) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n,(op^k) f x)/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  have gx : good X := by simp [X,good]
  obtain ⟨m,hm⟩ := exists_nat_ge (2+q)
  let e := (β-q/2)/(2*(q+1))
  have ep : 0 < e := div_pos (sub_pos.mpr gap) (by linarith)
  let α := (1/2+e)*q
  have an : 0 ≤ α := by dsimp [α]; positivity
  have ag : α < β := by
    have eq : e*(2*(q+1))=β-q/2 := div_mul_cancel₀ _ (by linarith)
    dsimp [α]; nlinarith
  let A := (((m:ℝ)+2)*8)^q
  let J := 5*C*((1+level X)^m*Real.exp (level X))
  have ap : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨_,mass⟩ := LatticeReverseOccupation.green (i,j)
  apply LatticeOccupationSummation.negligible (A:=C*A) (α:=α) (e:=fun n : ℕ => J/n)
    (mul_nonneg cp ap) an ag b1 (fun k => positive Wdual (fun y => zero_le_one.trans (cost_one y)) k _) mass
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [LatticeSurvivalLower.log_ready,LatticeRadialTail.cutoff_le ep,eventually_ge_atTop 4] with n logn cn hn
  let R := LatticePolynomialTails.radius m n
  have rp : 0 ≤ R := by dsimp [R,LatticePolynomialTails.radius,cutoff]; positivity
  have np : 0 < (n:ℝ) := by positivity
  have npow : 0 ≤ (n:ℝ)^α := Real.rpow_nonneg np.le _
  have rad : R ≤ ((m:ℝ)+2)*8*(n:ℝ)^(1/2+e) := by
    dsimp only [R,LatticePolynomialTails.radius]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cn (by positivity)
  have scale : R^q ≤ A*(n:ℝ)^α := by
    apply (Real.rpow_le_rpow rp rad qn).trans_eq
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul np.le]
  let K := C*A*(n:ℝ)^α
  have kn : 0 ≤ K := by dsimp [K]; positivity
  let outer := beyond R (moment m)
  have pt (y : LatticeTiltBarrier.Site) :
      |lift f y| ≤ K*lift Wdual y+5*C*outer y := by
    by_cases gy : good y
    · obtain ⟨a,b⟩ := y; obtain ⟨ha,hb⟩ := gy; lift a to ℕ using ha; lift b to ℕ using hb
      let Y : LatticeTiltBarrier.Site := ((a:ℤ),(b:ℤ))
      let s := LatticeRadialDrift.size (a,b)
      have ge : good Y := by simp [Y,good]
      have leq : level Y=s := by dsimp [Y,s,level,LatticeRadialDrift.size]; push_cast; ring
      have s1 : (1:ℝ) ≤ s := leq ▸ LatticeHarmonicLift.size_pos ge
      have sn := zero_le_one.trans s1
      have wn := zero_le_one.trans (cost_one (a,b))
      have z := bd (a,b)
      change |lift f Y| ≤ K*lift Wdual Y + 5*C*beyond R (moment m) Y
      have lf (g : LatticeWalkGreen.Field) : lift g Y = g (a,b) := by simp [lift,Y,good]
      rw [lf,lf]; by_cases low : s ≤ R
      · have pow := (Real.rpow_le_rpow sn low qn).trans scale
        have u := mul_le_mul_of_nonneg_left pow (mul_nonneg cp wn)
        simp [beyond,ge,leq,not_lt.mpr low]
        dsimp only [K]; change |f (a,b)| ≤ C*Wdual (a,b)*s^q at z; linarith only [z,u]
      · have upper := (cost_bound (a,b))
        have eq : s^2*s^q=s^(2+q) := by rw [Real.rpow_add (zero_lt_one.trans_le s1),Real.rpow_ofNat]
        have dom := Real.rpow_le_rpow_of_exponent_le s1 hm
        rw [Real.rpow_natCast] at dom
        have u := mul_le_mul_of_nonneg_right upper (Real.rpow_nonneg sn q)
        change Wdual (a,b)*s^q ≤ 5*s^2*s^q at u
        rw [mul_assoc,eq] at u
        have cv := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left dom (by norm_num))) cp
        simp only [beyond,ge,leq,lt_of_not_ge low,and_self,if_true,moment]
        change |f (a,b)| ≤ C*Wdual (a,b)*s^q at z
        linarith only [cv,z,mul_nonneg kn wn]
    · simp [lift,gy,outer,beyond]
  let g : LatticeTiltBarrier.Site → ℝ := fun y => K*lift Wdual y+5*C*outer y
  have lo := power_mono good true (f:=fun y => (-1)*g y) (g:=lift f) (fun y => by simpa only [neg_one_mul] using (abs_le.mp (pt y)).1) n X
  have hi := power_mono good true (g:=g) (fun y => (abs_le.mp (pt y)).2) n X
  have f_eq (v : LatticeWalkGreen.Field) : power good true (lift v) n X = (op^n) v (i,j) := by
    rw [lift_power]; simp [lift,X,good]
  rw [power_scale,neg_one_mul,f_eq] at lo
  rw [f_eq] at hi
  have g_eq : power good true g n X=K*((op^n) Wdual (i,j))+5*C*power good true outer n X := by
    dsimp only [g]; rw [power_add,power_scale,power_scale,f_eq]
  rw [g_eq] at lo hi
  have t := mul_le_mul_of_nonneg_left (far true X gx m n (by omega) logn) (show 0 ≤ 5*C by positivity)
  apply (abs_le.mpr ⟨lo,hi⟩).trans; dsimp only [K,J,outer,R] at *; rw [← mul_div_assoc] at t; exact add_le_add_right t _
end LatticeReverseBoundarySum

end

section
namespace LatticeReverseMixedStep
open Real Complex LatticeWalkGreen LatticeHarmonicProfile LatticeDualCoordinates LatticeDualBarrier
open LatticeMixedJet LatticeReverseJumps LatticeAngularDrift LatticeRadialJet
open LatticeDiscreteProfile (up down leftStep)
open LatticeDualGeometry (z geom)
open LatticeReverseJetMean (delta)
open scoped ComplexConjugate
noncomputable def radial (j k : ℕ) (x : Site) := (value (exponent j) k (z x)).im
noncomputable def smooth (j k : ℕ) (x : Site) :=
  (avg (parityTerm x.2) (fun v => value (exponent j) k (z x+v)-approx (exponent j) k (z x) v)).im
noncomputable def boundary (j k : ℕ) (x : Site) :=
  (value (exponent j) k (z x)*delta (parityTerm x.2) (exponent j) k (z x)).im
noncomputable def ideal (j k : ℕ) (x : Site) := (average (approx (exponent j) k (z x))).im

private theorem steps (F : ℂ → ℝ) (left : ∀ b, 0 ≤ b → F (point 0 b)=0)
    (right : ∀ a, 0 ≤ a → F (point a 0)=0) (x : Site) :
    R (fun y => F (z y)) x=F (z x-up)/4+F (z x+revDown (parityTerm x.2))/4+
      F (z x+revLeft (parityTerm x.2))/2 := by
  rcases x with ⟨i,j⟩
  have west : z (i,j)-up=point (i:ℝ) (ordinate j) := by
    apply Complex.ext <;> simp [z,up,point] <;> ring
  have south : z (i,j)+revDown (parityTerm j)=point ((i:ℝ)+2) (reverseSouth j) := by
    have e := south_diff j
    apply Complex.ext <;> simp [z,revDown,down,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> linarith
  have north : z (i,j)+revLeft (parityTerm j)=point ((i:ℝ)+1) (ordinate (j+1)) := by
    have e := north_diff j
    apply Complex.ext <;> simp [z,revLeft,leftStep,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> linarith
  dsimp only [R,Prod.fst,Prod.snd]
  rw [west,south,north]
  have posj : 0 ≤ ordinate j := by linarith [ordinate_pos j,Nat.cast_nonneg (α:=ℝ) j]
  have hw : (if i=0 then 0 else F (z (i-1,j)))=F (point (i:ℝ) (ordinate j)) := by
    cases i with
    | zero => simp [left _ posj]
    | succ i => simp [z]
  have hs : (if 2 ≤ j then F (z (i+1,j-2)) else 0)=F (point ((i:ℝ)+2) (reverseSouth j)) := by
    by_cases h : 2 ≤ j
    · norm_num [z,reverseSouth,h,Nat.cast_add,add_assoc]
    · simp [reverseSouth,h,right _ (by positivity : 0 ≤ (i:ℝ)+2)]
  rw [hw,hs]
  rfl

theorem drift (j k : ℕ) (x : Site) : R (radial j k) x = ideal j k x+smooth j k x+boundary j k x := by
  let F (w : ℂ) := (value (exponent j) k w).im
  have repr (w : ℂ) : F w=Complex.normSq w^k*profileAt j w := by
    simp [F,value,←Complex.ofReal_pow,Complex.mul_im,profileAt]
  have left (b : ℝ) (hb : 0 ≤ b) : F (point 0 b)=0 := by simp [repr,wall j (wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : F (point a 0)=0 := by simp [repr,wall j (wall_values ha).1]
  have eq := steps F left right x
  let s := parityTerm x.2
  let Z := z x
  let p := exponent j
  have lin (m : ℂ) (f : ℂ → ℂ) : avg s (fun v => m*f v)=m*avg s f := by unfold avg; ring
  have lin' (m : ℂ) (f : ℂ → ℂ) : average (fun v => m*f v)=m*average f := by unfold average; ring
  have iden : avg s (approx p k Z)=average (approx p k Z)+value p k Z*delta s p k Z := by
    unfold approx; rw [lin,lin',LatticeReverseJetMean.mean,mul_add]
  have μ := congrArg Complex.im iden
  dsimp only [avg,Complex.add_im,Complex.div_ofNat_im,Z,s,p] at μ
  change R (fun y => F (z y)) x = _
  rw [eq]
  simp only [ideal,smooth,boundary,avg,Complex.add_im,Complex.div_ofNat_im,Complex.sub_im,Complex.neg_im,F,sub_eq_add_neg] at *
  linarith only [μ]

theorem size_bound (x : Site) : ‖z x‖ ≤ LatticeRadialDrift.size x := by
  have h := (geom x).2.1
  change ‖z x‖ ≤ 2*((((x.1:ℝ)+1)+ordinate x.2)/2) at h
  unfold LatticeRadialDrift.size; linarith [LatticeDualGeometry.ordinate_upper x.2]

theorem smooth_bound (j k : ℕ) (hp : 3 ≤ exponent j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, |smooth j k x| ≤ C*LatticeRadialDrift.size x^(2*(k:ℝ)+exponent j-3) := by
  obtain ⟨C,cp,err⟩ := LatticeMixedJet.error (exponent j) hp k
  refine ⟨C,cp,?_⟩; intro x
  let s := parityTerm x.2
  let e (v : ℂ) := (value (exponent j) k (z x+v)-approx (exponent j) k (z x) v).im
  have b (v : ℂ) (hv : ‖v‖ ≤ 1) : |e v| ≤ C*‖z x‖^(2*(k:ℝ)+exponent j-3) :=
    (Complex.abs_im_le_norm _).trans (err _ _ (geom x).1 (geom x).2.1 hv)
  have a := abs_add_le (e (-up)/4+e (revDown s)/4) (e (revLeft s)/2)
  have d := abs_add_le (e (-up)/4) (e (revDown s)/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  simp only [smooth,avg,Complex.add_im,Complex.div_ofNat_im]
  change |e (-up)/4+e (revDown s)/4+e (revLeft s)/2| ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (size_bound x)
    (by linarith [Nat.cast_nonneg k (α:=ℝ)] : 0 ≤ 2*(k:ℝ)+exponent j-3)) cp)
  have u := units x.2
  linarith only [a,d,b _ u.1,b _ u.2.1,b _ u.2.2]

end LatticeReverseMixedStep

end

section
namespace LatticeReverseGrowth
open Real Filter Finset LatticeWalkGreen LatticeHarmonicProfile LatticeHarmonicLift LatticeDualGreen
open scoped Topology
lemma field_negligible {q β : ℝ} (qn : 0 ≤ q) (bn : 0 ≤ β) (gap : q < 2*β+order) {f : LatticeWalkGreen.Field} {C : ℝ}
    (bd : ∀ y, |f y| ≤ C*(LatticeRadialDrift.size y)^q) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => ((op^n) f) x/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good true
  have bound (y) : |lift f y| ≤ C*LatticeFractionalGrowth.weight q y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFractionalGrowth.weight,LatticeRadialDrift.size,LatticeGaussian.level] using bd (a,b)
    · simp [lift,gy,LatticeFractionalGrowth.weight]
  have ab (n : ℕ) : |((op^n) f) (i,j)| ≤ C*P (LatticeFractionalGrowth.weight q) n X := by
    have a (y) : (-C)*LatticeFractionalGrowth.weight q y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good true a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good true (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,LatticeReverseLift.lift_power] at lo hi
    have eq : lift (((op^n) f)) X=((op^n) f) (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeFractionalGrowth.negligible true X (by simp [X,LatticeTiltBarrier.good]) qn bn gap).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n (α:=ℝ)) β),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (by positivity)

theorem sum_smooth {q β : ℝ} (qn : 0 ≤ q) (b1 : 1 ≤ β) (gap : q < 2*(β-1)+order)
    {f : LatticeWalkGreen.Field} {C : ℝ} (bd : ∀ y, |f y| ≤ C*LatticeRadialDrift.size y^q) (x : Site) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n,(op^k) f x)/(n:ℝ)^β) atTop (𝓝 0) := by
  have a := field_negligible qn (sub_nonneg.mpr b1) gap bd x
  let S (n : ℕ) := ∑ k ∈ range n,(op^k) f x
  have d (n : ℕ) : S (n+1)-S n=(op^n) f x := by simp [S,Finset.sum_range_succ]
  have h := LatticeAngularSummation.sum_small (f:=S) (β:=β-1) (sub_nonneg.mpr b1) (by simpa only [d] using a)
  simpa only [sub_add_cancel] using h
end LatticeReverseGrowth

end

section
namespace LatticeReverseMixedError
open Real Complex Filter Finset LatticeHarmonicProfile LatticeDualBarrier LatticeDualGreen
open LatticeDualGeometry (z geom)
open LatticeWalkGreen (Site)
open LatticeMixedJet (value)
open LatticeAngularDrift (exponent)
open LatticeReverseJetMean (delta)
open LatticeDualCoordinates (parityTerm)
open LatticeReverseMixedStep
open scoped Topology

theorem wall_bound (j k : ℕ) (hq : 4 ≤ 2*(k:ℝ)+exponent j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, |boundary j k x| ≤ C*Wdual x*LatticeRadialDrift.size x^(2*(k:ℝ)+exponent j-4) := by
  obtain ⟨D,dp,err⟩ := LatticeReverseJetMean.bound (exponent j) k
  refine ⟨24*D,by positivity,?_⟩; intro x
  let r := ‖z x‖
  let q := 2*(k:ℝ)+exponent j
  let t := (1/2:ℝ)^x.2
  have rp : 0 < r := zero_lt_one.trans_le (geom x).1
  have tn : 0 ≤ t := by dsimp [t]; positivity
  have cost : t*r^2 ≤ 24*Wdual x := (geom x).2.2.2
  have wn : 0 ≤ Wdual x := by linarith [cost,mul_nonneg tn (sq_nonneg r)]
  have main : ‖value (exponent j) k (z x)‖=r^q := by
    dsimp only [q]; rw [Real.rpow_add rp,show r^(2*(k:ℝ))=r^(2*k) by rw [←Real.rpow_natCast r (2*k)]; push_cast; rfl]
    dsimp only [value,r]; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul,Complex.norm_cpow_real]
  have w := (Complex.abs_im_le_norm (value (exponent j) k (z x)*delta (parityTerm x.2) (exponent j) k (z x))).trans_eq (norm_mul ..)
  apply w.trans
  rw [main]
  apply (mul_le_mul_of_nonneg_left (err x.2 (z x)) (Real.rpow_nonneg rp.le q)).trans
  change r^q*(D*t/r^2) ≤ 24*D*Wdual x*LatticeRadialDrift.size x^(q-4)
  have split : r^q = r^(q-4)*r^4 := by
    conv_lhs => rw [show q=q-4+4 by ring,Real.rpow_add rp,Real.rpow_ofNat]
  calc
    r^q*(D*t/r^2) = (D*(t*r^2))*r^(q-4) := by rw [split]; field_simp <;> ring
    _ ≤ (D*(24*Wdual x))*LatticeRadialDrift.size x^(q-4) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left cost dp) (Real.rpow_le_rpow rp.le (size_bound x) (sub_nonneg.mpr hq)) (Real.rpow_nonneg rp.le _) (by positivity)
    _ = _ := by ring

theorem accumulated (j k : ℕ) (hp : 3 ≤ exponent j) (hq : 4 ≤ 2*(k:ℝ)+exponent j)
    (β : ℝ) (b1 : 1 ≤ β) (eq : 2*(k:ℝ)+exponent j=2*β+order) (x : Site) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n,(op^i) (fun y => smooth j k y+boundary j k y) x)/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨_,_,e⟩ := smooth_bound j k hp
  obtain ⟨_,cp,f⟩ := wall_bound j k hq
  have bulk := LatticeReverseGrowth.sum_smooth (β:=β) (by linarith : 0 ≤ 2*(k:ℝ)+exponent j-3) b1 (by linarith) e x
  have wall := LatticeReverseBoundarySum.weighted (β:=β) (sub_nonneg.mpr hq) b1 (by linarith [order_bounds.2]) cp f x
  have a := bulk.add wall
  simp only [zero_add] at a
  apply a.congr; intro n
  change _ = (∑ i ∈ range n,(op^i) (smooth j k+boundary j k) x)/(n:ℝ)^β
  simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,add_div]
end LatticeReverseMixedError

end

section
namespace LatticeReverseMoments
open Real Complex Filter Finset LatticeHarmonicProfile LatticeDualGreen LatticeDualBarrier
open LatticeWalkGreen (Site)
open LatticeDualGeometry (z u)
open LatticeAngularDrift (exponent)
open LatticeReverseMixedStep
open LatticeMixedDrift (factor)
open LatticeAllRadialMoments (coefficient)
open scoped Topology
noncomputable def err (j k : ℕ) := fun y => smooth j k y+boundary j k y
noncomputable def prefixSum (x : Site) (f : LatticeWalkGreen.Field) (n : ℕ) := ∑ i ∈ range n, (op^i) f x
lemma pref_diff (x : Site) (f : LatticeWalkGreen.Field) (n : ℕ) : prefixSum x f (n+1)-prefixSum x f n=(op^n) f x := by
  simp [prefixSum,sum_range_succ]

lemma residual (j k : ℕ) (x : Site) :
    ideal j (k+1) x = radial j (k+1) x+factor j k*radial j k x := by
  have h := congrArg Complex.im (LatticeMixedDrift.mean j k (z x) (norm_pos_iff.mp (zero_lt_one.trans_le (LatticeDualGeometry.geom x).1)))
  simpa [ideal,radial,Complex.mul_im] using h

lemma telescope {f g : LatticeWalkGreen.Field} (h : op f=f+g) (x : Site) (n : ℕ) :
    (op^n) f x=f x+prefixSum x g n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,h,map_add,Pi.add_apply,ih]
    simp [prefixSum,sum_range_succ,add_assoc]

lemma expand (j k : ℕ) (x : Site) (n : ℕ) :
    (op^n) (radial j (k+1)) x = radial j (k+1) x+factor j k*prefixSum x (radial j k) n+prefixSum x (err j (k+1)) n := by
  have h : op (radial j (k+1))=radial j (k+1)+(factor j k • radial j k+err j (k+1)) := by
    funext y; change R (radial j (k+1)) y = _
    rw [drift,residual]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,err]; ring
  rw [telescope h]
  simp [prefixSum,map_smul,Finset.mul_sum,Finset.sum_add_distrib,add_assoc]

lemma base {H : LatticeWalkGreen.Field} (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) :
    Tendsto (fun n : ℕ => (op^n) u x) atTop (𝓝 (H x)) := by
  obtain ⟨D,hD,bd⟩ := LatticeDualDrift.drift_bound
  obtain ⟨G,lim,harm,est⟩ := green_limit op monotone_op continual Vdual Wdual u barrier_nn
    (fun y => (cost_one y).trans' zero_le_one) loss hD bd
  have normal : LatticeCanonicalHarmonics.normalized true G := ⟨fun y => congrFun harm y,D,hD,est⟩
  obtain ⟨_,_,unique⟩ := LatticeCanonicalHarmonics.unique true
  have eq := (unique G normal).trans (unique H hm).symm
  simpa only [eq] using lim x

theorem radial_moments {H : LatticeWalkGreen.Field} (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => (op^n) (radial 1 k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
  have e1 : exponent 1=order := by simp [exponent]
  induction k with
  | zero =>
    have eq : radial 1 0=u := by funext y; simp [radial,LatticeMixedJet.value,e1,u,profile]
    simpa [eq,coefficient] using base hm x
  | succ k ih =>
    let P := prefixSum x (radial 1 k)
    have d : Tendsto (fun n : ℕ => (P (n+1)-P n)/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
      simpa [P,pref_diff] using ih
    have integral := (LatticeMomentSummation.integrate d).const_mul (factor 1 k)
    have wall := LatticeReverseMixedError.accumulated 1 (k+1) (by rw [e1]; linarith [order_bounds.1])
      (by rw [e1,Nat.cast_succ]; linarith [order_bounds.1,Nat.cast_nonneg k (α:=ℝ)]) (k+1:ℕ)
      (by push_cast; linarith [Nat.cast_nonneg k (α:=ℝ)]) (by rw [e1]) x
    simp only [Real.rpow_natCast] at wall
    have offset : Tendsto (fun n : ℕ => radial 1 (k+1) x/(n:ℝ)^(k+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
    have a := (offset.add integral).add wall
    simp only [zero_add,add_zero] at a
    have c : factor 1 k*(coefficient k*H x/((k:ℝ)+1))=coefficient (k+1)*H x := by
      simp only [factor,e1,coefficient]; field_simp [show (k:ℝ)+1≠0 by positivity]
    rw [c] at a
    apply a.congr; intro n
    rw [expand]
    change radial 1 (k+1) x/_ + factor 1 k*(prefixSum x (radial 1 k) n/_) + prefixSum x (err 1 (k+1)) n/_ = _
    ring
end LatticeReverseMoments

end

section
namespace LatticeReverseAngularModes
open Real Complex Filter Finset LatticeHarmonicProfile LatticeDualGreen LatticeDualBarrier
open LatticeWalkGreen (Site)
open LatticeDualGeometry (z)
open LatticeAngularDrift (exponent)
open LatticeReverseMixedStep
open LatticeReverseMoments (prefixSum pref_diff err)
open LatticeMixedDrift (factor)
open scoped Topology
lemma base_ideal (j : ℕ) (x : Site) : ideal j 0 x=radial j 0 x := by
  have lin (m : ℂ) (f : ℂ → ℂ) : LatticeRadialJet.average (fun v => m*f v)=m*LatticeRadialJet.average f := by unfold LatticeRadialJet.average; ring
  unfold ideal radial LatticeMixedJet.approx; rw [lin,LatticeRadialJetAverage.mean]; simp

theorem killed (j : ℕ) (hj : 1 ≤ j) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => (op^n) (radial (j+1) k) x/(n:ℝ)^((k:ℝ)+exponent j/2)) atTop (𝓝 0) := by
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have o : order ≤ exponent j := by dsimp [exponent]; nlinarith [order_pos]
  have suc : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  have pos : 1 ≤ exponent j/2 := by linarith [order_bounds.1]
  have hp : 3 ≤ exponent (j+1) := by linarith [order_bounds.1]
  have total (k : ℕ) := LatticeReverseMixedError.accumulated (j+1) k hp
    (by rw [suc]; linarith [order_bounds.1,Nat.cast_nonneg k (α:=ℝ)]) ((k:ℝ)+exponent j/2)
    (by linarith [Nat.cast_nonneg k (α:=ℝ)]) (by rw [suc]; ring) x
  induction k with
  | zero =>
    let f := radial (j+1) 0
    have e : op f=f+err (j+1) 0 := by
      funext y; change R (radial (j+1) 0) y=_
      rw [drift,base_ideal]; simp [f,err,add_assoc]
    have a : Tendsto (fun n : ℕ => f x/(n:ℝ)^(exponent j/2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
    have w := total 0
    simp only [Nat.cast_zero,zero_add] at w ⊢
    change Tendsto (fun n : ℕ => (op^n) f x/(n:ℝ)^(exponent j/2)) atTop (𝓝 0)
    change Tendsto (fun n : ℕ => prefixSum x (err (j+1) 0) n/(n:ℝ)^(exponent j/2)) atTop (𝓝 0) at w
    simp_rw [LatticeReverseMoments.telescope e,add_div]
    simpa only [zero_add] using a.add w
  | succ k ih =>
    let f := radial (j+1) (k+1)
    let P := prefixSum x (radial (j+1) k)
    let b := (k:ℝ)+exponent j/2
    have b0 : 0 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg k (α:=ℝ)]
    have den : ((k+1:ℕ):ℝ)+exponent j/2=b+1 := by dsimp [b]; push_cast; ring
    have d := LatticeAngularSummation.sum_small (f:=P) (β:=b) b0 (by simpa only [P,pref_diff] using ih)
    have bulk := d.const_mul (factor (j+1) k)
    have wall := total (k+1)
    rw [den] at wall ⊢
    have a : Tendsto (fun n : ℕ => f x/(n:ℝ)^(b+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
    have l := (a.add bulk).add wall
    simp only [mul_zero,zero_add] at l
    apply l.congr; intro n; rw [LatticeReverseMoments.expand]
    change f x/_ + factor (j+1) k*(P n/_) + prefixSum x (err (j+1) (k+1)) n/_ = _
    dsimp only [f,P]; ring
end LatticeReverseAngularModes

end

section
namespace LatticeReverseAngularDoob
open Real Complex Filter LatticeHarmonicProfile LatticeWalkGreen LatticeDualGreen
open LatticeDualGeometry (z u)
open LatticeAngularDrift (exponent profileAt)
open LatticeReverseMixedStep (radial)
open LatticeReverseGrowth (field_negligible)
open LatticeReverseAngularModes (killed)
open LatticeAngularModes (power_im)
open scoped Topology
lemma positive (y : Site) : 0 < u y := positive_inside (by positivity)
  (by linarith [LatticeDualCoordinates.ordinate_pos y.2,Nat.cast_nonneg (α:=ℝ) y.2])
noncomputable def mode (j : ℕ) (y : Site) := profileAt j (z y)
noncomputable def angular (j : ℕ) (y : Site) := mode (j+1) y/u y
lemma polar_form (j : ℕ) (y : Site) : angular j y =
    ‖z y‖^(exponent j)*(Real.sin ((z y).arg*exponent (j+1))/Real.sin ((z y).arg*order)) := by
  have zp : 0 < ‖z y‖ := zero_lt_one.trans_le (LatticeDualGeometry.geom y).1
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  unfold angular mode profileAt u
  rw [Complex.cpow_ofReal_im,polar,succ,Real.rpow_add zp]
  field_simp [(Real.rpow_pos_of_pos zp order).ne']
lemma bound (j : ℕ) (y : Site) : |angular j y| ≤ (j+1:ℝ)*(LatticeRadialDrift.size y)^(exponent j) := by
  let w := (z y)^(order:ℂ)
  have up : 0 < u y := positive y
  have rep : mode (j+1) y = (w^(j+1)).im := by
    unfold mode profileAt exponent; push_cast; rw [←Complex.cpow_nat_mul]; push_cast; rfl
  have hi := LatticeReverseMixedStep.size_bound y
  have transfer : ‖w‖^j ≤ (LatticeRadialDrift.size y)^(exponent j) := by
    dsimp only [w]; rw [Complex.norm_cpow_real,←Real.rpow_mul_natCast (norm_nonneg _)]
    rw [exponent,mul_comm (j:ℝ)]; exact Real.rpow_le_rpow (norm_nonneg _) hi (by positivity [order_pos])
  rw [angular,abs_div,abs_of_pos up,rep]
  apply (div_le_iff₀ up).2
  have a := power_im w j
  change |(w^(j+1)).im| ≤ _*|u y| at a
  rw [abs_of_pos up] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left transfer (by positivity)) up.le)

theorem doob {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => (op^n) (fun y => H y*(Complex.normSq (z y)^k*angular j y)) x/
      (n:ℝ)^((k:ℝ)+exponent j/2)/H x) atTop (𝓝 0) := by
  obtain ⟨_,D,dp,bd⟩ := hm
  let e (y : Site) := (H y-u y)*(Complex.normSq (z y)^k*angular j y)
  have sig : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  let q := 3+(2*(k:ℝ)+exponent j)
  have err (y : Site) : |e y| ≤ (12*D*(j+1:ℝ))*LatticeRadialDrift.size y^q := by
    obtain ⟨i,l⟩ := y
    let s := LatticeRadialDrift.size (i,l)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    have b := (bd (i,l)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound true i l) dp)
    change |H (i,l)-u (i,l)| ≤ D*(12*s^3) at b
    have sm : ‖z (i,l)‖ ≤ s := LatticeReverseMixedStep.size_bound _
    have pr := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sm (2*k)) (bound j (i,l)) (abs_nonneg _) (pow_nonneg sp.le _)
    have h := mul_le_mul b pr (mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _)) (by positivity)
    dsimp only [e]; rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),Complex.normSq_eq_norm_sq,←pow_mul]
    change _ ≤ _*s^q
    dsimp only [q]; rw [Real.rpow_add sp,Real.rpow_ofNat,Real.rpow_add sp,
      show s^(2*(k:ℝ))=s^(2*k) by rw [←Real.rpow_natCast s (2*k)]; push_cast; rfl]
    change _ ≤ _ * (s^3*(s^(2*k)*s^(exponent j)))
    change _ ≤ D*(12*s^3)*(s^(2*k)*((j+1:ℝ)*s^(exponent j))) at h
    linarith only [h]
  let b := (k:ℝ)+exponent j/2
  have small := field_negligible (q:=q) (β:=b) (by dsimp [q]; positivity) (by dsimp [b]; positivity)
    (by dsimp [q,b]; linarith [order_bounds.1]) err x
  have eq : (fun y => H y*(Complex.normSq (z y)^k*angular j y)) = fun y => e y+radial (j+1) k y := by
    funext y; have up : 0 < u y := positive y
    have repr : radial (j+1) k y=Complex.normSq (z y)^k*mode (j+1) y := by
      simp [radial,LatticeMixedJet.value,mode,profileAt,←Complex.ofReal_pow,Complex.mul_im]
    rw [repr]; dsimp only [e,angular]; field_simp [up.ne']; ring
  have split (n : ℕ) : (op^n) (fun y => e y+radial (j+1) k y) x = (op^n) e x+(op^n) (radial (j+1) k) x := by
    change (op^n) (e+radial (j+1) k) x=_; rw [map_add,Pi.add_apply]
  simp_rw [eq,split,add_div]
  simpa [add_div,b] using (small.add (killed j hj x k)).div_const (H x)
end LatticeReverseAngularDoob

end

section
namespace LatticeSineBound
open Real
lemma multiple (n : ℕ) (θ : ℝ) : |sin ((n:ℝ)*θ)| ≤ n*|sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_of_le_one_right (abs_nonneg (sin ((n:ℝ)*θ))) (abs_le.mpr ⟨neg_one_le_cos θ,cos_le_one θ⟩)
    have b := mul_le_of_le_one_left (abs_nonneg (sin θ)) (abs_le.mpr ⟨neg_one_le_cos ((n:ℝ)*θ),cos_le_one _⟩)
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]; nlinarith only [a,b,ih]
lemma quotient (j : ℕ) (θ : ℝ) : |sin ((j+1:ℝ)*θ)/sin θ| ≤ (j+1:ℝ) := by
  by_cases h : sin θ=0
  · simp [h]; positivity
  rw [abs_div,div_le_iff₀ (abs_pos.mpr h)]
  simpa only [Nat.cast_succ] using multiple (j+1) θ
end LatticeSineBound

namespace LatticeReverseAngularStatistics
open Real Complex Filter LatticeHarmonicProfile LatticeWalkGreen LatticeDualGreen LatticeReverseAngularDoob
open LatticeDualGeometry (z u)
open LatticeAngularDrift (exponent profileAt)
open LatticeAngularModes (power_im)
open scoped Topology
noncomputable def squared (n : ℕ) (y : Site) := Complex.normSq (z y)/(n:ℝ)
noncomputable def angle (y : Site) := (z y).arg*order
noncomputable def harmonic (j : ℕ) (y : Site) := Real.sin ((j+1:ℝ)*angle y)/Real.sin (angle y)

lemma angular_eq (j : ℕ) (y : Site) : angular j y = ‖z y‖^(exponent j)*harmonic j y := by
  rw [polar_form]; unfold harmonic angle exponent; push_cast; ring_nf

lemma harmonic_bound (j : ℕ) (y : Site) : |harmonic j y| ≤ (j+1:ℝ) := by
  exact LatticeSineBound.quotient j (angle y)

theorem statistics {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => (op^n) (fun y => H y*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y)) x/H x)
      atTop (𝓝 0) := by
  apply (LatticeReverseAngularDoob.doob hp hm j hj k x).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0 < (n:ℝ) := by positivity
  let a := (k:ℝ)+exponent j/2
  have eq (y : Site) : squared n y^a=(Complex.normSq (z y)^k*‖z y‖^(exponent j))/(n:ℝ)^a := by
    have rp := Complex.normSq_pos.mpr (norm_pos_iff.mp (zero_lt_one.trans_le (LatticeDualGeometry.geom y).1))
    rw [squared,Real.div_rpow rp.le np.le]
    congr 1
    dsimp only [a]; rw [Real.rpow_add rp,Real.rpow_natCast]
    congr 1
    rw [Complex.normSq_eq_norm_sq,←Real.rpow_natCast ‖z y‖ 2,←Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have f : (fun y => H y*(squared n y^a*harmonic j y)) =
      fun y => ((n:ℝ)^a)⁻¹*(H y*(Complex.normSq (z y)^k*angular j y)) := by
    funext y; rw [eq,angular_eq]; ring
  change _ = (op^n) (fun y => H y*(squared n y^a*harmonic j y)) x/H x
  rw [f]
  change _ = (op^n) (((n:ℝ)^a)⁻¹ • (fun y => H y*(Complex.normSq (z y)^k*angular j y))) x/H x
  rw [map_smul,Pi.smul_apply,smul_eq_mul]; dsimp [a]; ring
end LatticeReverseAngularStatistics

end

section
namespace LatticeReverseDoobMoments
open Real Complex Filter LatticeWalkGreen LatticeHarmonicProfile LatticeDualGreen
open LatticeDualGeometry (z u)
open LatticeReverseMixedStep (radial size_bound)
open LatticeAllRadialMoments (coefficient)
open LatticeAngularDrift (exponent)
open scoped Topology
noncomputable def weighted (H : Field) (k : ℕ) (y : Site) := Complex.normSq (z y)^k*H y

theorem moments {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => (op^n) (weighted H k) x/(n:ℝ)^k/H x) atTop (𝓝 (coefficient k)) := by
  obtain ⟨D,dp,bd⟩ := hm.2
  let e (y : Site) := weighted H k y-radial 1 k y
  have err (y : Site) : |e y| ≤ 12*D*(LatticeRadialDrift.size y)^(2*(k:ℝ)+3) := by
    obtain ⟨i,j⟩ := y
    let Z := z (i,j)
    let s := LatticeRadialDrift.size (i,j)
    have b := (bd (i,j)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound true i j) dp)
    change |H (i,j)-u (i,j)| ≤ D*(12*s^3) at b
    have sm : ‖Z‖ ≤ s := size_bound _
    have repr : radial 1 k (i,j)=Complex.normSq Z^k*u (i,j) := by
      simp [radial,LatticeMixedJet.value,←Complex.ofReal_pow,Complex.mul_im,Z,u,profile,exponent]
    change |Complex.normSq Z^k*H (i,j)-radial 1 k (i,j)| ≤ 12*D*s^(2*(k:ℝ)+3)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    rw [repr,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),
      Complex.normSq_eq_norm_sq,←pow_mul,Real.rpow_add sp,Real.rpow_ofNat,
      show s^(2*(k:ℝ))=s^(2*k) by rw [←Real.rpow_natCast s (2*k)]; push_cast; rfl]
    have ub := mul_le_mul (pow_le_pow_left₀ (norm_nonneg Z) sm (2*k)) b (abs_nonneg _) (pow_nonneg ((norm_nonneg Z).trans sm) _)
    linarith only [ub]
  have small := LatticeReverseGrowth.field_negligible (by positivity : 0 ≤ 2*(k:ℝ)+3) (Nat.cast_nonneg k (α:=ℝ)) (by linarith [order_bounds.1]) err x
  simp only [Real.rpow_natCast] at small
  have l := small.add (LatticeReverseMoments.radial_moments hm x k)
  simp only [zero_add] at l
  have tot : Tendsto (fun n : ℕ => (op^n) (weighted H k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
    apply l.congr; intro n
    have a : weighted H k=e+radial 1 k := by funext y; simp [e]
    rw [a,map_add,Pi.add_apply,add_div]
  simpa only [mul_div_cancel_right₀ _ (hp x).ne'] using tot.div_const (H x)
end LatticeReverseDoobMoments

end

section
namespace LatticeRadialFactorials
open Real Filter LatticeAllRadialMoments LatticeHarmonicProfile
open scoped Topology
lemma cpos (n : ℕ) : 0 < coefficient n := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih => simp only [coefficient]; positivity [order_pos]
noncomputable def term (t : ℝ) (n : ℕ) := |t|^(2*n)*coefficient n/((2*n).factorial:ℝ)
lemma term_nn (t : ℝ) (n : ℕ) : 0 ≤ term t n := by unfold term; positivity [cpos n]
lemma step (t : ℝ) (n : ℕ) : term t (n+1) =
    (|t|^2*(order+n+1)/(2*(2*n+2)*(2*n+1)))*term t n := by
  rw [term,term,show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    pow_succ,pow_succ,coefficient]
  push_cast
  have f : (0:ℝ) < (2*n).factorial := by positivity
  field_simp
  ring
theorem tends_zero (t : ℝ) : Tendsto (term t) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (max (|t|^2) (order+1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have a : |t|^2 ≤ (n:ℝ) := (le_max_left _ _).trans (hN.trans hn')
  have b : order+(n:ℝ)+1 ≤ 2*n := by linarith [(le_max_right _ _).trans (hN.trans hn')]
  have h : |t|^2*(order+(n:ℝ)+1) ≤ (n:ℝ)*(2*n) :=
    mul_le_mul a b (by positivity [order_pos]) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (term_nn ..),abs_of_nonneg (term_nn ..),step]
  apply mul_le_mul_of_nonneg_right _ (term_nn ..)
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (n:ℝ)]
end LatticeRadialFactorials

end

section
namespace LatticeRadialCosine
open Real Set
noncomputable def poly (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ((-1:ℝ)^j*t^(2*j)/((2*j).factorial:ℝ))*s^j

lemma expansion (k : ℕ) {x : ℝ} (hx : 0 ≠ x) :
    taylorWithinEval cos (2*k+1) (uIcc 0 x) 0 x = poly x k 1 := by
  have h (m : ℕ) : iteratedDerivWithin m cos (uIcc 0 x) 0 = iteratedDeriv m cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx) contDiff_cos.contDiffAt left_mem_uIcc
  induction k with
  | zero => simp [poly, h,iteratedDeriv_odd_cos]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,taylorWithinEval_succ,taylorWithinEval_succ,ih]
    rw [show 2*k+1+1=2*(k+1) by omega,h,h,iteratedDeriv_odd_cos,iteratedDeriv_even_cos]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply,sin_zero,cos_zero,mul_zero,
      mul_one,smul_zero,add_zero,sub_zero,smul_eq_mul]
    unfold poly
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    simp only [show 2*(k+1)=(2*k+1)+1 by omega,Nat.factorial_succ]
    push_cast
    simp only [one_pow,mul_one]
    ring

theorem bound (t : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |cos (t*sqrt s)-poly t k s| ≤ (|t|^(2*(k+1))/((2*(k+1)).factorial:ℝ))*s^(k+1) := by
  let x := t*sqrt s
  have power (j : ℕ) : x^(2*j)=t^(2*j)*s^j := by
    dsimp [x]; rw [mul_pow,pow_mul (sqrt s),Real.sq_sqrt hs]
  have pol : poly t k s = poly x k 1 := by
    unfold poly; apply Finset.sum_congr rfl; intro j _; rw [power]; simp; ring
  have pabs : |x|^(2*(k+1))=|t|^(2*(k+1))*s^(k+1) := by
    rw [←abs_pow,power,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg hs _)]
  rw [pol,show |t|^(2*(k+1))/((2*(k+1)).factorial:ℝ)*s^(k+1) =
    |x|^(2*(k+1))/((2*(k+1)).factorial:ℝ) by rw [pabs]; ring]
  change |cos x - poly x k 1| ≤ _
  by_cases hx : (0:ℝ)=x
  · rw [←hx]; simp [poly,Finset.sum_range_succ',Nat.mul_succ]
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2*k+1) hx contDiff_cos.contDiffOn
  rw [←expansion k hx,hy,sub_zero,abs_div,abs_mul,abs_pow, Nat.abs_cast,
    show 2*k+1+1=2*(k+1) by omega]
  gcongr
  simpa using mul_le_mul_of_nonneg_right (abs_iteratedDeriv_cos_le_one (2*(k+1)) y)
    (pow_nonneg (abs_nonneg x) (2*(k+1)))
end LatticeRadialCosine

end

section
namespace LatticeDoobEndpointMeasure
open MeasureTheory Real Filter LatticeWalkGreen LatticeAllRadialMoments LatticeDiscreteProfile
open scoped ENNReal Topology
noncomputable def mix (a b c : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/4) • a + ENNReal.ofReal (1/4) • b + ENNReal.ofReal (1/2) • c

noncomputable def raw (H : Field) (loc : Site → ℝ) : ℕ → Site → Measure ℝ
  | 0,x => ENNReal.ofReal (H x) • Measure.dirac (loc x)
  | n+1,x => mix (raw H loc n (x.1+1,x.2))
      (if x.1=0 then 0 else raw H loc n (x.1-1,x.2+2))
      (if x.2=0 then 0 else raw H loc n (x.1,x.2-1))

lemma finite_support_integrable (H : Field) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    Integrable g (raw H loc n x) := by
  induction n generalizing x with
  | zero => exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  | succ n ih =>
    simp only [raw,mix]
    apply Integrable.add_measure
    · apply Integrable.add_measure
      · exact (ih _).smul_measure ENNReal.ofReal_ne_top
      · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top; split <;> simp [ih]
    · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top; split <;> simp [ih]

lemma integral_raw (H : Field) (hp : ∀ x,0 ≤ H x) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    (∫ u,g u ∂raw H loc n x) = iter n (fun y => H y*g (loc y)) x := by
  induction n generalizing x with
  | zero => simp [raw,iter,integral_smul_measure,ENNReal.toReal_ofReal (hp x),smul_eq_mul]
  | succ n ih =>
    let m (y : Site) := raw H loc n y
    have a (y : Site) : Integrable g (m y) := finite_support_integrable ..
    have b (c : ℝ) (y : Site) : Integrable g (ENNReal.ofReal c • m y) := (a _).smul_measure ENNReal.ofReal_ne_top
    dsimp only [raw,mix,iter,T]
    split_ifs <;>
      simp (disch := first | exact (b ..).add_measure (b ..) | exact b .. | exact a .. | assumption)
        [integral_add_measure,integral_smul_measure,smul_eq_mul,ih] <;> norm_num [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4), ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] <;> ring
noncomputable def law (H : Field) (x : Site) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw H (fun y => Complex.normSq (z y)/(n:ℝ)) n x

lemma integral_law (H : Field) (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) (g : ℝ → ℝ) :
    (∫ u,g u ∂law H x n)=iter n (fun y => H y*g (Complex.normSq (z y)/(n:ℝ))) x/H x := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,integral_raw _ (fun y => (hp y).le)]
  ring

theorem probability {H : Field} (hp : ∀ x,0 < H x) (har : ∀ x,T H x=H x) (x : Site) (n : ℕ) :
    IsProbabilityMeasure (law H x n) := by
  have fixed (n : ℕ) (x : Site) : iter n H x=H x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [iter,funext ih] using har x
  have e := integral_law H hp x n (fun _ => 1)
  simp only [mul_one,fixed,div_self (hp x).ne',integral_const,smul_eq_mul,mul_one,Measure.real] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

lemma moment_formula {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n k : ℕ) :
    (∫ s,s^k ∂law H x n)=iter n (weighted H k) x/(n:ℝ)^k/H x := by
  rw [integral_law H hp]
  have eq : (fun y : Site => H y*(Complex.normSq (z y)/(n:ℝ))^k) =
      fun y => ((n:ℝ)^k)⁻¹*weighted H k y := by funext y; rw [div_pow]; dsimp [weighted]; ring
  rw [eq,iter_smul]; ring
end LatticeDoobEndpointMeasure

end

section
namespace LatticeGammaRadialMoments
open Real Filter MeasureTheory ProbabilityTheory LatticeHarmonicProfile LatticeAllRadialMoments
open scoped Topology ENNReal

lemma density_formula (a : ℝ) (ap : 0 < a) (g : ℝ → ℝ) :
    (∫ x,g x ∂gammaMeasure a 2) = ∫ x,gammaPDFReal a 2 x*g x := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul (f_meas:=(measurable_gammaPDFReal a 2).ennreal_ofReal)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top)) g]
  have nn (x : ℝ) := gammaPDFReal_nonneg ap (show (0:ℝ) < 2 by norm_num) x
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul]

lemma raise (a x : ℝ) (ap : 1 < a) :
    gammaPDFReal a 2 x*x = a/2*gammaPDFReal (a+1) 2 x := by
  have hp : 0 < a := zero_lt_one.trans ap
  by_cases xp : 0 < x
  · have pow : x^(a-1)*x=x^a := by rw [←Real.rpow_add_one xp.ne',sub_add_cancel]
    simp only [gammaPDFReal,if_pos xp.le,Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_one,Real.Gamma_add_one hp.ne',add_sub_cancel_right]
    rw [←pow]
    field_simp [hp.ne',(Real.Gamma_pos_of_pos hp).ne']
  · rcases (le_of_not_gt xp).eq_or_lt with eq|neg
    · subst x; simp [gammaPDFReal,Real.zero_rpow hp.ne']
    · simp [gammaPDFReal,not_le.mpr neg]

theorem moments (k : ℕ) : (∫ s : ℝ, s^k ∂gammaMeasure (order+1) 2) = coefficient k := by
  let a := order+1
  have ap : 0 < a := by dsimp [a]; positivity [order_pos]
  have poly (k : ℕ) (x : ℝ) : gammaPDFReal a 2 x*x^k=coefficient k*gammaPDFReal (a+k) 2 x := by
    induction k with
    | zero => simp [coefficient]
    | succ k ih =>
      rw [pow_succ,←mul_assoc,ih,mul_assoc,raise (a+k) x (by dsimp [a]; linarith [order_pos,Nat.cast_nonneg k (α:=ℝ)]),coefficient]
      rw [show a+(k:ℝ)=order+(k+1:ℝ) by dsimp [a]; ring]
      push_cast; dsimp [a]; ring_nf
  have density_one (b : ℝ) (bp : 0 < b) : (∫ x : ℝ,gammaPDFReal b 2 x)=1 := by
    letI : IsProbabilityMeasure (gammaMeasure b 2) := isProbabilityMeasure_gammaMeasure bp (by norm_num)
    have e := density_formula b bp (fun _ => 1)
    simpa using e.symm
  change (∫ s : ℝ,s^k ∂gammaMeasure a 2) = _
  rw [density_formula a ap]; simp_rw [poly]
  rw [integral_const_mul,density_one _ (by positivity),mul_one]

end LatticeGammaRadialMoments

end

section
namespace LatticeRadialSupport
open Real Filter MeasureTheory ProbabilityTheory LatticeAllRadialMoments LatticeHarmonicProfile LatticeDoobEndpointMeasure LatticeWalkGreen
open scoped ENNReal Topology
noncomputable abbrev target := gammaMeasure (order+1) 2
lemma raw_nn (H : LatticeWalkGreen.Field) (loc : Site → ℝ) (hl : ∀ x,0 ≤ loc x) (n : ℕ) (x : Site) :
    ∀ᵐ s ∂raw H loc n x, 0 ≤ s := by
  induction n generalizing x with
  | zero => apply Measure.ae_smul_measure; simpa using hl x
  | succ n ih =>
    simp only [raw,mix,ae_add_measure_iff]
    refine ⟨⟨Measure.ae_smul_measure (ih _) _,Measure.ae_smul_measure ?_ _⟩,Measure.ae_smul_measure ?_ _⟩ <;>
      split <;> simp [ih]
lemma law_nn (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) : ∀ᵐ s ∂law H x n, 0 ≤ s :=
  Measure.ae_smul_measure (raw_nn H _ (fun x => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma law_int (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) (g : ℝ → ℝ) : Integrable g (law H x n) :=
  (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
lemma target_nn : ∀ᵐ s ∂target, 0 ≤ s := by
  unfold target gammaMeasure gammaPDF
  apply (ae_withDensity_iff (measurable_gammaPDFReal _ _).ennreal_ofReal).2
  apply ae_of_all; intro x h; by_contra hx; exact h (by simp [gammaPDFReal,hx])
lemma target_int (j : ℕ) : Integrable (fun x : ℝ => x^j) target := by
  by_contra h
  have e := LatticeGammaRadialMoments.moments j
  rw [integral_undef h] at e
  exact (LatticeRadialFactorials.cpos j).ne e
end LatticeRadialSupport

end

section
namespace LatticeCosineTransform
open Real Filter MeasureTheory LatticeRadialCosine LatticeRadialSupport LatticeAllRadialMoments LatticeRadialFactorials LatticeHarmonicProfile
open scoped Topology
noncomputable def moment (μ : Measure ℝ) (k : ℕ) := ∫ s,s^k ∂μ
noncomputable def transform (μ : Measure ℝ) (t : ℝ) := ∫ s,cos (t*sqrt s) ∂μ
noncomputable def approx (μ : Measure ℝ) (t : ℝ) (k : ℕ) := ∫ s,poly t k s ∂μ
noncomputable def weight (t : ℝ) (k : ℕ) := |t|^(2*k)/((2*k).factorial:ℝ)

lemma approx_eq (μ : Measure ℝ) (h : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) μ) (t : ℝ) (k : ℕ) :
    approx μ t k = ∑ j ∈ Finset.range (k+1), ((-1:ℝ)^j*t^(2*j)/((2*j).factorial:ℝ))*moment μ j := by
  unfold approx poly moment; rw [integral_finsetSum _ (fun j _ => (h j).const_mul _)]; simp only [integral_const_mul]
lemma error (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) μ)
    (nn : ∀ᵐ s ∂μ,0 ≤ s) (t : ℝ) (k : ℕ) :
    |transform μ t-approx μ t k| ≤ weight t (k+1)*moment μ (k+1) := by
  have a : Integrable (fun s : ℝ => cos (t*sqrt s)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun s => abs_cos_le_one _))
  have b : Integrable (poly t k) μ := integrable_finsetSum _ (fun j _ => (h j).const_mul _)
  unfold transform approx moment
  rw [← integral_sub a b, ←integral_const_mul]
  exact norm_integral_le_of_norm_le (f:=fun s => cos (t*sqrt s)-poly t k s) ((h (k+1)).const_mul (weight t (k+1))) (nn.mono (fun s hs => bound t k hs))

theorem convergence (μ : ℕ → Measure ℝ) [∀ n,IsFiniteMeasure (μ n)] [IsFiniteMeasure target]
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n))
    (nn : ∀ n,∀ᵐ s ∂μ n,0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (coefficient k))) (t : ℝ) :
    Tendsto (fun n => transform (μ n) t) atTop (𝓝 (transform target t)) := by
  have eq (k : ℕ) : moment target k=coefficient k := LatticeGammaRadialMoments.moments k
  have limA (k : ℕ) : Tendsto (fun n => approx (μ n) t k) atTop (𝓝 (approx target t k)) := by
    simp_rw [approx_eq _ (ints _) t k,approx_eq _ target_int t k,eq]
    apply tendsto_finsetSum; intro j _; exact tendsto_const_nhds.mul (lim j)
  apply Metric.tendsto_nhds.mpr; intro ε he
  have vanish := (tends_zero t).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := (vanish.eventually_lt_const (show 0 < ε/3 by linarith)).exists
  change term t (k+1) < ε/3 at hk
  let W := weight t (k+1)
  have v : W*coefficient (k+1)=term t (k+1) := by unfold W weight term; ring
  have small : W*coefficient (k+1) + |approx target t k-approx target t k| +
      W*coefficient (k+1) < ε := by rw [v,sub_self,abs_zero]; linarith
  have l := (((lim (k+1)).const_mul W).add (((limA k).sub_const (approx target t k)).abs)).add_const (W*coefficient (k+1))
  filter_upwards [l.eventually_lt_const small] with n hn
  rw [Real.dist_eq]
  have e₁ := error (μ n) (ints n) (nn n) t k
  have e₂ := error target target_int target_nn t k
  rw [eq] at e₂
  have d₁ := abs_sub_le (transform (μ n) t) (approx (μ n) t k) (transform target t)
  have d₂ := abs_sub_le (approx (μ n) t k) (approx target t k) (transform target t)
  rw [abs_sub_comm (approx target t k)] at d₂
  change W*moment (μ n) (k+1) + |approx (μ n) t k-approx target t k| + W*coefficient (k+1)< ε at hn
  dsimp [W] at hn
  linarith
end LatticeCosineTransform

end

section
namespace LatticeSymmetricRoot
open Real MeasureTheory
open scoped ENNReal
noncomputable def sym (μ : Measure ℝ) : Measure ℝ :=
  (1/2:ℝ≥0∞) • (μ.map sqrt + μ.map (fun x => -sqrt x))
lemma sym_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (sym μ) := by
  constructor
  simp [sym,Measure.smul_apply,Measure.add_apply,Measure.map_apply (by fun_prop : Measurable sqrt),
    Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -sqrt x))] <;> norm_num
  simpa using ENNReal.add_halves 1
lemma square (μ : Measure ℝ) (nn : ∀ᵐ x ∂μ,0 ≤ x) : (sym μ).map (fun y => y^2) = μ := by
  have ms : Measurable (fun y : ℝ => y^2) := by fun_prop
  have a := Measure.map_congr (mβ:=borel ℝ) (μ:=μ) (f:=(fun y : ℝ => y^2) ∘ sqrt) (g:=id)
    (nn.mono (fun x h => Real.sq_sqrt h))
  have b := Measure.map_congr (mβ:=borel ℝ) (μ:=μ) (f:=(fun y : ℝ => y^2) ∘ (fun x => -sqrt x)) (g:=id)
    (nn.mono (fun x h => by simpa using Real.sq_sqrt h))
  rw [sym,Measure.map_smul,Measure.map_add _ _ ms,Measure.map_map ms (by fun_prop),
    Measure.map_map ms (by fun_prop),a,b,Measure.map_id,smul_add,←add_smul,ENNReal.add_halves,one_smul]
lemma char (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (sym μ) t = ((∫ s,cos (t*sqrt s) ∂μ : ℝ) : ℂ) := by
  let e := fun y : ℝ => Complex.exp ((t:ℂ)*(y:ℂ)*Complex.I)
  have ec : Continuous e := by dsimp [e]; fun_prop
  have ei (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable e ν :=
    Integrable.of_bound ec.aestronglyMeasurable 1 (ae_of_all _ (fun y => by simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]))
  have ic (f : ℝ → ℝ) (fc : Continuous f) : Integrable (fun s => e (f s)) μ :=
    Integrable.of_bound (ec.comp fc).aestronglyMeasurable 1 (ae_of_all _ (fun y => by simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]))
  rw [charFun_apply_real]
  change (∫ y,e y ∂sym μ)=_
  rw [sym,integral_smul_measure,integral_add_measure (ei _) (ei _),
    integral_map (by fun_prop) ec.aestronglyMeasurable,integral_map (by fun_prop) ec.aestronglyMeasurable,
    ←integral_add (ic _ continuous_sqrt) (ic (fun x : ℝ => -sqrt x) (by fun_prop)),←integral_smul,←integral_complex_ofReal]
  apply integral_congr_ae; apply ae_of_all; intro x
  norm_num [e,Complex.ofReal_cos,Complex.cos,Complex.real_smul,mul_neg] <;> ring
end LatticeSymmetricRoot

end

section
namespace LatticeRadialWeakLimit
open MeasureTheory ProbabilityTheory Filter Real LatticeWalkGreen LatticeDoobEndpointMeasure
open LatticeRadialSupport LatticeSymmetricRoot LatticeCosineTransform LatticeHarmonicProfile
open scoped Topology ENNReal

noncomputable def endpoint {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (n : ℕ) : ProbabilityMeasure ℝ := ⟨law H x n, probability hp hm.1 x n⟩
noncomputable def gamma : ProbabilityMeasure ℝ :=
  ⟨target, isProbabilityMeasure_gammaMeasure (by positivity [order_pos]) (by norm_num)⟩
noncomputable def signedRoot (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ := ⟨sym μ, sym_prob μ⟩
lemma map_square (μ : ProbabilityMeasure ℝ) (nn : ∀ᵐ s ∂(μ : Measure ℝ), 0 ≤ s) :
    (signedRoot μ).map (f:=fun y => y^2) (by fun_prop) = μ := by
  apply Subtype.ext
  exact square μ nn
theorem weak {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) : Tendsto (endpoint hp hm x) atTop (𝓝 gamma) := by
  let m := endpoint hp hm x
  have c (t : ℝ) : Tendsto (fun n => transform (m n) t) atTop (𝓝 (transform gamma t)) := by
    letI : IsProbabilityMeasure target := gamma.prop
    apply LatticeCosineTransform.convergence (fun n => (m n : Measure ℝ)) (fun n j => law_int H x n _) (fun n => law_nn H x n)
    intro k
    change Tendsto (fun n => ∫ s,s^k ∂law H x n) atTop _
    simp_rw [moment_formula hp]
    exact LatticeAllRadialMoments.all_moments hp hm x k
  have signed : Tendsto (fun n => signedRoot (m n)) atTop (𝓝 (signedRoot gamma)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    change Tendsto (fun n => charFun (sym (m n)) t) atTop (𝓝 (charFun (sym gamma) t))
    simp_rw [char]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (c t)
  have lifted := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ signed (by fun_prop : Continuous (fun s : ℝ => s^2))
  have restore (n : ℕ) := map_square (m n) (law_nn H x n)
  simpa only [restore,map_square gamma target_nn] using lifted

end LatticeRadialWeakLimit

end

section
namespace LatticeReverseRadialLaw
open MeasureTheory ProbabilityTheory Real Filter LatticeWalkGreen LatticeDualGreen LatticeDualBarrier
open LatticeDualGeometry (z)
open LatticeReverseDoobMoments (weighted)
open LatticeDoobEndpointMeasure (mix)
open LatticeRadialSupport (target target_nn)
open LatticeRadialWeakLimit (gamma signedRoot map_square)
open LatticeCosineTransform LatticeSymmetricRoot
open scoped ENNReal Topology
noncomputable def raw (H : Field) (loc : Site → ℝ) : ℕ → Site → Measure ℝ
  | 0,x => ENNReal.ofReal (H x) • Measure.dirac (loc x)
  | n+1,x => mix (if x.1=0 then 0 else raw H loc n (x.1-1,x.2))
      (if 2 ≤ x.2 then raw H loc n (x.1+1,x.2-2) else 0)
      (raw H loc n (x.1,x.2+1))

lemma finite_support_integrable (H : Field) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    Integrable g (raw H loc n x) := by
  induction n generalizing x with
  | zero => exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  | succ n ih =>
    simp only [raw,mix]
    apply Integrable.add_measure
    · apply Integrable.add_measure <;> apply Integrable.smul_measure _ ENNReal.ofReal_ne_top <;> split <;> simp [ih]
    · exact (ih _).smul_measure ENNReal.ofReal_ne_top

lemma integral_raw (H : Field) (hp : ∀ x,0 ≤ H x) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    (∫ u,g u ∂raw H loc n x) = (op^n) (fun y => H y*g (loc y)) x := by
  induction n generalizing x with
  | zero => simp [raw,integral_smul_measure,ENNReal.toReal_ofReal (hp x),smul_eq_mul]
  | succ n ih =>
    let m (y : Site) := raw H loc n y
    have a (y : Site) : Integrable g (m y) := finite_support_integrable ..
    have b (c : ℝ) (y : Site) : Integrable g (ENNReal.ofReal c • m y) := (a _).smul_measure ENNReal.ofReal_ne_top
    rw [pow_succ',Module.End.mul_apply]
    change _=R ((op^n) (fun y => H y*g (loc y))) x
    dsimp only [raw,mix,R]
    split_ifs <;>
      simp (disch := first | exact (b ..).add_measure (b ..) | exact b .. | exact a .. | assumption)
        [integral_add_measure,integral_smul_measure,smul_eq_mul,ih] <;> norm_num [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4), ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] <;> ring
noncomputable def law (H : Field) (x : Site) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw H (fun y => Complex.normSq (z y)/(n:ℝ)) n x

lemma integral_law (H : Field) (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) (g : ℝ → ℝ) :
    (∫ u,g u ∂law H x n)=(op^n) (fun y => H y*g (Complex.normSq (z y)/(n:ℝ))) x/H x := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,integral_raw _ (fun y => (hp y).le)]
  ring

theorem probability {H : Field} (hp : ∀ x,0 < H x) (har : ∀ x,R H x=H x) (x : Site) (n : ℕ) :
    IsProbabilityMeasure (law H x n) := by
  have fixed (n : ℕ) (x : Site) : (op^n) H x=H x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ',Module.End.mul_apply,funext ih]; exact har x
  have e := integral_law H hp x n (fun _ => 1)
  simp only [mul_one,fixed,div_self (hp x).ne',integral_const,smul_eq_mul,mul_one,Measure.real] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

lemma moment_formula {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n k : ℕ) :
    (∫ s,s^k ∂law H x n)=(op^n) (weighted H k) x/(n:ℝ)^k/H x := by
  rw [integral_law H hp]
  have eq : (fun y : Site => H y*(Complex.normSq (z y)/(n:ℝ))^k) =
      fun y => ((n:ℝ)^k)⁻¹*weighted H k y := by funext y; rw [div_pow]; dsimp [weighted]; ring
  rw [eq]
  change (op^n) (((n:ℝ)^k)⁻¹ • weighted H k) x / H x=_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]; ring
lemma raw_nn (H : LatticeWalkGreen.Field) (loc : Site → ℝ) (hl : ∀ x,0 ≤ loc x) (n : ℕ) (x : Site) :
    ∀ᵐ s ∂raw H loc n x, 0 ≤ s := by
  induction n generalizing x with
  | zero => apply Measure.ae_smul_measure; simpa using hl x
  | succ n ih =>
    simp only [raw,mix,ae_add_measure_iff]
    refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,Measure.ae_smul_measure (ih _) _⟩ <;>
      split <;> simp [ih]
lemma law_nn (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) : ∀ᵐ s ∂law H x n, 0 ≤ s :=
  Measure.ae_smul_measure (raw_nn H _ (fun x => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma law_int (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) (g : ℝ → ℝ) : Integrable g (law H x n) :=
  (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
noncomputable def endpoint {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (n : ℕ) : ProbabilityMeasure ℝ := ⟨law H x n, probability hp hm.1 x n⟩
theorem weak {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) : Tendsto (endpoint hp hm x) atTop (𝓝 gamma) := by
  let m := endpoint hp hm x
  have c (t : ℝ) : Tendsto (fun n => transform (m n) t) atTop (𝓝 (transform gamma t)) := by
    letI : IsProbabilityMeasure target := gamma.prop
    apply LatticeCosineTransform.convergence (fun n => (m n : Measure ℝ)) (fun n j => law_int H x n _) (fun n => law_nn H x n)
    intro k
    change Tendsto (fun n => ∫ s,s^k ∂law H x n) atTop _
    simp_rw [moment_formula hp]
    exact LatticeReverseDoobMoments.moments hp hm x k
  have signed : Tendsto (fun n => signedRoot (m n)) atTop (𝓝 (signedRoot gamma)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    change Tendsto (fun n => charFun (sym (m n)) t) atTop (𝓝 (charFun (sym gamma) t))
    simp_rw [char]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (c t)
  have lifted := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ signed (by fun_prop : Continuous (fun s : ℝ => s^2))
  have restore (n : ℕ) := map_square (m n) (law_nn H x n)
  simpa only [restore,map_square gamma target_nn] using lifted

end LatticeReverseRadialLaw

end

section
namespace LatticeAngularStatistics
open Real Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeAngularDrift LatticeAngularModes
open scoped Topology
noncomputable def squared (n : ℕ) (y : Site) := Complex.normSq (z y)/(n:ℝ)
noncomputable def angle (y : Site) := (z y).arg*order
noncomputable def harmonic (j : ℕ) (y : Site) := Real.sin ((j+1:ℝ)*angle y)/Real.sin (angle y)

lemma angular_eq (j : ℕ) (y : Site) : angular j y = ‖z y‖^(exponent j)*harmonic j y := by
  rw [polar_form]; unfold harmonic angle exponent; push_cast; ring_nf

lemma harmonic_bound (j : ℕ) (y : Site) : |harmonic j y| ≤ (j+1:ℝ) := by
  exact LatticeSineBound.quotient j (angle y)

theorem statistics {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => iter n (fun y => H y*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y)) x/H x)
      atTop (𝓝 0) := by
  apply (LatticeMixedModes.doob hp hm j hj k x).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0 < (n:ℝ) := by positivity
  let a := (k:ℝ)+exponent j/2
  have eq (y : Site) : squared n y^a=(Complex.normSq (z y)^k*‖z y‖^(exponent j))/(n:ℝ)^a := by
    have rp : 0 < Complex.normSq (z y) := by
      apply Complex.normSq_pos.mpr; intro h
      have v := congrArg Complex.re h
      simp [z,point] at v; linarith [Nat.cast_nonneg y.1 (α:=ℝ),Nat.cast_nonneg y.2 (α:=ℝ)]
    rw [squared,Real.div_rpow rp.le np.le]
    congr 1
    dsimp only [a]; rw [Real.rpow_add rp,Real.rpow_natCast]
    congr 1
    rw [Complex.normSq_eq_norm_sq,←Real.rpow_natCast ‖z y‖ 2,←Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have f : (fun y => H y*(squared n y^a*harmonic j y)) =
      fun y => ((n:ℝ)^a)⁻¹*(H y*(Complex.normSq (z y)^k*angular j y)) := by
    funext y; rw [eq,angular_eq]; ring
  change _ = iter n (fun y => H y*(squared n y^a*harmonic j y)) x/H x
  rw [f,iter_smul]; dsimp [a]; ring
end LatticeAngularStatistics

end

section
namespace LatticeAngularWeightedLaw
open Real Filter MeasureTheory LatticeWalkGreen LatticeDoobEndpointMeasure LatticeAngularStatistics LatticeHarmonicProfile LatticeAngularDrift
open scoped ENNReal Topology
noncomputable def expect (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) := iter n (fun y => H y*f y) x/H x
lemma additive (H : Field) (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y+g y)=expect H x n f+expect H x n g := by
  unfold expect; simp_rw [mul_add]; rw [iter_add,add_div]
lemma scale (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) (c : ℝ) :
    expect H x n (fun y => c*f y)=c*expect H x n f := by
  unfold expect; simp_rw [mul_left_comm _ c,iter_smul]; ring
lemma monotone {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) {f g : Site → ℝ} (h : ∀ y,f y ≤ g y) :
    expect H x n f ≤ expect H x n g :=
  div_le_div_of_nonneg_right (iter_mono (fun y => mul_le_mul_of_nonneg_left (h y) (hp y).le) _ _) (hp x).le
lemma unit {H : Field} (hp : ∀ x,0 < H x) (hm : ∀ x,T H x=H x) (x : Site) (n : ℕ) :
    expect H x n (fun _ => 1) = 1 := by
  letI := probability hp hm x n
  simpa [expect] using (integral_law H hp x n (fun _ => 1)).symm
noncomputable def measure (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw (fun y => H y*w y) (squared n) n x
lemma integ (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) (g : ℝ → ℝ) :
    Integrable g (measure H x n w) := (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
lemma support (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : ∀ᵐ s ∂measure H x n w,0 ≤ s :=
  Measure.ae_smul_measure (LatticeRadialSupport.raw_nn _ _ (fun y => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma integral {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) {w : Site → ℝ} (nn : ∀ y,0 ≤ w y) (g : ℝ → ℝ) :
    (∫ s,g s ∂measure H x n w) = expect H x n (fun y => w y*g (squared n y)) := by
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,
    integral_raw _ (fun y => mul_nonneg (hp y).le (nn y))]
  unfold expect; simp_rw [mul_assoc]; ring
noncomputable def finite (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : FiniteMeasure ℝ :=
  ⟨measure H x n w, (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).1 (integ H x n w (fun _ => 1))⟩

noncomputable def baseline (j m : ℕ) (s : ℝ) := (j+2:ℝ)*(1+s^(2*m))
noncomputable def tilt (j m : ℕ) (c : ℝ) (n : ℕ) (y : Site) :=
  baseline j m (squared n y) + c*(squared n y^(exponent j/2)*harmonic j y)

lemma tilt_one (j m : ℕ) (hm : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) (y : Site) :
    1 ≤ tilt j m c n y := by
  let s := squared n y
  let a := exponent j/2
  have sn : 0 ≤ s := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  have bp : 0 ≤ s^(2*m) := pow_nonneg sn _
  have bd : s^a ≤ 1+s^(2*m) := by
    rcases le_total s 1 with h|h
    · linarith [Real.rpow_le_one sn h an]
    · have u := Real.rpow_le_rpow_of_exponent_le h hm
      rw [Real.rpow_natCast] at u; linarith
  have u := mul_le_mul bd (harmonic_bound j y) (abs_nonneg _) (by linarith)
  have v := mul_le_mul_of_nonneg_right hc (abs_nonneg (s^a*harmonic j y))
  have e := neg_abs_le (c*(s^a*harmonic j y))
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at e
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at v
  change 1 ≤ (j+2:ℝ)*(1+s^(2*m))+c*(s^a*harmonic j y)
  nlinarith only [bp,u,v,e]
end LatticeAngularWeightedLaw

end

section
namespace LatticeStieltjesConvergence
open MeasureTheory Filter Real LatticeCosineTransform LatticeSymmetricRoot LatticeRadialWeakLimit
open scoped Topology
theorem cosine (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n)) (vint : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) ν)
    (nn : ∀ n,∀ᵐ s ∂μ n,0 ≤ s) (vn : ∀ᵐ s ∂ν,0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (tail : ∀ t : ℝ,Tendsto (fun k => weight t k*moment ν k) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => transform (μ n) t) atTop (𝓝 (transform ν t)) := by
  have limA (k : ℕ) : Tendsto (fun n => approx (μ n) t k) atTop (𝓝 (approx ν t k)) := by
    simp_rw [approx_eq _ (ints _) t k,approx_eq _ vint t k]
    apply tendsto_finsetSum; intro j _; exact tendsto_const_nhds.mul (lim j)
  apply Metric.tendsto_nhds.mpr; intro ε he
  have vanish := (tail t).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := (vanish.eventually_lt_const (show 0 < ε/3 by linarith)).exists
  change weight t (k+1)*moment ν (k+1) < ε/3 at hk
  let W := weight t (k+1)
  have small : W*moment ν (k+1) + |approx ν t k-approx ν t k| +
      W*moment ν (k+1) < ε := by rw [sub_self,abs_zero]; dsimp [W]; linarith
  have l := (((lim (k+1)).const_mul W).add (((limA k).sub_const (approx ν t k)).abs)).add_const (W*moment ν (k+1))
  filter_upwards [l.eventually_lt_const small] with n hn
  rw [Real.dist_eq]
  have e₁ := error (μ n) (ints n) (nn n) t k
  have e₂ := error ν vint vn t k
  have d₁ := abs_sub_le (transform (μ n) t) (approx (μ n) t k) (transform ν t)
  have d₂ := abs_sub_le (approx (μ n) t k) (approx ν t k) (transform ν t)
  rw [abs_sub_comm (approx ν t k)] at d₂
  change W*moment (μ n) (k+1) + |approx (μ n) t k-approx ν t k| + W*moment ν (k+1)< ε at hn
  dsimp [W] at hn
  linarith

theorem weak (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n : Measure ℝ)) (vint : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) (ν : Measure ℝ))
    (nn : ∀ n,∀ᵐ s ∂(μ n : Measure ℝ),0 ≤ s) (vn : ∀ᵐ s ∂(ν : Measure ℝ),0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (tail : ∀ t : ℝ,Tendsto (fun k => weight t k*moment ν k) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  have signed : Tendsto (fun n => signedRoot (μ n)) atTop (𝓝 (signedRoot ν)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    change Tendsto (fun n => charFun (sym (μ n)) t) atTop (𝓝 (charFun (sym ν) t))
    simp_rw [char]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (cosine (fun n => (μ n : Measure ℝ)) ν ints vint nn vn lim tail t)
  have lifted := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ signed (by fun_prop : Continuous (fun s : ℝ => s^2))
  have restore (n : ℕ) := map_square (μ n) (nn n)
  simpa only [restore,map_square ν vn] using lifted
end LatticeStieltjesConvergence

end

section
namespace LatticeFiniteMomentLimit
open MeasureTheory Filter LatticeCosineTransform
open scoped Topology ENNReal
lemma mass (μ : FiniteMeasure ℝ) : moment μ 0 = (μ.mass : ℝ) := by
  simp only [moment,pow_zero,integral_const,smul_eq_mul,mul_one,Measure.real]
  rw [←FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
lemma norm_moment (μ : FiniteMeasure ℝ) (hn : μ ≠ 0) (j : ℕ) :
    moment μ.normalize j = moment μ j/(μ.mass:ℝ) := by
  unfold moment
  rw [← μ.average_eq_integral_normalize hn,average]
  rw [integral_smul_measure,ENNReal.toReal_inv,←FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,smul_eq_mul]; ring
theorem weak (μ : ℕ → FiniteMeasure ℝ) (ν : FiniteMeasure ℝ) (non : ∀ n,μ n ≠ 0) (vnon : ν ≠ 0)
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n : Measure ℝ)) (vint : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) (ν : Measure ℝ))
    (nn : ∀ n,∀ᵐ s ∂(μ n : Measure ℝ),0 ≤ s) (vn : ∀ᵐ s ∂(ν : Measure ℝ),0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (tail : ∀ t : ℝ,Tendsto (fun k => weight t k*moment ν k) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  have ml := lim 0
  simp_rw [mass] at ml
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto vnon).1
  refine ⟨?_,NNReal.tendsto_coe.mp ml⟩
  have ni (m : FiniteMeasure ℝ) (ne : m ≠ 0) (j : ℕ) (h : Integrable (fun s : ℝ => s^j) (m : Measure ℝ)) :
      Integrable (fun s : ℝ => s^j) (m.normalize : Measure ℝ) := by
    rw [m.toMeasure_normalize_eq_of_nonzero ne]
    exact h.smul_measure_nnreal
  have ns (m : FiniteMeasure ℝ) (ne : m ≠ 0) (h : ∀ᵐ s ∂(m : Measure ℝ),0 ≤ s) :
      ∀ᵐ s ∂(m.normalize : Measure ℝ),0 ≤ s := by
    rw [m.toMeasure_normalize_eq_of_nonzero ne]; exact Measure.ae_smul_measure h _
  apply LatticeStieltjesConvergence.weak _ _ (fun n j => ni _ (non n) j (ints n j)) (fun j => ni _ vnon j (vint j))
    (fun n => ns _ (non n) (nn n)) (ns _ vnon vn)
  · intro k
    simp_rw [norm_moment _ (non _) k,norm_moment _ vnon k]
    exact (lim k).div ml (by exact_mod_cast ν.mass_nonzero_iff.mpr vnon)
  · intro t
    simp_rw [norm_moment _ vnon,←mul_div_assoc]
    simpa using (tail t).div_const (ν.mass:ℝ)
end LatticeFiniteMomentLimit

end

section
namespace LatticeShiftedRemainder
open Real Filter LatticeAllRadialMoments LatticeHarmonicProfile
open scoped Topology
open LatticeRadialFactorials (cpos)
noncomputable def term (m : ℕ) (t : ℝ) (n : ℕ) := |t|^(2*n)*coefficient (n+m)/((2*n).factorial:ℝ)
lemma term_nn (m : ℕ) (t : ℝ) (n : ℕ) : 0 ≤ term m t n := by unfold term; positivity [cpos (n+m)]
lemma step (m : ℕ) (t : ℝ) (n : ℕ) : term m t (n+1) =
    (|t|^2*(order+(n+m)+1)/(2*(2*n+2)*(2*n+1)))*term m t n := by
  rw [term,term,show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    pow_succ,pow_succ,show n+1+m=(n+m)+1 by omega,coefficient]
  push_cast
  have f : (0:ℝ) < (2*n).factorial := by positivity
  field_simp
  ring
theorem tends_zero (m : ℕ) (t : ℝ) : Tendsto (term m t) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (max (|t|^2) (order+m+1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have a : |t|^2 ≤ (n:ℝ) := (le_max_left _ _).trans (hN.trans hn')
  have b : order+((n:ℝ)+m)+1 ≤ 2*n := by linarith [(le_max_right _ _).trans (hN.trans hn')]
  have h : |t|^2*(order+((n:ℝ)+m)+1) ≤ (n:ℝ)*(2*n) :=
    mul_le_mul a b (by positivity [order_pos]) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (term_nn ..),abs_of_nonneg (term_nn ..),step]
  apply mul_le_mul_of_nonneg_right _ (term_nn ..)
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (n:ℝ)]
end LatticeShiftedRemainder

end

section
namespace LatticeTiltMoments
open Real Filter MeasureTheory LatticeWalkGreen LatticeCosineTransform
open LatticeAngularWeightedLaw LatticeAngularStatistics LatticeAngularDrift LatticeDoobEndpointMeasure LatticeAllRadialMoments
open scoped Topology ENNReal
lemma plain {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => expect H x n (fun y => squared n y^k)) atTop (𝓝 (coefficient k)) := by
  apply (all_moments hp hm x k).congr
  intro n
  exact (moment_formula hp x n k).symm.trans (integral_law H hp x n (fun s => s^k))
noncomputable def limitMoment (j m k : ℕ) := (j+2:ℝ)*(coefficient k+coefficient (k+2*m))
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (k : ℕ) :
    Tendsto (fun n : ℕ => moment (measure H x n (tilt j m c n)) k) atTop (𝓝 (limitMoment j m k)) := by
  have e := ((plain hp hm x k).add (plain hp hm x (k+2*m))).const_mul (j+2:ℝ)
  have a := (statistics hp hm j hj k x).const_mul c
  have l := e.add a
  simp only [mul_zero,add_zero] at l
  apply l.congr
  intro n
  have nn := fun y => zero_le_one.trans (tilt_one j m hm' c hc n y)
  rw [moment,LatticeAngularWeightedLaw.integral hp _ _ nn]
  have eq : (fun y => tilt j m c n y*squared n y^k) = fun y =>
      (j+2:ℝ)*(squared n y^k+squared n y^(k+2*m))+
      c*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y) := by
    funext y; dsimp only [tilt,baseline]; rw [pow_add]
    have sn : 0 ≤ squared n y := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
    have id : squared n y^((k:ℝ)+exponent j/2)=squared n y^k*squared n y^(exponent j/2) := by
      rw [Real.rpow_add_of_nonneg sn (Nat.cast_nonneg _) (show 0 ≤ exponent j/2 by dsimp [exponent]; positivity [LatticeHarmonicProfile.order_pos]),Real.rpow_natCast]
    rw [id]; ring
  rw [eq,additive,scale,scale,additive]
  rfl
lemma tail (j m : ℕ) (t : ℝ) :
    Tendsto (fun k => weight t k*limitMoment j m k) atTop (𝓝 0) := by
  have l := ((LatticeShiftedRemainder.tends_zero 0 t).add (LatticeShiftedRemainder.tends_zero (2*m) t)).const_mul (j+2:ℝ)
  simp only [add_zero,mul_zero] at l
  apply l.congr; intro k
  dsimp only [LatticeShiftedRemainder.term,weight,limitMoment]; rw [Nat.add_zero]; ring
lemma nonzero {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) :
    finite H x n (tilt j m c n) ≠ 0 := by
  have low := tilt_one j m hm' c hc n
  have a := monotone hp x n low
  rw [unit hp hm.1] at a
  intro e
  have h := LatticeFiniteMomentLimit.mass (finite H x n (tilt j m c n))
  have z : ((finite H x n (tilt j m c n)).mass:ℝ)=0 := by rw [e]; simp
  rw [z] at h
  change (∫ s,s^0 ∂measure H x n (tilt j m c n))=0 at h
  rw [LatticeAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (low y))] at h
  simp only [pow_zero,mul_one] at h; linarith
end LatticeTiltMoments

end

section
namespace LatticeTiltWeak
open Real Filter MeasureTheory LatticeWalkGreen LatticeAngularDrift LatticeAllRadialMoments
open LatticeCosineTransform LatticeAngularWeightedLaw LatticeTiltMoments LatticeRadialSupport
open scoped Topology ENNReal
lemma bn (j m : ℕ) (s : ℝ) : 0 ≤ baseline j m s := by
  unfold baseline; positivity [Even.pow_nonneg (even_two_mul m) s]
lemma bm (j m : ℕ) : Measurable (fun s => ENNReal.ofReal (baseline j m s)) := by unfold baseline; fun_prop
lemma base_int (j m : ℕ) : Integrable (baseline j m) target := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  exact ((integrable_const 1).add (target_int (2*m))).const_mul _
noncomputable def reference (j m : ℕ) : FiniteMeasure ℝ :=
  ⟨target.withDensity (fun s => ENNReal.ofReal (baseline j m s)), isFiniteMeasure_withDensity_ofReal (base_int j m).2⟩
lemma moment_ref (j m k : ℕ) : moment (reference j m) k=limitMoment j m k := by
  change (∫ s,s^k ∂target.withDensity (fun s => ENNReal.ofReal (baseline j m s)))=_
  rw [integral_withDensity_eq_integral_toReal_smul (bm j m) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have eq (s : ℝ) : (ENNReal.ofReal (baseline j m s)).toReal • s^k =
      (j+2:ℝ)*(s^k+s^(k+2*m)) := by rw [ENNReal.toReal_ofReal (bn ..),smul_eq_mul,baseline,pow_add]; ring
  simp_rw [eq]; rw [integral_const_mul,integral_add (target_int k) (target_int _),
    LatticeGammaRadialMoments.moments,LatticeGammaRadialMoments.moments]; rfl
lemma ref_int (j m k : ℕ) : Integrable (fun s : ℝ => s^k) (reference j m : Measure ℝ) := by
  by_contra h
  have e := moment_ref j m k
  rw [moment,integral_undef h] at e
  dsimp only [limitMoment] at e
  have p : (0:ℝ) < (j+2:ℝ)*(coefficient k+coefficient (k+2*m)) := by positivity [LatticeRadialFactorials.cpos k,LatticeRadialFactorials.cpos (k+2*m)]
  exact p.ne e
theorem weak {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) :
    Tendsto (fun n => finite H x n (tilt j m c n)) atTop (𝓝 (reference j m)) := by
  have non : reference j m ≠ 0 := by
    intro h; have e := moment_ref j m 0
    rw [h,moment] at e; simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure] at e
    have u : 0 < limitMoment j m 0 := by unfold limitMoment; positivity [LatticeRadialFactorials.cpos 0,LatticeRadialFactorials.cpos (0+2*m)]
    exact u.ne e
  apply LatticeFiniteMomentLimit.weak _ _ (nonzero hp hm x j m hm' c hc) non
    (fun n k => integ ..) (ref_int j m) (fun n => support ..)
  · exact (withDensity_absolutelyContinuous target _).ae_le target_nn
  · intro k; rw [moment_ref]; exact weighted hp hm x j hj m hm' c hc k
  · intro t; simp_rw [moment_ref]; exact tail j m t
end LatticeTiltWeak

end

section
namespace LatticeAngularRadialTests
open MeasureTheory Filter Real LatticeWalkGreen LatticeAngularWeightedLaw LatticeAngularStatistics LatticeAngularDrift
open scoped Topology BoundedContinuousFunction
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y))) atTop (𝓝 0) := by
  obtain ⟨m,h⟩ := exists_nat_ge (exponent j/2)
  have b : exponent j/2 ≤ (2*m:ℕ) := h.trans (by exact_mod_cast (show m ≤ 2*m by omega))
  have lim (c : ℝ) (hc : |c| ≤ 1) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (LatticeTiltWeak.weak hp hm x j hj m b c hc) f
  have diff := (lim 1 (by norm_num)).sub (lim 0 (by norm_num))
  rw [sub_self] at diff
  apply diff.congr; intro n
  have eq (c : ℝ) (hc : |c| ≤ 1) :
      (∫ s,f s ∂(finite H x n (tilt j m c n) : Measure ℝ)) =
      expect H x n (fun y => baseline j m (squared n y)*f (squared n y)) +
      c*expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y)) := by
    rw [show (finite H x n (tilt j m c n) : Measure ℝ) = measure H x n (tilt j m c n) by rfl,
      LatticeAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (tilt_one j m b c hc n y))]
    simp only [tilt,add_mul,mul_assoc,additive,scale]
  rw [eq _ (by norm_num),eq _ (by norm_num)]; ring
end LatticeAngularRadialTests

end

section
namespace LatticeGammaOrigin
open MeasureTheory ProbabilityTheory Filter Real Set LatticeRadialSupport LatticeHarmonicProfile
open scoped Topology
lemma at_zero : target (Iic 0)=0 := by
  have s : target ({0}:Set ℝ)=0 := withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have a : (Iic 0 : Set ℝ) =ᵐ[target] ({0}:Set ℝ) := by
    filter_upwards [target_nn] with x hx
    change (x ≤ 0) = (x = 0); exact propext ⟨fun h => le_antisymm h hx, fun h => h.le⟩
  exact (measure_congr a).trans s
end LatticeGammaOrigin

end

section
namespace LatticeAngularUnweighted
open MeasureTheory Filter Real Set LatticeWalkGreen LatticeAngularWeightedLaw LatticeAngularStatistics LatticeAngularDrift LatticeHarmonicProfile LatticeRadialSupport LatticeDoobEndpointMeasure
open scoped Topology BoundedContinuousFunction
noncomputable def cutoff (f : ℝ →ᵇ ℝ) {d a : ℝ} (dp : 0 < d) (an : 0 ≤ a) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => f s/(max d s)^a)
    (f.continuous.div ((Real.continuous_rpow_const an).comp (continuous_const.max continuous_id))
      (fun s => (Real.rpow_pos_of_pos (dp.trans_le (le_max_left ..)) a).ne'))
    (‖f‖/d^a) (fun s => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos (dp.trans_le (le_max_left ..)) a)]
      apply div_le_div₀ (norm_nonneg f) (f.norm_coe_le_norm s) (Real.rpow_pos_of_pos dp a)
        (Real.rpow_le_rpow dp.le (le_max_left ..) an))
lemma difference {H : Field} (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y-g y)=expect H x n f-expect H x n g := by
  have eq : (fun y => f y-g y) = fun y => f y + (-1)*g y := by funext y; ring
  rw [eq,additive,scale]; ring
lemma abs_bound {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (f g : Site → ℝ) (h : ∀ y, |f y| ≤ g y) :
    |expect H x n f| ≤ expect H x n g := by
  have l := monotone hp x n (f:=fun y => (-1)*g y) (g:=f) (fun y => by linarith only [(abs_le.mp (h y)).1])
  rw [scale] at l
  exact abs_le.mpr ⟨by linarith,monotone hp x n (fun y => (abs_le.mp (h y)).2)⟩

end LatticeAngularUnweighted

end

section
namespace LatticeChebyshevSpan
open Polynomial Polynomial.Chebyshev
noncomputable def basis (j : ℕ) := U ℝ (j:ℤ)
theorem spans {P : ℝ[X] → Prop} (add : ∀ f g,P f → P g → P (f+g))
    (scale : ∀ (c : ℝ) f,P f → P (C c*f)) (each : ∀ j,P (basis j)) (p : ℝ[X]) : P p := by
  have half : C (1/2:ℝ)*2 = (1:ℝ[X]) := by
    have v := congrArg (C : ℝ →+* ℝ[X]) (show (1/2:ℝ)*2=1 by norm_num)
    simpa only [map_mul,map_ofNat,map_one] using v
  have h (k j : ℕ) : P (X^k*basis j) := by
    induction k generalizing j with
    | zero => simpa using each j
    | succ k ih =>
      cases j with
      | zero =>
        have e : X^(k+1)*basis 0 = C (1/2:ℝ)*(X^k*basis 1) := by
          simp only [basis,Nat.cast_zero,Nat.cast_one,U_zero,U_one,mul_one,pow_succ]
          linear_combination -(X^k*X)*half
        rw [e]; exact scale _ _ (ih 1)
      | succ j =>
        have r : basis (j+2) = 2*X*basis (j+1)-basis j := by simpa [basis,Nat.cast_add] using U_add_two ℝ (j:ℤ)
        have e : X^(k+1)*basis (j+1) = C (1/2:ℝ)*(X^k*basis (j+2)+X^k*basis j) := by
          rw [r,pow_succ]; linear_combination -(X^k*X*basis (j+1))*half
        rw [e]; exact scale _ _ (add _ _ (ih _) (ih _))
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact add _ _ hf hg
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    apply scale; simpa [basis] using h n 0
end LatticeChebyshevSpan

end

section
namespace LatticeAngularDensity
open Real MeasureTheory Set
open scoped ENNReal
noncomputable def density (θ : ℝ) := 2/π*(sin θ)^2
noncomputable def kernel (j : ℕ) (θ : ℝ) := sin ((j+1:ℝ)*θ)/sin θ
noncomputable def law : Measure ℝ := (volume.restrict (Ioc 0 π)).withDensity (fun θ => ENNReal.ofReal (density θ))
lemma nn (θ : ℝ) : 0 ≤ density θ := by dsimp [density]; positivity
lemma integral (f : ℝ → ℝ) : (∫ θ,f θ ∂law)=∫ θ in (0:ℝ)..π, density θ*f θ := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (f_meas:= by unfold density; fun_prop)
    (ae_of_all _ (fun θ => ENNReal.ofReal_lt_top)) f,intervalIntegral.integral_of_le pi_pos.le]
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul]
lemma integral_one : (∫ θ in (0:ℝ)..π,density θ)=1 := by
  simp [density,intervalIntegral.integral_const_mul,integral_sin_sq]
instance : IsProbabilityMeasure law := by
  have h := integral (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one,integral_one,Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩
lemma cos_integral (j : ℕ) (hj : 0 < j) : (∫ θ in (0:ℝ)..π,cos ((j:ℝ)*θ))=0 := by
  have e := intervalIntegral.mul_integral_comp_mul_left (f:=cos) (a:=0) (b:=π) (j:ℝ)
  rw [integral_cos,mul_zero,sin_zero,sub_zero,Real.sin_nat_mul_pi] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hj.ne')
theorem angular_integral (j : ℕ) (hj : 1 ≤ j) : (∫ θ,kernel j θ ∂law)=0 := by
  have eq (θ : ℝ) : density θ*kernel j θ = (1/π)*(cos ((j:ℝ)*θ)-cos (((j+2:ℕ):ℝ)*θ)) := by
    have trig := two_mul_sin_mul_sin ((j+1:ℝ)*θ) θ
    rw [show (j+1:ℝ)*θ-θ=(j:ℝ)*θ by ring,show (j+1:ℝ)*θ+θ=((j+2:ℕ):ℝ)*θ by push_cast; ring] at trig
    rw [←trig]; unfold density kernel
    by_cases h : sin θ=0
    · simp [h]
    · field_simp
  rw [integral]; simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    cos_integral _ (by omega),cos_integral _ (by omega)]
  ring
end LatticeAngularDensity

end

section
namespace LatticeAngularPolynomialTests
open Real Filter Set MeasureTheory Polynomial Polynomial.Chebyshev LatticeWalkGreen LatticeAngularStatistics LatticeRadialSupport
open LatticeAngularWeightedLaw LatticeDiscreteProfile LatticeHarmonicProfile LatticeChebyshevSpan
open scoped Topology BoundedContinuousFunction
noncomputable def value (p : ℝ[X]) (θ : ℝ) := p.eval (cos θ)
lemma int_val (p : ℝ[X]) : Integrable (value p) LatticeAngularDensity.law := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).bddAbove_image (f:=fun x => |p.eval x|) (by fun_prop)
  apply Integrable.of_bound (by unfold value; fun_prop) C
  exact ae_of_all _ (fun θ => hC ⟨cos θ,⟨neg_one_le_cos _,cos_le_one _⟩,rfl⟩)
lemma basis_kernel (j : ℕ) (θ : ℝ) (h : sin θ ≠ 0) : value (basis j) θ=LatticeAngularDensity.kernel j θ := by
  apply (eq_div_iff h).2
  simpa [value,basis] using U_real_cos θ (j:ℤ)
lemma basis_site (j : ℕ) (y : Site) : value (basis j) (angle y) = harmonic j y := by
  apply basis_kernel
  intro h
  have p : 0 < u y := positive_inside (by positivity) (by positivity)
  rw [u,polar,show sin ((z y).arg*order)=0 from h,mul_zero] at p
  exact (lt_irrefl _ p)
lemma basis_mean (j : ℕ) (hj : 1 ≤ j) : (∫ θ,value (basis j) θ ∂LatticeAngularDensity.law)=0 := by
  rw [←LatticeAngularDensity.angular_integral j hj]; apply integral_congr_ae
  unfold LatticeAngularDensity.law
  apply (ae_withDensity_iff (by unfold LatticeAngularDensity.density; fun_prop)).2
  exact ae_of_all _ fun θ h => basis_kernel j θ (fun eq => h (by simp [LatticeAngularDensity.density,eq]))
end LatticeAngularPolynomialTests

end

section

namespace LatticeAngleRange
open Real Set MeasureTheory LatticeHarmonicProfile LatticeDiscreteProfile LatticeAngularStatistics LatticeWalkGreen
theorem site (y : Site) : angle y ∈ Icc 0 π := by
  have h := LatticeWedgeDistance.angle (a:=(y.1:ℝ)+1) (b:=(y.2:ℝ)+1) (by positivity) (by positivity)
  exact ⟨mul_nonneg h.1 order_pos.le,order_angle ▸ mul_le_mul_of_nonneg_right h.2 order_pos.le⟩

theorem candidate : ∀ᵐ θ ∂LatticeAngularDensity.law,θ ∈ Icc 0 π := by
  unfold LatticeAngularDensity.law
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => ⟨h.1.le,h.2⟩))
end LatticeAngleRange

end

section
namespace LatticeJointTests
open Real Filter Set MeasureTheory Polynomial LatticeWalkGreen LatticeAngularStatistics LatticeRadialSupport
open LatticeAngularWeightedLaw LatticeAngularPolynomialTests
open scoped Topology BoundedContinuousFunction
lemma constant {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H) (x : Site) (n : ℕ) (c : ℝ) :
    expect H x n (fun _ => c) = c := by simpa [unit hp hm.1] using scale H x n (fun _ => 1) c

end LatticeJointTests

end

section
namespace LatticeReverseAngleRange
open Real Set MeasureTheory LatticeHarmonicProfile LatticeDualGeometry LatticeReverseAngularStatistics LatticeWalkGreen
theorem site (y : Site) : angle y ∈ Icc 0 π := by
  have h := LatticeWedgeDistance.angle (a:=(y.1:ℝ)+1) (b:=LatticeDualCoordinates.ordinate y.2) (by positivity) (by linarith [LatticeDualCoordinates.ordinate_pos y.2,Nat.cast_nonneg (α:=ℝ) y.2])
  exact ⟨mul_nonneg h.1 order_pos.le,order_angle ▸ mul_le_mul_of_nonneg_right h.2 order_pos.le⟩

end LatticeReverseAngleRange

end

section
namespace LatticeReverseAngularWeightedLaw
open Real Filter MeasureTheory LatticeWalkGreen LatticeReverseRadialLaw LatticeReverseAngularStatistics LatticeHarmonicProfile LatticeAngularDrift
open scoped ENNReal Topology
noncomputable def expect (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) := (LatticeDualGreen.op^n) (fun y => H y*f y) x/H x
lemma additive (H : Field) (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y+g y)=expect H x n f+expect H x n g := by
  unfold expect; simp_rw [mul_add]; change (LatticeDualGreen.op^n) ((fun y => H y*f y)+(fun y => H y*g y)) x/H x=_
  rw [map_add,Pi.add_apply,add_div]
lemma scale (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) (c : ℝ) :
    expect H x n (fun y => c*f y)=c*expect H x n f := by
  unfold expect; simp_rw [mul_left_comm _ c]
  change (LatticeDualGreen.op^n) (c • (fun y => H y*f y)) x/H x=_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]; ring
lemma monotone {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) {f g : Site → ℝ} (h : ∀ y,f y ≤ g y) :
    expect H x n f ≤ expect H x n g :=
  div_le_div_of_nonneg_right (LatticeReverseOccupation.powmono n (fun y => mul_le_mul_of_nonneg_left (h y) (hp y).le) x) (hp x).le
lemma unit {H : Field} (hp : ∀ x,0 < H x) (hm : ∀ x,LatticeDualBarrier.R H x=H x) (x : Site) (n : ℕ) :
    expect H x n (fun _ => 1) = 1 := by
  letI := probability hp hm x n
  simpa [expect] using (integral_law H hp x n (fun _ => 1)).symm
noncomputable def measure (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw (fun y => H y*w y) (squared n) n x
lemma integ (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) (g : ℝ → ℝ) :
    Integrable g (measure H x n w) := (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
lemma support (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : ∀ᵐ s ∂measure H x n w,0 ≤ s :=
  Measure.ae_smul_measure (LatticeReverseRadialLaw.raw_nn _ _ (fun y => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma integral {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) {w : Site → ℝ} (nn : ∀ y,0 ≤ w y) (g : ℝ → ℝ) :
    (∫ s,g s ∂measure H x n w) = expect H x n (fun y => w y*g (squared n y)) := by
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,
    integral_raw _ (fun y => mul_nonneg (hp y).le (nn y))]
  unfold expect; simp_rw [mul_assoc]; ring
noncomputable def finite (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : FiniteMeasure ℝ :=
  ⟨measure H x n w, (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).1 (integ H x n w (fun _ => 1))⟩

open LatticeAngularWeightedLaw (baseline)
noncomputable def tilt (j m : ℕ) (c : ℝ) (n : ℕ) (y : Site) :=
  baseline j m (squared n y) + c*(squared n y^(exponent j/2)*harmonic j y)

lemma tilt_one (j m : ℕ) (hm : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) (y : Site) :
    1 ≤ tilt j m c n y := by
  let s := squared n y
  let a := exponent j/2
  have sn : 0 ≤ s := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  have bp : 0 ≤ s^(2*m) := pow_nonneg sn _
  have bd : s^a ≤ 1+s^(2*m) := by
    rcases le_total s 1 with h|h
    · linarith [Real.rpow_le_one sn h an]
    · have u := Real.rpow_le_rpow_of_exponent_le h hm
      rw [Real.rpow_natCast] at u; linarith
  have u := mul_le_mul bd (harmonic_bound j y) (abs_nonneg _) (by linarith)
  have v := mul_le_mul_of_nonneg_right hc (abs_nonneg (s^a*harmonic j y))
  have e := neg_abs_le (c*(s^a*harmonic j y))
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at e
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at v
  change 1 ≤ (j+2:ℝ)*(1+s^(2*m))+c*(s^a*harmonic j y)
  nlinarith only [bp,u,v,e]
end LatticeReverseAngularWeightedLaw

end

section
namespace LatticeReverseTiltMoments
open Real Filter MeasureTheory LatticeWalkGreen LatticeCosineTransform
open LatticeReverseAngularWeightedLaw LatticeReverseAngularStatistics LatticeAngularDrift LatticeReverseRadialLaw LatticeAllRadialMoments
open scoped Topology ENNReal
lemma plain {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => expect H x n (fun y => squared n y^k)) atTop (𝓝 (coefficient k)) := by
  apply (LatticeReverseDoobMoments.moments hp hm x k).congr
  intro n
  exact (moment_formula hp x n k).symm.trans (integral_law H hp x n (fun s => s^k))
open LatticeTiltMoments (limitMoment)
open LatticeAngularWeightedLaw (baseline)
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (k : ℕ) :
    Tendsto (fun n : ℕ => moment (measure H x n (tilt j m c n)) k) atTop (𝓝 (limitMoment j m k)) := by
  have e := ((plain hp hm x k).add (plain hp hm x (k+2*m))).const_mul (j+2:ℝ)
  have a := (statistics hp hm j hj k x).const_mul c
  have l := e.add a
  simp only [mul_zero,add_zero] at l
  apply l.congr
  intro n
  have nn := fun y => zero_le_one.trans (tilt_one j m hm' c hc n y)
  rw [moment,LatticeReverseAngularWeightedLaw.integral hp _ _ nn]
  have eq : (fun y => tilt j m c n y*squared n y^k) = fun y =>
      (j+2:ℝ)*(squared n y^k+squared n y^(k+2*m))+
      c*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y) := by
    funext y; dsimp only [tilt,baseline]; rw [pow_add]
    have sn : 0 ≤ squared n y := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
    have id : squared n y^((k:ℝ)+exponent j/2)=squared n y^k*squared n y^(exponent j/2) := by
      rw [Real.rpow_add_of_nonneg sn (Nat.cast_nonneg _) (show 0 ≤ exponent j/2 by dsimp [exponent]; positivity [LatticeHarmonicProfile.order_pos]),Real.rpow_natCast]
    rw [id]; ring
  rw [eq,additive,scale,scale,additive]
  rfl
lemma nonzero {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) :
    finite H x n (tilt j m c n) ≠ 0 := by
  have low := tilt_one j m hm' c hc n
  have a := monotone hp x n low
  rw [unit hp hm.1] at a
  intro e
  have h := LatticeFiniteMomentLimit.mass (finite H x n (tilt j m c n))
  have z : ((finite H x n (tilt j m c n)).mass:ℝ)=0 := by rw [e]; simp
  rw [z] at h
  change (∫ s,s^0 ∂measure H x n (tilt j m c n))=0 at h
  rw [LatticeReverseAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (low y))] at h
  simp only [pow_zero,mul_one] at h; linarith
end LatticeReverseTiltMoments

end

section
namespace LatticeReverseTiltWeak
open Real Filter MeasureTheory LatticeWalkGreen LatticeAngularDrift LatticeAllRadialMoments
open LatticeCosineTransform LatticeReverseAngularWeightedLaw LatticeReverseTiltMoments LatticeRadialSupport
open scoped Topology ENNReal
open LatticeTiltWeak (reference moment_ref ref_int)
open LatticeTiltMoments (limitMoment tail)
theorem weak {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) :
    Tendsto (fun n => finite H x n (tilt j m c n)) atTop (𝓝 (reference j m)) := by
  have non : reference j m ≠ 0 := by
    intro h; have e := moment_ref j m 0
    rw [h,moment] at e; simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure] at e
    have u : 0 < limitMoment j m 0 := by unfold limitMoment; positivity [LatticeRadialFactorials.cpos 0,LatticeRadialFactorials.cpos (0+2*m)]
    exact u.ne e
  apply LatticeFiniteMomentLimit.weak _ _ (nonzero hp hm x j m hm' c hc) non
    (fun n k => integ ..) (ref_int j m) (fun n => support ..)
  · exact (withDensity_absolutelyContinuous target _).ae_le target_nn
  · intro k; rw [moment_ref]; exact weighted hp hm x j hj m hm' c hc k
  · intro t; simp_rw [moment_ref]; exact tail j m t
end LatticeReverseTiltWeak

end

section
namespace LatticeReverseAngularRadialTests
open MeasureTheory Filter Real LatticeWalkGreen LatticeReverseAngularWeightedLaw LatticeReverseAngularStatistics LatticeAngularDrift
open scoped Topology BoundedContinuousFunction
open LatticeAngularWeightedLaw (baseline)
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y))) atTop (𝓝 0) := by
  obtain ⟨m,h⟩ := exists_nat_ge (exponent j/2)
  have b : exponent j/2 ≤ (2*m:ℕ) := h.trans (by exact_mod_cast (show m ≤ 2*m by omega))
  have lim (c : ℝ) (hc : |c| ≤ 1) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (LatticeReverseTiltWeak.weak hp hm x j hj m b c hc) f
  have diff := (lim 1 (by norm_num)).sub (lim 0 (by norm_num))
  rw [sub_self] at diff
  apply diff.congr; intro n
  have eq (c : ℝ) (hc : |c| ≤ 1) :
      (∫ s,f s ∂(finite H x n (tilt j m c n) : Measure ℝ)) =
      expect H x n (fun y => baseline j m (squared n y)*f (squared n y)) +
      c*expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y)) := by
    rw [show (finite H x n (tilt j m c n) : Measure ℝ) = measure H x n (tilt j m c n) by rfl,
      LatticeReverseAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (tilt_one j m b c hc n y))]
    simp only [tilt,add_mul,mul_assoc,additive,scale]
  rw [eq _ (by norm_num),eq _ (by norm_num)]; ring
end LatticeReverseAngularRadialTests

end

section
namespace LatticeReverseAngularUnweighted
open MeasureTheory Filter Real Set LatticeWalkGreen LatticeReverseAngularWeightedLaw LatticeReverseAngularStatistics LatticeAngularDrift LatticeHarmonicProfile LatticeRadialSupport LatticeReverseRadialLaw
open scoped Topology BoundedContinuousFunction
open LatticeAngularUnweighted (cutoff)
lemma difference {H : Field} (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y-g y)=expect H x n f-expect H x n g := by
  have eq : (fun y => f y-g y) = fun y => f y + (-1)*g y := by funext y; ring
  rw [eq,additive,scale]; ring
lemma abs_bound {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (f g : Site → ℝ) (h : ∀ y, |f y| ≤ g y) :
    |expect H x n f| ≤ expect H x n g := by
  have l := monotone hp x n (f:=fun y => (-1)*g y) (g:=f) (fun y => by linarith only [(abs_le.mp (h y)).1])
  rw [scale] at l
  exact abs_le.mpr ⟨by linarith,monotone hp x n (fun y => (abs_le.mp (h y)).2)⟩

end LatticeReverseAngularUnweighted

end

section
namespace LatticeReverseAngularPolynomialTests
open Real Filter Set MeasureTheory Polynomial Polynomial.Chebyshev LatticeWalkGreen LatticeReverseAngularStatistics LatticeRadialSupport
open LatticeReverseAngularWeightedLaw LatticeDualGeometry LatticeHarmonicProfile LatticeChebyshevSpan
open scoped Topology BoundedContinuousFunction
open LatticeAngularPolynomialTests (value int_val basis_kernel basis_mean)
lemma basis_site (j : ℕ) (y : Site) : value (basis j) (angle y) = harmonic j y := by
  apply basis_kernel
  intro h
  have p : 0 < u y := LatticeReverseAngularDoob.positive y
  rw [u,polar,show sin ((z y).arg*order)=0 from h,mul_zero] at p
  exact (lt_irrefl _ p)
end LatticeReverseAngularPolynomialTests

end

section
namespace LatticeReverseJointTests
open Real Filter Set MeasureTheory Polynomial LatticeWalkGreen LatticeReverseAngularStatistics LatticeRadialSupport
open LatticeReverseAngularWeightedLaw LatticeReverseAngularPolynomialTests
open scoped Topology BoundedContinuousFunction
open LatticeAngularPolynomialTests (value int_val)
lemma constant {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (n : ℕ) (c : ℝ) :
    expect H x n (fun _ => c) = c := by simpa [unit hp hm.1] using scale H x n (fun _ => 1) c

end LatticeReverseJointTests

end

section
namespace LatticeCutoffJointTests
open Real Filter Set MeasureTheory Polynomial Polynomial.Chebyshev LatticeWalkGreen LatticeChebyshevSpan
open LatticeAngularPolynomialTests (value int_val basis_mean)
open LatticeHarmonicProfile (order_pos)
open LatticeAngularDrift (exponent)
open LatticeCanonicalHarmonics (normalized)
open LatticeRadialSupport (target)
open scoped Topology BoundedContinuousFunction
def Away (f : ℝ →ᵇ ℝ) := ∃ d : ℝ,0 < d ∧ ∀ s,s ≤ d → f s=0
lemma away_mul {f : ℝ →ᵇ ℝ} (h : Away f) (g : ℝ →ᵇ ℝ) : Away (f*g) := by
  obtain ⟨d,dp,b⟩ := h
  exact ⟨d,dp,fun s hs => by simp [b s hs]⟩
noncomputable def mean (r : Bool) := if r then LatticeReverseAngularWeightedLaw.expect else LatticeAngularWeightedLaw.expect
noncomputable def angle (r : Bool) := if r then LatticeReverseAngularStatistics.angle else LatticeAngularStatistics.angle
noncomputable def sq (r : Bool) := if r then LatticeReverseAngularStatistics.squared else LatticeAngularStatistics.squared
noncomputable def mode (r : Bool) := if r then LatticeReverseAngularStatistics.harmonic else LatticeAngularStatistics.harmonic
lemma add (r : Bool) (H : Field) (x : Site) (n : ℕ) (f g : Site → ℝ) :
    mean r H x n (fun y => f y+g y)=mean r H x n f+mean r H x n g := by
  cases r
  exacts [LatticeAngularWeightedLaw.additive ..,LatticeReverseAngularWeightedLaw.additive ..]
lemma scale (r : Bool) (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) (c : ℝ) :
    mean r H x n (fun y => c*f y)=c*mean r H x n f := by
  cases r
  exacts [LatticeAngularWeightedLaw.scale ..,LatticeReverseAngularWeightedLaw.scale ..]
lemma basis_site (r : Bool) (j : ℕ) (y : Site) : value (basis j) (angle r y)=mode r j y := by
  cases r
  exacts [LatticeAngularPolynomialTests.basis_site ..,LatticeReverseAngularPolynomialTests.basis_site ..]
lemma weighted (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (hm : normalized r H) (x : Site)
    (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => mean r H x n (fun y => (sq r n y^(exponent j/2)*mode r j y)*f (sq r n y))) atTop (𝓝 0) := by
  cases r
  exacts [LatticeAngularRadialTests.weighted hp hm x j hj f,LatticeReverseAngularRadialTests.weighted hp hm x j hj f]
lemma radial (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (hm : normalized r H) (x : Site) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => mean r H x n (fun y => f (sq r n y))) atTop (𝓝 (∫ s,f s ∂target)) := by
  cases r
  · apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (LatticeRadialWeakLimit.weak hp hm x) f).congr; intro n
    exact LatticeDoobEndpointMeasure.integral_law H hp x n f
  · apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (LatticeReverseRadialLaw.weak hp hm x) f).congr; intro n
    exact LatticeReverseRadialLaw.integral_law H hp x n f

lemma unweighted (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (hm : normalized r H) (x : Site)
    (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) (hf : Away f) :
    Tendsto (fun n => mean r H x n (fun y => mode r j y*f (sq r n y))) atTop (𝓝 0) := by
  obtain ⟨d,dp,vanish⟩ := hf
  let a := exponent j/2
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  apply (weighted r hp hm x j hj (LatticeAngularUnweighted.cutoff f dp an)).congr
  intro n; congr 1; funext y
  let s := sq r n y
  change (s^a*mode r j y)*(f s/(max d s)^a)=mode r j y*f s
  by_cases h : s ≤ d
  · simp [vanish s h]
  · rw [max_eq_right (le_of_not_ge h)]
    field_simp [(Real.rpow_pos_of_pos (dp.trans (lt_of_not_ge h)) a).ne']

lemma bounded_error (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (hm : normalized r H) (x : Site)
    (n : ℕ) (f g : Site → ℝ) (δ : ℝ) (e : ∀ y, |f y-g y| ≤ δ) :
    |mean r H x n f-mean r H x n g| ≤ δ := by
  cases r
  · change |LatticeAngularWeightedLaw.expect H x n f-LatticeAngularWeightedLaw.expect H x n g| ≤ δ
    rw [←LatticeAngularUnweighted.difference,←LatticeJointTests.constant hp hm x n δ]
    exact LatticeAngularUnweighted.abs_bound hp x n _ _ e
  · change |LatticeReverseAngularWeightedLaw.expect H x n f-LatticeReverseAngularWeightedLaw.expect H x n g| ≤ δ
    rw [←LatticeReverseAngularUnweighted.difference,←LatticeReverseJointTests.constant hp hm x n δ]
    exact LatticeReverseAngularUnweighted.abs_bound hp x n _ _ e
theorem polynomials (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized r H)
    (x : Site) (f : ℝ →ᵇ ℝ) (hf : Away f) (p : ℝ[X]) :
    Tendsto (fun n => mean r H x n (fun y => value p (angle r y)*f (sq r n y)))
      atTop (𝓝 ((∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target))) := by
  apply LatticeChebyshevSpan.spans (P:=fun p => Tendsto (fun n => mean r H x n (fun y => value p (angle r y)*f (sq r n y)))
      atTop (𝓝 ((∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)))) _ _ _ p
  · intro a b la lb
    have e (θ : ℝ) : value (a+b) θ = value a θ + value b θ := by simp [value]
    simp_rw [e,add_mul,LatticeCutoffJointTests.add,integral_add (int_val a) (int_val b),add_mul]
    exact la.add lb
  · intro c a la
    have e (θ : ℝ) : value (C c*a) θ = c*value a θ := by simp [value]
    simp_rw [e,mul_assoc,scale,integral_const_mul,mul_assoc]
    exact la.const_mul c
  · intro j
    cases j with
    | zero =>
      have e (θ : ℝ) : value (basis 0) θ=1 := by simp [value,basis]
      simp_rw [e,one_mul]; simp only [integral_const,probReal_univ,one_smul,one_mul]
      exact radial r hp hm x f
    | succ j =>
      simp_rw [basis_site,basis_mean (j+1) (by omega),zero_mul]
      exact unweighted r hp hm x _ (by omega) f hf

theorem factor (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized r H)
    (x : Site) (f g : ℝ →ᵇ ℝ) (hf : Away f) :
    Tendsto (fun n => mean r H x n (fun y => g (angle r y)*f (sq r n y))) atTop
      (𝓝 ((∫ θ,g θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target))) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  apply Metric.tendsto_nhds.mpr; intro ε he
  let δ := ε/(4*(1+‖f‖))
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p,close⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun r => g (arccos r))
    ((g.continuous.comp continuous_arccos).continuousOn) δ dp
  have pointwise (θ : ℝ) (h : θ ∈ Icc 0 π) : |g θ-value p θ| ≤ δ := by
    have b := close (cos θ) ⟨neg_one_le_cos _,cos_le_one _⟩
    rw [Real.arccos_cos h.1 h.2,abs_sub_comm] at b; exact b.le
  have e (n : ℕ) : |mean r H x n (fun y => g (angle r y)*f (sq r n y)) -
      mean r H x n (fun y => value p (angle r y)*f (sq r n y))| ≤ δ*‖f‖ := by
    apply bounded_error r hp hm; intro y
    rw [←sub_mul,abs_mul]
    exact mul_le_mul (pointwise _ (show angle r y ∈ Icc 0 π by cases r; exacts [LatticeAngleRange.site y,LatticeReverseAngleRange.site y])) (f.norm_coe_le_norm _) (abs_nonneg _) dp.le
  have b : |(∫ θ,g θ ∂LatticeAngularDensity.law)-(∫ θ,value p θ ∂LatticeAngularDensity.law)| ≤ δ := by
    rw [←integral_sub (BoundedContinuousFunction.integrable LatticeAngularDensity.law g) (int_val p)]
    have w := norm_integral_le_of_norm_le_const (f:=fun θ => g θ-value p θ)
      (LatticeAngleRange.candidate.mono (fun y hy => pointwise y hy))
    simpa using w
  have bf : |∫ s,f s ∂target| ≤ ‖f‖ := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=target) (f:=fun s => f s) (ae_of_all _ fun s => f.norm_coe_le_norm s))
  let A := (∫ θ,g θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)
  let B := (∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)
  have lim := polynomials r hp hm x f hf p
  have ab : |B-A| ≤ δ*‖f‖ := by
    dsimp [A,B]; rw [←sub_mul,abs_mul,abs_sub_comm (∫ θ,value p θ ∂LatticeAngularDensity.law)]
    exact mul_le_mul b bf (abs_nonneg _) dp.le
  have de : δ*(4*(1+‖f‖))=ε := div_mul_cancel₀ ε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  let u := mean r H x n (fun y => g (angle r y)*f (sq r n y))
  let v := mean r H x n (fun y => value p (angle r y)*f (sq r n y))
  change |v-B| < ε/4 at hn
  change |u-A| < ε
  have r : |u-v| ≤ δ*‖f‖ := e n
  nlinarith only [abs_sub_le u v A,abs_sub_le v B A,ab,hn,r,de,dp,he]
end LatticeCutoffJointTests

end

section
open OMA.S_oeis_a361190
namespace LatticeWordSlacks
abbrev Word := List (Fin 3)
abbrev Point := ℤ × ℤ

def shift (w : Word) : Point := ((w.count 0:ℤ)-w.count 1,2*(w.count 1:ℤ)-w.count 2)
def slack (p : Point) : Point := (p.2,p.1-p.2)
def good (p : Point) := 0 ≤ p.1 ∧ 0 ≤ p.2
def legal (x : Point) (w : Word) := ∀ k, k ≤ w.length → good (x+shift (w.take k))

theorem shift_append (a b : Word) : shift (a++b)=shift a+shift b := by
  ext <;> simp [shift,List.count_append] <;> ring

theorem sum_shift (w : Word) : slack ((w.map step).sum)=shift w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : slack (step a+(w.map step).sum)=slack (step a)+slack ((w.map step).sum) := by
      ext <;> simp [slack] <;> ring
    change slack (step a+(w.map step).sum)=_
    rw [e,ih,show a::w=[a]++w by rfl,shift_append]
    congr 1; fin_cases a <;> decide

theorem registered {n : ℕ} (f : Fin n → Fin 3) (k : ℕ) : slack (pos f k)=shift ((List.ofFn f).take k) := by
  rw [←sum_shift,List.map_take,List.map_ofFn,List.sum_take_ofFn,pos,Finset.sum_filter]
  rfl

theorem length_counts (w : Word) : w.length=w.count 0+w.count 1+w.count 2 := by
  induction w with
  | nil => decide
  | cons a w ih => fin_cases a <;> simp [List.count_cons,ih] <;> omega

theorem return_counts {w : Word} {n : ℕ} (h : shift w=0) (len : w.length=4*n) :
    w.count 0=n ∧ w.count 1=n ∧ w.count 2=2*n := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change (w.count 0:ℤ)-w.count 1=0 at a
  change 2*(w.count 1:ℤ)-w.count 2=0 at b
  have := length_counts w
  omega

theorem legal_append (x : Point) (a b : Word) : legal x (a++b) ↔ legal x a ∧ legal (x+shift a) b := by
  constructor
  · intro hab
    constructor
    · intro k hk
      have h := hab k (by simp; omega)
      simpa only [List.take_append_of_le_length hk] using h
    · intro k hk
      have h := hab (a.length+k) (by simp [hk])
      simpa only [List.take_append,List.take_of_length_le (show a.length ≤ a.length+k by omega),
        Nat.add_sub_cancel_left,shift_append,add_assoc] using h
  · rintro ⟨ha,hb⟩ k hk
    by_cases less : k ≤ a.length
    · rw [List.take_append_of_le_length less]; exact ha k less
    · simp only [List.length_append] at hk
      simpa only [List.take_append,List.take_of_length_le (show a.length ≤ k by omega),shift_append,add_assoc]
        using hb (k-a.length) (by omega)

theorem registered_iff {n : ℕ} (w : Fin n → Fin 3) :
    ((∀ k ≤ n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w n=(0,0)) ↔
    legal (0,0) (List.ofFn w) ∧ shift (List.ofFn w)=0 := by
  have eq := registered w n
  rw [List.take_of_length_le (by simp)] at eq
  constructor
  · rintro ⟨p,e⟩
    refine ⟨?_,by rw [←eq,e]; rfl⟩
    intro k hk
    rw [←registered,show ((0,0):Point)=0 by rfl,zero_add]
    have h := p k (by simpa using hk)
    exact ⟨h.1,sub_nonneg.mpr h.2⟩
  · rintro ⟨p,e⟩
    constructor
    · intro k hk
      have h := p k (by simpa using hk)
      rw [show ((0,0):Point)=0 by rfl,zero_add,←registered] at h
      exact ⟨h.1,sub_nonneg.mp h.2⟩
    · rw [e] at eq
      have h1 := congrArg Prod.fst eq
      have h2 := congrArg Prod.snd eq
      change (pos w n).2=0 at h1
      change (pos w n).1-(pos w n).2=0 at h2
      exact Prod.ext (by dsimp; omega) h1
end LatticeWordSlacks

open Filter Topology OMA.S_oeis_a361190
end

section

namespace LatticeBinomialEnvelope
open Nat

theorem upper (n : ℕ) : (3*n+1)*(centralBinom n)^2 ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0<(n+1)^2 by positivity)
    have h := succ_mul_centralBinom_succ n
    calc
      _ = (3*(n+1)+1)*((n+1)*centralBinom (n+1))^2 := by ring
      _ = (3*(n+1)+1)*(2*(2*n+1)*centralBinom n)^2 := by rw [h]
      _ ≤ 16*(n+1)^2*((3*n+1)*centralBinom n^2) := by ring_nf; omega
      _ ≤ 16*(n+1)^2*16^n := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem pair_upper (n : ℕ) : (3*n+1)*(centralBinom (2*n)*centralBinom n) ≤ 64^n := by
  have h := Nat.mul_le_mul (upper (2*n)) (upper n)
  have h' : ((3*n+1)*(centralBinom (2*n)*centralBinom n))^2 ≤ (64^n)^2 := by
    calc
      _ ≤ ((3*(2*n)+1)*centralBinom (2*n)^2)*((3*n+1)*centralBinom n^2) := by
        rw [show ((3*n+1)*(centralBinom (2*n)*centralBinom n))^2=
          ((3*n+1)*centralBinom (2*n)^2)*((3*n+1)*centralBinom n^2) by ring]
        gcongr <;> omega
      _ ≤ _ := h
      _ = _ := by rw [pow_mul,←mul_pow,pow_right_comm]; norm_num
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) h'

end LatticeBinomialEnvelope

end

section
namespace LatticeWordExpectation
open Finset LatticeWordSlacks

noncomputable def avg (n : ℕ) (f : Word → ℝ) : ℝ :=
  match n with
  | 0 => f []
  | k+1 => avg k (fun w => f (0::w))/4+avg k (fun w => f (1::w))/4+avg k (fun w => f (2::w))/2

theorem mono {f g : Word → ℝ} (n : ℕ) (h : ∀ w,w.length=n → f w≤g w) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [avg]; gcongr <;> apply ih <;> intro w hw <;> apply h <;> simp [hw]

theorem scale (n : ℕ) (c : ℝ) (f : Word → ℝ) : avg n (fun w => c*f w)=c*avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem linear (n : ℕ) (f g h : Word → ℝ) :
    avg n (fun w => f w/4+g w/4+h w/2) = avg n f/4+avg n g/4+avg n h/2 := by
  induction n generalizing f g h with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem append (n m : ℕ) (f : Word → ℝ) :
    avg (n+m) f=avg n (fun u => avg m (fun v => f (u++v))) := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih => simp only [Nat.succ_add,avg,ih,List.cons_append]

theorem commute (n m : ℕ) (f : Word → Word → ℝ) :
    avg n (fun u => avg m (f u))=avg m (fun v => avg n (fun u => f u v)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,linear,ih]

theorem reverse (n : ℕ) (f : Word → ℝ) : avg n (fun w => f w.reverse)=avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,append,show 1+n=n+1 by omega,append]
    change avg n (fun w => f ((0::w).reverse))/4+avg n (fun w => f ((1::w).reverse))/4+
      avg n (fun w => f ((2::w).reverse))/2=_
    simp only [List.reverse_cons,avg,linear]
    rw [ih (fun w => f (w++[0])),ih (fun w => f (w++[1])),ih (fun w => f (w++[2]))]

noncomputable def wt (w : Word) := (1/4:ℝ)^(w.count 0+w.count 1)*(1/2:ℝ)^w.count 2

theorem as_sum (n : ℕ) (f : Word → ℝ) :
    avg n f=∑ u : Fin n → Fin 3, wt (List.ofFn u)*f (List.ofFn u) := by
  induction n generalizing f with
  | zero => simp [avg,wt]
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Fin.sum_univ_three]
    simp only [avg,ih]
    have cons (i : Fin 3) (u : Fin n → Fin 3) :
        List.ofFn (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3) (i,u))=i::List.ofFn u := by
      simp [Fin.consEquiv,List.ofFn_succ]
    simp_rw [cons]
    rw [Finset.sum_div,Finset.sum_div,Finset.sum_div]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intro u hu <;>
        simp [wt,List.count_cons,pow_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> ring
    · apply Finset.sum_congr rfl; intro u hu; simp [wt,List.count_cons,pow_succ]; ring
end LatticeWordExpectation

namespace LatticeFreeMode
open Nat

theorem factorial_mode (r k : ℕ) : r.factorial*r^k ≤ k.factorial*r^r := by
  by_cases le : k≤r
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le
    have b (j : ℕ) (hj : k+j≤r) : (k+j).factorial ≤ k.factorial*r^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
        calc
          _ ≤ r*(k.factorial*r^j) := Nat.mul_le_mul (by omega) (ih (by omega))
          _ = _ := by ring
    have h := Nat.mul_le_mul_right (r^k) (b t (by omega))
    rw [←ht] at h
    calc
      _ ≤ _ := h
      _ = k.factorial*r^(t+k) := by rw [pow_add]; ring
      _ = _ := by rw [show t+k=r by omega]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    have b (j : ℕ) : r.factorial*r^j ≤ (r+j).factorial := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show r+(j+1)=(r+j)+1 by omega,Nat.factorial_succ (r+j),pow_succ,←mul_assoc,mul_comm _ r]
        exact Nat.mul_le_mul (by omega) ih
    calc
      _ = (r.factorial*r^t)*r^r := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (b t)

theorem mode_weight (m u d l : ℕ) (hm : 0< m) (h : u+d+l=4*m) :
    2^l*m.factorial^2*(2*m).factorial ≤ 2^(2*m)*u.factorial*d.factorial*l.factorial := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul (factorial_mode m u) (factorial_mode m d)) (factorial_mode (2*m) l)
  rw [mul_pow,mul_pow] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0< m^(4*m) by positivity)
  calc
    _ = (m.factorial*m^u*(m.factorial*m^d))*((2*m).factorial*(2^l*m^l)) := by
      rw [←h,pow_add,pow_add]; ring
    _ ≤ _ := a
    _ = _ := by rw [show 4*m=(m+m)+2*m by omega,pow_add,pow_add]; ring

theorem peak (m u d l : ℕ) (hm : 0< m) (tot : u+d+l=4*m) :
    (3*m+1)*((4*m).choose l*(u+d).choose u)*2^l ≤ 4^(4*m) := by
  have a := Nat.choose_mul_factorial_mul_factorial (show l≤4*m by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show u≤u+d by omega)
  rw [show 4*m-l=u+d by omega] at a
  rw [show u+d-u=d by omega] at b
  have c := Nat.choose_mul_factorial_mul_factorial (show 2*m≤4*m by omega)
  have e := Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega)
  rw [show 4*m-2*m=2*m by omega] at c
  rw [show 2*m-m=m by omega] at e
  have eq : ((4*m).choose l*(u+d).choose u)*(u.factorial*d.factorial*l.factorial)=(4*m).factorial := by
    rw [←a,←b]; ring
  have center : (centralBinom (2*m)*centralBinom m)*(m.factorial^2*(2*m).factorial)=(4*m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,show 2*(2*m)=4*m by omega,←c,←e]; ring
  have md := mode_weight m u d l hm tot
  have result : ((4*m).choose l*(u+d).choose u)*2^l ≤ (centralBinom (2*m)*centralBinom m)*2^(2*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0< m.factorial^2*(2*m).factorial by positivity)
    calc
      _ = ((4*m).choose l*(u+d).choose u)*(2^l*m.factorial^2*(2*m).factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ md
      _ = ((4*m).factorial)*2^(2*m) := by rw [←eq]; ring
      _ = _ := by rw [←center]; ring
  calc
    _ = (3*m+1)*(((4*m).choose l*(u+d).choose u)*2^l) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ result
    _ = ((3*m+1)*(centralBinom (2*m)*centralBinom m))*2^(2*m) := by ring
    _ ≤ 64^m*2^(2*m) := Nat.mul_le_mul_right _ (LatticeBinomialEnvelope.pair_upper m)
    _ = _ := by rw [pow_mul,←mul_pow,pow_mul]; norm_num
end LatticeFreeMode

namespace LatticeFreeDensity
open LatticeWordSlacks LatticeWordExpectation Finset
private def sites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :=
  Finset.univ.filter (fun j => f j=i)
private theorem nsites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :
    (sites f i).card = (List.ofFn f).count i := by
  induction m with
  | zero => simp [sites]
  | succ m ih =>
    rw [sites,Fin.card_filter_univ_succ,List.ofFn_succ,List.count_cons]
    change (if f 0=i then (sites (fun j => f j.succ) i).card+1 else _) = _
    have hrec := ih (fun j => f j.succ)
    unfold sites at hrec
    by_cases h : f 0=i <;> simp [h,sites,hrec]

private theorem count_bound {t u d l : ℕ} (len : t=u+d+l) (S : Finset (Fin t → Fin 3))
    (counts : ∀ f ∈ S, (List.ofFn f).count 0=u ∧ (List.ofFn f).count 2=l) :
    S.card ≤ t.choose l*(u+d).choose u := by
  let allSets := (Finset.univ : Finset (Fin t)).powersetCard l
  let bundle := allSets.sigma (fun L => (Finset.univ \ L).powersetCard u)
  let enc (f : Fin t → Fin 3) : (Σ _ : Finset (Fin t), Finset (Fin t)) :=
    ⟨sites f 2, sites f 0⟩
  have total : bundle.card = t.choose l * (u+d).choose u := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _L ∈ allSets, (u+d).choose u := by
        apply Finset.sum_congr rfl
        intro L hL
        have sz := (Finset.mem_powersetCard.mp hL).2
        rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ L),sz]
        simp [show t-l=u+d by omega]
      _ = _ := by simp [allSets]
  rw [← total]
  change S.card ≤ bundle.card
  apply Finset.card_le_card_of_injOn enc
  · intro f hf
    have c := counts f hf
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(nsites f 2).trans c.2⟩,
      Finset.mem_powersetCard.mpr ⟨?_,(nsites f 0).trans c.1⟩⟩
    intro j hj
    have eq := (Finset.mem_filter.mp hj).2
    simpa [enc,sites,eq]
  · intro u _ v _ he
    have e1 := congrArg Sigma.fst he
    have e2 := congrArg (fun z : Σ _ : Finset (Fin t), Finset (Fin t) => z.2) he
    funext j
    have eL : u j=2 ↔ v j=2 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e1)
    have eU : u j=0 ↔ v j=0 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e2)
    have small (x y : Fin 3) (a : x=0 ↔ y=0) (b : x=2 ↔ y=2) : x=y := by
      fin_cases x <;> fin_cases y <;> simp_all
    exact small _ _ eU eL

theorem concentration (m : ℕ) (hm : 0< m) (z : Point) :
    (3*(m:ℝ)+1)*avg (4*m) (fun w => if shift w=z then 1 else 0) ≤ 1 := by
  classical
  let S := Finset.univ.filter (fun f : Fin (4*m) → Fin 3 => shift (List.ofFn f)=z)
  rw [as_sum]
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  change (3*(m:ℝ)+1)*(∑ f ∈ S,wt (List.ofFn f)) ≤ 1
  rcases S.eq_empty_or_nonempty with h|⟨f,hf⟩
  · simp [h]
  let w := List.ofFn f
  let u := w.count 0
  let d := w.count 1
  let l := w.count 2
  have length : u+d+l=4*m := by simpa [u,d,l,w] using (length_counts w).symm
  have ct (g) (hg : g∈S) : (List.ofFn g).count 0=u ∧ (List.ofFn g).count 1=d ∧ (List.ofFn g).count 2=l := by
    have eq := (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hf).2.symm
    have p := congrArg Prod.fst eq
    have q := congrArg Prod.snd eq
    change ((List.ofFn g).count 0:ℤ)-(List.ofFn g).count 1=(u:ℤ)-d at p
    change 2*((List.ofFn g).count 1:ℤ)-(List.ofFn g).count 2=2*(d:ℤ)-l at q
    have e := length_counts (List.ofFn g); rw [List.length_ofFn] at e
    omega
  have card := count_bound length.symm S (fun g h => ⟨(ct g h).1,(ct g h).2.2⟩)
  have weight (g) (hg : g∈S) : wt (List.ofFn g)=(2:ℝ)^l/4^(4*m) := by
    obtain ⟨h1,h2,h3⟩ := ct g hg
    rw [wt,h1,h2,h3,←length,pow_add (4:ℝ) (u+d) l]
    rw [show (4:ℝ)^l=2^l*2^l by rw [←mul_pow]; norm_num]
    simp only [one_div_pow]
    field_simp
  rw [Finset.sum_congr rfl weight,Finset.sum_const,nsmul_eq_mul]
  have mode := LatticeFreeMode.peak m u d l hm length
  have nbound := (Nat.mul_le_mul_right (2^l) (Nat.mul_le_mul_left (3*m+1) card)).trans mode
  have rb : (3*(m:ℝ)+1)*S.card*2^l ≤ (4:ℝ)^(4*m) := by exact_mod_cast nbound
  rw [←mul_div_assoc,←mul_div_assoc]
  exact (div_le_one (by positivity)).mpr (by simpa only [mul_assoc] using rb)
end LatticeFreeDensity

namespace LatticeWordSurvival
open LatticeWordSlacks (Word shift legal shift_append)
open LatticeTiltBarrier LatticeStripStop LatticeWordExpectation

def walkEnd (rev : Bool) (x : Site) (w : Word) := if rev then x-shift w else x+shift w
def admits (rev : Bool) (x : Site) (w : Word) := ∀ k≤w.length, good (walkEnd rev x (w.take k))

theorem ordinary (x : Site) (w : Word) : admits false x w ↔ legal x w := Iff.rfl

theorem walk_append (rev : Bool) (x : Site) (a b : Word) : walkEnd rev x (a++b)=walkEnd rev (walkEnd rev x a) b := by
  cases rev <;> simp [walkEnd,shift_append] <;> abel

private theorem nil_end (rev : Bool) (x : Site) : walkEnd rev x []=x := by
  have h : shift []=0 := by decide
  cases rev <;> simp [walkEnd,h]

theorem cons (rev : Bool) (x : Site) (i : Fin 3) (w : Word) :
    admits rev x (i::w) ↔ good x ∧ admits rev (walkEnd rev x [i]) w := by
  constructor
  · intro h
    refine ⟨by simpa [nil_end] using h 0 (by simp),?_⟩
    intro k hk
    have e := h (k+1) (by simp [hk])
    change good (walkEnd rev x ([i]++w.take k)) at e
    rwa [walk_append] at e
  · rintro ⟨g,h⟩ k hk
    cases k with
    | zero => simpa [nil_end] using g
    | succ k =>
      change good (walkEnd rev x ([i]++w.take k))
      rw [walk_append]
      exact h k (by simpa using hk)

theorem sum_live (rev : Bool) (n : ℕ) (x : Site) :
    (by classical exact avg n (fun w => if admits rev x w then (1:ℝ) else 0))=live good rev n x := by
  classical
  induction n generalizing x with
  | zero =>
    have a : admits rev x [] ↔ good x := by simp [admits,nil_end]
    simp [avg,live,power,a]
  | succ n ih =>
    rw [live_step]
    by_cases g : good x
    · simp only [if_pos g,avg,cons,true_and,ih,g]
      congr 1
      all_goals rcases x with ⟨a,b⟩; cases rev <;> simp [walkEnd,sign,free,shift,Prod.mk_add_mk,Prod.mk_sub_mk,sub_eq_add_neg] <;> ring_nf
    · simp [avg,cons,g,show ∀ k : ℕ, avg k (fun _ => 0)=0 by
        intro k; simpa only [zero_mul] using scale k 0 (fun _ => 0)]

end LatticeWordSurvival

namespace LatticeExcursionSplit
open LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival OMA.S_oeis_a361190
open LatticeStripStop (live)

noncomputable def event (w : Word) : ℝ := by classical exact if legal 0 w ∧ shift w=0 then 1 else 0

theorem mass (n : ℕ) : avg (4*n) event=(a n:ℝ)/64^n := by
  classical
  rw [as_sum]
  have each (f : Fin (4*n) → Fin 3) :
      wt (List.ofFn f)*event (List.ofFn f) =
      if (∀ k ≤ 4*n, 0 ≤ (pos f k).2 ∧ (pos f k).2 ≤ (pos f k).1) ∧ pos f (4*n)=(0,0) then 1/(64:ℝ)^n else 0 := by
    split_ifs with h
    · have v := (registered_iff f).mp h
      change legal 0 (List.ofFn f) ∧ shift (List.ofFn f)=0 at v
      rw [event,if_pos v,mul_one]
      obtain ⟨u,d,l⟩ := return_counts (n:=n) v.2 (by simp)
      rw [wt,u,d,l,show n+n=2*n by omega,pow_mul,pow_mul,←mul_pow]; norm_num; simp [one_div]
    · have v := mt (registered_iff f).mpr h
      change ¬(legal 0 (List.ofFn f) ∧ shift (List.ofFn f)=0) at v
      rw [event,if_neg v,mul_zero]
  simp_rw [each]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change _=(a n:ℝ)/64^n
  change (a n:ℝ)*(1/64^n)=(a n:ℝ)/64^n
  ring

end LatticeExcursionSplit

end

section
namespace LatticePoissonLocal
open Real

noncomputable def weight (r k : ℕ) : ℝ := (r:ℝ)^k/(k.factorial:ℝ)

end LatticePoissonLocal

namespace LatticeFreeExact
open LatticeWordSlacks LatticeWordExpectation Finset
private def sites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :=
  Finset.univ.filter (fun j => f j=i)
private theorem nsites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :
    (sites f i).card = (List.ofFn f).count i := by
  induction m with
  | zero => simp [sites]
  | succ m ih =>
    rw [sites,Fin.card_filter_univ_succ,List.ofFn_succ,List.count_cons]
    change (if f 0=i then (sites (fun j => f j.succ) i).card+1 else _) = _
    have hrec := ih (fun j => f j.succ)
    unfold sites at hrec
    by_cases h : f 0=i <;> simp [h,sites,hrec]

private theorem count_exact {t u d l : ℕ} (len : t=u+d+l) (S : Finset (Fin t → Fin 3))
    (counts : ∀ f, f ∈ S ↔ (List.ofFn f).count 0=u ∧ (List.ofFn f).count 2=l) :
    S.card = t.choose l*(u+d).choose u := by
  let allSets := (Finset.univ : Finset (Fin t)).powersetCard l
  let bundle := allSets.sigma (fun L => (Finset.univ \ L).powersetCard u)
  let enc (f : Fin t → Fin 3) : (Σ _ : Finset (Fin t), Finset (Fin t)) :=
    ⟨sites f 2, sites f 0⟩
  have total : bundle.card = t.choose l * (u+d).choose u := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _L ∈ allSets, (u+d).choose u := by
        apply Finset.sum_congr rfl
        intro L hL
        have sz := (Finset.mem_powersetCard.mp hL).2
        rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ L),sz]
        simp [show t-l=u+d by omega]
      _ = _ := by simp [allSets]
  rw [← total]
  change S.card = bundle.card
  apply Finset.card_bij (fun f _ => enc f)
  · intro f hf
    have c := (counts f).1 hf
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(nsites f 2).trans c.2⟩,
      Finset.mem_powersetCard.mpr ⟨?_,(nsites f 0).trans c.1⟩⟩
    intro j hj
    have eq := (Finset.mem_filter.mp hj).2
    simpa [enc,sites,eq]
  · intro u _ v _ he
    have e1 := congrArg Sigma.fst he
    have e2 := congrArg (fun z : Σ _ : Finset (Fin t), Finset (Fin t) => z.2) he
    funext j
    have eL : u j=2 ↔ v j=2 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e1)
    have eU : u j=0 ↔ v j=0 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e2)
    have small (x y : Fin 3) (a : x=0 ↔ y=0) (b : x=2 ↔ y=2) : x=y := by
      fin_cases x <;> fin_cases y <;> simp_all
    exact small _ _ eU eL

  · rintro ⟨L,U⟩ hs
    obtain ⟨hl,hu⟩ := Finset.mem_sigma.mp hs
    obtain ⟨_,nL⟩ := Finset.mem_powersetCard.mp hl
    obtain ⟨dis,nU⟩ := Finset.mem_powersetCard.mp hu
    let f (j : Fin t) : Fin 3 := if j∈L then 2 else if j∈U then 0 else 1
    have el : sites f 2=L := by
      ext j; by_cases a : j∈L <;> by_cases b : j∈U <;> simp [sites,f,a,b]
    have eu : sites f 0=U := by
      ext j; by_cases b : j∈U
      · have a := (Finset.mem_sdiff.mp (dis b)).2; simp [sites,f,a,b]
      · by_cases a : j∈L <;> simp [sites,f,a,b]
    refine ⟨f,(counts _).2 ⟨by rw [←nsites,eu,nU],by rw [←nsites,el,nL]⟩,?_⟩
    simp [enc,el,eu]

theorem exact_mass (t u d l : ℕ) (len : t=u+d+l) :
    avg t (fun w => if shift w=((u:ℤ)-d,2*(d:ℤ)-l) then 1 else 0) =
      ((t.choose l*(u+d).choose u:ℕ):ℝ)*(2:ℝ)^l/4^t := by
  classical
  let S := univ.filter (fun f : Fin t → Fin 3 => shift (List.ofFn f)=((u:ℤ)-d,2*(d:ℤ)-l))
  have ct (g : Fin t → Fin 3) : g∈S ↔ (List.ofFn g).count 0=u ∧ (List.ofFn g).count 2=l := by
    have e := length_counts (List.ofFn g); rw [List.length_ofFn] at e
    simp only [S,mem_filter,mem_univ,true_and,shift,Prod.mk.injEq]; omega
  have card := count_exact len S ct
  have weight (g) (hg : g∈S) : wt (List.ofFn g)=(2:ℝ)^l/4^t := by
    obtain ⟨a,b⟩ := (ct g).1 hg
    have e := length_counts (List.ofFn g); rw [List.length_ofFn,a,b] at e
    rw [wt,a,b,show (List.ofFn g).count 1=d by omega,len,pow_add (4:ℝ) (u+d) l]
    rw [show (4:ℝ)^l=2^l*2^l by rw [←mul_pow]; norm_num]
    simp only [one_div_pow]; field_simp
  rw [as_sum]
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  change (∑ g ∈ S, wt (List.ofFn g))=_
  rw [Finset.sum_congr rfl weight,Finset.sum_const,nsmul_eq_mul,card]; ring
end LatticeFreeExact

namespace LatticeFreeLocalLower
open Real LatticeWordSlacks LatticeWordExpectation LatticePoissonLocal

noncomputable def atom (t : ℕ) (z : Point) := avg t (fun w => if shift w=z then 1 else 0)

end LatticeFreeLocalLower

namespace LatticeWallExit
open LatticeWordSlacks (Word Point shift)
open LatticeTiltBarrier LatticeWordExpectation LatticeWordSurvival

noncomputable def energy (x y : Point) : ℝ := ((y.1:ℝ)-x.1)^2+((y.2:ℝ)-x.2)^2
noncomputable def loss (r : Bool) (y : Point) (w : Word) : ℝ := by
  classical exact if admits r y w then 0 else 1

theorem constant (n : ℕ) (c : ℝ) : avg n (fun _ => c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

private theorem step (r : Bool) (x y : Point) :
    energy x (walkEnd r y [0])/4 + energy x (walkEnd r y [1])/4 +
    energy x (walkEnd r y [2])/2 = energy x y+2 := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  have u : shift [0]=(1,0) := by decide
  have d1 : shift [1]=(-1,2) := by decide
  have l : shift [2]=(0,-1) := by decide
  cases r <;> norm_num [energy,walkEnd,u,d1,l,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem maximal {R : ℝ} (r : Bool) (x : Point) (barrier : ∀ y, ¬good y → R ≤ energy x y)
    (n : ℕ) (y : Point) : R*avg n (loss r y) ≤ energy x y + 2*n := by
  classical
  induction n generalizing y with
  | zero =>
    have a : admits r y [] ↔ good y := by
      have nil : shift [] = 0 := by decide
      simp [admits,walkEnd,nil]
    simp only [avg,loss,a,Nat.cast_zero,mul_zero,add_zero]
    split
    · simp [energy]; positivity
    · rename_i h; simpa using barrier y h
  | succ n ih =>
    by_cases g : good y
    · have cons' (i : Fin 3) (w : Word) : loss r y (i::w)=loss r (walkEnd r y [i]) w := by
        simp [loss,cons,g]
      simp only [avg,cons',Nat.cast_succ]
      linarith only [ih (walkEnd r y [0]),ih (walkEnd r y [1]),ih (walkEnd r y [2]),step r x y]
    · have all (i : Fin 3) (w : Word) : loss r y (i::w)=1 := by simp [loss,cons,g]
      simp only [avg,all,constant,Nat.cast_succ]
      linarith [barrier y g,show (0:ℝ) ≤ n by positivity]

theorem from_interior {A : ℝ} (hA : 0 ≤ A) (r : Bool) (x : Point)
    (hx : A ≤ (x.1:ℝ)) (hy : A ≤ (x.2:ℝ)) (n : ℕ) :
    A^2*avg n (loss r x) ≤ 2*n := by
  have b (y : Point) (h : ¬good y) : A^2 ≤ energy x y := by
    unfold good at h
    push_neg at h
    by_cases s : y.1 < 0
    · have e : (y.1:ℝ) < 0 := by exact_mod_cast s
      have p : A^2 ≤ ((x.1:ℝ)-y.1)^2 := by gcongr; linarith
      unfold energy; nlinarith [sq_nonneg ((y.2:ℝ)-x.2)]
    · have e : (y.2:ℝ) < 0 := by exact_mod_cast h (by omega)
      have p : A^2 ≤ ((x.2:ℝ)-y.2)^2 := by gcongr; linarith
      unfold energy; nlinarith [sq_nonneg ((y.1:ℝ)-x.1)]
  simpa [energy] using maximal r x b n x
end LatticeWallExit

namespace LatticeBridgeSplit
open LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeFreeLocalLower LatticeWallExit

noncomputable def flag (z : Point) (w : Word) : ℝ := if shift w=z then 1 else 0
noncomputable def kept (x z : Point) (w : Word) : ℝ := by
  classical exact if legal x w ∧ shift w=z then 1 else 0

theorem backwards {v : Word} {y : Point} (h : admits true y v.reverse) : legal (y-shift v) v := by
  intro k hk
  have a := h (v.length-k) (by simp)
  have rev (t : Word) : shift t.reverse=shift t := by simp [shift]
  change LatticeTiltBarrier.good (y-shift (v.reverse.take (v.length-k))) at a
  rw [List.take_reverse,rev,show v.length-(v.length-k)=k by omega] at a
  have s := shift_append (v.take k) (v.drop k)
  rw [List.take_append_drop] at s
  have eq : y-shift v+shift (v.take k)=y-shift (v.drop k) := by rw [s]; abel
  exact eq ▸ a

private theorem cover (x y : Point) (u v : Word) :
    flag (y-x) (u++v) ≤ kept x (y-x) (u++v) +
    loss false x u * flag (y-x-shift u) v + loss true y v.reverse * flag (y-x-shift v) u := by
  classical
  by_cases h : shift (u++v)=y-x
  · have e : shift u+shift v=y-x := by simpa [shift_append] using h
    have e1 : shift v=y-x-shift u := by rw [←e]; abel
    have e2 : shift u=y-x-shift v := by rw [←e]; abel
    have mid : x+shift u=y-shift v := by rw [e2]; abel
    by_cases p : admits false x u
    · by_cases q : admits true y v.reverse
      · have ok := (legal_append ..).2 ⟨(ordinary ..).1 p,mid.symm ▸ backwards q⟩
        simp only [flag,kept,loss,if_pos h,if_pos e1,if_pos e2,if_pos p,if_pos q,if_pos (And.intro ok h)]; norm_num
      · simp only [flag,kept,loss,if_pos h,if_pos e1,if_pos e2,if_pos p,if_neg q]; split <;> norm_num
    · simp only [flag,kept,loss,if_pos h,if_pos e1,if_pos e2,if_neg p]; split_ifs <;> norm_num
  · unfold flag kept loss; split_ifs <;> norm_num

private theorem add_avg (n : ℕ) (f g : Word → ℝ) :
    avg n (fun w => f w+g w)= avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

private theorem bounded (a b : ℕ) (hb : 0 < b) (f : Word → ℝ) (nn : ∀ u, 0 ≤ f u) (z : Point) :
    avg (4*a) (fun u => avg (4*b) (fun v => f u*flag (z-shift u) v)) ≤ avg (4*a) f/(3*b+1) := by
  have h (u : Word) : avg (4*b) (flag (z-shift u)) ≤ 1/(3*b+1) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]; exact LatticeFreeDensity.concentration b hb (z-shift u)
  simp_rw [scale]
  calc
    _ ≤ avg (4*a) (fun u => (1/(3*b+1))*f u) := mono _ (fun u _ => by
      rw [mul_comm _ (f u)]; exact mul_le_mul_of_nonneg_left (h u) (nn u))
    _ = _ := by rw [scale]; ring

theorem split (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x y : Point) :
    atom (4*(a+b)) (y-x) ≤ avg (4*(a+b)) (kept x (y-x)) +
      avg (4*a) (loss false x)/(3*b+1) + avg (4*b) (loss true y)/(3*a+1) := by
  classical
  have nn (r : Bool) (x : Point) (w : Word) : 0 ≤ loss r x w := by unfold loss; split <;> norm_num
  change avg _ (flag _) ≤ _
  rw [Nat.mul_add,append,append]
  apply (mono _ (fun u _ => mono _ (fun v _ => cover x y u v))).trans
  simp_rw [add_avg]
  have a1 := bounded a b hb (loss false x) (nn false x) (y-x)
  have b1 := bounded b a ha (fun v => loss true y v.reverse) (fun _ => nn ..) (y-x)
  rw [reverse] at b1
  have sw := commute (4*a) (4*b) (fun u v => loss true y v.reverse*flag (y-x-shift v) u)
  linarith only [a1,b1,sw]
end LatticeBridgeSplit

namespace LatticeDualKernel
open LatticeWordSlacks LatticeWordSurvival LatticeWordExpectation LatticeBridgeSplit
noncomputable def transition (r : Bool) (x y : Point) (n : ℕ) : ℝ := by
  classical exact avg n (fun w => if admits r x w ∧ walkEnd r x w=y then 1 else 0)

private theorem back {y : Point} {v : Word} (h : legal (y-shift v) v) : admits true y v.reverse := by
  intro k hk
  have e := h (v.length-k) (Nat.sub_le ..)
  have s := shift_append (v.take (v.length-k)) (v.drop (v.length-k))
  rw [List.take_append_drop] at s
  have rev (t : Word) : shift t.reverse=shift t := by simp [shift]
  change LatticeTiltBarrier.good (y-shift (v.reverse.take k))
  rw [List.take_reverse,rev]
  have eq : y-shift v+shift (v.take (v.length-k))=y-shift (v.drop (v.length-k)) := by rw [s]; abel
  exact eq ▸ e

theorem forward (x y : Point) (n : ℕ) : transition false x y n=avg n (kept x (y-x)) := by
  classical
  unfold transition
  congr 1; funext w; unfold kept
  have iff : walkEnd false x w=y ↔ shift w=y-x := by
    change x+shift w=y ↔ _; constructor
    · intro h; rw [←h]; abel
    · intro h; rw [h]; abel
  simp only [ordinary,iff]

theorem dual (x y : Point) (n : ℕ) : transition true x y n=transition false y x n := by
  classical
  rw [forward]
  unfold transition
  rw [←reverse n (kept y (x-y))]
  congr 1; funext w
  unfold kept
  have rev : shift w.reverse=shift w := by simp [shift]
  have cond : (admits true x w ∧ walkEnd true x w=y) ↔ (legal y w.reverse ∧ shift w.reverse=x-y) := by
    change (admits true x w ∧ x-shift w=y) ↔ _
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨?_,by rw [rev]; abel⟩
      rw [←rev]; apply backwards; simpa using p
    · rintro ⟨p,e⟩
      have eq : x-shift w.reverse=y := by rw [e]; abel
      have h := back (y:=x) (v:=w.reverse) (eq.symm ▸ p)
      exact ⟨by simpa using h,by rwa [rev] at eq⟩
  simp only [cond]
end LatticeDualKernel

end

section
namespace LatticeFreeCenterLimit
open Real Filter LatticeFreeLocalLower LatticeWordSlacks
open scoped Topology

noncomputable def bin (n : ℕ) := (n.centralBinom:ℝ)/4^n
private theorem wallis (n : ℕ) : (n:ℝ)*(bin n)^2=((n:ℝ)/(2*n+1))/Real.Wallis.W n := by
  have c := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose] at c
  have e : ((2*n).factorial:ℝ)=n.centralBinom*(n.factorial:ℝ)^2 := by exact_mod_cast (show (2*n).factorial=n.centralBinom*n.factorial^2 by rw [←c]; ring)
  have cb : 0 < (n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [bin,Real.Wallis.W_eq_factorial_ratio,e,pow_mul]
  norm_num
  have h : (16:ℝ)^n=((4:ℝ)^n)^2 := by rw [pow_right_comm]; norm_num
  rw [h]; field_simp <;> ring

theorem half : Tendsto (fun n : ℕ => Real.sqrt n*bin n) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have raw := Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (by positivity : (Real.pi/2) ≠ 0)
  change Tendsto (fun n : ℕ => (n:ℝ)/(2*n+1)/Real.Wallis.W n) atTop (𝓝 ((1/2)/(Real.pi/2))) at raw
  have a : Tendsto (fun n : ℕ => (n:ℝ)*(bin n)^2) atTop (𝓝 (1/Real.pi)) := by
    simp_rw [wallis]; simpa only [Pi.div_apply,show (1/2:ℝ)/(Real.pi/2)=1/Real.pi by ring] using raw
  have b := a.sqrt
  have sq (n : ℕ) : Real.sqrt ((bin n)^2)=bin n := Real.sqrt_sq (by unfold bin; positivity)
  simpa [Real.sqrt_mul (Nat.cast_nonneg _),sq,Real.sqrt_div] using b

theorem exact (n : ℕ) : atom (4*n) 0=bin (2*n)*bin n := by
  have h := LatticeFreeExact.exact_mass (4*n) n n (2*n) (by omega)
  have z : (((n:ℤ)-n),2*(n:ℤ)-(2*n:ℕ))=(0:Point) := by push_cast; ext <;> simp
  change atom (4*n) _=_ at h
  rw [z,show n+n=2*n by omega] at h
  rw [h,bin,bin,Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,show 2*(2*n)=4*n by omega]
  push_cast
  have scale : (4:ℝ)^(4*n)=(2:ℝ)^(2*n)*4^(2*n)*4^n := by
    rw [pow_mul 4 4 n,pow_mul 2 2 n,pow_mul 4 2 n,←mul_pow,←mul_pow]; norm_num
  rw [scale]; field_simp <;> ring

theorem center_limit : Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) 0) atTop (𝓝 (1/(Real.pi*Real.sqrt 2))) := by
  have double : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_id.const_mul_atTop' (by decide)
  have h := ((half.comp double).mul half).div_const (Real.sqrt 2)
  have id (n : ℕ) : (Real.sqrt (2*n:ℕ)*bin (2*n))*(Real.sqrt n*bin n)/Real.sqrt 2=(n:ℝ)*atom (4*n) 0 := by
    rw [exact]; push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    field_simp; nlinarith only [congrArg (fun t => bin (2*n)*bin n*t) e]
  have p := Real.sq_sqrt Real.pi_pos.le
  convert h using 1
  · funext n; exact (id n).symm
  · rw [one_div_mul_one_div,div_div,←sq,Real.sq_sqrt Real.pi_pos.le]
end LatticeFreeCenterLimit

namespace LatticePoissonGaussian
open Real Filter LatticePoissonLocal
open scoped Topology
noncomputable def dev (h : ℝ) := (1+h)*Real.log (1+h)-h

theorem cubic {h : ℝ} (hs : |h| ≤ 1/2) : |dev h-h^2/2| ≤ 4*|h|^3 := by
  have b := Real.abs_log_sub_add_sum_range_le (x:= -h) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ,sub_neg_eq_add] at b
  have pos : 0 < 1-|h| := by linarith
  have err : |(-h+h^2/2)+Real.log (1+h)| ≤ 2*|h|^3 := by
    apply le_trans _ (show |h|^3/(1-|h|) ≤ 2*|h|^3 by
      apply (div_le_iff₀ pos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg (abs_nonneg h) 3)])
    convert b using 2 <;> ring
  let e := (-h+h^2/2)+Real.log (1+h)
  have hp := abs_le.mp hs
  have abs1 : |1+h| ≤ 3/2 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1+h)]; linarith
  have id : dev h-h^2/2=(1+h)*e-h^3/2 := by dsimp [dev,e]; ring
  calc
    _ = _ := congrArg abs id
    _ ≤ |(1+h)*e|+|h^3/2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have m := mul_le_mul abs1 err (abs_nonneg e) (by norm_num)
      change |1+h| * |e| ≤ _ at m
      linarith [pow_nonneg (abs_nonneg h) 3]

theorem log_ratio (r k : ℕ) (rp : 0 < r) (kp : 0 < k) :
    Real.log (weight r k/weight r r)=
    Real.log (Stirling.stirlingSeq r)-Real.log (Stirling.stirlingSeq k)-
      (1/2)*Real.log ((k:ℝ)/r)-(r:ℝ)*dev (((k:ℝ)-r)/r) := by
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  have kk : (0:ℝ) < k := by exact_mod_cast kp
  have e : 1+((k:ℝ)-r)/r=(k:ℝ)/r := by field_simp; ring
  unfold weight dev
  rw [e,Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div (pow_pos rr r).ne' (by positivity),Real.log_pow,Real.log_pow,
    Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) rr.ne',Real.log_mul (by norm_num) kk.ne',
    Real.log_div rr.ne' (Real.exp_pos _).ne',Real.log_div kk.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_div kk.ne' rr.ne']
  field_simp; ring

theorem local_ratio {r k : ℕ → ℕ} (rlarge : Tendsto r atTop atTop) {D : ℝ}
    (center : Tendsto (fun n => ((k n:ℝ)-r n)/Real.sqrt (r n)) atTop (𝓝 D)) :
    Tendsto (fun n => weight (r n) (k n)/weight (r n) (r n)) atTop (𝓝 (Real.exp (-(D^2/2)))) := by
  let a (n : ℕ) : ℝ := ((k n:ℝ)-r n)/Real.sqrt (r n)
  let h (n : ℕ) : ℝ := ((k n:ℝ)-r n)/r n
  have rr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp rlarge
  have sr : Tendsto (fun n => Real.sqrt (r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp rr
  have ready : ∀ᶠ n in atTop, (0:ℝ) < r n := by filter_upwards [rlarge.eventually_ge_atTop 1] with n z; exact_mod_cast z
  have hlim : Tendsto h atTop (𝓝 0) := by
    apply (center.div_atTop sr).congr'
    filter_upwards [ready] with n rp
    dsimp [h]; rw [div_div,Real.mul_self_sqrt rp.le]
  have rel : Tendsto (fun n => (k n:ℝ)/r n) atTop (𝓝 1) := by
    have z := tendsto_const_nhds (x:=(1:ℝ)) |>.add hlim
    rw [add_zero] at z
    apply z.congr'; filter_upwards [ready] with n rp
    change 1+((k n:ℝ)-r n)/r n=(k n:ℝ)/r n; field_simp; ring
  have kl : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [rel.eventually_const_lt (by norm_num : (1/2:ℝ) < 1),ready,rlarge.eventually_ge_atTop (2*B)] with n lo rp big
    have rat := (lt_div_iff₀ rp).mp lo
    exact_mod_cast (show (B:ℝ) ≤ k n by linarith [show (2:ℝ)*B ≤ r n by exact_mod_cast big])
  have quad (n : ℕ) (rp : 0 < (r n:ℝ)) : (r n:ℝ)*(h n)^2=(a n)^2 := by
    dsimp [h,a]; rw [div_pow,div_pow,Real.sq_sqrt rp.le]; field_simp
  have error : Tendsto (fun n => (r n:ℝ)*(dev (h n)-(h n)^2/2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => 4*(a n)^2*|h n|) atTop (𝓝 0) := by
      simpa [a] using ((center.pow 2).const_mul 4).mul hlim.abs
    apply Metric.tendsto_nhds.mpr
    intro e ep
    filter_upwards [ready,(hlim.abs).eventually_lt_const (by norm_num : |(0:ℝ)| < 1/2),hi.eventually_lt_const ep] with n rp hs he
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos rp]
    have b := mul_le_mul_of_nonneg_left (cubic hs.le) rp.le
    apply lt_of_le_of_lt b
    rw [←quad n rp] at he
    rw [pow_succ (|h n|) 2,sq_abs]; linarith only [he]
  have scaled : Tendsto (fun n => (r n:ℝ)*dev (h n)) atTop (𝓝 (D^2/2)) := by
    have q := error.add ((center.pow 2).div_const 2)
    rw [zero_add] at q
    apply q.congr'; filter_upwards [ready] with n rp
    change (r n:ℝ)*(dev (h n)-(h n)^2/2)+(a n)^2/2=_; rw [←quad n rp]; ring
  have slog := Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)
  have logs := slog.tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have rl := rel.log one_ne_zero
  have asym := (((logs.comp rlarge).sub (logs.comp kl)).sub (rl.const_mul (1/2))).sub scaled
  simp only [sub_self,Real.log_one,mul_zero,sub_zero,zero_sub] at asym
  have es := Real.continuous_exp.continuousAt.tendsto.comp asym
  apply es.congr'
  filter_upwards [rlarge.eventually_ge_atTop 1,kl.eventually_ge_atTop 1] with n rp kp
  dsimp only [Function.comp_apply,h]
  rw [←log_ratio (r n) (k n) rp kp,Real.exp_log (by unfold weight; positivity)]
end LatticePoissonGaussian

namespace LatticeFreeGaussian
open Filter Real LatticePoissonLocal LatticeFreeLocalLower LatticeFreeCenterLimit LatticeWordSlacks
open scoped Topology

private theorem factor (m u d l : ℕ) (len : u+d+l=4*m) :
    atom (4*m) ((u:ℤ)-d,2*(d:ℤ)-l)*(4*(m:ℝ))^(4*m) =
    ((4*m).factorial:ℝ)*(weight m u*weight m d*weight (2*m) l) := by
  rw [atom,LatticeFreeExact.exact_mass _ _ _ _ len.symm]
  have a := Nat.choose_mul_factorial_mul_factorial (show l≤4*m by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show u≤u+d by omega)
  rw [show 4*m-l=u+d by omega] at a
  rw [show u+d-u=d by omega] at b
  have comb : ((4*m).choose l*(u+d).choose u)*(u.factorial*d.factorial*l.factorial)=(4*m).factorial := by rw [←a,←b]; ring
  rw [←comb]; unfold weight
  push_cast; rw [mul_pow (4:ℝ),mul_pow (2:ℝ),←len,pow_add (m:ℝ) (u+d) l,pow_add (m:ℝ) u d]
  field_simp <;> ring

theorem ratios (m u d l : ℕ) (hm : 0 < m) (len : u+d+l=4*m) :
    atom (4*m) ((u:ℤ)-d,2*(d:ℤ)-l)=atom (4*m) 0 *
      (weight m u/weight m m)*(weight m d/weight m m)*(weight (2*m) l/weight (2*m) (2*m)) := by
  have base := factor m m m (2*m) (by omega)
  have z : (((m:ℤ)-m),2*(m:ℤ)-(2*m:ℕ))=(0:Point) := by push_cast; ext <;> simp
  rw [z] at base
  have h := factor m u d l len
  have p : (4*(m:ℝ))^(4*m) ≠ 0 := by positivity
  have w1 : weight m m ≠ 0 := by unfold weight; positivity
  have w2 : weight (2*m) (2*m) ≠ 0 := by unfold weight; positivity
  apply (mul_left_inj' p).mp
  calc
    _ = _ := h
    _ = ((4*m).factorial:ℝ)*(weight m m*weight m m*weight (2*m) (2*m))*
        (weight m u/weight m m)*(weight m d/weight m m)*(weight (2*m) l/weight (2*m) (2*m)) := by field_simp
    _ = _ := by rw [←base]; ring

theorem counts {u d l : ℕ → ℕ} {U D L : ℝ} (len : ∀ᶠ n in atTop, u n+d n+l n=4*n)
    (hu : Tendsto (fun n => ((u n:ℝ)-n)/Real.sqrt n) atTop (𝓝 U))
    (hd : Tendsto (fun n => ((d n:ℝ)-n)/Real.sqrt n) atTop (𝓝 D))
    (hl : Tendsto (fun n => ((l n:ℝ)-(2*n:ℕ))/Real.sqrt (2*n:ℕ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) ((u n:ℤ)-d n,2*(d n:ℤ)-l n)) atTop
      (𝓝 (Real.exp (-(U^2+D^2+L^2)/2)/(Real.pi*Real.sqrt 2))) := by
  have double : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_id.const_mul_atTop' (by decide)
  have a := LatticePoissonGaussian.local_ratio (r:=id) tendsto_id hu
  have b := LatticePoissonGaussian.local_ratio (r:=id) tendsto_id hd
  have c := LatticePoissonGaussian.local_ratio double hl
  have h := ((center_limit.mul a).mul b).mul c
  have e : 1/(Real.pi*Real.sqrt 2)*Real.exp (-(U^2/2))*Real.exp (-(D^2/2))*Real.exp (-(L^2/2))=
      Real.exp (-(U^2+D^2+L^2)/2)/(Real.pi*Real.sqrt 2) := by
    rw [mul_assoc (1/_),←Real.exp_add,mul_assoc (1/_),←Real.exp_add]
    rw [show -(U^2/2)+-(D^2/2)+-(L^2/2)= -(U^2+D^2+L^2)/2 by ring]; ring
  rw [e] at h
  apply h.congr'
  filter_upwards [len,eventually_ge_atTop 1] with n hn large
  rw [ratios n _ _ _ large hn]; simp only [id_eq]; ring
end LatticeFreeGaussian

namespace LatticeFreeLocalLimit
open Filter Real LatticeFreeLocalLower LatticeFreeGaussian LatticeWordSlacks
open scoped Topology

noncomputable def density (i j : ℝ) := Real.exp (-(3*i^2+2*i*j+j^2)/8)/(Real.pi*Real.sqrt 2)

theorem gaussian {i j : ℕ → ℤ} {ξ ζ : ℝ}
    (period : ∀ᶠ n in atTop, 4 ∣ j n-i n)
    (hi : Tendsto (fun n : ℕ => (i n:ℝ)/Real.sqrt n) atTop (𝓝 ξ))
    (hj : Tendsto (fun n : ℕ => (j n:ℝ)/Real.sqrt n) atTop (𝓝 ζ)) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) (i n,j n)) atTop (𝓝 (density ξ ζ)) := by
  let q (n : ℕ) := (j n-i n)/4
  let u (n : ℕ) := ((n:ℤ)+q n+i n).toNat
  let d (n : ℕ) := ((n:ℤ)+q n).toNat
  let l (n : ℕ) := (2*(n:ℤ)+2*q n-j n).toNat
  have sqr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have slow (f : ℕ → ℤ) {F : ℝ} (h : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 F)) :
      ∀ᶠ n : ℕ in atTop, -((n:ℤ)) ≤ 8*f n ∧ 8*f n ≤ (n:ℤ) := by
    have z := h.div_atTop sqr
    have s : Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 0) := by
      simpa only [div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)] using z
    filter_upwards [s.eventually_const_lt (by norm_num : -(1/8:ℝ) < 0),
        s.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),eventually_ge_atTop 1] with n a b np
    have p : 0 < (n:ℝ) := by exact_mod_cast np
    have s1 := (lt_div_iff₀ p).mp a
    have s2 := (div_lt_iff₀ p).mp b
    exact ⟨by exact_mod_cast (show -(n:ℝ) ≤ 8*f n by linarith),by exact_mod_cast (show 8*(f n:ℝ) ≤ n by linarith)⟩
  have data : ∀ᶠ n in atTop, u n+d n+l n=4*n ∧ (u n:ℤ)-d n=i n ∧ 2*(d n:ℤ)-l n=j n ∧
      4*((u n:ℤ)-n)=3*i n+j n ∧ 4*((d n:ℤ)-n)=j n-i n ∧ 2*((l n:ℤ)-2*n)= -(i n+j n) := by
    filter_upwards [slow i hi,slow j hj,period] with n a b h
    obtain ⟨w,hw⟩ := h
    have eq : q n=w := by dsimp [q]; omega
    have U : (u n:ℤ)=n+q n+i n := Int.toNat_of_nonneg (by omega)
    have D : (d n:ℤ)=n+q n := Int.toNat_of_nonneg (by omega)
    have L : (l n:ℤ)=2*n+2*q n-j n := Int.toNat_of_nonneg (by omega)
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have up : Tendsto (fun n : ℕ => ((u n:ℝ)-n)/Real.sqrt n) atTop (𝓝 ((3*ξ+ζ)/4)) := by
    apply (((hi.const_mul 3).add hj).div_const 4).congr'
    filter_upwards [data] with n h
    have eq : 4*((u n:ℝ)-n)=3*i n+j n := by exact_mod_cast h.2.2.2.1
    change (3*((i n:ℝ)/Real.sqrt n)+(j n:ℝ)/Real.sqrt n)/4=_
    rw [←mul_div_assoc,←add_div,←eq]; ring
  have dn : Tendsto (fun n : ℕ => ((d n:ℝ)-n)/Real.sqrt n) atTop (𝓝 ((ζ-ξ)/4)) := by
    apply ((hj.sub hi).div_const 4).congr'
    filter_upwards [data] with n h
    have eq : 4*((d n:ℝ)-n)=(j n:ℝ)-i n := by exact_mod_cast h.2.2.2.2.1
    change ((j n:ℝ)/Real.sqrt n-(i n:ℝ)/Real.sqrt n)/4=_
    rw [←sub_div,←eq]; ring
  have lt : Tendsto (fun n : ℕ => ((l n:ℝ)-(2*n:ℕ))/Real.sqrt (2*n:ℕ)) atTop (𝓝 (-(ξ+ζ)/(2*Real.sqrt 2))) := by
    apply ((hi.add hj).neg.div_const (2*Real.sqrt 2)).congr'
    filter_upwards [data] with n h
    have eq : 2*((l n:ℝ)-2*n)= -((i n:ℝ)+j n) := by exact_mod_cast h.2.2.2.2.2
    change -((i n:ℝ)/Real.sqrt n+(j n:ℝ)/Real.sqrt n)/(2*Real.sqrt 2)=_
    rw [←add_div,←neg_div,←eq]; push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
  have lim := counts (data.mono (fun n h => h.1)) up dn lt
  have expo : -(((3*ξ+ζ)/4)^2+((ζ-ξ)/4)^2+(-(ξ+ζ)/(2*Real.sqrt 2))^2)/2= -(3*ξ^2+2*ξ*ζ+ζ^2)/8 := by
    rw [div_pow (-(ξ+ζ)),mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  rw [expo] at lim
  apply lim.congr'
  filter_upwards [data] with n h; rw [h.2.1,h.2.2.1]
end LatticeFreeLocalLimit

namespace LatticeGaussianInterior
open Real Filter LatticeFreeLocalLower LatticeFreeLocalLimit LatticeBridgeSplit LatticeWallExit
open LatticeWordSlacks LatticeDualKernel LatticeWordExpectation
open scoped Topology

theorem dominated (n : ℕ) (x y : Point) : transition false x y (4*n) ≤ atom (4*n) (y-x) := by
  classical
  rw [forward,atom]
  apply mono; intro w hw; unfold kept; split_ifs <;> aesop

theorem error_bound {m : ℕ} (hm : 2 ≤ m) {A : ℝ} (ap : 0 < A) (x y : Point)
    (hx : A*Real.sqrt m ≤ (x.1:ℝ)) (hx' : A*Real.sqrt m ≤ (x.2:ℝ))
    (hy : A*Real.sqrt m ≤ (y.1:ℝ)) (hy' : A*Real.sqrt m ≤ (y.2:ℝ)) :
    (m:ℝ)*(atom (4*m) (y-x)-transition false x y (4*m)) ≤ 16/A^2 := by
  let a := m/2
  let b := m-a
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [a,b]; omega
  have sum : a+b=m := by dsimp [a,b]; omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have wall {k j : ℕ} (hk : k ≤ m) (hj : m ≤ 3*j+1) (r : Bool) (z : Point)
      (h1 : A*Real.sqrt m ≤ (z.1:ℝ)) (h2 : A*Real.sqrt m ≤ (z.2:ℝ)) :
      avg (4*k) (loss r z)/(3*j+1) ≤ 8/(A^2*m) := by
    have e := from_interior (by positivity : 0 ≤ A*Real.sqrt m) r z h1 h2 (4*k)
    rw [mul_pow,Real.sq_sqrt mp.le] at e
    push_cast at e
    have bound : (A^2*(m:ℝ))*avg (4*k) (loss r z) ≤ 8*m := by
      have kr : (k:ℝ) ≤ m := by exact_mod_cast hk
      linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have jr : (m:ℝ) ≤ 3*j+1 := by exact_mod_cast hj
    linarith only [bound,jr]
  have e := LatticeBridgeSplit.split a b ha hb x y
  rw [sum] at e
  have w1 := wall (k:=a) (j:=b) (by omega) (by dsimp [b,a]; omega) false x hx hx'
  have w2 := wall (k:=b) (j:=a) (by omega) (by dsimp [a]; omega) true y hy hy'
  rw [forward]
  have er : atom (4*m) (y-x)-avg (4*m) (kept x (y-x)) ≤ 16/(A^2*(m:ℝ)) := by
    rw [show (16:ℝ)/(A^2*m)=8/(A^2*m)+8/(A^2*m) by ring]
    linarith only [e,w1,w2]
  have eq : (m:ℝ)*(16/(A^2*(m:ℝ)))=16/A^2 := by field_simp
  rw [←eq]
  exact mul_le_mul_of_nonneg_left er mp.le

end LatticeGaussianInterior

namespace LatticeDomainKernel
open LatticeWordSlacks (Point Word shift shift_append)
open LatticeWordExpectation LatticeStripStop LatticeTiltBarrier LatticeWordSurvival

def safe (A : Point → Prop) (x : Point) (w : Word) := ∀ k ≤ w.length,A (x+shift (w.take k))

end LatticeDomainKernel

end

section
namespace LatticeLatticeSampling
open Real Filter Set
open scoped Topology

noncomputable def rounded (u : ℝ) (n : ℕ) : ℤ := 4*⌊u*Real.sqrt n/4⌋

theorem rounded_limit (u : ℝ) : Tendsto (fun n : ℕ => (rounded u n:ℝ)/Real.sqrt n) atTop (𝓝 u) := by
  have sr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have z : Tendsto (fun n : ℕ => 4/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sr
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [z.eventually_lt_const ep,eventually_ge_atTop 1] with n tiny np
  have rp : 0 < Real.sqrt n := by positivity
  have a := Int.floor_le (u*Real.sqrt n/4)
  have b := Int.lt_floor_add_one (u*Real.sqrt n/4)
  change dist ((rounded u n:ℝ)/Real.sqrt n) u < ε
  rw [Real.dist_eq,abs_lt]
  unfold rounded; push_cast
  constructor
  · have e := (div_lt_iff₀ rp).mp tiny
    have q : (u-ε)*Real.sqrt n < 4*⌊u*Real.sqrt n/4⌋ := by linarith
    have w := (lt_div_iff₀ rp).mpr q
    linarith
  · have w : (4*(⌊u*Real.sqrt n/4⌋:ℤ):ℝ)/Real.sqrt n ≤ u := (div_le_iff₀ rp).mpr (by linarith)
    linarith

noncomputable def fill {α : Type*} (φ : ℕ → ℕ) (chosen base : ℕ → α) (n : ℕ) : α := by
  classical exact if h : ∃ k,φ k=n then chosen h.choose else base n

theorem on_indices {α : Type*} {φ : ℕ → ℕ} (mono : StrictMono φ) (chosen base : ℕ → α) (k : ℕ) :
    fill φ chosen base (φ k)=chosen k := by
  classical
  have yes : ∃ j,φ j=φ k := ⟨k,rfl⟩
  unfold fill; rw [dif_pos yes,mono.injective yes.choose_spec]

theorem transfer {α : Type*} {φ : ℕ → ℕ} (mono : StrictMono φ) (chosen base : ℕ → α)
    (Q : ℕ → α → Prop) (ordinary : ∀ᶠ n in atTop,Q n (base n))
    (special : ∀ᶠ k in atTop,Q (φ k) (chosen k)) :
    ∀ᶠ n in atTop,Q n (fill φ chosen base n) := by
  classical
  obtain ⟨a,ha⟩ := eventually_atTop.mp ordinary
  obtain ⟨b,hb⟩ := eventually_atTop.mp special
  filter_upwards [eventually_ge_atTop (max a (φ b))] with n h
  by_cases ex : ∃ k,φ k=n
  · obtain ⟨k,rfl⟩ := ex
    rw [on_indices mono]
    exact hb k (mono.le_iff_le.mp (by omega))
  · simpa [fill,ex] using ha n (by omega)

end LatticeLatticeSampling

namespace LatticeUniformGaussian
open Filter Real Set
open scoped Topology
open LatticeFreeLocalLimit LatticeFreeLocalLower
noncomputable def scaled (n : ℕ) (z : ℤ × ℤ) : ℝ × ℝ := (z.1/Real.sqrt n,z.2/Real.sqrt n)

end LatticeUniformGaussian

namespace LatticeWallChernoff
open Real
open LatticeWordSlacks (Word Point shift)
open LatticeWordExpectation LatticeWallExit LatticeWordSurvival LatticeTiltBarrier

noncomputable def barrier (t : ℝ) (x : Point) := Real.exp (-t*(x.1:ℝ))+Real.exp (-t*(x.2:ℝ))

private theorem scalar {z : ℝ} (h : |z| ≤ 1) : Real.exp z ≤ 1+z+z^2 := by
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2]

theorem free_bound (r : Bool) (x : Point) {t : ℝ} (t0 : 0 ≤ t) (small : t ≤ 1/2) :
    free r (barrier t) x ≤ Real.exp (4*t^2)*barrier t x := by
  have one (d : ℝ) (h : |d| ≤ 2) :
      Real.exp (t*d) ≤ 1+t*d+(t*d)^2 := scalar (by
        rw [abs_mul,abs_of_nonneg t0]; nlinarith only [mul_le_mul_of_nonneg_left h t0,small])
  have pos := Real.add_one_le_exp (4*t^2)
  have bound (s : ℝ) (hs : |s|=1) :
      Real.exp (-t*s)/4+Real.exp (t*s)/4+1/2 ≤ Real.exp (4*t^2) ∧
      1/4+Real.exp (-2*t*s)/4+Real.exp (t*s)/2 ≤ Real.exp (4*t^2) := by
    have sq : s^2=1 := by rw [←sq_abs,hs]; norm_num
    have a := one s (by rw [hs]; norm_num)
    have b := one (-s) (by rw [abs_neg,hs]; norm_num)
    have c := one (-2*s) (by rw [abs_mul,hs]; norm_num)
    rw [show t*(-s)= -t*s by ring] at b
    rw [show t*(-2*s)= -2*t*s by ring] at c
    constructor <;> nlinarith [show t^2*s^2=t^2 by rw [sq,mul_one],sq_nonneg t]
  let s := LatticeTiltBarrier.sign r
  have hs : |(s:ℝ)|=1 := by cases r <;> norm_num [s,LatticeTiltBarrier.sign]
  obtain ⟨u,v⟩ := bound (s:ℝ) hs
  have p := mul_le_mul_of_nonneg_right u (Real.exp_pos (-t*x.1)).le
  have q := mul_le_mul_of_nonneg_right v (Real.exp_pos (-t*x.2)).le
  unfold free barrier; push_cast
  change _ ≤ Real.exp (4*t^2)*(Real.exp (-t*x.1)+Real.exp (-t*x.2))
  simp only [mul_add,mul_sub,Real.exp_add,Real.exp_sub,←Real.exp_neg]
  dsimp [s] at p q
  have e1 : (Real.exp (-t*(LatticeTiltBarrier.sign r:ℝ)))⁻¹=Real.exp (t*(LatticeTiltBarrier.sign r:ℝ)) := by rw [←Real.exp_neg]; ring_nf
  have e2 : Real.exp (-t*(2*(LatticeTiltBarrier.sign r:ℝ)))=Real.exp (-2*t*(LatticeTiltBarrier.sign r:ℝ)) := by congr 1; ring
  simp only [div_eq_mul_inv,e1,e2]
  linarith only [p,q]

theorem maximal (r : Bool) (n : ℕ) (x : Point) {t : ℝ} (t0 : 0 ≤ t) (tiny : t ≤ 1/2) :
    avg n (loss r x) ≤ Real.exp (4*t^2*(n:ℝ))*barrier t x := by
  classical
  have off (x : Point) (g : ¬good x) : 1 ≤ barrier t x := by
    unfold good at g; push Not at g
    by_cases h : x.1 < 0
    · have q : (x.1:ℝ) ≤ 0 := by exact_mod_cast h.le
      have e := Real.one_le_exp (show 0 ≤ -t*(x.1:ℝ) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos t0 q])
      unfold barrier; linarith [Real.exp_pos (-t*x.2)]
    · have q : (x.2:ℝ) ≤ 0 := by exact_mod_cast (g (by omega)).le
      have e := Real.one_le_exp (show 0 ≤ -t*(x.2:ℝ) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos t0 q])
      unfold barrier; linarith [Real.exp_pos (-t*x.1)]
  induction n generalizing x with
  | zero =>
    have nil : shift []=0 := by decide
    have ok : admits r x [] ↔ good x := by simp [admits,walkEnd,nil]
    simp only [avg,loss,ok,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]; split
    · unfold barrier; positivity
    · exact off _ (by assumption)
  | succ n ih =>
    by_cases g : good x
    · have fold (i : Fin 3) (w : Word) : loss r x (i::w)=loss r (walkEnd r x [i]) w := by simp [loss,cons,g]
      have b := free_bound r x t0 tiny
      have e : free r (barrier t) x=barrier t (walkEnd r x [0])/4+barrier t (walkEnd r x [1])/4+barrier t (walkEnd r x [2])/2 := by
        rcases x with ⟨a,b⟩; cases r <;> simp [free,LatticeTiltBarrier.sign,walkEnd,shift,Prod.mk_add_mk,Prod.mk_sub_mk,sub_eq_add_neg] <;> ring_nf
      rw [e] at b
      simp only [avg,fold,Nat.cast_succ,mul_add,mul_one,Real.exp_add]
      linarith only [ih (walkEnd r x [0]),ih (walkEnd r x [1]),ih (walkEnd r x [2]),
        mul_le_mul_of_nonneg_left b (Real.exp_pos (4*t^2*n)).le]
    · have all (i : Fin 3) (w : Word) : loss r x (i::w)=1 := by simp [loss,cons,g]
      simp only [avg,all,constant]
      have e := Real.one_le_exp (show 0 ≤ 4*t^2*((n+1:ℕ):ℝ) by positivity)
      exact le_trans (by norm_num : 1/4+1/4+1/2 ≤ (1:ℝ)) (one_le_mul_of_one_le_of_one_le e (off _ g))
end LatticeWallChernoff

namespace LatticeBridgeExitTail
open Real LatticeWallChernoff LatticeWordExpectation LatticeWallExit LatticeBridgeSplit LatticeDualKernel
open LatticeWordSlacks (Point)
open LatticeFreeLocalLower

theorem exit (r : Bool) (n : ℕ) (x : Point) {s : ℝ} (p : 0 ≤ s) (bound : s ≤ 4*n)
    (np : 0 < n) (hi : s ≤ (x.1:ℝ)) (hj : s ≤ (x.2:ℝ)) :
    avg n (loss r x) ≤ 2*Real.exp (-s^2/(16*n)) := by
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  let t := s/(8*n)
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have small : t ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have er := maximal r n x tp small
  have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (by linarith : -t ≤ 0))
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj (by linarith : -t ≤ 0))
  have b : barrier t x ≤ 2*Real.exp (-t*s) := by unfold barrier; linarith only [h1,h2]
  apply er.trans (le_trans (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le) _)
  rw [show Real.exp (4*t^2*n)*(2*Real.exp (-t*s))=2*Real.exp (4*t^2*n+-t*s) by rw [Real.exp_add]; ring]
  have id : 4*t^2*n+-t*s= -s^2/(16*n) := by dsimp [t]; field_simp; ring
  rw [id]

theorem bridge {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (sp : 0 ≤ s) (small : s ≤ 4*m)
    (x y : Point) (x1 : s ≤ (x.1:ℝ)) (x2 : s ≤ (x.2:ℝ)) (y1 : s ≤ (y.1:ℝ)) (y2 : s ≤ (y.2:ℝ)) :
    (m:ℝ)*(atom (4*m) (y-x)-transition false x y (4*m)) ≤ 4*Real.exp (-s^2/(64*m)) := by
  let a := m/2
  let b := m-a
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [a,b]; omega
  have sum : a+b=m := by dsimp [a,b]; omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have step {k j : ℕ} (hk : 0 < k) (upper : k ≤ m) (mid : m ≤ 4*k) (den : m ≤ 3*j+1)
      (r : Bool) (z : Point) (h : s ≤ (z.1:ℝ)) (h' : s ≤ (z.2:ℝ)) :
      avg (4*k) (loss r z)/(3*j+1) ≤ 2*Real.exp (-s^2/(64*m))/m := by
    have denR : (m:ℝ) ≤ 3*j+1 := by exact_mod_cast den
    have lim : s ≤ 4*(4*k:ℕ) := by push_cast; linarith [show (m:ℝ) ≤ 4*k by exact_mod_cast mid]
    have e := exit r (4*k) z sp lim (by omega) h h'
    push_cast at e
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    have kr : (k:ℝ) ≤ m := by exact_mod_cast upper
    have powle : -s^2/(16*(4*(k:ℝ))) ≤ -s^2/(64*m) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right kr (sq_nonneg s)]
    apply (div_le_div_iff₀ (by positivity) mp).2
    have b := Real.exp_le_exp.mpr powle
    linarith only [mul_le_mul_of_nonneg_right e mp.le,mul_le_mul_of_nonneg_right b mp.le,
      mul_le_mul_of_nonneg_left denR (Real.exp_pos (-s^2/(64*m))).le]
  have e := LatticeBridgeSplit.split a b ha hb x y
  rw [sum] at e
  have wa := step (j:=b) ha (by omega) (by dsimp [a]; omega) (by dsimp [a,b]; omega) false x x1 x2
  have wb := step (j:=a) hb (by omega) (by dsimp [a,b]; omega) (by dsimp [a]; omega) true y y1 y2
  rw [forward]
  have ub : atom (4*m) (y-x)-avg (4*m) (kept x (y-x)) ≤ 4*Real.exp (-s^2/(64*m))/m := by
    linarith only [e,wa,wb,show 4*Real.exp (-s^2/(64*m))/m=2*(2*Real.exp (-s^2/(64*m))/m) by ring]
  exact (le_div_iff₀ mp).mp ub |> (fun q => by linarith only [q])
end LatticeBridgeExitTail

open MeasureTheory Set Finset Filter
open scoped Topology
namespace LatticeUnitGrid
def unitSquare : Set (ℝ × ℝ) := Set.Ico 0 1 ×ˢ Set.Ico 0 1
def interval (m i : ℕ) : Set ℝ := Set.Ico ((i:ℝ)/m) (((i:ℝ)+1)/m)
def cell (m l i j : ℕ) := interval m i ×ˢ interval l j

lemma interval_length {m : ℕ} (hm : 0 < m) (i : ℕ) :
    volume.real (interval m i) = 1/(m:ℝ) := by
  unfold interval
  rw [Real.volume_real_Ico_of_le (by gcongr; linarith : (i:ℝ)/m ≤ (i+1)/m)]
  ring
lemma cell_area {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (i j : ℕ) :
    volume.real (cell m l i j) = 1/(m:ℝ)*(1/(l:ℝ)) := by
  rw [cell,Measure.volume_eq_prod,measureReal_prod_prod,interval_length hm,interval_length hl]
lemma inside {m i : ℕ} (hi : i < m) : interval m i ⊆ Set.Ico 0 1 := by
  intro x hx
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
  apply (div_le_iff₀ mp).2
  simpa using (show (i:ℝ)+1 ≤ (m:ℝ) by exact_mod_cast hi)
lemma index_mem {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ⌊x*m⌋₊ < m ∧ x ∈ interval m ⌊x*m⌋₊ := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have nn : 0 ≤ x*m := mul_nonneg hx.1 mp.le
  refine ⟨(Nat.floor_lt nn).2 (by nlinarith [hx.2]),(div_le_iff₀ mp).2 (Nat.floor_le nn),?_⟩
  exact (lt_div_iff₀ mp).2 (Nat.lt_floor_add_one _)
lemma index_unique {m i : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ interval m i) :
    ⌊x*m⌋₊ = i := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have a := (div_le_iff₀ mp).mp hx.1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans a)).2 ⟨a,(lt_div_iff₀ mp).mp hx.2⟩

noncomputable def step (m l : ℕ) (w : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :=
  ∑ i ∈ range m, ∑ j ∈ range l, (cell m l i j).indicator (fun _ => w i j) p

lemma measurable_step (m l : ℕ) (w : ℕ → ℕ → ℝ) : Measurable (step m l w) := by
  unfold step
  fun_prop (disch := exact measurableSet_Ico.prod measurableSet_Ico)

lemma evaluate {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (w : ℕ → ℕ → ℝ)
    {p : ℝ × ℝ} (h : p ∈ unitSquare) :
    step m l w p = w ⌊p.1*m⌋₊ ⌊p.2*l⌋₊ := by
  classical
  obtain ⟨hi,hx⟩ := index_mem hm h.1
  obtain ⟨hj,hy⟩ := index_mem hl h.2
  unfold step
  rw [sum_eq_single_of_mem _ (mem_range.mpr hi)]
  · rw [sum_eq_single_of_mem _ (mem_range.mpr hj)]
    · exact indicator_of_mem (show p ∈ cell m l ⌊p.1*m⌋₊ ⌊p.2*l⌋₊ from ⟨hx,hy⟩) _
    · intro j _ ne
      exact indicator_of_notMem (fun q => ne (index_unique hl q.2).symm) _
  · intro i _ ne
    apply sum_eq_zero
    intro j _
    exact indicator_of_notMem (fun q => ne (index_unique hm q.1).symm) _

lemma sum_integral {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (w : ℕ → ℕ → ℝ) :
    ∫ p in unitSquare, step m l w p = (1/(m:ℝ)*(1/(l:ℝ))) * ∑ i ∈ range m, ∑ j ∈ range l, w i j := by
  classical
  have it (i j : ℕ) : Integrable (fun p => (cell m l i j).indicator (fun _ => w i j) p)
      (volume.restrict unitSquare) := by
    haveI : IsFiniteMeasure (volume.restrict unitSquare) :=
      ⟨by simp [unitSquare,Measure.volume_eq_prod,Real.volume_Ico]⟩
    exact (integrable_const _).indicator (measurableSet_Ico.prod measurableSet_Ico)
  unfold step
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => it i j)),Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => it i j),Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have mset : MeasurableSet (cell m l i j) := measurableSet_Ico.prod measurableSet_Ico
  have sub : cell m l i j ⊆ unitSquare := Set.prod_mono (inside (mem_range.mp hi)) (inside (mem_range.mp hj))
  rw [integral_indicator_const _ mset,measureReal_restrict_apply mset,inter_eq_left.mpr sub,cell_area hm hl]
  rfl
end LatticeUnitGrid

namespace LatticeGridLimit
open Set MeasureTheory Filter LatticeUnitGrid
open scoped Topology

theorem average {m l : ℕ → ℕ} (hm : ∀ᶠ n in atTop, 0 < m n) (hl : ∀ᶠ n in atTop, 0 < l n)
    (w : ℕ → ℕ → ℕ → ℝ) (f : ℝ × ℝ → ℝ)
    (bounded : ∀ n i j, |w n i j| ≤ 1)
    (pointwise : ∀ p ∈ unitSquare, Tendsto (fun n => w n ⌊p.1*m n⌋₊ ⌊p.2*l n⌋₊) atTop (𝓝 (f p))) :
    Tendsto (fun n => (1/(m n:ℝ)*(1/(l n:ℝ))) *
      ∑ i ∈ Finset.range (m n), ∑ j ∈ Finset.range (l n), w n i j)
      atTop (𝓝 (∫ p in unitSquare, f p)) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict unitSquare
  have ms : MeasurableSet unitSquare := measurableSet_Ico.prod measurableSet_Ico
  have inside : ∀ᵐ p ∂μ, p ∈ unitSquare := ae_restrict_mem ms
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,unitSquare,Measure.volume_eq_prod,Real.volume_Ico]⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=atTop) (F:=fun n => step (m n) (l n) (w n))
    (f:=f) (fun _ => (1:ℝ)) (Eventually.of_forall (fun n => (measurable_step ..).aestronglyMeasurable))
    (by
      filter_upwards [hm,hl] with n mp lp
      filter_upwards [inside] with p hp
      simpa only [Real.norm_eq_abs,evaluate mp lp _ hp] using bounded n ⌊p.1*m n⌋₊ ⌊p.2*l n⌋₊)
    (integrable_const _) (by
      filter_upwards [inside] with p hp
      apply (pointwise p hp).congr'
      filter_upwards [hm,hl] with n mp lp
      exact (evaluate mp lp _ hp).symm)
  apply h.congr'
  filter_upwards [hm,hl] with n mp lp
  exact sum_integral mp lp _
end LatticeGridLimit

namespace LatticeRectangleAxis
open Real Filter Set
open scoped Topology

noncomputable def cut (r : ℤ) (a : ℝ) (n : ℕ) : ℤ := ⌈(a*Real.sqrt n-r)/4⌉
noncomputable def count (r : ℤ) (a b : ℝ) (n : ℕ) := (cut r b n-cut r a n).toNat
noncomputable def site (r : ℤ) (a : ℝ) (n i : ℕ) : ℤ := 4*(cut r a n+i)+r
theorem cut_mono {a b : ℝ} (h : a ≤ b) (r : ℤ) (n : ℕ) : cut r a n ≤ cut r b n := by
  unfold cut
  apply Int.ceil_mono
  gcongr
theorem count_cast {a b : ℝ} (h : a ≤ b) (r : ℤ) (n : ℕ) :
    (count r a b n:ℤ) = cut r b n-cut r a n :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (cut_mono h r n))
theorem membership {a b : ℝ} (h : a ≤ b) (r : ℤ) {n : ℕ} (hn : 0 < n) (z : ℤ) :
    ((z:ℝ)/Real.sqrt n ∈ Ico a b ∧ 4 ∣ z-r) ↔ ∃ i < count r a b n, site r a n i = z := by
  have hp : 0 < Real.sqrt n := by positivity
  have equiv (k : ℤ) :
      ((4*k+r:ℤ):ℝ)/Real.sqrt n ∈ Ico a b ↔ cut r a n ≤ k ∧ k < cut r b n := by
    unfold cut
    rw [Int.ceil_le,Int.lt_ceil]
    change (a ≤ _ ∧ _ < b) ↔ _
    rw [le_div_iff₀ hp,div_lt_iff₀ hp]
    push_cast
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨hz,k,hk⟩
    have e : z=4*k+r := by omega
    rw [e] at hz
    obtain ⟨lo,hi⟩ := equiv k |>.mp hz
    have ki := Int.toNat_of_nonneg (sub_nonneg.mpr lo)
    refine ⟨(k-cut r a n).toNat,?_,?_⟩
    · exact_mod_cast (show ((k-cut r a n).toNat:ℤ) < (count r a b n:ℤ) by rw [count_cast h,ki]; omega)
    · unfold site; rw [ki]; omega
  · rintro ⟨i,hi,rfl⟩
    have hi' : (i:ℤ) < (count r a b n:ℤ) := by exact_mod_cast hi
    rw [count_cast h] at hi'
    exact ⟨(equiv _).mpr ⟨by omega,by omega⟩,⟨cut r a n+i,by unfold site; omega⟩⟩

theorem root_grows : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem ceil_error (r : ℤ) (a : ℝ) (n : ℕ) :
    0 ≤ 4*(cut r a n:ℝ)+r-a*Real.sqrt n ∧ 4*(cut r a n:ℝ)+r-a*Real.sqrt n ≤ 4 := by
  unfold cut
  constructor
  · linarith [Int.le_ceil ((a*Real.sqrt n-r)/4)]
  · linarith [Int.ceil_lt_add_one ((a*Real.sqrt n-r)/4)]

theorem cut_limit (r : ℤ) (a : ℝ) :
    Tendsto (fun n : ℕ => (cut r a n:ℝ)/Real.sqrt n) atTop (𝓝 (a/4)) := by
  have zero : Tendsto (fun n : ℕ => (4+|(r:ℝ)|)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_grows
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [zero.eventually_lt_const ep,eventually_ge_atTop 1] with n small hn
  have hp : 0 < Real.sqrt n := by positivity
  have s := (div_lt_iff₀ hp).mp small
  obtain ⟨l,u⟩ := ceil_error r a n
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hp).mpr
    nlinarith only [l,s,le_abs_self (r:ℝ),mul_pos ep hp]
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hp).mpr
    nlinarith only [u,s,neg_le_abs (r:ℝ),mul_pos ep hp]

theorem count_limit {a b : ℝ} (h : a ≤ b) (r : ℤ) :
    Tendsto (fun n : ℕ => (count r a b n:ℝ)/Real.sqrt n) atTop (𝓝 ((b-a)/4)) := by
  have eq (n : ℕ) : (count r a b n:ℝ) = (cut r b n:ℝ)-(cut r a n:ℝ) := by exact_mod_cast count_cast h r n
  simpa only [eq,sub_div] using (cut_limit r b).sub (cut_limit r a)

theorem count_pos {a b : ℝ} (h : a < b) (r : ℤ) : ∀ᶠ n in atTop, 0 < count r a b n := by
  filter_upwards [(count_limit h.le r).eventually_const_lt (show 0 < (b-a)/4 by linarith)] with n hn
  by_contra! eq
  simp [Nat.eq_zero_of_le_zero eq] at hn

theorem site_limit {a b : ℝ} (h : a ≤ b) (r : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (site r a n ⌊t*count r a b n⌋₊:ℝ)/Real.sqrt n)
      atTop (𝓝 (a+(b-a)*t)) := by
  have rnd : Tendsto (fun n : ℕ => ((⌊t*count r a b n⌋₊:ℝ)-t*count r a b n)/Real.sqrt n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    have one : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_grows
    intro ε ep
    filter_upwards [one.eventually_lt_const ep,eventually_ge_atTop 1] with n tiny hn
    have hp : 0 < Real.sqrt n := by positivity
    have a1 := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg (count r a b n)))
    have a2 := Nat.lt_floor_add_one (t*(count r a b n:ℝ))
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · apply (lt_div_iff₀ hp).mpr
      linarith [(div_lt_iff₀ hp).mp tiny]
    · apply (div_lt_iff₀ hp).mpr
      linarith [mul_pos ep hp]
  have off : Tendsto (fun n : ℕ => (r:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_grows
  have main := ((cut_limit r a).add (rnd.add ((count_limit h r).const_mul t))).const_mul 4 |>.add off
  convert main using 1
  · ext n; unfold site; push_cast; ring
  · ring
end LatticeRectangleAxis

namespace LatticeMidpointBox
open Real Set Filter MeasureTheory LatticeRectangleAxis LatticeUnitGrid
open LatticeFreeLocalLower LatticeFreeLocalLimit LatticeWordSlacks
open scoped Topology

noncomputable def mass (n : ℕ) (z : Point) := (n:ℝ)*atom (4*n) z
lemma mass_bounds (n : ℕ) (z : Point) : 0 ≤ mass n z ∧ mass n z ≤ 1 := by
  have nn : 0 ≤ atom (4*n) z := by
    rw [← LatticeWallExit.constant (4*n) 0]
    apply LatticeWordExpectation.mono
    intro w _; split <;> norm_num
  have p : 0 ≤ mass n z := mul_nonneg (by positivity) nn
  refine ⟨p,?_⟩
  obtain rfl|np := Nat.eq_zero_or_pos n
  · simp [mass]
  · have c := LatticeFreeDensity.concentration n np z
    change (3*(n:ℝ)+1)*atom (4*n) z ≤ 1 at c
    unfold mass; nlinarith only [c,nn,mul_nonneg (Nat.cast_nonneg n) nn]

noncomputable def gridSite (r : ℤ) (a c : ℝ) (n i j : ℕ) : Point := (site r a n i,site r c n j)

end LatticeMidpointBox

namespace LatticeMidpointSites
open LatticeRectangleAxis Set LatticeWordSlacks
open scoped BigOperators

abbrev Index (a b c d : ℝ) (n : ℕ) := Σ r : Fin 4, Fin (count r.val a b n) × Fin (count r.val c d n)
noncomputable def locate {a b c d : ℝ} {n : ℕ} (k : Index a b c d n) : Point :=
  (site k.1.val a n k.2.1.val,site k.1.val c n k.2.2.val)
noncomputable def sites (a b c d : ℝ) (n : ℕ) : Finset Point :=
  Finset.univ.image (locate (a:=a) (b:=b) (c:=c) (d:=d) (n:=n))
theorem unique {a b c d : ℝ} {n : ℕ} : Function.Injective (locate (a:=a) (b:=b) (c:=c) (d:=d) (n:=n)) := by
  rintro ⟨r,i,j⟩ ⟨s,k,l⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [locate,site] at hx hy
  have rs : r = s := by apply Fin.ext; have := r.isLt; have := s.isLt; omega
  subst s
  have ik : i=k := by apply Fin.ext; omega
  have jl : j=l := by apply Fin.ext; omega
  subst k; subst l; rfl

theorem mem_iff {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) {n : ℕ} (hn : 0 < n) (z : Point) :
    z ∈ sites a b c d n ↔
      ((z.1:ℝ)/Real.sqrt n ∈ Ico a b ∧ (z.2:ℝ)/Real.sqrt n ∈ Ico c d) ∧ 4 ∣ z.2-z.1 := by
  classical
  constructor
  · intro h
    obtain ⟨⟨r,i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,dx⟩ := (membership ab (r.val:ℤ) hn _).mpr ⟨i.val,i.isLt,rfl⟩
    obtain ⟨y,dy⟩ := (membership cd (r.val:ℤ) hn _).mpr ⟨j.val,j.isLt,rfl⟩
    refine ⟨⟨x,y⟩,?_⟩
    change 4 ∣ site r.val c n j.val-site r.val a n i.val
    have e : site r.val c n j.val-site r.val a n i.val = (site r.val c n j.val-r.val)-(site r.val a n i.val-r.val) := by ring
    rw [e]; exact dvd_sub dy dx
  · rintro ⟨⟨hx,hy⟩,period⟩
    let r : Fin 4 := ⟨(z.1 % 4).toNat,by omega⟩
    have eq : (r.val:ℤ)=z.1%4 := by dsimp [r]; omega
    have dx : 4 ∣ z.1-r.val := by rw [eq]; omega
    have dy : 4 ∣ z.2-r.val := by
      rw [show z.2-(r.val:ℤ)=(z.2-z.1)+(z.1-r.val) by ring]; exact dvd_add period dx
    obtain ⟨i,hi,ix⟩ := (membership ab _ hn _).mp ⟨hx,dx⟩
    obtain ⟨j,hj,jy⟩ := (membership cd _ hn _).mp ⟨hy,dy⟩
    exact Finset.mem_image.mpr ⟨⟨r,⟨i,hi⟩,⟨j,hj⟩⟩,Finset.mem_univ _,Prod.ext ix jy⟩

theorem sum_sites (a b c d : ℝ) (n : ℕ) (f : Point → ℝ) :
    ∑ z ∈ sites a b c d n, f z =
      ∑ r : Fin 4, ∑ i ∈ Finset.range (count r.val a b n), ∑ j ∈ Finset.range (count r.val c d n),
        f (site r.val a n i,site r.val c n j) := by
  classical
  unfold sites
  rw [Finset.sum_image (fun _ _ _ _ e => unique e)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro r _
  rw [Fintype.sum_prod_type]
  simp only [locate,← Fin.sum_univ_eq_sum_range]
end LatticeMidpointSites

namespace LatticeRectangleIntegral
open Set Filter Real MeasureTheory LatticeWordSlacks LatticeRectangleAxis LatticeMidpointSites
open LatticeMidpointBox LatticeUnitGrid
open scoped Topology

structure Box where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  cd : c < d
def Box.area (B : Box) : ℝ := (B.b-B.a)*(B.d-B.c)
def Box.atPoint (B : Box) (p : ℝ × ℝ) := (B.a+(B.b-B.a)*p.1,B.c+(B.d-B.c)*p.2)
noncomputable def Box.grid (B : Box) (n : ℕ) := sites B.a B.b B.c B.d n
def compatible (z : Point) := 4 ∣ z.2-z.1
def converges (z : ℕ → Point) (Z : ℝ × ℝ) :=
  (∀ᶠ n in atTop, compatible (z n)) ∧
    Tendsto (fun n => ((z n).1:ℝ)/Real.sqrt n) atTop (𝓝 Z.1) ∧
    Tendsto (fun n => ((z n).2:ℝ)/Real.sqrt n) atTop (𝓝 Z.2)
theorem integrate (B : Box) (w : ℕ → Point → ℝ) (f : ℝ × ℝ → ℝ)
    (bounded : ∀ n z, |w n z| ≤ 1)
    (seq : ∀ (z : ℕ → Point) (Z : ℝ × ℝ), converges z Z → Tendsto (fun n => w n (z n)) atTop (𝓝 (f Z))) :
    Tendsto (fun n : ℕ => (1/(n:ℝ))*∑ z ∈ B.grid n, w n z) atTop
      (𝓝 ((B.area/4)*(∫ p in unitSquare, f (B.atPoint p)))) := by
  let P (r : ℤ) (n : ℕ) := ∑ i ∈ Finset.range (count r B.a B.b n), ∑ j ∈ Finset.range (count r B.c B.d n),
    w n (gridSite r B.a B.c n i j)
  have each (r : ℤ) : Tendsto (fun n : ℕ => (1/(n:ℝ))*P r n) atTop
      (𝓝 (((B.b-B.a)/4)*((B.d-B.c)/4)*(∫ p in unitSquare, f (B.atPoint p)))) := by
    have avg := LatticeGridLimit.average (count_pos B.ab r) (count_pos B.cd r)
      (fun n i j => w n (gridSite r B.a B.c n i j)) (fun p => f (B.atPoint p))
      (fun n i j => bounded ..) (by
        intro p hp
        apply seq
        refine ⟨Eventually.of_forall (fun n => ?_),site_limit B.ab.le r hp.1.1,site_limit B.cd.le r hp.2.1⟩
        dsimp [compatible,gridSite,site]
        exact ⟨(cut r B.c n+ (⌊p.2*count r B.c B.d n⌋₊:ℤ))-(cut r B.a n+(⌊p.1*count r B.a B.b n⌋₊:ℤ)),by ring⟩)
    apply (((count_limit B.ab.le r).mul (count_limit B.cd.le r)).mul avg).congr'
    filter_upwards [eventually_ge_atTop 1,count_pos B.ab r,count_pos B.cd r] with n hn hp hq
    change ((count r B.a B.b n:ℝ)/Real.sqrt n*((count r B.c B.d n:ℝ)/Real.sqrt n))*
      ((1/(count r B.a B.b n:ℝ)*(1/(count r B.c B.d n:ℝ)))*P r n) = _
    have m : (count r B.a B.b n:ℝ) ≠ 0 := by positivity
    have l : (count r B.c B.d n:ℝ) ≠ 0 := by positivity
    have s : Real.sqrt n ≠ 0 := by positivity
    have np : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring_nf
    simp [Real.sq_sqrt (Nat.cast_nonneg n),mul_comm]
  have lim := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun r _ => each (r.val:ℤ))
  have e : (∑ _r : Fin 4, ((B.b-B.a)/4)*((B.d-B.c)/4)*(∫ p in unitSquare, f (B.atPoint p))) =
      B.area/4*(∫ p in unitSquare, f (B.atPoint p)) := by simp [Box.area]; ring
  rw [e] at lim
  apply lim.congr'
  filter_upwards with n
  change (∑ r : Fin 4, (1/(n:ℝ))*P r.val n) = (1/(n:ℝ))*∑ z ∈ sites B.a B.b B.c B.d n, w n z
  rw [sum_sites,Finset.mul_sum]; rfl
end LatticeRectangleIntegral

namespace LatticeGaussianSkeleton
open Real Filter Set MeasureTheory LatticeWordSlacks LatticeWordExpectation
open LatticeFreeLocalLower LatticeFreeLocalLimit LatticeRectangleIntegral LatticeUnitGrid
open scoped Topology

noncomputable def kernel (n : ℕ) : List Box → Point → Point → ℝ
  | [], x,y => atom (4*n) (y-x)
  | B::bs, x,y => ∑ z ∈ B.grid n, atom (4*n) (z-x)*kernel n bs z y
noncomputable def gaussianKernel : List Box → ℝ × ℝ → ℝ × ℝ → ℝ
  | [], X,Y => density (Y.1-X.1) (Y.2-X.2)
  | B::bs, X,Y => B.area/4*∫ p in unitSquare,
      density ((B.atPoint p).1-X.1) ((B.atPoint p).2-X.2)*gaussianKernel bs (B.atPoint p) Y

theorem row (n : ℕ) (x : Point) (S : Finset Point) :
    ∑ z ∈ S, atom n (z-x) ≤ 1 := by
  classical
  have sum_avg {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → Word → ℝ) :
      avg k (fun w => ∑ i ∈ s, f i w)=∑ i ∈ s, avg k (f i) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]
  unfold atom
  rw [← sum_avg n S (fun z w => if shift w=z-x then (1:ℝ) else 0)]
  calc
    _ ≤ avg n (fun _ => 1) := ?_
    _ = 1 := LatticeWallExit.constant n 1
  apply mono
  intro w _
  have eq (z : Point) : shift w=z-x ↔ x+shift w=z := by constructor <;> intro h
                                                        · rw [h]; abel
                                                        · rw [←h]; abel
  simp_rw [eq]
  simp only [Finset.sum_ite_eq,Finset.sum_const_zero]
  split <;> norm_num

lemma atom_nn (n : ℕ) (z : Point) : 0 ≤ atom n z := by
  rw [←LatticeWallExit.constant n 0]
  apply mono
  intro w _; split <;> norm_num
lemma nn (n : ℕ) (bs : List Box) (x y : Point) : 0 ≤ kernel n bs x y := by
  induction bs generalizing x with
  | nil => exact atom_nn ..
  | cons B bs ih => exact Finset.sum_nonneg (fun z _ => mul_nonneg (atom_nn ..) (ih z))

theorem bound (n : ℕ) (bs : List Box) (x y : Point) : (n:ℝ)*kernel n bs x y ≤ 1 := by
  induction bs generalizing x with
  | nil => exact (LatticeMidpointBox.mass_bounds n (y-x)).2
  | cons B bs ih =>
    rw [kernel,Finset.mul_sum]
    apply le_trans _ (row (4*n) x (B.grid n))
    apply Finset.sum_le_sum
    intro z _
    calc
      _ = atom (4*n) (z-x)*((n:ℝ)*kernel n bs z y) := by ring
      _ ≤ atom (4*n) (z-x)*1 := mul_le_mul_of_nonneg_left (ih z) (atom_nn ..)
      _ = _ := mul_one _

lemma displacement {x y : ℕ → Point} {X Y : ℝ × ℝ} (hx : converges x X) (hy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) (y n-x n)) atTop
      (𝓝 (density (Y.1-X.1) (Y.2-X.2))) := by
  apply gaussian
  · filter_upwards [hx.1,hy.1] with n h k
    change 4 ∣ ((y n).2-(x n).2)-((y n).1-(x n).1)
    rw [show ((y n).2-(x n).2)-((y n).1-(x n).1) = ((y n).2-(y n).1)-((x n).2-(x n).1) by abel]
    exact dvd_sub k h
  · simpa only [Prod.fst_sub,Int.cast_sub,sub_div] using hy.2.1.sub hx.2.1
  · simpa only [Prod.snd_sub,Int.cast_sub,sub_div] using hy.2.2.sub hx.2.2

theorem finite_mesh (bs : List Box) (x y : ℕ → Point) (X Y : ℝ × ℝ)
    (hx : converges x X) (hy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*kernel n bs (x n) (y n)) atTop (𝓝 (gaussianKernel bs X Y)) := by
  induction bs generalizing x X with
  | nil => exact displacement hx hy
  | cons B bs ih =>
    let w (n : ℕ) (z : Point) := ((n:ℝ)*atom (4*n) (z-x n))*((n:ℝ)*kernel n bs z (y n))
    have h := integrate B w (fun Z => density (Z.1-X.1) (Z.2-X.2)*gaussianKernel bs Z Y) (by
      intro n z
      have ⟨h0,h1⟩ := LatticeMidpointBox.mass_bounds n (z-x n)
      unfold LatticeMidpointBox.mass at h0 h1
      have h2 := mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (nn n bs z (y n))
      dsimp only [w]
      rw [abs_of_nonneg (mul_nonneg h0 h2)]
      simpa using mul_le_mul h1 (bound n bs z (y n)) h2 zero_le_one)
      (fun z Z hz => (displacement hx hz).mul (ih z Z hz))
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (n:ℝ) ≠ 0 := by positivity
    change 1/(n:ℝ)*_ = (n:ℝ)*kernel n (B::bs) (x n) (y n)
    rw [kernel,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [w]; field_simp <;> ring
end LatticeGaussianSkeleton

namespace LatticeSkeletonEvents
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeWordSlacks LatticeWordExpectation
open LatticeFreeLocalLower Set

def visits (n : ℕ) : List Box → Point → Word → Prop
  | [],_,_ => True
  | B::bs,x,w =>
    let z := x+shift (w.take (4*n))
    ((z.1:ℝ)/Real.sqrt n ∈ Ico B.a B.b ∧ (z.2:ℝ)/Real.sqrt n ∈ Ico B.c B.d) ∧
      visits n bs z (w.drop (4*n))

noncomputable def event (n : ℕ) (bs : List Box) (x y : Point) (w : Word) : ℝ := by
  classical exact if visits n bs x w ∧ x+shift w=y then 1 else 0
lemma period {n : ℕ} (u : Word) (len : u.length=4*n) : compatible (shift u) := by
  refine ⟨(u.count 1:ℤ)-n,?_⟩; dsimp [shift]; have := length_counts u; omega
lemma compatible_add {x z : Point} (hx : compatible x) (hz : compatible z) : compatible (x+z) := by
  change 4 ∣ (x.2+z.2)-(x.1+z.1)
  rw [show (x.2+z.2)-(x.1+z.1)=(x.2-x.1)+(z.2-z.1) by abel]
  exact dvd_add hx hz

private theorem sum_avg {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → Word → ℝ) :
    avg k (fun w => ∑ i ∈ s, f i w)=∑ i ∈ s, avg k (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]

theorem probability {n : ℕ} (hn : 0 < n) (bs : List Box) (x y : Point) (hx : compatible x) :
    avg ((bs.length+1)*(4*n)) (event n bs x y)=kernel n bs x y := by
  classical
  induction bs generalizing x with
  | nil =>
    simp only [List.length_nil,zero_add,one_mul,kernel,atom]
    congr 1
    funext w
    have iff : x+shift w=y ↔ shift w=y-x := by
      constructor
      · intro h; rw [←h]; abel
      · intro h; rw [h]; abel
    simp [event,visits,iff]
  | cons B bs ih =>
    let k := (bs.length+1)*(4*n)
    rw [show ((B::bs).length+1)*(4*n)=4*n+k by dsimp [k]; ring,append,kernel]
    let f (z : Point) (u : Word) := (if x+shift u=z then 1 else 0:ℝ)*kernel n bs z y
    have formula (z : Point) : avg (4*n) (f z)=atom (4*n) (z-x)*kernel n bs z y := by
      have eq (u : Word) : f z u=kernel n bs z y*(if shift u=z-x then 1 else 0) := by
        have equiv : x+shift u=z ↔ shift u=z-x := by
          constructor
          · intro h; rw [←h]; abel
          · intro h; rw [h]; abel
        simp only [f,equiv,mul_comm]
      rw [show f z = _ from funext eq,scale]; exact mul_comm ..
    rw [← Finset.sum_congr rfl (fun z (_ : z ∈ B.grid n) => formula z),←sum_avg]
    apply le_antisymm <;> apply mono <;> intro u hu
    all_goals
      let z := x+shift u
      have hz : compatible z := compatible_add hx (period u hu)
      have mem := LatticeMidpointSites.mem_iff B.ab.le B.cd.le hn z
      have cut (v : Word) : (u++v).take (4*n)=u := by rw [←hu,List.take_left]
      have drop (v : Word) : (u++v).drop (4*n)=v := by rw [←hu,List.drop_left]
      have pt (v : Word) : event n (B::bs) x y (u++v) =
          if z ∈ B.grid n then event n bs z y v else 0 := by
        by_cases ok : z ∈ B.grid n
        · obtain ⟨⟨a,b⟩,_⟩ := mem.mp ok
          simp only [event,visits,cut,drop,shift_append,←add_assoc,show x+shift u=z from rfl,a,b,true_and,if_pos ok]
        · have fail : ¬((z.1:ℝ)/Real.sqrt n ∈ Ico B.a B.b ∧ (z.2:ℝ)/Real.sqrt n ∈ Ico B.c B.d) :=
            fun p => ok (mem.mpr ⟨p,hz⟩)
          simp only [event,visits,cut,drop,show x+shift u=z from rfl,fail,false_and,if_false,if_neg ok]
      simp_rw [pt]
      by_cases ok : z ∈ B.grid n
      · simp only [if_pos ok]; rw [show avg k (event n bs z y) = _ from ih z hz]
        simp [f,show x+shift u=z from rfl,ok]
      · simp only [if_neg ok,LatticeWallExit.constant]
        simp [f,show x+shift u=z from rfl,ok]
end LatticeSkeletonEvents

namespace LatticeSkeletonWallError
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeWordSlacks LatticeDualKernel LatticeFreeLocalLower
open Finset Real

theorem atom_column (t : ℕ) (y : Point) (S : Finset Point) : ∑ x ∈ S, atom t (y-x) ≤ 1 := by
  have h := row t (-y) (S.image (fun z => -z))
  rw [sum_image (fun _ _ _ _ e => neg_injective e)] at h
  simpa only [sub_neg_eq_add,neg_add_eq_sub] using h

theorem column (n : ℕ) (bs : List Box) (y : Point) (S : Finset Point) : ∑ x ∈ S, kernel n bs x y ≤ 1 := by
  induction bs generalizing S with
  | nil => exact atom_column ..
  | cons B bs ih =>
    simp only [kernel]; rw [sum_comm]
    apply le_trans _ (ih (B.grid n))
    apply sum_le_sum
    intro z hz
    rw [←Finset.sum_mul]
    simpa using mul_le_mul_of_nonneg_right (atom_column (4*n) z S) (nn n bs z y)

noncomputable def killed (n : ℕ) : List Box → Point → Point → ℝ
  | [], x,y => transition false x y (4*n)
  | B::bs, x,y => ∑ z ∈ B.grid n, transition false x z (4*n)*killed n bs z y
lemma step_nn (n : ℕ) (x y : Point) : 0 ≤ transition false x y (4*n) := by
  rw [forward,←LatticeWallExit.constant (4*n) 0]
  apply LatticeWordExpectation.mono
  intro w _; unfold LatticeBridgeSplit.kept; split <;> norm_num

def margin (s : ℝ) (x : Point) := s ≤ (x.1:ℝ) ∧ s ≤ (x.2:ℝ)

theorem error_bound {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 4*n)
    (bs : List Box) (x y : Point) (hx : margin s x) (hy : margin s y)
    (inside : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin s z) :
    (n:ℝ)*(kernel n bs x y-killed n bs x y) ≤ ((bs.length:ℝ)+1)*(4*Real.exp (-s^2/(64*n))) := by
  let e := 4*Real.exp (-s^2/(64*n))
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have localErr {i j : Point} (hi : margin s i) (hj : margin s j) :
      (n:ℝ)*(atom (4*n) (j-i)-transition false i j (4*n)) ≤ e :=
    LatticeBridgeExitTail.bridge hn hs small i j hi.1 hi.2 hj.1 hj.2
  induction bs generalizing x with
  | nil => simpa only [kernel,killed,List.length_nil,Nat.cast_zero,zero_add,one_mul] using localErr hx hy
  | cons B bs ih =>
    let c := ((bs.length:ℝ)+1)*e
    have cp : 0 ≤ c := mul_nonneg (by positivity) ep
    have cost (z : Point) (hz : z ∈ B.grid n) :
        (n:ℝ)*(atom (4*n) (z-x)*kernel n bs z y-transition false x z (4*n)*killed n bs z y) ≤
          e*kernel n bs z y+atom (4*n) (z-x)*c := by
      have room := inside B (by simp) z hz
      have first := mul_le_mul_of_nonneg_right (localErr hx room) (nn n bs z y)
      have second := mul_le_mul_of_nonneg_left (ih z room (fun b hb => inside b (by simp [hb]))) (step_nn n x z)
      have upper := mul_le_mul_of_nonneg_right (LatticeGaussianInterior.dominated n x z) cp
      dsimp only [c,e] at *
      linarith only [first,second,upper]
    have all := sum_le_sum cost
    rw [sum_add_distrib,←sum_mul] at all
    have left := mul_le_mul_of_nonneg_left (column n bs y (B.grid n)) ep
    have right := mul_le_mul_of_nonneg_right (row (4*n) x (B.grid n)) cp
    simp only [mul_sum] at left
    simp only [killed,kernel,←sum_sub_distrib,mul_sum,List.length_cons,Nat.cast_add,Nat.cast_one]
    dsimp only [c,e] at *
    linarith only [all,left,right]
end LatticeSkeletonWallError

namespace LatticeMeshLower
open Real Filter MeasureTheory LatticeWordSlacks LatticeWordExpectation LatticeDualKernel
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeSkeletonWallError
open scoped Topology

theorem compose (x y : Point) (t k : ℕ) (S : Finset Point) :
    ∑ z ∈ S, transition false x z t*transition false z y k ≤ transition false x y (t+k) := by
  classical
  let f (z : Point) (u : Word) := LatticeBridgeSplit.kept x (z-x) u * transition false z y k
  have coeff (z : Point) : avg t (f z) = transition false x z t*transition false z y k := by
    have eq (u : Word) : f z u = transition false z y k*LatticeBridgeSplit.kept x (z-x) u := mul_comm ..
    rw [show f z = _ from funext eq,scale,← forward]; exact mul_comm ..
  have swap (l : ℕ) (g : Point → Word → ℝ) : avg l (fun u => ∑ z ∈ S, g z u)=∑ z ∈ S, avg l (g z) := by
    induction l generalizing g with
    | zero => rfl
    | succ l ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]
  rw [← Finset.sum_congr rfl (fun z (_ : z ∈ S) => coeff z),←swap,forward,append]
  apply mono
  intro u _
  let z := x+shift u
  have eq (q : Point) : shift u=q-x ↔ z=q := by
    constructor
    · intro e; dsimp [z]; rw [e]; abel
    · rintro rfl; dsimp [z]; abel
  by_cases ok : legal x u
  · simp only [f,LatticeBridgeSplit.kept,ok,true_and,eq]
    have cond (v : Word) : legal x (u++v) ∧ shift (u++v)=y-x ↔ legal z v ∧ shift v=y-z := by
      rw [legal_append,shift_append]
      have e : shift u+shift v=y-x ↔ shift v=y-z := by
        dsimp [z]
        constructor
        · intro h; linear_combination (norm := abel) h
        · intro h; linear_combination (norm := abel) h
      simp [ok,e,z]
    simp only [cond]
    by_cases h : z ∈ S
    · simp [h,forward]; exact le_rfl
    · simp [h]; conv_lhs => rw [← LatticeWallExit.constant k 0]
      apply mono; intro v _; split <;> norm_num
  · simp only [f,LatticeBridgeSplit.kept,ok,false_and,if_false,zero_mul,Finset.sum_const_zero]
    conv_lhs => rw [← LatticeWallExit.constant k 0]
    apply mono; intro v _; split <;> norm_num

theorem below (n : ℕ) (bs : List Box) (x y : Point) : killed n bs x y ≤ transition false x y ((bs.length+1)*(4*n)) := by
  induction bs generalizing x with
  | nil => simp [killed]
  | cons B bs ih =>
    rw [show ((B::bs).length+1)*(4*n)=4*n+(bs.length+1)*(4*n) by simp; ring,killed]
    apply le_trans _ (compose x y _ _ (B.grid n))
    exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z) (step_nn ..))

theorem lower {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 4*n)
    (bs : List Box) (x y : Point) (hx : margin s x) (hy : margin s y)
    (inside : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin s z) :
    (n:ℝ)*kernel n bs x y-((bs.length:ℝ)+1)*(4*Real.exp (-s^2/(64*n))) ≤
      (n:ℝ)*transition false x y ((bs.length+1)*(4*n)) := by
  linarith only [error_bound hn hs small bs x y hx hy inside,
    mul_le_mul_of_nonneg_left (below n bs x y) (Nat.cast_nonneg n (α:=ℝ))]
end LatticeMeshLower

namespace LatticeMeshUpper
open Real Set LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeFreeLocalLower
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeSkeletonWallError LatticeSkeletonEvents
open LatticeDomainKernel (safe)

def box (M : ℝ) (h : 0 < M) : Box := ⟨0,M,0,M,h,h⟩
def bounded (H : ℤ) (z : Point) := 0 ≤ z.1 ∧ z.1 ≤ H ∧ 0 ≤ z.2 ∧ z.2 ≤ H
lemma suffix (A : Point → Prop) (x : Point) (u v : Word) (h : safe A x (u++v)) :
    safe A (x+shift u) v := by
  intro k hk
  have p := h (u.length+k) (by simp [hk])
  simpa only [List.take_append,List.take_of_length_le (show u.length ≤ u.length+k by omega),
    Nat.add_sub_cancel_left,shift_append,add_assoc] using p
lemma in_boxes {n : ℕ} (hn : 0 < n) {M : ℝ} (mp : 0 < M) {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n)
    (q : ℕ) (x : Point) (w : Word) (h : safe (bounded H) x w) :
    visits n (List.replicate q (box M mp)) x w := by
  induction q generalizing x w with
  | zero => trivial
  | succ q ih =>
    rw [List.replicate_succ,visits]
    let u := w.take (4*n)
    let v := w.drop (4*n)
    have split : u++v=w := List.take_append_drop ..
    have hh : safe (bounded H) x (u++v) := split.symm ▸ h
    have g := hh u.length (by simp)
    rw [List.take_left] at g
    have rp : 0 < Real.sqrt n := by positivity
    have coord {t : ℤ} (p : 0 ≤ t) (up : t ≤ H) : (t:ℝ)/Real.sqrt n ∈ Ico 0 M :=
      ⟨div_nonneg (by exact_mod_cast p) rp.le,(div_lt_iff₀ rp).2 ((by exact_mod_cast up : (t:ℝ) ≤ H).trans_lt cap)⟩
    exact ⟨⟨coord g.1 g.2.1,coord g.2.2.1 g.2.2.2⟩,ih _ _ (suffix _ x u v hh)⟩
private theorem add_avg (t : ℕ) (f g : Word → ℝ) :
    avg t (fun w => f w+g w)=avg t f+avg t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [avg,ih]; ring

theorem cap_loss {n : ℕ} (hn : 0 < n) {M : ℝ} (mp : 0 < M) {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n)
    (q : ℕ) (x y : Point) (hx : compatible x) :
    transition false x y ((q+1)*(4*n)) + transition false ((H,H)-y) ((H,H)-x) ((q+1)*(4*n)) ≤
      kernel n (List.replicate q (box M mp)) x y + atom ((q+1)*(4*n)) (y-x) := by
  classical
  let bs := List.replicate q (box M mp)
  have len : bs.length=q := List.length_replicate
  have e := probability hn bs x y hx
  rw [len] at e
  rw [← e,←dual ((H,H)-x) ((H,H)-y),forward x y,transition,atom,←add_avg,←add_avg]
  apply mono
  intro w _
  have endp : x+shift w=y ↔ shift w=y-x := by
    constructor
    · intro h; rw [←h]; abel
    · intro h; rw [h]; abel
  have rev : walkEnd true ((H,H)-x) w=(H,H)-y ↔ shift w=y-x := by
    change (H,H)-x-shift w=(H,H)-y ↔ _
    constructor <;> intro h <;> linear_combination (norm := abel) -h
  have both (l : legal x w) (u : admits true ((H,H)-x) w) : visits n bs x w := by
    apply in_boxes hn mp cap
    intro j hj
    obtain ⟨a,b⟩ := l j hj
    obtain ⟨c,d⟩ := u j hj
    change 0 ≤ H-x.1-(shift (w.take j)).1 at c
    change 0 ≤ H-x.2-(shift (w.take j)).2 at d
    exact ⟨a,by dsimp; omega,b,by dsimp; omega⟩
  unfold LatticeBridgeSplit.kept event
  simp only [rev,endp]
  split_ifs <;> norm_num <;> tauto

theorem upper {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (mp : 0 < M) {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n)
    (q : ℕ) (x y : Point) (hx : compatible x) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 4*((q+1)*n:ℕ))
    (start : margin s ((H,H)-x)) (stop : margin s ((H,H)-y)) :
    (((q+1)*n:ℕ):ℝ)*(transition false x y ((q+1)*(4*n))-kernel n (List.replicate q (box M mp)) x y)
      ≤ 4*Real.exp (-s^2/(64*((q+1)*n:ℕ))) := by
  have identity : (q+1)*(4*n)=4*((q+1)*n) := by ring
  have err := LatticeBridgeExitTail.bridge (m:=(q+1)*n) (by nlinarith) hs small ((H,H)-y) ((H,H)-x) stop.1 stop.2 start.1 start.2
  rw [show (H,H)-x-((H,H)-y)=y-x by abel,←identity] at err
  have loss := cap_loss (by omega : 0 < n) mp cap q x y hx
  linarith only [err,mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg ((q+1)*n) (α:=ℝ))]
end LatticeMeshUpper

end

section
section
namespace LatticeFreeGradient
open Real LatticeWordSlacks LatticeWordExpectation
def U : Point := (1,0)
def D : Point := (-1,2)
def L : Point := (0,-1)
def score (z : Point) : ℝ := 4*z.1+2*z.2
lemma additive (i j : Point) : score (i+j)=score i+score j := by simp [score]; ring
lemma first : shift [(0:Fin 3)]=U := by decide
lemma second : shift [(1:Fin 3)]=D := by decide
lemma third : shift [(2:Fin 3)]=L := by decide
lemma cons_shift (i : Fin 3) (w : Word) : shift (i::w)=shift [i]+shift w := shift_append [i] w

lemma consU (w : Word) : shift (0::w)=U+shift w := by rw [cons_shift,first]
lemma consD (w : Word) : shift (1::w)=D+shift w := by rw [cons_shift,second]
lemma consL (w : Word) : shift (2::w)=L+shift w := by rw [cons_shift,third]
noncomputable def smooth (n : ℕ) (f : Point → ℝ) (x : Point) := avg n (fun w => f (x+shift w))
noncomputable def weighted (n : ℕ) (f : Point → ℝ) (x : Point) :=
  avg n (fun w => score (shift w)*f (x+shift w))
noncomputable def step (f : Point → ℝ) (x : Point) := f (x+U)/4+f (x+D)/4+f (x+L)/2
lemma propagate (n : ℕ) (f : Point → ℝ) (x : Point) :
    smooth (n+1) f x=step (smooth n f) x := by
  simp only [smooth,step,avg,consU,consD,consL,←add_assoc]
lemma weighted_step (n : ℕ) (f : Point → ℝ) (x : Point) :
    weighted (n+1) f x=smooth n f (x+U)-smooth n f (x+L)+step (weighted n f) x := by
  have add_avg (k : ℕ) (g h : Word → ℝ) : avg k (fun w => g w+h w)=avg k g+avg k h := by
    induction k generalizing g h with
    | zero => rfl
    | succ k ih => simp only [avg,ih]; ring
  simp only [weighted,step,smooth,avg,consU,consD,consL,additive,←add_assoc,add_mul,add_avg,scale]
  norm_num [score,U,D,L]; ring

theorem score_formula (n : ℕ) (f : Point → ℝ) (x : Point) :
    weighted (n+1) f x=((n:ℝ)+1)*(smooth n f (x+U)-smooth n f (x+L)) := by
  induction n generalizing x with
  | zero =>
    rw [weighted_step]; simp [weighted,step,avg,score,shift]
  | succ n ih =>
    rw [weighted_step]
    simp only [step,ih,propagate,Nat.cast_add,Nat.cast_one]
    have commute (a b : Point) : x+a+b=x+b+a := by abel
    rw [commute D U,commute L U,commute L D]
    ring

theorem second_moment (n : ℕ) : avg n (fun w => score (shift w)^2) = 6*n := by
  induction n with
  | zero => simp [avg,score,shift]
  | succ n ih =>
    rw [avg,←linear]
    simp only [consU,consD,consL,additive]
    have p (z : Point) : (score U+score z)^2/4+(score D+score z)^2/4+(score L+score z)^2/2=score z^2+6 := by
      norm_num [U,D,L,score]; ring
    simp_rw [p]
    have c (k : ℕ) (f : Word → ℝ) : avg k (fun w => f w+6)=avg k f+6 := by
      induction k generalizing f with
      | zero => rfl
      | succ k ih => simp only [avg,ih]; ring
    rw [c,ih]; push_cast; ring
end LatticeFreeGradient

end

section
namespace LatticeDiagonalTranslation
open Real LatticeWordSlacks LatticeWordExpectation LatticeFreeGradient
theorem derivative (n : ℕ) (f : Point → ℝ) (x : Point) {B : ℝ} (bp : 0 ≤ B) (bd : ∀ z, |f z| ≤ B) :
    |smooth n f (x+U)-smooth n f (x+L)| ≤ B*(Real.sqrt (6*((n:ℝ)+1))/((n:ℝ)+1)) := by
  let t := Real.sqrt (6*((n:ℝ)+1))
  have tp : 0 < t := by dsimp [t]; positivity
  have sq : t^2=6*((n:ℝ)+1) := Real.sq_sqrt (by positivity)
  have N : 0 < (n:ℝ)+1 := by positivity
  let A (w : Word) := score (shift w)
  let F (w : Word) := f (x+shift w)
  have wt (sign : ℝ) (sgn : |sign| ≤ 1) : sign*weighted (n+1) f x ≤ B*t := by
    let G (w : Word) := sign*(A w*F w)
    have point (w : Word) : (2*t)*G w ≤ B*(A w^2+t^2) := by
      have h : G w ≤ |A w| * B := calc
        _ ≤ |G w| := le_abs_self _
        _ = |sign| * (|A w| * |F w|) := by simp [G,abs_mul]
        _ ≤ 1*(|A w| * B) := mul_le_mul sgn (mul_le_mul_of_nonneg_left (bd _) (abs_nonneg _)) (by positivity) zero_le_one
        _ = _ := one_mul _
      have y : 2*t*|A w| ≤ A w^2+t^2 := by nlinarith only [sq_nonneg (|A w|-t),sq_abs (A w)]
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t),mul_le_mul_of_nonneg_left y bp]
    have calc_avg := mono (n+1) (fun w _ => point w)
    have c (k : ℕ) (g : Word → ℝ) : avg k (fun w => g w+t^2)=avg k g+t^2 := by
      induction k generalizing g with
      | zero => rfl
      | succ k ih => simp only [avg,ih]; ring
    simp only [G,F,A,scale,c,second_moment,Nat.cast_add,Nat.cast_one] at calc_avg
    change sign*(avg (n+1) (fun w => score (shift w)*f (x+shift w))) ≤ B*t
    apply (le_of_mul_le_mul_left (a:=2*t) _ (by positivity))
    calc
      _ ≤ B*(6*((n:ℝ)+1)+t^2) := calc_avg
      _ = _ := by rw [←sq]; ring
  have abs_bound : |weighted (n+1) f x| ≤ B*t := by
    rw [abs_le]; constructor
    · linarith only [wt (-1) (by norm_num)]
    · simpa using wt 1 (by norm_num)
  rw [score_formula,abs_mul,abs_of_pos N] at abs_bound
  change _ ≤ B*(t/((n:ℝ)+1))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ N).2
  linarith only [abs_bound]

theorem diagonal (n k : ℕ) (f : Point → ℝ) (x : Point) {B : ℝ} (bp : 0 ≤ B) (bd : ∀ z, |f z| ≤ B) :
    |smooth n f (x+((k:ℤ),(k:ℤ)))-smooth n f x| ≤ (k:ℝ)*B*(Real.sqrt (6*((n:ℝ)+1))/((n:ℝ)+1)) := by
  induction k with
  | zero => simp [show ((0:ℤ),(0:ℤ))=(0:Point) by rfl]
  | succ k ih =>
    let y := x+((k:ℤ),(k:ℤ))
    have g := derivative n f (y-L) bp bd
    have e : y-L+U=x+(((k+1:ℕ):ℤ),((k+1:ℕ):ℤ)) := by ext <;> simp [y,U,L] <;> ring
    rw [e,sub_add_cancel] at g
    calc
      _ ≤ |smooth n f (x+(((k+1:ℕ):ℤ),((k+1:ℕ):ℤ)))-smooth n f y|+
          |smooth n f y-smooth n f x| := abs_sub_le ..
      _ ≤ _ := by push_cast at g ⊢; dsimp only [y] at *; linarith only [g,ih]
end LatticeDiagonalTranslation

end

section
namespace LatticeKernelEndpointGradient
open scoped Classical
open Real LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel
open LatticeFreeGradient LatticeDiagonalTranslation LatticeFreeLocalLower

lemma admits_split (r : Bool) (x : Point) (u v : Word) :
    admits r x (u++v) ↔ admits r x u ∧ admits r (walkEnd r x u) v := by
  induction u generalizing x with
  | nil =>
    have nil : shift []=0 := by decide
    have e : walkEnd r x []=x := by simp [walkEnd,nil]
    have start (a : Word) (h : admits r x a) : admits r x [] := by
      intro k hk; have p := h 0 (Nat.zero_le _); simpa [e] using p
    simp only [List.nil_append,e]
    exact ⟨fun h => ⟨start _ h,h⟩,And.right⟩
  | cons i u ih =>
    have eq : walkEnd r x (i::u)=walkEnd r (walkEnd r x [i]) u := walk_append r x [i] u
    simp only [List.cons_append,cons,ih,eq,and_assoc]

lemma split (r : Bool) (x y : Point) (a b : ℕ) : transition r x y (a+b) =
    avg a (fun u => if admits r x u then transition r (walkEnd r x u) y b else 0) := by
  classical
  unfold transition
  rw [append]
  congr 1; funext u
  by_cases h : admits r x u <;> simp [h,admits_split,walk_append,LatticeWallExit.constant]

lemma bounds (r : Bool) (n : ℕ) (x y : Point) : 0 ≤ transition r x y (4*n) ∧ (n:ℝ)*transition r x y (4*n) ≤ 1 := by
  have forward (a b : Point) : 0 ≤ transition false a b (4*n) ∧ (n:ℝ)*transition false a b (4*n) ≤ 1 :=
    ⟨LatticeSkeletonWallError.step_nn ..,(mul_le_mul_of_nonneg_left (LatticeGaussianInterior.dominated ..)
      (Nat.cast_nonneg n (α:=ℝ))).trans (LatticeMidpointBox.mass_bounds ..).2⟩
  cases r with
  | false => exact forward ..
  | true => rw [dual]; exact forward ..

noncomputable def released (r : Bool) (k n : ℕ) (x y : Point) :=
  avg k (fun u => (n:ℝ)*transition r (walkEnd r x u) y (4*n))
theorem release_error (r : Bool) (k n : ℕ) (x y : Point) :
    0 ≤ released r k n x y-(n:ℝ)*transition r x y (k+4*n) ∧
      released r k n x y-(n:ℝ)*transition r x y (k+4*n) ≤ avg k (LatticeWallExit.loss r x) := by
  classical
  rw [split,←scale]
  have sub_avg (t : ℕ) (f g : Word → ℝ) : avg t (fun w => f w-g w)=avg t f-avg t g := by
    induction t generalizing f g with
    | zero => rfl
    | succ t ih => simp only [avg,ih]; ring
  unfold released
  rw [←sub_avg]
  constructor
  · conv_lhs => rw [←LatticeWallExit.constant k 0]
    apply mono
    intro u _
    by_cases h : admits r x u <;> simp [h,mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (bounds r n (walkEnd r x u) y).1]
  · apply mono
    intro u _
    by_cases h : admits r x u <;> simp [h,LatticeWallExit.loss,(bounds r n (walkEnd r x u) y).2]

theorem released_gradient (r : Bool) (k n h : ℕ) (x y : Point) :
    |released r k n (x+((h:ℤ),(h:ℤ))) y-released r k n x y| ≤
      (h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1)) := by
  let f (a : Point) := (n:ℝ)*transition r a y (4*n)
  have cap (a : Point) : |f a| ≤ 1 := by
    dsimp [f]; rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (bounds r n a y).1)]
    exact (bounds r n a y).2
  cases r with
  | false =>
    simpa [f,smooth,released,walkEnd] using diagonal k h f x zero_le_one cap
  | true =>
    let H : Point := ((h:ℤ),(h:ℤ))
    have g := diagonal k h (fun z => f (-z)) (-(x+H)) zero_le_one (fun z => cap (-z))
    rw [show -(x+H)+((h:ℤ),(h:ℤ))= -x by change -(x+H)+H= -x; abel,abs_sub_comm,mul_one] at g
    have eq (a : Point) : smooth k (fun z => f (-z)) (-a)=released true k n a y := by
      unfold smooth released; congr 1; funext u
      change f (-(-a+shift u))=f (a-shift u)
      congr 1; abel
    rwa [eq,eq] at g

theorem diagonal (r : Bool) {k n : ℕ} (kp : 0 < k) (x y : Point) (h : ℕ) {s : ℝ}
    (sp : 0 ≤ s) (small : s ≤ 4*k) (x1 : s ≤ (x.1:ℝ)) (x2 : s ≤ (x.2:ℝ)) :
    |(n:ℝ)*transition r (x+((h:ℤ),(h:ℤ))) y (k+4*n)-
      (n:ℝ)*transition r x y (k+4*n)| ≤
        (h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1))+2*Real.exp (-s^2/(16*k)) := by
  let x' := x+((h:ℤ),(h:ℤ))
  have e := release_error r k n x y
  have e' := release_error r k n x' y
  have b := LatticeBridgeExitTail.exit r k x sp small kp x1 x2
  have b' := LatticeBridgeExitTail.exit r k x' sp small kp (by dsimp [x']; push_cast; linarith) (by dsimp [x']; push_cast; linarith)
  have g := abs_le.mp (released_gradient r k n h x y)
  change |(n:ℝ)*transition r x' y _ - _| ≤ _
  change _ ≤ released r k n x' y-released r k n x y ∧ _ at g
  rw [abs_le]; constructor <;> linarith only [e.1,e'.1,e.2,e'.2,g.1,g.2,b,b']
end LatticeKernelEndpointGradient

end

section
namespace LatticeLiftContinuity
open Real LatticeWordSlacks LatticeDualKernel LatticeKernelEndpointGradient LatticeSkeletonWallError
open LatticeRectangleIntegral
open scoped Topology
def lift (h : ℕ) : Point := ((h:ℤ),(h:ℤ))

theorem modulus {k n : ℕ} (kp : 0 < k) (x y : Point) (h : ℕ) {s : ℝ}
    (sp : 0 ≤ s) (small : s ≤ 4*k) (hx : margin s x) (hy : margin s y) :
    (n:ℝ)*(transition false (x+lift h) (y+lift h) (k+4*n)-transition false x y (k+4*n)) ≤
      2*(h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1))+4*Real.exp (-s^2/(16*k)) := by
  have left := (abs_le.mp (diagonal false (n:=n) kp x (y+lift h) h sp small hx.1 hx.2)).2
  have right := (abs_le.mp (diagonal true (n:=n) kp y x h sp small hy.1 hy.2)).2
  rw [dual,dual] at right
  dsimp only [lift] at *
  linarith only [left,right]

noncomputable def shifted (n h : ℕ) (B : Box) : Box :=
  ⟨B.a+(h:ℝ)/Real.sqrt n,B.b+(h:ℝ)/Real.sqrt n,
    B.c+(h:ℝ)/Real.sqrt n,B.d+(h:ℝ)/Real.sqrt n,by linarith [B.ab],by linarith [B.cd]⟩
theorem shift_kernel (n h : ℕ) (B : Box) (z : Point) :
    z ∈ B.grid n ↔ z+lift h ∈ (shifted n h B).grid n := by
  unfold shifted
  by_cases pos : 0 < n
  · rw [Box.grid,Box.grid,LatticeMidpointSites.mem_iff B.ab.le B.cd.le pos,
      LatticeMidpointSites.mem_iff (by dsimp; linarith [B.ab]) (by dsimp; linarith [B.cd]) pos]
    dsimp [lift]
    push_cast
    simp only [add_div,Set.mem_Ico,add_le_add_iff_right,add_lt_add_iff_right]
    have e : z.2+h-(z.1+h)=z.2-z.1 := by ring
    rw [e]
  · have eq : n=0 := by omega
    subst n
    have empty (C : Box) : C.grid 0=∅ := by
      unfold Box.grid LatticeMidpointSites.sites
      ext z; simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_exists]
      rintro ⟨r,i,j⟩ _
      have im := i.isLt
      simp [LatticeRectangleAxis.count,LatticeRectangleAxis.cut] at im
    simp [empty]
end LatticeLiftContinuity

end

section
namespace LatticeLiftedMesh
open Real LatticeWordSlacks LatticeLiftContinuity LatticeRectangleIntegral LatticeGaussianSkeleton
open LatticeSkeletonWallError LatticeDualKernel

theorem shifted_grid (n h : ℕ) (B : Box) :
    (shifted n h B).grid n = (B.grid n).image (fun z => z+lift h) := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · intro hz
    refine ⟨z-lift h,(shift_kernel n h B _).mpr (by simpa using hz),sub_add_cancel ..⟩
  · rintro ⟨w,hw,rfl⟩; exact (shift_kernel n h B w).mp hw

theorem translate (n h : ℕ) (bs : List Box) (x y : Point) :
    kernel n (bs.map (shifted n h)) (x+lift h) (y+lift h) = kernel n bs x y := by
  induction bs generalizing x with
  | nil => simp [kernel,show y+lift h-(x+lift h)=y-x by abel]
  | cons B bs ih =>
    simp only [List.map_cons,kernel,shifted_grid,Finset.sum_image (fun _ _ _ _ e => add_right_cancel e)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [ih,show z+lift h-(x+lift h)=z-x by abel]

theorem lower_lifted {n : ℕ} (hn : 2 ≤ n) (bs : List Box) (x y : Point) (h : ℕ)
    (small : (h:ℝ) ≤ 4*n) (hx : margin 0 x) (hy : margin 0 y)
    (good : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin 0 z) :
    (n:ℝ)*kernel n bs x y-((bs.length:ℝ)+1)*(4*Real.exp (-(h:ℝ)^2/(64*n))) ≤
      (n:ℝ)*transition false (x+lift h) (y+lift h) ((bs.length+1)*(4*n)) := by
  have lift_margin (z : Point) (hz : margin 0 z) : margin h (z+lift h) := by
    obtain ⟨a,b⟩ := hz; simp only [margin,lift,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_natCast]; constructor <;> linarith
  have inside : ∀ B ∈ bs.map (shifted n h),∀ z ∈ B.grid n, margin h z := by
    intro B hb z hz
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hb
    rw [shifted_grid] at hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact lift_margin w (good C hC w hw)
  simpa only [List.length_map,translate] using LatticeMeshLower.lower hn (Nat.cast_nonneg h) small
    (bs.map (shifted n h)) (x+lift h) (y+lift h) (lift_margin _ hx) (lift_margin _ hy) inside

theorem lower {n m k : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hk : 0 < k) (bs : List Box) (x y : Point)
    (h : ℕ) (small : (h:ℝ) ≤ 4*n) {s : ℝ} (sp : 0 ≤ s) (sk : s ≤ 4*k) (hx : margin s x) (hy : margin s y)
    (good : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin 0 z) (time : k+4*m=(bs.length+1)*(4*n)) :
    (n:ℝ)*(kernel n bs x y-transition false x y ((bs.length+1)*(4*n))) ≤
      ((bs.length:ℝ)+1)*(4*Real.exp (-(h:ℝ)^2/(64*n)))+
      (n:ℝ)/m*(2*(h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1))+4*Real.exp (-s^2/(16*k))) := by
  have lo := lower_lifted hn bs x y h small ⟨sp.trans hx.1,sp.trans hx.2⟩ ⟨sp.trans hy.1,sp.trans hy.2⟩ good
  have gr := modulus (n:=m) hk x y h sp sk hx hy
  rw [time] at gr
  have ratio : 0 ≤ (n:ℝ)/m := by positivity
  have scaled := mul_le_mul_of_nonneg_left gr ratio
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at scaled
  linarith only [lo,scaled]
end LatticeLiftedMesh

end

section
namespace LatticeMeshScales
open Real Filter
open scoped Topology

noncomputable def error (p d : ℝ) := 4*p^16*Real.exp (-p^4/64) + 4*Real.sqrt 6/p +
  8*Real.exp (-(d^2*p^2)/64) + 4*Real.exp (-p^2/256)

theorem error_vanishes {d : ℝ} (hd : 0 < d) :
    Tendsto (fun p : ℕ => error p d) atTop (𝓝 0) := by
  have grows (k : ℕ) (h : k ≠ 0) : Tendsto (fun p : ℕ => (p:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop h).comp tendsto_natCast_atTop_atTop
  have four : Tendsto (fun p : ℕ => (p:ℝ)^4/64) atTop atTop := (grows 4 (by decide)).atTop_div_const (by norm_num)
  have term := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp four
  have first : Tendsto (fun p : ℕ => 4*(p:ℝ)^16*Real.exp (-(p:ℝ)^4/64)) atTop (𝓝 0) := by
    have h := term.const_mul (4*64^4:ℝ)
    simpa only [mul_zero] using h.congr (fun p => by dsimp; rw [neg_div]; ring)
  have second : Tendsto (fun p : ℕ => 4*Real.sqrt 6/(p:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have z := Real.tendsto_exp_neg_atTop_nhds_zero.comp (((grows 2 (by decide)).const_mul_atTop (show 0 < d^2 by positivity)).atTop_div_const (show (0:ℝ) < 64 by norm_num))
  have w := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((grows 2 (by decide)).atTop_div_const (show (0:ℝ) < 256 by norm_num))
  simpa [error,Function.comp_def,neg_div] using ((first.add second).add (z.const_mul 8)).add (w.const_mul 4)

theorem gradient {p n : ℝ} (hp : 0 < p) (np : 0 < n) {h : ℝ} (hn : h ≤ 2*p^2*Real.sqrt n) (h0 : 0 ≤ h) :
    h*(Real.sqrt (6*(4*p^6*n+1))/(4*p^6*n+1)) ≤ Real.sqrt 6/p := by
  let k := 4*p^6*n+1
  have kp : 0 < k := by dsimp [k]; positivity
  have sq : (2*p^3*Real.sqrt n)^2=4*p^6*n := by rw [mul_pow,Real.sq_sqrt np.le]; ring
  have sr : 2*p^3*Real.sqrt n ≤ Real.sqrt k := (Real.le_sqrt (by positivity) kp.le).mpr (by dsimp [k]; linarith only [sq])
  have rt : 0 < Real.sqrt k := Real.sqrt_pos.mpr kp
  change h*(Real.sqrt (6*k)/k) ≤ _
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
  have id : h*(Real.sqrt 6*Real.sqrt k/k)=h*Real.sqrt 6/Real.sqrt k := by
    field_simp; rw [Real.sq_sqrt kp.le]
  rw [id]
  apply (div_le_div_iff₀ rt hp).2
  have le : h*p ≤ Real.sqrt k := (mul_le_mul_of_nonneg_right hn hp.le).trans (by rw [show 2*p^2*Real.sqrt n*p=2*p^3*Real.sqrt n by ring]; exact sr)
  nlinarith only [mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg 6)]

noncomputable def squares (p : ℕ) (hp : 0 < p) :=
  List.replicate (p^8-1) (LatticeMeshUpper.box ((p:ℝ)^5) (by positivity))
theorem segments {p : ℕ} (hp : 0 < p) :
    (squares p hp).length+1=p^8 := by
  simp only [squares,List.length_replicate]
  have h : 0 < p^8 := by positivity
  omega

theorem good {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∀ B ∈ squares p hp, ∀ z ∈ B.grid n, LatticeSkeletonWallError.margin 0 z := by
  intro B hb z hz
  have eq := (List.mem_replicate.mp hb).2
  subst B
  have pos : (0:ℝ) ≤ (p:ℝ)^5 := by positivity
  have mem := (LatticeMidpointSites.mem_iff pos pos hn z).mp hz
  have rp : 0 < Real.sqrt n := by positivity
  constructor
  · simpa using (le_div_iff₀ rp).mp mem.1.1.1
  · simpa using (le_div_iff₀ rp).mp mem.1.2.1

theorem eventual_room (p d : ℝ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, (⌈p^2*Real.sqrt n⌉₊:ℝ) ≤ 4*n ∧ d*p^4*Real.sqrt n ≤ 4*(4*p^6*n) := by
  have grows := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop (p^2+1),grows.eventually_ge_atTop (d*p^4/(16*p^6)),eventually_ge_atTop 1] with n huge h hn
  have sr : 1 ≤ Real.sqrt n := by exact (Real.one_le_sqrt).2 (by exact_mod_cast hn)
  have a := Nat.ceil_lt_add_one (show 0 ≤ p^2*Real.sqrt n by positivity)
  have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
  dsimp only [Function.comp_apply] at huge h
  have dh := (div_le_iff₀ (by positivity : (0:ℝ)<16*p^6)).mp h
  constructor
  · nlinarith only [a,sq,sr,mul_le_mul_of_nonneg_right huge (Real.sqrt_nonneg n)]
  · have e : Real.sqrt n*(16*p^6)*Real.sqrt n=16*p^6*n := by rw [show Real.sqrt n*(16*p^6)*Real.sqrt n=16*p^6*(Real.sqrt n)^2 by ring,sq]
    linarith only [mul_le_mul_of_nonneg_right dh (Real.sqrt_nonneg n),e]
end LatticeMeshScales

end

section
namespace LatticeMeshComparison
open Real Filter LatticeMeshScales LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel
open LatticeSkeletonWallError LatticeWordSlacks
open scoped Topology

theorem lower_side {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) {d : ℝ} (dp : 0 < d) (x y : Point)
    (start : margin (d*(p:ℝ)^4*Real.sqrt n) x) (stop : margin (d*(p:ℝ)^4*Real.sqrt n) y)
    (space : (⌈(p:ℝ)^2*Real.sqrt n⌉₊:ℝ) ≤ 4*n)
    (width : d*(p:ℝ)^4*Real.sqrt n ≤ 4*(4*(p:ℝ)^6*n)) :
    ((p:ℝ)^8*n)*(kernel n (squares p (by omega)) x y - transition false x y (4*(p^8*n))) ≤
      4*(p:ℝ)^16*Real.exp (-(p:ℝ)^4/64)+4*Real.sqrt 6/p+8*Real.exp (-(d^2*(p:ℝ)^2)/64) := by
  let l := p^8
  let j := p^6
  let m := (l-j)*n
  let k := 4*j*n
  let h := ⌈(p:ℝ)^2*Real.sqrt n⌉₊
  let bs := squares p (by omega)
  have jp : 0 < j := by dsimp [j]; positivity
  have le : 2*j ≤ l := by
    dsimp [j,l]; rw [show p^8=p^6*p^2 by ring]; rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have mp : 0 < m := Nat.mul_pos (by omega) (by omega)
  have kp : 0 < k := by dsimp [k]; positivity
  have bits : bs.length+1=l := segments (by omega)
  have eq : k+4*m=(bs.length+1)*(4*n) := by
    rw [bits]; dsimp [k,m]; rw [show 4*j*n+4*((l-j)*n)=(j+(l-j))*(4*n) by ring,show j+(l-j)=l by omega]
  have castk : (k:ℝ)=4*(p:ℝ)^6*n := by dsimp [k,j]; push_cast; rfl
  have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
  have np : 0 < (n:ℝ) := by positivity
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have rpos : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hlow : (p:ℝ)^2*Real.sqrt n ≤ (h:ℝ) := Nat.le_ceil _
  have hhigh : (h:ℝ) ≤ 2*(p:ℝ)^2*Real.sqrt n := by
    have lo : 1 ≤ (p:ℝ)^2*Real.sqrt n := one_le_mul_of_one_le_of_one_le (by nlinarith) rpos
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (p:ℝ)^2*Real.sqrt n by positivity)]
  have c := LatticeLiftedMesh.lower hn mp kp bs x y h space (s:=d*(p:ℝ)^4*Real.sqrt n)
    (by positivity) (by rwa [castk]) start stop (good (by omega) (by omega)) eq
  have t : (bs.length+1)*(4*n)=4*(p^8*n) := by rw [bits]; dsimp [l]; ring
  rw [t,castk] at c
  have cl : (bs.length:ℝ)+1=(p:ℝ)^8 := by exact_mod_cast bits
  rw [cl] at c
  have u : Real.exp (-(h:ℝ)^2/(64*n)) ≤ Real.exp (-(p:ℝ)^4/64) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity)).2
    have v := sq_le_sq' (by linarith [Nat.cast_nonneg h (α:=ℝ),show 0 ≤ (p:ℝ)^2*Real.sqrt n by positivity] : -((h:ℝ)) ≤ (p:ℝ)^2*Real.sqrt n) hlow
    rw [mul_pow,sq] at v; nlinarith only [v]
  have e : -(d*(p:ℝ)^4*Real.sqrt n)^2/(16*(4*(p:ℝ)^6*n)) = -(d^2*(p:ℝ)^2)/64 := by
    rw [mul_pow,sq]; field_simp; ring
  rw [e] at c
  have g := gradient (by positivity : 0 < (p:ℝ)) np hhigh (Nat.cast_nonneg h)
  have frac : (p:ℝ)^8*((n:ℝ)/m) ≤ 2 := by
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    have z : p^8*n ≤ 2*m := by
      change l*n ≤ 2*((l-j)*n)
      rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by omega)
    exact_mod_cast z
  let E := Real.exp (-(d^2*(p:ℝ)^2)/64)
  have cost : 2*(h:ℝ)*(Real.sqrt (6*(4*(p:ℝ)^6*n+1))/(4*(p:ℝ)^6*n+1))+4*E ≤
      2*Real.sqrt 6/p+4*E := by simp only [div_eq_mul_inv] at g ⊢; linarith only [g]
  have v := mul_le_mul frac cost (by dsimp [E]; positivity) (by norm_num : (0:ℝ) ≤ 2)
  have w := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (p:ℝ)^8)
  dsimp only [E] at v
  have z := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4*(p:ℝ)^16)
  dsimp only [bs] at w
  simp only [div_eq_mul_inv] at v w z ⊢
  linarith only [v,w,z]

end LatticeMeshComparison

end

section
namespace LatticeMeshTruncation
open Real Filter LatticeMeshScales LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel
open LatticeSkeletonWallError LatticeWordSlacks
open scoped Topology
def under (a : ℝ) (x : Point) := (x.1:ℝ) ≤ a ∧ (x.2:ℝ) ≤ a

theorem upper_side {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) (x y : Point) (per : compatible x)
    (start : under ((p:ℝ)^5*Real.sqrt n/4) x) (stop : under ((p:ℝ)^5*Real.sqrt n/4) y) :
    ((p:ℝ)^8*n)*(transition false x y (4*(p^8*n)) - kernel n (squares p (by omega)) x y) ≤
      4*Real.exp (-(p:ℝ)^2/256) := by
  let M := (p:ℝ)^5
  let H := ⌈M*Real.sqrt n⌉-1
  have q : p^8-1+1=p^8 := by simpa [squares] using segments (p:=p) (by omega)
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have rp := Real.sqrt_nonneg (n:ℝ)
  have rt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have mpos : 4 ≤ M := by dsimp [M]; nlinarith only [show (2:ℝ)^5 ≤ (p:ℝ)^5 by gcongr]
  have big : 4 ≤ M*Real.sqrt n := by nlinarith [mul_le_mul_of_nonneg_left rt (by linarith : 0 ≤ M)]
  have top : (H:ℝ) < M*Real.sqrt n := by dsimp [H]; push_cast; linarith [Int.ceil_lt_add_one (M*Real.sqrt n)]
  have low : M*Real.sqrt n-1 ≤ (H:ℝ) := by dsimp [H]; push_cast; linarith [Int.le_ceil (M*Real.sqrt n)]
  have room (z : Point) (ok : under (M*Real.sqrt n/4) z) : margin (M*Real.sqrt n/2) ((H,H)-z) := by
    obtain ⟨a,b⟩ := ok
    simp only [margin,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    constructor <;> linarith
  have width : M*Real.sqrt n/2 ≤ 4*((p^8-1+1)*n:ℕ) := by
    rw [q]; push_cast
    have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
    have sr : Real.sqrt n ≤ (n:ℝ) := by nlinarith only [rt,sq,mul_le_mul_of_nonneg_right rt rp]
    have le : M ≤ (p:ℝ)^8 := by dsimp [M]; exact pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith only [mul_le_mul le sr rp (by positivity : (0:ℝ) ≤ (p:ℝ)^8),show 0 ≤ (p:ℝ)^8*n by positivity]
  have e := LatticeMeshUpper.upper hn (by dsimp [M]; positivity : 0 < M) top (p^8-1) x y per
    (by positivity : 0 ≤ M*Real.sqrt n/2) width (room _ start) (room _ stop)
  rw [q,show p^8*(4*n)=4*(p^8*n) by ring] at e
  push_cast at e
  have expEq : -(M*Real.sqrt n/2)^2/(64*((p:ℝ)^8*n)) = -(p:ℝ)^2/256 := by
    dsimp [M]; rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp; ring
  rwa [expEq] at e
end LatticeMeshTruncation

end

section
namespace LatticeInteriorSequences
open Real Filter LatticeRectangleIntegral LatticeWordSlacks
open scoped Topology
def dilate (t : ℝ) (X : ℝ × ℝ) := (t*X.1,t*X.2)
def positive (X : ℝ × ℝ) := 0 < X.1 ∧ 0 < X.2

lemma progression {l : ℕ} (hl : 0 < l) (r : ℕ) :
    Tendsto (fun n : ℕ => l*n+r) atTop atTop := by
  apply tendsto_atTop.mpr; intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  have le : n ≤ l*n := by simpa using Nat.mul_le_mul_right n hl
  omega

theorem progression_limit {x : ℕ → Point} {X : ℝ × ℝ} (hx : converges x X) {l : ℕ} (hl : 0 < l) (r : ℕ) :
    converges (fun n => x (l*n+r)) (dilate (Real.sqrt l) X) := by
  have grow := progression hl r
  have tail : Tendsto (fun n : ℕ => (r:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ratios : Tendsto (fun n : ℕ => Real.sqrt (l*n+r:ℕ)/Real.sqrt n) atTop (𝓝 (Real.sqrt l)) := by
    have lim := (tail.const_add (l:ℝ)).sqrt
    rw [add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←Real.sqrt_div (by positivity)]
    push_cast; congr 1; field_simp
  have coord (f : Point → ℤ) (a : ℝ)
      (h : Tendsto (fun n : ℕ => (f (x n):ℝ)/Real.sqrt n) atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => (f (x (l*n+r)):ℝ)/Real.sqrt n) atTop (𝓝 (Real.sqrt l*a)) := by
    apply (ratios.mul (h.comp grow)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p : 0 < l*n+r := by positivity
    dsimp; field_simp
  exact ⟨grow.eventually hx.1,coord Prod.fst _ hx.2.1,coord Prod.snd _ hx.2.2⟩
theorem translated {x : ℕ → Point} {X : ℝ × ℝ} (hx : converges x X) {z : Point} (hz : compatible z) :
    converges (fun n => x n+z) X := by
  have root := LatticeRectangleAxis.root_grows
  have coord (f : ℕ → ℤ) (a : ℝ) (c : ℤ) (h : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => ((f n+c:ℤ):ℝ)/Real.sqrt n) atTop (𝓝 a) := by
    have zero : Tendsto (fun n : ℕ => (c:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root
    simpa only [Int.cast_add,add_div,add_zero] using h.add zero
  exact ⟨hx.1.mono (fun _ h => LatticeSkeletonEvents.compatible_add h hz),coord _ _ _ hx.2.1,coord _ _ _ hx.2.2⟩

theorem eventually_admits {x : ℕ → Point} {X : ℝ × ℝ} (hx : converges x X) (pos : positive X) (w : Word) :
    ∀ᶠ n in atTop, LatticeWordSurvival.admits false (x n) w := by
  have each (k : Fin (w.length+1)) : ∀ᶠ n : ℕ in atTop, good (x n+shift (w.take k.val)) := by
    let z := shift (w.take k.val)
    have coord (f : ℕ → ℤ) {a : ℝ} (c : ℤ) (pa : 0 < a) (h : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 a)) :
        ∀ᶠ n : ℕ in atTop, 0 ≤ f n+c := by
      have zero : Tendsto (fun n : ℕ => (c:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop LatticeRectangleAxis.root_grows
      have lim := h.add zero
      rw [add_zero] at lim
      filter_upwards [lim.eventually_const_lt pa,eventually_ge_atTop 1] with n hn np
      rw [←add_div] at hn
      have g := (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hn
      exact_mod_cast (show (0:ℝ) ≤ f n+c by linarith)
    filter_upwards [coord _ z.1 pos.1 hx.2.1,coord _ z.2 pos.2 hx.2.2] with n a b
    exact ⟨a,b⟩
  filter_upwards [eventually_all.mpr each] with n h
  intro k hk
  exact h ⟨k,by omega⟩
theorem residues {l : ℕ} (hl : 0 < l) (Q : ℕ → Prop) (h : ∀ r : Fin l, ∀ᶠ n : ℕ in atTop, Q (l*n+r)) :
    ∀ᶠ n : ℕ in atTop, Q n := by
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_all.mpr h)
  filter_upwards [eventually_ge_atTop (l*N)] with n hn
  have le : N ≤ n/l := (Nat.le_div_iff_mul_le hl).mpr (by rwa [Nat.mul_comm])
  simpa [Nat.mul_div_cancel_left',Nat.div_add_mod] using bound (n/l) le ⟨n%l,Nat.mod_lt _ hl⟩
end LatticeInteriorSequences

end

section
namespace LatticeInteriorApprox
open Real Filter LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel LatticeSkeletonWallError
open LatticeWordSlacks LatticeInteriorSequences LatticeMeshScales LatticeMeshTruncation
open scoped Topology
noncomputable def approx (p : ℕ) (X Y : ℝ × ℝ) : ℝ :=
  if hp : 0 < p then (p:ℝ)^8*gaussianKernel (squares p hp) (dilate ((p:ℝ)^4) X) (dilate ((p:ℝ)^4) Y) else 0
def near (d : ℝ) (p : ℕ) (X : ℝ × ℝ) := d < X.1 ∧ d < X.2 ∧ X.1 < (p:ℝ)/4 ∧ X.2 < (p:ℝ)/4
theorem bounds {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (dp : 0 < d) {X : ℝ × ℝ} (nearX : near d p X)
    (x : ℕ → Point) (conv : converges x (dilate ((p:ℝ)^4) X)) :
    ∀ᶠ n : ℕ in atTop, margin (d*(p:ℝ)^4*Real.sqrt n) (x n) ∧ under ((p:ℝ)^5*Real.sqrt n/4) (x n) := by
  have coord (f : ℕ → ℤ) (u : ℝ) (lo : d < u) (hi : u < (p:ℝ)/4)
      (c : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 ((p:ℝ)^4*u))) :
      ∀ᶠ n : ℕ in atTop, d*(p:ℝ)^4*Real.sqrt n ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ (p:ℝ)^5*Real.sqrt n/4 := by
    have pos : 0 < (p:ℝ)^4 := by positivity
    have low := c.eventually_const_lt (mul_lt_mul_of_pos_left lo pos)
    have high := c.eventually_lt_const (mul_lt_mul_of_pos_left hi pos)
    filter_upwards [low,high,eventually_ge_atTop 1] with n a b hn
    have rp : 0 < Real.sqrt n := by positivity
    have a' := (lt_div_iff₀ rp).mp a
    have b' := (div_lt_iff₀ rp).mp b
    constructor <;> linarith only [a',b']
  filter_upwards [coord _ _ nearX.1 nearX.2.2.1 conv.2.1,coord _ _ nearX.2.1 nearX.2.2.2 conv.2.2] with n a b
  exact ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩
theorem blocks {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (dp : 0 < d) (X Y : ℝ × ℝ)
    (nx : near d p X) (ny : near d p Y) (x y : ℕ → Point)
    (cx : converges x (dilate ((p:ℝ)^4) X)) (cy : converges y (dilate ((p:ℝ)^4) Y))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |((p:ℝ)^8*n)*transition false (x n) (y n) (4*(p^8*n))-approx p X Y| < error p d+ε := by
  let bs := squares p (by omega)
  have lim := (finite_mesh bs x y _ _ cx cy).const_mul ((p:ℝ)^8)
  have l := Metric.tendsto_nhds.mp lim ε ep
  filter_upwards [l,bounds hp dp nx x cx,bounds hp dp ny y cy,cx.1,eventual_room (p:ℝ) d (by positivity),eventually_ge_atTop 2]
    with n close h1 h2 per room hn
  have lo := LatticeMeshComparison.lower_side hp hn dp (x n) (y n) h1.1 h2.1 room.1 room.2
  have hi := upper_side hp hn (x n) (y n) per h1.2 h2.2
  dsimp only [bs] at close
  rw [Real.dist_eq,abs_lt] at close
  rw [approx,dif_pos (show 0 < p by omega),abs_lt]
  unfold error
  have nonneg : 0 ≤ 4*(p:ℝ)^16*Real.exp (-(p:ℝ)^4/64)+4*Real.sqrt 6/p+8*Real.exp (-(d^2*(p:ℝ)^2)/64) := by positivity
  constructor <;> linarith only [lo,hi,close.1,close.2,nonneg,Real.exp_pos (-(p:ℝ)^2/256)]
end LatticeInteriorApprox

end

section
namespace LatticeInteriorAllTimes
open Filter Real LatticeInteriorApprox LatticeInteriorSequences LatticeRectangleIntegral LatticeMeshScales
open LatticeWordSlacks LatticeWordSurvival LatticeWordExpectation LatticeDualKernel
open scoped Topology Classical

theorem average_bound (k : ℕ) (F : Word → ℝ) {A b : ℝ} (h : ∀ w, w.length=k → |F w-A| ≤ b) :
    |avg k F-A| ≤ b := by
  have lo := mono k (f:=fun _ => A-b) (g:=F) (fun w hw => by linarith only [(abs_le.mp (h w hw)).1])
  have hi := mono k (f:=F) (g:=fun _ => A+b) (fun w hw => by linarith only [(abs_le.mp (h w hw)).2])
  rw [LatticeWallExit.constant] at lo hi
  rw [abs_le]; constructor <;> linarith

theorem all_times {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (dp : 0 < d) (X Y : ℝ × ℝ)
    (nx : near d p X) (ny : near d p Y) (x y : ℕ → Point) (cx : converges x X) (cy : converges y Y)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)*transition false (x n) (y n) (4*n)-approx p X Y| < error p d+ε := by
  let l := p^8
  have lp : 0 < l := by dsimp [l]; positivity
  apply residues lp
  intro r
  let N (n : ℕ) := l*n+r.val
  let a (n : ℕ) := x (N n)
  let b (n : ℕ) := y (N n)
  have factor : Real.sqrt l=(p:ℝ)^4 := by
    dsimp [l]; push_cast; rw [show (p:ℝ)^8=((p:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have ax := progression_limit cx lp r.val
  have by' := progression_limit cy lp r.val
  rw [factor] at ax by'
  have pos : positive (dilate ((p:ℝ)^4) X) :=
    ⟨mul_pos (by positivity) (dp.trans nx.1),mul_pos (by positivity) (dp.trans nx.2.1)⟩
  let k := 4*r.val
  have h (u : Fin k → Fin 3) :
      ∀ᶠ n in atTop, admits false (a n) (List.ofFn u) ∧
      |((p:ℝ)^8*n)*transition false (a n+shift (List.ofFn u)) (b n) (4*(l*n))-approx p X Y| < error p d+ε/2 := by
    have cp := LatticeSkeletonEvents.period (n:=r.val) (List.ofFn u) (by simp [k])
    exact (eventually_admits ax pos (List.ofFn u)).and (blocks hp dp X Y nx ny _ _ (translated ax cp) by' (by linarith))
  have tiny : Tendsto (fun n : ℕ => (r.val:ℝ)/(N n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (progression lp r.val))
  filter_upwards [eventually_all.mpr h,tiny.eventually_lt_const (show 0 < ε/2 by linarith),eventually_ge_atTop 1]
    with n all small hn
  let F (w : Word) := if admits false (a n) w then transition false (walkEnd false (a n) w) (b n) (4*(l*n)) else 0
  have law : transition false (a n) (b n) (4*N n)=avg k F := by
    rw [show 4*N n=k+4*(l*n) by dsimp [N,k]; ring,LatticeKernelEndpointGradient.split]
  have points (w : Word) (hw : w.length=k) : |((p:ℝ)^8*n)*F w-approx p X Y| ≤ error p d+ε/2 := by
    let u (i : Fin k) := w[i.val]'(by omega)
    have eq : List.ofFn u=w := by subst k; apply List.ext_getElem <;> simp [u,hw]
    have data := all u
    rw [eq] at data
    simpa only [F,if_pos data.1,walkEnd,Bool.false_eq_true,if_false] using data.2.le
  have mid := average_bound k _ points
  rw [scale,←law] at mid
  have np : 0 < (N n:ℝ) := by
    have hN : 0 < N n := by dsimp [N]; positivity
    exact_mod_cast hN
  have cap := LatticeKernelEndpointGradient.bounds false (N n) (a n) (b n)
  have extra : (r.val:ℝ)*transition false (a n) (b n) (4*N n) ≤ (r.val:ℝ)/N n := by
    apply (le_div_iff₀ np).mpr
    linarith only [mul_le_mul_of_nonneg_left cap.2 (Nat.cast_nonneg r.val (α:=ℝ))]
  have nn := mul_nonneg (Nat.cast_nonneg r.val (α:=ℝ)) cap.1
  change |(N n:ℝ)*transition false (a n) (b n) (4*N n)-approx p X Y| < _
  have id : (N n:ℝ)=(p:ℝ)^8*n+r.val := by dsimp [N,l]; push_cast; rfl
  rw [id,abs_lt]
  constructor <;> linarith only [(abs_le.mp mid).1,(abs_le.mp mid).2,nn,extra,small,ep]
end LatticeInteriorAllTimes

end

section
namespace LatticeQuadrantLocalLimit
open Real Filter LatticeRectangleIntegral LatticeInteriorSequences LatticeInteriorApprox LatticeMeshScales
open LatticeWordSlacks LatticeDualKernel
open scoped Topology Classical

theorem close (X Y : ℝ × ℝ) (px : positive X) (py : positive Y) (x y : ℕ → Point)
    (cx : converges x X) (cy : converges y Y) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)*transition false (x n) (y n) (4*n)-approx p X Y| < ε := by
  let d := min (min X.1 X.2) (min Y.1 Y.2)/2
  have low : 0 < min (min X.1 X.2) (min Y.1 Y.2) := lt_min (lt_min px.1 px.2) (lt_min py.1 py.2)
  have dp : 0 < d := by dsimp [d]; positivity
  have bd : d < min (min X.1 X.2) (min Y.1 Y.2) := by dsimp [d]; linarith
  obtain ⟨⟨dx,dx'⟩,dy,dy'⟩ := (lt_min_iff.mp bd).imp lt_min_iff.mp lt_min_iff.mp
  have high (a : ℝ) : ∀ᶠ p : ℕ in atTop, a < (p:ℝ)/4 :=
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4)).eventually_gt_atTop a
  filter_upwards [(error_vanishes dp).eventually_lt_const (show 0 < ε/2 by linarith),
    eventually_ge_atTop 2,high X.1,high X.2,high Y.1,high Y.2] with p tiny hp a b c e
  filter_upwards [LatticeInteriorAllTimes.all_times hp dp X Y ⟨dx,dx',a,b⟩ ⟨dy,dy',c,e⟩ x y cx cy (ε:=ε/2) (by linarith)] with n h
  linarith

noncomputable def sample (X : ℝ × ℝ) (n : ℕ) : Point :=
  (LatticeLatticeSampling.rounded X.1 n,LatticeLatticeSampling.rounded X.2 n)
lemma sample_converges (X : ℝ × ℝ) : converges (sample X) X := by
  exact ⟨Eventually.of_forall (fun n => dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)),
    LatticeLatticeSampling.rounded_limit _,LatticeLatticeSampling.rounded_limit _⟩

theorem approximants (X Y : ℝ × ℝ) (px : positive X) (py : positive Y) :
    ∃ K : ℝ, Tendsto (fun p : ℕ => approx p X Y) atTop (𝓝 K) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨N,hN⟩ := eventually_atTop.mp (close X Y px py _ _ (sample_converges X) (sample_converges Y)
    (ε:=ε/2) (by linarith))
  refine ⟨N,?_⟩
  intro p hp q hq
  obtain ⟨n,a,b⟩ := ((hN p hp).and (hN q hq)).exists
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [(abs_lt.mp a).1,(abs_lt.mp a).2,(abs_lt.mp b).1,(abs_lt.mp b).2]

noncomputable def density (X Y : ℝ × ℝ) : ℝ :=
  if h : positive X ∧ positive Y then (approximants X Y h.1 h.2).choose else 0

theorem two_wall (X Y : ℝ × ℝ) (px : positive X) (py : positive Y) (x y : ℕ → Point)
    (cx : converges x X) (cy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (density X Y)) := by
  have lim : Tendsto (fun p : ℕ => approx p X Y) atTop (𝓝 (density X Y)) := by
    unfold density; rw [dif_pos ⟨px,py⟩]; exact (approximants X Y px py).choose_spec
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have half : 0 < ε/2 := by linarith
  obtain ⟨p,h,far⟩ := ((close X Y px py x y cx cy half).and (Metric.tendsto_nhds.mp lim _ half)).exists
  filter_upwards [h] with n hn
  rw [Real.dist_eq,abs_lt] at far ⊢
  constructor <;> linarith only [far.1,far.2,(abs_lt.mp hn).1,(abs_lt.mp hn).2]
end LatticeQuadrantLocalLimit

end

section
namespace LatticeQuadrantCompatible
open Real Filter LatticeWordSlacks LatticeDualKernel LatticeRectangleIntegral LatticeInteriorSequences
open scoped Topology

def scales (x : ℕ → Point) (X : ℝ × ℝ) :=
  Tendsto (fun n : ℕ => ((x n).1:ℝ)/Real.sqrt n) atTop (𝓝 X.1) ∧
    Tendsto (fun n : ℕ => ((x n).2:ℝ)/Real.sqrt n) atTop (𝓝 X.2)

theorem compare (t : ℕ) (x y v : Point) (hv : good v) :
    transition false x y t ≤ transition false (x+v) (y+v) t := by
  classical
  rw [forward,forward,show y+v-(x+v)=y-x by abel]
  apply LatticeWordExpectation.mono
  intro w _
  have ok (g : legal x w) : legal (x+v) w := by
    intro i hi
    obtain ⟨a,b⟩ := g i hi
    obtain ⟨va,vb⟩ := hv
    dsimp [good] at *; exact ⟨by omega,by omega⟩
  unfold LatticeBridgeSplit.kept
  split_ifs <;> norm_num <;> tauto

def adjust (x : Point) : Point := (0,(x.1-x.2)%4)
lemma adjusted (x : Point) : compatible (x+adjust x) := by dsimp [compatible,adjust]; omega
lemma second_ok {x y : Point} (per : compatible (y-x)) : compatible (y+adjust x) := by
  dsimp [compatible,adjust] at *; omega
lemma small (x : ℕ → Point) (z : ℕ → Point) (Z : ℝ × ℝ) (hz : scales z Z) :
    scales (fun n => z n+adjust (x n)) Z := by
  have tiny : Tendsto (fun n : ℕ => (((adjust (x n)).2:ℝ)/Real.sqrt n)) atTop (𝓝 0) := by
    have const : Tendsto (fun n : ℕ => 4/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop LatticeRectangleAxis.root_grows
    apply squeeze_zero (fun n : ℕ => div_nonneg (by exact_mod_cast (show 0 ≤ (adjust (x n)).2 by dsimp [adjust]; omega)) (Real.sqrt_nonneg n))
      (fun n : ℕ => div_le_div_of_nonneg_right (by exact_mod_cast (show (adjust (x n)).2 ≤ 4 by dsimp [adjust]; omega)) (Real.sqrt_nonneg n)) const
  constructor
  · simpa [adjust] using hz.1
  · simpa only [Prod.snd_add,Int.cast_add,add_div,add_zero] using hz.2.add tiny

theorem local_limit {X Y : ℝ × ℝ} (px : positive X) (py : positive Y)
    (x y : ℕ → Point) (cx : scales x X) (cy : scales y Y)
    (per : ∀ᶠ n in atTop, compatible (y n-x n)) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (LatticeQuadrantLocalLimit.density X Y)) := by
  let u (n : ℕ) := x n+adjust (x n)
  let v (n : ℕ) := y n+adjust (x n)
  have ux : converges u X := ⟨Eventually.of_forall (fun n => adjusted (x n)),small x x X cx⟩
  have vy : converges v Y := ⟨per.mono (fun n hn => second_ok hn),small x y Y cy⟩
  let c : Point := (-4,-4)
  have cp : compatible c := by dsimp [compatible,c]; norm_num
  have upper := LatticeQuadrantLocalLimit.two_wall X Y px py u v ux vy
  have lower := LatticeQuadrantLocalLimit.two_wall X Y px py _ _ (translated ux cp) (translated vy cp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro n
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    let b := -(adjust (x n)+c)
    have bp : good b := by dsimp [b,adjust,c,good]; constructor <;> omega
    have e := compare (4*n) (u n+c) (v n+c) b bp
    have Xeq : u n+c+b=x n := by dsimp [u,b]; abel
    have Yeq : v n+c+b=y n := by dsimp [v,b]; abel
    rwa [Xeq,Yeq] at e
  · intro n
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    apply compare
    dsimp [adjust,good]; exact ⟨le_rfl,by omega⟩
end LatticeQuadrantCompatible

end

end

section
namespace LatticeBothMovingProfiles
open Filter Real LatticeHarmonicProfile LatticeWalkGreen LatticeCanonicalHarmonics
open scoped Topology
noncomputable def height (r : Bool) (j : ℕ) : ℝ := if r then LatticeDualCoordinates.ordinate j else (j:ℝ)+1
noncomputable def coord (r : Bool) (q : Site) := point ((q.1:ℝ)+1) (height r q.2)
lemma height_bounds (r : Bool) (j : ℕ) : j+1 ≤ height r j ∧ height r j ≤ j+2 := by
  cases r
  · simp [height]
  · exact ⟨LatticeDualCoordinates.ordinate_pos j,LatticeDualGeometry.ordinate_upper j⟩
lemma repr (r : Bool) (q : Site) : mainTerm r q=profile (coord r q) := by cases r <;> rfl

theorem along {r : Bool} {H : LatticeWalkGreen.Field} (hm : normalized r H)
    (q : ℕ → Site) (S : ℕ → ℝ) (grow : Tendsto S atTop atTop) {X Y : ℝ}
    (hx : Tendsto (fun n => ((q n).1:ℝ)/S n) atTop (𝓝 X))
    (hy : Tendsto (fun n => ((q n).2:ℝ)/S n) atTop (𝓝 Y)) :
    Tendsto (fun n => H (q n)/(S n)^order) atTop (𝓝 (profile (point X Y))) := by
  obtain ⟨D,dp,bd⟩ := hm.2
  let a (n : ℕ) := ((q n).1:ℝ)+1
  let b (n : ℕ) := height r (q n).2
  have pos := grow.eventually_gt_atTop 0
  have one : Tendsto (fun n => 1/S n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have ax : Tendsto (fun n => a n/S n) atTop (𝓝 X) := by simpa [a,add_div] using hx.add one
  have low : Tendsto (fun n => (((q n).2:ℝ)+1)/S n) atTop (𝓝 Y) := by simpa only [add_div,add_zero] using hy.add one
  have hi : Tendsto (fun n => (((q n).2:ℝ)+2)/S n) atTop (𝓝 Y) := by
    simpa only [add_div,add_zero] using hy.add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop grow)
  have by' : Tendsto (fun n => b n/S n) atTop (𝓝 Y) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hi <;> filter_upwards [pos] with n p
    · exact div_le_div_of_nonneg_right (height_bounds r _).1 p.le
    · exact div_le_div_of_nonneg_right (height_bounds r _).2 p.le
  have gx : 0 ≤ X := le_of_tendsto_of_tendsto tendsto_const_nhds hx (pos.mono fun n p => by positivity)
  have gy : 0 ≤ Y := le_of_tendsto_of_tendsto tendsto_const_nhds hy (pos.mono fun n p => by positivity)
  have cont : Continuous (fun P : ℝ × ℝ => point P.1 P.2) := by
    have cf : Continuous (fun P : ℝ × ℝ => (((P.1+P.2)/2:ℝ):ℂ)+((Real.sqrt 2*P.1/2:ℝ):ℂ)*Complex.I) := by fun_prop
    exact cf.congr (fun P => by apply Complex.ext <;> simp [point])
  have coords := cont.continuousAt.tendsto.comp (ax.prodMk_nhds by')
  have pw := Complex.continuousAt_cpow_const_of_re_pos (z:=point X Y) (w:=(order:ℂ))
    (Or.inl (show 0 ≤ (X+Y)/2 by positivity)) (by simpa using order_pos)
  have appr : Tendsto (fun n => mainTerm r (q n)/(S n)^order) atTop (𝓝 (profile (point X Y))) := by
    apply (Complex.continuous_im.continuousAt.tendsto.comp (pw.tendsto.comp coords)).congr'
    filter_upwards [pos] with n p
    have eq : coord r (q n)=(S n:ℂ)*point (a n/S n) (b n/S n) := by
      apply Complex.ext <;> simp [coord,point,a,b,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring
    change profile (point (a n/S n) (b n/S n))=mainTerm r (q n)/(S n)^order
    rw [repr,eq,homogeneity _ p]; field_simp [(Real.rpow_pos_of_pos p order).ne']
  let size := LatticeWallGrowth.size
  have sz : Tendsto (fun n => size (q n)/S n) atTop (𝓝 (X+Y)) := by
    simpa only [size,LatticeWallGrowth.size,add_div,add_zero] using (hx.add hy).add ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop grow)
  have dec := (tendsto_rpow_neg_atTop (show 0 < order-3 by linarith [order_bounds.1])).comp grow
  have z := ((sz.pow 3).const_mul (12*D)).mul dec
  simp only [mul_zero] at z
  have small : Tendsto (fun n => |(H (q n)-mainTerm r (q n))/(S n)^order|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ z
    filter_upwards [pos] with n p
    have h := (bd (q n)).trans (mul_le_mul_of_nonneg_left (cubic_bound r (q n).1 (q n).2) dp)
    change _ ≤ D*(12*(size (q n))^3) at h
    rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos p _)]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos p _)).2
    apply h.trans_eq
    change _=12*D*(size (q n)/S n)^3*((S n)^(-(order-3)))*(S n)^order
    rw [mul_assoc _ ((S n)^(-(order-3))) _,←Real.rpow_add p,show -(order-3)+order=3 by ring,Real.rpow_ofNat]
    field_simp
  have err : Tendsto (fun n => (H (q n)-mainTerm r (q n))/(S n)^order) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq,sub_zero] using small)
  simpa only [sub_div,sub_add_cancel,zero_add] using err.add appr
end LatticeBothMovingProfiles

end

section
namespace LatticeWordKernel
open LatticeWordSlacks (Word Point)
open LatticeWordExpectation LatticeWordSurvival LatticeDualKernel

theorem admits_append (r : Bool) (x : Point) (u v : Word) :
    admits r x (u++v) ↔ admits r x u ∧ admits r (walkEnd r x u) v := by
  induction u generalizing x with
  | nil =>
    have nil : LatticeWordSlacks.shift []=0 := by decide
    have eq : walkEnd r x []=x := by simp [walkEnd,nil]
    have h (a : Word) : admits r x a → admits r x [] := by
      intro e k hk
      have p := e 0 (by omega)
      simpa [eq] using p
    simp only [List.nil_append,eq]
    exact ⟨fun a => ⟨h v a,a⟩,And.right⟩
  | cons i u ih =>
    have e : walkEnd r x (i::u)=walkEnd r (walkEnd r x [i]) u := walk_append r x [i] u
    simp only [List.cons_append,cons,ih,e,and_assoc]

noncomputable def evolve (r : Bool) (n : ℕ) (f : Point → ℝ) (x : Point) : ℝ := by
  classical exact avg n (fun w => if admits r x w then f (walkEnd r x w) else 0)

theorem add (r : Bool) (n m : ℕ) (f : Point → ℝ) (x : Point) :
    evolve r (n+m) f x=evolve r n (evolve r m f) x := by
  classical
  unfold evolve
  rw [append]
  congr 1; funext u
  by_cases p : admits r x u
  · simp [admits_append,walk_append,p]
  · simp [admits_append,p,LatticeWallExit.constant]

end LatticeWordKernel

namespace LatticeReturnJoin
open LatticeWordSlacks (Word Point shift)
open LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeWordKernel

noncomputable def delta (y z : Point) : ℝ := if z=y then 1 else 0

theorem atom (r : Bool) (x y : Point) (n : ℕ) : evolve r n (delta y) x=transition r x y n := by
  classical
  unfold evolve transition delta
  congr 1; funext w; split_ifs <;> aesop

theorem switch (x y : Point) (n m : ℕ) :
    evolve false n (fun z => transition false z y m) x =
    evolve true m (fun z => transition false x z n) y := by
  classical
  calc
    _ = evolve false (n+m) (delta y) x := by
      rw [add]
      have e : evolve false m (delta y)=fun z => transition false z y m := by funext z; rw [atom]
      rw [e]
    _ = transition true y x (m+n) := by rw [atom,dual,Nat.add_comm]
    _ = evolve true m (fun z => transition false x z n) y := by
      rw [←atom,add]; congr 1; funext z; rw [atom,dual]

end LatticeReturnJoin

namespace LatticeEntranceTransfer
open LatticeWordSlacks (Word Point shift length_counts)
open LatticeWordExpectation LatticeWordSurvival LatticeWordKernel LatticeTiltBarrier LatticeStripStop

theorem power_eq (r : Bool) (n : ℕ) (x : Point) (f : Point → ℝ) (off : ∀ y, ¬good y → f y=0) :
    power good r f n x=evolve r n f x := by
  classical
  induction n generalizing x with
  | zero =>
    have nil : shift []=0 := by decide
    have p : admits r x [] ↔ good x := by simp [admits,walkEnd,nil]
    by_cases g : good x <;> simp [power,evolve,avg,p,g,walkEnd,nil,off x]
  | succ n ih =>
    have eq (i : Fin 3) (w : Word) : walkEnd r x (i::w)=walkEnd r (walkEnd r x [i]) w := walk_append r x [i] w
    rw [power]
    by_cases g : good x
    · have fold (i : Fin 3) (w : Word) : (if admits r x (i::w) then f (walkEnd r x (i::w)) else 0)=
          (if admits r (walkEnd r x [i]) w then f (walkEnd r (walkEnd r x [i]) w) else 0) := by
        rw [eq,cons]; simp only [g,true_and]
      simp only [if_pos g,evolve,avg,fold]
      have step (i : Fin 3) : avg n (fun w => if admits r (walkEnd r x [i]) w then f (walkEnd r (walkEnd r x [i]) w) else 0)=
          power good r f n (walkEnd r x [i]) := (ih _).symm
      simp_rw [step]
      rcases x with ⟨a,b⟩; cases r <;> simp [walkEnd,sign,free,shift,Prod.mk_add_mk,Prod.mk_sub_mk,sub_eq_add_neg] <;> ring_nf
    · simp [g,evolve,avg,cons,LatticeWallExit.constant]

theorem residue (r : Bool) (n : ℕ) (w : Word) (hw : w.length=4*n) :
    4 ∣ (walkEnd r 0 w).2-(walkEnd r 0 w).1 := by
  have len := length_counts w
  cases r
  · refine ⟨(w.count 1:ℤ)-n,?_⟩
    simp [walkEnd,shift]; omega
  · refine ⟨(n:ℤ)-w.count 1,?_⟩
    simp [walkEnd,shift]; omega

end LatticeEntranceTransfer

namespace LatticeFiniteReturn
open LatticeDualKernel LatticeExcursionSplit LatticeWordSurvival LatticeWordExpectation
open OMA.S_oeis_a361190

theorem registered (n : ℕ) : transition false 0 0 (4*n) = (a n:ℝ)/64^n := by
  rw [forward,←mass]
  congr 1

end LatticeFiniteReturn

end

section
namespace LatticeCriticalKernel
open Real LatticeWordKernel LatticeDualKernel LatticeWordExpectation LatticeWordSurvival
open LatticeWordSlacks (Point)
open LatticeStripStop LatticeTiltBarrier LatticeHarmonicLift LatticeHarmonicProfile
open LatticeSurvivalContraction (expo)
open LatticeCanonicalHarmonics (normalized)
open scoped Classical
lemma join (x y : Point) (h b : ℕ) :
    transition false x y (h+(b+h))=evolve false h (fun u => evolve true h (fun v => transition false u v b) y) x := by
  rw [←LatticeReturnJoin.atom,add]
  congr 1; funext u
  rw [add]
  have e : evolve false h (LatticeReturnJoin.delta y)=fun z => transition false z y h := by funext z; rw [LatticeReturnJoin.atom]
  rw [e,LatticeReturnJoin.switch]
lemma cap (r : Bool) (x : Point) (h : ℕ) {f : Point → ℝ} {C : ℝ} (bd : ∀ y,f y ≤ C) :
    evolve r h f x ≤ C*live good r h x := by
  classical
  unfold evolve
  rw [←sum_live,←scale]; apply mono
  intro w _; by_cases e : admits r x w <;> simp [e,bd]
lemma sandwich {n : ℕ} (hn : 2 ≤ n) (x y : Point) :
    (n:ℝ)*transition false x y (4*n) ≤ 3*live good false (2*(n-n/2)) x*live good true (2*(n-n/2)) y := by
  let m := n/2
  let h := 2*(n-m)
  have mp : 0 < m := by dsimp [m]; omega
  have np : 0 < (m:ℝ) := by exact_mod_cast mp
  have nm : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast (show n ≤ 3*m by dsimp [m]; omega)
  have bound (u v : Point) : transition false u v (4*m) ≤ 1/(m:ℝ) :=
    (le_div_iff₀ np).2 (by simpa only [mul_comm _ (m:ℝ)] using (LatticeKernelEndpointGradient.bounds false m u v).2)
  have back (u : Point) := cap true y h (bound u)
  have front := cap false x h back
  have eq : 4*n=h+(4*m+h) := by dsimp [h,m]; omega
  rw [eq,join]
  apply (mul_le_mul_of_nonneg_left front (Nat.cast_nonneg n)).trans
  have ratio : (n:ℝ)*(1/(m:ℝ)) ≤ 3 := by rw [←mul_div_assoc,mul_one]; exact (div_le_iff₀ np).mpr nm
  have a := mul_le_mul_of_nonneg_right ratio (mul_nonneg (bounds good false h x).1 (bounds good true h y).1)
  dsimp only [h,m] at *; linarith only [a]

theorem uniform {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (fnorm : normalized false F)
    (gp : ∀ x,0 < G x) (gnorm : normalized true G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x y : Point,
      (n:ℝ)^(1+order)*transition false x y (4*n) ≤ C*lift F x*lift G y := by
  obtain ⟨A,ap,af⟩ := LatticeCriticalSurvival.uniform fp fnorm
  obtain ⟨B,bp,bg⟩ := LatticeCriticalSurvival.uniform gp gnorm
  refine ⟨3*A*B,by positivity,?_⟩; intro n hn x y
  let h := 2*(n-n/2)
  have nh : n ≤ h := by dsimp [h]; omega
  have hp : 0 < h := by omega
  have rp : 0 < (n:ℝ) := by positivity
  have cmp := Real.rpow_le_rpow rp.le (by exact_mod_cast nh : (n:ℝ) ≤ h) (show 0 ≤ expo by dsimp [expo]; positivity [order_pos])
  have u := (mul_le_mul_of_nonneg_right cmp (bounds good false h x).1).trans (af h hp x)
  have v := (mul_le_mul_of_nonneg_right cmp (bounds good true h y).1).trans (bg h hp y)
  have p := mul_le_mul u v (mul_nonneg (Real.rpow_nonneg rp.le _) (bounds good true h y).1) (mul_nonneg ap.le (LatticeCriticalSurvival.lift_nn fp _))
  have s := sandwich hn x y
  have e : (n:ℝ)^(1+order)=(n:ℝ)*((n:ℝ)^expo*(n:ℝ)^expo) := by
    rw [Real.rpow_add rp,Real.rpow_one,←Real.rpow_add rp]; dsimp only [expo]; congr 2; ring
  rw [e]
  have sn := mul_le_mul_of_nonneg_left s (mul_nonneg (Real.rpow_nonneg rp.le expo) (Real.rpow_nonneg rp.le expo))
  change (n:ℝ)^expo*(n:ℝ)^expo*_ ≤ _*(3*live good false h x*live good true h y) at sn
  linarith only [sn,p]
end LatticeCriticalKernel

end

section
namespace LatticeInteriorUniform
open Filter Real LatticeWordSlacks LatticeRectangleIntegral LatticeInteriorSequences LatticeQuadrantLocalLimit
open LatticeQuadrantCompatible LatticeDualKernel LatticeLatticeSampling LatticeUniformGaussian
open scoped Topology Classical
lemma scaled_converges {z : ℕ → Point} {Z : ℝ × ℝ} : scales z Z ↔
    Tendsto (fun n => scaled n (z n)) atTop (𝓝 Z) := by
  constructor
  · intro h; exact h.1.prodMk_nhds h.2
  · intro h; exact ⟨continuous_fst.continuousAt.tendsto.comp h,continuous_snd.continuousAt.tendsto.comp h⟩

def hasLimit (X Y : ℝ × ℝ) := ∀ x y : ℕ → Point, scales x X → scales y Y →
  (∀ᶠ n in atTop,compatible (y n-x n)) → Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (density X Y))
theorem along_of_limit {φ : ℕ → ℕ} (mono : StrictMono φ) {X Y : ℝ × ℝ} (law : hasLimit X Y)
    (x y : ℕ → Point) (cx : Tendsto (fun k => scaled (φ k) (x k)) atTop (𝓝 X))
    (cy : Tendsto (fun k => scaled (φ k) (y k)) atTop (𝓝 Y)) (cp : ∀ᶠ k in atTop, compatible (y k-x k)) :
    Tendsto (fun k => (φ k:ℝ)*transition false (x k) (y k) (4*φ k)) atTop (𝓝 (density X Y)) := by
  let P := fill φ (fun k => (x k,y k)) (fun n => (sample X n,sample Y n))
  have cv (pr : Point × Point → Point) (Z : ℝ × ℝ)
      (base : Tendsto (fun n => scaled n (pr (sample X n,sample Y n))) atTop (𝓝 Z))
      (sel : Tendsto (fun k => scaled (φ k) (pr (x k,y k))) atTop (𝓝 Z)) : scales (fun n => pr (P n)) Z := by
    apply scaled_converges.mpr; apply Metric.tendsto_nhds.mpr
    intro e ep
    exact transfer mono _ _ (fun n s => dist (scaled n (pr s)) Z < e)
      (Metric.tendsto_nhds.mp base _ ep) (Metric.tendsto_nhds.mp sel _ ep)
  have per : ∀ᶠ n in atTop, compatible ((P n).2-(P n).1) := by
    apply transfer mono (fun k => (x k,y k)) (fun n => (sample X n,sample Y n))
      (fun _ (p : Point × Point) => compatible (p.2-p.1)) _ cp
    filter_upwards [(sample_converges X).1,(sample_converges Y).1] with n a b
    change 4 ∣ ((sample Y n).2-(sample X n).2)-((sample Y n).1-(sample X n).1)
    rw [show ((sample Y n).2-(sample X n).2)-((sample Y n).1-(sample X n).1) =
      ((sample Y n).2-(sample Y n).1)-((sample X n).2-(sample X n).1) by abel]
    exact dvd_sub b a
  have l := law _ _ (cv Prod.fst X (scaled_converges.mp (sample_converges X).2) cx)
    (cv Prod.snd Y (scaled_converges.mp (sample_converges Y).2) cy) per
  simpa [Function.comp_def,P,on_indices mono] using l.comp mono.tendsto_atTop

theorem along {φ : ℕ → ℕ} (mono : StrictMono φ) {X Y : ℝ × ℝ} (px : positive X) (py : positive Y)
    (x y : ℕ → Point) (cx : Tendsto (fun k => scaled (φ k) (x k)) atTop (𝓝 X))
    (cy : Tendsto (fun k => scaled (φ k) (y k)) atTop (𝓝 Y)) (cp : ∀ᶠ k in atTop, compatible (y k-x k)) :
    Tendsto (fun k => (φ k:ℝ)*transition false (x k) (y k) (4*φ k)) atTop (𝓝 (density X Y)) := along_of_limit mono (local_limit px py) x y cx cy cp

theorem neighborhood_of_limit {X Y : ℝ × ℝ} (law : hasLimit X Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Point, compatible (y-x) →
      dist (scaled n x) X < δ → dist (scaled n y) Y < δ →
        |(n:ℝ)*transition false x y (4*n)-density X Y| < ε := by
  classical
  by_contra hn
  let radius (k : ℕ) := 1/((k:ℝ)+1)
  have rp (k) : 0 < radius k := by dsimp [radius]; positivity
  have rv : Tendsto radius atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (by apply tendsto_atTop.mpr; intro b; filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with n h; linarith)
  have bad (k b : ℕ) : ∃ n : ℕ, b ≤ n ∧ ∃ x y : Point, compatible (y-x) ∧
      dist (scaled n x) X < radius k ∧ dist (scaled n y) Y < radius k ∧
      ε ≤ |(n:ℝ)*transition false x y (4*n)-density X Y| := by
    by_contra! no
    apply hn; refine ⟨radius k,rp k,eventually_atTop.mpr ⟨b,?_⟩⟩
    intro n hb x y cp cx cy; exact no n hb x y cp cx cy
  choose time bound x y per a b fail using bad
  let φ : ℕ → ℕ := Nat.rec (time 0 0) (fun k prev => time (k+1) (prev+1))
  let start (k : ℕ) := match k with | 0 => 0 | j+1 => φ j+1
  have id (k : ℕ) : φ k=time k (start k) := by cases k <;> rfl
  have mono : StrictMono φ := strictMono_nat_of_lt_succ (fun k => bound (k+1) (φ k+1))
  let u (k : ℕ) := x k (start k)
  let v (k : ℕ) := y k (start k)
  have close (z : ℕ → Point) (Z : ℝ × ℝ) (h : ∀ k,dist (scaled (φ k) (z k)) Z < radius k) :
      Tendsto (fun k => scaled (φ k) (z k)) atTop (𝓝 Z) := by
    apply Metric.tendsto_nhds.mpr; intro e pos
    filter_upwards [rv.eventually_lt_const pos] with k hk
    exact (h k).trans hk
  have limit := along_of_limit mono law u v (close u X (fun k => by rw [id]; exact a ..))
    (close v Y (fun k => by rw [id]; exact b ..)) (Eventually.of_forall (fun k => per ..))
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp limit ε ep).exists
  rw [Real.dist_eq,id] at h
  exact (not_lt_of_ge (fail k (start k))) h
theorem neighborhood {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Point, compatible (y-x) →
      dist (scaled n x) X < δ → dist (scaled n y) Y < δ →
        |(n:ℝ)*transition false x y (4*n)-density X Y| < ε := neighborhood_of_limit (local_limit px py) ep
end LatticeInteriorUniform

end

section
namespace LatticeInteriorGlue
open Real Filter Set MeasureTheory LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel
open LatticeInteriorSequences LatticeQuadrantLocalLimit LatticeWordSlacks LatticeUniformGaussian
open scoped Topology
lemma card_limit (B : Box) :
    Tendsto (fun n : ℕ => ((B.grid n).card:ℝ)/n) atTop (𝓝 (B.area/4)) := by
  have h := integrate B (fun _ _ => (1:ℝ)) (fun _ => 1) (by intros; norm_num)
    (fun _ _ _ => tendsto_const_nhds)
  simpa [LatticeUnitGrid.unitSquare,Measure.volume_eq_prod,Real.volume_real_Ico,div_eq_inv_mul] using h

lemma near_points {X Z : ℝ × ℝ} (px : positive X) (pz : positive Z) {k : ℝ} (pk : k < density X Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x z : Point, compatible (z-x) →
      dist (scaled n x) X < δ → dist (scaled n z) Z < δ → k ≤ (n:ℝ)*transition false x z (4*n) := by
  obtain ⟨δ,dp,h⟩ := LatticeInteriorUniform.neighborhood px pz (sub_pos.mpr pk)
  refine ⟨δ,dp,?_⟩
  filter_upwards [h] with n hn
  intro x z per a b
  linarith only [(abs_lt.mp (hn x z per a b)).1]

lemma diff_per {x z : Point} (a : compatible x) (b : compatible z) : compatible (z-x) := by
  dsimp [compatible] at *; omega

lemma midpoint {X Y Z : ℝ × ℝ} (px : positive X) (py : positive Y) (pz : positive Z)
    (left : 0 < density (dilate (Real.sqrt 2) X) Z)
    (right : 0 < density Z (dilate (Real.sqrt 2) Y)) : 0 < density X Y := by
  let S := dilate (Real.sqrt 2) X
  let T := dilate (Real.sqrt 2) Y
  have ps : positive S := ⟨mul_pos (by positivity) px.1,mul_pos (by positivity) px.2⟩
  have pt : positive T := ⟨mul_pos (by positivity) py.1,mul_pos (by positivity) py.2⟩
  let k := min (density S Z) (density Z T)/2
  have kp : 0 < k := half_pos (lt_min left right)
  have kl : k < density S Z := lt_of_lt_of_le (half_lt_self (lt_min left right)) (min_le_left ..)
  have kr : k < density Z T := lt_of_lt_of_le (half_lt_self (lt_min left right)) (min_le_right ..)
  obtain ⟨a,ap,ha⟩ := near_points ps pz kl
  obtain ⟨b,bp,hb⟩ := near_points pz pt kr
  let r := min a b/2
  have rp : 0 < r := half_pos (lt_min ap bp)
  let B : Box := ⟨Z.1-r,Z.1+r,Z.2-r,Z.2+r,by linarith,by linarith⟩
  have grid {n : ℕ} (hn : 0 < n) {z : Point} (hz : z ∈ B.grid n) :
      dist (scaled n z) Z ≤ r ∧ compatible z := by
    obtain ⟨⟨⟨x1,x2⟩,y1,y2⟩,per⟩ := (LatticeMidpointSites.mem_iff B.ab.le B.cd.le hn z).mp hz
    dsimp [B] at x1 x2 y1 y2
    exact ⟨by rw [Prod.dist_eq,max_le_iff]; simp only [Real.dist_eq,scaled,abs_le]; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,per⟩
  let x (n : ℕ) := sample X (2*n)
  let y (n : ℕ) := sample Y (2*n)
  have hx : converges x S := by simpa [x,S] using progression_limit (sample_converges X) (l:=2) (by decide) 0
  have hy : converges y T := by simpa [y,T] using progression_limit (sample_converges Y) (l:=2) (by decide) 0
  have lim := (two_wall X Y px py _ _ (sample_converges X) (sample_converges Y)).comp (progression (l:=2) (by decide) 0)
  have full : Tendsto (fun n : ℕ => (2*(n:ℝ))*transition false (x n) (y n) ((4*n)+(4*n))) atTop (𝓝 (density X Y)) := by
    simpa [Function.comp_def,x,y,show ∀ n : ℕ,4*(2*n)=4*n+4*n by intro n; ring] using lim
  have g := (card_limit B).const_mul (2*k^2)
  have le : 2*k^2*(B.area/4) ≤ density X Y := by
    apply le_of_tendsto_of_tendsto g full
    filter_upwards [ha,hb,Metric.tendsto_nhds.mp (LatticeInteriorUniform.scaled_converges.mp hx.2) a ap,
      Metric.tendsto_nhds.mp (LatticeInteriorUniform.scaled_converges.mp hy.2) b bp,hx.1,hy.1,eventually_ge_atTop 1]
      with n lo hi sx sy perX perY pos
    have leg (z : Point) (mem : z ∈ B.grid n) :
        k^2 ≤ (n:ℝ)^2*(transition false (x n) z (4*n)*transition false z (y n) (4*n)) := by
      obtain ⟨near,p⟩ := grid pos mem
      have a' := lo _ _ (diff_per perX p) sx (near.trans_lt ((half_lt_self (lt_min ap bp)).trans_le (min_le_left ..)))
      have b' := hi _ _ (diff_per p perY) (near.trans_lt ((half_lt_self (lt_min ap bp)).trans_le (min_le_right ..))) sy
      nlinarith only [mul_le_mul a' b' kp.le (kp.trans_le a').le]
    have sum := Finset.sum_le_sum leg
    rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at sum
    have joined := LatticeMeshLower.compose (x n) (y n) (4*n) (4*n) (B.grid n)
    change 2*k^2*(_/(n:ℝ)) ≤ _
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sum,mul_le_mul_of_nonneg_left joined (sq_nonneg (n:ℝ))]
  have area : 0 < B.area := mul_pos (sub_pos.mpr B.ab) (sub_pos.mpr B.cd)
  exact lt_of_lt_of_le (by positivity) le
end LatticeInteriorGlue

end

section
namespace LatticeInteriorPositive
open Real Filter LatticeRectangleIntegral LatticeDualKernel LatticeInteriorSequences
open LatticeQuadrantLocalLimit LatticeWordSlacks
open scoped Topology
private noncomputable def floorDensity := exp (-1)/(π*sqrt 2)
private lemma floor_pos : 0 < floorDensity := by unfold floorDensity; positivity
private lemma gaussian_lower {i j : ℝ} (u : |i| < 1) (v : |j| < 1) :
    floorDensity ≤ LatticeFreeLocalLimit.density i j := by
  unfold floorDensity LatticeFreeLocalLimit.density
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have a := (abs_lt.mp u)
  have b := (abs_lt.mp v)
  nlinarith only [sq_nonneg (i-j),mul_nonneg (sub_nonneg.mpr a.2.le) (show 0 ≤ 1+i by linarith only [a.1]),
    mul_nonneg (sub_nonneg.mpr b.2.le) (show 0 ≤ 1+j by linarith only [b.1])]

private theorem foothold {A : ℝ} (ap : 0 < A) (room : 32 ≤ floorDensity*A^2)
    {X Y : ℝ × ℝ} (a : A < X.1) (b : A < X.2) (c : A < Y.1) (d : A < Y.2)
    (u : |Y.1-X.1| < 1) (v : |Y.2-X.2| < 1) : 0 < density X Y := by
  let x := sample X
  let y := sample Y
  have hx := sample_converges X
  have hy := sample_converges Y
  have lim := two_wall X Y ⟨ap.trans a,ap.trans b⟩ ⟨ap.trans c,ap.trans d⟩ x y hx hy
  have free := LatticeFreeLocalLimit.gaussian (i:=fun n => (y n-x n).1) (j:=fun n => (y n-x n).2)
    ((hy.1.and hx.1).mono fun _ h => LatticeInteriorGlue.diff_per h.2 h.1)
    (by simpa only [Prod.fst_sub,Int.cast_sub,sub_div] using hy.2.1.sub hx.2.1)
    (by simpa only [Prod.snd_sub,Int.cast_sub,sub_div] using hy.2.2.sub hx.2.2)
  have bound : LatticeFreeLocalLimit.density (Y.1-X.1) (Y.2-X.2)-density X Y ≤ 16/A^2 := by
    apply le_of_tendsto_of_tendsto (free.sub lim) tendsto_const_nhds
    filter_upwards [hx.2.1.eventually_const_lt a,hx.2.2.eventually_const_lt b,
      hy.2.1.eventually_const_lt c,hy.2.2.eventually_const_lt d,eventually_ge_atTop 2] with n xa xb ya yb hn
    have r : 0 < sqrt n := by positivity
    simpa only [mul_sub] using LatticeGaussianInterior.error_bound hn ap (x n) (y n)
      ((lt_div_iff₀ r).mp xa).le ((lt_div_iff₀ r).mp xb).le ((lt_div_iff₀ r).mp ya).le ((lt_div_iff₀ r).mp yb).le
  have small : 16/A^2 < floorDensity := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith only [small,gaussian_lower u v,bound]

theorem positive_density {X Y : ℝ × ℝ} (px : LatticeInteriorSequences.positive X) (py : LatticeInteriorSequences.positive Y) :
    0 < density X Y := by
  let A := Real.sqrt (32/floorDensity)
  have cp := floor_pos
  have ap : 0 < A := by dsimp [A]; positivity
  have room : 32 ≤ floorDensity*A^2 := by dsimp [A]; rw [Real.sq_sqrt (by positivity)]; field_simp <;> norm_num
  let t := Real.sqrt 2
  have tp : 0 < t := by dsimp [t]; positivity
  have tsq : t^2=2 := Real.sq_sqrt (by norm_num)
  have gt : 1 < t := by nlinarith only [tsq,tp]
  have chain (k : ℕ) (P Q : ℝ × ℝ) (a : A < t^k*P.1) (b : A < t^k*P.2)
      (c : A < t^k*Q.1) (d : A < t^k*Q.2) (u : |Q.1-P.1| < t^k) (v : |Q.2-P.2| < t^k) : 0 < density P Q := by
    induction k generalizing P Q with
    | zero =>
      simp only [pow_zero,one_mul] at *
      exact foothold ap room a b c d u v
    | succ k ih =>
      rw [pow_succ] at a b c d u v
      let Z : ℝ × ℝ := (t*(P.1+Q.1)/2,t*(P.2+Q.2)/2)
      have pwr : 0 < t^k*t := by positivity
      have pos (w : ℝ) (h : A < t^k*t*w) : 0 < w := pos_of_mul_pos_right (ap.trans h) pwr.le
      have p1 := pos _ a; have p2 := pos _ b; have q1 := pos _ c; have q2 := pos _ d
      have dz (i j : ℝ) (h : |j-i| < t^k*t) :
          |t*(i+j)/2-t*i| < t^k ∧ |t*j-t*(i+j)/2| < t^k := by
        have g := mul_lt_mul_of_pos_left h (half_pos tp)
        have e : t/2*(t^k*t)=t^k := by calc
          _ = t^k*(t^2/2) := by ring
          _ = _ := by rw [tsq]; ring
        rw [e] at g
        have r : |t/2*(j-i)| < t^k := by rwa [abs_mul,abs_of_pos (half_pos tp)]
        constructor <;> convert r using 2 <;> ring
      have xmid : A < t^k*Z.1 := by dsimp [Z]; linarith only [a,c]
      have ymid : A < t^k*Z.2 := by dsimp [Z]; linarith only [b,d]
      apply LatticeInteriorGlue.midpoint (Z:=Z) ⟨p1,p2⟩ ⟨q1,q2⟩ ⟨by dsimp [Z]; positivity,by dsimp [Z]; positivity⟩
      · apply ih (dilate t P) Z (by dsimp [dilate]; linarith only [a]) (by dsimp [dilate]; linarith only [b]) xmid ymid (dz _ _ u).1 (dz _ _ v).1
      · apply ih Z (dilate t Q) xmid ymid (by dsimp [dilate]; linarith only [c]) (by dsimp [dilate]; linarith only [d]) (dz _ _ u).2 (dz _ _ v).2
  have pow := tendsto_pow_atTop_atTop_of_one_lt gt
  have high (w : ℝ) (wp : 0 < w) : ∀ᶠ k : ℕ in atTop, A < t^k*w := (pow.atTop_mul_const wp).eventually_gt_atTop _
  obtain ⟨k,h⟩ := (high X.1 px.1 |>.and (high X.2 px.2) |>.and (high Y.1 py.1) |>.and (high Y.2 py.2)
    |>.and (pow.eventually_gt_atTop |Y.1-X.1|) |>.and (pow.eventually_gt_atTop |Y.2-X.2|)).exists
  exact chain k X Y h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
end LatticeInteriorPositive

end

section
namespace LatticeQuadrantContinuity
open Real Filter Set LatticeWordSlacks LatticeDualKernel LatticeUniformGaussian LatticeRectangleIntegral
open LatticeQuadrantLocalLimit LatticeInteriorSequences LatticeInteriorUniform
open scoped Topology
abbrev Pair := (ℝ × ℝ) × (ℝ × ℝ)
noncomputable def K (P : Pair) := density P.1 P.2
def interior (P : Pair) := positive P.1 ∧ positive P.2
lemma interior_open : IsOpen {P | interior P} := by
  have x1 : Continuous (fun P : Pair => P.1.1) := continuous_fst.comp continuous_fst
  have x2 : Continuous (fun P : Pair => P.1.2) := continuous_snd.comp continuous_fst
  have y1 : Continuous (fun P : Pair => P.2.1) := continuous_fst.comp continuous_snd
  have y2 : Continuous (fun P : Pair => P.2.2) := continuous_snd.comp continuous_snd
  exact ((isOpen_lt continuous_const x1).inter (isOpen_lt continuous_const x2)).inter
    ((isOpen_lt continuous_const y1).inter (isOpen_lt continuous_const y2))
theorem continuous_at (P : Pair) (inside : interior P) : ContinuousAt K P := by
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  obtain ⟨d,dp,hu⟩ := neighborhood inside.1 inside.2 (show 0 < ε/2 by linarith)
  obtain ⟨e,ee,contained⟩ := Metric.mem_nhds_iff.mp (interior_open.mem_nhds inside)
  refine ⟨min e d,lt_min ee dp,?_⟩
  intro Q close
  have iq : interior Q := contained (lt_of_lt_of_le close (min_le_left ..))
  have distQ := close.trans_le (min_le_right ..)
  rw [Prod.dist_eq,max_lt_iff] at distQ
  have x := sample_converges Q.1
  have y := sample_converges Q.2
  have endp := two_wall Q.1 Q.2 iq.1 iq.2 _ _ x y
  have f := (scaled_converges.mp x.2).dist (tendsto_const_nhds (x:=P.1))
  have g := (scaled_converges.mp y.2).dist (tendsto_const_nhds (x:=P.2))
  have bound : |K Q-K P| ≤ ε/2 := by
    apply le_of_tendsto_of_tendsto ((endp.sub_const (K P)).abs) tendsto_const_nhds
    filter_upwards [hu,x.1,y.1,f.eventually_lt_const distQ.1,g.eventually_lt_const distQ.2] with n hn a b c d'
    exact (hn _ _ (LatticeInteriorGlueAux a b) c d').le
  rw [Real.dist_eq]; linarith only [bound,ep]
where
  LatticeInteriorGlueAux {x z : Point} (a : compatible x) (b : compatible z) : compatible (z-x) := by
    dsimp [compatible] at *; omega

end LatticeQuadrantContinuity

end

section
namespace LatticeNormalizedKernel
open Real Filter Set LatticeHarmonicProfile LatticeWalkGreen LatticeDualKernel LatticeInteriorSequences
open LatticeQuadrantLocalLimit LatticeUniformGaussian
open LatticeCanonicalHarmonics (normalized)
open LatticeWordSlacks (Point)
open scoped Topology
def lattice (x : Site) : Point := (x.1,x.2)
noncomputable def harmonic (X : ℝ × ℝ) := profile (point X.1 X.2)
noncomputable def limit (X Y : ℝ × ℝ) := density X Y/(harmonic X*harmonic Y)
noncomputable def kernel (F G : LatticeWalkGreen.Field) (n : ℕ) (x y : Site) :=
  (n:ℝ)^(1+order)*transition false (lattice x) (lattice y) (4*n)/(F x*G y)
lemma bounded {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (fnorm : normalized false F)
    (gp : ∀ x,0 < G x) (gnorm : normalized true G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x y : Site, |kernel F G n x y| ≤ C := by
  obtain ⟨C,cp,h⟩ := LatticeCriticalKernel.uniform fp fnorm gp gnorm
  refine ⟨C,cp,?_⟩; intro n hn x y
  have b := h n hn (lattice x) (lattice y)
  simp only [lattice,LatticeHarmonicLift.lift,LatticeTiltBarrier.good,Nat.cast_nonneg,and_self,if_true,Int.toNat_natCast] at b
  have nn := (LatticeKernelEndpointGradient.bounds false n (lattice x) (lattice y)).1
  unfold kernel; rw [abs_of_nonneg (by positivity [fp x,gp y]),div_le_iff₀ (mul_pos (fp _) (gp _))]
  simpa only [lattice,Prod.mk.eta,mul_assoc] using b

lemma continuous_harmonic {X : ℝ × ℝ} (px : positive X) : ContinuousAt harmonic X := by
  have c : Continuous (fun P : ℝ × ℝ => point P.1 P.2) := by
    have h : Continuous (fun P : ℝ × ℝ => (((P.1+P.2)/2:ℝ):ℂ)+((Real.sqrt 2*P.1/2:ℝ):ℂ)*Complex.I) := by fun_prop
    exact h.congr (fun P => by apply Complex.ext <;> simp [point])
  have pw := Complex.continuousAt_cpow_const_of_re_pos (z:=point X.1 X.2) (w:=(order:ℂ))
    (Or.inl (show 0 ≤ (X.1+X.2)/2 by positivity [px.1,px.2])) (by simpa using order_pos)
  have h : ContinuousAt (fun z : ℂ => z^(order:ℂ)) (point X.1 X.2) := pw
  exact Complex.continuous_im.continuousAt.comp (h.comp (f:=fun P : ℝ × ℝ => point P.1 P.2) c.continuousAt)

lemma continuous_limit {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) :
    ContinuousAt (fun P : (ℝ × ℝ) × (ℝ × ℝ) => limit P.1 P.2) (X,Y) :=
  by
    have a := (continuous_harmonic px).tendsto.comp (continuous_fst.tendsto (X,Y))
    have b := (continuous_harmonic py).tendsto.comp (continuous_snd.tendsto (X,Y))
    change Tendsto (fun P : (ℝ×ℝ)×(ℝ×ℝ) => harmonic P.1) (𝓝 (X,Y)) (𝓝 (harmonic X)) at a
    change Tendsto (fun P : (ℝ×ℝ)×(ℝ×ℝ) => harmonic P.2) (𝓝 (X,Y)) (𝓝 (harmonic Y)) at b
    exact ((LatticeQuadrantContinuity.continuous_at (X,Y) ⟨px,py⟩).tendsto).div (a.mul b)
      (mul_ne_zero (positive_inside px.1 px.2).ne' (positive_inside py.1 py.2).ne')

theorem along {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) {φ : ℕ → ℕ} (inc : StrictMono φ)
    (x y : ℕ → Site)
    (cx : Tendsto (fun k => scaled (φ k) (lattice (x k))) atTop (𝓝 X))
    (cy : Tendsto (fun k => scaled (φ k) (lattice (y k))) atTop (𝓝 Y))
    (per : ∀ᶠ k in atTop,LatticeRectangleIntegral.compatible (lattice (y k)-lattice (x k))) :
    Tendsto (fun k => kernel F G (φ k) (x k) (y k)) atTop (𝓝 (limit X Y)) := by
  let s (k : ℕ) := sqrt (φ k)
  have grow : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop)
  have castx {z : ℕ → Site} {Z : ℝ × ℝ} (v : Tendsto (fun k => scaled (φ k) (lattice (z k))) atTop (𝓝 Z)) :
      Tendsto (fun k => ((z k).1:ℝ)/s k) atTop (𝓝 Z.1) ∧ Tendsto (fun k => ((z k).2:ℝ)/s k) atTop (𝓝 Z.2) := by
    constructor
    · simpa only [scaled,lattice,Function.comp_def,s,Int.cast_natCast] using continuous_fst.continuousAt.tendsto.comp v
    · simpa only [scaled,lattice,Function.comp_def,s,Int.cast_natCast] using continuous_snd.continuousAt.tendsto.comp v
  have a := LatticeBothMovingProfiles.along hf x s grow (castx cx).1 (castx cx).2
  have b := LatticeBothMovingProfiles.along hg y s grow (castx cy).1 (castx cy).2
  have h := LatticeInteriorUniform.along inc px py (fun k => lattice (x k)) (fun k => lattice (y k)) cx cy per
  have L := h.div (a.mul b) (mul_ne_zero (positive_inside px.1 px.2).ne' (positive_inside py.1 py.2).ne')
  apply L.congr'; filter_upwards [inc.tendsto_atTop.eventually_gt_atTop 0] with k hk
  have pn : 0 < (φ k:ℝ) := by exact_mod_cast hk
  have v : (s k)^order*(s k)^order=(φ k:ℝ)^order := by
    dsimp only [s]; rw [Real.sqrt_eq_rpow,←Real.rpow_mul pn.le,←Real.rpow_add pn]; congr 1; ring
  change (φ k:ℝ)*_/(F (x k)/(s k)^order*(G (y k)/(s k)^order))=_
  simp only [kernel,Real.rpow_add pn,Real.rpow_one,div_eq_mul_inv,mul_inv_rev,inv_inv]
  linear_combination (φ k:ℝ)*transition false (lattice (x k)) (lattice (y k)) (4*φ k)*(F (x k))⁻¹*(G (y k))⁻¹*v
end LatticeNormalizedKernel

end

section
namespace LatticeHarmonicJoin
open LatticeWordSlacks (Word Point)
open LatticeWalkGreen LatticeWordExpectation LatticeWordKernel LatticeWordSurvival LatticeDualKernel
open LatticeHarmonicLift (lift)
open LatticeTiltBarrier (good)
open LatticeNormalizedKernel (lattice kernel)
open scoped Classical
def natSite (z : Point) : Site := (z.1.toNat,z.2.toNat)
lemma end_good {r : Bool} {z : Point} {w : Word} (h : admits r z w) : good (walkEnd r z w) := by
  simpa using h w.length le_rfl
lemma evolve_congr (r : Bool) (t : ℕ) (x : Point) (f g : Point → ℝ) (eq : ∀ z,good z → f z=g z) :
    evolve r t f x=evolve r t g x := by
  unfold evolve; congr 1; funext w; by_cases a : admits r x w
  · simp [a,eq _ (end_good a)]
  · simp [a]
lemma at_site (r : Bool) (t : ℕ) (x : Site) (v : Point → ℝ) :
    evolve r t v (lattice x)=(if r then (LatticeDualGreen.op^t) (fun z => v (lattice z)) x else iter t (fun z => v (lattice z)) x) := by
  let f (z : Site) := v (lattice z)
  have eq (z : Point) (g : good z) : v z=lift f z := by
    obtain ⟨i,j⟩ := z; obtain ⟨a,b⟩ := g
    lift i to ℕ using a; lift j to ℕ using b
    simp [lift,good,f,lattice]
  rw [evolve_congr r t (lattice x) v (lift f) eq,←LatticeEntranceTransfer.power_eq _ _ _ _ (fun z hz => by simp [lift,hz])]
  cases r
  · rw [LatticeFixedSiteMoments.lifted_iter]; simp [lift,lattice,good,f]
  · rw [LatticeReverseLift.lift_power]; simp [lift,lattice,good,f]

noncomputable def expect (F G : LatticeWalkGreen.Field) (n : ℕ) (x y : Site) (f : Site → Site → ℝ) :=
  LatticeAngularWeightedLaw.expect F x (4*n) (fun u => LatticeReverseAngularWeightedLaw.expect G y (4*n) (f u))

theorem identity {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (gp : ∀ x,0 < G x) (n : ℕ) (x y : Site) :
    expect F G n x y (kernel F G n) =
      (n:ℝ)^(1+LatticeHarmonicProfile.order)*transition false (lattice x) (lattice y) (12*n)/(F x*G y) := by
  let h := 4*n
  let K (u v : Site) := transition false (lattice u) (lattice v) h
  let c := (n:ℝ)^(1+LatticeHarmonicProfile.order)
  have back (u : Site) : LatticeReverseAngularWeightedLaw.expect G y h (kernel F G n u) =
      (c/(F u*G y))*(LatticeDualGreen.op^h) (K u) y := by
    have e : (fun v => G v*kernel F G n u v)=(c/F u) • K u := by
      funext v; simp only [kernel,Pi.smul_apply,smul_eq_mul,c,h,K]; field_simp [(gp v).ne']
    rw [LatticeReverseAngularWeightedLaw.expect,e,map_smul,Pi.smul_apply,smul_eq_mul]; ring
  let B (u : Site) := (LatticeDualGreen.op^h) (K u) y
  have eq : (fun u => F u*LatticeReverseAngularWeightedLaw.expect G y h (kernel F G n u)) =
      fun u => (c/G y)*B u := by
    funext u; rw [back]; dsimp only [B]; field_simp [(fp u).ne']
  have join := LatticeCriticalKernel.join (lattice x) (lattice y) h h
  rw [at_site] at join
  have inside (u : Site) : evolve true h (fun v => transition false (lattice u) v h) (lattice y) = B u := by
    rw [at_site]; rfl
  simp only [Bool.false_eq_true,if_false,inside] at join
  have time : h+(h+h)=12*n := by dsimp [h]; omega
  rw [time] at join
  unfold expect LatticeAngularWeightedLaw.expect
  change iter h (fun u => F u*LatticeReverseAngularWeightedLaw.expect G y h (kernel F G n u)) x/F x=_
  rw [eq,iter_smul,join]; dsimp only [c]; ring
end LatticeHarmonicJoin

end

section
namespace LatticePolarReconstruction
open Real Filter LatticeWalkGreen LatticeHarmonicProfile LatticeBothMovingProfiles
open LatticeNormalizedKernel (lattice)
open LatticeUniformGaussian (scaled)
open scoped Topology
noncomputable def stats (r : Bool) (n : ℕ) (x : Site) : ℝ × ℝ :=
  (Complex.normSq (coord r x)/(4*n:ℕ), (coord r x).arg*order)
noncomputable def first (s a : ℝ) := 4*sqrt s*sin (a/order)/sqrt 2
noncomputable def position (P : ℝ × ℝ) : ℝ × ℝ :=
  (first P.1 P.2,4*sqrt P.1*cos (P.2/order)-first P.1 P.2)
theorem continuous_position : Continuous position := by unfold position first; fun_prop

theorem exact_coords (r : Bool) (n : ℕ) (np : 0 < n) (x : Site) :
    position (stats r n x)=((((x.1:ℝ)+1)/sqrt n),height r x.2/sqrt n) := by
  let z := coord r x
  have sr : sqrt ((4*n:ℕ):ℝ)=2*sqrt n := by push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have s : sqrt ((stats r n x).1)=‖z‖/(2*sqrt n) := by
    change sqrt (Complex.normSq z/_)=_; rw [Real.sqrt_div (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),sr]
  have a : (stats r n x).2/order=z.arg := by change z.arg*order/order=_; field_simp [order_pos.ne']
  have i := Complex.norm_mul_sin_arg z
  have j := Complex.norm_mul_cos_arg z
  change ‖z‖*sin z.arg=sqrt 2*((x.1:ℝ)+1)/2 at i
  change ‖z‖*cos z.arg=(((x.1:ℝ)+1)+height r x.2)/2 at j
  have np' : sqrt (n:ℝ) ≠ 0 := by positivity
  have tw : sqrt (2:ℝ) ≠ 0 := by positivity
  unfold position first; rw [s,a]; ext
  · field_simp; linarith only [i]
  · field_simp; linear_combination 4*sqrt 2*j - 4*i

theorem interior {P : ℝ × ℝ} (sp : 0 < P.1) (ap : 0 < P.2) (ahi : P.2 < π) :
    LatticeInteriorSequences.positive (position P) := by
  let t := P.2/order
  have t0 : 0 < t := div_pos ap order_pos
  have tθ : t < theta := (div_lt_iff₀ order_pos).2 (by linarith only [ahi,order_angle])
  have hθ : theta < π/2 := Real.arctan_lt_pi_div_two _
  have si := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have co := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
  have mt := Real.strictMonoOn_tan (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
    (show theta ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [theta_pos,Real.pi_pos],hθ⟩) tθ
  rw [theta,Real.tan_arctan,Real.tan_eq_sin_div_cos,div_lt_iff₀ co] at mt
  change 0 < 4*sqrt P.1*sin t/sqrt 2 ∧ 0 < 4*sqrt P.1*cos t-4*sqrt P.1*sin t/sqrt 2
  constructor
  · positivity
  · apply sub_pos.mpr; apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [mul_lt_mul_of_pos_left mt (show 0 < 4*sqrt P.1 by positivity)]

theorem scales {φ : ℕ → ℕ} (inc : StrictMono φ) (r : Bool) (x : ℕ → Site) {P : ℝ × ℝ}
    (h : Tendsto (fun k => stats r (φ k) (x k)) atTop (𝓝 P)) :
    Tendsto (fun k => scaled (φ k) (lattice (x k))) atTop (𝓝 (position P)) := by
  have c := (continuous_position.tendsto P).comp h
  let s (k : ℕ) := sqrt (φ k)
  have grow : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop)
  have one : Tendsto (fun k => 1/s k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have two : Tendsto (fun k => 2/s k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have z : Tendsto (fun k => (height r (x k).2-((x k).2:ℝ))/s k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' one two <;> filter_upwards [grow.eventually_gt_atTop 0] with k kp
    · apply div_le_div_of_nonneg_right _ kp.le; linarith [(height_bounds r (x k).2).1]
    · apply div_le_div_of_nonneg_right _ kp.le; linarith [(height_bounds r (x k).2).2]
  have f := ((continuous_fst.tendsto (position P)).comp c).sub one
  have g := ((continuous_snd.tendsto (position P)).comp c).sub z
  simp only [sub_zero] at f g
  apply (f.prodMk_nhds g).congr'
  filter_upwards [inc.tendsto_atTop.eventually_gt_atTop 0] with k kp
  simp only [Function.comp_def,exact_coords r _ kp,scaled,LatticeNormalizedKernel.lattice,s,Int.cast_natCast,add_div,sub_div]
  ext <;> dsimp <;> ring
end LatticePolarReconstruction

end

section
namespace LatticePairedExpectation
open Filter MeasureTheory LatticeWalkGreen LatticeWordKernel LatticeWordExpectation LatticeWordSurvival
open LatticeHarmonicJoin (natSite)
open LatticeNormalizedKernel (lattice)
open LatticeRectangleIntegral (compatible)
open LatticePolarReconstruction (stats)
open LatticeCanonicalHarmonics (normalized)
open scoped Topology BoundedContinuousFunction Classical
abbrev Field := LatticeWalkGreen.Field
abbrev Test := Site → Site → ℝ
noncomputable def E (F G : Field) (n : ℕ) (f : Test) := LatticeHarmonicJoin.expect F G n (0,0) (0,0) f
lemma add (F G : Field) (n : ℕ) (f g : Test) :
    E F G n (fun u v => f u v+g u v)=E F G n f+E F G n g := by
  unfold E LatticeHarmonicJoin.expect; simp_rw [LatticeReverseAngularWeightedLaw.additive,LatticeAngularWeightedLaw.additive]
lemma scale (F G : Field) (n : ℕ) (c : ℝ) (f : Test) : E F G n (fun u v => c*f u v)=c*E F G n f := by
  unfold E LatticeHarmonicJoin.expect; simp_rw [LatticeReverseAngularWeightedLaw.scale,LatticeAngularWeightedLaw.scale]
lemma unit {F G : Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (n : ℕ) : E F G n (fun _ _ => 1)=1 := by
  unfold E LatticeHarmonicJoin.expect; simp_rw [LatticeReverseAngularWeightedLaw.unit gp hg.1,LatticeAngularWeightedLaw.unit fp hf.1]
lemma separable (F G : Field) (n : ℕ) (f g : Site → ℝ) :
    E F G n (fun u v => f u*g v)=LatticeAngularWeightedLaw.expect F (0,0) (4*n) f*
      LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) g := by
  unfold E LatticeHarmonicJoin.expect
  simp_rw [LatticeReverseAngularWeightedLaw.scale]
  rw [show (fun u => f u*LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) g)=
    (fun u => LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) g*f u) by funext u; ring,
    LatticeAngularWeightedLaw.scale,mul_comm]

noncomputable def side (r : Bool) (H : Field) (n : ℕ) (f : Site → ℝ) :=
  if r then LatticeReverseAngularWeightedLaw.expect H (0,0) (4*n) f else LatticeAngularWeightedLaw.expect H (0,0) (4*n) f
lemma side_mono (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (n : ℕ) {f g : Site → ℝ}
    (le : ∀ u, compatible (lattice u) → f u ≤ g u) : side r H n f ≤ side r H n g := by
  let A (v : Site → ℝ) (z : LatticeWordSlacks.Point) := H (natSite z)*v (natSite z)
  have repr (v) : side r H n v=evolve r (4*n) (A v) 0/H (0,0) := by
    change _=evolve r (4*n) (A v) (lattice (0,0))/_
    rw [LatticeHarmonicJoin.at_site]; cases r <;> simp [side,LatticeReverseAngularWeightedLaw.expect,LatticeAngularWeightedLaw.expect,A,natSite,lattice]
  rw [repr,repr]; apply div_le_div_of_nonneg_right _ (hp _).le
  unfold evolve; apply LatticeWordExpectation.mono; intro w hw
  by_cases e : admits r 0 w
  · rw [if_pos e,if_pos e]
    have z := LatticeHarmonicJoin.end_good e
    have p := LatticeEntranceTransfer.residue r n w hw
    let v := walkEnd r 0 w
    have id : lattice (natSite v)=v := by
      apply Prod.ext <;> dsimp [lattice,natSite]; exacts [Int.toNat_of_nonneg z.1,Int.toNat_of_nonneg z.2]
    exact mul_le_mul_of_nonneg_left (le _ (id ▸ p)) (hp _).le
  · simp [e]
lemma monotone {F G : Field} (fp : ∀ x,0 < F x) (gp : ∀ x,0 < G x) (n : ℕ) {f g : Test}
    (le : ∀ u v, compatible (lattice u) → compatible (lattice v) → f u v ≤ g u v) : E F G n f ≤ E F G n g := by
  apply side_mono false fp n; intro u hu
  exact side_mono true gp n (fun v hv => le u v hu hv)

noncomputable def observation (f g : ℝ →ᵇ ℝ) (r : Bool) (n : ℕ) (u : Site) :=
  g (stats r n u).2*f (stats r n u).1
noncomputable def average (f g : ℝ →ᵇ ℝ) := (∫ a,g a ∂LatticeAngularDensity.law)*(∫ s,f s ∂LatticeRadialSupport.target)
end LatticePairedExpectation

end

section
namespace LatticeProductApproximation
open Real Set ContinuousMap MvPolynomial

theorem polynomial {ι : Type*} (K : Set (ι → ℝ)) (hc : IsCompact K) (f : C(K,ℝ)) {ε : ℝ} (ep : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, ∀ x : K, |MvPolynomial.eval x.val p-f x| < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let coord (i : ι) : C(K,ℝ) := ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] C(K,ℝ) := aeval coord
  have sep : φ.range.SeparatesPoints := by
    intro x y ne
    obtain ⟨i,hi⟩ : ∃ i : ι, x.val i ≠ y.val i := by
      by_contra! eq; exact ne (Subtype.ext (funext eq))
    refine ⟨(coord i : K → ℝ),⟨coord i,⟨X i,?_⟩,rfl⟩,hi⟩
    exact aeval_X ..
  obtain ⟨g,near⟩ := exists_mem_subalgebra_near_continuousMap_of_separatesPoints φ.range sep f ε ep
  obtain ⟨p,hp⟩ := g.prop
  refine ⟨p,?_⟩; intro x
  have e := MvPolynomial.comp_aeval_apply (f:=coord) (ContinuousMap.evalAlgHom ℝ ℝ x) p
  change φ p x=MvPolynomial.eval x.val p at e
  have b := ((g.val-f).norm_coe_le_norm x).trans_lt near
  rw [←e,show φ p=g.val from hp]
  exact b
end LatticeProductApproximation

end

section
namespace LatticeGatedPolynomials
open Real Filter MvPolynomial LatticePairedExpectation LatticeWalkGreen
open LatticeCanonicalHarmonics (normalized)
open LatticePolarReconstruction (stats)
open scoped Topology BoundedContinuousFunction
abbrev Point4 := Fin 4 → ℝ
def pack (x y : ℝ × ℝ) : Point4 := ![x.1,x.2,y.1,y.2]
noncomputable def sample (n : ℕ) (u v : Site) := pack (stats false n u) (stats true n v)
noncomputable def gate (w : Fin 4 → ℝ →ᵇ ℝ) (z : Point4) := ∏ i,w i (z i)

end LatticeGatedPolynomials

end

section
namespace LatticeCompactKernel
open Real Filter Set LatticeHarmonicProfile LatticeWalkGreen LatticeNormalizedKernel LatticeInteriorSequences
open LatticeCanonicalHarmonics (normalized)
open LatticeUniformGaussian (scaled)
open LatticeRectangleIntegral (compatible)
open scoped Topology
abbrev Pair := (ℝ × ℝ) × (ℝ × ℝ)
end LatticeCompactKernel

end

section
namespace LatticePolarKernel
open Real Filter Set LatticeWalkGreen LatticePolarReconstruction LatticeNormalizedKernel
open LatticeCanonicalHarmonics (normalized)
open LatticeRectangleIntegral (compatible)
open LatticeCompactKernel (Pair)
open scoped Topology
def inside (P : ℝ × ℝ) := 0 < P.1 ∧ 0 < P.2 ∧ P.2 < π
noncomputable def value (P : Pair) := limit (position P.1) (position P.2)
lemma cont {P : Pair} (u : inside P.1) (v : inside P.2) : ContinuousAt value P := by
  have c : Continuous (fun p : Pair => (position p.1,position p.2)) := (continuous_position.comp continuous_fst).prodMk (continuous_position.comp continuous_snd)
  have t := (continuous_limit (interior u.1 u.2.1 u.2.2) (interior v.1 v.2.1 v.2.2)).tendsto.comp (c.tendsto P)
  exact t
lemma pos {P : Pair} (u : inside P.1) (v : inside P.2) : 0 < value P := by
  have a := interior u.1 u.2.1 u.2.2
  have b := interior v.1 v.2.1 v.2.2
  exact div_pos (LatticeInteriorPositive.positive_density a b) (mul_pos (LatticeHarmonicProfile.positive_inside a.1 a.2) (LatticeHarmonicProfile.positive_inside b.1 b.2))

theorem uniform {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    (C : Set Pair) (hc : IsCompact C) (dom : ∀ P ∈ C,inside P.1 ∧ inside P.2) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Site, compatible (lattice y-lattice x) → (stats false n x,stats true n y) ∈ C →
      |kernel F G n x y-value (stats false n x,stats true n y)| < ε := by
  classical
  by_contra hn
  have bad : ∃ᶠ n : ℕ in atTop, ∃ x y : Site, compatible (lattice y-lattice x) ∧
      (stats false n x,stats true n y) ∈ C ∧ ε ≤ |kernel F G n x y-value (stats false n x,stats true n y)| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop bad
  choose x y per loc gap using w
  obtain ⟨P,hP,ψ,hψ,cv⟩ := hc.tendsto_subseq loc
  have cx := (continuous_fst.tendsto P).comp cv
  have cy := (continuous_snd.tendsto P).comp cv
  obtain ⟨a,b⟩ := dom P hP
  have h := along hf hg (interior a.1 a.2.1 a.2.2) (interior b.1 b.2.1 b.2.2) (hφ.comp hψ)
    (fun k => x (ψ k)) (fun k => y (ψ k)) (scales (hφ.comp hψ) false _ cx) (scales (hφ.comp hψ) true _ cy) (Eventually.of_forall (fun k => per (ψ k)))
  have z := h.sub ((cont a b).tendsto.comp cv)
  obtain ⟨k,small⟩ := (Metric.tendsto_nhds.mp z ε ep).exists
  exact (not_lt_of_ge (gap (ψ k))) (by simpa only [value,Real.dist_eq,sub_self,sub_zero,Function.comp_def] using small)
end LatticePolarKernel

end

section
namespace LatticeEntranceCutoffs
open Real Filter MeasureTheory Set LatticeWalkGreen LatticeGatedPolynomials LatticePairedExpectation
open LatticeRadialSupport (target)
open scoped Topology BoundedContinuousFunction
def clip (x : ℝ) := max 0 (min 1 x)
lemma clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
lemma clip_one {x : ℝ} (h : 1 ≤ x) : clip x=1 := by simp [clip,min_eq_left h]
lemma clip_zero {x : ℝ} (h : x≤0) : clip x=0 := by unfold clip; apply max_eq_left; exact (min_le_right ..).trans h
noncomputable def cut (angular : Bool) (m : ℕ) : ℝ →ᵇ ℝ := by
  let b (x : ℝ) := if angular then (m:ℝ)*(π-x)-1 else (m:ℝ)-x
  let f (x : ℝ) := clip (min ((m:ℝ)*x-1) (b x))
  exact BoundedContinuousFunction.ofNormedAddCommGroup f (by cases angular <;> dsimp [f,b,clip] <;> fun_prop) 1
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (clip_bounds _).1]; exact (clip_bounds _).2)
lemma bounds (a : Bool) (m : ℕ) (x : ℝ) : 0 ≤ cut a m x ∧ cut a m x ≤ 1 := clip_bounds _
lemma eventual (a : Bool) {x : ℝ} (xp : 0 < x) (hi : a=true → x<π) :
    ∀ᶠ m : ℕ in atTop,cut a m x=1 := by
  have lo := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const xp).eventually_ge_atTop 2
  cases a
  · filter_upwards [lo,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (x+1)] with m h k
    apply clip_one; apply le_min
    · change 1 ≤ (m:ℝ)*x-1; linarith only [h]
    · dsimp; linarith only [k]
  · have q := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr (hi rfl))).eventually_ge_atTop 2
    filter_upwards [lo,q] with m h k
    apply clip_one; apply le_min
    · change 1 ≤ (m:ℝ)*x-1; linarith only [h]
    · dsimp; linarith only [k]

lemma integral_limit (a : Bool) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supp : ∀ᵐ x ∂μ, 0 < x ∧ (a=true → x < π)) :
    Tendsto (fun m : ℕ => ∫ x,cut a m x ∂μ) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n x => cut a n x) (f:=fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun m => (cut a m).continuous.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bounds ..).1]; exact (bounds ..).2))
    (supp.mono fun x hx => tendsto_const_nhds.congr' ((eventual a hx.1 hx.2).mono (fun _ e => e.symm)))
  simpa using h

theorem full : Tendsto (fun m : ℕ => average (cut false m) (cut true m)) atTop (𝓝 1) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  have rad : ∀ᵐ x ∂target, 0 < x := by
    have a := LatticeGammaOrigin.at_zero
    exact (ae_iff.mpr (by simpa only [not_lt,Set.Iic] using a))
  have ang : ∀ᵐ x ∂LatticeAngularDensity.law, x ∈ Ioo 0 π := by
    have single : LatticeAngularDensity.law {π}=0 := withDensity_absolutelyContinuous _ _ ((Measure.restrict_le_self (μ:=volume)).absolutelyContinuous (measure_singleton π))
    have nn : ∀ᵐ x ∂LatticeAngularDensity.law,x≠π := ae_iff.mpr (by simpa using single)
    have pos : ∀ᵐ x ∂LatticeAngularDensity.law,x ∈ Ioc 0 π := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [pos,nn] with x h ne; exact ⟨h.1,lt_of_le_of_ne h.2 ne⟩
  have r := integral_limit false target (rad.mono (fun _ h => ⟨h,by simp⟩))
  have b := integral_limit true LatticeAngularDensity.law (ang.mono (fun _ h => ⟨h.1,fun _ => h.2⟩))
  simpa only [LatticePairedExpectation.average,mul_one] using b.mul r
end LatticeEntranceCutoffs

end

section
namespace LatticePolarBoxes
open Set Real LatticeEntranceCutoffs LatticeGatedPolynomials LatticeWalkGreen
open LatticeCompactKernel (Pair)
open LatticePolarKernel (inside)
open scoped BoundedContinuousFunction
def unpack (z : Point4) : Pair := ((z 0,z 1),(z 2,z 3))
def angular (i : Fin 4) : Bool := decide (i=1 ∨ i=3)
noncomputable def windows (m : ℕ) (i : Fin 4) := cut (angular i) m
noncomputable def top (m : ℕ) (i : Fin 4) : ℝ := if angular i then π-1/(m:ℝ) else (m:ℝ)
noncomputable def box (m : ℕ) : Set Point4 := univ.pi (fun i => Icc (1/(m:ℝ)) (top m i))
lemma compact_box (m : ℕ) : IsCompact (box m) := isCompact_univ_pi (fun _ => isCompact_Icc)
lemma mem_box {m : ℕ} {z : Point4} : z ∈ box m ↔ ∀ i, z i ∈ Icc (1/(m:ℝ)) (top m i) := by
  change (∀ i ∈ (univ : Set (Fin 4)), z i ∈ _) ↔ _
  exact ⟨fun h i => h i (mem_univ i),fun h i _ => h i⟩
lemma allowed {m : ℕ} (mp : 0 < m) {z : Point4} (hz : z ∈ box m) :
    inside (unpack z).1 ∧ inside (unpack z).2 := by
  have h := mem_box.mp hz
  have ip : 0 < 1/(m:ℝ) := by positivity
  have a : z 1 ≤ π-1/(m:ℝ) := (h 1).2
  have b : z 3 ≤ π-1/(m:ℝ) := (h 3).2
  exact ⟨⟨ip.trans_le (h 0).1,ip.trans_le (h 1).1,by dsimp [unpack]; linarith⟩,
    ⟨ip.trans_le (h 2).1,ip.trans_le (h 3).1,by dsimp [unpack]; linarith⟩⟩
lemma gate_bounds (m : ℕ) (z : Point4) : 0 ≤ gate (windows m) z ∧ gate (windows m) z ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i _ => (bounds (angular i) m (z i)).1)
  · exact Finset.prod_le_one (fun i _ => (bounds (angular i) m (z i)).1) (fun i _ => (bounds (angular i) m (z i)).2)
lemma support {m : ℕ} (mp : 0 < m) {z : Point4} (nz : gate (windows m) z ≠ 0) : z ∈ box m := by
  apply mem_box.mpr; intro i
  have h : windows m i (z i) ≠ 0 := by
    intro e; exact nz (Finset.prod_eq_zero (Finset.mem_univ i) e)
  have pos : 0 < (m:ℝ) := by exact_mod_cast mp
  have low : 1/(m:ℝ) ≤ z i := by
    by_contra! hi
    apply h; apply clip_zero; apply (min_le_left ..).trans
    nlinarith only [(lt_div_iff₀ pos).mp hi]
  refine ⟨low,?_⟩; by_contra! hi; apply h; apply clip_zero; apply (min_le_right ..).trans
  by_cases a : angular i=true
  · simp only [top,a,if_true] at hi ⊢
    have e := (lt_div_iff₀ pos).mp (show π-z i < 1/(m:ℝ) by linarith)
    linarith only [e]
  · simp [top,a] at hi ⊢; linarith

noncomputable def clamp (m : ℕ) : ℝ →ᵇ ℝ := by
  let B : ℝ := m+4
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun s => max (-B) (min B s)) (by fun_prop) B (fun s => by
    rw [Real.norm_eq_abs,abs_le]; exact ⟨le_max_left ..,max_le (by dsimp [B]; linarith [Nat.cast_nonneg m (α:=ℝ)]) (min_le_left ..)⟩)
lemma clamp_eq {m : ℕ} {z : Point4} (h : z ∈ box m) (i : Fin 4) : clamp m (z i)=z i := by
  have a := (mem_box.mp h i).1
  have b := (mem_box.mp h i).2
  have q : 0 ≤ 1/(m:ℝ) := by positivity
  change max (-((m:ℝ)+4)) (min ((m:ℝ)+4) (z i))=_
  have u : z i ≤ (m:ℝ)+4 := by
    unfold top at b; split at b <;> linarith [Real.pi_lt_four,Nat.cast_nonneg m (α:=ℝ)]
  rw [min_eq_right u,max_eq_right (by linarith [Nat.cast_nonneg m (α:=ℝ)])]

end LatticePolarBoxes

end

section
namespace LatticeCutoffGate
open Real Filter LatticePairedExpectation LatticeGatedPolynomials LatticePolarBoxes LatticeWalkGreen
open LatticeCanonicalHarmonics (normalized)
open LatticeCutoffJointTests (Away away_mul)
open scoped Topology BoundedContinuousFunction
lemma radial_window (m : ℕ) : Away (LatticeEntranceCutoffs.cut false m) := by
  have hp : 0 < (m:ℝ)+1 := by positivity
  refine ⟨1/((m:ℝ)+1),by positivity,?_⟩
  intro s hs; apply LatticeEntranceCutoffs.clip_zero; apply (min_le_left ..).trans
  rcases le_or_gt s 0 with h|h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m (α:=ℝ)) h]
  · nlinarith only [(le_div_iff₀ hp).mp hs,h]
theorem products {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (w : Fin 4 → ℝ →ᵇ ℝ) (fa : Away (w 0)) (ga : Away (w 2)) :
    Tendsto (fun n : ℕ => E F G n (fun u v => gate w (sample n u v))) atTop
      (𝓝 (average (w 0) (w 1)*average (w 2) (w 3))) := by
  have times : Tendsto (fun n : ℕ => 4*n) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n h => by omega))
  have l := ((LatticeCutoffJointTests.factor false fp hf (0,0) (w 0) (w 1) fa).comp times).mul
    ((LatticeCutoffJointTests.factor true gp hg (0,0) (w 2) (w 3) ga).comp times)
  apply l.congr; intro n
  change LatticeAngularWeightedLaw.expect F (0,0) (4*n) (observation (w 0) (w 1) false n)*LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) (observation (w 2) (w 3) true n)=_
  rw [←separable]; congr 1; funext u v
  simp [gate,Fin.prod_univ_four,sample,pack,observation]; ring
theorem polynomial {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (w coord : Fin 4 → ℝ →ᵇ ℝ) (fa : Away (w 0)) (ga : Away (w 2)) (p : MvPolynomial (Fin 4) ℝ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => E F G n (fun u v => gate w (sample n u v)*
      MvPolynomial.eval (fun i => coord i (sample n u v i)) p)) atTop (𝓝 L) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    let b (i : Fin 4) : ℝ →ᵇ ℝ := w i*(coord i)^(d i)
    refine ⟨_,((LatticeCutoffGate.products fp hf gp hg b (away_mul fa _) (away_mul ga _)).const_mul c).congr ?_⟩; intro n
    rw [←LatticePairedExpectation.scale]; congr 1; funext u v
    let z := sample n u v
    change c*gate b z=gate w z*MvPolynomial.eval (fun i => coord i (z i)) (MvPolynomial.monomial d c)
    rw [MvPolynomial.eval_monomial,d.prod_fintype _ (fun i => pow_zero _)]
    simp only [gate,b,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.pow_apply,Finset.prod_mul_distrib]; ring
  | add p q a b =>
    obtain ⟨A,ha⟩ := a; obtain ⟨B,hb⟩ := b
    refine ⟨A+B,(ha.add hb).congr ?_⟩; intro n
    simp_rw [map_add,mul_add,LatticePairedExpectation.add]
end LatticeCutoffGate

end

section
namespace LatticeExpectationErrors
open Real Filter LatticeWalkGreen LatticePairedExpectation
open LatticeNormalizedKernel (lattice)
open LatticeRectangleIntegral (compatible)
open LatticeCanonicalHarmonics (normalized)
open scoped Topology
lemma sub (F G : LatticeWalkGreen.Field) (n : ℕ) (f g : Test) :
    E F G n (fun u v => f u v-g u v)=E F G n f-E F G n g := by
  have eq : (fun u v => f u v-g u v)=(fun u v => f u v+(-1)*g u v) := by funext u v; ring
  rw [eq,LatticePairedExpectation.add,LatticePairedExpectation.scale]; ring
lemma abs_difference {F G : LatticeWalkGreen.Field} (fp : ∀ y,0<F y) (gp : ∀ y,0<G y) (n : ℕ) (f g b : Test)
    (h : ∀ u v, compatible (lattice u) → compatible (lattice v) → |f u v-g u v| ≤ b u v) :
    |E F G n f-E F G n g| ≤ E F G n b := by
  have a := monotone fp gp n (f:=fun u v => (-1)*b u v) (g:=fun u v => f u v-g u v)
    (fun u v hu hv => by linarith only [(abs_le.mp (h u v hu hv)).1])
  have t := monotone fp gp n (f:=fun u v => f u v-g u v) (g:=b) (fun u v hu hv => (abs_le.mp (h u v hu hv)).2)
  rw [sub] at t; rw [sub,LatticePairedExpectation.scale] at a
  exact abs_le.mpr ⟨by linarith,t⟩
lemma constant {F G : LatticeWalkGreen.Field} (fp : ∀ y,0 < F y) (hf : normalized false F)
    (gp : ∀ y,0 < G y) (hg : normalized true G) (n : ℕ) (b : ℝ) : E F G n (fun _ _ => b)=b := by
  simpa [unit fp hf gp hg] using LatticePairedExpectation.scale F G n b (fun _ _ => 1)
lemma approx {f : ℕ → ℝ} (h : ∀ ε : ℝ, 0<ε → ∃ g : ℕ → ℝ, CauchySeq g ∧ ∀ᶠ n in atTop,|f n-g n| ≤ ε) :
    ∃ L : ℝ,Tendsto f atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr; intro ε ep
  obtain ⟨g,hg,hb⟩ := h (ε/4) (by positivity)
  obtain ⟨N,b⟩ := eventually_atTop.mp hb
  obtain ⟨M,c⟩ := Metric.cauchySeq_iff.mp hg (ε/4) (by positivity)
  refine ⟨max N M,?_⟩; intro j hj k hk
  have a := b j ((le_max_left ..).trans hj)
  have d := b k ((le_max_left ..).trans hk)
  have u := c j ((le_max_right ..).trans hj) k ((le_max_right ..).trans hk)
  rw [Real.dist_eq] at u ⊢
  rw [abs_sub_comm (f k)] at d
  linarith only [a,d,u,abs_sub_le (f j) (g j) (f k),abs_sub_le (g j) (g k) (f k),ep]
end LatticeExpectationErrors

end

section
namespace LatticeGatedKernelLimit
open Filter Set LatticeWalkGreen LatticePairedExpectation LatticePolarBoxes LatticeGatedPolynomials
open LatticeNormalizedKernel (kernel lattice)
open LatticeRectangleIntegral (compatible)
open LatticeCanonicalHarmonics (normalized)
open scoped Topology
lemma continuous_unpack : Continuous unpack := by unfold unpack; fun_prop
noncomputable def onBox {m : ℕ} (mp : 0 < m) : C(box m,ℝ) :=
  ⟨fun z => LatticePolarKernel.value (unpack z.val),continuous_iff_continuousAt.mpr (fun z =>
    (LatticePolarKernel.cont (allowed mp z.prop).1 (allowed mp z.prop).2).comp (f:=fun t : box m => unpack t.val)
      (continuous_unpack.comp continuous_subtype_val).continuousAt)⟩
lemma uniform {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    {m : ℕ} (mp : 0 < m) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : Site, compatible (lattice u) → compatible (lattice v) → sample n u v ∈ box m →
      |kernel F G n u v-LatticePolarKernel.value (unpack (sample n u v))| < ε := by
  have h := LatticePolarKernel.uniform hf hg (unpack '' box m) ((compact_box m).image continuous_unpack)
    (fun _ ⟨z,hz,e⟩ => e ▸ allowed mp hz) ep
  filter_upwards [h] with n hn
  intro u v hu hv hz
  exact hn u v (LatticeInteriorGlue.diff_per hu hv) ⟨_,hz,rfl⟩
noncomputable def weight (m n : ℕ) (u v : Site) := gate (windows m) (sample n u v)
theorem converges {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) {m : ℕ} (mp : 0 < m) :
    ∃ L : ℝ,Tendsto (fun n => E F G n (fun u v => weight m n u v*kernel F G n u v)) atTop (𝓝 L) := by
  apply LatticeExpectationErrors.approx; intro ε ep
  have half : 0 < ε/2 := by positivity
  obtain ⟨p,near⟩ := LatticeProductApproximation.polynomial (box m) (compact_box m) (onBox mp) half
  let test (n : ℕ) (u v : Site) := weight m n u v*MvPolynomial.eval (fun i => clamp m (sample n u v i)) p
  obtain ⟨L,lim⟩ := LatticeCutoffGate.polynomial fp hf gp hg (windows m) (fun _ => clamp m) (LatticeCutoffGate.radial_window m) (LatticeCutoffGate.radial_window m) p
  refine ⟨fun n => E F G n (test n),lim.cauchySeq,?_⟩
  filter_upwards [uniform hf hg mp half] with n hn
  apply (LatticeExpectationErrors.abs_difference fp gp n _ _ (fun _ _ => ε) ?_).trans
  · exact (LatticeExpectationErrors.constant fp hf gp hg n ε).le
  intro u v hu hv
  by_cases zero : weight m n u v=0
  · simp [test,zero,ep.le]
  have hz := support mp zero
  have cl : (fun i => clamp m (sample n u v i))=sample n u v := funext (clamp_eq hz)
  have a := hn u v hu hv hz
  have b := near ⟨_,hz⟩
  change |MvPolynomial.eval (sample n u v) p-LatticePolarKernel.value (unpack (sample n u v))| < ε/2 at b
  rw [abs_sub_comm] at b
  have d := abs_sub_le (kernel F G n u v) (LatticePolarKernel.value (unpack (sample n u v))) (MvPolynomial.eval (sample n u v) p)
  dsimp only [test]; rw [cl,←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ weight m n u v from (gate_bounds m _).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_bounds m _).2).trans (by linarith only [a,b,d])
end LatticeGatedKernelLimit

end

section
namespace LatticeIntegratedKernel
open Filter LatticeWalkGreen LatticePairedExpectation LatticeGatedPolynomials LatticePolarBoxes LatticeGatedKernelLimit
open LatticeEntranceCutoffs (cut)
open LatticeCanonicalHarmonics (normalized)
open LatticeNormalizedKernel (kernel)
open scoped Topology
noncomputable def mass (m : ℕ) := average (cut false m) (cut true m)*average (cut false m) (cut true m)
lemma mass_one : Tendsto mass atTop (𝓝 1) := by
  unfold mass
  simpa only [one_mul] using LatticeEntranceCutoffs.full.mul LatticeEntranceCutoffs.full
lemma weight_limit {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) (m : ℕ) :
    Tendsto (fun n => E F G n (weight m n)) atTop (𝓝 (mass m)) := LatticeCutoffGate.products fp hf gp hg (windows m) (LatticeCutoffGate.radial_window m) (LatticeCutoffGate.radial_window m)
theorem converges {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) :
    ∃ L : ℝ,Tendsto (fun n => E F G n (kernel F G n)) atTop (𝓝 L) := by
  obtain ⟨M,mp,bound⟩ := LatticeNormalizedKernel.bounded fp hf gp hg
  apply LatticeExpectationErrors.approx; intro ε ep
  have d : Tendsto (fun m => M*(1-mass m)) atTop (𝓝 0) := by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub mass_one).const_mul M
  obtain ⟨m,hε,hm⟩ := ((d.eventually_lt_const ep).and (eventually_ge_atTop 1)).exists
  obtain ⟨L,lim⟩ := LatticeGatedKernelLimit.converges fp hf gp hg hm
  refine ⟨_,lim.cauchySeq,?_⟩
  have w := ((tendsto_const_nhds (x:=(1:ℝ))).sub (weight_limit fp hf gp hg m)).const_mul M
  filter_upwards [w.eventually_lt_const hε,eventually_ge_atTop 2] with n hn n2
  have err := LatticeExpectationErrors.abs_difference fp gp n (kernel F G n) (fun u v => weight m n u v*kernel F G n u v)
    (fun u v => M*(1-weight m n u v)) (fun u v _ _ => by
      have le := (gate_bounds m (sample n u v)).2
      change weight m n u v ≤ 1 at le
      rw [←one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr le),mul_comm]
      exact mul_le_mul_of_nonneg_right (bound n n2 u v) (sub_nonneg.mpr le))
  rw [LatticePairedExpectation.scale,LatticeExpectationErrors.sub,unit fp hf gp hg] at err
  exact err.trans hn.le
end LatticeIntegratedKernel

end

section
namespace LatticePositiveReturnLimit
open Filter Set LatticeWalkGreen LatticePairedExpectation LatticeGatedPolynomials LatticePolarBoxes LatticeGatedKernelLimit LatticeIntegratedKernel
open LatticeCanonicalHarmonics (normalized)
open LatticeNormalizedKernel (kernel lattice)
open scoped Topology
lemma minimum {m : ℕ} (mp : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ box m,c ≤ LatticePolarKernel.value (unpack z) := by
  by_cases ne : (box m).Nonempty
  · have h : ContinuousOn (fun z => LatticePolarKernel.value (unpack z)) (box m) := fun z hz =>
      ((LatticePolarKernel.cont (allowed mp hz).1 (allowed mp hz).2).comp continuous_unpack.continuousAt).continuousWithinAt
    obtain ⟨z,hz,low⟩ := (compact_box m).exists_isMinOn ne h
    exact ⟨_,LatticePolarKernel.pos (allowed mp hz).1 (allowed mp hz).2,fun _ hy => low hy⟩
  · exact ⟨1,one_pos,fun z hz => False.elim (ne ⟨z,hz⟩)⟩
theorem positive {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) :
    ∃ L : ℝ,0 < L ∧ Tendsto (fun n => E F G n (kernel F G n)) atTop (𝓝 L) := by
  obtain ⟨L,lim⟩ := LatticeIntegratedKernel.converges fp hf gp hg
  obtain ⟨m,hm,mp⟩ := ((mass_one.eventually_const_lt zero_lt_one).and (eventually_ge_atTop 1)).exists
  obtain ⟨c,cp,minimal⟩ := minimum mp
  have half : 0 < c/2 := by positivity
  have lo : ∀ᶠ n : ℕ in atTop,(c/2)*E F G n (weight m n) ≤ E F G n (kernel F G n) := by
    filter_upwards [uniform hf hg mp half] with n hn
    rw [←LatticePairedExpectation.scale]
    apply monotone fp gp; intro u v hu hv
    by_cases zero : weight m n u v=0
    · rw [zero,mul_zero]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (LatticeKernelEndpointGradient.bounds false n (lattice u) (lattice v)).1) (mul_pos (fp _) (gp _)).le
    have hz := support mp zero
    have h := (abs_lt.mp (hn u v hu hv hz)).1
    have q := minimal _ hz
    exact (mul_le_of_le_one_right half.le (gate_bounds m _).2).trans (by linarith only [h,q])
  have order := le_of_tendsto_of_tendsto ((weight_limit fp hf gp hg m).const_mul (c/2)) lim lo
  exact ⟨L,(mul_pos half hm).trans_le order,lim⟩
end LatticePositiveReturnLimit

end

section
namespace LatticeMarkedBlocks
open LatticeWordSlacks LatticeWordExpectation LatticeExcursionSplit
abbrev Blocks := List Word
def loopWord : Word := [0,1,2,2]
def hit (u : Word) : ℝ := if u=loopWord then 1 else 0
def hits (v : Blocks) : ℝ := (v.map hit).sum
noncomputable def bulk : ℕ → (Blocks → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => avg 4 (fun u => bulk n (fun v => f (u::v)))
noncomputable def P (n : ℕ) := (OMA.S_oeis_a361190.a n:ℝ)/64^n
private theorem aplus (n : ℕ) (f g : Word → ℝ) : avg n (fun w => f w+g w)=avg n f+avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem plus (n : ℕ) (f g : Blocks → ℝ) : bulk n (fun v => f v+g v)=bulk n f+bulk n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [bulk,ih,aplus]

theorem times (n : ℕ) (c : ℝ) (f : Blocks → ℝ) : bulk n (fun v => c*f v)=c*bulk n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [bulk,ih,scale]

theorem monotone (n : ℕ) {f g : Blocks → ℝ} (h : ∀ v,f v ≤ g v) : bulk n f ≤ bulk n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact mono 4 (fun _ _ => ih (fun _ => h _))

theorem flatten (n : ℕ) (f : Word → ℝ) : bulk n (fun v => f v.flatten)=avg (4*n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1)=4+4*n by omega,append]
    simp only [bulk,List.flatten_cons]
    congr 1; funext u; exact ih (fun w => f (u++w))

theorem one_hit (f : Word → ℝ) : avg 4 (fun u => hit u*f u) = (1/64)*f loopWord := by
  norm_num [avg,hit,loopWord,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring

theorem deletion_kept (x z : Point) (u v : Word) : LatticeBridgeSplit.kept x z (u++(loopWord++v))=LatticeBridgeSplit.kept x z (u++v) := by
  classical
  have z : shift loopWord=0 := by decide
  have valid (x : Point) (hx : good x) : legal x loopWord := by
    intro k hk
    change k ≤ 4 at hk
    obtain ⟨a,b⟩ := x
    obtain ⟨ha,hb⟩ := hx
    interval_cases k <;> norm_num [loopWord,shift,good,List.count_cons] <;> omega
  have pre : legal x u → good (x+shift u) := fun h => by simpa using h u.length le_rfl
  unfold LatticeBridgeSplit.kept
  simp only [legal_append,shift_append,z,zero_add,add_zero]
  by_cases p : legal x u
  · have ok : legal (x+shift u) loopWord := valid _ (by simpa using pre p)
    simp [p,ok]
  · simp [p]

theorem deletion (u v : Word) : event (u++(loopWord++v))=event (u++v) :=
  deletion_kept 0 0 u v

theorem mark (F : Word → ℝ) (stable : ∀ u v,F (u++(loopWord++v))=F (u++v)) (n : ℕ) (p : Word) :
    bulk (n+1) (fun v => hits v*F (p++v.flatten)) =
    ((n:ℝ)+1)/64 * bulk n (fun v => F (p++v.flatten)) := by
  induction n generalizing p with
  | zero =>
    change avg 4 (fun u => hits [u]*F (p++[u].flatten))=_
    simp only [hits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    rw [one_hit]
    have e := stable p []
    simpa [bulk] using congrArg (fun x : ℝ => 1/64*x) e
  | succ n ih =>
    let f (u : Word) := bulk (n+1) (fun v => F ((p++u)++v.flatten))
    let g (u : Word) := bulk n (fun v => F ((p++u)++v.flatten))
    have split (u : Word) : bulk (n+1) (fun v => hits (u::v)*F (p++(u::v).flatten)) =
        hit u*f u+((n:ℝ)+1)/64*g u := by
      simp only [hits,List.map_cons,List.sum_cons,List.flatten_cons,add_mul,←List.append_assoc]
      change bulk (n+1) (fun v => hit u*F ((p++u)++v.flatten)+hits v*F ((p++u)++v.flatten))=_
      rw [plus,times,ih]
    change avg 4 (fun u => bulk (n+1) (fun v => hits (u::v)*F (p++(u::v).flatten)))=_
    simp_rw [split]; rw [aplus,one_hit,scale]
    have ef : f loopWord=bulk (n+1) (fun v => F (p++v.flatten)) := by
      dsimp [f]; simp only [List.append_assoc,stable]
    have eg : avg 4 g=bulk (n+1) (fun v => F (p++v.flatten)) := by
      simp only [bulk,List.flatten_cons,g,List.append_assoc]
    rw [ef,eg]; push_cast; ring

end LatticeMarkedBlocks

end

section
namespace LatticeReturnEntropy
open Real LatticeWordSlacks LatticeWordExpectation LatticeExcursionSplit LatticeMarkedBlocks

private theorem moment_step (t : ℝ) :
    avg 4 (fun u => Real.exp (t*hit u))=1+(Real.exp t-1)/64 := by
  norm_num [avg,hit,loopWord,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring

theorem moment (n : ℕ) (t : ℝ) :
    bulk n (fun v => Real.exp (t*hits v))=(1+(Real.exp t-1)/64)^n := by
  induction n with
  | zero => simp [bulk,hits]
  | succ n ih =>
    change avg 4 (fun u => bulk n (fun v => Real.exp (t*hits (u::v))))=_
    have h (u : Word) (v : Blocks) : Real.exp (t*hits (u::v))=Real.exp (t*hit u)*Real.exp (t*hits v) := by
      simp [hits,mul_add,Real.exp_add]
    simp_rw [h,times,ih]
    rw [show (fun u => Real.exp (t*hit u)*(1+(Real.exp t-1)/64)^n)=
      fun u => (1+(Real.exp t-1)/64)^n*Real.exp (t*hit u) by funext; ring,scale,moment_step,pow_succ]

private theorem moment_bound (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    bulk n (fun v => Real.exp (t*hits v)) ≤ Real.exp (n*(t/64+t^2)) := by
  have e := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  have f := Real.add_one_le_exp (t/64+t^2)
  have nn : 0 ≤ 1+(Real.exp t-1)/64 := by linarith [Real.exp_pos t]
  rw [moment,Real.exp_nat_mul]
  exact pow_le_pow_left₀ nn (by nlinarith [sq_nonneg t]) n

theorem test_entropy (F : Word → ℝ) (stable : ∀ u v,F (u++(loopWord++v))=F (u++v))
    (binary : ∀ w,F w=1 ∨ F w=0) (P : ℕ → ℝ) (law : ∀ n,avg (4*n) F=P n) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) (hp : 0 < P (n+1)) :
    t*((n+1:ℕ):ℝ)*((P n/P (n+1)-1)/64) ≤ ((n+1:ℕ):ℝ)*t^2-Real.log (P (n+1)) := by
  let N := n+1
  let R := P N
  let M := (N:ℝ)/64*P n/R
  have hmark : bulk N (fun v => hits v*F v.flatten)=M*R := by
    have mark := LatticeMarkedBlocks.mark F stable n []
    simp only [List.nil_append,flatten,law] at mark
    rw [mark]; dsimp [M,R,N]; push_cast; field_simp [hp.ne']
  have prob : bulk N (fun v => F v.flatten)=R := by rw [flatten,law]
  have bound (v : Blocks) : (1-t*M)*F v.flatten+t*(hits v*F v.flatten) ≤
      Real.exp (-t*M)*Real.exp (t*hits v) := by
    rw [←Real.exp_add]; rcases binary v.flatten with yes|no
    · simp only [yes,mul_one]; linarith only [Real.add_one_le_exp (-t*M+t*hits v)]
    · simp [no,le_of_lt (Real.exp_pos _)]
  have j := monotone N bound
  rw [plus,times,times,times,hmark,prob] at j
  have jm : R ≤ Real.exp (-t*M)*Real.exp (N*(t/64+t^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (moment_bound N ht) (Real.exp_pos _).le)
    linarith only [j]
  rw [←Real.exp_add] at jm
  have l := Real.log_le_log hp jm
  rw [Real.log_exp] at l
  have id : M=(N:ℝ)*(P n/P N)/64 := by dsimp [M,R]; ring
  rw [id] at l
  change t*(N:ℝ)*((P n/P N-1)/64) ≤ (N:ℝ)*t^2-Real.log R
  change Real.log R ≤ _ at l
  linarith only [l]

theorem entropy (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) (hp : 0 < P (n+1)) :
    t*((n+1:ℕ):ℝ)*((P n/P (n+1)-1)/64) ≤ ((n+1:ℕ):ℝ)*t^2-Real.log (P (n+1)) :=
  test_entropy event deletion (fun w => by unfold event; split <;> simp) P mass n ht hp
end LatticeReturnEntropy

end

section
namespace LatticeTemporalRate
open Filter Real LatticeMarkedBlocks LatticeReturnEntropy LatticeHarmonicProfile
open OMA.S_oeis_a361190
open scoped Topology

noncomputable def width (N : ℕ) := Real.sqrt (6*Real.log N/(N:ℝ))

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have lim : Tendsto (fun N : ℕ => Real.log N/(N:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (lim.const_mul 6).sqrt
  change Tendsto (fun n : ℕ => Real.sqrt (6*Real.log n/(n:ℝ))) atTop (𝓝 0)
  simpa only [mul_div_assoc,mul_zero,Real.sqrt_zero] using h

theorem bound_of_entropy (P : ℕ → ℝ) (size : ∀ᶠ N : ℕ in atTop,0 < P N ∧ -Real.log (P N) ≤ 6*Real.log N)
    (est : ∀ (n : ℕ) {t : ℝ}, |t| ≤ 1 → 0 < P (n+1) →
      t*((n+1:ℕ):ℝ)*((P n/P (n+1)-1)/64) ≤ ((n+1:ℕ):ℝ)*t^2-Real.log (P (n+1))) : ∀ᶠ n : ℕ in atTop, |P n/P (n+1)-1| ≤ 128*width (n+1) := by
  have ready := (tendsto_add_atTop_nat 1).eventually size
  have cut := (width_zero.comp (tendsto_add_atTop_nat 1)).eventually_lt_const zero_lt_one
  filter_upwards [ready,cut,eventually_ge_atTop 1] with n he cut n1
  let N := n+1
  let s := width N
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have lp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by dsimp [N]; omega))
  have sp : 0 < s := by dsimp [s,width]; positivity
  have ss : s^2 = 6*Real.log N/N := Real.sq_sqrt (by positivity)
  have eq := (eq_div_iff np.ne').mp ss
  have h1 := est n (t:=s) (by rw [abs_of_pos sp]; exact le_of_lt cut) he.1
  have h2 := est n (t:= -s) (by rw [abs_neg,abs_of_pos sp]; exact le_of_lt cut) he.1
  apply abs_le.mpr
  have h : -Real.log (P N) ≤ 6*Real.log N := he.2
  change s*(N:ℝ)*((P n/P N-1)/64) ≤ (N:ℝ)*s^2-Real.log (P N) at h1
  change (-s)*(N:ℝ)*((P n/P N-1)/64) ≤ (N:ℝ)*(-s)^2-Real.log (P N) at h2
  constructor <;> apply (mul_le_mul_iff_right₀ (mul_pos sp np)).mp <;>
    dsimp only [Function.comp_apply] at * <;> nlinarith only [h1,h2,h,eq]

theorem ratio_of_bound (P : ℕ → ℝ)
    (backward_bound : ∀ᶠ n : ℕ in atTop, |P n/P (n+1)-1| ≤ 128*width (n+1)) : Tendsto (fun n => P n/P (n+1)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have tiny : Tendsto (fun n => 128*width (n+1)) atTop (𝓝 0) := by
    simpa using (width_zero.comp (tendsto_add_atTop_nat 1)).const_mul 128
  filter_upwards [backward_bound,tiny.eventually_lt_const ep] with n h u
  exact h.trans_lt u

end LatticeTemporalRate

end

section
namespace LatticeReturnRatioFromThirds
open Filter Real LatticeHarmonicProfile LatticeMarkedBlocks LatticeWordExpectation LatticeExcursionSplit
open scoped Topology
lemma insert_loop (n : ℕ) : P n/64 ≤ P (n+1) := by
  let f (u : LatticeWordSlacks.Word) := avg (4*n) (fun v => event (u++v))
  have loop : f loopWord=P n := by
    have id (v : LatticeWordSlacks.Word) : event (loopWord++v)=event v := by simpa using deletion [] v
    simpa only [f,id,P] using mass n
  have nonneg (u) : 0 ≤ f u := by
    have e := LatticeWordExpectation.mono (n:=4*n) (f:=fun _ => 0) (g:=fun v => event (u++v)) (fun v _ => by unfold event; split <;> norm_num)
    simpa [LatticeWallExit.constant,f] using e
  have le := LatticeWordExpectation.mono (n:=4) (f:=fun u => hit u*f u) (g:=f) (fun u _ => by
    by_cases eq : u=loopWord <;> simp [hit,eq,nonneg])
  rw [one_hit,loop] at le
  have e : avg 4 f=P (n+1) := by rw [P,←mass,show 4*(n+1)=4+4*n by omega,append]
  linarith only [le,e]
lemma lower (n : ℕ) : P (3*(n/3))/4096 ≤ P n := by
  let k := 3*(n/3)
  have e0 : 0 ≤ P k := by unfold P; positivity
  have e1 := insert_loop k
  have e2 := insert_loop (k+1)
  rcases (show n=k ∨ n=k+1 ∨ n=k+1+1 by dsimp [k]; omega) with e|e|e <;>
    change P k/4096 ≤ P n <;> rw [e] <;> linarith
theorem size {c : ℝ} (cp : 0 < c)
    (lim : Tendsto (fun n : ℕ => ((3*n:ℕ):ℝ)^(1+order)*P (3*n)) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,0 < P n ∧ -log (P n) ≤ 6*log n := by
  have inc : Tendsto (fun n : ℕ => ((3*n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n h => by omega)))
  have powGrow := (tendsto_rpow_atTop (show 0 < 5-order by linarith [order_bounds.2])).comp inc
  have block : ∀ᶠ n : ℕ in atTop,4096 ≤ ((3*n:ℕ):ℝ)^(6:ℝ)*P (3*n) := by
    filter_upwards [powGrow.eventually_ge_atTop (4096/(c/2)),lim.eventually_const_lt (half_lt_self cp),eventually_ge_atTop 1] with n h k hn
    have np : 0 < ((3*n:ℕ):ℝ) := by exact_mod_cast (show 0 < 3*n by omega)
    have e : ((3*n:ℕ):ℝ)^(5-order)*((3*n:ℕ):ℝ)^(1+order)=((3*n:ℕ):ℝ)^(6:ℝ) := by rw [←Real.rpow_add np]; congr 1; ring
    rw [←e,mul_assoc]
    exact (div_le_iff₀ (half_pos cp)).mp h |>.trans (mul_le_mul_of_nonneg_left k.le (Real.rpow_nonneg np.le _))
  have grow : Tendsto (fun n : ℕ => n/3) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop (3*b)).mono (fun n h => by omega))
  filter_upwards [grow.eventually block,eventually_ge_atTop 1] with n h hn
  let j := 3*(n/3)
  have jp : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by dsimp [j]; omega)
  have nonneg : 0 ≤ P j := by unfold P; positivity
  have a := mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg j) jp (by norm_num : (0:ℝ) ≤ 6)) (lower n)
    (div_nonneg nonneg (by norm_num)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  change 4096 ≤ (j:ℝ)^(6:ℝ)*P j at h
  have b : 1 ≤ (n:ℝ)^(6:ℝ)*P n := by linarith only [a,h]
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < P n := by by_contra! neg; linarith only [b,mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg np.le (6:ℝ)) neg]
  have logb := Real.log_le_log zero_lt_one b
  rw [Real.log_one,Real.log_mul (Real.rpow_pos_of_pos np _).ne' pp.ne',Real.log_rpow np] at logb
  exact ⟨pp,by linarith⟩
end LatticeReturnRatioFromThirds

end

section
namespace LatticeThirdsInterpolation
open Filter Real LatticeHarmonicProfile LatticeMarkedBlocks
open scoped Topology
noncomputable def Q (n : ℕ) := (n:ℝ)^(1+order)*P n
abbrev Size := ∀ᶠ n : ℕ in atTop,0 < P n ∧ -log (P n) ≤ 6*log n
lemma backward (size : Size) : Tendsto (fun n => Q n/Q (n+1)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const (p:=1+order) (Or.inl one_ne_zero)
  have lim := h.mul (LatticeTemporalRate.ratio_of_bound P (LatticeTemporalRate.bound_of_entropy P size LatticeReturnEntropy.entropy))
  simpa only [Q,Nat.cast_add,Nat.cast_one,mul_div_mul_comm,←Real.div_rpow (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ (_:ℕ)+1),Real.one_rpow,one_mul] using lim
lemma positive (size : Size) : ∀ᶠ n in atTop,0 < Q n := by
  filter_upwards [size,eventually_ge_atTop 1] with n hn h
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast h) _) hn.1
lemma next (size : Size) {φ : ℕ → ℕ} (go : Tendsto φ atTop atTop) {L : ℝ} (lim : Tendsto (fun n => Q (φ n)) atTop (𝓝 L)) :
    Tendsto (fun n => Q (φ n+1)) atTop (𝓝 L) := by
  have a := lim.div ((backward size).comp go) one_ne_zero
  apply (show Tendsto (fun n => Q (φ n)/(Q (φ n)/Q (φ n+1))) atTop (𝓝 L) by simpa only [Pi.div_apply,Function.comp_apply,div_one,Pi.div_def,Function.comp_def] using a).congr'
  filter_upwards [go.eventually (positive size)] with n hn
  field_simp [hn.ne']
theorem all_indices {L : ℝ} (lp : 0 < L) (lim : Tendsto (fun n : ℕ => Q (3*n)) atTop (𝓝 L)) :
    Tendsto Q atTop (𝓝 L) := by
  have a : Tendsto (fun n : ℕ => 3*n) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n h => by omega))
  have b : Tendsto (fun n : ℕ => 3*n+1) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n h => by omega))
  have size := LatticeReturnRatioFromThirds.size lp lim
  have l1 := next size a lim
  have l2 := next size b l1
  apply Metric.tendsto_nhds.mpr; intro ε ep
  obtain ⟨N,h⟩ := eventually_atTop.mp (((Metric.tendsto_nhds.mp lim ε ep).and (Metric.tendsto_nhds.mp l1 ε ep)).and (Metric.tendsto_nhds.mp l2 ε ep))
  filter_upwards [eventually_ge_atTop (3*N)] with n hn
  obtain ⟨⟨h0,h1⟩,h2⟩ := h (n/3) (by omega)
  rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+1+1 by omega) with e|e|e
  · simpa only [←e] using h0
  · simpa only [←e] using h1
  · simpa only [←e] using h2
end LatticeThirdsInterpolation

end

section
namespace LatticeShortA361190
open Real Filter LatticeWalkGreen LatticeHarmonicProfile LatticeThirdsInterpolation LatticeMarkedBlocks
open OMA.S_oeis_a361190
open scoped Topology
theorem normalized_limit : ∃ c : ℝ,0 < c ∧ Tendsto Q atTop (𝓝 c) := by
  obtain ⟨F,fp,ff,fd,_⟩ := LatticeDiscreteProfile.positive_harmonic
  have hf : LatticeCanonicalHarmonics.normalized false F := ⟨ff,fd⟩
  obtain ⟨G,gp,gg,bd,_⟩ := LatticeDualPositive.positive_reverse
  obtain ⟨L,lp,lim⟩ := LatticePositiveReturnLimit.positive fp hf gp ⟨gg,bd⟩
  let d := (3:ℝ)^(1+order)*(F (0,0)*G (0,0))
  have dp : 0 < d := by dsimp [d]; positivity [fp (0,0),gp (0,0)]
  refine ⟨d*L,mul_pos dp lp,all_indices (mul_pos dp lp) ((lim.const_mul d).congr ?_)⟩
  intro n; unfold LatticePairedExpectation.E
  rw [LatticeHarmonicJoin.identity fp gp]
  change d*((n:ℝ)^(1+order)*LatticeDualKernel.transition false 0 0 (12*n)/(F (0,0)*G (0,0)))=Q (3*n)
  rw [show 12*n=4*(3*n) by omega,LatticeFiniteReturn.registered]
  simp only [Q,P,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg _),d]
  field_simp [(fp (0,0)).ne',(gp (0,0)).ne']
theorem solution : ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => c * (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))) := by
  obtain ⟨c,cp,h⟩ := normalized_limit
  refine ⟨c,?_⟩; change Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => c*2^(6*n)/(n:ℝ)^(1+order))
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · apply (show Tendsto (fun n => Q n/c) atTop (𝓝 1) by simpa [cp.ne'] using h.div_const c).congr
    intro n; dsimp [Q,P]; rw [pow_mul,show (2:ℝ)^6=64 by norm_num]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (div_pos (mul_pos cp (by positivity)) (Real.rpow_pos_of_pos np _)).ne'
theorem h2_equiv : ∃ c : ℝ, 0 < c ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n))
      (fun n : ℕ => c / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))) := by
  obtain ⟨c, cp, h⟩ := normalized_limit
  refine ⟨c, cp, ?_⟩
  change Asymptotics.IsEquivalent atTop
    (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ (6 * n))
    (fun n : ℕ => c / (n : ℝ) ^ (1 + order))
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · apply (show Tendsto (fun n => Q n / c) atTop (𝓝 1) by simpa [cp.ne'] using h.div_const c).congr
    intro n; dsimp [Q, P]; rw [pow_mul, show (2 : ℝ) ^ 6 = 64 by norm_num]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_pos cp (Real.rpow_pos_of_pos np _)).ne'

end LatticeShortA361190
end

namespace A361190H1

-- Step oeis-a361190.R1.H1: every excursion of length 4n has tilted weight 2^(-6n).

open OMA.S_oeis_a361190

theorem oeis_a361190_R1_H1_weight {n : ℕ} (w : Fin (4 * n) → Fin 3) (h : pos w (4 * n) = (0, 0)) :
    ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i) = 1 / (2 : ℝ) ^ (6 * n) := by
  have he : ∀ c : Fin 3, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) c =
      (1 / 2 : ℝ) ^ ((![2, 2, 1] : Fin 3 → ℕ) c) := by
    intro c; fin_cases c <;> norm_num
  have hs : ∀ c : Fin 3, 2 * (((![2, 2, 1] : Fin 3 → ℕ) c : ℕ) : ℤ) = 3 + (step c).1 := by
    intro c; fin_cases c <;> simp [step]
  have hpos : pos w (4 * n) = ∑ i, step (w i) := by
    unfold pos
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  have hsum : ∑ i, ((![2, 2, 1] : Fin 3 → ℕ) (w i)) = 6 * n := by
    have h1 : (∑ i, step (w i)).1 = 0 := by rw [← hpos, h]
    rw [Prod.fst_sum] at h1
    have h2 : (2 : ℤ) * ∑ i, (((![2, 2, 1] : Fin 3 → ℕ) (w i) : ℕ) : ℤ) =
        ∑ i, (3 + (step (w i)).1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hs (w i))
    rw [Finset.sum_add_distrib, h1] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      add_zero] at h2
    have h3 : (2 : ℤ) * ((∑ i, ((![2, 2, 1] : Fin 3 → ℕ) (w i)) : ℕ) : ℤ) = 2 * (6 * n) := by
      push_cast at h2 ⊢
      rw [h2]; ring
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h3)
  simp_rw [he]
  rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [div_pow, one_pow]

theorem a361190_h1 : OMA.R_oeis_a361190_R1.H1 := by
  intro n
  rw [Finset.sum_congr rfl (fun w hw => oeis_a361190_R1_H1_weight w (Finset.mem_filter.mp hw).2.2)]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [a]
  ring

end A361190H1

theorem OMA.solution : OMA.R_oeis_a361190_R1.H2 := by
  obtain ⟨c, hc, hasym⟩ := LatticeShortA361190.h2_equiv
  refine ⟨c, hc, ?_⟩
  have h1 : (fun n : ℕ =>
      (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
          (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
          OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum (fun w =>
          ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i))) =ᶠ[Filter.atTop]
      fun n : ℕ => (OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n) :=
    Filter.Eventually.of_forall A361190H1.a361190_h1
  exact hasym.congr_left h1.symm
