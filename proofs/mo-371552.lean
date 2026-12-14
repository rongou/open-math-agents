import OMAStatements.S_mo_371552
import Mathlib
open OMA.S_mo_371552
open scoped ContDiff
namespace CE
noncomputable section
def s (x : ℝ) := x*(1-x)
def H (x : ℝ) := 1+s x+3*(s x)^2
def d (x : ℝ) := s x * H x
def v (x : ℝ) := (1-2*x)*(1+2*s x+9*(s x)^2)
def a (x : ℝ) := 6*s x-90*(s x)^2
def b (x : ℝ) := (-96-18*s x)/(6*(H x)^2)
def w (x u : ℝ) := 20*(u-x)
def g (x u : ℝ) := 1 + b x*(w x u-d x)
def F (x u p : ℝ) := (20*(p-1))^2 + 6*(w x u * g x u)^2
def Y (x : ℝ) := x + d x/20
lemma hH (x : ℝ) : H x ≠ 0 := by unfold H; nlinarith [sq_nonneg (s x + 1/2),sq_nonneg (s x)]
lemma hs (x : ℝ) : HasDerivAt s (1-2*x) x := by
  have h : HasDerivAt s _ x := (hasDerivAt_id x).fun_mul ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id x))
  convert h using 1 <;> dsimp <;> ring
lemma hd (x : ℝ) : HasDerivAt d (v x) x := by
  have h : HasDerivAt d _ x := (hs x).fun_mul (((hasDerivAt_const x 1).fun_add (hs x)).fun_add (((hs x).fun_pow 2).const_mul 3))
  convert h using 1 <;> dsimp [v,H] <;> ring
lemma hv (x : ℝ) : HasDerivAt v (a x) x := by
  have h : HasDerivAt v _ x := ((hasDerivAt_const x 1).fun_sub ((hasDerivAt_id x).const_mul 2)).fun_mul (((hasDerivAt_const x 1).fun_add ((hs x).const_mul 2)).fun_add (((hs x).fun_pow 2).const_mul 9))
  convert h using 1 <;> dsimp [s,a] <;> ring
lemma hY (x : ℝ) : HasDerivAt Y (1+v x/20) x := (hasDerivAt_id x).fun_add ((hd x).div_const 20)
lemma hp (x u p : ℝ) : deriv (F x u) p = 800*(p-1) := by
  have h : HasDerivAt (F x u) _ p := (((((hasDerivAt_id p).sub_const 1).const_mul 20).fun_pow 2).add_const (6*(w x u*g x u)^2))
  rw [h.deriv]; dsimp; ring
lemma hu (x u p : ℝ) : deriv (fun t => F x t p) u = 240*(w x u*g x u)*(g x u+w x u*b x) := by
  have hw : HasDerivAt (w x) _ u := ((hasDerivAt_id u).sub_const x).const_mul 20
  have hg : HasDerivAt (g x) _ u := (((hw.sub_const (d x)).const_mul (b x)).const_add 1)
  have h : HasDerivAt (fun t => F x t p) _ u := ((((hw.fun_mul hg).fun_pow 2).const_mul 6).const_add ((20*(p-1))^2))
  rw [h.deriv]; dsimp; ring
lemma force (x : ℝ) : a x = 6*d x*(1+d x*b x) := by
  unfold a b d; field_simp [hH x]; unfold H; ring
lemma admI : Adm id := by refine ⟨contDiff_id,rfl,rfl,?_⟩; simp
lemma admY : Adm Y := by
  refine ⟨by unfold Y d H s; fun_prop, by norm_num [Y,d,H,s], by norm_num [Y,d,H,s], ?_⟩
  intro x hx
  rw [(hY x).deriv]; have h0 := hx.1; have h1 := hx.2
  have hs0 : 0 ≤ s x := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hs1 : s x ≤ 1/4 := by unfold s; nlinarith [sq_nonneg (x-1/2)]
  unfold v; nlinarith [mul_nonneg (show 0 ≤ 2-2*x by linarith) (show 0 ≤ 1+2*s x+9*s x^2 by positivity), mul_nonneg hs0 (sub_nonneg.mpr hs1)]
lemma elY : EL F Y := by
  intro x hx; simp only [hp, hu, (hY _).deriv]
  have hfun : (fun t => 800*(1+v t/20-1)) = (fun t => 40*v t) := by funext t; ring
  rw [hfun, ((hv x).const_mul 40).deriv,force]; unfold g w Y; ring
end
end CE
open CE
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371552.main) := by
  intro h
  have hsm : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ => F t.1 t.2.1 t.2.2) := by unfold F g w b d H s; fun_prop (disch := intros; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hH _)))
  have hc : ∀ x u, ConvexOn ℝ Set.univ (F x u) := by
    intro x u; refine ⟨convex_univ, ?_⟩; intro p hp q hq i j hi hj hij
    simp only [smul_eq_mul]; unfold F; rw [show j = 1-i by linarith]; nlinarith [mul_nonneg (mul_nonneg hi (show 0 ≤ 1-i by linarith)) (sq_nonneg (20*(p-q)))]
  have hco : ∀ x u p, 1*p^2-800 ≤ F x u p := by intro x u p; unfold F; nlinarith [sq_nonneg (p-2),sq_nonneg (w x u*g x u)]
  have hmin : ∀ z, Adm z → integralAction F id ≤ integralAction F z := by
    intro z hz; have hz0 : integralAction F id = 0 := by simp [integralAction,F,w]
    rw [hz0]; apply intervalIntegral.integral_nonneg (by norm_num); intro x hx; unfold F; positivity
  have heq := (h F hsm hc ⟨1,by norm_num,800,hco⟩ id admI hmin).2 Y admY elY (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  norm_num [Y,d,H,s] at heq
