import OMAStatements.S_mo_514729
import Mathlib

-- Credit: @manolosake

namespace EntropyRegular
open OMA.S_mo_514729 Set
open scoped BigOperators ContDiff

private lemma atom_zero : ((∀ x : ℝ, (fun _ => 0) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun _ => 0) x) := Or.inl (fun _ => rfl)

private lemma atom_add {f g : ℝ → ℝ} (hf : ((∀ x : ℝ, f x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < f x)) (hg : ((∀ x : ℝ, g x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < g x)) :
    ((∀ x : ℝ, (fun x => f x + g x) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun x => f x + g x) x) := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact Or.inl (fun x => by simp [hf x, hg x])
  · exact Or.inr (fun x hx => by simpa [hf x] using hg x hx)
  · exact Or.inr (fun x hx => by simpa [hg x] using hf x hx)
  · exact Or.inr (fun x hx => add_pos (hf x hx) (hg x hx))

private lemma atom_mul {f g : ℝ → ℝ} (hf : ((∀ x : ℝ, f x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < f x)) (hg : ((∀ x : ℝ, g x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < g x)) :
    ((∀ x : ℝ, (fun x => f x * g x) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun x => f x * g x) x) := by
  rcases hf with hf | hf
  · exact Or.inl (fun x => by simp [hf x])
  rcases hg with hg | hg
  · exact Or.inl (fun x => by simp [hg x])
  exact Or.inr (fun x hx => mul_pos (hf x hx) (hg x hx))

lemma mass_zero_or_positive (a : ℕ → ℕ) (n i : ℕ) :
    (∀ p, mass a p n i = 0) ∨ ∀ p ∈ Ioo (0 : ℝ) 1, 0 < mass a p n i := by
  change ((∀ x : ℝ, (fun p => mass a p n i) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun p => mass a p n i) x)
  have hp : ((∀ x : ℝ, (fun p => p) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun p => p) x) := Or.inr (fun _ hx => hx.1)
  have hq : ((∀ x : ℝ, (fun p => 1-p) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun p => 1-p) x) := Or.inr (fun _ hx => sub_pos.mpr hx.2)
  induction n generalizing i with
  | zero =>
    by_cases hi : i=0
    · simpa [mass,hi] using hp
    by_cases hj : i=1
    · simpa [mass,hi,hj] using hq
    simpa [mass,hi,hj] using atom_zero
  | succ n ih =>
    simp only [mass]
    apply atom_add
    · apply atom_mul hp
      split <;> first | apply ih | exact atom_zero
    · apply atom_mul hq
      split <;> first | apply ih | exact atom_zero

lemma mass_smooth (a : ℕ → ℕ) (n i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p => mass a p n i) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i=0 <;> by_cases hj : i=1 <;> simp [mass,hi,hj] <;> fun_prop
  | succ n ih =>
    simp only [mass]
    split <;> split <;> fun_prop (disch := first | apply ih | assumption)

lemma continuous_entropy (a : ℕ → ℕ) (n : ℕ) : Continuous (entropy a n) := by
  unfold entropy
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_mul_log.comp (mass_smooth a n i 1).continuous

lemma smooth_entropy_at (a : ℕ → ℕ) (n : ℕ) (k : ℕ∞ω) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ k (entropy a n) p := by
  unfold entropy
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro i _
  rcases mass_zero_or_positive a n i with empty | pos
  · simpa only [empty, zero_mul] using (contDiffAt_const (c := (0:ℝ)) : ContDiffAt ℝ k (fun _ : ℝ => (0:ℝ)) p)
  · have smooth := (mass_smooth a n i k).contDiffAt (x := p)
    exact smooth.mul (smooth.log (pos p hp).ne')

/-- The finite recursive definition, including holes in its support, allows the
usual second-derivative criterion all the way to the closed interval. -/
lemma of_curvature (a : ℕ → ℕ) (n : ℕ)
    (h : ∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv (entropy a n)) p ≤ 0) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a n) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (continuous_entropy a n).continuousOn
  · rw [interior_Icc]
    exact fun x hx => ((smooth_entropy_at a n 1 hx).differentiableAt_one).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    exact (((smooth_entropy_at a n 2 hx).derivWithin (m:=1) (by norm_num)).differentiableAt_one).differentiableWithinAt
  · rw [interior_Icc]
    exact h

end EntropyRegular

-- Solver B. Sharp curvature bounds for collisions of two subset masks.
open Set
open scoped Topology
namespace SolverBPair
lemma Ld {x : ℝ} (hx : x≠0) :
  let L (x : ℝ) := x*Real.log x
  HasDerivAt L (Real.log x+1) x := by
  intro L
  apply ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)).congr_deriv
  field_simp <;> ring
lemma Qd {x : ℝ} (hx : x≠0) :
  let L (x : ℝ) := x*Real.log x
  let Q (x : ℝ) := x*L x
  HasDerivAt Q (x*(2*Real.log x+1)) x := by
  intro L Q
  apply ((hasDerivAt_id' x).mul (Ld hx)).congr_deriv
  ring
lemma Qdd {x : ℝ} (hx : x≠0) :
  HasDerivAt (fun y => y*(2*Real.log y+1)) (2*Real.log x+3) x := by
  apply ((hasDerivAt_id' x).mul (((Real.hasDerivAt_log hx).const_mul 2).add_const 1)).congr_deriv
  field_simp <;> ring
lemma arch (F G H : ℝ → ℝ) (cont : Continuous F) (zero : F 0=0) (half : F (1/2)=0)
    (d : ∀ x ∈ Ioo (0:ℝ) (1/2), HasDerivAt F (G x) x)
    (dd : ∀ x ∈ Ioo (0:ℝ) (1/2), HasDerivAt G (H x) x)
    (neg : ∀ x ∈ Ioo (0:ℝ) (1/2), H x≤0) {p : ℝ} (hp : p∈Icc (0:ℝ) (1/2)) :
  0 ≤ F p := by
  have ev (x : ℝ) (hx : x∈Ioo (0:ℝ) (1/2)) : deriv F =ᶠ[𝓝 x] G := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (d y hy).deriv
  have hdd (x : ℝ) (hx : x∈Ioo (0:ℝ) (1/2)) : HasDerivAt (deriv F) (H x) x :=
    (dd x hx).congr_of_eventuallyEq (ev x hx)
  have conc : ConcaveOn ℝ (Icc (0:ℝ) (1/2)) F := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) cont.continuousOn
    · rw [interior_Icc]
      exact fun x hx => (d x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hdd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      change deriv (deriv F) x≤0
      rw [(hdd x hx).deriv]
      exact neg x hx
  have left : (0:ℝ)∈Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have right : (1/2:ℝ)∈Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have A := conc.2 left right (show 0≤1-2*p by linarith [hp.2]) (show 0≤2*p by linarith [hp.1]) (by ring)
  simp only [smul_eq_mul,zero,half,mul_zero,add_zero,zero_add] at A
  convert A using 1 <;> congr 1 <;> ring
lemma log_comparisons {p : ℝ} (hp : p∈Icc (0:ℝ) (1/2)) :
  p*Real.log p ≤ (1-p)*Real.log (1-p) ∧
    (1-p)^2*Real.log (1-p) ≤ p^2*Real.log p := by
  let L (x : ℝ) := x*Real.log x
  let Q (x : ℝ) := x*L x
  have lc : Continuous L := Real.continuous_mul_log
  have qc : Continuous Q := continuous_id.mul lc
  have F : 0 ≤ L (1-p)-L p := by
    apply arch (fun x => L (1-x)-L x) (fun x => -(Real.log (1-x)+1)-(Real.log x+1))
      (fun x => (1-x)⁻¹-x⁻¹) ((lc.comp (continuous_const.sub continuous_id)).sub lc)
      (by norm_num [L]) (by norm_num) _ _ _ hp
    · intro x hx
      have q : 0 < 1-x := by linarith [hx.2]
      apply (((Ld q.ne').comp x ((hasDerivAt_id' x).const_sub 1)).sub (Ld hx.1.ne')).congr_deriv
      ring
    · intro x hx
      have q : 0 < 1-x := by linarith [hx.2]
      apply (((((Real.hasDerivAt_log q.ne').comp x ((hasDerivAt_id' x).const_sub 1)).add_const 1).neg).sub
        ((Real.hasDerivAt_log hx.1.ne').add_const 1)).congr_deriv
      ring
    · intro x hx
      have h : x ≤ 1-x := by linarith [hx.2]
      exact sub_nonpos.mpr (inv_anti₀ hx.1 h)
  have G : 0 ≤ Q p-Q (1-p) := by
    apply arch (fun x => Q x-Q (1-x))
      (fun x => x*(2*Real.log x+1)+(1-x)*(2*Real.log (1-x)+1))
      (fun x => 2*(Real.log x-Real.log (1-x))) (qc.sub (qc.comp (continuous_const.sub continuous_id)))
      (by norm_num [Q,L]) (by norm_num) _ _ _ hp
    · intro x hx
      have q : 0 < 1-x := by linarith [hx.2]
      apply ((Qd hx.1.ne').sub ((Qd q.ne').comp x ((hasDerivAt_id' x).const_sub 1))).congr_deriv
      ring
    · intro x hx
      have q : 0 < 1-x := by linarith [hx.2]
      apply ((Qdd hx.1.ne').add ((Qdd q.ne').comp x ((hasDerivAt_id' x).const_sub 1))).congr_deriv
      ring
    · intro x hx
      have h := Real.log_le_log hx.1 (show x≤1-x by linarith [hx.2])
      linarith
  dsimp only [Q,L] at F G
  constructor <;> nlinarith
end SolverBPair

open Set Real
namespace SolverBPair
lemma Gd (z : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  HasDerivAt G (G1 z) z := by
  intro G G1
  have c := Real.cosh_pos z
  have logd := ((Real.hasDerivAt_cosh z).const_mul 2).log (by positivity)
  apply (((Real.hasDerivAt_cosh z).mul logd).sub ((hasDerivAt_id' z).mul (Real.hasDerivAt_sinh z))).congr_deriv
  dsimp only [G1]
  field_simp [c.ne'] <;> ring
lemma G1d (z : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  HasDerivAt G1 (G z-(cosh z)⁻¹) z := by
  intro G G1
  have c := Real.cosh_pos z
  have logd := ((Real.hasDerivAt_cosh z).const_mul 2).log (by positivity)
  apply (((Real.hasDerivAt_sinh z).mul logd).sub ((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z))).congr_deriv
  dsimp only [G]
  field_simp [c.ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq z]
lemma G_signs {z : ℝ} (hz : 0 ≤ z) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  G1 z ≤ 0 ∧ 0 ≤ sinh z*G z+cosh z*G1 z := by
  intro G G1
  let c := cosh z
  let s := sinh z
  let p := (c-s)/(2*c)
  let q := (c+s)/(2*c)
  have cp : 0 < c := Real.cosh_pos z
  have sn : 0 ≤ s := Real.sinh_nonneg_iff.mpr hz
  have em : c-s=exp (-z) := Real.cosh_sub_sinh z
  have ep : c+s=exp z := Real.cosh_add_sinh z
  have pm : 0 < p := by dsimp only [p]; rw [em]; positivity
  have qp : 0 < q := by dsimp only [q]; rw [ep]; positivity
  have ph : p ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*c)).mpr (by linarith)
  have pq : 1-p=q := by dsimp only [p,q]; field_simp; ring
  have lp : log p = -z-log (2*c) := by
    dsimp only [p]
    rw [em,log_div (exp_pos _).ne' (by positivity),log_exp]
  have lq : log q = z-log (2*c) := by
    dsimp only [q]
    rw [ep,log_div (exp_pos _).ne' (by positivity),log_exp]
  obtain ⟨a,b⟩ := log_comparisons (p:=p) ⟨pm.le,ph⟩
  rw [pq,lp,lq] at a b
  have A := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*c by positivity)
  have B := mul_le_mul_of_nonneg_left b (show 0 ≤ (2*c)^2 by positivity)
  have pc : (2*c)*p=c-s := by dsimp [p]; field_simp
  have qc : (2*c)*q=c+s := by dsimp [q]; field_simp
  simp only [← mul_assoc,pc,qc] at A
  simp only [← mul_assoc,← mul_pow,pc,qc] at B
  change s*log (2*c)-z*c ≤ 0 ∧ 0 ≤ s*(c*log (2*c)-z*s)+c*(s*log (2*c)-z*c)
  constructor <;> nlinarith
lemma G_bounds {z : ℝ} (hz : 0 ≤ z) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  0 ≤ G z ∧ G z ≤ log 2 ∧ - (G z-(cosh z)⁻¹) ≤ 1-log 2 := by
  intro G
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  have anti : AntitoneOn G (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ => (Gd x).continuousAt.continuousWithinAt)
    · exact fun x _ => (Gd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(Gd x).deriv]
      exact (G_signs (le_of_lt hx)).1
  have D (x : ℝ) : HasDerivAt (fun t => cosh t*G t) (sinh x*G x+cosh x*G1 x) x := (Real.hasDerivAt_cosh x).mul (Gd x)
  have mon : MonotoneOn (fun t => cosh t*G t) (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (D x).continuousAt.continuousWithinAt)
    · exact fun x _ => (D x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(D x).deriv]
      exact (G_signs (le_of_lt hx)).2
  have l := mon (show (0:ℝ) ∈ Ici 0 by simp) (show z ∈ Ici (0:ℝ) from hz) hz
  have u := anti (show (0:ℝ) ∈ Ici 0 by simp) (show z ∈ Ici (0:ℝ) from hz) hz
  have G0 : G 0 = log 2 := by simp [G]
  simp only [G0,cosh_zero,one_mul] at l u
  have cp := Real.cosh_pos z
  have c1 := Real.one_le_cosh z
  have L : 0 < log 2 := Real.log_pos (by norm_num)
  have lu : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have lo : 0 ≤ G z := by by_contra! h; nlinarith [mul_neg_of_pos_of_neg cp h]
  refine ⟨lo,u,?_⟩
  have d := mul_nonneg (sub_nonneg.mpr lu) (sub_nonneg.mpr c1)
  have V : 1-(cosh z)*G z ≤ (cosh z)*(1-log 2) := by nlinarith
  apply (mul_le_mul_iff_right₀ cp).mp
  have iz : cosh z*(cosh z)⁻¹=1 := mul_inv_cancel₀ cp.ne'
  nlinarith
end SolverBPair

open Real
namespace SolverBPair
lemma Ud (x : ℝ) :
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  HasDerivAt U (-T x*U x) x := by
  intro U T
  have c := cosh_pos x
  apply ((hasDerivAt_cosh x).inv c.ne').congr_deriv
  dsimp [T,U]
  field_simp <;> ring
lemma Td (x : ℝ) :
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  HasDerivAt T ((U x)^2) x := by
  intro U T
  have c := cosh_pos x
  apply ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) c.ne').congr_deriv
  dsimp [U]
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq x]
lemma Ud_pow (r : ℕ) (x : ℝ) :
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  HasDerivAt (fun t => (U t)^r) (-(r:ℝ)*T x*(U x)^r) x := by
  intro U T
  apply ((Ud x).fun_pow r).congr_deriv
  cases r <;> simp [pow_succ,Nat.cast_succ] <;> ring
lemma profile_d (r : ℕ) (e t : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let profile (r : ℕ) (e t : ℝ) := (U t)^r*G (e*t)
  let Z (r : ℕ) (e t : ℝ) := e*G1 (e*t)-(r:ℝ)*T t*G (e*t)
  HasDerivAt (profile r e) ((U t)^r*Z r e t) t := by
  intro G G1 U T profile Z
  apply ((Ud_pow r t).mul ((Gd (e*t)).comp t ((hasDerivAt_id' t).const_mul e))).congr_deriv
  dsimp only [Z,Function.comp_apply]
  ring
lemma Z_d (r : ℕ) (e t : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let Z (r : ℕ) (e t : ℝ) := e*G1 (e*t)-(r:ℝ)*T t*G (e*t)
  HasDerivAt (Z r e)
    (e^2*(G (e*t)-U (e*t))-(r:ℝ)*((U t)^2*G (e*t)+T t*e*G1 (e*t))) t := by
  intro G G1 U T Z
  have gd := (Gd (e*t)).comp t ((hasDerivAt_id' t).const_mul e)
  have dd := (G1d (e*t)).comp t ((hasDerivAt_id' t).const_mul e)
  apply ((dd.const_mul e).sub (((Td t).const_mul (r:ℝ)).mul gd)).congr_deriv
  dsimp only [U,Function.comp_apply]
  ring
lemma profile_transform (r : ℕ) (e t : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let profile (r : ℕ) (e t : ℝ) := (U t)^r*G (e*t);
  -((cosh t)^2)*(deriv (deriv (profile r e)) t+2*T t*deriv (profile r e) t) =
    (cosh t)^2*(U t)^r*
    (((r:ℝ)*(U t)^2-(r:ℝ)*((r:ℝ)-2)*(T t)^2)*G (e*t) +
     2*((r:ℝ)-1)*e*T t*G1 (e*t)-e^2*(G (e*t)-U (e*t))) := by
  intro G G1 U T profile
  let Z (r : ℕ) (e t : ℝ) := e*G1 (e*t)-(r:ℝ)*T t*G (e*t)
  have first : deriv (profile r e) = fun x => (U x)^r*Z r e x := funext fun x => (profile_d r e x).deriv
  rw [first,((Ud_pow r t).fun_mul (Z_d r e t)).deriv]
  dsimp only [Z]
  ring
lemma profile_bound (r : ℕ) (hr : 2 ≤ r) {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let profile (r : ℕ) (e t : ℝ) := (U t)^r*G (e*t);
  -((cosh t)^2)*(deriv (deriv (profile r e)) t+2*T t*deriv (profile r e) t) ≤
      (r:ℝ)*log 2+e^2*(1-log 2) := by
  intro G U T profile
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  rw [profile_transform]
  have cp := cosh_pos t
  have c1 := one_le_cosh t
  have up : 0 < U t := inv_pos.mpr cp
  have ul : U t ≤ 1 := (inv_le_one₀ cp).mpr c1
  have u2 : (U t)^2 ≤ 1 := by nlinarith [mul_nonneg up.le (sub_nonneg.mpr ul)]
  have tr : 0 ≤ T t := div_nonneg (sinh_nonneg_iff.mpr ht) cp.le
  have rh : (2:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨g0,gl,gd⟩ := G_bounds (mul_nonneg he ht)
  have gp := (G_signs (mul_nonneg he ht)).1
  have f0 : 0 ≤ (cosh t)^2*(U t)^r := by positivity
  have fl : (cosh t)^2*(U t)^r ≤ 1 := by
    have er : r=2+(r-2) := by omega
    have pw := pow_le_one₀ up.le ul (n:=r-2)
    have eqn : (cosh t)^2*(U t)^2=1 := by dsimp [U]; field_simp
    calc _ = ((cosh t)^2*(U t)^2)*(U t)^(r-2) := by nth_rewrite 1 [er]; rw [pow_add]; ring
         _ ≤ 1 := by rw [eqn,one_mul]; exact pw
  have a : ((r:ℝ)*(U t)^2-(r:ℝ)*((r:ℝ)-2)*(T t)^2)*G (e*t) ≤ (r:ℝ)*log 2 := by
    have u := mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ (r:ℝ))
    have v : 0 ≤ (r:ℝ)*((r:ℝ)-2)*(T t)^2 := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr rh)) (sq_nonneg _)
    have z : (r:ℝ)*(U t)^2-(r:ℝ)*((r:ℝ)-2)*(T t)^2 ≤ (r:ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right z g0).trans (mul_le_mul_of_nonneg_left gl (by positivity))
  have b : 2*((r:ℝ)-1)*e*T t*G1 (e*t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) he) tr) gp
  have cc := mul_le_mul_of_nonneg_left gd (sq_nonneg e)
  have l0 : 0 ≤ log (2:ℝ) := (log_pos (by norm_num)).le
  have l1 : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have P : 0 ≤ (r:ℝ)*log 2+e^2*(1-log 2) := add_nonneg (mul_nonneg (by positivity) l0) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr l1))
  calc _ ≤ ((cosh t)^2*(U t)^r)*((r:ℝ)*log 2+e^2*(1-log 2)) := by
             apply mul_le_mul_of_nonneg_left _ f0
             dsimp only [U] at a cc ⊢
             linarith
       _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right fl P
end SolverBPair

open Set Real
namespace SolverBPair
lemma coord_d {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  let speed (p : ℝ) := (2*p*(1-p))⁻¹
  HasDerivAt coord (speed p) p := by
  intro coord speed
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have qd := (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)
  apply (((hasDerivAt_log hp.1.ne').sub (qd.log hq.ne')).div_const 2).congr_deriv
  dsimp [speed]
  field_simp [hp.1.ne', hq.ne'] <;> ring
lemma speed_d {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let speed (p : ℝ) := (2*p*(1-p))⁻¹
  HasDerivAt speed (2*(2*p-1)*(speed p)^2) p := by
  intro speed
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have qd := (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)
  have d := ((hasDerivAt_id' p).const_mul (2:ℝ)).mul qd
  apply (d.inv (mul_ne_zero (mul_ne_zero (by norm_num) hp.1.ne') hq.ne')).congr_deriv
  dsimp [speed]
  field_simp [hp.1.ne', hq.ne'] <;> ring
lemma coord_prob {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  exp (coord p) = p*(2*cosh (coord p)) ∧ exp (-coord p) = (1-p)*(2*cosh (coord p)) := by
  intro coord
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have E : exp (coord p)/exp (-coord p) = p/(1-p) := by
    rw [← exp_sub, show coord p- -coord p=log p-log (1-p) by dsimp [coord]; ring,
      exp_sub, exp_log hp.1, exp_log hq]
  have K := (div_eq_div_iff (exp_pos _).ne' hq.ne').mp E
  have S : 2*cosh (coord p)=exp (coord p)+exp (-coord p) := by rw [cosh_eq]; ring
  rw [S]
  constructor <;> linarith
lemma coord_id {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  sinh (coord p)/cosh (coord p)=2*p-1 ∧
   4*p*(1-p)*(cosh (coord p))^2=1 := by
  intro coord
  obtain ⟨a,b⟩ := coord_prob hp
  have cos := cosh_pos (coord p)
  have s : sinh (coord p)=exp (coord p)-cosh (coord p) := by linarith [cosh_add_sinh (x:=coord p)]
  constructor
  · apply (div_eq_iff cos.ne').mpr
    rw [s,a]; ring
  · have one : exp (coord p)*exp (-coord p)=1 := by rw [← exp_add]; simp
    rw [a,b] at one
    linarith only [one]
lemma coord_nonneg {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hh : 1/2 ≤ p) :
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  0 ≤ coord p := by
  intro coord
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have h := log_le_log hq (show 1-p ≤ p by linarith)
  dsimp [coord]
  linarith
end SolverBPair

open Set Real
namespace SolverBPair
lemma L_scale {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
  let L (x : ℝ) := x*Real.log x
  L (c*x) = c*L x + x*L c := by
  intro L
  dsimp [L]
  rw [log_mul hc.ne' hx.ne']; ring
lemma M_scale {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  M (c*x) (c*y) = c*M x y := by
  intro L M
  dsimp [M]
  have scale (t) (ht : 0 < t) : L (c*t) = c*L t+t*L c := L_scale hc ht
  rw [←mul_add,scale _ (add_pos hx hy),scale _ hx,scale _ hy]
  ring
lemma M_exp (z : ℝ) :
  let L (x : ℝ) := x*Real.log x
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let M (x y : ℝ) := L (x+y)-L x-L y
  M (exp z) (exp (-z)) = 2*G z := by
  intro L G M
  have C : exp z+exp (-z)=2*cosh z := by rw [cosh_eq]; ring
  have S : exp z-exp (-z)=2*sinh z := by rw [sinh_eq]; ring
  dsimp [M,L,G]
  rw [C,log_exp,log_exp]
  linear_combination -z*S
lemma bern_atom (a b : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  p^a*(1-p)^b = ((2*cosh (coord p))⁻¹)^(a+b)*exp (((a:ℝ)-(b:ℝ))*coord p) := by
  intro coord
  obtain ⟨P,Q⟩ := coord_prob hp
  change exp (coord p) = p*(2*cosh (coord p)) at P
  change exp (-coord p) = (1-p)*(2*cosh (coord p)) at Q
  have hC : 2*cosh (coord p) ≠ 0 := by positivity
  have px : p=(2*cosh (coord p))⁻¹*exp (coord p) := by rw [P]; field_simp
  have qx : 1-p=(2*cosh (coord p))⁻¹*exp (-coord p) := by rw [Q]; field_simp
  nth_rewrite 1 [px]
  nth_rewrite 1 [qx]
  rw [mul_pow,mul_pow,pow_add, ←exp_nat_mul, ←exp_nat_mul,
    show ((a:ℝ)-(b:ℝ))*coord p=(a:ℝ)*coord p+(b:ℝ)*(-coord p) by ring, exp_add]
  ring
lemma pair_rep (a b : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let L (x : ℝ) := x*Real.log x
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  pairLoss a b p = (2/(2:ℝ)^(a+b))*((cosh (coord p))⁻¹)^(a+b)*G (((a:ℝ)-(b:ℝ))*coord p) := by
  intro L G coord M pairLoss
  dsimp only [pairLoss]
  rw [bern_atom a b hp,bern_atom b a hp,Nat.add_comm b a]
  rw [show ((b:ℝ)-(a:ℝ))*coord p= -(((a:ℝ)-(b:ℝ))*coord p) by ring]
  let z := ((a:ℝ)-(b:ℝ))*coord p
  let c := ((2*cosh (coord p))⁻¹)^(a+b)
  have scale : M (c*exp z) (c*exp (-z)) = c*M (exp z) (exp (-z)) := M_scale (by dsimp [c]; positivity) (exp_pos _) (exp_pos _)
  have merge : M (exp z) (exp (-z))=2*G z := M_exp z
  change M (c*exp z) (c*exp (-z)) = _
  rw [scale,merge]; dsimp only [c,z]
  simp only [mul_inv_rev,mul_pow,div_eq_mul_inv, ←inv_pow]
  ring
lemma pair_reflect (a b : ℕ) (p : ℝ) :
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  pairLoss a b (1-p)=pairLoss a b p := by
  intro L M pairLoss
  have q : 1-(1-p)=p := by ring
  simp only [pairLoss,q,M,mul_comm ((1-p)^a),mul_comm ((1-p)^b),add_comm (p^b*(1-p)^a)]
  ring
end SolverBPair

open Set Real Filter
open scoped Topology
namespace SolverBPair
lemma G_minus (z : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  G (-z)=G z := by
  intro G
  simp [G]
lemma G1_minus (z : ℝ) :
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  G1 (-z)= -G1 z := by
  intro G1
  simp [G1]; ring
lemma T_minus (z : ℝ) :
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  T (-z)= -T z := by
  intro T
  simp [T,neg_div]
lemma U_minus (z : ℝ) :
  let U (x : ℝ) := (Real.cosh x)⁻¹
  U (-z)=U z := by
  intro U
  simp [U]
lemma profile_bound_all (r : ℕ) (hr : 2 ≤ r) (e t : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let profile (r : ℕ) (e t : ℝ) := (U t)^r*G (e*t);
  -(cosh t)^2*(deriv (deriv (profile r e)) t+2*T t*deriv (profile r e) t) ≤
      (r:ℝ)*log 2+e^2*(1-log 2) := by
  intro G U T profile
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  have tr (e t : ℝ) : -(cosh t)^2*(deriv (deriv (profile r e)) t+2*T t*deriv (profile r e) t) =
      (cosh t)^2*(U t)^r*(((r:ℝ)*(U t)^2-(r:ℝ)*((r:ℝ)-2)*(T t)^2)*G (e*t) +
      2*((r:ℝ)-1)*e*T t*G1 (e*t)-e^2*(G (e*t)-U (e*t))) := profile_transform r e t
  have B : -(cosh (abs t))^2*(deriv (deriv (profile r (abs e))) (abs t)+2*T (abs t)*deriv (profile r (abs e)) (abs t)) ≤
      (r:ℝ)*log 2+(abs e)^2*(1-log 2) := profile_bound r hr (abs_nonneg e) (abs_nonneg t)
  have gm (x : ℝ) : G (-x)=G x := G_minus x
  have g1m (x : ℝ) : G1 (-x)= -G1 x := G1_minus x
  have tm (x : ℝ) : T (-x)= -T x := T_minus x
  have um (x : ℝ) : U (-x)=U x := U_minus x
  rw [tr] at B ⊢
  rcases le_total e 0 with E | E <;> rcases le_total t 0 with I | I <;>
    simp only [abs_of_nonneg, abs_of_nonpos, E, I, neg_mul, mul_neg, neg_neg,
      gm,g1m,tm,um,cosh_neg,neg_sq] at B <;> linarith only [B]
lemma profile_deriv_d (r : ℕ) (e t : ℝ) :
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let profile (r : ℕ) (e t : ℝ) := (U t)^r*G (e*t)
  HasDerivAt (deriv (profile r e)) (deriv (deriv (profile r e)) t) t := by
  intro G U profile
  let G1 (z : ℝ) := Real.sinh z*Real.log (2*Real.cosh z)-z*Real.cosh z
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let Z (r : ℕ) (e t : ℝ) := e*G1 (e*t)-(r:ℝ)*T t*G (e*t)
  apply DifferentiableAt.hasDerivAt
  have first : deriv (profile r e) = fun x => (U x)^r*Z r e x := funext fun x => (profile_d r e x).deriv
  rw [first]
  exact ((Ud_pow r t).fun_mul (Z_d r e t)).differentiableAt
lemma pair_curvature (a b : ℕ) (hr : 2 ≤ a+b) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a);
  -(p*(1-p))*deriv (deriv (pairLoss a b)) p ≤
    (2/(2:ℝ)^(a+b))*(((a+b:ℕ):ℝ)*log 2+((a:ℝ)-(b:ℝ))^2*(1-log 2)) := by
  intro L M pairLoss
  let G (z : ℝ) := Real.cosh z*Real.log (2*Real.cosh z)-z*Real.sinh z
  let U (x : ℝ) := (Real.cosh x)⁻¹
  let T (x : ℝ) := Real.sinh x/Real.cosh x
  let profile (r : ℕ) (e t : ℝ) := (U t)^r*G (e*t)
  let coord (p : ℝ) := (Real.log p-Real.log (1-p))/2
  let speed (p : ℝ) := (2*p*(1-p))⁻¹
  let r := a+b
  let e := (a:ℝ)-(b:ℝ)
  let A := 2/(2:ℝ)^r
  let F := profile r e
  have fd (y : ℝ) : HasDerivAt F (deriv F y) y := (profile_d r e y).differentiableAt.hasDerivAt
  have rep (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : pairLoss a b x = A*F (coord x) := by
    dsimp [A,F,r,e,profile,U]
    have R : pairLoss a b x = 2/(2:ℝ)^(a+b)*((cosh (coord x))⁻¹)^(a+b)*G (((a:ℝ)-(b:ℝ))*coord x) := pair_rep a b hx
    rw [R]; ring
  have first (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : deriv (pairLoss a b) x =
      A*(deriv F (coord x)*speed x) := by
    have eqn : pairLoss a b =ᶠ[𝓝 x] fun y => A*F (coord y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using rep y hy
    exact eqn.deriv_eq.trans (((fd (coord x)).comp x (coord_d hx)).const_mul A).deriv
  have eqn : deriv (pairLoss a b) =ᶠ[𝓝 p] fun x => A*(deriv F (coord x)*speed x) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using first x hx
  have sd := ((((profile_deriv_d r e (coord p)).comp p (coord_d hp)).fun_mul (speed_d hp)).const_mul A).deriv
  have second : deriv (deriv (pairLoss a b)) p =
      A*(deriv (deriv F) (coord p)*speed p*speed p+
          deriv F (coord p)*(2*(2*p-1)*(speed p)^2)) := eqn.deriv_eq.trans sd
  obtain ⟨Ti,Ci⟩ := coord_id hp
  have cp : 0 < 1-p := sub_pos.mpr hp.2
  have H : p*(1-p)*(speed p)^2=(cosh (coord p))^2 := by
    dsimp [speed]
    field_simp [hp.1.ne',cp.ne']
    linear_combination -Ci
  have TV : T (coord p) = 2*p-1 := Ti
  have upper := mul_le_mul_of_nonneg_left (profile_bound_all r hr e (coord p)) (show 0 ≤ A by dsimp [A]; positivity)
  change -(p*(1-p))*deriv (deriv (pairLoss a b)) p ≤ A*((r:ℝ)*log 2+e^2*(1-log 2))
  rw [second]
  calc _ = A*(-(p*(1-p)*(speed p)^2)*(deriv (deriv F) (coord p)+2*(2*p-1)*deriv F (coord p))) := by ring
       _ ≤ _ := by rw [H,←TV]; exact upper
end SolverBPair

open Set Real Filter
open scoped Topology BigOperators
namespace SolverBPair
lemma pair_smooth (a b : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  ContDiffAt ℝ 2 (pairLoss a b) p := by
  intro L M pairLoss
  have pp := hp.1
  have qp : 0 < 1-p := sub_pos.mpr hp.2
  unfold pairLoss M L
  fun_prop (disch := first | positivity | assumption)
lemma family_second {ι : Type*} (m : ℝ) (s : Finset ι) (a b : ι → ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  let Hpairs {ι : Type _} (m : ℝ) (s : Finset ι) (a b : ι → ℕ) (p : ℝ) := m*Real.binEntropy p-∑ i ∈ s, pairLoss (a i) (b i) p
  deriv (deriv (Hpairs m s a b)) p = m*(-1/(p*(1-p))) -
      ∑ i ∈ s, deriv (deriv (pairLoss (a i) (b i))) p := by
  intro L M pairLoss Hpairs
  have D (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (i : ι) :=
    (pair_smooth (a i) (b i) hx).differentiableAt (by decide)
  have first : deriv (Hpairs m s a b) =ᶠ[𝓝 p] fun x =>
    m*deriv binEntropy x - ∑ i ∈ s, deriv (pairLoss (a i) (b i)) x := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    have B := differentiableAt_binEntropy hx.1.ne' hx.2.ne
    exact (((B.hasDerivAt.const_mul m).sub (HasDerivAt.fun_sum (u:=s) fun i _ => (D x hx i).hasDerivAt)).deriv)
  have BD : DifferentiableAt ℝ (deriv binEntropy) p := by
    rw [show deriv binEntropy = fun x => log (1-x)-log x from funext deriv_binEntropy]
    apply DifferentiableAt.sub
    · exact DifferentiableAt.log (by fun_prop) (sub_ne_zero.mpr hp.2.ne')
    · exact differentiableAt_log hp.1.ne'
  have D2 (i : ι) := ((pair_smooth (a i) (b i) hp).derivWithin (m:=1) (by norm_num)).differentiableAt_one
  rw [first.deriv_eq]
  calc _ = m*deriv (deriv binEntropy) p - ∑ i ∈ s, deriv (deriv (pairLoss (a i) (b i))) p :=
         ((BD.hasDerivAt.const_mul m).sub (HasDerivAt.fun_sum (u:=s) fun i _ => (D2 i).hasDerivAt)).deriv
       _ = _ := by rw [show deriv (deriv binEntropy) p = -1/(p*(1-p)) from deriv2_binEntropy]
theorem family_strict {ι : Type*} {m : ℝ} (s : Finset ι) (a b : ι → ℕ)
    (len : ∀ i ∈ s, 2 ≤ a i+b i)
    (sizes : ∑ i ∈ s, (2/(2:ℝ)^(a i+b i))*((a i+b i:ℕ):ℝ) < m)
    (imbalances : ∑ i ∈ s, (2/(2:ℝ)^(a i+b i))*((a i:ℝ)-(b i:ℝ))^2 ≤ m)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  let Hpairs {ι : Type _} (m : ℝ) (s : Finset ι) (a b : ι → ℕ) (p : ℝ) := m*Real.binEntropy p-∑ i ∈ s, pairLoss (a i) (b i) p
  deriv (deriv (Hpairs m s a b)) p < 0 := by
  intro L M pairLoss Hpairs
  let probWeight (a b : ℕ) : ℝ := 2/(2:ℝ)^(a+b)
  let w := fun i => probWeight (a i) (b i)
  let r := fun i => ((a i+b i:ℕ):ℝ)
  let e := fun i => (a i:ℝ)-(b i:ℝ)
  have cur (i) (hi : i ∈ s) : -(p*(1-p))*deriv (deriv (pairLoss (a i) (b i))) p ≤
      w i*r i*(log 2) + w i*(e i)^2*(1-log 2) := by
    have H := pair_curvature (a i) (b i) (len i hi) hp
    dsimp [w,r,e,probWeight]
    linarith only [H]
  have S := Finset.sum_le_sum cur
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul] at S
  have L : 0 < log (2:ℝ) := log_pos (by norm_num)
  have K : 0 ≤ 1-log (2:ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have C : -(p*(1-p))*(∑ i ∈ s, deriv (deriv (pairLoss (a i) (b i))) p) < m := by
    have A := mul_lt_mul_of_pos_right sizes L
    have B := mul_le_mul_of_nonneg_right imbalances K
    change (∑ i ∈ s, w i*r i)*log 2 < m*log 2 at A
    change (∑ i ∈ s, w i*(e i)^2)*(1-log 2) ≤ m*(1-log 2) at B
    linarith only [A,B,S]
  have pp : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  rw [family_second m s a b hp]
  apply (mul_lt_mul_iff_right₀ pp).mp
  have cancel : (p*(1-p))*(m*(-1/(p*(1-p)))) = -m := by field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne'] <;> ring
  rw [mul_sub,cancel,mul_zero]
  linarith only [C]
end SolverBPair

open OMA.S_mo_514729 Set
open scoped BigOperators Topology
namespace OMA.R_mo_514729_R5
open SolverBPair
/-- A finite counting identity suffices in the two-path case. For each signed difference of two
colliding masks, u and v are its numbers of positive and negative coordinates. The two budgets
are respectively disjointness of pairs and the conditional variance budget for Hamming weight.
No derivatives or concavity occur in this step. -/
def H1 : Prop :=
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  let probWeight (a b : ℕ) : ℝ := 2/(2:ℝ)^(a+b)
  let Hpairs {ι : Type _} (m : ℝ) (s : Finset ι) (a b : ι → ℕ) (p : ℝ) := m*Real.binEntropy p-∑ i ∈ s, pairLoss (a i) (b i) p
  let pairFibres (a : ℕ → ℕ) (n : ℕ) := ∀ i < a n, (2:ℝ)^(n+1)*OMA.S_mo_514729.mass a (1/2) n i ≤ 2
  ∀ (a : ℕ → ℕ), StrictMono a → a 0 = 2 → ∀ n, pairFibres a n →
    ∃ (k : ℕ) (u v : Fin k → ℕ), (∀ i, 2 ≤ u i+v i) ∧
      (∑ i, probWeight (u i) (v i)*((u i+v i:ℕ):ℝ)) < (n+1:ℕ) ∧
      (∑ i, probWeight (u i) (v i)*((u i:ℝ)-(v i:ℝ))^2) ≤ (n+1:ℕ) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, entropy a n p = Hpairs (n+1:ℕ) Finset.univ u v p
/-- The remaining analytic case has an outcome with at least three decision paths. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), StrictMono a → a 0 = 2 → ∀ n,
    (∃ i < a n, 2 < (2:ℝ)^(n+1)*mass a (1/2) n i) →
    ∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv (entropy a n)) p ≤ 0
theorem main : H1 → H2 → type_of% @OMA.S_mo_514729.main := by
  let L (x : ℝ) := x*Real.log x
  let M (x y : ℝ) := L (x+y)-L x-L y
  let pairLoss (a b : ℕ) (p : ℝ) := M (p^a*(1-p)^b) (p^b*(1-p)^a)
  let Hpairs {ι : Type _} (m : ℝ) (s : Finset ι) (a b : ι → ℕ) (p : ℝ) := m*Real.binEntropy p-∑ i ∈ s, pairLoss (a i) (b i) p
  let pairFibres (a : ℕ → ℕ) (n : ℕ) := ∀ i < a n, (2:ℝ)^(n+1)*OMA.S_mo_514729.mass a (1/2) n i ≤ 2
  intro h1 h2 a inc ini n
  apply EntropyRegular.of_curvature
  by_cases few : pairFibres a n
  · obtain ⟨k,u,v,len,size,imb,rep⟩ := h1 a inc ini n few
    intro p hp
    have eqd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
        deriv (entropy a n) x = deriv (Hpairs (n+1:ℕ) Finset.univ u v) x := by
      have ev : entropy a n =ᶠ[𝓝 x] Hpairs (n+1:ℕ) Finset.univ u v := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using rep y hy
      exact ev.deriv_eq
    have E : deriv (entropy a n) =ᶠ[𝓝 p] deriv (Hpairs (n+1:ℕ) Finset.univ u v) := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using eqd x hx
    rw [E.deriv_eq]
    exact (family_strict Finset.univ u v (fun i _ => len i) size imb hp).le
  · apply h2 a inc ini n
    unfold pairFibres at few
    push Not at few
    exact few
end OMA.R_mo_514729_R5

