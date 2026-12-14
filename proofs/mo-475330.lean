import OMAStatements.S_mo_475330
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Counterexample on the product of three unit circles, embedded in six dimensions.
For each proposed noise family, append twelve smooth tangential shear fields.
A uniform finite-sign inverse-moment bound prevents exponential contraction.
The defect estimate controls departures of the weak Euler approximation from
the unit tangent bundle for each fixed time horizon.

MathOverflow 475330. Contributor: ruben-deev.
-/

namespace MO475330.Certificate
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R]

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- A one-sided polynomial bound for reciprocal fourth roots. With
w⁴ = 1+t, this is 1/w ≤ 1 - t/4 + t²/6 after clearing 12*w.
Only the lower end of the neighbourhood needs a bound. -/
theorem reciprocal_fourth_majorant (w t : R) (hw : -1 ≤ 64*(w-1))
    (ht : t = w^4-1) : 12 ≤ w*(12-3*t+2*t^2) := by
  let d := w-1
  have hd : -1 ≤ 64*d := hw
  have h1 : 0 ≤ 2+98*d := by grind only
  have h2 : 0 ≤ 217+245*d := by grind only
  have h3 : 0 ≤ 168+72*d := by grind only
  have h4 : 0 ≤ 18+2*d := by grind only
  have dd : 0 ≤ d^2 := Lean.Grind.OrderedRing.sq_nonneg
  have pos3 := Lean.Grind.OrderedRing.mul_nonneg dd h4
  have pos2 := Lean.Grind.OrderedRing.mul_nonneg dd (show 0 ≤ 168+72*d+d^2*(18+2*d) by grind only)
  have pos1 := Lean.Grind.OrderedRing.mul_nonneg dd
    (show 0 ≤ 217+245*d+d^2*(168+72*d+d^2*(18+2*d)) by grind only)
  have pos0 := Lean.Grind.OrderedRing.mul_nonneg dd
    (show 0 ≤ 2+98*d+d^2*(217+245*d+d^2*(168+72*d+d^2*(18+2*d))) by grind only)
  have cert : w*(12-3*t+2*t^2)-12 =
      d^2*(2+98*d+d^2*(217+245*d+d^2*(168+72*d+d^2*(18+2*d)))) := by
    dsimp [d]
    rw [ht]
    grind only
  grind only

/-- After replacing the Taylor coefficient 5/32 by 1/6 the six shears
still force contraction: their majorized generator is at most -a²/18.
The displayed polynomial is six times the majorized generator. -/
theorem majorized_shear_bound (a x y z : R) (unit : x^2+y^2+z^2=1) :
    3*(a^2*(1-4*(x^4+y^4+z^4))) ≤ -(a^2) := by
  have hs : 0 ≤ (a*(x^2-y^2))^2 := Lean.Grind.OrderedRing.sq_nonneg
  have ht : 0 ≤ (a*(y^2-z^2))^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hu : 0 ≤ (a*(z^2-x^2))^2 := Lean.Grind.OrderedRing.sq_nonneg
  have cert : 3*(a^2*(1-4*(x^4+y^4+z^4))) + a^2 =
      -4*((a*(x^2-y^2))^2+(a*(y^2-z^2))^2+(a*(z^2-x^2))^2) := by
    calc
      _ = 4*a^2*(x^2+y^2+z^2)^2 - 12*a^2*(x^4+y^4+z^4) := by rw [unit]; grind only
      _ = _ := by grind only
  grind only

end MO475330.Certificate

namespace MO475330.Certificate
open Lean.Grind
variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Divide the scalar majorant by a positive fourth root, using only
multiplication. f is the ratio of the two inverse moments. -/
theorem inverseRatio_bound (w t f : R) (near : -1 ≤ 64*(w-1))
    (root : t = w^4-1) (inverse : w*f=1) (pos : 0 ≤ f) :
    12*f ≤ 12-3*t+2*t^2 := by
  have scaled := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
    (reciprocal_fourth_majorant w t near root) pos
  have cancel : w*(12-3*t+2*t^2)*f = 12-3*t+2*t^2 := by
    calc
      _ = (w*f)*(12-3*t+2*t^2) := by grind only
      _ = _ := by rw [inverse]; grind only
  rw [cancel] at scaled
  exact scaled

end MO475330.Certificate

namespace MO475330.Certificate
open Lean.Grind
variable {R S : Type} [Lean.Grind.CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

def iterateMean (mean : (S → R) → S → R) (test : S → R) : Nat → S → R
  | 0 => test
  | n+1 => mean (iterateMean mean test n)

/-- Scalar slack accumulated when a single-step defect estimate has error t. -/
def allowance (p t : R) : Nat → R
  | 0 => 1
  | n+1 => allowance p t n - p^n*t

/-- Finite comparison with localization. D has been divided by the tube
threshold. No assumption on the next step is made at states with D ≥ 1. -/
theorem finite_comparison
    (mean : (S → R) → S → R) (D F test : S → R)
    (mono : ∀ (f g : S → R), (∀ x, f x ≤ g x) → ∀ x, mean f x ≤ mean g x)
    (zeroMean : ∀ x, mean (fun _ => 0) x = 0)
    (affine : ∀ (b a c : R) x, mean (fun y => b-a*D y-c*F y) x =
      b-a*mean D x-c*mean F x)
    (p q t s : R) (hp : 1 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hF : ∀ x, 0 ≤ F x) (hTest : ∀ x, 0 ≤ test x)
    (localD : ∀ x, D x < 1 → mean D x ≤ p*D x+t)
    (localF : ∀ x, D x < 1 → mean F x ≤ q*F x)
    (base : ∀ x, 1-D x-s*F x ≤ test x)
    (n : Nat) (x : S) :
    allowance p t n - p^n*D x - (q^n*s)*F x ≤ iterateMean mean test n x := by
  have powP (k : Nat) : 1 ≤ p^k := by
    induction k with
    | zero => simp [Lean.Grind.Semiring.pow_zero]
    | succ k ih =>
      rw [Lean.Grind.Semiring.pow_succ]
      have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hp (show 0 ≤ p^k by grind only)
      grind only
  have powQ (k : Nat) : 0 ≤ q^k := by
    induction k with
    | zero => simp [Lean.Grind.Semiring.pow_zero]; grind only
    | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih hq
  have budget (k : Nat) : allowance p t k ≤ 1 := by
    induction k with
    | zero => unfold allowance; grind only
    | succ k ih =>
      rw [allowance]
      have h := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ p^k by have := powP k; grind only) ht
      grind only
  have iterNonneg (k : Nat) (y : S) : 0 ≤ iterateMean mean test k y := by
    induction k generalizing y with
    | zero => exact hTest y
    | succ k ih =>
      rw [iterateMean, ← zeroMean y]
      exact mono _ _ ih y
  induction n generalizing x with
  | zero =>
    simp only [allowance, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul, iterateMean]
    exact base x
  | succ k ih =>
    by_cases inside : D x < 1
    · have hD := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (localD x inside)
          (show 0 ≤ p^k by have := powP k; grind only)
      have hQ := Lean.Grind.OrderedRing.mul_nonneg (powQ k) hs
      have hG := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (localF x inside) hQ
      have comp := mono _ _ ih x
      rw [affine] at comp
      rw [allowance, iterateMean, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
      grind only
    · have hx : 1 ≤ D x := by grind only
      have hPow := powP (k+1)
      have hD := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hx
        (show 0 ≤ p^(k+1) by grind only)
      have hF' := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (powQ (k+1)) hs) (hF x)
      have hB := budget (k+1)
      have hI := iterNonneg (k+1) x
      grind only

end MO475330.Certificate

namespace MO475330Work
open Filter OMA.S_mo_475330
open scoped Topology BigOperators

/-- The fixed threshold 1/2 is sufficient. There is no uniform mesh
requirement in the outer time horizon. -/
theorem excludes_negativeTop {n : ℕ} {U : Set (E n)} {r b : Field n}
    {s : List (Field n)} {x : E n} (hx : x ∈ r '' U)
    (lower : ∀ c : ℝ, 0 < c →
      ∀ᶠ T : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        (1/2 : ℝ) ≤ average b s ((T:ℝ) / N) (Real.exp (c*T)) N x
          (fderiv ℝ r x)) : ¬ negativeTop U r b s := by
  rintro ⟨c, hc, h⟩
  obtain ⟨T, ht, lt⟩ := ((lower c hc).and (h x hx (1/2) (by norm_num))).exists
  obtain ⟨N, hn, ln⟩ := (ht.and lt).exists
  exact (not_lt_of_ge hn) ln

/-- The append operation and the order of quantifiers are those of the
accepted declaration. The geometric witness is still an input. -/
theorem counterexample_of_obstruction {n : ℕ} {U : Set (E n)} {r b : Field n}
    (hm : manifold U r) (hb : smoothTangent U r b)
    (obstruct : ∀ s : List (Field n), (∀ V ∈ s, smoothTangent U r V) →
      hormander U r s → ∃ t : List (Field n),
        (∀ V ∈ t, smoothTangent U r V) ∧ ¬ negativeTop U r b (s ++ t)) :
    ¬ (∀ (n : ℕ) (U : Set (E n)) (r b : Field n),
      manifold U r → smoothTangent U r b →
      ∃ s : List (Field n), (∀ V ∈ s, smoothTangent U r V) ∧ hormander U r s ∧
        ∀ t : List (Field n), (∀ V ∈ t, smoothTangent U r V) → negativeTop U r b (s ++ t)) := by
  intro claim
  obtain ⟨s, hs, hH, stable⟩ := claim n U r b hm hb
  obtain ⟨t, ht, unstable⟩ := obstruct s hs hH
  exact unstable (stable t ht)

end MO475330Work

namespace MO475330Work
open scoped BigOperators

/-- Uniform finite sign average. A nonempty sign space includes the case of
zero fields (the unique empty sign assignment). -/
noncomputable def signMean {m : ℕ} (f : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ e, f e) / (2 : ℝ)^m

theorem signMean_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ}
    (h : ∀ e, f e ≤ g e) : signMean f ≤ signMean g := by
  unfold signMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => h e) (by positivity)

theorem signMean_const {m : ℕ} (c : ℝ) :
    signMean (m := m) (fun _ => c) = c := by
  unfold signMean
  apply (div_eq_iff (by positivity : (2 : ℝ)^m ≠ 0)).2
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem signMean_affine {m : ℕ} (a b c : ℝ) (D F : (Fin m → Bool) → ℝ) :
    signMean (fun e => b - a * D e - c * F e) =
      b - a * signMean D - c * signMean F := by
  have hb := signMean_const (m := m) b
  unfold signMean at *
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sub_div, sub_div, hb]
  ring

end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Filter MO475330.Certificate
open scoped BigOperators Topology
noncomputable section

abbrev Jet (n : ℕ) := E n × (E n →L[ℝ] E n)

def nextJet {n : ℕ} (b : Field n) (s : List (Field n)) (h : ℝ)
    (y : Jet n) (e : Fin s.length → Bool) : Jet n :=
  (step b s h e y.1, (fderiv ℝ (step b s h e) y.1).comp y.2)

def jetMean {n : ℕ} (b : Field n) (s : List (Field n)) (h : ℝ)
    (f : Jet n → ℝ) (y : Jet n) : ℝ := signMean (fun e => f (nextJet b s h y e))

def clippedNorm {n : ℕ} (scale : ℝ) (y : Jet n) := min 1 (scale * ‖y.2‖)

theorem iterate_eq_average {n : ℕ} (b : Field n) (s : List (Field n))
    (h scale : ℝ) (k : ℕ) (y : Jet n) :
    iterateMean (jetMean b s h) (clippedNorm scale) k y = average b s h scale k y.1 y.2 := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [iterateMean, jetMean, signMean, average, ih, nextJet]

def invMoment {n : ℕ} (v : E n) (y : Jet n) : ℝ := (Real.sqrt ‖y.2 v‖)⁻¹

theorem terminal_bound {n : ℕ} {v : E n} (hv : ‖v‖ = 1) {w : ℝ} (hw : 0 < w)
    (D : Jet n → ℝ) (hD : ∀ y, 0 ≤ D y) (atZero : ∀ y : Jet n, y.2 v = 0 → 1 ≤ D y)
    (y : Jet n) : 1 - D y - w⁻¹ * invMoment v y ≤ clippedNorm (w^2) y := by
  have hF : 0 ≤ w⁻¹ * invMoment v y := by unfold invMoment; positivity
  apply le_min
  · linarith [hD y]
  by_cases h : 1 ≤ w^2 * ‖y.2‖
  · linarith [hD y]
  have hpos : 0 ≤ w^2 * ‖y.2‖ := by positivity
  by_cases hz : y.2 v = 0
  · linarith [atZero y hz]
  have hvb : ‖y.2 v‖ ≤ ‖y.2‖ := by simpa [hv] using y.2.le_opNorm v
  have hrad : 0 < Real.sqrt ‖y.2 v‖ := Real.sqrt_pos.2 (norm_pos_iff.mpr hz)
  have hsq : (w * Real.sqrt ‖y.2 v‖)^2 < 1 := by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvb (sq_nonneg _)) (lt_of_not_ge h)
  have hsmall : w * Real.sqrt ‖y.2 v‖ ≤ 1 := by nlinarith
  have hbig : 1 ≤ w⁻¹ * invMoment v y := by
    rw [invMoment, ← mul_inv]
    exact (one_le_inv₀ (mul_pos hw hrad)).2 hsmall
  linarith [hD y]

theorem exact_mesh_lower {n : ℕ} (b : Field n) (s : List (Field n)) (h : ℝ)
    (v : E n) (hv : ‖v‖ = 1) (D : Jet n → ℝ) (hD : ∀ y, 0 ≤ D y)
    (atZero : ∀ y : Jet n, y.2 v = 0 → 1 ≤ D y) {p t w : ℝ}
    (hp : 1 ≤ p) (ht : 0 ≤ t) (hw : 0 < w)
    (defect : ∀ y, D y < 1 → jetMean b s h D y ≤ p * D y + t)
    (moment : ∀ y, D y < 1 → jetMean b s h (invMoment v) y ≤ invMoment v y)
    (N : ℕ) (z : Jet n) (hz : D z = 0) :
    allowance p t N - w⁻¹ * invMoment v z ≤ average b s h (w^2) N z.1 z.2 := by
  have result := finite_comparison (jetMean b s h) D (invMoment v) (clippedNorm (w^2))
    (fun _ _ H y => signMean_mono (fun e => H (nextJet b s h y e)))
    (fun _ => signMean_const 0)
    (fun B A C y => signMean_affine A B C (fun e => D (nextJet b s h y e))
      (fun e => invMoment v (nextJet b s h y e)))
    p 1 t w⁻¹ hp (by norm_num) ht (inv_nonneg.mpr hw.le)
    (fun y => by unfold invMoment; positivity)
    (fun y => le_min (by norm_num) (by positivity))
    defect (fun y hy => by simpa using moment y hy)
    (terminal_bound hv hw D hD atZero) N z
  simpa [hz, iterate_eq_average] using result

end
end MO475330Work

namespace MO475330Work
open Filter OMA.S_mo_475330 MO475330.Certificate
open scoped Topology
noncomputable section

private theorem allowance_ge {p t B : ℝ} (n : ℕ)
    (bound : ∀ i < n, p^i*t ≤ B) :
    1 - n*B ≤ allowance p t n := by
  induction n with
  | zero => simp [allowance]
  | succ n ih =>
    have prev := ih (fun i hi => bound i (Nat.lt_succ_of_lt hi))
    have step := bound n (Nat.lt_succ_self _)
    rw [allowance, Nat.cast_succ]; linarith

theorem allowance_mesh {C T h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (N : ℕ) (mesh : (N:ℝ) * h = T) :
    1 - (Real.exp (C*T) * C * T) * Real.sqrt h ≤
      allowance (1+C*h) (C*h*Real.sqrt h) N := by
  have hp : 1 ≤ 1+C*h := by linarith [mul_nonneg hC hh]
  have expBound : (1+C*h)^N ≤ Real.exp (C*T) := by
    calc
      _ ≤ (Real.exp (C*h))^N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (C*h)]) N
      _ = Real.exp (C*T) := by rw [← Real.exp_nat_mul, ← mesh]; ring_nf
  have budget := allowance_ge (p := 1+C*h) (t := C*h*Real.sqrt h)
    (B := Real.exp (C*T) * (C*h*Real.sqrt h)) N (by
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (pow_le_pow_right₀ hp (Nat.le_of_lt hi)) expBound)
  convert budget using 1
  rw [← mesh]
  ring

/-- Only the inner mesh is refined with T fixed. The off-tube allowance
may grow exponentially with T. A nonincreasing local inverse moment suffices. -/
theorem local_estimates_exclude_negativeTop {n : ℕ} {U : Set (E n)} {r b : Field n}
    {s : List (Field n)} {x : E n} (hx : x ∈ r '' U)
    (v : E n) (hv : ‖v‖ = 1) (D : Jet n → ℝ)
    (hD : ∀ y, 0 ≤ D y) (atZero : ∀ y : Jet n, y.2 v = 0 → 1 ≤ D y)
    (start : D (x, fderiv ℝ r x) = 0)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (localEst : ∀ h : ℝ, 0 < h → h < η → ∀ y : Jet n, D y < 1 →
      jetMean b s h D y ≤ (1+C*h)*D y + C*h*Real.sqrt h ∧
      jetMean b s h (invMoment v) y ≤ invMoment v y) :
    ¬ negativeTop U r b s := by
  apply excludes_negativeTop hx
  intro c hc
  let z : Jet n := (x, fderiv ℝ r x)
  have timeInf : Tendsto (fun T : ℕ => (c/2)*(T:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  have timeErr : Tendsto (fun T : ℕ => Real.exp (-((c/2)*(T:ℝ))) * invMoment v z)
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeInf)).mul_const
      (invMoment v z)
  filter_upwards [timeErr.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop (0:ℕ)] with T ht hT
  let K := Real.exp (C*T) * C * T
  have meshLim : Tendsto (fun N : ℕ => (T:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have sqrtLim : Tendsto (fun N : ℕ => Real.sqrt ((T:ℝ)/N)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp meshLim
  have errLim : Tendsto (fun N : ℕ => K * Real.sqrt ((T:ℝ)/N)) atTop (𝓝 0) := by
    simpa using sqrtLim.const_mul K
  filter_upwards [meshLim.eventually_lt_const hη,
    errLim.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop (0:ℕ)] with N hmesh herr hN
  let h : ℝ := (T:ℝ)/N
  have hpos : 0 < h := by dsimp [h]; positivity
  have mesh : (N:ℝ)*h = T := by dsimp [h]; field_simp
  have hbudget := allowance_mesh hC hpos.le N mesh
  have H := localEst h hpos hmesh
  have lower := exact_mesh_lower b s h v hv D hD atZero
    (p := 1+C*h) (t := C*h*Real.sqrt h) (w := Real.exp ((c/2)*T))
    (by linarith [mul_nonneg hC hpos.le]) (by positivity) (Real.exp_pos _)
    (fun y hy => (H y hy).1) (fun y hy => (H y hy).2) N z start
  have sc : Real.exp ((c/2)*T)^2 = Real.exp (c*T) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [sc, ← Real.exp_neg] at lower
  change 1 - K * Real.sqrt h ≤ _ at hbudget
  change K * Real.sqrt h < 1/4 at herr
  change (1/2:ℝ) ≤ average b s h (Real.exp (c*T)) N z.1 z.2
  linarith

end
end MO475330Work

namespace MO475330Work.Torus
open OMA.S_mo_475330 Set Metric
open scoped ContDiff Topology
noncomputable section

abbrev Plane := E 2
abbrev Blocks := Fin 3 → Plane

abbrev coordinatePair : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv

def splitLinear : E 6 ≃ₗ[ℝ] Blocks where
  toFun x i := WithLp.toLp 2 (fun j : Fin 2 => x (coordinatePair (i,j)))
  invFun y := WithLp.toLp 2 (fun k : Fin (3*2) =>
    y (coordinatePair.symm k).1 (coordinatePair.symm k).2)
  left_inv x := by ext k; change x (coordinatePair (coordinatePair.symm k)) = x k; simp
  right_inv y := by
    ext i j
    change y (coordinatePair.symm (coordinatePair (i,j))).1 (coordinatePair.symm (coordinatePair (i,j))).2 = y i j
    simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def split : E 6 ≃L[ℝ] Blocks := splitLinear.toContinuousLinearEquiv

def domain : Set Blocks := {x | ∀ i, x i ≠ 0}
def productCircle : Set Blocks := Set.univ.pi (fun _ => sphere (0 : Plane) 1)
def normalize (x : Blocks) : Blocks := fun i => (‖x i‖⁻¹ : ℝ) • x i

theorem mem_circle (x : Blocks) : x ∈ productCircle ↔ ∀ i, ‖x i‖ = 1 := by
  simp [productCircle, Set.mem_pi]

theorem domain_open : IsOpen domain := by
  have eq : domain = ⋂ i : Fin 3, {x : Blocks | x i ≠ 0} := by ext; simp [domain]
  rw [eq]
  exact isOpen_iInter_of_finite (fun i => isOpen_ne_fun (continuous_apply i) continuous_const)

theorem normalize_smooth : ContDiffOn ℝ ∞ normalize domain := by
  apply contDiffOn_pi.mpr
  intro i x hx
  have ev := (contDiff_apply ℝ Plane i (ι := Fin 3) (n := ∞)).contDiffAt (x := x)
  exact ((ev.norm ℝ (hx i)).inv (norm_ne_zero_iff.mpr (hx i))).smul ev |>.contDiffWithinAt

theorem normalize_mem {x : Blocks} (hx : x ∈ domain) : normalize x ∈ productCircle := by
  apply (mem_circle _).2
  intro i
  simp [normalize, norm_smul, 
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx i))]

theorem circle_in_domain : productCircle ⊆ domain := by
  intro x hx i h
  have := (mem_circle x).1 hx i
  simp [h] at this

theorem normalize_fixed {x : Blocks} (hx : x ∈ productCircle) : normalize x = x := by
  funext i; simp [normalize, (mem_circle x).1 hx i]

theorem circle_compact : IsCompact productCircle :=
  isCompact_univ_pi (fun _ => isCompact_sphere _ _)

theorem circle_connected : IsConnected productCircle := by
  apply isConnected_univ_pi.mpr
  intro i
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

def U : Set (E 6) := split ⁻¹' domain
def r (x : E 6) : E 6 := split.symm (normalize (split x))

theorem image_eq : r '' U = split.symm '' productCircle := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, normalize_mem hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨split.symm y, ?_, ?_⟩
    · simpa [U] using circle_in_domain hy
    · simp [r, normalize_fixed hy]

theorem valid_manifold : manifold U r := by
  refine ⟨domain_open.preimage split.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · exact split.symm.contDiff.comp_contDiffOn
      (normalize_smooth.comp split.contDiff.contDiffOn (fun _ h => h))
  · rw [image_eq]
    rintro _ ⟨y, hy, rfl⟩
    simpa [U] using circle_in_domain hy
  · intro x hx
    simp [r, normalize_fixed (normalize_mem (x := split x) hx)]
  · rw [image_eq]; exact circle_compact.image split.symm.continuous
  · rw [image_eq]; exact circle_connected.image _ split.symm.continuous.continuousOn

theorem zero_drift : smoothTangent U r 0 := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · intro x _; simp

end
end MO475330Work.Torus

namespace MO475330Work.Torus
open OMA.S_mo_475330 Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

def block (i : Fin 3) : E 6 →L[ℝ] Plane := (ContinuousLinearMap.proj i).comp split.toContinuousLinearMap

theorem unit_block {x : E 6} (hx : x ∈ r '' U) (i : Fin 3) : ‖block i x‖ = 1 := by
  rw [image_eq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa [block] using (mem_circle _).1 hy i

theorem tangent_fixed {x v : E 6} (hx : x ∈ r '' U)
    (orth : ∀ i, ⟪block i x, block i v⟫ = 0) : fderiv ℝ r x v = v := by
  apply split.injective
  funext i
  change block i (fderiv ℝ r x v) = block i v
  let L : ℝ → E 6 := fun t => x + t • v
  have line : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hL : L 0 = x := by simp [L]
  let g : ℝ → Plane := block i ∘ L
  have hg : HasDerivAt g (block i v) 0 := (block i).hasFDerivAt.comp_hasDerivAt 0 line
  have hv : ‖g 0‖ = 1 := by simpa [g,hL] using unit_block hx i
  have hinner : ⟪g 0, block i v⟫ = 0 := by simpa [g,hL] using orth i
  have hnorm : HasDerivAt (fun t => ‖g t‖) 0 0 := by
    simpa [hinner] using (hg.norm_sq.sqrt (by rw [hv]; norm_num))
  have hi := hnorm.inv (by simp [hv])
  have out : HasDerivAt (fun t => (‖g t‖⁻¹ : ℝ) • g t) (block i v) 0 := by
    convert hi.smul hg using 1 <;> first | rfl | simp [hv]
  have hu := valid_manifold.2.2.1 hx
  have hr := ((valid_manifold.2.1.contDiffAt
    ((domain_open.preimage split.continuous).mem_nhds hu)).differentiableAt (by decide)
    ).hasFDerivAt
  have hrL := (hL ▸ hr : HasFDerivAt r (fderiv ℝ r x) (L 0)).comp_hasDerivAt 0 line
  have hp := (block i).hasFDerivAt.comp_hasDerivAt 0 hrL
  apply hp.unique
  simpa only [Function.comp_def, r, block, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.proj_apply, normalize, g] using out

def turn (y : Plane) : Plane := WithLp.toLp 2 ![-y 1, y 0]

theorem turn_orth (y : Plane) : ⟪y, turn y⟫ = 0 := by
  simp [PiLp.inner_apply, turn, Fin.sum_univ_two]
  ring

theorem turn_smooth : ContDiff ℝ ∞ turn := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff

def raw (i j : Fin 3) (k : Fin 2) (a : ℝ) (x : E 6) : E 6 :=
  split.symm (Pi.single j ((a * block i x k) • turn (block j x)))

theorem raw_smooth (i j : Fin 3) (k : Fin 2) (a : ℝ) : ContDiff ℝ ∞ (raw i j k a) := by
  exact split.symm.contDiff.comp ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Plane) j).contDiff.comp
    ((contDiff_const.mul ((EuclideanSpace.proj k).contDiff.comp (block i).contDiff)).smul
      (turn_smooth.comp (block j).contDiff)))

theorem raw_tangent (i j : Fin 3) (k : Fin 2) (a : ℝ) {x : E 6} (hx : x ∈ r '' U) :
    fderiv ℝ r x (raw i j k a x) = raw i j k a x := by
  apply tangent_fixed hx
  intro d
  change ⟪block d x, (split (raw i j k a x)) d⟫ = 0
  by_cases hd : d = j
  · subst d; simp [raw, inner_smul_right, turn_orth]
  · simp [raw, hd]

theorem exists_cutoff : ∃ f : E 6 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ x ∈ r '' U, f =ᶠ[𝓝 x] 1 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).1 valid_manifold.2.2.2.2.1.isBounded
  let b : ContDiffBump (0 : E 6) := ⟨max R 1, max R 1 + 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), lt_add_one _⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.eventuallyEq_one_of_mem_ball ?_⟩
  exact (ball_subset_ball (le_max_left R 1)) (hR hx)

theorem compact_shear (i j : Fin 3) (k : Fin 2) (a : ℝ)
    {f : E 6 → ℝ} (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f) :
    smoothTangent U r (f • raw i j k a) := by
  refine ⟨hf.smul (raw_smooth i j k a), hfK.smul_right, ?_⟩
  intro x hx
  change fderiv ℝ r x (f x • raw i j k a x) = f x • raw i j k a x
  simp only [map_smul, raw_tangent i j k a hx]

end
end MO475330Work.Torus

namespace MO475330Work.Torus
open OMA.S_mo_475330 Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section

def turnLinear : Plane →ₗ[ℝ] Plane where
  toFun := turn
  map_add' x y := by ext k; fin_cases k <;> simp [turn, add_comm]
  map_smul' c x := by ext k; fin_cases k <;> simp [turn]

def turnMap : Plane →L[ℝ] Plane := turnLinear.toContinuousLinearMap

def insertBlock (j : Fin 3) : Plane →L[ℝ] E 6 :=
  split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Plane) j)

def coord (i : Fin 3) (k : Fin 2) : E 6 →L[ℝ] ℝ := (EuclideanSpace.proj k).comp (block i)

theorem block_insert (i j : Fin 3) (y : Plane) :
    block i (insertBlock j y) = if i=j then y else 0 := by
  simp [block, insertBlock, Pi.single_apply]

theorem turn_turn (y : Plane) : turn (turn y) = -y := by
  ext k
  fin_cases k <;> simp [turn]

theorem turn_smul (c : ℝ) (y : Plane) : turn (c • y) = c • turn y := turnLinear.map_smul c y

theorem raw_apply (i j : Fin 3) (k : Fin 2) (a : ℝ) (x : E 6) :
    raw i j k a x = insertBlock j ((a * coord i k x) • turnMap (block j x)) := rfl

/-- Differentiate one polynomial shear in an arbitrary ambient direction,
including directions that leave the torus. -/
theorem derivative_raw (i j : Fin 3) (k : Fin 2) (a : ℝ) (x v : E 6) :
    fderiv ℝ (raw i j k a) x v =
      insertBlock j ((a * coord i k x) • turn (block j v) +
                     (a * coord i k v) • turn (block j x)) := by
  let src : E 6 →L[ℝ] ℝ := a • coord i k
  let dst : E 6 →L[ℝ] Plane := turnMap.comp (block j)
  have H := (src.hasFDerivAt (x := x)).smul (dst.hasFDerivAt (x := x))
  have HH := (insertBlock j).hasFDerivAt.comp x H
  exact congrArg (fun D : E 6 →L[ℝ] E 6 => D v) HH.fderiv

theorem correction_raw (i j : Fin 3) (hij : i ≠ j) (k : Fin 2) (a : ℝ) (x : E 6) :
    fderiv ℝ (raw i j k a) x (raw i j k a x) =
      insertBlock j ((-(a * coord i k x)^2) • block j x) := by
  rw [derivative_raw, raw_apply, block_insert, if_pos rfl]
  have noSrc (u : Plane) : coord i k (insertBlock j u) = 0 := by
    change (block i (insertBlock j u)) k = 0
    rw [block_insert, if_neg hij]; rfl
  rw [noSrc]
  change insertBlock j ((a * coord i k x) • turn ((a * coord i k x) • turn (block j x)) +
     (a*0) • turn (block j x)) = _
  rw [turn_smul, turn_turn]
  simp [smul_smul, pow_two]

/-- Derivative of the full single-field Stratonovich correction DV[V], before
the factor one half in the definition of the Euler step. -/
theorem derivative_correction_raw (i j : Fin 3) (hij : i ≠ j) (k : Fin 2)
    (a : ℝ) (x v : E 6) :
    fderiv ℝ (fun y => fderiv ℝ (raw i j k a) y (raw i j k a y)) x v =
      insertBlock j ((-(a*coord i k x)^2) • block j v +
      (-(2*(a*coord i k x)*(a*coord i k v))) • block j x) := by
  simp_rw [correction_raw i j hij k a]
  let src : E 6 →L[ℝ] ℝ := a • coord i k
  have H := (src.hasFDerivAt (x := x)).mul (src.hasFDerivAt (x := x))
  have K := (insertBlock j).hasFDerivAt.comp x (H.neg.smul ((block j).hasFDerivAt (x := x)))
  have eq := congrArg (fun D : E 6 →L[ℝ] E 6 => D v) K.fderiv
  change fderiv ℝ (fun y => insertBlock j (-(src y * src y) • block j y)) x v =
    insertBlock j (-(src x*src x) • block j v + (-(src x*src v + src x*src v)) • block j x) at eq
  have scal (z : E 6) : src z = a * coord i k z := rfl
  simp_rw [scal] at eq
  simpa only [pow_two, two_mul, add_mul] using eq

end
end MO475330Work.Torus

namespace MO475330Work.Torus
open OMA.S_mo_475330 Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

theorem inner_by_blocks (x y : E 6) :
    ⟪x,y⟫ = ∑ i, ⟪block i x, block i y⟫ := by
  simp only [PiLp.inner_apply]
  rw [← coordinatePair.sum_comp (fun i => inner ℝ (x i) (y i)), Fintype.sum_prod_type]
  rfl

theorem inner_insert (w : E 6) (j : Fin 3) (y : Plane) :
    ⟪w, insertBlock j y⟫ = ⟪block j w, y⟫ := by
  rw [inner_by_blocks]
  simp [block_insert, apply_ite]

theorem normSq_insert (j : Fin 3) (y : Plane) : ‖insertBlock j y‖^2 = ‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_insert, block_insert, if_pos rfl,
    real_inner_self_eq_norm_sq]

theorem inner_turn (x y : Plane) : ⟪turn x, turn y⟫ = ⟪x,y⟫ := by
  simp [PiLp.inner_apply, turn, Fin.sum_univ_two]; ring

theorem basis_expansion (x u : Plane) :
    ⟪x,u⟫ • x + ⟪turn x,u⟫ • turn x = ‖x‖^2 • u := by
  rw [← real_inner_self_eq_norm_sq]
  ext k
  fin_cases k <;> simp [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, turn, Fin.sum_univ_two] <;> ring

def angular (x v : E 6) (i : Fin 3) : ℝ := ⟪turn (block i x), block i v⟫

theorem angular_expansion {x : E 6} (hx : x ∈ r '' U) (v : E 6)
    (orth : ∀ i, ⟪block i x,block i v⟫ = 0) (i : Fin 3) :
    block i v = angular x v i • turn (block i x) := by
  simpa [angular, unit_block hx i, orth i] using
    (basis_expansion (block i x) (block i v)).symm

theorem angular_unit {x : E 6} (hx : x ∈ r '' U) {v : E 6}
    (hv : ‖v‖ = 1) (orth : ∀ i, ⟪block i x,block i v⟫ = 0) :
    ∑ i, (angular x v i)^2 = 1 := by
  have H := inner_by_blocks v v
  rw [real_inner_self_eq_norm_sq, hv, one_pow] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro i _
  rw [angular_expansion hx v orth i, real_inner_smul_left, real_inner_smul_right,
    inner_turn, real_inner_self_eq_norm_sq, unit_block hx i]; ring

def corr {n : ℕ} (V : Field n) : Field n := fun y => fderiv ℝ V y (V y)

/-- First-order term in the antithetic polynomial bound for a single field,
with the positive denominator twelve cleared. -/
def term {n : ℕ} (V : Field n) (x v : E n) : ℝ :=
  -3*(⟪v,fderiv ℝ (corr V) x v⟫ + ‖fderiv ℝ V x v‖^2) + 8*⟪v,fderiv ℝ V x v⟫^2

theorem tilt_term (x : E 6) (hx : x ∈ r '' U) (v : E 6)
    (orth : ∀ i, ⟪block i x,block i v⟫ = 0)
    (i j : Fin 3) (hij : i ≠ j) (k : Fin 2) (a : ℝ) :
    term (raw i j k a) x v = (a * coord i k v)^2 * (8*(angular x v j)^2-3) := by
  let X := block j x
  let u := angular x v j
  let z := a * coord i k v
  let g := a * coord i k x
  have vj : block j v = u • turn X := angular_expansion hx v orth j
  have dV : fderiv ℝ (raw i j k a) x v =
      insertBlock j ((-(g*u)) • X + z • turn X) := by
    rw [derivative_raw, vj, turn_smul, turn_turn]
    simp [g, z, X, smul_smul]
  have dc : fderiv ℝ (corr (raw i j k a)) x v =
      insertBlock j ((-g^2) • block j v + (-(2*g*z)) • X) :=
    derivative_correction_raw i j hij k a x v
  have hRev : ⟪turn X,X⟫ = 0 := (real_inner_comm X (turn X)).trans (turn_orth _)
  have hNorm : ⟪X,X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, unit_block hx j, one_pow]
  rw [term, dV, dc, inner_insert, inner_insert, normSq_insert, ← real_inner_self_eq_norm_sq, vj]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hNorm, turn_orth, hRev, inner_turn]
  ring

theorem term_eq_on_neighbourhood {n : ℕ} {V W : Field n} {x : E n}
    (h : V =ᶠ[𝓝 x] W) (v : E n) : term V x v = term W x v := by
  have hc : corr V =ᶠ[𝓝 x] corr W := by
    filter_upwards [h, h.fderiv (𝕜 := ℝ)] with y hy hd
    simp [corr, hy, hd]
  rw [term, term, h.fderiv_eq, hc.fderiv_eq]

end
end MO475330Work.Torus

namespace MO475330Work.Torus
open OMA.S_mo_475330 Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def pair (f : E 6 → ℝ) (a : ℝ) (i j : Fin 3) : List (Field 6) :=
  [f • raw i j 0 a, f • raw i j 1 a]

def family (f : E 6 → ℝ) (a : ℝ) : List (Field 6) :=
  pair f a 0 1 ++ pair f a 0 2 ++ pair f a 1 0 ++
  pair f a 1 2 ++ pair f a 2 0 ++ pair f a 2 1

theorem family_admissible {f : E 6 → ℝ} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (a : ℝ) : ∀ V ∈ family f a, smoothTangent U r V := by
  intro V h
  simp only [family, pair, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
    subst V <;> apply compact_shear <;> assumption

theorem pair_term {f : E 6 → ℝ} (a : ℝ) {x : E 6} (hx : x ∈ r '' U)
    (hf : f =ᶠ[𝓝 x] 1) (v : E 6) (orth : ∀ i, ⟪block i x, block i v⟫ = 0)
    (i j : Fin 3) (hij : i ≠ j) :
    ((pair f a i j).map (fun V => term V x v)).sum =
      a^2 * (angular x v i)^2 * (8*(angular x v j)^2-3) := by
  have he (k : Fin 2) : (f • raw i j k a) =ᶠ[𝓝 x] raw i j k a := by
    filter_upwards [hf] with y hy
    change f y = 1 at hy
    simp [hy]
  have H : ‖block i v‖^2 = (angular x v i)^2 := by
    rw [← real_inner_self_eq_norm_sq, angular_expansion hx v orth i,
      real_inner_smul_left, real_inner_smul_right, inner_turn,
      real_inner_self_eq_norm_sq, unit_block hx i]; ring
  have co : (coord i 0 v)^2 + (coord i 1 v)^2 = (angular x v i)^2 := by
    have B := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) (block i v)
    simp [Fin.sum_univ_two] at B
    change ((block i v) 0)^2 + ((block i v) 1)^2 = _
    linarith
  simp only [pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    term_eq_on_neighbourhood (he 0) v, term_eq_on_neighbourhood (he 1) v,
    tilt_term x hx v orth i j hij]
  rw [← co]; ring

/-- Uniform strict upper bound for the actual twelve compactly supported
noise fields in the ambient coordinates of the accepted Euler step. -/
theorem family_bound {f : E 6 → ℝ} (a : ℝ) {x : E 6} (hx : x ∈ r '' U)
    (hf : f =ᶠ[𝓝 x] 1) (v : E 6) (hv : ‖v‖ = 1)
    (orth : ∀ i, ⟪block i x, block i v⟫ = 0) :
    3*((family f a).map (fun V => term V x v)).sum ≤ -(2*a^2) := by
  let u := angular x v
  have unit : (u 0)^2+(u 1)^2+(u 2)^2=1 := by
    simpa [u, Fin.sum_univ_three] using angular_unit hx hv orth
  have B := MO475330.Certificate.majorized_shear_bound a (u 0) (u 1) (u 2) unit
  simp only [family, List.map_append, List.sum_append]
  rw [pair_term a hx hf v orth 0 1 (by decide), pair_term a hx hf v orth 0 2 (by decide),
    pair_term a hx hf v orth 1 0 (by decide), pair_term a hx hf v orth 1 2 (by decide),
    pair_term a hx hf v orth 2 0 (by decide), pair_term a hx hf v orth 2 1 (by decide)]
  change 3 * (_ + _ + _ + _ + _ + _) ≤ _
  dsimp [u] at *
  nlinarith only [B, congrArg (fun z : ℝ => a^2*z^2) unit,
    congrArg (fun z : ℝ => a^2*z) unit]

end
end MO475330Work.Torus

namespace MO475330Work.Torus
open OMA.S_mo_475330 Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def total (s : List (Field 6)) (y : E 6 × E 6) : ℝ :=
  (s.map (fun V => term V y.1 y.2)).sum

theorem term_cont {V : Field 6} (h : ContDiff ℝ ∞ V) :
    Continuous (fun y : E 6 × E 6 => term V y.1 y.2) := by
  have hc : ContDiff ℝ ∞ (corr V) := (h.fderiv_right (m := ∞) (by decide)).clm_apply h
  have dv := ((h.continuous_fderiv (by decide)).comp (continuous_fst (Y := E 6))).clm_apply continuous_snd
  have dc := ((hc.continuous_fderiv (by decide)).comp (continuous_fst (Y := E 6))).clm_apply continuous_snd
  exact (continuous_const.mul ((continuous_snd.inner dc).add (dv.norm.pow 2))).add
    (continuous_const.mul ((continuous_snd.inner dv).pow 2))

theorem total_cont {s : List (Field 6)} (hs : ∀ V ∈ s, ContDiff ℝ ∞ V) : Continuous (total s) := by
  induction s with
  | nil => exact continuous_const
  | cons V tail ih =>
    exact (term_cont (hs V (by simp))).add (ih (fun W h => hs W (by simp [h])))

def unitTangent : Set (E 6 × E 6) := {y | y.1 ∈ r '' U ∧ ‖y.2‖ = 1 ∧
  ∀ i, ⟪block i y.1, block i y.2⟫ = 0}

/-- For each initial family this selects a single admissible additional list
and an open neighbourhood of the whole unit tangent bundle. -/
theorem uniform_domination (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V) :
    ∃ t : List (Field 6), (∀ V ∈ t, smoothTangent U r V) ∧
      ∃ O : Set (E 6 × E 6), IsOpen O ∧ unitTangent ⊆ O ∧
        ∀ y ∈ O, total (s ++ t) y < -1 := by
  obtain ⟨f, hf, hK, near⟩ := exists_cutoff
  have hcomp := valid_manifold.2.2.2.2.1.prod (isCompact_sphere (0 : E 6) 1)
  obtain ⟨B,hB⟩ := hcomp.bddAbove_image (total_cont (s := s) (fun V h => (hs V h).1)).continuousOn
  let a := 3 * (|B| + 1)
  let t := family f a
  have ht := family_admissible hf hK a
  have hst : ∀ V ∈ s++t, ContDiff ℝ ∞ V := by
    intro V h
    rcases List.mem_append.mp h with h | h
    · exact (hs V h).1
    · exact (ht V h).1
  refine ⟨t, ht, {y | total (s++t) y < -1}, isOpen_lt (total_cont hst) continuous_const, ?_,
    fun _ h => h⟩
  rintro ⟨x,v⟩ ⟨hx,hv,orth⟩
  have upper : total s (x,v) ≤ B :=
    hB (mem_image_of_mem _ (show (x,v) ∈ (r '' U) ×ˢ sphere (0:E 6) 1 from
      ⟨hx, by simpa using hv⟩))
  have neg := family_bound a hx (near x hx) v hv orth
  change total (s++t) (x,v) < -1
  have splitSum : total (s++t) (x,v) = total s (x,v) +
      ((family f a).map (fun V => term V x v)).sum := by simp [total,t]
  rw [splitSum]
  dsimp [a] at neg
  nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|]

end
end MO475330Work.Torus

namespace MO475330Work
open scoped BigOperators RealInnerProductSpace
noncomputable section

def weight {m : ℕ} (e : Fin m → Bool) (i : Fin m) : ℝ := if e i then 1 else -1

def flipAt {m : ℕ} (i : Fin m) : Equiv.Perm (Fin m → Bool) :=
  Equiv.piCongrRight (fun j => if j=i then Bool.involutive_not.toPerm else Equiv.refl Bool)

theorem weight_flip {m : ℕ} (i j : Fin m) (e : Fin m → Bool) :
    weight (flipAt i e) j = if j=i then -(weight e j) else weight e j := by
  by_cases h : j=i
  · subst j; cases h' : e i <;> simp [weight, flipAt, h']
  · simp [weight, flipAt, h]

theorem signMean_perm {m : ℕ} (σ : Equiv.Perm (Fin m → Bool)) (f : (Fin m → Bool) → ℝ) :
    signMean (fun e => f (σ e)) = signMean f := by unfold signMean; rw [Equiv.sum_comp σ]

theorem signMean_cov {m : ℕ} (i j : Fin m) :
    signMean (fun e : Fin m → Bool => weight e i * weight e j) = if i=j then 1 else 0 := by
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl, ← signMean_const (m := m) 1]
    congr 1; funext e; cases h : e i <;> simp [weight,h]
  · rw [if_neg hij]
    have H := signMean_perm (flipAt i) (fun e => weight e i * weight e j)
    simp [weight_flip, Ne.symm hij] at H
    unfold signMean at *; rw [Finset.sum_neg_distrib, neg_div] at H; linarith

theorem signMean_sum {m : ℕ} {ι : Type*} [Fintype ι] (f : ι → (Fin m → Bool) → ℝ) :
    signMean (fun e => ∑ i, f i e) = ∑ i, signMean (f i) := by
  unfold signMean; rw [Finset.sum_comm, Finset.sum_div]

theorem signMean_mul_const {m : ℕ} (a : ℝ) (f : (Fin m → Bool) → ℝ) :
    signMean (fun e => f e * a) = signMean f * a := by
  unfold signMean; rw [← Finset.sum_mul]; ring

theorem average_bilinear {m : ℕ} (B : Fin m → Fin m → ℝ) :
    signMean (fun e => ∑ i, ∑ j, (weight e i * weight e j) * B i j) = ∑ i, B i i := by
  rw [signMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [signMean_sum]
  simp_rw [signMean_mul_const, signMean_cov]
  simp [ite_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def noiseSum {m : ℕ} (Y : Fin m → H) (e : Fin m → Bool) := ∑ i, weight e i • Y i

theorem average_noise_sq {m : ℕ} (Y : Fin m → H) :
    signMean (fun e => ‖noiseSum Y e‖^2) = ∑ i, ‖Y i‖^2 := by
  convert average_bilinear (fun i j => ⟪Y i,Y j⟫) using 1
  · congr 1; funext e
    rw [← real_inner_self_eq_norm_sq]
    simp only [noiseSum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_assoc]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [real_inner_comm (Y i) (Y j)]
  · simp

theorem average_projection_sq {m : ℕ} (u : H) (Y : Fin m → H) :
    signMean (fun e => ⟪u, noiseSum Y e⟫^2) = ∑ i, ⟪u,Y i⟫^2 := by
  convert average_bilinear (fun i j => ⟪u,Y i⟫ * ⟪u,Y j⟫) using 1
  · congr 1; funext e
    simp only [noiseSum, inner_sum, real_inner_smul_right, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  · simp [pow_two]

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus
open scoped RealInnerProductSpace ContDiff BigOperators
noncomputable section

def noiseJac {n : ℕ} (s : List (Field n)) (x u : E n) (i : Fin s.length) :=
  fderiv ℝ (s.get i) x u

def driftJac {n : ℕ} (s : List (Field n)) (x u : E n) :=
  (1/2 : ℝ) • ∑ i : Fin s.length, fderiv ℝ (corr (s.get i)) x u

theorem step_derivative {n : ℕ} (s : List (Field n))
    (hs : ∀ V ∈ s, ContDiff ℝ ∞ V) (x u : E n) (e : Fin s.length → Bool) (h : ℝ) :
    fderiv ℝ (step 0 s h e) x u =
       u + h • driftJac s x u + Real.sqrt h • noiseSum (noiseJac s x u) e := by
  have H (i : Fin s.length) := hs (s.get i) (List.get_mem s i)
  have hc (i : Fin s.length) : ContDiff ℝ ∞ (corr (s.get i)) :=
    ((H i).fderiv_right (m := ∞) (by decide)).clm_apply (H i)
  have D := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hc i).differentiable (by decide) x).hasFDerivAt)
  have W := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((H i).differentiable (by decide) x).hasFDerivAt).const_smul (weight e i))
  have J := ((hasFDerivAt_id x).add ((D.const_smul (1/2 : ℝ)).const_smul h)).add
    (W.const_smul (Real.sqrt h))
  have eq := congrArg (fun A : E n →L[ℝ] E n => A u) J.fderiv
  simp only [add_apply, ContinuousLinearMap.id_apply,
    smul_apply, sum_apply] at eq
  have step_eq : step (0 : Field n) s h e = (fun y : E n => y +
      h • ((1/2 : ℝ) • ∑ i : Fin s.length, corr (s.get i) y) +
      Real.sqrt h • ∑ i : Fin s.length, weight e i • s.get i y) := by
    funext y
    simp [step, corr, weight]
  rw [step_eq]
  exact eq

theorem mean_add {m : ℕ} (f g : (Fin m → Bool) → ℝ) :
    signMean (fun e => f e + g e) = signMean f + signMean g := by
  unfold signMean; rw [Finset.sum_add_distrib, add_div]

theorem mean_scale {m : ℕ} (r : ℝ) (f : (Fin m → Bool) → ℝ) :
    signMean (fun e => r * f e) = r * signMean f := by
  simp only [mul_comm r]; exact signMean_mul_const r f

/-- The order-h coefficient of the actual antithetic step, averaged over
the independent signs, is exactly the sum of the contributions of the list.
The coefficient here is multiplied by twelve. -/
theorem first_coefficient (s : List (Field 6)) (x u : E 6) :
    signMean (fun e => -3*(2*⟪u,driftJac s x u⟫ + ‖noiseSum (noiseJac s x u) e‖^2) +
      8*⟪u,noiseSum (noiseJac s x u) e⟫^2) = total s (x,u) := by
  simp only [mean_add, mean_scale, signMean_const, average_noise_sq, average_projection_sq,
    driftJac, real_inner_smul_right, inner_sum]
  have sumId : total s (x,u) = ∑ i : Fin s.length, term (s.get i) x u := by
    unfold total
    conv_lhs => rw [← s.ofFn_get, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [sumId]
  simp only [term, noiseJac, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

abbrev State := E 6 × E 6

def W (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) :=
  noiseSum (noiseJac s y.1 y.2) e

def B (s : List (Field 6)) (y : State) := driftJac s y.1 y.2

def vector (s : List (Field 6)) (y : State) (t : ℝ) (e : Fin s.length → Bool) :=
  y.2 + t^2 • B s y + t • W s y e

def lin (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) := ⟪y.2,W s y e⟫

def quad (s : List (Field 6)) (y : State) (t : ℝ) (e : Fin s.length → Bool) :=
  2*⟪y.2,B s y⟫ + ‖W s y e‖^2 + 2*t*⟪B s y,W s y e⟫ + t^2*‖B s y‖^2

def coeff (s : List (Field 6)) (y : State) (t : ℝ) :=
  signMean (fun e => -3*quad s y t e + 2*(2*lin s y e + t*quad s y t e)^2)

theorem coeff_zero (s : List (Field 6)) (y : State) : coeff s y 0 = total s y := by
  rw [← first_coefficient s y.1 y.2]
  unfold coeff; congr 1; funext e
  simp [quad,lin,B,W]; ring

theorem mean_weight {m : ℕ} (i : Fin m) : signMean (fun e => weight e i) = 0 := by
  have H := signMean_perm (flipAt i) (fun e => weight e i)
  simp [weight_flip] at H
  unfold signMean at *; rw [Finset.sum_neg_distrib, neg_div] at H; linarith

theorem lin_centered (s : List (Field 6)) (y : State) : signMean (lin s y) = 0 := by
  change signMean (fun e => ⟪y.2, ∑ i, weight e i • noiseJac s y.1 y.2 i⟫) = 0
  simp only [inner_sum, real_inner_smul_right, signMean_sum, signMean_mul_const,
    mean_weight, zero_mul, Finset.sum_const_zero]

theorem length_increment (s : List (Field 6)) (y : State) (hu : ‖y.2‖ = 1)
    (t : ℝ) (e : Fin s.length → Bool) :
    ‖vector s y t e‖^2-1 = 2*t*lin s y e + t^2*quad s y t e := by
  have HB : ⟪B s y, y.2⟫ = ⟪y.2,B s y⟫ := real_inner_comm _ _
  have HW : ⟪W s y e, y.2⟫ = ⟪y.2,W s y e⟫ := real_inner_comm _ _
  have HX : ⟪W s y e,B s y⟫ = ⟪B s y,W s y e⟫ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq]
  simp only [vector, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    HB, HW, HX, real_inner_self_eq_norm_sq, hu, lin, quad]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem local_inverse (s : List (Field 6)) (y : State) (hu : ‖y.2‖ = 1) (t : ℝ)
    (near : ∀ e, (63:ℝ)/64 < Real.sqrt ‖vector s y t e‖) (hc : coeff s y t ≤ 0) :
    signMean (fun e => (Real.sqrt ‖vector s y t e‖)⁻¹) ≤ 1 := by
  let G := fun e => -3*quad s y t e + 2*(2*lin s y e+t*quad s y t e)^2
  have bound (e) : 12*(Real.sqrt ‖vector s y t e‖)⁻¹ ≤
      12 + (-6*t)*lin s y e + t^2*G e := by
    let w := Real.sqrt ‖vector s y t e‖
    have eig : w^2 = ‖vector s y t e‖ := Real.sq_sqrt (norm_nonneg _)
    have val := near e
    have pos : 0 < w := by dsimp [w]; linarith
    have id : (2*t*lin s y e+t^2*quad s y t e) = w^4-1 := by
      rw [show w^4=(w^2)^2 by ring, eig, length_increment s y hu]
    have eq := MO475330.Certificate.inverseRatio_bound w _ w⁻¹
      (by dsimp [w]; linarith) id (mul_inv_cancel₀ pos.ne') (inv_nonneg.mpr pos.le)
    change 12*w⁻¹ ≤ _
    dsimp [G]; linarith only [eq]
  have H := signMean_mono bound
  simp only [mean_scale,mean_add,signMean_const,lin_centered,mul_zero,add_zero] at H
  change 12 * signMean _ ≤ 12 + t^2 * coeff s y t at H
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hc]

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

theorem unitTangent_compact : IsCompact unitTangent := by
  let base := (r '' U) ×ˢ sphere (0:E 6) 1
  have K : IsCompact base := valid_manifold.2.2.2.2.1.prod (isCompact_sphere _ _)
  let orth : Set State := ⋂ i : Fin 3, {y : State | ⟪block i y.1,block i y.2⟫ = 0}
  have closed : IsClosed orth := isClosed_iInter (fun i =>
    isClosed_eq (((block i).continuous.comp continuous_fst).inner
      ((block i).continuous.comp continuous_snd)) continuous_const)
  have heq : unitTangent = base ∩ orth := by
    ext y; simp [unitTangent,base,orth,and_assoc]
  rw [heq]; exact K.inter_right closed

theorem continuous_W {s : List (Field 6)} (hs : ∀ V ∈ s, ContDiff ℝ ∞ V)
    (e : Fin s.length → Bool) : Continuous (fun y : State => W s y e) := by
  unfold W noiseSum noiseJac
  apply continuous_finsetSum
  intro i _
  exact (show Continuous (fun _ : State => weight e i) from continuous_const).smul
    ((((hs (s.get i) (s.get_mem i)).continuous_fderiv (by decide)).comp continuous_fst).clm_apply continuous_snd)

theorem continuous_B {s : List (Field 6)} (hs : ∀ V ∈ s, ContDiff ℝ ∞ V) : Continuous (B s) := by
  unfold B driftJac
  suffices hh : Continuous (fun y : State => ∑ i : Fin s.length, fderiv ℝ (corr (s.get i)) y.1 y.2) by
    exact hh.const_smul (1/2 : ℝ)
  apply continuous_finsetSum
  intro i _
  have h := hs (s.get i) (s.get_mem i)
  have hc : ContDiff ℝ ∞ (corr (s.get i)) := (h.fderiv_right (m := ∞) (by decide)).clm_apply h
  exact ((hc.continuous_fderiv (by decide)).comp continuous_fst).clm_apply continuous_snd

theorem continuous_vector {s : List (Field 6)} (hs : ∀ V ∈ s, ContDiff ℝ ∞ V)
    (e : Fin s.length → Bool) : Continuous (fun z : State × ℝ => vector s z.1 z.2 e) := by
  unfold vector
  exact ((continuous_snd.comp continuous_fst).add
    ((continuous_snd.pow 2).smul ((continuous_B hs).comp continuous_fst))).add
    (continuous_snd.smul ((continuous_W hs e).comp continuous_fst))

theorem continuous_coeff {s : List (Field 6)} (hs : ∀ V ∈ s, ContDiff ℝ ∞ V) :
    Continuous (fun z : State × ℝ => coeff s z.1 z.2) := by
  have hb := (continuous_B hs).comp (continuous_fst (Y := ℝ))
  have hu : Continuous (fun z : State × ℝ => z.1.2) := continuous_snd.comp continuous_fst
  unfold coeff signMean
  apply Continuous.div_const
  apply continuous_finsetSum
  intro e _
  have hw := (continuous_W hs e).comp (continuous_fst (Y := ℝ))
  have hl := hu.inner (𝕜 := ℝ) hw
  have hq : Continuous (fun z : State × ℝ => quad s z.1 z.2 e) :=
    (((continuous_const.mul (hu.inner hb)).add (hw.norm.pow 2)).add
      ((continuous_const.mul continuous_snd).mul (hb.inner hw))).add
      ((continuous_snd.pow 2).mul (hb.norm.pow 2))
  exact (continuous_const.mul hq).add (continuous_const.mul
    (((continuous_const.mul hl).add (continuous_snd.mul hq)).pow 2))

/-- The nonpositive one-step inverse-moment bound holds on a fixed open
neighbourhood of all unit tangents, uniformly for small square-root mesh. -/
theorem uniform_inverse (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V) :
    ∃ t : List (Field 6), (∀ V ∈ t, smoothTangent U r V) ∧
    ∃ O : Set State, IsOpen O ∧ unitTangent ⊆ O ∧ ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ O, ‖y.2‖ = 1 → ∀ τ : ℝ, |τ| < η →
        signMean (fun e => (Real.sqrt ‖vector (s++t) y τ e‖)⁻¹) ≤ 1 := by
  obtain ⟨t,ht,O,hO,hin,H⟩ := uniform_domination s hs
  have smooth : ∀ V ∈ s++t, ContDiff ℝ ∞ V := by
    intro V h; rcases List.mem_append.mp h with h | h
    · exact (hs V h).1
    · exact (ht V h).1
  let S := s++t
  let good : Set (State × ℝ) := {z | coeff S z.1 z.2 < 0} ∩
    ⋂ e : Fin S.length → Bool, {z | (63:ℝ)/64 < Real.sqrt ‖vector S z.1 z.2 e‖}
  have op : IsOpen good := (isOpen_lt (continuous_coeff smooth) continuous_const).inter
    (isOpen_iInter_of_finite (fun e => isOpen_lt continuous_const
      (Real.continuous_sqrt.comp (continuous_vector smooth e).norm)))
  have inc : unitTangent ×ˢ ({0} : Set ℝ) ⊆ good := by
    rintro ⟨y,τ⟩ ⟨hy,hτ⟩
    have hz : τ=0 := hτ
    subst τ
    refine ⟨?_, ?_⟩
    · change coeff S y 0 < 0
      rw [coeff_zero]; exact (H y (hin hy)).trans (by norm_num)
    · apply Set.mem_iInter.mpr; intro e
      change (63:ℝ)/64 < Real.sqrt ‖vector S y 0 e‖
      have hy1 : ‖y.2‖=1 := hy.2.1
      norm_num [vector, hy1]
  obtain ⟨N,I,oN,oI,hN,hI,hNI⟩ := generalized_tube_lemma unitTangent_compact
    (isCompact_singleton (x := (0:ℝ))) op inc
  obtain ⟨η,hη,ballI⟩ := Metric.isOpen_iff.mp oI 0 (hI (by simp))
  refine ⟨t,ht,N,oN,hN,η,hη,?_⟩
  intro y hy hu τ hτ
  have g : (y,τ) ∈ good := hNI ⟨hy,ballI (by simpa [Real.dist_eq] using hτ)⟩
  exact local_inverse S y hu τ (Set.mem_iInter.mp g.2) (le_of_lt g.1)

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def direction (w : E 6) : E 6 := ‖w‖⁻¹ • w

theorem direction_unit {w : E 6} (hw : w ≠ 0) : ‖direction w‖=1 := by
  simp [direction, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem recover_direction {w : E 6} (hw : w ≠ 0) : ‖w‖ • direction w = w := by
  simp [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem jet_to_vector (s : List (Field 6)) (hs : ∀ V ∈ s, ContDiff ℝ ∞ V)
    (v : E 6) (y : Jet 6) {h : ℝ} (hh : 0 ≤ h) (e : Fin s.length → Bool)
    (hn : y.2 v ≠ 0) :
    (nextJet 0 s h y e).2 v =
      ‖y.2 v‖ • vector s (y.1,direction (y.2 v)) (Real.sqrt h) e := by
  change fderiv ℝ (step 0 s h e) y.1 (y.2 v) = _
  conv_lhs => rw [← recover_direction hn, map_smul]
  congr 1
  rw [step_derivative s hs]
  simp [vector,B,W,Real.sq_sqrt hh]

theorem mean_jet_factor (s : List (Field 6)) (hs : ∀ V ∈ s, ContDiff ℝ ∞ V)
    (v : E 6) (y : Jet 6) {h : ℝ} (hh : 0 ≤ h) (hn : y.2 v ≠ 0) :
    jetMean 0 s h (invMoment v) y =
      invMoment v y * signMean (fun e =>
        (Real.sqrt ‖vector s (y.1,direction (y.2 v)) (Real.sqrt h) e‖)⁻¹) := by
  rw [← mean_scale]; unfold jetMean
  congr 1; funext e
  simp only [invMoment,jet_to_vector s hs v y hh e hn, norm_smul, norm_norm,
    Real.sqrt_mul (norm_nonneg _), mul_inv_rev, mul_comm]

theorem uniform_jet_inverse (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V) :
    ∃ t : List (Field 6), (∀ V ∈ t, smoothTangent U r V) ∧
    ∃ O : Set State, IsOpen O ∧ unitTangent ⊆ O ∧ ∃ η : ℝ, 0 < η ∧
      ∀ h : ℝ, 0 < h → h < η → ∀ (v : E 6) (y : Jet 6),
        y.2 v ≠ 0 → (y.1,direction (y.2 v)) ∈ O →
        jetMean 0 (s++t) h (invMoment v) y ≤ invMoment v y := by
  obtain ⟨t,ht,O,ho,inc,δ,hδ,inv⟩ := uniform_inverse s hs
  have smooth : ∀ V ∈ s++t, ContDiff ℝ ∞ V := by
    intro V h; rcases List.mem_append.mp h with h | h
    · exact (hs V h).1
    · exact (ht V h).1
  refine ⟨t,ht,O,ho,inc,δ^2,by positivity,?_⟩
  intro h hh small v y hn hy
  have hsqrt : |Real.sqrt h| < δ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt hh.le]
  have z := inv _ hy (direction_unit hn) _ hsqrt
  rw [mean_jet_factor (s++t) smooth v y hh.le hn]
  exact (mul_le_mul_of_nonneg_left z (by unfold invMoment; positivity)).trans_eq (mul_one _)

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def positionDefect (x : E 6) (i : Fin 3) := ‖block i x‖^2-1
def tangentDefect (y : State) (i : Fin 3) := ⟪block i y.1,block i y.2⟫

def defect (y : State) := ∑ i, ((positionDefect y.1 i)^2 + (tangentDefect y i)^2)

theorem defect_nn (y : State) : 0 ≤ defect y := by unfold defect; positivity

theorem component_bound (y : State) (i : Fin 3) :
    (positionDefect y.1 i)^2 + (tangentDefect y i)^2 ≤ defect y :=
  Finset.single_le_sum (f := fun j => (positionDefect y.1 j)^2 + (tangentDefect y j)^2)
    (fun j _ => by positivity) (Finset.mem_univ _)

theorem zero_iff_tangent (y : State) (hu : ‖y.2‖=1) :
    defect y = 0 ↔ y ∈ unitTangent := by
  constructor
  · intro h
    have H (i : Fin 3) := component_bound y i
    have hd (i : Fin 3) : positionDefect y.1 i = 0 := by
      have hh := H i; rw [h] at hh
      nlinarith [sq_nonneg (tangentDefect y i)]
    have circ : split y.1 ∈ productCircle := by
      apply (mem_circle _).2
      intro i
      have eq := hd i
      change ‖block i y.1‖^2 - 1 = 0 at eq
      change ‖block i y.1‖ = 1
      nlinarith [norm_nonneg (block i y.1)]
    refine ⟨?_, hu, ?_⟩
    · rw [Torus.image_eq]; exact ⟨_,circ,split.symm_apply_apply _⟩
    · intro i
      change tangentDefect y i = 0
      have hh := H i; rw [h,hd i] at hh; nlinarith
  · rintro ⟨hx,_,orth⟩
    simp [defect, positionDefect, tangentDefect, unit_block hx, orth]

theorem defect_cont : Continuous defect := by
  unfold defect positionDefect tangentDefect
  apply continuous_finsetSum
  intro i _
  exact (((((block i).continuous.comp continuous_fst).norm.pow 2).sub continuous_const).pow 2).add
    ((((block i).continuous.comp continuous_fst).inner ((block i).continuous.comp continuous_snd)).pow 2)

theorem defect_bounds_position {y : State} (hy : defect y < 1) : ‖y.1‖ ≤ 3 := by
  have H (i : Fin 3) : ‖block i y.1‖^2 ≤ 2 := by
    have hi := (component_bound y i).trans_lt hy
    unfold positionDefect at hi
    nlinarith [sq_nonneg (tangentDefect y i)]
  have sum := inner_by_blocks y.1 y.1
  simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_three] at sum
  nlinarith [H 0, H 1, H 2, norm_nonneg y.1]

theorem tube_in_open (O : Set State) (hO : IsOpen O) (incl : unitTangent ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ y : State, ‖y.2‖ = 1 → defect y < δ → y ∈ O := by
  let K := (closedBall (0:E 6) 3 ×ˢ sphere (0:E 6) 1) ∩ Oᶜ
  have compact : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_right hO.isClosed_compl
  have inK {y : State} (hu : ‖y.2‖=1) (small : defect y < 1) (h : y ∉ O) : y ∈ K :=
    ⟨⟨by simpa using defect_bounds_position small, by simpa using hu⟩, h⟩
  by_cases ne : K.Nonempty
  · obtain ⟨m, hm, lower⟩ := compact.exists_isMinOn ne defect_cont.continuousOn
    have sphereM : ‖m.2‖ = 1 := by simpa using hm.1.2
    have positive : 0 < defect m := by
      apply lt_of_le_of_ne (defect_nn _)
      intro he; exact hm.2 (incl ((zero_iff_tangent m sphereM).1 he.symm))
    refine ⟨min 1 (defect m), lt_min zero_lt_one positive, min_le_left _ _, ?_⟩
    intro y hu hy
    by_contra outside
    have hK := inK hu (hy.trans_le (min_le_left _ _)) outside
    exact (not_le_of_gt (hy.trans_le (min_le_right _ _))) (lower hK)
  · refine ⟨1,zero_lt_one,le_rfl,?_⟩
    intro y hu hy; by_contra outside; exact ne ⟨y,inK hu hy outside⟩

def initialPlane : Plane := EuclideanSpace.single 0 1
def initialX : E 6 := split.symm (fun _ => initialPlane)
def initialV : E 6 := insertBlock 0 (turn initialPlane)

theorem initialX_mem : initialX ∈ r '' U := by
  rw [Torus.image_eq]
  refine ⟨fun _ => initialPlane,(mem_circle _).2 (fun _ => ?_),rfl⟩
  simp [initialPlane]

theorem block_initial (i : Fin 3) : block i initialX = initialPlane := by simp [block, initialX]

theorem initial_orth (i : Fin 3) : ⟪block i initialX,block i initialV⟫ = 0 := by
  rw [block_initial, initialV, block_insert]
  split <;> simp [turn_orth]

theorem initial_unit : ‖initialV‖ = 1 := by
  have h := normSq_insert 0 (turn initialPlane)
  rw [← real_inner_self_eq_norm_sq (turn _), inner_turn, real_inner_self_eq_norm_sq] at h
  have hX : ‖initialPlane‖ = 1 := by simp [initialPlane]
  change ‖initialV‖^2 = ‖initialPlane‖^2 at h
  nlinarith [norm_nonneg initialV]

theorem initial_fixed : fderiv ℝ r initialX initialV = initialV :=
  tangent_fixed initialX_mem initial_orth

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def scaledDefect (δ : ℝ) (y : Jet 6) : ℝ :=
  if y.2 initialV = 0 then 1 else defect (y.1,direction (y.2 initialV)) / δ

/-- One-step defect estimate for the concrete constraints of the product of circles. -/
def LocalDefectEstimate : Prop := ∀ S : List (Field 6),
  (∀ V ∈ S, smoothTangent U r V) → ∀ δmax : ℝ, 0 < δmax →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ δmax ∧ ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧
  ∀ h : ℝ, 0 < h → h < η → ∀ y : Jet 6, scaledDefect δ y < 1 →
    jetMean 0 S h (scaledDefect δ) y ≤ (1+C*h) * scaledDefect δ y + C*h*Real.sqrt h

/-- Converts the one-step defect estimate into the negation of the stabilization claim. -/
theorem root_of_defect_estimate (estimate : LocalDefectEstimate) :
    ¬ (∀ (n : ℕ) (U : Set (E n)) (r b : Field n),
      manifold U r → smoothTangent U r b →
      ∃ s : List (Field n), (∀ V ∈ s, smoothTangent U r V) ∧ hormander U r s ∧
        ∀ t : List (Field n), (∀ V ∈ t, smoothTangent U r V) → negativeTop U r b (s ++ t)) := by
  apply counterexample_of_obstruction valid_manifold zero_drift
  intro s hs _
  obtain ⟨t,ht,O,ho,inc,η,hη,inv⟩ := uniform_jet_inverse s hs
  obtain ⟨d,hd,_,tube⟩ := tube_in_open O ho inc
  obtain ⟨δ,hδ,small,C,hstep,hC,hstepPos,D⟩ := estimate (s++t) (fun V h => by
    rcases List.mem_append.mp h with h | h
    · exact hs V h
    · exact ht V h) d hd
  refine ⟨t,ht,?_⟩
  apply local_estimates_exclude_negativeTop initialX_mem initialV initial_unit (scaledDefect δ)
      (C := C) (η := min η hstep)
  · intro y; unfold scaledDefect; split
    · norm_num
    · exact div_nonneg (defect_nn _) hδ.le
  · intro y hy; simp [scaledDefect, hy]
  · have hne : initialV ≠ 0 := norm_ne_zero_iff.mp (initial_unit.trans_ne one_ne_zero)
    have d0 : defect (initialX,initialV)=0 := (zero_iff_tangent (initialX, initialV) initial_unit).2
      ⟨initialX_mem,initial_unit,initial_orth⟩
    change (if fderiv ℝ r initialX initialV = 0 then 1 else defect (initialX, direction (fderiv ℝ r initialX initialV)) / δ) = 0
    rw [initial_fixed, if_neg hne]
    have dir : direction initialV = initialV := by rw [direction, initial_unit, inv_one, one_smul]
    rw [dir,d0,zero_div]
  · exact hC
  · exact lt_min hη hstepPos
  · intro h hp hsmall y hy
    refine ⟨D h hp (hsmall.trans_le (min_le_right _ _)) y hy, ?_⟩
    have hn : y.2 initialV ≠ 0 := by intro h0; simp [scaledDefect,h0] at hy
    have hraw : defect (y.1,direction (y.2 initialV)) < δ := by
      simpa [scaledDefect, hn, div_lt_iff₀ hδ] using hy
    exact inv h hp (hsmall.trans_le (min_le_left _ _)) initialV y hn
      (tube _ (direction_unit hn) (hraw.trans_le small))

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

/-- A function vanishing on the image has zero derivative along every
retraction-fixed vector. Works for every smooth input field in the question. -/
theorem derivative_vanishing {F : E 6 → ℝ} {x w : E 6} (hx : x ∈ r '' U)
    (hw : fderiv ℝ r x w = w) (hF : DifferentiableAt ℝ F x)
    (onTorus : ∀ z ∈ r '' U, F z = 0) : fderiv ℝ F x w = 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have inU := valid_manifold.2.2.1 (mem_image_of_mem r hy)
  have openU : IsOpen U := valid_manifold.1
  have fixed := valid_manifold.2.2.2.1 y hy
  have d := (valid_manifold.2.1.contDiffAt (openU.mem_nhds inU)).differentiableAt (by decide)
  have eq : F ∘ r =ᶠ[𝓝 (r y)] (fun _ => 0) := by
    filter_upwards [openU.mem_nhds inU] with z hz
    exact onTorus _ (mem_image_of_mem r hz)
  have zero := congrArg (fun A : E 6 →L[ℝ] ℝ => A w) (eq.fderiv_eq (𝕜 := ℝ))
  have dF : DifferentiableAt ℝ F (r (r y)) := by rw [fixed]; exact hF
  rw [fderiv_comp _ dF d, ContinuousLinearMap.comp_apply, fixed, hw] at zero
  simpa using zero

def radialPair (G : Field 6) (i : Fin 3) (x : E 6) := ⟪block i x,block i (G x)⟫

theorem orth_of_fixed {x w : E 6} (hx : x ∈ r '' U) (hw : fderiv ℝ r x w = w)
    (i : Fin 3) : ⟪block i x,block i w⟫ = 0 := by
  have H := (block i).hasFDerivAt (x := x)
  have D := H.norm_sq.sub_const (1 : ℝ)
  have van := derivative_vanishing (F := fun z => ‖block i z‖^2-1) hx hw D.differentiableAt
    (fun z hz => by rw [unit_block hz i]; norm_num)
  rw [D.fderiv] at van
  simpa [innerSL_apply_apply] using van

theorem derivative_radial (G : Field 6) (i : Fin 3) (x w : E 6)
    (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (radialPair G i) x w =
      ⟪block i w, block i (G x)⟫ + ⟪block i x, block i (fderiv ℝ G x w)⟫ := by
  have D := ((block i).hasFDerivAt (x := x)).inner ℝ
    ((block i).hasFDerivAt.comp x hG.hasFDerivAt)
  have H := congrArg (fun A : E 6 →L[ℝ] ℝ => A w) D.fderiv
  unfold radialPair
  simpa [Function.comp_def, add_comm, real_inner_comm] using H

theorem radial_zero {G : Field 6} (hG : smoothTangent U r G) {x : E 6} (hx : x ∈ r '' U)
    (i : Fin 3) : radialPair G i x = 0 := orth_of_fixed hx (hG.2.2 x hx) i

theorem first_constraint {G : Field 6} (hG : smoothTangent U r G) {x w : E 6}
    (hx : x ∈ r '' U) (hw : fderiv ℝ r x w = w) (i : Fin 3) :
    ⟪block i w,block i (G x)⟫ + ⟪block i x,block i (fderiv ℝ G x w)⟫ = 0 := by
  have h := hG.1.differentiable (by decide) x
  have dr := ((block i).hasFDerivAt (x := x)).inner ℝ
    ((block i).hasFDerivAt.comp x h.hasFDerivAt)
  exact (derivative_radial G i x w h).symm.trans (derivative_vanishing hx hw dr.differentiableAt
    (fun z hz => radial_zero hG hz i))

theorem correction_constraint {G : Field 6} (hG : smoothTangent U r G) {x : E 6}
    (hx : x ∈ r '' U) (i : Fin 3) :
    ‖block i (G x)‖^2 + radialPair (corr G) i x = 0 := by
  simpa only [real_inner_self_eq_norm_sq,radialPair,corr] using
    first_constraint hG hx (hG.2.2 x hx) i

theorem second_constraint {G : Field 6} (hG : smoothTangent U r G) {x w : E 6}
    (hx : x ∈ r '' U) (hw : fderiv ℝ r x w = w) (i : Fin 3) :
    2*⟪block i (G x),block i (fderiv ℝ G x w)⟫ +
      ⟪block i w,block i (corr G x)⟫ + ⟪block i x,block i (fderiv ℝ (corr G) x w)⟫ = 0 := by
  have hc : ContDiff ℝ ∞ (corr G) := (hG.1.fderiv_right (m := ∞) (by decide)).clm_apply hG.1
  have HD := ((block i).hasFDerivAt.comp x (hG.1.differentiable (by decide) x).hasFDerivAt).norm_sq
  have hr := ((block i).hasFDerivAt (x := x)).inner ℝ
    ((block i).hasFDerivAt.comp x (hc.differentiable (by decide) x).hasFDerivAt)
  have hd := hr.differentiableAt.hasFDerivAt
  have H := HD.add hd
  have eq := derivative_vanishing hx hw H.differentiableAt (fun z hz => correction_constraint hG hz i)
  rw [H.fderiv] at eq
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Function.comp_def,two_nsmul] at eq
  change (⟪block i (G x),block i (fderiv ℝ G x w)⟫ + ⟪block i (G x),block i (fderiv ℝ G x w)⟫) +
    fderiv ℝ (radialPair (corr G) i) x w = 0 at eq
  rw [derivative_radial _ i x w (hc.differentiable (by decide) x)] at eq
  linarith

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

/-- Block velocities and block tangent velocities. Their signed sums give
the exact coefficients of sqrt(h) in the two unnormalized Euler updates. -/
def velocities (s : List (Field 6)) (i : Fin 3) (x : E 6) (j : Fin s.length) :=
  block i (s.get j x)

def derivatives (s : List (Field 6)) (i : Fin 3) (x w : E 6) (j : Fin s.length) :=
  block i (fderiv ℝ (s.get j) x w)

def halfCorrection (s : List (Field 6)) (i : Fin 3) (x : E 6) :=
  (1/2 : ℝ) • ∑ j : Fin s.length, block i (corr (s.get j) x)

def halfCorrectionDeriv (s : List (Field 6)) (i : Fin 3) (x w : E 6) :=
  (1/2 : ℝ) • ∑ j : Fin s.length, block i (fderiv ℝ (corr (s.get j)) x w)

theorem average_cross {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (X Y : Fin m → H) :
    signMean (fun e => ⟪noiseSum X e, noiseSum Y e⟫) = ∑ j, ⟪X j,Y j⟫ := by
  convert average_bilinear (fun i j => ⟪X j,Y i⟫) using 1
  · congr 1; funext e
    simp only [noiseSum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_assoc]

theorem position_first_zero (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V)
    {x : E 6} (hx : x ∈ r '' U) (i : Fin 3) (e : Fin s.length → Bool) :
    ⟪block i x,noiseSum (velocities s i x) e⟫ = 0 := by
  simp only [noiseSum, inner_sum, real_inner_smul_right]
  apply Finset.sum_eq_zero
  intro j _
  rw [show ⟪block i x,velocities s i x j⟫ = 0 from radial_zero (hs _ (s.get_mem j)) hx i, mul_zero]

theorem tangent_first_zero (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V)
    {x w : E 6} (hx : x ∈ r '' U) (hw : fderiv ℝ r x w = w) (i : Fin 3)
    (e : Fin s.length → Bool) :
    ⟪block i w, noiseSum (velocities s i x) e⟫ +
      ⟪block i x,noiseSum (derivatives s i x w) e⟫ = 0 := by
  simp only [noiseSum, inner_sum, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [show ⟪block i w,velocities s i x j⟫ + ⟪block i x,derivatives s i x w j⟫ = 0 from
    first_constraint (hs _ (s.get_mem j)) hx hw i, mul_zero]

theorem position_second_mean_zero (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V)
    {x : E 6} (hx : x ∈ r '' U) (i : Fin 3) :
    signMean (fun e => 2*⟪block i x,halfCorrection s i x⟫ +
      ‖noiseSum (velocities s i x) e‖^2) = 0 := by
  simp only [mean_add, signMean_const, average_noise_sq, halfCorrection, real_inner_smul_right,
    inner_sum]
  rw [← mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, one_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  simpa only [add_comm,radialPair,velocities] using correction_constraint (hs _ (s.get_mem j)) hx i

theorem tangent_second_mean_zero (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V)
    {x w : E 6} (hx : x ∈ r '' U) (hw : fderiv ℝ r x w = w) (i : Fin 3) :
    signMean (fun e => ⟪block i w,halfCorrection s i x⟫ +
      ⟪block i x,halfCorrectionDeriv s i x w⟫ +
      ⟪noiseSum (velocities s i x) e,noiseSum (derivatives s i x w) e⟫) = 0 := by
  simp only [mean_add,signMean_const,average_cross,halfCorrection,halfCorrectionDeriv,
    real_inner_smul_right,inner_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have hh := second_constraint (hs _ (s.get_mem j)) hx hw i
  unfold velocities derivatives
  linarith only [hh]

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def projectVelocity (x w : E 6) : E 6 := split.symm (fun i =>
  block i w - (tangentDefect (x,w) i / ‖block i x‖^2) • block i x)

theorem block_projection (i : Fin 3) (x w : E 6) :
    block i (projectVelocity x w) =
      block i w - (tangentDefect (x,w) i / ‖block i x‖^2) • block i x := by
  simp [block, projectVelocity]

theorem norm_square_blocks (v : E 6) : ‖v‖^2 = ∑ i, ‖block i v‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_by_blocks v v

theorem block_retract (i : Fin 3) (x : E 6) : block i (r x) = ‖block i x‖⁻¹ • block i x := by
  simp [block,r,Torus.normalize]

theorem norm_lower {x w : E 6} (small : defect (x,w) < 1/4) (i : Fin 3) :
    1/2 < ‖block i x‖^2 := by
  have H := (component_bound (x,w) i).trans_lt small
  change (‖block i x‖^2 - 1)^2 + (tangentDefect (x,w) i)^2 < 1/4 at H
  nlinarith [sq_nonneg (tangentDefect (x,w) i)]

theorem in_domain_of_small {x w : E 6} (small : defect (x,w) < 1/4) : x ∈ U := by
  intro i hz
  have hn := norm_lower small i
  change block i x = 0 at hz
  rw [hz,norm_zero] at hn; norm_num at hn

theorem project_fixed {x w : E 6} (small : defect (x,w) < 1/4) :
    fderiv ℝ r (r x) (projectVelocity x w) = projectVelocity x w := by
  have hu := in_domain_of_small small
  apply tangent_fixed (mem_image_of_mem r hu)
  intro i
  have hn : ‖block i x‖ ≠ 0 := norm_ne_zero_iff.mpr (hu i)
  rw [block_retract, block_projection, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  unfold tangentDefect; simp [hn]

theorem norm_gap_square {a : ℝ} (ha : 0 ≤ a) : (a-1)^2 ≤ (a^2-1)^2 := by
  have h : 0 ≤ (a-1)^2 * (a*(a+2)) := by positivity
  nlinarith only [h]

theorem position_projection_close {x w : E 6} (small : defect (x,w) < 1/4) :
    ‖x-r x‖^2 ≤ defect (x,w) := by
  rw [norm_square_blocks]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 < ‖block i x‖ := norm_pos_iff.mpr (in_domain_of_small small i)
  rw [map_sub,block_retract]
  have delta : block i x - ‖block i x‖⁻¹ • block i x =
      (1-‖block i x‖⁻¹) • block i x := by rw [sub_smul,one_smul]
  rw [delta,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have cancel : (1-‖block i x‖⁻¹)^2*‖block i x‖^2 = (‖block i x‖-1)^2 := by
    rw [← mul_pow, sub_mul,one_mul,inv_mul_cancel₀ hn.ne']
  rw [cancel]
  exact (norm_gap_square hn.le).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem velocity_projection_close {x w : E 6} (small : defect (x,w) < 1/4) :
    ‖w-projectVelocity x w‖^2 ≤ 2*defect (x,w) := by
  rw [norm_square_blocks,defect,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have lower := norm_lower small i
  have pos : 0 < ‖block i x‖^2 := by linarith
  rw [map_sub,block_projection,sub_sub_cancel,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have cancel : (tangentDefect (x,w) i / ‖block i x‖^2)^2*‖block i x‖^2 =
      (tangentDefect (x,w) i)^2 / ‖block i x‖^2 := by
    field_simp
  rw [cancel]
  apply (div_le_iff₀ pos).mpr
  have h1 := mul_nonneg (sq_nonneg (tangentDefect (x,w) i)) (show 0 ≤ 2*‖block i x‖^2-1 by linarith)
  have h2 := mul_nonneg (sq_nonneg (positionDefect x i)) pos.le
  nlinarith only [h1,h2]

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def projectState (y : State) : State := (r y.1,projectVelocity y.1 y.2)

theorem project_dist {y : State} (small : defect y < 1/4) :
    dist y (projectState y) ≤ 2*Real.sqrt (defect y) := by
  have P := position_projection_close small
  have V := velocity_projection_close small
  have R := Real.sq_sqrt (defect_nn y)
  have nn := Real.sqrt_nonneg (defect y)
  rw [Prod.dist_eq, max_le_iff]
  change dist y.1 (r y.1) ≤ _ ∧ dist y.2 (projectVelocity y.1 y.2) ≤ _
  simp only [dist_eq_norm]
  constructor <;> nlinarith [norm_nonneg (y.1-r y.1),norm_nonneg (y.2-projectVelocity y.1 y.2)]

/-- Quantitative conversion of vanishing on the tangent bundle into a
uniform square-root defect bound on nearby normalized ambient directions. -/
theorem transverse_bound {f : State → ℝ} (hf : ContDiff ℝ 1 f)
    (van : ∀ (x w : E 6), x ∈ r '' U → fderiv ℝ r x w = w → f (x,w) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : State, ‖y.2‖=1 → defect y < 1/4 →
      |f y| ≤ C * Real.sqrt (defect y) := by
  let K := closedBall (0 : State) 5
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:State) 5) (isCompact_closedBall _ _)
  refine ⟨2*(L:ℝ),by positivity,?_⟩
  intro y hu small
  have py := project_dist small
  have yn : dist y (0:State) ≤ 3 := by
    rw [Prod.dist_eq]; apply max_le
    · simpa using defect_bounds_position (lt_trans small (by norm_num))
    · simp [hu]
  have hroot := Real.sq_sqrt (defect_nn y)
  have rd := Real.sqrt_nonneg (defect y)
  have near : dist (projectState y) (0:State) ≤ 5 := by
    have H := dist_triangle (projectState y) y 0
    rw [dist_comm (projectState y) y] at H
    nlinarith only [H,yn,py,hroot,rd,small]
  have z0 := van _ _ (mem_image_of_mem r (in_domain_of_small small)) (project_fixed small)
  have hl := hL.dist_le_mul y (mem_closedBall.mpr (le_trans yn (by norm_num : (3:ℝ) ≤ 5)))
    (projectState y) (mem_closedBall.mpr near)
  change f (projectState y) = 0 at z0
  rw [z0,dist_zero_right,Real.norm_eq_abs] at hl
  calc
    _ ≤ _ := hl
    _ ≤ (L:ℝ) * (2*Real.sqrt (defect y)) := mul_le_mul_of_nonneg_left py L.coe_nonneg
    _ = _ := by ring

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

/-- Exact expansion in the square-root step. The final coefficient may
depend on t. Multiplication and division here are ordinary real arithmetic. -/
structure Expansion where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ

def Expansion.val (p : Expansion) (t : ℝ) :=
  p.c0 + t*(p.c1 + t*(p.c2 + t*p.c3))

def Expansion.square (p : Expansion) (t : ℝ) : Expansion :=
  ⟨p.c0^2, 2*p.c0*p.c1, p.c1^2+2*p.c0*p.c2,
    2*p.c0*p.c3 + 2*p.c1*(p.c2+t*p.c3) + t*(p.c2+t*p.c3)^2⟩

theorem Expansion.square_val (p : Expansion) (t : ℝ) :
    (p.square t).val t = (p.val t)^2 := by simp [val,square]; ring

/-- Division by a polynomial with constant coefficient one. -/
def Expansion.divide (p d : Expansion) (t : ℝ) : Expansion :=
  let c1 := p.c1 - p.c0*d.c1
  let c2 := p.c2 - c1*d.c1 - p.c0*d.c2
  ⟨p.c0,c1,c2,(p.c3 - p.c0*d.c3 - c1*(d.c2+t*d.c3) -
    c2*(d.c1+t*(d.c2+t*d.c3))) / d.val t⟩

theorem Expansion.divide_val (p d : Expansion) (t : ℝ) (hd : d.c0=1) (hne : d.val t ≠ 0) :
    (p.divide d t).val t = p.val t / d.val t := by
  apply (eq_div_iff hne).mpr
  unfold divide val at *
  rw [hd] at *
  field_simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def advanceVector (x a b : H) (t : ℝ) := x + t • a + t^2 • b

def pairExpansion (x v A W b d : H) (t : ℝ) : Expansion :=
  ⟨⟪x,v⟫, ⟪v,A⟫+⟪x,W⟫, ⟪v,b⟫+⟪x,d⟫+⟪A,W⟫, ⟪b,W⟫+⟪A,d⟫+t*⟪b,d⟫⟩

theorem pairExpansion_val (x v A W b d : H) (t : ℝ) :
    (pairExpansion x v A W b d t).val t = ⟪advanceVector x A b t,advanceVector v W d t⟫ := by
  simp only [Expansion.val,pairExpansion,advanceVector,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm v A, real_inner_comm v b]; ring

def normExpansion (x A b : H) (t : ℝ) : Expansion :=
  ⟨‖x‖^2, 2*⟪x,A⟫, 2*⟪x,b⟫+‖A‖^2, 2*⟪A,b⟫+t*‖b‖^2⟩

theorem normExpansion_val (x A b : H) (t : ℝ) :
    (normExpansion x A b t).val t = ‖advanceVector x A b t‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← pairExpansion_val]
  simp only [Expansion.val,normExpansion,pairExpansion,real_inner_self_eq_norm_sq]
  rw [real_inner_comm b A]; ring

def radialExpansion (x A b : H) (t : ℝ) : Expansion :=
  { normExpansion x A b t with c0 := ‖x‖^2-1 }

theorem radialExpansion_val (x A b : H) (t : ℝ) :
    (radialExpansion x A b t).val t = ‖advanceVector x A b t‖^2-1 := by
  rw [← normExpansion_val]; simp [radialExpansion,Expansion.val,normExpansion]; ring

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def TubeOrder (p : ℕ) (f : State → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ y : State, ‖y.2‖=1 → defect y < 1/4 →
    |f y| ≤ K * (Real.sqrt (defect y))^p

theorem order_one {f : State → ℝ} (hf : ContDiff ℝ 1 f)
    (van : ∀ (x w : E 6), x ∈ r '' U → fderiv ℝ r x w = w → f (x,w)=0) :
    TubeOrder 1 f := by simpa [TubeOrder] using transverse_bound hf van

theorem order_zero {f : State → ℝ} (hf : Continuous f) : TubeOrder 0 f := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:State) 4).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro y hu small
  have inside : y ∈ closedBall (0:State) 4 := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(defect_bounds_position (lt_trans small (by norm_num))).trans (by norm_num), by rw [hu]; norm_num⟩
  simpa [Real.norm_eq_abs] using (hK y inside).trans (le_abs_self K)

theorem TubeOrder.add {p : ℕ} {f g : State → ℝ} (F : TubeOrder p f) (G : TubeOrder p g) :
    TubeOrder p (fun y => f y + g y) := by
  obtain ⟨A,hA,hf⟩ := F; obtain ⟨B,hB,hg⟩ := G
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro y hy hd
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf y hy hd) (hg y hy hd))

theorem TubeOrder.mul {p q : ℕ} {f g : State → ℝ} (F : TubeOrder p f) (G : TubeOrder q g) :
    TubeOrder (p+q) (fun y => f y*g y) := by
  obtain ⟨A,hA,hf⟩ := F; obtain ⟨B,hB,hg⟩ := G
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro y hy hd
  simpa [abs_mul,pow_add,mul_mul_mul_comm] using
    mul_le_mul (hf y hy hd) (hg y hy hd) (abs_nonneg _) (by positivity)

theorem TubeOrder.scale {p : ℕ} {f : State → ℝ} (F : TubeOrder p f) (c : ℝ) :
    TubeOrder p (fun y => c*f y) := by
  obtain ⟨A,hA,H⟩ := F
  refine ⟨|c| * A,mul_nonneg (abs_nonneg _) hA,?_⟩
  intro y hy hd
  simpa [abs_mul,mul_assoc] using mul_le_mul_of_nonneg_left (H y hy hd) (abs_nonneg c)

theorem TubeOrder.sub {p : ℕ} {f g : State → ℝ} (F : TubeOrder p f) (G : TubeOrder p g) :
    TubeOrder p (fun y => f y - g y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using F.add (G.scale (-1))

theorem order_sum {ι : Type*} [Fintype ι] {p : ℕ} {f : ι → State → ℝ}
    (H : ∀ i, TubeOrder p (f i)) : TubeOrder p (fun y => ∑ i, f i y) := by
  classical
  choose K nn bound using H
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => nn i),?_⟩
  intro y hy hd
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => bound i y hy hd))

theorem order_mean {m p : ℕ} {f : (Fin m → Bool) → State → ℝ}
    (H : ∀ e, TubeOrder p (f e)) :
    TubeOrder p (fun y => signMean (fun e => f e y)) := by
  simpa only [signMean,div_eq_inv_mul] using (order_sum H).scale ((2:ℝ)^m)⁻¹

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def posNoise (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) :=
  noiseSum (fun j => s.get j y.1) e

def posDrift (s : List (Field 6)) (y : State) :=
  (1/2 : ℝ) • ∑ j : Fin s.length, corr (s.get j) y.1

def updated (s : List (Field 6)) (y : State) (t : ℝ) (e : Fin s.length → Bool) : State :=
  (advanceVector y.1 (posNoise s y e) (posDrift s y) t, vector s y t e)

theorem block_posNoise (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) :
    block i (posNoise s y e) = noiseSum (velocities s i y.1) e := by
  simp [posNoise,noiseSum,velocities,map_sum]

theorem block_W (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) :
    block i (W s y e) = noiseSum (derivatives s i y.1 y.2) e := by
  simp [W,noiseSum,noiseJac,derivatives,map_sum]

theorem block_posDrift (s : List (Field 6)) (y : State) (i : Fin 3) :
    block i (posDrift s y) = halfCorrection s i y.1 := by
  simp [posDrift,halfCorrection,map_sum]

theorem block_B (s : List (Field 6)) (y : State) (i : Fin 3) :
    block i (B s y) = halfCorrectionDeriv s i y.1 y.2 := by
  simp [B,driftJac,halfCorrectionDeriv,map_sum]

def posExp (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) (t : ℝ) :=
  radialExpansion (block i y.1) (noiseSum (velocities s i y.1) e) (halfCorrection s i y.1) t

def tanExp (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) (t : ℝ) :=
  pairExpansion (block i y.1) (block i y.2) (noiseSum (velocities s i y.1) e)
    (noiseSum (derivatives s i y.1 y.2) e) (halfCorrection s i y.1) (halfCorrectionDeriv s i y.1 y.2) t

def denExp (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (t : ℝ) :=
  normExpansion y.2 (W s y e) (B s y) t

theorem posExp_val (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) (t : ℝ) :
    (posExp s y e i t).val t = positionDefect (updated s y t e).1 i := by
  rw [posExp,radialExpansion_val]; simp [updated, positionDefect, advanceVector,block_posNoise,block_posDrift]

theorem tanExp_val (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) (t : ℝ) :
    (tanExp s y e i t).val t = tangentDefect (updated s y t e) i := by
  rw [tanExp,pairExpansion_val]
  simp [updated,tangentDefect,advanceVector,vector,block_posNoise,block_posDrift,block_W,block_B,add_right_comm]

theorem denExp_val (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (t : ℝ) :
    (denExp s y e t).val t = ‖(updated s y t e).2‖^2 := by
  rw [denExp,normExpansion_val]; simp [updated,advanceVector,vector,add_right_comm]

def Expansion.safeDivide (p d : Expansion) (t : ℝ) : Expansion :=
  let c1 := p.c1 - p.c0*d.c1
  let c2 := p.c2 - c1*d.c1 - p.c0*d.c2
  ⟨p.c0,c1,c2,(p.c3 - p.c0*d.c3 - c1*(d.c2+t*d.c3) -
    c2*(d.c1+t*(d.c2+t*d.c3))) / max (1/4) (d.val t)⟩

theorem Expansion.safeDivide_val (p d : Expansion) (t : ℝ) (hd : d.c0=1) (large : 1/4 ≤ d.val t) :
    (p.safeDivide d t).val t = p.val t / d.val t := by
  have E : p.safeDivide d t = p.divide d t := by simp only [safeDivide,divide,max_eq_right large]
  rw [E,divide_val p d t hd (ne_of_gt (lt_of_lt_of_le (by norm_num) large))]

def Expansion.add (p q : Expansion) : Expansion :=
  ⟨p.c0+q.c0,p.c1+q.c1,p.c2+q.c2,p.c3+q.c3⟩

theorem Expansion.add_val (p q : Expansion) (t : ℝ) :
    (p.add q).val t = p.val t + q.val t := by simp [add,val]; ring

def defectExp (s : List (Field 6)) (y : State) (e : Fin s.length → Bool) (i : Fin 3) (t : ℝ) :=
  ((posExp s y e i t).square t).add
    (((tanExp s y e i t).square t).safeDivide (denExp s y e t) t)

theorem defectExp_val (s : List (Field 6)) (y : State) (hu : ‖y.2‖=1) (e : Fin s.length → Bool)
    (t : ℝ) (large : 1/4 ≤ ‖(updated s y t e).2‖^2) :
    ∑ i, (defectExp s y e i t).val t =
      defect ((updated s y t e).1,direction (updated s y t e).2) := by
  unfold defect
  apply Finset.sum_congr rfl
  intro i _
  have den := denExp_val s y e t
  rw [defectExp,Expansion.add_val,Expansion.safeDivide_val,Expansion.square_val,Expansion.square_val,
    posExp_val,tanExp_val,den]
  · simp [tangentDefect,direction,real_inner_smul_right,div_eq_inv_mul,mul_pow]
  · change ‖y.2‖^2=1; rw [hu,one_pow]
  · rw [den]; exact large

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

theorem mean_sub {m : ℕ} (f g : (Fin m → Bool) → ℝ) :
    signMean (fun e => f e-g e) = signMean f-signMean g := by
  unfold signMean; rw [Finset.sum_sub_distrib,sub_div]

theorem square_order (m : ℕ) {r : State → ℝ} {a b : (Fin m → Bool) → State → ℝ}
    (hr : TubeOrder 1 r) (ha : ∀ e, TubeOrder 1 (a e))
    (hb : TubeOrder 1 (fun y => signMean (fun e => b e y))) :
    TubeOrder 2 (fun y => signMean (fun e => (a e y)^2+2*r y*b e y)) := by
  have H := (order_mean (fun e => (ha e).mul (ha e))).add ((hr.scale 2).mul hb)
  simpa only [mean_add,mean_scale,pow_two] using H

theorem divide_order (m : ℕ) {r : State → ℝ} {a b d1 d2 : (Fin m → Bool) → State → ℝ}
    (hr : TubeOrder 1 r) (ha : ∀ e, TubeOrder 1 (a e))
    (hb : TubeOrder 1 (fun y => signMean (fun e => b e y)))
    (hd1 : ∀ e, TubeOrder 0 (d1 e)) (hd2 : ∀ e, TubeOrder 0 (d2 e)) :
    TubeOrder 2 (fun y => signMean (fun e => (a e y)^2+2*r y*b e y -
      (2*r y*a e y-(r y)^2*d1 e y)*d1 e y - (r y)^2*d2 e y)) := by
  have first e := (((hr.scale 2).mul (ha e)).sub ((hr.mul hr).mul (hd1 e))).mul (hd1 e)
  have last e := (hr.mul hr).mul (hd2 e)
  have H := ((square_order m hr ha hb).sub (order_mean first)).sub (order_mean last)
  simpa only [mean_sub,pow_two] using H

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

theorem smooth_primitives (s : List (Field 6)) (hs : ∀ V ∈ s, ContDiff ℝ ∞ V)
    (e : Fin s.length → Bool) :
    ContDiff ℝ ∞ (fun y : State => posNoise s y e) ∧ ContDiff ℝ ∞ (posDrift s) ∧
    ContDiff ℝ ∞ (fun y : State => W s y e) ∧ ContDiff ℝ ∞ (B s) := by
  have HC (j : Fin s.length) : ContDiff ℝ ∞ (corr (s.get j)) :=
    ((hs _ (s.get_mem j)).fderiv_right (m := ∞) (by decide)).clm_apply (hs _ (s.get_mem j))
  refine ⟨?_,?_,?_,?_⟩
  · unfold posNoise noiseSum
    exact ContDiff.sum (fun j _ => ((hs _ (s.get_mem j)).comp contDiff_fst).const_smul _)
  · unfold posDrift
    exact (ContDiff.sum (fun j _ => (HC j).comp contDiff_fst)).const_smul _
  · unfold W noiseSum noiseJac
    exact ContDiff.sum (fun j _ => (((((hs _ (s.get_mem j)).fderiv_right (m := ∞) (by decide)).comp
      contDiff_fst).clm_apply contDiff_snd)).const_smul _)
  · unfold B driftJac
    exact (ContDiff.sum (fun j _ => (((HC j).fderiv_right (m := ∞) (by decide)).comp
      contDiff_fst).clm_apply contDiff_snd)).const_smul _

theorem smooth_mean {m : ℕ} {f : (Fin m → Bool) → State → ℝ}
    (h : ∀ e, ContDiff ℝ ∞ (f e)) :
    ContDiff ℝ ∞ (fun y => signMean (fun e => f e y)) := by
  unfold signMean
  exact (ContDiff.sum (fun e _ => h e)).div_const _

/-- Auxiliary orders for the six constraint coordinates, with the
finite-sign covariance identities applied before bounding the drift. -/
theorem coordinate_orders (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V) (i : Fin 3) :
    TubeOrder 2 (fun y => signMean (fun e => (defectExp s y e i 0).c2)) := by
  let p := fun (e : Fin s.length → Bool) (y : State) => posExp s y e i 0
  let v := fun (e : Fin s.length → Bool) (y : State) => tanExp s y e i 0
  let d := fun (e : Fin s.length → Bool) (y : State) => denExp s y e 0
  have smooth := smooth_primitives s (fun V h => (hs V h).1)
  have xS := (block i).contDiff.comp (contDiff_fst (F := E 6) (n := ∞))
  have uS := (block i).contDiff.comp (contDiff_snd (E := E 6) (n := ∞))
  have A e := (block i).contDiff.comp (smooth e).1
  have Y e := (block i).contDiff.comp (smooth e).2.2.1
  have bv := (block i).contDiff.comp (smooth (fun _ => false)).2.1
  have du := (block i).contDiff.comp (smooth (fun _ => false)).2.2.2
  have baseP : TubeOrder 1 (fun y : State => positionDefect y.1 i) := by
    apply order_one ((xS.norm_sq ℝ).sub contDiff_const |>.of_le (by decide))
    intro x w hx _; simp [unit_block hx]
  have baseT : TubeOrder 1 (fun y : State => tangentDefect y i) := by
    apply order_one ((xS.inner ℝ uS).of_le (by decide))
    intro x w hx hw; exact orth_of_fixed hx hw i
  have P1 (e) : TubeOrder 1 (fun y => (p e y).c1) := by
    apply order_one
    · change ContDiff ℝ 1 (fun y : State => 2 * ⟪block i y.1, noiseSum (velocities s i y.1) e⟫)
      simp_rw [← block_posNoise s _ e i]
      exact (contDiff_const.mul (xS.inner ℝ (A e))).of_le (by decide)
    · intro x w hx _; change 2*_ = 0; rw [position_first_zero s hs hx i e,mul_zero]
  have T1 (e) : TubeOrder 1 (fun y => (v e y).c1) := by
    apply order_one
    · change ContDiff ℝ 1 (fun y : State => ⟪block i y.2, noiseSum (velocities s i y.1) e⟫ +
        ⟪block i y.1,noiseSum (derivatives s i y.1 y.2) e⟫)
      simp_rw [← block_posNoise s _ e i, ← block_W s _ e i]
      exact ((uS.inner ℝ (A e)).add (xS.inner ℝ (Y e))).of_le (by decide)
    · intro x w hx hw; exact tangent_first_zero s hs hx hw i e
  have P2 : TubeOrder 1 (fun y => signMean (fun e => (p e y).c2)) := by
    apply order_one
    · apply ContDiff.of_le _ (show (1:WithTop ℕ∞) ≤ ∞ by decide)
      apply smooth_mean; intro e
      change ContDiff ℝ ∞ (fun y : State => 2*⟪block i y.1,halfCorrection s i y.1⟫ +
        ‖noiseSum (velocities s i y.1) e‖^2)
      simp_rw [← block_posDrift s _ i, ← block_posNoise s _ e i]
      exact (contDiff_const.mul (xS.inner ℝ bv)).add ((A e).norm_sq ℝ)
    · intro x w hx _; exact position_second_mean_zero s hs hx i
  have T2 : TubeOrder 1 (fun y => signMean (fun e => (v e y).c2)) := by
    apply order_one
    · apply ContDiff.of_le _ (show (1:WithTop ℕ∞) ≤ ∞ by decide)
      apply smooth_mean; intro e
      change ContDiff ℝ ∞ (fun y : State => ⟪block i y.2,halfCorrection s i y.1⟫+
        ⟪block i y.1,halfCorrectionDeriv s i y.1 y.2⟫ +
        ⟪noiseSum (velocities s i y.1) e,noiseSum (derivatives s i y.1 y.2) e⟫)
      simp_rw [← block_posDrift s _ i, ← block_posNoise s _ e i, ← block_W s _ e i, ← block_B s _ i]
      exact ((uS.inner ℝ bv).add (xS.inner ℝ du)).add ((A e).inner ℝ (Y e))
    · intro x w hx hw; exact tangent_second_mean_zero s hs hx hw i
  have u : ContDiff ℝ ∞ (fun y : State => y.2) := contDiff_snd
  have d1 e : TubeOrder 0 (fun y => (d e y).c1) := order_zero
    ((contDiff_const.mul (u.inner ℝ (smooth e).2.2.1)).continuous)
  have d2 e : TubeOrder 0 (fun y => (d e y).c2) := order_zero
    (((contDiff_const.mul (u.inner ℝ (smooth e).2.2.2)).add ((smooth e).2.2.1.norm_sq ℝ)).continuous)
  have result := (square_order _ baseP P1 P2).add (divide_order _ baseT T1 T2 d1 d2)
  change TubeOrder 2 (fun y => signMean (fun e => _ + _))
  simp_rw [mean_add]
  exact result

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

theorem centered_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (u : H) (Y : Fin m → H) :
    signMean (fun e => ⟪u,noiseSum Y e⟫) = 0 := by
  simp only [noiseSum,inner_sum,real_inner_smul_right,signMean_sum,signMean_mul_const,
    mean_weight,zero_mul,Finset.sum_const_zero]

theorem coeff1_zero (s : List (Field 6)) (y : State) (i : Fin 3) (t : ℝ) :
    signMean (fun e => (defectExp s y e i t).c1) = 0 := by
  simp only [defectExp,Expansion.add,Expansion.square,Expansion.safeDivide,posExp,tanExp,denExp,
    radialExpansion,normExpansion,pairExpansion,W,mean_add,mean_sub,mean_scale,centered_inner,
    mul_zero,add_zero,sub_zero]

def cubic (s : List (Field 6)) (z : State × ℝ) :=
  ∑ i, signMean (fun e => (defectExp s z.1 e i z.2).c3)

def quadratic (s : List (Field 6)) (y : State) :=
  ∑ i, signMean (fun e => (defectExp s y e i 0).c2)

theorem signed_expansion (s : List (Field 6)) (y : State) (hu : ‖y.2‖=1) (t : ℝ)
    (large : ∀ e, 1/4 ≤ ‖(updated s y t e).2‖^2) :
    signMean (fun e => defect ((updated s y t e).1,direction (updated s y t e).2)) =
      defect y + t^2 * quadratic s y + t^3 * cubic s (y,t) := by
  have E (e : Fin s.length → Bool) := defectExp_val s y hu e t (large e)
  simp_rw [← E, signMean_sum]
  unfold defect quadratic cubic
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have Z (e) : (defectExp s y e i t).c0 =
      (positionDefect y.1 i)^2 + (tangentDefect y i)^2 := rfl
  have Q (e) : (defectExp s y e i t).c2 = (defectExp s y e i 0).c2 := rfl
  simp only [Expansion.val,Z,Q,mean_add,mean_scale,signMean_const,coeff1_zero]
  ring

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

def CoeffContinuous {X : Type*} [TopologicalSpace X] (p : X → Expansion) : Prop :=
  Continuous (fun z => (p z).c0) ∧ Continuous (fun z => (p z).c1) ∧
  Continuous (fun z => (p z).c2) ∧ Continuous (fun z => (p z).c3)

section
variable {X : Type*} [TopologicalSpace X] {p d : X → Expansion} {t : X → ℝ}

theorem CoeffContinuous.val (P : CoeffContinuous p) (ht : Continuous t) :
    Continuous (fun z => (p z).val (t z)) := by
  obtain ⟨h0,h1,h2,h3⟩ := P
  unfold Expansion.val; fun_prop

theorem CoeffContinuous.add (P : CoeffContinuous p) (D : CoeffContinuous d) :
    CoeffContinuous (fun z => (p z).add (d z)) :=
  ⟨P.1.add D.1, P.2.1.add D.2.1, P.2.2.1.add D.2.2.1, P.2.2.2.add D.2.2.2⟩

theorem CoeffContinuous.square (P : CoeffContinuous p) (ht : Continuous t) :
    CoeffContinuous (fun z => (p z).square (t z)) := by
  obtain ⟨h0,h1,h2,h3⟩ := P
  unfold CoeffContinuous Expansion.square
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem CoeffContinuous.div (P : CoeffContinuous p) (D : CoeffContinuous d) (ht : Continuous t) :
    CoeffContinuous (fun z => (p z).safeDivide (d z) (t z)) := by
  have dv := D.val ht
  obtain ⟨h0,h1,h2,h3⟩ := P; obtain ⟨k0,k1,k2,k3⟩ := D
  unfold CoeffContinuous Expansion.safeDivide
  dsimp only
  refine ⟨h0,by fun_prop,by fun_prop,?_⟩
  apply Continuous.div
  · fun_prop
  · exact continuous_const.max dv
  · intro z; exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x v A W b d' : X → H}

theorem cont_pair_exp (hx : Continuous x) (hv : Continuous v) (ha : Continuous A) (hw : Continuous W)
    (hb : Continuous b) (hd : Continuous d') (ht : Continuous t) :
    CoeffContinuous (fun z => pairExpansion (x z) (v z) (A z) (W z) (b z) (d' z) (t z)) := by
  unfold pairExpansion CoeffContinuous
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem cont_norm_exp (hx : Continuous x) (ha : Continuous A) (hb : Continuous b) (ht : Continuous t) :
    CoeffContinuous (fun z => normExpansion (x z) (A z) (b z) (t z)) := by
  unfold normExpansion CoeffContinuous
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩
end

abbrev Region := State × ℝ

theorem cubic_cont (s : List (Field 6)) (hs : ∀ V ∈ s, ContDiff ℝ ∞ V) : Continuous (cubic s) := by
  unfold cubic
  apply continuous_finsetSum; intro i _
  unfold signMean
  apply Continuous.div_const; apply continuous_finsetSum; intro e _
  obtain ⟨hA,hb,hW,hB⟩ := smooth_primitives s hs e
  have hx : Continuous (fun z : Region => z.1.1) := continuous_fst.comp continuous_fst
  have hv : Continuous (fun z : Region => z.1.2) := continuous_snd.comp continuous_fst
  have A := hA.continuous.comp (continuous_fst (Y := ℝ))
  have b := hb.continuous.comp (continuous_fst (Y := ℝ))
  have Y := hW.continuous.comp (continuous_fst (Y := ℝ))
  have d := hB.continuous.comp (continuous_fst (Y := ℝ))
  have pos : CoeffContinuous (fun z : Region => posExp s z.1 e i z.2) := by
    unfold posExp radialExpansion
    simp_rw [← block_posNoise s _ e i, ← block_posDrift s _ i]
    have hn := cont_norm_exp ((block i).continuous.comp hx) ((block i).continuous.comp A)
      ((block i).continuous.comp b) continuous_snd
    exact ⟨hn.1.sub continuous_const,hn.2⟩
  have tanE : CoeffContinuous (fun z : Region => tanExp s z.1 e i z.2) := by
    unfold tanExp
    simp_rw [← block_posNoise s _ e i, ← block_posDrift s _ i, ← block_W s _ e i, ← block_B s _ i]
    exact cont_pair_exp ((block i).continuous.comp hx) ((block i).continuous.comp hv)
      ((block i).continuous.comp A) ((block i).continuous.comp Y) ((block i).continuous.comp b)
      ((block i).continuous.comp d) continuous_snd
  have den : CoeffContinuous (fun z : Region => denExp s z.1 e z.2) := cont_norm_exp hv Y d continuous_snd
  exact ((pos.square continuous_snd).add ((tanE.square continuous_snd).div den continuous_snd)).2.2.2

def unitRegion : Set State := closedBall (0:E 6) 3 ×ˢ sphere (0:E 6) 1

theorem small_in_unitRegion {y : State} (hu : ‖y.2‖=1) (small : defect y < 1/4) : y ∈ unitRegion :=
  ⟨by simpa using defect_bounds_position (lt_trans small (by norm_num)), by simpa using hu⟩

theorem compact_region : IsCompact unitRegion := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)

theorem safe_mesh (s : List (Field 6)) (hs : ∀ V ∈ s, ContDiff ℝ ∞ V) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ unitRegion, ∀ t : ℝ, |t| < η → ∀ e,
      1/4 ≤ ‖(updated s y t e).2‖^2 := by
  let safe : Set Region := ⋂ e : Fin s.length → Bool, {z | 1/4 < ‖vector s z.1 z.2 e‖^2}
  have op : IsOpen safe := isOpen_iInter_of_finite (fun e => isOpen_lt continuous_const
    ((continuous_vector hs e).norm.pow 2))
  have subset : unitRegion ×ˢ ({0} : Set ℝ) ⊆ safe := by
    rintro ⟨y,t⟩ ⟨hy,hz⟩
    have h0 : t=0 := hz
    have h1 : ‖y.2‖=1 := by simpa using hy.2
    apply Set.mem_iInter.mpr; intro e
    change (1:ℝ)/4 < ‖vector s y t e‖^2
    norm_num [h0,vector,h1]
  obtain ⟨N,I,_,opI,incY,inc0,inc⟩ := generalized_tube_lemma compact_region
    (isCompact_singleton (x := (0:ℝ))) op subset
  obtain ⟨η,pos,ball⟩ := Metric.isOpen_iff.mp opI 0 (inc0 (by simp))
  refine ⟨η,pos,?_⟩
  intro y hy t ht e
  have h : (y,t) ∈ safe := inc ⟨incY hy,ball (by simpa [Real.dist_eq] using ht)⟩
  exact le_of_lt (Set.mem_iInter.mp h e)

end
end MO475330Work

namespace MO475330Work
open OMA.S_mo_475330 Torus Set Metric Filter
open scoped RealInnerProductSpace ContDiff Topology BigOperators
noncomputable section

theorem near_defect_mean (s : List (Field 6)) (hs : ∀ V ∈ s, smoothTangent U r V) :
    ∃ Q M η : ℝ, 0 ≤ Q ∧ 0 ≤ M ∧ 0 < η ∧ ∀ (y : State),
    ‖y.2‖=1 → defect y < 1/4 → ∀ t : ℝ, 0 ≤ t → t < η →
    (∀ e, 1/4 ≤ ‖(updated s y t e).2‖^2) ∧
    signMean (fun e => defect ((updated s y t e).1, direction (updated s y t e).2)) ≤
      (1+Q*t^2)*defect y + M*t^3 := by
  obtain ⟨Q,hQ,qbound⟩ := order_sum (coordinate_orders s hs)
  have smooth := fun V h => (hs V h).1
  obtain ⟨η,hη,safe⟩ := safe_mesh s smooth
  obtain ⟨M,MB⟩ := (compact_region.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).bddAbove_image
    (cubic_cont s smooth).continuousOn
  refine ⟨Q,|M|,min 1 η,hQ,abs_nonneg _,lt_min zero_lt_one hη,?_⟩
  intro y hu small t ht tsmall
  have inside := small_in_unitRegion hu small
  have large := safe y inside t (by simpa [abs_of_nonneg ht] using (tsmall.trans_le (min_le_right _ _)))
  refine ⟨large,?_⟩
  rw [signed_expansion s y hu t large]
  have Qb : quadratic s y ≤ Q*defect y := by
    have H := qbound y hu small
    rw [Real.sq_sqrt (defect_nn _)] at H
    exact (le_abs_self _).trans H
  have Mt : cubic s (y,t) ≤ |M| := (MB (mem_image_of_mem _
    (show (y,t) ∈ unitRegion ×ˢ Icc 0 1 from ⟨inside, ht,tsmall.le.trans (min_le_left _ _)⟩))).trans
    (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_left Qb (sq_nonneg t),mul_le_mul_of_nonneg_left Mt (pow_nonneg ht 3)]

theorem next_position (s : List (Field 6)) (y : Jet 6) (u : E 6) {h : ℝ} (hh : 0 ≤ h)
    (e : Fin s.length → Bool) : (nextJet 0 s h y e).1 = (updated s (y.1,u) (Real.sqrt h) e).1 := by
  simp only [nextJet,step,updated,advanceVector,posNoise,noiseSum,posDrift,corr,weight,Real.sq_sqrt hh,
    Pi.zero_apply,zero_add]
  exact add_right_comm _ _ _

theorem direction_smul {a : ℝ} (ha : 0 < a) (w : E 6) : direction (a • w) = direction w := by
  simp [direction,norm_smul,Real.norm_of_nonneg ha.le,smul_smul,ha.ne',mul_comm]

theorem scaled_step (s : List (Field 6)) (hs : ∀ V ∈ s, ContDiff ℝ ∞ V)
    (y : Jet 6) {δ h : ℝ} (hh : 0 ≤ h) (hn : y.2 initialV ≠ 0)
    (e : Fin s.length → Bool)
    (large : 1/4 ≤ ‖(updated s (y.1,direction (y.2 initialV)) (Real.sqrt h) e).2‖^2) :
    scaledDefect δ (nextJet 0 s h y e) =
      defect ((updated s (y.1,direction (y.2 initialV)) (Real.sqrt h) e).1,
        direction (updated s (y.1,direction (y.2 initialV)) (Real.sqrt h) e).2) / δ := by
  let z : State := (y.1,direction (y.2 initialV))
  let v' := vector s z (Real.sqrt h) e
  have nonzero : v' ≠ 0 := by
    change 1/4 ≤ ‖v'‖^2 at large; intro H; rw [H,norm_zero] at large; norm_num at large
  have stepV : (nextJet 0 s h y e).2 initialV = ‖y.2 initialV‖ • v' :=
    jet_to_vector s hs initialV y hh e hn
  have hn' : (nextJet 0 s h y e).2 initialV ≠ 0 := stepV ▸ smul_ne_zero (norm_ne_zero_iff.mpr hn) nonzero
  rw [scaledDefect, if_neg hn', stepV,direction_smul (norm_pos_iff.mpr hn),next_position s y z.2 hh e]
  rfl

theorem local_defect : LocalDefectEstimate := by
  intro s hs δmax hmax
  obtain ⟨Q,M,η,hQ,hM,hη,bound⟩ := near_defect_mean s hs
  let δ := min δmax (1/4)
  have hδ : 0 < δ := lt_min hmax (by norm_num)
  let C := max Q (M/δ)
  have QC : Q ≤ C := le_max_left _ _
  have MC : M/δ ≤ C := le_max_right _ _
  refine ⟨δ,hδ,min_le_left _ _,C,η^2,hQ.trans QC,by positivity,?_⟩
  intro h hp hsmall y hy
  have hn : y.2 initialV ≠ 0 := by intro Hz; simp [scaledDefect,Hz] at hy
  let z : State := (y.1,direction (y.2 initialV))
  have ds : defect z < δ := by simpa [z, scaledDefect,hn,div_lt_iff₀ hδ] using hy
  let t := Real.sqrt h
  have tpos : 0 ≤ t := Real.sqrt_nonneg _
  have sq : t^2=h := Real.sq_sqrt hp.le
  have small : t < η := by nlinarith
  obtain ⟨large,H⟩ := bound z (direction_unit hn) (ds.trans_le (min_le_right _ _)) t tpos small
  have bound' := (div_le_div_iff_of_pos_right hδ).2 H
  unfold jetMean
  simp_rw [scaled_step s (fun V h => (hs V h).1) y hp.le hn _ (large _), div_eq_inv_mul, mean_scale]
  rw [scaledDefect, if_neg hn]
  change δ⁻¹ * signMean (fun e => defect ((updated s z t e).1,direction (updated s z t e).2)) ≤
    (1+C*h)*(defect z / δ) + C*h*Real.sqrt h
  rw [← div_eq_inv_mul]
  apply bound'.trans
  have monot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right QC hp.le) (div_nonneg (defect_nn z) hδ.le)
  have err := mul_le_mul_of_nonneg_right MC (mul_nonneg hp.le tpos)
  rw [show t^3=h*t by rw [← sq]; ring, sq]
  change _ ≤ (1+C*h)*(defect z/δ)+C*h*t
  simp only [div_eq_mul_inv] at monot err ⊢
  linarith only [monot,err]

end
end MO475330Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475330.main) := by
  exact MO475330Work.root_of_defect_estimate MO475330Work.local_defect
