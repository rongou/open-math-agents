import OMAStatements.S_oeis_a279609

-- Credit: @yxchen-leo
-- Robin bounds the endpoints of a power law interpolating two consecutive
-- colossally abundant numbers. Convexity extends the bound across the interval.
namespace OMA.R_oeis_a279609_R1

open Real Set OMA.S_oeis_a279609

private theorem interpolate {a b e C K s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : s ∈ Icc a b)
    (hl : C * exp (e*a) ≤ K * log a) (hr : C * exp (e*b) ≤ K * log b) :
    C * exp (e*s) ≤ K * log s := by
  have hExp : ConvexOn ℝ (Ioi 0) (fun x : ℝ => exp (e*x)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := convexOn_exp.2 (mem_univ (e*x)) (mem_univ (e*y)) hu hv huv
    simpa only [smul_eq_mul, mul_add, mul_left_comm e] using h
  have hfun : ConvexOn ℝ (Ioi 0) (fun x : ℝ => C * exp (e*x) - K * log x) :=
    (hExp.smul hC).sub (strictConcaveOn_log_Ioi.concaveOn.smul hK)
  have hmax := hfun.le_max_of_mem_Icc ha hb hs
  exact sub_nonpos.mp (hmax.trans (max_le (sub_nonpos.mpr hl) (sub_nonpos.mpr hr)))

private theorem slope_step {a b e C K : ℝ} {g : ℝ → ℝ}
    (ha : 100 ≤ a) (hab : a ≤ b) (he : 0 < e) (hC : 0 < C) (hK : 0 < K)
    (hl : C * exp (e*a) ≤ K * log a) (hr : C * exp (e*b) ≤ K * log b)
    (hcap : ∀ s ∈ Icc a b, e * s * log s ≤ 3/2)
    (hg : Continuous g)
    (hg' : ∀ s : ℝ, 100 ≤ s → ∃ d : ℝ, HasDerivAt g d s ∧
      exp s * (K * (log s + (3/2)/s)) ≤ d) :
    g a - exp a * (C * exp (e*a)) ≤ g b - exp b * (C * exp (e*b)) := by
  let f (s : ℝ) := g s - exp s * (C * exp (e*s))
  have hcontinuous : Continuous f := by dsimp [f]; fun_prop
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) : ∃ w, HasDerivAt f w s ∧ 0 ≤ w := by
    have hs100 : 100 ≤ s := ha.trans hs.1.le
    have hspos : 0 < s := by linarith
    have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨d, hd, hdge⟩ := hg' s hs100
    have hi := interpolate (by linarith : 0<a) (by linarith : 0<b) hC.le hK.le hsI hl hr
    have hc : e * log s ≤ (3/2)/s := by
      apply (le_div_iff₀ hspos).mpr
      simpa [mul_right_comm] using hcap s hsI
    have bound : (1+e) * (C * exp (e*s)) ≤ K * (log s + (3/2)/s) := calc
      _ ≤ (1+e) * (K * log s) := mul_le_mul_of_nonneg_left hi (by linarith)
      _ = K * (log s + e * log s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (log s)) hc) hK.le
    have hlin : HasDerivAt (fun x : ℝ => e*x) e s := by
      apply hasDerivAt_const_mul
    have hpow : HasDerivAt (fun x : ℝ => exp x * (C * exp (e*x)))
        (exp s * ((1+e) * (C * exp (e*s)))) s := by
      rw [show exp s * ((1+e) * (C * exp (e*s))) =
        exp s * (C * exp (e*s)) + exp s * (C * (exp (e*s) * e)) by ring]
      exact (Real.hasDerivAt_exp s).mul (hlin.exp.const_mul C)
    exact ⟨_, hd.sub hpow,
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left bound (exp_pos s).le).trans hdge)⟩
  have hmono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcontinuous.continuousOn
    · rw [interior_Icc]
      intro x hx
      obtain ⟨w, hd, _⟩ := hderiv x hx
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨w, hd, hw⟩ := hderiv x hx
      rwa [hd.deriv]
  exact hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem chain {P : ℕ → Prop} {f : ℕ → ℤ}
    (h : ∀ m n : ℕ, P m → P n → m < n → (∀ k, m < k → k < n → ¬ P k) → f m ≤ f n)
    (m n : ℕ) (hm : P m) (hn : P n) (hmn : m < n) : f m ≤ f n := by
  suffices H : ∀ d a b : ℕ, b-a=d → P a → P b → a<b → f a ≤ f b from H _ m n rfl hm hn hmn
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd ha hb hab
    by_cases gap : ∃ k, a < k ∧ k < b ∧ P k
    · obtain ⟨k, hak, hkb, hk⟩ := gap
      exact le_trans (ih (k-a) (by omega) a k rfl ha hk hak)
        (ih (b-k) (by omega) k b rfl hk hb hkb)
    · exact h a b ha hb hab (fun k hak hkb hk => gap ⟨k,hak,hkb,hk⟩)

/-- Finite prefix. At parameter t = 65536 the last maximizer has log about
65587.809, and the next maximizer is at least twice as large. -/
def H1 : Prop :=
  ∀ m n : ℕ, IsCA m → IsCA n → m < n → log (n : ℝ) ≤ 65588 → F m ≤ F n

/-- The supporting exponent and its explicit size bound on a tail interval. -/
def H2 : Prop :=
  ∀ m n : ℕ, IsCA m → IsCA n → m < n →
    (∀ k : ℕ, m < k → k < n → ¬ IsCA k) → 65588 < log (n : ℝ) →
    5040 < m ∧ 100 ≤ log (m : ℝ) ∧
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧
      C * exp (e * log m) = (ArithmeticFunction.sigma 1 m : ℝ) / m ∧
      C * exp (e * log n) = (ArithmeticFunction.sigma 1 n : ℝ) / n ∧
      ∀ s ∈ Icc (log m) (log n), e * s * log s ≤ 3 / 2

/-- Robin's divisor inequality (its non-strict version suffices). -/
def H3 : Prop :=
  ∀ n : ℕ, 5040 < n →
    (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ exp eulerMascheroniConstant * log (log n)

/-- Smooth interpolation of the harmonic expression in the coordinate s=log x.
Its derivative lower bound is an elementary real inequality. -/
def H4 : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ k : ℕ, 0 < k → g (log k) =
      ((harmonic k : ℚ) : ℝ) + exp ((harmonic k : ℚ) : ℝ) * log ((harmonic k : ℚ) : ℝ)) ∧
    ∀ s : ℝ, 100 ≤ s → ∃ d : ℝ, HasDerivAt g d s ∧
      exp s * (exp eulerMascheroniConstant * (log s + (3/2)/s)) ≤ d

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a279609.main := by
  intro small support robin smooth
  obtain ⟨g, hg, values, slope⟩ := smooth
  intro m n hm hn hmn
  apply chain (P := IsCA) (f := F) ?_ m n hm hn hmn
  intro a b ha hb hab hadj
  by_cases hcut : log (b : ℝ) ≤ 65588
  · exact small a b ha hb hab hcut
  obtain ⟨hm0, hstart, e, C, he, hC, hleft, hright, hcap⟩ :=
    support a b ha hb hab hadj (lt_of_not_ge hcut)
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hab' : log (a : ℝ) ≤ log (b : ℝ) := Real.log_le_log ha0 (by exact_mod_cast hab.le)
  have h := slope_step hstart hab' he hC (exp_pos eulerMascheroniConstant)
    (hleft.trans_le (robin a hm0)) (hright.trans_le (robin b (by omega))) hcap hg slope
  rw [values a (by omega), values b (by omega), exp_log ha0, exp_log hb0, hleft, hright,
    mul_div_cancel₀ _ ha0.ne', mul_div_cancel₀ _ hb0.ne'] at h
  simpa only [F, Int.floor_sub_natCast] using Int.floor_mono h

/-- The published strict Robin divisor bound implies the normalized bound H3.
See https://math.mit.edu/~drew/grh/ArithSolution.lean, theorem `robin_inequality`. -/
theorem h3_of_strictRobin
    (hRobin : ∀ n : ℕ, 5040 < n →
      (ArithmeticFunction.sigma 1 n : ℝ) <
        exp eulerMascheroniConstant * (n : ℝ) * log (log (n : ℝ))) : H3 := by
  intro n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (div_le_iff₀ hn_pos).2
  rw [mul_right_comm]
  exact (hRobin n hn).le

end OMA.R_oeis_a279609_R1
