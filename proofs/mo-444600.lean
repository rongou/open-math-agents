import OMAStatements.S_mo_444600
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_444600 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_444600.main := by
  intro a b f_a f_b q hq
  have hsymm : ∀ u v : ℝ → ℝ, robinForm a b f_a f_b q u v = robinForm a b f_a f_b q v u := by
    intro u v
    unfold robinForm
    have hint : ∫ x in a..b, (deriv u x * deriv v x + q x * u x * v x) =
        ∫ x in a..b, (deriv v x * deriv u x + q x * v x * u x) :=
      intervalIntegral.integral_congr fun x _ => by ring
    rw [hint]
    ring
  have hibp : ∀ u v : ℝ → ℝ, RegularOn a b u → RegularOn a b v → RobinBC a b f_a f_b u →
      ∫ x in a..b, schrodingerOp q u x * v x = robinForm a b f_a f_b q u v := by
    intro u v ⟨_, hu'diff, hucont, hu'cont, hu''cont⟩ ⟨hvdiff, _, hvcont, hv'cont, _⟩ ⟨hbc_b, hbc_a⟩
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun s => deriv u s * v s)
          (deriv (deriv u) x * v x + deriv u x * deriv v x) x := fun x hx =>
      (hu'diff x hx).hasDerivAt.mul (hvdiff x hx).hasDerivAt
    have hi1 : IntervalIntegrable (fun x => deriv (deriv u) x * v x) volume a b :=
      (hu''cont.mul hvcont).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => deriv u x * deriv v x) volume a b :=
      (hu'cont.mul hv'cont).intervalIntegrable
    have hiq : IntervalIntegrable (fun x => q x * u x * v x) volume a b :=
      ((hq.mul hucont).mul hvcont).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hsplit : ∫ x in a..b, schrodingerOp q u x * v x =
        -(∫ x in a..b, deriv (deriv u) x * v x) + ∫ x in a..b, q x * u x * v x := by
      have hfun : (fun x => schrodingerOp q u x * v x) =
          fun x => -(deriv (deriv u) x * v x) + q x * u x * v x := by
        funext x; unfold schrodingerOp; ring
      have hi1neg : IntervalIntegrable (fun x => -(deriv (deriv u) x * v x)) volume a b := hi1.neg
      rw [hfun, intervalIntegral.integral_add hi1neg hiq, intervalIntegral.integral_neg]
    have hq_split : robinForm a b f_a f_b q u v =
        (∫ x in a..b, deriv u x * deriv v x) + (∫ x in a..b, q x * u x * v x) -
          f_b * u b * v b - f_a * u a * v a := by
      unfold robinForm
      rw [intervalIntegral.integral_add hi2 hiq]
    rw [hsplit, hq_split]
    have hba : deriv u b * v b - deriv u a * v a = f_b * u b * v b + f_a * u a * v a := by
      rw [hbc_b]
      have ha' : deriv u a = -(f_a * u a) := by linarith
      rw [ha']
      ring
    linarith
  refine ⟨hsymm, hibp, ?_, ?_⟩
  · intro u lam hreg hbc heig hnorm
    have h1 := hibp u u hreg hreg hbc
    have h2 : ∫ x in a..b, schrodingerOp q u x * u x = lam * ∫ x in a..b, (u x) ^ 2 := by
      have hcongr : ∫ x in a..b, schrodingerOp q u x * u x = ∫ x in a..b, lam * (u x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [heig x hx]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [h2] at h1
    exact (eq_div_iff hnorm).mpr h1
  · intro u₁ u₂ lam₁ lam₂ hreg1 hreg2 hbc1 hbc2 heig1 heig2 hne
    have h1 := hibp u₁ u₂ hreg1 hreg2 hbc1
    have h2 := hibp u₂ u₁ hreg2 hreg1 hbc2
    have he1 : ∫ x in a..b, schrodingerOp q u₁ x * u₂ x = lam₁ * ∫ x in a..b, u₁ x * u₂ x := by
      have hcongr : ∫ x in a..b, schrodingerOp q u₁ x * u₂ x = ∫ x in a..b, lam₁ * (u₁ x * u₂ x) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [heig1 x hx]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    have he2 : ∫ x in a..b, schrodingerOp q u₂ x * u₁ x = lam₂ * ∫ x in a..b, u₁ x * u₂ x := by
      have hcongr : ∫ x in a..b, schrodingerOp q u₂ x * u₁ x = ∫ x in a..b, lam₂ * (u₁ x * u₂ x) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [heig2 x hx]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [he1] at h1
    rw [he2, hsymm u₂ u₁] at h2
    have hdiff : (lam₁ - lam₂) * ∫ x in a..b, u₁ x * u₂ x = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hlam | hint
    · exact absurd (sub_eq_zero.mp hlam) hne
    · exact hint
