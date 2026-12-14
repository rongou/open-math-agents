import OMAStatements.S_mo_80625
import Mathlib
-- Credit: @pankajarm

namespace OMA.X80625

open OMA.S_mo_80625

theorem dA (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f)) :
    deriv (A f) = fun x => 1 / 2 * f x + x / 2 * deriv f x - deriv (deriv f) x := by
  funext x
  have h := (((hasDerivAt_id x).div_const 2).mul (hf x).hasDerivAt).sub (hf1 x).hasDerivAt
  have e : A f = fun y => id y / 2 * f y - deriv f y := rfl
  rw [e]
  exact h.deriv.trans (by simp only [id])

theorem dH (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv (deriv f))) :
    deriv (H f) = fun x => -deriv (deriv (deriv f)) x + x / 2 * f x + x ^ 2 / 4 * deriv f x := by
  funext x
  have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
    exact ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by norm_num; ring)
  have h := ((hf2 x).hasDerivAt.neg).add (hp.mul (hf x).hasDerivAt)
  have e : H f = fun y => -deriv (deriv f) y + y ^ 2 / 4 * f y := rfl
  rw [e]
  exact h.deriv.trans (by ring)

theorem comm (f : ℝ → ℝ) (h3 : ContDiff ℝ 3 f) (x : ℝ) : H (A f) x - A (H f) x = A f x := by
  have hf : Differentiable ℝ f := h3.differentiable (by norm_num)
  have c1 : ContDiff ℝ 2 (deriv f) := h3.deriv'
  have hf1 : Differentiable ℝ (deriv f) := c1.differentiable (by norm_num)
  have c2 : ContDiff ℝ 1 (deriv (deriv f)) := c1.deriv'
  have hf2 : Differentiable ℝ (deriv (deriv f)) := c2.differentiable (by norm_num)
  have hdA := dA f hf hf1
  have hAd : Differentiable ℝ (deriv (A f)) := by
    rw [hdA]
    fun_prop
  have hdA2 : deriv (deriv (A f)) =
      fun x => deriv f x + x / 2 * deriv (deriv f) x - deriv (deriv (deriv f)) x := by
    rw [hdA]
    funext y
    have h := (((hf y).hasDerivAt.const_mul (1 / 2)).add
      (((hasDerivAt_id y).div_const 2).mul (hf1 y).hasDerivAt)).sub (hf2 y).hasDerivAt
    exact h.deriv.trans (by simp only [id]; ring)
  have hdH := dH f hf hf2
  simp only [H, A, hdA2, hdH] at *
  simp only [hdA] at *
  ring

theorem psi0_d : deriv psi0 = fun x => -(x / 2) * psi0 x := by
  funext x
  have hp : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-(x / 2)) x := by
    exact ((hasDerivAt_pow 2 x).neg.div_const 4).congr_deriv (by norm_num; ring)
  have h := hp.exp
  exact h.deriv.trans (by simp only [psi0]; ring)

theorem psi0_diff : Differentiable ℝ psi0 := by
  unfold psi0
  fun_prop

theorem psi0_dd : deriv (deriv psi0) = fun x => -(1 / 2) * psi0 x + x ^ 2 / 4 * psi0 x := by
  rw [psi0_d]
  funext x
  have h := ((hasDerivAt_id x).div_const 2).neg.mul (psi0_diff x).hasDerivAt
  exact h.deriv.trans (by rw [psi0_d]; simp only [id, Pi.neg_apply]; ring)

theorem part1 (x : ℝ) : H psi0 x = (1 / 2) * psi0 x := by
  simp only [H, psi0_dd]
  ring

abbrev Sm (f : ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

theorem psi0_sm : Sm psi0 := by
  unfold Sm psi0
  fun_prop

theorem A_sm (f : ℝ → ℝ) (hf : Sm f) : Sm (A f) := by
  have hd : Sm (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  unfold A
  exact (contDiff_id.div_const 2 |>.mul hf).sub hd

theorem it_sm (n : ℕ) : Sm (A^[n] psi0) := by
  induction n with
  | zero => exact psi0_sm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact A_sm _ ih

theorem A_smul (c : ℝ) (g : ℝ → ℝ) : A (fun x => c * g x) = fun x => c * A g x := by
  funext x
  simp only [A, deriv_const_mul_field']
  ring

theorem part3 (n : ℕ) (x : ℝ) :
    H (A^[n] psi0) x = ((n : ℝ) + 1 / 2) * (A^[n] psi0) x := by
  induction n generalizing x with
  | zero => simpa using part1 x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h3 : ContDiff ℝ 3 (A^[n] psi0) := (it_sm n).of_le (WithTop.coe_le_coe.mpr le_top)
    have hc := comm _ h3 x
    have hH : H (A^[n] psi0) = fun y => ((n : ℝ) + 1 / 2) * (A^[n] psi0) y := funext ih
    rw [hH, A_smul] at hc
    push_cast
    linarith

theorem sol : type_of% @OMA.S_mo_80625.main :=
  ⟨part1, comm, part3⟩

end OMA.X80625

theorem OMA.solution : type_of% @OMA.S_mo_80625.main := OMA.X80625.sol
