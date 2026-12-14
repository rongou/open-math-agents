import OMAReductions.R_mo_373240_R1

/-! A finite, real Cauchy–Schwarz bound for any even time in a reversible
walk. Negativity at other eigenvalues causes no issue. -/
namespace StableNoiseMidpoint
open OMA.S_mo_373240

lemma moment_scale_right {α : Type*} [Fintype α] (a : ℝ) (f g : α → ℝ) :
    moment f (fun x => a*g x) = a * moment f g := by
  unfold moment avg
  simp only [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma moment_square {α : Type*} [Fintype α] (f g : α → ℝ) :
    (moment f g)^2 ≤ moment f f * moment g g := by
  unfold moment avg
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

lemma iter_reversible {α : Type*} [Fintype α] (P : (α → ℝ) → (α → ℝ))
    (h : ∀ f g, moment (P f) g = moment f (P g)) (s : ℕ) (f g : α → ℝ) :
    moment ((P^[s]) f) g = moment f ((P^[s]) g) := by
  induction s generalizing f g with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply',h,ih,Function.iterate_succ_apply]

lemma iter_mode {α : Type*} (P : (α → ℝ) → (α → ℝ)) (a : ℝ) (g : α → ℝ)
    (scale : ∀ (b : ℝ) f, P (fun x => b*f x) = fun x => b * P f x)
    (mode : P g = fun x => a*g x) (s : ℕ) :
    (P^[s]) g = fun x => a^s * g x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply',ih,scale,mode]
    ext
    ring

lemma midpoint {α : Type*} [Fintype α] (P : (α → ℝ) → (α → ℝ))
    (symm : ∀ f g, moment (P f) g = moment f (P g))
    (scale : ∀ (b : ℝ) f, P (fun x => b*f x) = fun x => b*P f x)
    (a : ℝ) (g f : α → ℝ) (mode : P g = fun x => a*g x) (s : ℕ) :
    a^(2*s) * (moment f g)^2 ≤ moment f ((P^[2*s]) f) * moment g g := by
  have diag : moment f ((P^[2*s]) f) = moment ((P^[s]) f) ((P^[s]) f) := by
    rw [two_mul, Function.iterate_add_apply, iter_reversible P symm]
  have signal : moment ((P^[s]) f) g = a^s * moment f g := by
    rw [iter_reversible P symm,iter_mode P a g scale mode,moment_scale_right]
  rw [diag, Nat.mul_comm 2 s, pow_mul, ← mul_pow, ← signal]
  exact moment_square _ _

end StableNoiseMidpoint

open OMA.S_mo_373240

theorem OMA.solution : OMA.R_mo_373240_R1.H1 := by
  intro k s P symm scale mode
  unfold mass energy
  linear_combination mul_le_mul_of_nonneg_left (StableNoiseMidpoint.midpoint P symm scale (eigen k)
    (witness k) (tagged k) mode s) (sq_nonneg ((k+2 : ℕ) : ℝ))
