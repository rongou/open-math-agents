import OMAStatements.S_mo_506523
import Mathlib

open OMA.S_mo_506523
open NormedSpace

namespace OMA.P_mo_506523

set_option maxHeartbeats 2000000 in
theorem lie : IsTernaryLieBracket 4 a4Bracket := by
  unfold IsTernaryLieBracket
  repeat' apply And.intro
  all_goals
    intros
    funext k
    fin_cases k <;> simp [a4Bracket, Pi.add_apply, Pi.smul_apply, Pi.neg_apply] <;> ring

theorem skew (a b x y : Vec4) :
    dot4 (a4Bracket a b x) y = -dot4 x (a4Bracket a b y) := by
  simp [dot4, a4Bracket] <;> ring

set_option maxHeartbeats 2000000 in
theorem cubic (a b x : Vec4) :
    a4Bracket a b (a4Bracket a b (a4Bracket a b x)) =
      -(dot4 a a * dot4 b b - dot4 a b * dot4 a b) • a4Bracket a b x := by
  funext k
  fin_cases k <;> simp [dot4, a4Bracket, Pi.smul_apply] <;> ring

noncomputable def D (a b : Vec4) : Vec4 →L[ℝ] Vec4 :=
  LinearMap.toContinuousLinearMap
    { toFun := a4Bracket a b
      map_add' := lie.2.2.2.2.1 a b
      map_smul' := fun c x => lie.2.2.2.2.2.1 c a b x }

@[simp] theorem D_apply (a b x : Vec4) : D a b x = a4Bracket a b x := rfl

theorem D_smul_left (c : ℝ) (a b : Vec4) : D (c • a) b = c • D a b := by
  ext x k
  exact congrFun (lie.2.1 c a b x) k

theorem D_smul_right (c : ℝ) (a b : Vec4) : D a (c • b) = c • D a b := by
  ext x k
  exact congrFun (lie.2.2.2.1 c a b x) k

theorem D_swap (a b : Vec4) : D b a = -D a b := by
  ext x k
  exact congrFun (lie.2.2.2.2.2.2.1 a b x) k

noncomputable def mu (a b x : Vec4) : Vec4 := exp (D a b) x

theorem flow (a b x : Vec4) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => mu (τ • a) b x) (D a b (mu (t • a) b x)) t := by
  simp only [mu, D_smul_left]
  simpa using (hasDerivAt_exp_smul_const' (D a b) t).clm_apply (hasDerivAt_const t x)

theorem atzero (a b x : Vec4) : mu ((0 : ℝ) • a) b x = x := by
  have hD := D_smul_left (0 : ℝ) a b
  simp only [zero_smul] at hD
  unfold mu
  rw [zero_smul, hD, exp_zero] <;> rfl

theorem fixed (a b x : Vec4) (h : D a b x = 0) : mu a b x = x := by
  have hd (t : ℝ) : HasDerivAt (fun τ : ℝ => mu (τ • a) b x) 0 t := by
    simp only [mu, D_smul_left]
    simpa [h] using (hasDerivAt_exp_smul_const (D a b) t).clm_apply (hasDerivAt_const t x)
  simpa only [one_smul, atzero] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0

theorem inv (a b x : Vec4) : mu b a (mu a b x) = x := by
  let : NormedAlgebra ℚ (Vec4 →L[ℝ] Vec4) := NormedAlgebra.restrictScalars ℚ ℝ _
  unfold mu
  rw [D_swap, ← ContinuousLinearMap.mul_apply, ← exp_add_of_commute (Commute.refl (D a b)).neg_left,
    neg_add_cancel, exp_zero] <;> rfl

theorem deriv_dot {f g : ℝ → Vec4} {f' g' : Vec4} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => dot4 (f s) (g s)) (dot4 f' (g t) + dot4 (f t) g') t := by
  have hf := hasDerivAt_pi.mp hf
  have hg := hasDerivAt_pi.mp hg
  convert ((((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add
    ((hf 2).mul (hg 2))).add ((hf 3).mul (hg 3)) using 1 <;>
    (try funext τ) <;> (try dsimp [dot4, Pi.add_apply, Pi.mul_apply]) <;> (try rfl) <;> ring

theorem orth (a b x y : Vec4) : dot4 (mu a b x) (mu a b y) = dot4 x y := by
  have hd (t : ℝ) : HasDerivAt (fun s => dot4 (mu (s • a) b x) (mu (s • a) b y)) 0 t := by
    convert deriv_dot (flow a b x t) (flow a b y t) using 1
    simp [skew]
  simpa only [one_smul, atzero] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0

theorem deriv_br {f g h : ℝ → Vec4} {f' g' h' : Vec4} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => a4Bracket (f s) (g s) (h s))
      (a4Bracket f' (g t) (h t) + a4Bracket (f t) g' (h t) + a4Bracket (f t) (g t) h') t := by
  have hf := hasDerivAt_pi.mp hf
  have hg := hasDerivAt_pi.mp hg
  have hh := hasDerivAt_pi.mp hh
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · convert ((((hf 1).mul (((hg 2).mul (hh 3)).sub ((hg 3).mul (hh 2)))).sub ((hf 2).mul (((hg 1).mul (hh 3)).sub ((hg 3).mul (hh 1))))).add ((hf 3).mul (((hg 1).mul (hh 2)).sub ((hg 2).mul (hh 1))))) using 1 <;> (try funext τ) <;> (try dsimp [a4Bracket, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]) <;> (try rfl) <;> ring
  · convert ((((hf 0).mul (((hg 2).mul (hh 3)).sub ((hg 3).mul (hh 2)))).sub ((hf 2).mul (((hg 0).mul (hh 3)).sub ((hg 3).mul (hh 0))))).add ((hf 3).mul (((hg 0).mul (hh 2)).sub ((hg 2).mul (hh 0))))).neg using 1 <;> (try funext τ) <;> (try dsimp [a4Bracket, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]) <;> (try rfl) <;> ring
  · convert ((((hf 0).mul (((hg 1).mul (hh 3)).sub ((hg 3).mul (hh 1)))).sub ((hf 1).mul (((hg 0).mul (hh 3)).sub ((hg 3).mul (hh 0))))).add ((hf 3).mul (((hg 0).mul (hh 1)).sub ((hg 1).mul (hh 0))))) using 1 <;> (try funext τ) <;> (try dsimp [a4Bracket, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]) <;> (try rfl) <;> ring
  · convert ((((hf 0).mul (((hg 1).mul (hh 2)).sub ((hg 2).mul (hh 1)))).sub ((hf 1).mul (((hg 0).mul (hh 2)).sub ((hg 2).mul (hh 0))))).add ((hf 2).mul (((hg 0).mul (hh 1)).sub ((hg 1).mul (hh 0))))).neg using 1 <;> (try funext τ) <;> (try dsimp [a4Bracket, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]) <;> (try rfl) <;> ring

theorem preserved (a b u v w : Vec4) :
    mu a b (a4Bracket u v w) = a4Bracket (mu a b u) (mu a b v) (mu a b w) := by
  let f : ℝ → Vec4 := fun t =>
    mu (t • a) b (a4Bracket u v w) -
      a4Bracket (mu (t • a) b u) (mu (t • a) b v) (mu (t • a) b w)
  have hd (t : ℝ) : HasDerivAt f (D a b (f t)) t := by
    have hh := (flow a b (a4Bracket u v w) t).sub
      (deriv_br (flow a b u t) (flow a b v t) (flow a b w t))
    have heq : D a b (f t) =
        D a b (mu (t • a) b (a4Bracket u v w)) -
        (a4Bracket (D a b (mu (t • a) b u)) (mu (t • a) b v) (mu (t • a) b w) +
         a4Bracket (mu (t • a) b u) (D a b (mu (t • a) b v)) (mu (t • a) b w) +
         a4Bracket (mu (t • a) b u) (mu (t • a) b v) (D a b (mu (t • a) b w))) := by
      dsimp only [f]
      rw [map_sub]
      simp only [D_apply]
      rw [lie.2.2.2.2.2.2.2.2]
    rw [heq]
    exact hh
  have hz (t : ℝ) : HasDerivAt (fun s => dot4 (f s) (f s)) 0 t := by
    convert deriv_dot (hd t) (hd t) using 1
    simp [skew]
  have hzero : dot4 (f 1) (f 1) = 0 := by
    have hf0 : f 0 = 0 := by simp only [f, atzero, sub_self]
    rw [is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) 1 0, hf0]
    simp [dot4]
  have he : f 1 = 0 := by
    funext k
    unfold dot4 at hzero
    fin_cases k
    · change f 1 0 = 0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (f 1 0), sq_nonneg (f 1 1), sq_nonneg (f 1 2), sq_nonneg (f 1 3)]
    · change f 1 1 = 0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (f 1 0), sq_nonneg (f 1 1), sq_nonneg (f 1 2), sq_nonneg (f 1 3)]
    · change f 1 2 = 0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (f 1 0), sq_nonneg (f 1 1), sq_nonneg (f 1 2), sq_nonneg (f 1 3)]
    · change f 1 3 = 0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (f 1 0), sq_nonneg (f 1 1), sq_nonneg (f 1 2), sq_nonneg (f 1 3)]
  simpa [f, sub_eq_zero] using he

theorem distrib (a b c d x : Vec4) :
    mu a b (mu c d x) = mu (mu a b c) (mu a b d) (mu a b x) := by
  have h : SemiconjBy (exp (D a b)) (D c d) (D (mu a b c) (mu a b d)) := by
    ext y k
    exact congrFun (preserved a b c d y) k
  let : NormedAlgebra ℚ (Vec4 →L[ℝ] Vec4) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact congrArg (fun F : Vec4 →L[ℝ] Vec4 => F x) h.exp_right.eq

theorem quandle : IsPointedTernaryQuandle Vec4 0 mu := by
  refine ⟨distrib, inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    apply fixed
    rw [D_apply]
    funext k
    fin_cases k <;> simp [a4Bracket, Pi.zero_apply] <;> ring

end OMA.P_mo_506523

open OMA.P_mo_506523 in
theorem OMA.solution : type_of% @OMA.S_mo_506523.main := by
  refine ⟨lie, skew, cubic, ⟨mu, quandle, ?_, ?_, orth, preserved, ?_, ?_, ?_⟩, ?_⟩
  · intros
    apply map_add
  · intros
    apply map_smul
  · intro a b x t k
    exact hasDerivAt_pi.mp (flow a b x t) k
  · intro a b x k
    simpa only [atzero, D_apply] using hasDerivAt_pi.mp (flow a b x 0) k
  · intro a b x s k
    have h : HasDerivAt (fun τ : ℝ => mu (s • a) (τ • b) x) (D (s • a) b x) 0 := by
      simp only [mu, D_smul_right]
      simpa using (hasDerivAt_exp_smul_const (D (s • a) b) (0 : ℝ)).clm_apply (hasDerivAt_const 0 x)
    simpa [D_smul_left, Pi.smul_apply] using hasDerivAt_pi.mp h k
  · intro n br hb x y a b c
    rw [hb.2.2.2.2.2.2.2.2]
    abel
