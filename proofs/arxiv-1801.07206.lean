import OMAStatements.S_arxiv_1801_07206
import Mathlib

private lemma decayRate {F D : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn F (Set.Ici 0))
    (hd : ∀ t > 0, HasDerivAt F (D t) t) (hr : ∀ t > 0, D t / 2 + a * F t ≤ 0) :
    ∀ t ≥ 0, F t ≤ F 0 * Real.exp (-2 * a * t) := by
  let G := fun t => F t * Real.exp (2 * a * t)
  have hm : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (hc.mul (by fun_prop))
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hd t ht).mul (((hasDerivAt_id t).const_mul (2*a)).exp)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici] at ht
    have he := ((hasDerivAt_id t).const_mul (2*a)).exp
    have hh := (hd t ht).mul he
    change deriv (F * fun x => Real.exp (2*a*id x)) t ≤ 0
    rw [hh.deriv]
    dsimp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show D t + 2*a*F t ≤ 0 by linarith [hr t ht]) (Real.exp_pos (2*a*t)).le]
  intro t ht
  have hh := hm (by simp : (0:ℝ) ∈ Set.Ici 0) ht ht
  simp [G] at hh
  rw [show -2*a*t = -(2*a*t) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 hh

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L hL lam k w q D E a hc hd hi
  have hr : ∀ t > 0, D t / 2 + a * E t ≤ 0 := by
    intro t ht
    have h := hi t ht
    have hs := abs_real_inner_le_norm k (w t)
    have hh := sq_le_sq' (neg_le_of_abs_le hs) (le_of_abs_le hs)
    dsimp [E,a] at h ⊢
    nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
  exact ⟨hr, decayRate hc hd hr⟩
