import OMAStatements.S_mo_98753
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_98753.main := by
  intro E _ _ F u V D ε T δ L hF hu hu' hV hD hres hinit t ht
  have hdiag (s : ℝ) : HasDerivAt (fun x : ℝ => (x, ε * x)) (1, ε) s := by
    simpa using (hasDerivAt_id s).prodMk ((hasDerivAt_id s).const_mul ε)
  have hpart (s : ℝ) : D s (1, ε) = D s (1, 0) + ε • D s (0, 1) := by
    have h : ((1, ε) : ℝ × ℝ) = (1, 0) + ε • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    rw [h, map_add, map_smul]
  have hV' (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun x : ℝ => V (x, ε * x))
        (D s (1, 0) + ε • D s (0, 1)) (Ici s) s := by
    rw [← hpart]
    exact ((hD s hs).comp_hasDerivAt s (hdiag s)).hasDerivWithinAt
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (s := fun _ => (univ : Set E)) (K := L) (εf := 0) (εg := δ) (δ := 0)
    (fun s hs => (hF s hs).lipschitzOnWith) hu hu'
    (fun s _ => by simp) (fun _ _ => mem_univ _) hV hV'
    (fun s hs => by simpa only [dist_eq_norm] using hres s hs)
    (fun _ _ => mem_univ _) (by simp [hinit]) t ht
  rw [dist_eq_norm] at h
  simp only [zero_add, sub_zero] at h
  simpa [gronwallBound, div_mul_eq_mul_div, mul_comm δ] using h

