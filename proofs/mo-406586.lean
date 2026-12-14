import OMAStatements.S_mo_406586
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_406586 Filter Topology

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f 0 x)
    (x y : ℝ) : f x = f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hxy
      (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => hf z)
    have hne : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hxy)
    have := (eq_div_iff hne).mp hc
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hyx
      (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => hf z)
    have hne : x - y ≠ 0 := ne_of_gt (sub_pos.mpr hyx)
    have := (eq_div_iff hne).mp hc
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_406586.main := by
  constructor
  · intro p a U LU lam₀ v Lv heq hU hLU
    have hpow : HasDerivAt (fun lam : ℝ => a * (U lam) ^ p)
        (a * ((p : ℝ) * (U lam₀) ^ (p - 1) * v)) lam₀ :=
      (hU.pow p).const_mul a
    have hLU' : HasDerivAt (fun lam : ℝ => a * (U lam) ^ p) Lv lam₀ := by
      simpa [funext heq] using hLU
    have huniq := hLU'.unique hpow
    linarith
  · intro a q v₁ v₂ hv₁ hv₂ hav₁ hav₂ heq₁ heq₂
    have hWderiv : ∀ x : ℝ, HasDerivAt (weightedWronskian a v₁ v₂) 0 x := by
      intro x
      have h1 := (hv₁ x).hasDerivAt.mul (hav₂ x).hasDerivAt
      have h2 := (hav₁ x).hasDerivAt.mul (hv₂ x).hasDerivAt
      have hsub : HasDerivAt (weightedWronskian a v₁ v₂)
          ((deriv v₁ x * (a x * deriv v₂ x) + v₁ x * deriv (fun t => a t * deriv v₂ t) x) -
           (deriv (fun t => a t * deriv v₁ t) x * v₂ x + (a x * deriv v₁ x) * deriv v₂ x)) x :=
        h1.sub h2
      have h0 : (deriv v₁ x * (a x * deriv v₂ x) + v₁ x * deriv (fun t => a t * deriv v₂ t) x) -
          (deriv (fun t => a t * deriv v₁ t) x * v₂ x + (a x * deriv v₁ x) * deriv v₂ x) = 0 := by
        have h1' : deriv (fun t => a t * deriv v₁ t) x = -(q x * v₁ x) := by linarith [heq₁ x]
        have h2' : deriv (fun t => a t * deriv v₂ t) x = -(q x * v₂ x) := by linarith [heq₂ x]
        rw [h1', h2']
        ring
      rwa [h0] at hsub
    have hconst : ∀ x y : ℝ, weightedWronskian a v₁ v₂ x = weightedWronskian a v₁ v₂ y :=
      const_of_hasDerivAt_zero hWderiv
    refine ⟨hconst, ?_⟩
    intro htend ha hv₁ne
    have hW0 : ∀ x : ℝ, weightedWronskian a v₁ v₂ x = 0 := by
      intro x
      have hconst_tend : Tendsto (weightedWronskian a v₁ v₂) atTop
          (𝓝 (weightedWronskian a v₁ v₂ x)) := by
        have hfun : weightedWronskian a v₁ v₂ = fun _ => weightedWronskian a v₁ v₂ x :=
          funext fun y => hconst y x
        rw [hfun]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hconst_tend htend
    have hqderiv : ∀ x : ℝ, HasDerivAt (fun t => v₂ t / v₁ t) 0 x := by
      intro x
      have hdiv := (hv₂ x).hasDerivAt.div (hv₁ x).hasDerivAt (hv₁ne x)
      have hnum0 : deriv v₂ x * v₁ x - v₂ x * deriv v₁ x = 0 := by
        have hx := hW0 x
        unfold weightedWronskian at hx
        have hfac : a x * (deriv v₂ x * v₁ x - v₂ x * deriv v₁ x) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with ha0 | h0
        · exact absurd ha0 (ha x)
        · exact h0
      have hfrac0 : (deriv v₂ x * v₁ x - v₂ x * deriv v₁ x) / (v₁ x) ^ 2 = 0 := by
        rw [hnum0, zero_div]
      rwa [hfrac0] at hdiv
    refine ⟨v₂ 0 / v₁ 0, ?_⟩
    intro x
    have hqconst : v₂ x / v₁ x = v₂ 0 / v₁ 0 :=
      const_of_hasDerivAt_zero hqderiv x 0
    exact (div_eq_iff (hv₁ne x)).mp hqconst
