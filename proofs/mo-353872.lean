import OMAStatements.S_mo_353872
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_353872.main := by
  intro U B P T D G _ _ _ _ _ _ _ _ _ _ _ _ q hq dq p hp gp torsor c change x₀ y₀ h₀
  obtain ⟨s, hs₀, hb⟩ := (hp.existsUnique_continuousMap_lifts ⟨q, hq⟩ x₀ y₀ h₀).exists
  have base x : p (s x) = q x := congrFun hb x
  choose r hr using fun d : D => torsor (s x₀) (s (d • x₀)) (by rw [base, base, dq])
  have eqv d x : s (d • x) = r d • s x := congrFun (hp.eq_of_comp_eq (s.continuous.comp (continuous_const_smul d)) ((continuous_const_smul (r d)).comp s.continuous) (funext fun t => by simp [base, dq, gp]) x₀ (hr d).1.symm) x
  exact ⟨s, .mk' r fun a b => ((hr _).2 _ (by simp only [mul_smul, (hr b).1, ← eqv])).symm, s.continuous, hb, hs₀, fun d x => (congrArg c (eqv d x)).trans (change _ _)⟩
