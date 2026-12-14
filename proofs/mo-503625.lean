-- Upstream: statements/mo-503625.lean (declaration OMA.S_mo_503625.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_503625
import Mathlib

namespace OMA.S_mo_503625

theorem m : ((∀ x : Int, ∀ c : Vec3, stdToFrame x (frameToStd x c) = c) ∧
     (∀ x : Int, ∀ v : Vec3, frameToStd x (stdToFrame x v) = v)) ∧
    ((∀ x : Int, alphaForm x X1 = 0 ∧ alphaForm x (X2 x) = 0 ∧ alphaForm x X3 = 1) ∧
     (∀ x f g df2 dg1 : Int, alphaForm x (heisBracket x f g df2 dg1) = f * g) ∧
     (∀ x f g df2 dg1 : Int, f ≠ 0 → g ≠ 0 → heisBracket x f g df2 dg1 ≠ ⟨0, 0, 0⟩)) ∧
    ((∀ x y z : Int,
       let p := prodChart x y z
       prodChartInv p.1 p.2.1 p.2.2 = (x, y, z)) ∧
     (∀ u v w : Int,
       let q := prodChartInv u v w
       prodChart q.1 q.2.1 q.2.2 = (u, v, w)) ∧
     (∀ u v w : Int,
       dProdChartInv u v w 0 = X1 ∧
       dProdChartInv u v w 1 = Y2 (prodChartInv u v w).2.1 ∧
       dProdChartInv u v w 2 = X3)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro x ⟨a, b, c⟩
    simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · rintro x ⟨a, b, c⟩
    simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · intro x
    simp only [alphaForm, X1, X2, X3]
    exact ⟨by ring, by ring, by ring⟩
  · intro x f g df2 dg1
    simp only [alphaForm, heisBracket, add3, smul3, X1, X2, X3]
    ring
  · intro x f g df2 dg1 hf hg h
    have h1 := congrArg Vec3.vy h
    have h2 := congrArg Vec3.vz h
    simp only [heisBracket, add3, smul3, X1, X2, X3] at h1 h2
    have e1 : f * dg1 = 0 := by linarith
    have e2 : dg1 = 0 := (mul_eq_zero.mp e1).resolve_left hf
    subst e2
    have e3 : f * g = 0 := by linarith
    exact mul_ne_zero hf hg e3
  · intro x y z
    simp only [prodChart, prodChartInv, Prod.mk.injEq]
    exact ⟨trivial, trivial, by ring⟩
  · intro u v w
    simp only [prodChart, prodChartInv, Prod.mk.injEq]
    exact ⟨trivial, trivial, by ring⟩
  · intro u v w
    exact ⟨rfl, rfl, rfl⟩

end OMA.S_mo_503625

open OMA.S_mo_503625 in
theorem OMA.solution : type_of% @OMA.S_mo_503625.main := m
