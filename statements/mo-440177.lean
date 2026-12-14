import Mathlib

/-! # Curvature estimate in terms of the boundary
https://mathoverflow.net/questions/440177

Use orthogonal coordinates on the truncated Clifford cone: one radial variable
and two periodic angles. The metric, normal, and normal components of the
coordinate Hessian below are certified by first and second partial derivatives.
-/
namespace OMA.S_mo_440177
abbrev V := Fin 4 → ℝ
abbrev P := Fin 3 → ℝ
noncomputable def U (u : ℝ) : V := ![Real.cos u, Real.sin u, 0, 0]
noncomputable def W (v : ℝ) : V := ![0, 0, Real.cos v, Real.sin v]
noncomputable def X (q : P) : V := q 0 • (U (q 1) + W (q 2))
noncomputable def D (f : P → V) (i : Fin 3) (q : P) : V := fun k => deriv (fun t => f (Function.update q i t) k) (q i)
noncomputable def dot (x y : V) : ℝ := ∑ k, x k * y k
noncomputable def N (q : P) := (1 / Real.sqrt 2) • (U (q 1) - W (q 2))
noncomputable def g (q : P) (i : Fin 3) := dot (D X i q) (D X i q)
noncomputable def b (q : P) (i j : Fin 3) := dot (D (D X i) j q) (N q)
noncomputable def A2 (q : P) := ∑ i, ∑ j, b q i j ^ 2 / (g q i * g q j)
noncomputable def area (q : P) := Real.sqrt (g q 1 * g q 2)
noncomputable def vol (q : P) := Real.sqrt (g q 0) * area q
/-- On a constant-radius torus, U and W are an orthonormal normal frame. -/
noncomputable def B2 (q : P) := ∑ i : Fin 2, ∑ j : Fin 2,
  let d := D (D X i.succ) j.succ q
  (dot d (U (q 1))^2 + dot d (W (q 2))^2) / (g q i.succ * g q j.succ)
noncomputable def torusIntegral (f : P → ℝ) (r : ℝ) := ∫ u in (0:ℝ)..2*Real.pi, ∫ v in (0:ℝ)..2*Real.pi, f ![r,u,v]
noncomputable def bulk (a : ℝ) := ∫ r in a..2*a, torusIntegral (fun q => A2 q * vol q) r
noncomputable def face (r : ℝ) := torusIntegral (fun q => B2 q * area q) r
/-- The annuli X([a,2a] × T²) are regular orthogonal minimal patches; radial
rescaling preserves topology but no common additive constant works. -/
theorem main : (∀ q : P, 0 < q 0 → (∀ i, 0 < g q i) ∧
    (∀ i j, i ≠ j → dot (D X i q) (D X j q) = 0) ∧
    dot (N q) (N q) = 1 ∧ (∀ i, dot (D X i q) (N q) = 0) ∧
    (∑ i, b q i i / g q i) = 0) ∧
    ¬ ∃ C : ℝ, ∀ a : ℝ, 0 < a → bulk a ≤ C + face a + face (2*a) := by sorry
end OMA.S_mo_440177
