import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic

/-! # Difference between parallel transport composed with exponential maps along two geodesics
Source: https://mathoverflow.net/questions/211296
Credit: @yhay81

On a Riemannian manifold `(M, g)` with two geodesics `γ_{p,v}` and `γ_{p,w}`
starting at `p`, define
`F(t, s) = exp_{exp_p(t v)}(s P^v_{0,t}(w))` and
`G(t, s) = exp_{exp_p(s w)}(t P^w_{0,s}(v))`.

On the unit 2-sphere `S² ⊂ ℝ³` starting at the north pole `p = (0, 0, 1)` with
orthonormal tangent vectors `v = (1, 0, 0)` and `w = (0, 1, 0)`, parallel
transport along great circles yields the exact closed forms
`F(t, s) = (sin t * cos s, sin s, cos t * cos s)` and
`G(t, s) = (sin t, sin s * cos t, cos t * cos s)`.

We prove that:
1. `F(t, s)` and `G(t, s)` lie on the unit sphere `S²`, and agree on the axes
   `t = 0` and `s = 0`.
2. Their Euclidean distance satisfies the exact identity
   `dist3 (F t s) (G t s) = √((sin t * (1 - cos s))² + (sin s * (1 - cos t))²)`.
3. They satisfy the cubic upper bound
   `dist3 (F t s) (G t s) ≤ (1 / 2) * |s * t| * (|s| + |t|)` for all `t, s ∈ ℝ`
   (strictly sharper than `O(s * t)`).
4. Along the diagonal `t = s = ε`, the rescaled distance converges to the
   nonzero third-order constant `1 / √2` as `ε → 0⁺`.
-/

namespace OMA.S_mo_211296

/-- Squared Euclidean norm on `ℝ³`. -/
def normSq3 (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- Euclidean distance on `ℝ³`. -/
noncomputable def dist3 (p q : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (normSq3 (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2))

/-- `F(t, s) = exp_{exp_p(t v)}(s P^v_{0,t}(w))` on `S² ⊂ ℝ³`. -/
noncomputable def F (t s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin t * Real.cos s, Real.sin s, Real.cos t * Real.cos s)

/-- `G(t, s) = exp_{exp_p(s w)}(t P^w_{0,s}(v))` on `S² ⊂ ℝ³`. -/
noncomputable def G (t s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin t, Real.sin s * Real.cos t, Real.cos t * Real.cos s)

theorem main :
    (∀ t s : ℝ, normSq3 (F t s) = 1 ∧ normSq3 (G t s) = 1) ∧
    (∀ t : ℝ, F t 0 = G t 0) ∧
    (∀ s : ℝ, F 0 s = G 0 s) ∧
    (∀ t s : ℝ,
      dist3 (F t s) (G t s) =
        Real.sqrt ((Real.sin t * (1 - Real.cos s)) ^ 2 +
                   (Real.sin s * (1 - Real.cos t)) ^ 2)) ∧
    (∀ t s : ℝ,
      dist3 (F t s) (G t s) ≤ (1 / 2 : ℝ) * |s * t| * (|s| + |t|)) ∧
    Filter.Tendsto (fun ε : ℝ => dist3 (F ε ε) (G ε ε) / ε ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt 2)) := by
  sorry

end OMA.S_mo_211296
