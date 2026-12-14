import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Parakähler structure on product of two 3-spheres

Source: https://mathoverflow.net/questions/510557
Credit: @yhay81

The closed 6-manifold `S^3 × S^3` does NOT admit a para-Kähler structure (or any symplectic
structure). We formalize all three steps of the obstruction:
1. **Para-Hermitian ⇒ Symplectic:** On any real vector space `V`, if `(g, K)` is a
   para-Hermitian structure (`K ∘ K = id`, `g` symmetric nondegenerate, and
   `g (K u) (K v) = -g u v`), then the fundamental 2-form `ω u v = g (K u) v` is
   skew-symmetric (`ω u v = -ω v u`) and nondegenerate.
2. **Künneth vanishing for `S^3 × S^3`:** From the Betti numbers of `S^3`
   (`b_0 = b_3 = 1`, `b_k = 0` otherwise), the Künneth formula
   `b_k(S^3 × S^3) = ∑_{i=0}^k b_i(S^3) b_{k-i}(S^3)` gives `b_2(S^3 × S^3) = 0`.
3. **Stokes/exactness obstruction:** In an exterior differential algebra `(Ω, *, d)` with
   graded Leibniz rule and a closed-manifold 6-form integral `int6 : Ω → ℝ` vanishing on
   exact 6-forms (`int6 (d η) = 0`), if `H^2 = 0` (every closed 2-form is exact), then for
   every closed 2-form `ω`, `ω^3 = d (α * ω^2)` is exact and hence `int6 (ω^3) = 0`,
   contradicting positivity of the symplectic volume `int6 (ω^3) > 0`.
-/

namespace OMA.S_mo_510557

def bettiS3 (k : ℕ) : ℕ :=
  if k = 0 ∨ k = 3 then 1 else 0

def kunnethBetti (b₁ b₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), b₁ i * b₂ (k - i)

theorem main :
    -- (1) Para-Hermitian (g, K) yields a skew-symmetric nondegenerate 2-form ω(u, v) = g(K u, v)
    (∀ {V : Type*} [AddCommGroup V] (g : V → V → ℝ) (K : V →+ V),
      (∀ u v, g u v = g v u) →
      (∀ u, (∀ v, g u v = 0) → u = 0) →
      (∀ u, K (K u) = u) →
      (∀ u v, g (K u) (K v) = -g u v) →
      (∀ u v, g (K u) v = -g (K v) u) ∧
      (∀ u, (∀ v, g (K u) v = 0) → u = 0)) ∧
    -- (2) Künneth formula gives b_2(S^3 × S^3) = 0 (and b_0 = 1, b_3 = 2, b_6 = 1)
    (kunnethBetti bettiS3 bettiS3 2 = 0 ∧
     kunnethBetti bettiS3 bettiS3 0 = 1 ∧
     kunnethBetti bettiS3 bettiS3 3 = 2 ∧
     kunnethBetti bettiS3 bettiS3 6 = 1) ∧
    -- (3) Stokes/exactness obstruction on any closed 6-manifold with H^2 = 0
    (∀ {Ω : Type*} [Ring Ω]
      (isForm : ℕ → Ω → Prop)
      (d : Ω → Ω)
      (int6 : Ω → ℝ),
      (∀ {p q α β}, isForm p α → isForm q β → isForm (p + q) (α * β)) →
      (∀ {p α β}, isForm p α →
        d (α * β) = if p % 2 = 0 then d α * β + α * d β else d α * β - α * d β) →
      (∀ η, isForm 5 η → int6 (d η) = 0) →
      (∀ ω, isForm 2 ω → d ω = 0 → ∃ α, isForm 1 α ∧ d α = ω) →
      ∀ ω, isForm 2 ω → d ω = 0 →
        int6 (ω * ω * ω) = 0 ∧ ¬ (0 < int6 (ω * ω * ω))) := by
  sorry

end OMA.S_mo_510557
