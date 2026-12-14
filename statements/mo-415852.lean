import Mathlib

/-!
# Minimal actions commuting with amenable actions of F₂

Source: https://mathoverflow.net/questions/415852
Credit: @meat-daemon-404

For a countable discrete group `G` acting by homeomorphisms on a compact metrizable space `X`,
`G ↷ X` is (topologically) amenable if there exists a sequence of continuous maps
`μ_n : X → Prob(G)` (with `Prob(G)` equipped with the `ℓ¹`-norm) such that
`sup_{x ∈ X} ‖μ_n(g • x) - g • μ_n(x)‖₁ → 0` as `n → ∞` for every `g ∈ G`.

Question: Does there exist a countable discrete group `H`, and commuting actions of `F₂`
and `H` by homeomorphisms on a nonempty compact metrizable space `X`, such that the action
of `F₂` is topologically amenable and the action of `H` is minimal?
-/

namespace OMA.S_mo_415852

/-- A `G`-action by homeomorphisms on a topological space `X` is topologically amenable
if there is a sequence of `ℓ¹`-continuous maps `μ : ℕ → X → Prob(G)` that is uniformly
asymptotically `G`-equivariant on `X`. -/
def IsTopologicallyAmenable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ μ : ℕ → X → G → ℝ,
    (∀ n x g, 0 ≤ μ n x g) ∧
    (∀ n x, Summable (μ n x) ∧ ∑' g : G, μ n x g = 1) ∧
    (∀ n x (ε : ℝ), 0 < ε →
      ∃ U ∈ nhds x, ∀ y ∈ U, ∑' h : G, |μ n y h - μ n x h| < ε) ∧
    (∀ g : G, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        ∑' h : G, |μ n (g • x) h - μ n x (g⁻¹ * h)| < ε)

theorem main :
    ∃ (H : Type) (_ : Group H) (_ : Countable H)
      (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : Nonempty X)
      (actF : MulAction (FreeGroup (Fin 2)) X) (actH : MulAction H X),
      @ContinuousConstSMul (FreeGroup (Fin 2)) X _ actF.toSMul ∧
      @ContinuousConstSMul H X _ actH.toSMul ∧
      (∀ (g : FreeGroup (Fin 2)) (h : H) (x : X),
        actF.toSMul.smul g (actH.toSMul.smul h x) =
        actH.toSMul.smul h (actF.toSMul.smul g x)) ∧
      @IsTopologicallyAmenable (FreeGroup (Fin 2)) X _ _ actF ∧
      (∀ x : X, Dense {y : X | ∃ h : H, actH.toSMul.smul h x = y}) := by
  sorry

end OMA.S_mo_415852
