import Mathlib

/-!
# Functions whose iterates form a continuous curve at the endpoints

Question URL: https://mathoverflow.net/questions/47862
Answer URL: https://mathoverflow.net/questions/47862#47867
Asker: Anixx
Answerer: Alex B.

Formalizes Alex B.'s answer characterizing when a function `f : ℝ → ℝ` on `[a, b]`
has all of its positive iterates `f^[n]` (`n ≥ 1`) meeting continuously at the
endpoints `a` and `b`:
1. All positive iterates agree with `f` at `a` and `b` if and only if `f a` and
   `f b` are fixed points of `f`.
2. Given any continuous `g : ℝ → ℝ` with a fixed point `x₀ ∈ [c, d]` and any
   strictly larger interval `[a, b]` (`a < c`, `d < b`), there exists a continuous
   extension `f : ℝ → ℝ` agreeing with `g` on `[c, d]` such that `f a = x₀`,
   `f b = x₀`, and all positive iterates of `f` agree at `a` and `b`.
-/

namespace OMA.S_mo_47862

theorem main :
    (∀ (f : ℝ → ℝ) (a b : ℝ),
      (∀ n : ℕ, 1 ≤ n → f^[n] a = f a ∧ f^[n] b = f b) ↔
      (f (f a) = f a ∧ f (f b) = f b)) ∧
    (∀ (g : ℝ → ℝ) (a b c d x₀ : ℝ),
      Continuous g →
      a < c → c ≤ x₀ → x₀ ≤ d → d < b →
      g x₀ = x₀ →
      ∃ f : ℝ → ℝ,
        Continuous f ∧
        (∀ x ∈ Set.Icc c d, f x = g x) ∧
        f a = x₀ ∧ f b = x₀ ∧
        (∀ n : ℕ, 1 ≤ n → f^[n] a = f a ∧ f^[n] b = f b)) := by
  sorry

end OMA.S_mo_47862
