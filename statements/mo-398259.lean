import Mathlib

namespace OMA.S_mo_398259

/-- A directed loop in the directed circle `S¹ = ℝ / ℤ` based at `0`,
    represented by its unique lift to `ℝ` starting at `0`. -/
def IsDirectedLoop (γ : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  Continuous γ ∧ Monotone γ ∧ γ ⟨0, by norm_num⟩ = 0 ∧ ∃ n : ℕ, γ ⟨1, by norm_num⟩ = n

/-- Directed homotopy between two directed loops in `S¹`. -/
def DirectedHomotopic (γ₁ γ₂ : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  ∃ H : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ,
    Continuous H ∧
    (∀ s, IsDirectedLoop (fun t => H (s, t))) ∧
    (∀ t, H (⟨0, by norm_num⟩, t) = γ₁ t) ∧
    (∀ t, H (⟨1, by norm_num⟩, t) = γ₂ t)

/-- Concatenation of two directed loops in `S¹`. -/
noncomputable def loopConcat (γ₁ γ₂ : Set.Icc (0 : ℝ) 1 → ℝ) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  if h : (t : ℝ) ≤ 1 / 2 then
    γ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
  else
    γ₁ ⟨1, by norm_num⟩ + γ₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩

/-- The first directed homotopy monoid `π⃗₁(S⃗¹, 0)` of the directed circle is
    isomorphic to the additive monoid `(ℕ, +, 0)`: there is a winding-number map
    from directed loops to `ℕ` that classifies directed loops up to directed
    homotopy, is surjective, sends the constant loop to `0`, and sends loop
    concatenation to addition. -/
theorem main :
    ∃ w : {γ // IsDirectedLoop γ} → ℕ,
      (∀ γ₁ γ₂, DirectedHomotopic γ₁.1 γ₂.1 ↔ w γ₁ = w γ₂) ∧
      (∀ n : ℕ, ∃ γ, w γ = n) ∧
      (∃ h0 : IsDirectedLoop (fun _ => 0), w ⟨fun _ => 0, h0⟩ = 0) ∧
      (∀ γ₁ γ₂, ∃ hc : IsDirectedLoop (loopConcat γ₁.1 γ₂.1),
        w ⟨loopConcat γ₁.1 γ₂.1, hc⟩ = w γ₁ + w γ₂) := by
  sorry

end OMA.S_mo_398259
