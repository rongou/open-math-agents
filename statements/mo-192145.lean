import Mathlib

/-! # Is the inversion proof of conic structure at infinity correct?
https://mathoverflow.net/questions/192145

The claimed membership step is false: in the affine chart of the inverted set the origin is only a limit point. The chart excludes the image of the pole, which goes to infinity.
-/
namespace OMA.S_mo_192145
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
inductive SA (k : ℕ) : Set (E k) → Prop where
  | pos (p : MvPolynomial (Fin k) ℝ) : SA k {x | 0 < MvPolynomial.eval (fun i => x i) p}
  | compl {s} : SA k s → SA k sᶜ
  | inter {s t} : SA k s → SA k t → SA k (s ∩ t)
noncomputable def chartImage {k : ℕ} (X : Set (E k)) : Set (E k) :=
  (fun x : E k => (‖x‖ ^ 2)⁻¹ • x) '' (X \ {0})
theorem main : ∀ (k : ℕ), 0 < k → ∀ X : Set (E k), SA k X → ¬ IsClosed X →
    (∀ R : ℝ, ∃ x ∈ X, R < ‖x‖) →
    (0 : E k) ∉ chartImage X ∧ (0 : E k) ∈ closure (chartImage X) := by sorry
end OMA.S_mo_192145
