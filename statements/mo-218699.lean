import Mathlib

/-!
Source: https://mathoverflow.net/questions/218699
Formalization: AI-generated with Codex, submitted by @Genbox.

For the simple random walk on K₃ with one absorbing target, the substochastic matrix on the two non-target vertices has k-step survival probability (1/2)^k from either vertex. The difference of successive survival probabilities gives the geometric first-passage law. The theorem formalizes the matrix calculation.
-/
namespace OMA.S_mo_218699

open Matrix

theorem main :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1/2; 1/2, 0]
    (∀ k : ℕ, (Q ^ k) *ᵥ (fun _ => 1) = (1 / 2 : ℝ) ^ k • (fun _ => 1)) ∧
    (∀ k : ℕ, (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1)) := by sorry

end OMA.S_mo_218699