import Mathlib
/-! # Reconstructing birth and death rates from orthogonal polynomials
https://mathoverflow.net/questions/107013
-/
namespace OMA.S_mo_107013
/-- Karlin–McGregor recurrence in the nonnegative spectral variable. -/
def KM (Q : ℕ → ℝ → ℝ) (b d : ℕ → ℝ) : Prop :=
  d 0 = 0 ∧ (∀ n, 0 < b n) ∧ (∀ n, 0 < d (n+1)) ∧
  ∀ n x, b n * Q (n+1) x + (x-b n-d n)*Q n x + d n * Q (n-1) x = 0
/-- The usual Legendre recurrence in its argument y. -/
def Legendre (P : ℕ → ℝ → ℝ) : Prop := P 0 = (fun _ => 1) ∧ P 1 = id ∧
  ∀ (n : ℕ) y, ((n:ℝ)+1)*P (n+1) y = (2*n+1:ℝ)*y*P n y - n*P (n-1) y

theorem main : ∀ (P : ℕ → ℝ → ℝ), Legendre P →
  KM (fun n x => P n (1-x)) (fun n => ((n:ℝ)+1)/(2*n+1)) (fun n => (n:ℝ)/(2*n+1)) := by sorry
end OMA.S_mo_107013
