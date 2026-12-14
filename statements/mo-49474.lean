import Mathlib
/-! # Is this method of fractional sums using a Fourier series viable?
https://mathoverflow.net/questions/49474 -/
namespace OMA.S_mo_49474
open Complex Filter Topology
noncomputable def w (n : ℕ) : ℂ := (2 * (Real.pi : ℂ) * I) / (n + 3)
noncomputable def input (k : Fin 3 → ℕ) (a : Fin 3 → ℂ) (n : ℕ) (z : ℂ) := ∑ j, a j * exp ((k j : ℂ) * w n * z)
noncomputable def summed (k : Fin 3 → ℕ) (a : Fin 3 → ℂ) (n : ℕ) (z : ℂ) := ∑ j, a j / (exp ((k j : ℂ) * w n) - 1) * (exp ((k j : ℂ) * w n * z) - 1)
theorem main : ∃ (k : ℕ → Fin 3 → ℕ) (a b : ℕ → Fin 3 → ℂ) (F G : ℂ → ℂ),
 (∀ n j, exp (((k n j : ℕ) : ℂ) * w n) ≠ 1) ∧ F ≠ G ∧
 ∀ z, Tendsto (fun n => input (k n) (a n) n z) atTop (𝓝 (2*z+1)) ∧
 Tendsto (fun n => input (k n) (b n) n z) atTop (𝓝 (2*z+1)) ∧
 Tendsto (fun n => summed (k n) (a n) n z) atTop (𝓝 (F z)) ∧
 Tendsto (fun n => summed (k n) (b n) n z) atTop (𝓝 (G z)) := by sorry
end OMA.S_mo_49474
