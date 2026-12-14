import Mathlib
/-! # Asymptotic expansions for the continued fraction [1,x,x²,...]
https://mathoverflow.net/questions/374083 -/
namespace OMA.S_mo_374083
open Filter Topology
noncomputable def C (x b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b
  | n+2 => x^(n+2) * C x b (n+1) + C x b n

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

noncomputable def A (x b : ℝ) (n : ℕ) := C x b n / x ^ tri n

noncomputable def L (x b : ℝ) := b / x + ∑' n : ℕ, (x⁻¹)^(2*n+3) * A x b n

theorem main : ∀ x : ℝ, 1 < x →
  let p := L x (x+1); let q := L x x; let r := p/q
  0 < q ∧ 0 < p ∧
  Tendsto (fun n => C x (x+1) n / C x x n) atTop (𝓝 r) ∧
  Tendsto (fun n => A x x n) atTop (𝓝 q) ∧
  Tendsto (fun n => A x (x+1) n / r) atTop (𝓝 q) ∧
  Tendsto (fun n => (C x (x+1) n - C x x n) / x^(tri n - 1)) atTop (𝓝 (x*(p-q))) := by sorry
end OMA.S_mo_374083
