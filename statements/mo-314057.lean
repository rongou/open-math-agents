import Mathlib
/-! # SVD-free least squares for Lucas–Kanade
https://mathoverflow.net/questions/314057 -/
namespace OMA.S_mo_314057
noncomputable section
def dot {n : ℕ} (u v : Fin n → ℝ) := ∑ i, u i * v i
def fit {n : ℕ} (u v t : Fin n → ℝ) : ℝ × ℝ :=
  let a := dot u u
  let b := dot u v
  let c := dot v v
  let p := dot u t
  let q := dot v t
  let d := a*c-b^2
  if d ≠ 0 then ((c*p-b*q)/d,(a*q-b*p)/d)
  else if a ≠ 0 then (p/a,0) else if c ≠ 0 then (0,q/c) else (0,0)
def loss {n : ℕ} (u v t : Fin n → ℝ) (s : ℝ × ℝ) := ∑ i, (s.1*u i+s.2*v i-t i)^2
theorem main : ∀ (n : ℕ) (u v t : Fin n → ℝ) (s : ℝ × ℝ), loss u v t (fit u v t) ≤ loss u v t s := by sorry
end
end OMA.S_mo_314057
