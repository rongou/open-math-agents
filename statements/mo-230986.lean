import Mathlib

/-! Recover Poisson bracket on C[G] using the Lie cobracket
https://mathoverflow.net/questions/230986 -/
namespace OMA.S_mo_230986
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Ij := Fin 2 × Fin 2
noncomputable def E : M := !![0,1;0,0]
noncomputable def F : M := !![0,0;1,0]
noncomputable def H : M := !![1,0;0,-1]
noncomputable def w (A B : M) (u v : Ij) := A u.1 u.2 * B v.1 v.2 - B u.1 u.2 * A v.1 v.2
abbrev D := M → Ij → Ij → ℂ
abbrev R := ℂ × ℂ × ℂ
noncomputable def adw (X A B : M) (u v : Ij) := w (X*A-A*X) B u v + w A (X*B-B*X) u v
noncomputable def cob (r : R) : D := fun X u v => r.1 * adw X H E u v + r.2.1 * adw X H F u v + r.2.2 * adw X E F u v
noncomputable def recover (δ : D) : R := (δ H (0,0) (0,1)/2, -δ H (0,0) (1,0)/2, -δ E (0,0) (0,1))
noncomputable def trw (g A B : M) (u v : Ij) := w (g*A) (g*B) u v - w (A*g) (B*g) u v
noncomputable def bracket (δ : D) (g : M) (u v : Ij) := let r := recover δ; r.1 * trw g H E u v + r.2.1 * trw g H F u v + r.2.2 * trw g E F u v
theorem main : (∀ r : R, recover (cob r) = r) ∧ ∀ δ : D, (∀ u v, δ E u v = -w H E u v / 2 ∧ δ F u v = -w H F u v / 2 ∧ δ H u v = 0) → (∀ X ∈ ({E,F,H} : Set M), cob (recover δ) X = δ X) ∧ ∀ g : M, g.det = 1 →
 bracket δ g (0,0) (0,1) = -(g 0 0 * g 0 1)/2 ∧ bracket δ g (0,0) (1,0) = -(g 0 0 * g 1 0)/2 ∧ bracket δ g (0,0) (1,1) = -(g 0 1 * g 1 0) ∧ bracket δ g (0,1) (1,0) = 0 ∧ bracket δ g (0,1) (1,1) = -(g 0 1 * g 1 1)/2 ∧ bracket δ g (1,0) (1,1) = -(g 1 0 * g 1 1)/2 := by sorry
end OMA.S_mo_230986
