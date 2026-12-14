import Mathlib

/-! # Birational map from even to odd degree curve. What is the image of one of the infinity points?
https://mathoverflow.net/questions/249372 -/
namespace OMA.S_mo_249372

theorem main :
    ∀ (K : Type) [Field K] (g : ℕ) (a : K) (f : Fin (2*g+2) → K),
    f (Fin.last (2*g+1)) ≠ 0 →
    let P : K → K → K := fun s t =>
      ∑ i : Fin (2*g+2), f i * s^i.val * t^(2*g+1-i.val)
    let C₁ : K → K → K → Prop := fun s t w => w^2 = (s+a*t)*P s t
    let C₂ : K → K → K → Prop := fun S T W => W^2 = T*P (T-a*S) S
    (∀ s t w, C₁ s t w ↔ C₂ t (s+a*t) w) ∧
    (∀ S T W, C₂ S T W ↔ C₁ (T-a*S) S W) ∧
    (∀ x y, C₁ x 1 y → x+a ≠ 0 → C₂ (1/(x+a)) 1 (y/(x+a)^(g+1))) ∧
    (∀ u v, C₁ 1 u v → 1+a*u ≠ 0 → C₂ (u/(1+a*u)) 1 (v/(1+a*u)^(g+1))) ∧
    (∀ r : K, r^2 = f (Fin.last (2*g+1)) →
      C₁ 1 0 r ∧ C₁ 1 0 (-r) ∧
      C₂ (0/(1+a*0)) 1 (r/(1+a*0)^(g+1)) ∧
      (0/(1+a*0) : K) = 0 ∧ r/(1+a*0)^(g+1) = r ∧ C₂ 0 1 r ∧ C₂ 0 1 (-r)) := by sorry
end OMA.S_mo_249372
