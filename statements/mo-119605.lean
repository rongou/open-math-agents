import Mathlib

namespace OMA.S_mo_119605

/-- Action of the wreath product `(G × G) ⋊ Σ₂` (with `Σ₂` represented by `Bool`,
    where `false` is the identity and `true` is the swap) on `C × C`, where the
    band `G × G` of the neutral gerbe `C/G × C/G` acts trivially on `C × C`. -/
def symSquareAction {C G : Type*} (w : (G × G) × Bool) (p : C × C) : C × C :=
  if w.2 then (p.2, p.1) else p

/-- Stratification of the 2nd symmetric power `(C/G × C/G)/Σ₂` of a neutral
    `G`-gerbe `C/G` (MathOverflow 119605):
    1. Both the off-diagonal stratum `{p | p.1 ≠ p.2}` and the diagonal stratum
       `{p | p.1 = p.2}` are invariant under `symSquareAction`.
    2. Off the diagonal (`p.1 ≠ p.2`), the stabilizer of `p` is `G × G × {false}`
       (inertia group `G × G`).
    3. On the diagonal (`p.1 = p.2`), the stabilizer of `p` is the full wreath
       product `(G × G) × Bool` (inertia group `(G × G) ⋊ Σ₂`). -/
theorem main :
    ∀ (C G : Type*) (w : (G × G) × Bool) (p : C × C),
      ((p.1 ≠ p.2 ↔ (symSquareAction w p).1 ≠ (symSquareAction w p).2) ∧
       (p.1 = p.2 ↔ (symSquareAction w p).1 = (symSquareAction w p).2)) ∧
      (p.1 ≠ p.2 → (symSquareAction w p = p ↔ w.2 = false)) ∧
      (p.1 = p.2 → symSquareAction w p = p) := by
  sorry

end OMA.S_mo_119605
