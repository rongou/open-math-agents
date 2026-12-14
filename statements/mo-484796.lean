import Mathlib

namespace OMA.S_mo_484796

-- Matrix commutator [A, B] = A * B - B * A in M_d(R).
def matBracket {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * B - B * A

-- The Cartan -1 eigenspace p = {X in sl_d(R) | X^T = X} of traceless symmetric matrices.
def isInP {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  X.transpose = X ∧ Matrix.trace X = 0

-- The Cartan +1 eigenspace k = so_d(R) = {K in M_d(R) | K^T = -K} of skew-symmetric matrices.
def isInK {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  K.transpose = -K

-- A Cartan-invariant sl_2(R)-triple (H, E, F) in M_d(R):
-- [H, E] = 2 E, [H, F] = -2 F, [E, F] = H, with H^T = H and E^T = F.
def isCartanSl2Triple {d : ℕ} (H E F : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  matBracket H E = (2 : ℝ) • E ∧
  matBracket H F = (-2 : ℝ) • F ∧
  matBracket E F = H ∧
  H.transpose = H ∧
  E.transpose = F

-- Lie triple system closure for the 2-plane span_R{X, Y} in p.
def isLieTriple2D {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  matBracket (matBracket X Y) X ∈
    Submodule.span ℝ ({X, Y} : Set (Matrix (Fin d) (Fin d) ℝ)) ∧
  matBracket (matBracket X Y) Y ∈
    Submodule.span ℝ ({X, Y} : Set (Matrix (Fin d) (Fin d) ℝ))

-- Main theorem characterizing when two directions X, Y in the tangent space p of
-- SL_d(R)/SO_d(R) span a totally geodesic copy of H^2:
-- (1) Cartan bracket relations [p, p] subset k, [k, p] subset p, and non-positive
--     sectional curvature pairing tr([[X, Y], X] * Y) = -tr([X, Y]^T * [X, Y]) <= 0
--     with equality iff [X, Y] = 0.
-- (2) For any orthonormal non-commuting X, Y in p, Lie triple system closure of
--     span{X, Y} is equivalent to the exact constant-curvature equations
--     [[X, Y], X] = -k * Y and [[X, Y], Y] = k * X (with k = tr([X, Y]^T [X, Y]) > 0),
--     and equivalent to X, Y lying in the p-plane span{H, E + F} of a Cartan-invariant
--     sl_2(R)-triple (H, E, F).
-- (3) In d = 2, every pair in p_2 forms a Lie triple system and the standard Cartan
--     sl_2(R)-triple spans all of p_2.
-- (4) In d = 3, there exist explicit non-commuting X, Y in p_3 failing the Lie triple
--     condition (so their triangle does not lie in any totally geodesic H^2), while
--     the regular geodesic direction diag(2, 0, -2) lies in at least two distinct
--     Cartan-invariant sl_2(R)-triples (principal irreducible and reducible block).
theorem main :
    (∀ {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ),
      isInP X → isInP Y → isInP Z →
        isInK (matBracket X Y) ∧
        isInP (matBracket (matBracket X Y) Z) ∧
        Matrix.trace (matBracket (matBracket X Y) X * Y) =
          -Matrix.trace ((matBracket X Y).transpose * matBracket X Y) ∧
        Matrix.trace (matBracket (matBracket X Y) X * Y) ≤ 0 ∧
        (Matrix.trace (matBracket (matBracket X Y) X * Y) = 0 ↔ matBracket X Y = 0)) ∧
    (∀ {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ),
      isInP X → isInP Y →
      Matrix.trace (X * X) = 1 → Matrix.trace (Y * Y) = 1 → Matrix.trace (X * Y) = 0 →
      matBracket X Y ≠ 0 →
        let k : ℝ := Matrix.trace ((matBracket X Y).transpose * matBracket X Y)
        0 < k ∧
        (isLieTriple2D X Y ↔
          (matBracket (matBracket X Y) X = (-k) • Y ∧
           matBracket (matBracket X Y) Y = k • X)) ∧
        (isLieTriple2D X Y ↔
          ∃ H E F : Matrix (Fin d) (Fin d) ℝ,
            isCartanSl2Triple H E F ∧
            X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) ∧
            Y ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)))) ∧
    (∃ H E F : Matrix (Fin 2) (Fin 2) ℝ,
      isCartanSl2Triple H E F ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, isInP X →
        X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ((∃ X Y : Matrix (Fin 3) (Fin 3) ℝ,
        isInP X ∧ isInP Y ∧ matBracket X Y ≠ 0 ∧ ¬ isLieTriple2D X Y) ∧
     (∃ (G H₁ E₁ F₁ H₂ E₂ F₂ : Matrix (Fin 3) (Fin 3) ℝ),
        isInP G ∧ G ≠ 0 ∧
        isCartanSl2Triple H₁ E₁ F₁ ∧ isCartanSl2Triple H₂ E₂ F₂ ∧
        G ∈ Submodule.span ℝ ({H₁, E₁ + F₁} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
        G ∈ Submodule.span ℝ ({H₂, E₂ + F₂} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
        Submodule.span ℝ ({H₁, E₁ + F₁} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ≠
          Submodule.span ℝ ({H₂, E₂ + F₂} : Set (Matrix (Fin 3) (Fin 3) ℝ)))) := by
  sorry

end OMA.S_mo_484796
