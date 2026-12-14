import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Bihomogeneous linear-system general-position characterization on ℙ¹ × ℙ¹
Source: https://mathoverflow.net/questions/464562
Credit: @yhay81

The question asks for the characterization of "general position" for points on ℙ¹ × ℙ¹
(analogous to no 3 on a line, no 6 on a conic in ℙ²). As explained in the answer and
comments, the space of bihomogeneous polynomials of bidegree (a, b) on ℙ¹ × ℙ¹ has
dimension (a + 1)(b + 1) (projective dimension (a + 1)(b + 1) - 1), so:
(1) a set of (a + 1)(b + 1) points imposes independent linear conditions on curves of
    bidegree (a, b) (surjective evaluation map) if and only if no nonzero curve of
    bidegree (a, b) passes through all of them (e.g. 2 points not on a ruling for (1,0)/(0,1),
    4 points not on a conic for (1,1), 6 points not on a (1,2)/(2,1) curve);
(2) through any m < (a + 1)(b + 1) points there always passes a nonzero curve of bidegree (a, b);
(3) concretely for rulings (a, b) = (1, 0), two points ((x₀, x₁), (y₀, y₁)) and
    ((x'₀, x'₁), (y'₀, y'₁)) with nonzero y-coordinates lie on no common (1, 0)-ruling
    if and only if x₀ x'₁ ≠ x₁ x'₀.
-/
namespace OMA.S_mo_464562

theorem main :
    ∀ (k : Type) [Field k] (a b : ℕ),
    let evalBihom : ∀ {m : ℕ}, (Fin m → (k × k) × (k × k)) →
        (Fin (a + 1) × Fin (b + 1) → k) → (Fin m → k) :=
      fun pts c r =>
        ∑ p : Fin (a + 1) × Fin (b + 1),
          c p * (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val
    -- (1) (a+1)(b+1) points impose independent conditions iff no nonzero bidegree-(a,b) curve contains them
    (∀ pts : Fin ((a + 1) * (b + 1)) → (k × k) × (k × k),
      Function.Surjective (evalBihom pts) ↔
        ∀ c : Fin (a + 1) × Fin (b + 1) → k, evalBihom pts c = 0 → c = 0) ∧
    -- (2) Fewer than (a+1)(b+1) points always lie on some nonzero bidegree-(a,b) curve
    (∀ (m : ℕ), m < (a + 1) * (b + 1) →
      ∀ pts : Fin m → (k × k) × (k × k),
        ∃ c : Fin (a + 1) × Fin (b + 1) → k, c ≠ 0 ∧ evalBihom pts c = 0) ∧
    -- (3) For bidegree (1, 0) rulings: two points avoid a common ruling iff x₀ x'₁ ≠ x₁ x'₀
    (a = 1 → b = 0 →
      ∀ pts : Fin 2 → (k × k) × (k × k),
        (∀ c : Fin (a + 1) × Fin (b + 1) → k, evalBihom pts c = 0 → c = 0) ↔
          (pts 0).1.1 * (pts 1).1.2 - (pts 0).1.2 * (pts 1).1.1 ≠ 0) := by
  sorry

end OMA.S_mo_464562
