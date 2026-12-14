import Mathlib

/-! # Intersection numbers on blow ups of toric varieties
https://mathoverflow.net/questions/202051

Intersection-theoretic formulation for the blow-up along the smooth orbit closure of a k-cone. X,Y,Z,P denote the rational Chow rings of the original variety, blow-up, center and exceptional projective normal bundle, respectively. We use the lines convention, with u=c₁(O(1)). C i is the (k-i)-th Chern class of the normal bundle. The input identities are degree functoriality, restriction to the exceptional divisor, and the projective bundle presentation, projection and normalization formulas. Degrees mean integration (zero off top degree).
-/
namespace OMA.S_mo_202051

/-- Segre classes with the fiber dimension shift; computed only in the center's ring. -/
def coeff {Z : Type*} [CommRing Z] (k : ℕ) (C : Fin k → Z) (a : ℕ) : Z :=
  if _h : a < k then (if a+1=k then 1 else 0) else
    -∑ i : Fin k, C i * coeff k C (a-k+i.val)
termination_by a
decreasing_by have := i.isLt; omega

theorem main : ∀ (X Y Z P : Type) [CommRing X] [CommRing Y] [CommRing Z] [CommRing P]
    [Algebra ℚ X] [Algebra ℚ Y] [Algebra ℚ Z] [Algebra ℚ P]
    (n k : ℕ) (_ : 0 < k) (_ : k ≤ n)
    (piPull : X →ₐ[ℚ] Y) (inc : X →ₐ[ℚ] Z) (j : Y →ₐ[ℚ] P) (p : Z →ₐ[ℚ] P)
    (dx : X →ₗ[ℚ] ℚ) (dy : Y →ₗ[ℚ] ℚ) (dz : Z →ₗ[ℚ] ℚ) (push : P →ₗ[ℚ] Z)
    (E : Y) (u : P) (C : Fin k → Z),
    (∀ x, dy (piPull x) = dx x) → (∀ x, j (piPull x) = p (inc x)) → j E = -u →
    (∀ y, dy (y * E) = dz (push (j y))) → (∀ z w, push (p z * w) = z * push w) →
    (∀ a < k, push (u^a) = if a+1=k then 1 else 0) →
    u^k = -∑ i : Fin k, p (C i) * u^i.val →
    ∀ (D : X) (q : ℚ), dy ((piPull D + q • E)^n) = dx (D^n) +
      ∑ a ∈ Finset.range n, (n.choose (a+1) : ℚ) * q^(a+1) * (-1)^a *
        dz ((inc D)^(n-(a+1)) * coeff k C a) := by sorry

end OMA.S_mo_202051
