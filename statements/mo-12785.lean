import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

/-!
# MathOverflow 12785: Conjugation Action of a Lie Group on Multiple Copies of Itself and Character Polytopes

We formalize:
1. For any group `G` and `n : ℕ`, the canonical bijections between the diagonal conjugation
   quotient `G^n / G`, the character variety `Hom(F_n, G) / G` of the `(n + 1)`-punctured
   sphere, and the product-one moduli space `{(g_0, ..., g_n) ∈ G^(n+1) | g_0 * ... * g_n = 1} / G`.
2. For `SU(2) ≅ S^3 ⊂ ℍ` (unit quaternions), the fundamental alcove parametrization
   `S^3 / S^3 ≃ [-1, 1]` via the real part (half-trace).
3. For `SU(2)^2 / SU(2)` (the 3-punctured sphere character variety), the exact Jeffrey–Weitsman
   / multiplicative Horn polytope characterization `c₁² + c₂² + c₃² - 2 c₁ c₂ c₃ ≤ 1`,
   diagonal conjugacy rigidity, and the resulting bijection `(S^3)^2 / S^3 ≃ su2TriplePolytope`.
-/

namespace OMA.S_mo_12785

/-- Diagonal conjugation equivalence relation on `n`-tuples `Fin n → G`. -/
def diagConjSetoid (G : Type*) [Group G] (n : ℕ) : Setoid (Fin n → G) where
  r x y := ∃ u : G, ∀ i : Fin n, u * x i * u⁻¹ = y i
  iseqv :=
    { refl := fun x => ⟨1, fun i => by simp⟩
      symm := fun {x y} ⟨u, hu⟩ => ⟨u⁻¹, fun i => by
        rw [← hu i]; simp [mul_assoc]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, fun i => by
        rw [← hv i, ← hu i]; simp [mul_assoc]⟩ }

/-- Conjugation equivalence relation on homomorphisms `FreeGroup (Fin n) →* G`. -/
def freeRepConjSetoid (G : Type*) [Group G] (n : ℕ) : Setoid (FreeGroup (Fin n) →* G) where
  r φ ψ := ∃ u : G, ∀ w : FreeGroup (Fin n), u * φ w * u⁻¹ = ψ w
  iseqv :=
    { refl := fun φ => ⟨1, fun w => by simp⟩
      symm := fun {φ ψ} ⟨u, hu⟩ => ⟨u⁻¹, fun w => by
        rw [← hu w]; simp [mul_assoc]⟩
      trans := fun {φ ψ χ} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, fun w => by
        rw [← hv w, ← hu w]; simp [mul_assoc]⟩ }

/-- Diagonal conjugation equivalence relation on `(n + 1)`-tuples in `G` whose product is `1`. -/
def prodOneConjSetoid (G : Type*) [Group G] (n : ℕ) :
    Setoid {g : Fin (n + 1) → G // (List.ofFn g).prod = 1} where
  r x y := ∃ u : G, ∀ i : Fin (n + 1), u * x.1 i * u⁻¹ = y.1 i
  iseqv :=
    { refl := fun x => ⟨1, fun i => by simp⟩
      symm := fun {x y} ⟨u, hu⟩ => ⟨u⁻¹, fun i => by
        rw [← hu i]; simp [mul_assoc]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, fun i => by
        rw [← hv i, ← hu i]; simp [mul_assoc]⟩ }

/-- Conjugation equivalence relation on unit quaternions (`SU(2) ≅ S^3 ⊂ ℍ`). -/
def unitQuatConjSetoid : Setoid {q : Quaternion ℝ // q.normSq = 1} where
  r x y := ∃ u : Quaternion ℝ, u.normSq = 1 ∧ u * x.1 * u⁻¹ = y.1
  iseqv :=
    { refl := fun x => ⟨1, by simp, by simp⟩
      symm := fun {x y} ⟨u, hu, hxy⟩ =>
        ⟨u⁻¹, by simp [hu], by
          have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
          rw [← hxy, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul,
            mul_assoc, inv_mul_cancel₀ hu0, mul_one]⟩
      trans := fun {x y z} ⟨u, hu, hxy⟩ ⟨v, hv, hyz⟩ =>
        ⟨v * u, by simp [hu, hv], by
          rw [← hyz, ← hxy, mul_inv_rev]; simp only [mul_assoc]⟩ }

/-- Diagonal conjugation equivalence relation on pairs of unit quaternions `(S^3)^2`. -/
def unitQuatPairConjSetoid :
    Setoid ({q : Quaternion ℝ // q.normSq = 1} × {q : Quaternion ℝ // q.normSq = 1}) where
  r x y := ∃ u : Quaternion ℝ, u.normSq = 1 ∧
    u * x.1.1 * u⁻¹ = y.1.1 ∧ u * x.2.1 * u⁻¹ = y.2.1
  iseqv :=
    { refl := fun x => ⟨1, by simp, by simp, by simp⟩
      symm := fun {x y} ⟨u, hu, h1, h2⟩ =>
        ⟨u⁻¹, by simp [hu],
          by
            have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
            rw [← h1, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul,
              mul_assoc, inv_mul_cancel₀ hu0, mul_one],
          by
            have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
            rw [← h2, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul,
              mul_assoc, inv_mul_cancel₀ hu0, mul_one]⟩
      trans := fun {x y z} ⟨u, hu, h1, h2⟩ ⟨v, hv, g1, g2⟩ =>
        ⟨v * u, by simp [hu, hv],
          by rw [← g1, ← h1, mul_inv_rev]; simp only [mul_assoc],
          by rw [← g2, ← h2, mul_inv_rev]; simp only [mul_assoc]⟩ }

/-- The Jeffrey–Weitsman / multiplicative Horn polytope (in half-trace coordinates
`cᵢ = re(qᵢ) = cos θᵢ ∈ [-1, 1]`) for triples of conjugacy classes in `SU(2)` with product `1`. -/
def su2TriplePolytope : Set (ℝ × ℝ × ℝ) :=
  {c | -1 ≤ c.1 ∧ c.1 ≤ 1 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 1 ∧ -1 ≤ c.2.2 ∧ c.2.2 ≤ 1 ∧
    c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 - 2 * c.1 * c.2.1 * c.2.2 ≤ 1}

/-- Main theorem (MO 12785):
1. Identification of `G^n / G` with `Hom(F_n, G) / G` and the `(n + 1)`-punctured sphere
   product-one moduli space for every group `G` and `n : ℕ`.
2. Fundamental alcove classification `S^3 / S^3 ≃ [-1, 1]` for `SU(2)`.
3. Exact realizability, diagonal conjugacy rigidity, and bijection
   `(S^3)^2 / S^3 ≃ su2TriplePolytope` for `SU(2)^2 / SU(2)`. -/
theorem main :
    (∀ (G : Type) [Group G] (n : ℕ),
      Nonempty (Quotient (diagConjSetoid G n) ≃ Quotient (freeRepConjSetoid G n)) ∧
      Nonempty (Quotient (diagConjSetoid G n) ≃ Quotient (prodOneConjSetoid G n))) ∧
    ((∀ q₁ q₂ : Quaternion ℝ, q₁.normSq = 1 → q₂.normSq = 1 →
        ((∃ u : Quaternion ℝ, u.normSq = 1 ∧ u * q₁ * u⁻¹ = q₂) ↔ q₁.re = q₂.re)) ∧
      Nonempty (Quotient unitQuatConjSetoid ≃ {c : ℝ // -1 ≤ c ∧ c ≤ 1})) ∧
    ((∀ c₁ c₂ c₃ : ℝ,
        (∃ q₁ q₂ q₃ : Quaternion ℝ,
          q₁.normSq = 1 ∧ q₂.normSq = 1 ∧ q₃.normSq = 1 ∧
          q₁ * q₂ * q₃ = 1 ∧ q₁.re = c₁ ∧ q₂.re = c₂ ∧ q₃.re = c₃) ↔
        (c₁, c₂, c₃) ∈ su2TriplePolytope) ∧
      (∀ q₁ q₂ q₃ q₁' q₂' q₃' : Quaternion ℝ,
        q₁.normSq = 1 → q₂.normSq = 1 → q₃.normSq = 1 →
        q₁'.normSq = 1 → q₂'.normSq = 1 → q₃'.normSq = 1 →
        q₁ * q₂ * q₃ = 1 → q₁' * q₂' * q₃' = 1 →
        ((∃ u : Quaternion ℝ, u.normSq = 1 ∧
            u * q₁ * u⁻¹ = q₁' ∧ u * q₂ * u⁻¹ = q₂' ∧ u * q₃ * u⁻¹ = q₃') ↔
          q₁.re = q₁'.re ∧ q₂.re = q₂'.re ∧ q₃.re = q₃'.re)) ∧
      Nonempty (Quotient unitQuatPairConjSetoid ≃ su2TriplePolytope)) := by
  sorry

end OMA.S_mo_12785
