import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# MathOverflow 206473: Graded rings of degree-4 divisors on a genus 2 curve

Let `X : y^2 = f(x)` be a smooth projective hyperelliptic curve of genus 2 over a field `k`
of characteristic `≠ 2`, where `f ∈ k[x]` is monic of degree 6, with canonical divisor `K`
and hyperelliptic involution `j(x, y) = (x, -y)`.

There are three classes of degree-4 divisors `D` on `X`:
1. `D = 2K` (the 2nd Veronese subring of the canonical ring `R(X, K)`),
2. `D = K + p + q` with `p ≠ q` and `j(p) ≠ q` (normalized to `p = (0, α)`, `q = (1, β)`),
3. `D = K + 2p` with `j(p) ≠ p` (normalized to `p = (0, α)`, `α ≠ 0`).

In all three cases, `dim_k H^0(X, nD) = 4n - 1` for every `n ≥ 1`, and we give exact graded
presentations of `R(X, D)`:
- For `2K`: 5 generators `u, v, w` (deg 1) and `a, b` (deg 2) subject to 1 quadric (`uw = v^2`),
  2 degree-3 syzygies, and 3 degree-4 relations.
- For `K + p + q` and `K + 2p`: 4 generators `X₀, X₁, X₂` (deg 1) and `T` (deg 2) subject to
  2 degree-3 relations *linear in `T`* and 1 degree-4 relation monic quadratic in `T`.
  In particular, there are no nonzero cubic relations in `X₀, X₁, X₂` alone; eliminating `T`
  from the two degree-3 relations yields the explicit nodal (resp. cuspidal) plane quartic
  image of `φ_D : X → P^2`.
-/

namespace OMA.S_mo_206473

open Polynomial MvPolynomial

section Definitions

variable {k : Type*} [Field k]

/-- The affine coordinate ring `k[x, y] / (y^2 - f(x))` of the hyperelliptic curve `y^2 = f(x)`. -/
abbrev HyperellipticCoordRing (f : Polynomial k) : Type _ :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span
      ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k))

/-- The coordinate `x` in `k[x, y] / (y^2 - f(x))`. -/
noncomputable def coordX (f : Polynomial k) : HyperellipticCoordRing f :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y` in `k[x, y] / (y^2 - f(x))`. -/
noncomputable def coordY (f : Polynomial k) : HyperellipticCoordRing f :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- The maximal ideal `(x - a, y - b)` of a point `(a, b)` on `y^2 = f(x)`. -/
noncomputable def pointIdeal (f : Polynomial k) (a b : k) : Ideal (HyperellipticCoordRing f) :=
  Ideal.span {coordX f - algebraMap k _ a, coordY f - algebraMap k _ b}

/-- Elements `P(x) + Q(x) y` of `k[x, y]/(y^2 - f(x))` with `deg P ≤ m` and `deg Q ≤ m - 3`
(and `Q = 0` for `m < 3`), representing `H^0(X, mK)` on the affine chart. -/
noncomputable def degBound (f : Polynomial k) (m : ℕ) : Submodule k (HyperellipticCoordRing f) where
  carrier :=
    {g | ∃ P Q : Polynomial k,
      g = Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f ∧
      P.natDegree ≤ m ∧ (m < 3 → Q = 0) ∧ (3 ≤ m → Q.natDegree ≤ m - 3)}
  zero_mem' := ⟨0, 0, by simp, by simp, fun _ => rfl, fun _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨P₁, Q₁, rfl, hP₁, hQ₁0, hQ₁⟩ ⟨P₂, Q₂, rfl, hP₂, hQ₂0, hQ₂⟩
    refine ⟨P₁ + P₂, Q₁ + Q₂, by simp only [map_add]; ring,
      le_trans (Polynomial.natDegree_add_le P₁ P₂) (max_le hP₁ hP₂),
      fun hm => by simp [hQ₁0 hm, hQ₂0 hm],
      fun hm => le_trans (Polynomial.natDegree_add_le Q₁ Q₂) (max_le (hQ₁ hm) (hQ₂ hm))⟩
  smul_mem' := by
    rintro c _ ⟨P, Q, rfl, hP, hQ0, hQ⟩
    refine ⟨c • P, c • Q, by simp only [map_smul, smul_mul_assoc, smul_add],
      le_trans (Polynomial.natDegree_smul_le c P) hP,
      fun hm => by simp [hQ0 hm],
      fun hm => le_trans (Polynomial.natDegree_smul_le c Q) (hQ hm)⟩

/-- `H^0(X, 2nK)` for Case 1 (`D = 2K`). -/
noncomputable def H0_2K (f : Polynomial k) (n : ℕ) : Submodule k (HyperellipticCoordRing f) :=
  degBound f (2 * n)

/-- `H^0(X, n(K + p + q))` for Case 2 (`p = (0, α)`, `q = (1, β)`), cleared by `x^n(x - 1)^n`. -/
noncomputable def H0_node (f : Polynomial k) (α β : k) (n : ℕ) :
    Submodule k (HyperellipticCoordRing f) :=
  degBound f (3 * n) ⊓
    ((pointIdeal f 0 (-α) ^ n).restrictScalars k ⊓ (pointIdeal f 1 (-β) ^ n).restrictScalars k)

/-- `H^0(X, n(K + 2p))` for Case 3 (`p = (0, α)`, `α ≠ 0`), cleared by `x^(2n)`. -/
noncomputable def H0_cusp (f : Polynomial k) (α : k) (n : ℕ) :
    Submodule k (HyperellipticCoordRing f) :=
  degBound f (3 * n) ⊓ (pointIdeal f 0 (-α) ^ (2 * n)).restrictScalars k

/-- The graded section ring carrier `⊕_{n ≥ 0} H(n) U^n` inside `A(f)[U]`. -/
def gradedSectionCarrier (f : Polynomial k) (H : ℕ → Submodule k (HyperellipticCoordRing f)) :
    Set (Polynomial (HyperellipticCoordRing f)) :=
  {p | ∀ n : ℕ, p.coeff n ∈ H n}

/-- The cubic polynomial `F(u, v, w)` representing the monic sextic `f(x)` in `(u, v, w)`. -/
noncomputable def case1Cubic (f : Polynomial k) : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 2 ^ 3 +
    MvPolynomial.C (f.coeff 5) * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (f.coeff 4) * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (f.coeff 3) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C (f.coeff 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
    MvPolynomial.C (f.coeff 1) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C (f.coeff 0) * MvPolynomial.X 0 ^ 3

/-- The 6 defining relations of `R(X, 2K)` in `k[u, v, w, a, b]` (1 in deg 2, 2 in deg 3, 3 in deg 4). -/
noncomputable def case1Ideal (f : Polynomial k) : Ideal (MvPolynomial (Fin 5) k) :=
  Ideal.span
    ({MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4,
      MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4,
      MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f,
      MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f,
      MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f} : Set (MvPolynomial (Fin 5) k))

/-- Evaluation map `k[u, v, w, a, b] → A(f)[U]` for `D = 2K`:
`u ↦ U`, `v ↦ xU`, `w ↦ x^2 U`, `a ↦ y U^2`, `b ↦ xy U^2`. -/
noncomputable def case1Map (f : Polynomial k) :
    MvPolynomial (Fin 5) k →ₐ[k] Polynomial (HyperellipticCoordRing f) :=
  MvPolynomial.aeval
    ![Polynomial.X,
      Polynomial.C (coordX f) * Polynomial.X,
      Polynomial.C (coordX f ^ 2) * Polynomial.X,
      Polynomial.C (coordY f) * Polynomial.X ^ 2,
      Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2]

/-- First degree-3 relation `R₁ = X₀ T - (X₁ X₂^2 - X₁^3)` (linear in `T = X₃`). -/
noncomputable def deg4Rel1 : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 * MvPolynomial.X 3 -
    (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 3)

/-- Second degree-3 relation `R₂` (linear in `T = X₃`) for Cases 2 (`δ = 1`) and 3 (`δ = 0`). -/
noncomputable def deg4Rel2 (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) : MvPolynomial (Fin 4) k :=
  (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * MvPolynomial.X 3 -
    (MvPolynomial.C (2 : k) * (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) *
        MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C (g₃ + δ) * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C g₂ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 +
      MvPolynomial.C g₁ * MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 3)

/-- Degree-4 relation `R₃` (monic quadratic in `T = X₃`) for Cases 2 (`δ = 1`) and 3 (`δ = 0`). -/
noncomputable def deg4Rel3 (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) : MvPolynomial (Fin 4) k :=
  let L : MvPolynomial (Fin 4) k :=
    MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0
  MvPolynomial.X 3 ^ 2 -
    (MvPolynomial.C δ * MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (2 : k) * L * MvPolynomial.X 2 ^ 3 +
      MvPolynomial.C g₃ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.C g₂ * MvPolynomial.X 1 * MvPolynomial.X 0 * MvPolynomial.X 3 +
      MvPolynomial.C g₁ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 -
      MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 2 * L * MvPolynomial.X 2 -
      MvPolynomial.C g₀ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2)

/-- The defining ideal `(R₁, R₂, R₃)` of `R(X, D)` for Cases 2 (`δ = 1`) and 3 (`δ = 0`). -/
noncomputable def deg4Ideal (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {deg4Rel1, deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃, deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃}

/-- The plane quartic `Q(X₀, X₁, X₂)` obtained by eliminating `T` from `R₁` and `R₂`. -/
noncomputable def deg4Quartic (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C (2 : k) *
      (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) *
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 -
    (MvPolynomial.X 1 ^ 4 +
      MvPolynomial.C g₃ * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 0 +
      MvPolynomial.C g₂ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C g₁ * MvPolynomial.X 1 * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 4)

/-- Unified evaluation map `k[X₀, X₁, X₂, T] → A(f)[U]` for Cases 2 (`δ = 1`) and 3 (`δ = 0`). -/
noncomputable def deg4Map (f : Polynomial k) (δ l₀ l₁ : k) :
    MvPolynomial (Fin 4) k →ₐ[k] Polynomial (HyperellipticCoordRing f) :=
  let D₀ : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
  let L : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f
  MvPolynomial.aeval
    ![Polynomial.C D₀ * Polynomial.X,
      Polynomial.C (coordX f * D₀) * Polynomial.X,
      Polynomial.C (L + coordY f) * Polynomial.X,
      Polynomial.C (coordX f * ((L + coordY f) ^ 2 - coordX f ^ 2 * D₀ ^ 2)) * Polynomial.X ^ 2]

/-- Embedding `k[X₀, X₁, X₂] ↪ k[X₀, X₁, X₂, T]`. -/
noncomputable def embed3to4 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

/-- Affine chart `X₂ = 1` of a ternary polynomial in `k[X₀, X₁, X₂]` near `[0 : 0 : 1]`. -/
noncomputable def affineChartAt001 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) k)]

end Definitions

/--
Main theorem for MO 206473: complete explicit construction and geometric interpretation of the
graded section rings `R(X, D)` for all three degree-4 divisor classes `D = 2K`, `D = K + p + q`,
and `D = K + 2p` on a smooth genus-2 hyperelliptic curve `X : y^2 = f(x)` over a field `k`
of characteristic `≠ 2`.
-/
theorem main :
    ∀ (k : Type*) [Field k], (2 : k) ≠ 0 →
    ∀ (f : Polynomial k), f.Monic → f.natDegree = 6 →
    -- Case 1: D = 2K (2nd Veronese of the canonical ring)
    (RingHom.ker (case1Map f).toRingHom = case1Ideal f ∧
      Set.range (case1Map f) = gradedSectionCarrier f (H0_2K f) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n)) ∧
      case1Map f (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) = 0) ∧
    -- Case 2: D = K + p + q with p = (0, α), q = (1, β), smooth at p and q (nodal quartic)
    (∀ α β : k,
      f.eval 0 = α ^ 2 → f.eval 1 = β ^ 2 →
      (α = 0 → ¬ (Polynomial.X ^ 2 ∣ f)) →
      (β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) →
      ∃ g₀ g₁ g₂ g₃ : k,
        let l₀ : k := α
        let l₁ : k := β - α
        let Q := deg4Quartic (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
        RingHom.ker (deg4Map f 1 l₀ l₁).toRingHom = deg4Ideal 1 l₀ l₁ g₀ g₁ g₂ g₃ ∧
        Set.range (deg4Map f 1 l₀ l₁) = gradedSectionCarrier f (H0_node f α β) ∧
        (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) ∧
        -- No nonzero cubic relations in X₀, X₁, X₂ alone (refuting the OP's guess)
        (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
          deg4Map f 1 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
        -- Eliminating T from R₁, R₂ produces the explicit nodal plane quartic Q
        ((MvPolynomial.X 1 - MvPolynomial.X 0) * deg4Rel1 -
            MvPolynomial.X 0 * deg4Rel2 1 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
        deg4Map f 1 l₀ l₁ (embed3to4 Q) = 0 ∧
        -- Node at [0 : 0 : 1]: affine chart X₂ = 1 vanishes to order 2 with tangent cone X₁(X₁ - X₀)
        (let qAff := affineChartAt001 Q;
          MvPolynomial.coeff 0 qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -1 ∧
          MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1)) ∧
    -- Case 3: D = K + 2p with p = (0, α), j(p) ≠ p (i.e. α ≠ 0) (cuspidal quartic)
    (∀ α : k,
      f.eval 0 = α ^ 2 → α ≠ 0 →
      ∃ g₀ g₁ g₂ g₃ : k,
        let l₀ : k := α
        let l₁ : k := f.coeff 1 / (2 * α)
        let Q := deg4Quartic (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
        RingHom.ker (deg4Map f 0 l₀ l₁).toRingHom = deg4Ideal 0 l₀ l₁ g₀ g₁ g₂ g₃ ∧
        Set.range (deg4Map f 0 l₀ l₁) = gradedSectionCarrier f (H0_cusp f α) ∧
        (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) ∧
        -- No nonzero cubic relations in X₀, X₁, X₂ alone
        (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
          deg4Map f 0 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
        -- Eliminating T from R₁, R₂ produces the explicit cuspidal plane quartic Q
        (MvPolynomial.X 1 * deg4Rel1 -
            MvPolynomial.X 0 * deg4Rel2 0 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
        deg4Map f 0 l₀ l₁ (embed3to4 Q) = 0 ∧
        -- Ordinary cusp at [0 : 0 : 1]: affine chart X₂ = 1 has tangent cone X₁^2 and X₀^3-coeff -2α ≠ 0
        (let qAff := affineChartAt001 Q;
          MvPolynomial.coeff 0 qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
          MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * α)) := by
  sorry

end OMA.S_mo_206473
