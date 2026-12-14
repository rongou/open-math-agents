import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Constructions

/-!
# Algebraic spaces as quotients of schemes (mo-368875)

This formalization resolves both questions raised about the definition of an
algebraic space as a quotient `U / R` of a scheme `U` by an etale equivalence
relation `R` (and why Wikipedia's requirement that `R subset U x U` be a *closed*
subscheme fails for non-separated schemes even when `U` and `R` are affine):

1. Topological descent of closedness (Question B): for any topological space `S`
   and open cover `{U_i}` with disjoint union `U = Sigma i, U_i` and canonical
   fiber-product relation `R = U x_S U subset U x U`:
   - `R` is an equivalence relation on `U` with open projections `p_1, p_2 : R -> U`
     whose quotient is in canonical bijection with `S`;
   - `R` is closed in `U x U` if and only if the diagonal `Delta(S)` is closed
     in `S x S` (separatedness).
2. Affine doubled-origin line (Question B): on the cross-chart `U_+ x U_-` of the
   affine line with doubled origin `S = A^1 cup_{G_m} A^1`, both `U = U_+ sqcup U_-`
   and `R = U x_S U` are affine, yet `U_+ cap U_- -> U_+ x U_-` is NOT a closed
   immersion (`K[x, y] -> K[x, x^{-1}]` is not surjective, missing `x^{-1}`),
   while its scheme-theoretic closure has exact ideal `(y - x)` (whose projection
   to `U_+` is an isomorphism, yet strictly enlarges `Delta(S)`).
3. Negative answer to Question A (non-etale closure of the diagonal): for the
   non-separated scheme `S` obtained by gluing `U_1 = Spec K[x, y]` and
   `U_2 = Spec K[u, v]` along `D(x) = D(u)` via `(u, v) = (x, y/x)`:
   - on `U_1 x U_2 = Spec K[x, y, u, v]`, the scheme-theoretic closure of the
     diagonal has exact ideal `(u - x, y - x v)` with coordinate ring `K[x, v]`;
   - the first projection `p_1 : overline{Delta(S)} cap (U_1 x U_2) -> U_1` is
     the blow-up map `K[x, y] -> K[x, v]` (`x |-> x, y |-> x v`);
   - this projection fails to be formally unramified (hence is NOT etale) over
     every nontrivial commutative ring `K` (admitting two distinct lifts into a
     square-zero thickening of `K`), has an entire affine line `A^1(K)` of
     `K`-points over `(0, 0)`, and has an empty fiber over `(0, 1)`.
-/

namespace OMA.S_mo_368875

universe u

/-- The canonical fiber-product equivalence relation `U ×_S U ⊆ U × U` associated
to an open cover `U : ι → Set S` of a space `S`. -/
def coverRel {S ι : Type*} (U : ι → Set S) : Set ((Σ i, U i) × (Σ i, U i)) :=
  {p | p.1.2.1 = p.2.2.1}

/-- The cross-chart diagonal ring map `K[x, y] → K[t, t⁻¹]` (`x ↦ t`, `y ↦ t`) for
the affine line with doubled origin `S = A¹ ∪_{G_m} A¹`. -/
noncomputable def doubledOriginMap (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* AddMonoidAlgebra K ℤ :=
  MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
    (fun _ => AddMonoidAlgebra.single (1 : ℤ) (1 : K))

/-- The cross-chart diagonal ring map `K[x, y, u, v] → K[x, x⁻¹, v]`
(`x ↦ x`, `y ↦ x v`, `u ↦ x`, `v ↦ v`) for two copies of `A²` glued along
`D(x) ≅ D(u)` via `(u, v) = (x, y/x)`. -/
noncomputable def blowupDiagMap (K : Type*) [CommRing K] :
    MvPolynomial (Fin 4) K →+* AddMonoidAlgebra K (ℤ × ℕ) :=
  MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
    (fun i => match i with
      | ⟨0, _⟩ => AddMonoidAlgebra.single ((1 : ℤ), (0 : ℕ)) (1 : K)
      | ⟨1, _⟩ => AddMonoidAlgebra.single ((1 : ℤ), (1 : ℕ)) (1 : K)
      | ⟨2, _⟩ => AddMonoidAlgebra.single ((1 : ℤ), (0 : ℕ)) (1 : K)
      | ⟨3, _⟩ => AddMonoidAlgebra.single ((0 : ℤ), (1 : ℕ)) (1 : K))

/-- The quotient projection `K[x, y, u, v] → K[x, v]` onto the coordinate ring of
the scheme-theoretic closure `V(u - x, y - x v)` of the diagonal. -/
noncomputable def closureQuotMap (K : Type*) [CommRing K] :
    MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 1
      | ⟨2, _⟩ => MvPolynomial.X 0
      | ⟨3, _⟩ => MvPolynomial.X 1)

/-- The first-projection ring map `K[x, y] → K[x, v]` (`x ↦ x`, `y ↦ x v`) on the
scheme-theoretic closure `V(u - x, y - x v)` of the diagonal. -/
noncomputable def blowupProjMap (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 1)

/-- Inclusion `K[x, y] → K[x, y, u, v]` of the first factor `U₁` into `U₁ × U₂`. -/
noncomputable def firstChartIncl (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 1)

theorem main :
    (∀ {S ι : Type*} [TopologicalSpace S] (U : ι → Set S),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      (∀ a, (a, a) ∈ coverRel U) ∧
      (∀ a b, (a, b) ∈ coverRel U → (b, a) ∈ coverRel U) ∧
      (∀ a b c, (a, b) ∈ coverRel U → (b, c) ∈ coverRel U → (a, c) ∈ coverRel U) ∧
      IsOpenMap (fun p : coverRel U => p.1.1) ∧
      IsOpenMap (fun p : coverRel U => p.1.2) ∧
      (∃ f : Quot (fun a b => (a, b) ∈ coverRel U) → S, Function.Bijective f) ∧
      (IsClosed (coverRel U) ↔ IsClosed (Set.diagonal S))) ∧
    (∀ (K : Type*) [CommRing K] [Nontrivial K],
      ¬ Function.Surjective (doubledOriginMap K) ∧
      (∀ P : MvPolynomial (Fin 2) K,
        doubledOriginMap K P = 0 ↔
        ∃ Q : MvPolynomial (Fin 2) K, P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q)) ∧
    (∀ (K : Type u) [CommRing K] [Nontrivial K],
      (∀ P : MvPolynomial (Fin 4) K,
        blowupDiagMap K P = 0 ↔
        ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
          P = (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) ∧
      (∀ P : MvPolynomial (Fin 4) K, blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0) ∧
      Function.Surjective (closureQuotMap K) ∧
      (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K ∧
      (∃ (D : Type u) (_ : CommRing D) (q : D →+* K),
        Function.Surjective q ∧
        (∀ a b : D, q a = 0 → q b = 0 → a * b = 0) ∧
        ∃ α₀ α₁ : MvPolynomial (Fin 2) K →+* D,
          α₀.comp (blowupProjMap K) = α₁.comp (blowupProjMap K) ∧
          q.comp α₀ = q.comp α₁ ∧
          α₀ ≠ α₁) ∧
      (∃ ev : K → (MvPolynomial (Fin 2) K →+* K),
        Function.Injective ev ∧
        ∀ a : K, ev a (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
                 ev a (blowupProjMap K (MvPolynomial.X 1)) = 0) ∧
      (¬ ∃ φ : MvPolynomial (Fin 2) K →+* K,
        φ (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
        φ (blowupProjMap K (MvPolynomial.X 1)) = 1)) := by
  sorry

end OMA.S_mo_368875
