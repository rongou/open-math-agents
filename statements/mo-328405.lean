import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.TensorProduct.Maps

namespace OMA.S_mo_328405

open scoped TensorProduct

/-!
# Centralizer of the Diagonal Coproduct Δ(U(g)) in U(g) ⊗ U(g) (MO 328405)

Formalization of the centralizer `C(Δ(U(L)))` of the diagonal coproduct
`Δ : U(L) → U(L) ⊗_R U(L)` inside `U(L) ⊗_R U(L)` for any Lie algebra `L`
over a commutative ring `R`:
1. Equivalence of the Lie-algebra centralizer `C(Δ(L))` and the enveloping-algebra
   centralizer `C(Δ(U(L)))`.
2. Cocommutativity `τ ∘ Δ = Δ`, counit axioms `(ε ⊗ id) ∘ Δ = id` and
   `(id ⊗ ε) ∘ Δ = id`, and invariance of `C(Δ(U(L)))` under the tensor flip `τ`.
3. Center embeddings: `Z(U) ⊗ 1`, `1 ⊗ Z(U)`, and `Δ(Z(U))` lie in `C(Δ(U(L)))`,
   with `Z(U) ⊗ 1` and `1 ⊗ Z(U)` central in `U ⊗ U`.
4. General split Casimir criterion and polarization identity
   `Δ(C₂) = C₂ ⊗ 1 + 1 ⊗ C₂ + Ω + Ω'`.
5. Explicit `sl₂` split Casimir `Ω = h⊗h + 2(e⊗f) + 2(f⊗e)` and quadratic Casimir
   `C₂ = h² + 2ef + 2fe` over any commutative ring `R`: `Ω ∈ C(Δ(U))`, `τ(Ω) = Ω`,
   `C₂ ∈ Z(U)`, and `Δ(C₂) = C₂ ⊗ 1 + 1 ⊗ C₂ + 2Ω`.
6. Abelian Lie algebra collapse: if `[x, y] = 0` for all `x, y ∈ L`, then `C(Δ(U(L))) = ⊤`.
-/

/-- The diagonal coproduct `Δ : U(L) →ₐ[R] U(L) ⊗_R U(L)` sending
`ι(x) ↦ ι(x) ⊗ 1 + 1 ⊗ ι(x)`. -/
def diagCoproduct (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] :
    UniversalEnvelopingAlgebra R L →ₐ[R]
      UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L :=
  letI : LieRing (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
    LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift R
    { toFun := fun x =>
        Algebra.TensorProduct.includeLeft (S := R) (UniversalEnvelopingAlgebra.ι R x) +
        Algebra.TensorProduct.includeRight (UniversalEnvelopingAlgebra.ι R x)
      map_add' := fun x y => by
        simp only [map_add]
        abel
      map_smul' := fun r x => by
        simp only [map_smul, RingHom.id_apply, smul_add]
      map_lie' := fun {x y} => by
        simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          LieHom.map_lie, LieRing.of_associative_ring_bracket, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel }

/-- The counit `ε : U(L) →ₐ[R] R` sending `ι(x) ↦ 0`. -/
def counit (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] :
    UniversalEnvelopingAlgebra R L →ₐ[R] R :=
  UniversalEnvelopingAlgebra.lift R 0

/-- The centralizer of `Δ(U(L))` in `U(L) ⊗_R U(L)`. -/
def diagCentralizer (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] :
    Subalgebra R (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  Subalgebra.centralizer R (Set.range (diagCoproduct R L))

/-- Split Casimir tensor `∑ i, ι(e i) ⊗ ι(f i)` in `U(L) ⊗_R U(L)`. -/
def splitCasimir (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    {n : ℕ} (e f : Fin n → L) :
    UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L :=
  ∑ i : Fin n, UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i)

/-- Quadratic Casimir element `∑ i, ι(e i) * ι(f i)` in `U(L)`. -/
def quadraticCasimir (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    {n : ℕ} (e f : Fin n → L) : UniversalEnvelopingAlgebra R L :=
  ∑ i : Fin n, UniversalEnvelopingAlgebra.ι R (e i) * UniversalEnvelopingAlgebra.ι R (f i)

/-- Explicit `sl₂` split Casimir element `h ⊗ h + 2(e ⊗ f) + 2(f ⊗ e)` in `U(L) ⊗_R U(L)`. -/
def sl2SplitCasimir (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (h e f : L) :
    UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L :=
  UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h +
    (2 : R) • (UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f) +
    (2 : R) • (UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e)

/-- Explicit `sl₂` quadratic Casimir element `h² + 2ef + 2fe` in `U(L)`. -/
def sl2QuadraticCasimir (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (h e f : L) : UniversalEnvelopingAlgebra R L :=
  UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
    (2 : R) • (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f) +
    (2 : R) • (UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e)

/-- Main theorem for MO 328405: structure of the centralizer of `Δ(U(L))` in `U(L) ⊗_R U(L)`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L],
      Subalgebra.centralizer R
        (Set.range (fun x : L => diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x))) =
        diagCentralizer R L) ∧
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L],
      ((Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (diagCoproduct R L) =
        diagCoproduct R L) ∧
      ((Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (counit R L)
          (AlgHom.id R (UniversalEnvelopingAlgebra R L))).comp (diagCoproduct R L)) =
        AlgHom.id R (UniversalEnvelopingAlgebra R L)) ∧
      ((Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R (UniversalEnvelopingAlgebra R L))
          (counit R L)).comp (diagCoproduct R L)) =
        AlgHom.id R (UniversalEnvelopingAlgebra R L)) ∧
      (∀ z, z ∈ diagCentralizer R L ↔
        Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L) z ∈ diagCentralizer R L)) ∧
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
      (c : UniversalEnvelopingAlgebra R L),
      c ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L) →
        Algebra.TensorProduct.includeLeft (S := R) c ∈
          Subalgebra.center R
            (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) ∧
        Algebra.TensorProduct.includeRight c ∈
          Subalgebra.center R
            (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) ∧
        Algebra.TensorProduct.includeLeft (S := R) c ∈ diagCentralizer R L ∧
        Algebra.TensorProduct.includeRight c ∈ diagCentralizer R L ∧
        diagCoproduct R L c ∈ diagCentralizer R L) ∧
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
      (n : ℕ) (e f : Fin n → L),
      (∀ x : L, ∑ i : Fin n,
        (UniversalEnvelopingAlgebra.ι R ⁅x, e i⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i) +
          UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, f i⁆) = 0) →
        splitCasimir R L e f ∈ diagCentralizer R L ∧
        diagCoproduct R L (quadraticCasimir R L e f) =
          Algebra.TensorProduct.includeLeft (S := R) (quadraticCasimir R L e f) +
          Algebra.TensorProduct.includeRight (quadraticCasimir R L e f) +
          splitCasimir R L e f + splitCasimir R L f e) ∧
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] (h e f : L),
      ⁅h, e⁆ = (2 : R) • e →
      ⁅h, f⁆ = -((2 : R) • f) →
      ⁅e, f⁆ = h →
      (∀ x : L, ∃ a b c : R, x = a • h + b • e + c • f) →
        sl2SplitCasimir R L h e f ∈ diagCentralizer R L ∧
        Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L) (sl2SplitCasimir R L h e f) =
          sl2SplitCasimir R L h e f ∧
        sl2QuadraticCasimir R L h e f ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L) ∧
        diagCoproduct R L (sl2QuadraticCasimir R L h e f) =
          Algebra.TensorProduct.includeLeft (S := R) (sl2QuadraticCasimir R L h e f) +
          Algebra.TensorProduct.includeRight (sl2QuadraticCasimir R L h e f) +
          (2 : R) • sl2SplitCasimir R L h e f) ∧
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L],
      (∀ x y : L, ⁅x, y⁆ = 0) → diagCentralizer R L = ⊤) := by
  sorry

end OMA.S_mo_328405
