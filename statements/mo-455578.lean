import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# On the invariance of the Kaledin class (MathOverflow 455578)

Let `k` be a commutative ring and `V` a `k`-module (modeling the desuspension `sA` of a graded
associative algebra `A`), equipped with a grading involution `σ : V →ₗ[k] V`.
We form the concrete truncated tensor coalgebra
`TCoalg k V n = ∏ m : Fin n, TensorPower k (m.1 + 1) V`
with its reduced deconcatenation coproduct `deconcat`, bar differentials `barDiff2` (from a binary
multiplication `b₂`) and `barDiffN` (from an `n`-ary multiplication `bₙ`), special `A_∞`-isomorphisms
`specBarAuto` of the form `(id, 0, ..., 0, φ)`, and the bar Hochschild differential `hochDiff`.

We prove:
1. Over any commutative `ℚ`-algebra `k`, for every `n ≥ 3`, two minimal `A_∞`-structures
   `(b₂, bₙ)` and `(b₂, bₙ')` with the same binary multiplication `b₂` are `A_∞`-isomorphic up to
   order `n` via a general unitriangular bar coalgebra automorphism `(id, ψ₂, ..., ψₙ₋₁)` if and
   only if they are isomorphic via a special automorphism `(id, 0, ..., 0, φₙ₋₁)`, if and only if
   `bₙ' - bₙ = hochDiff φₙ₋₁` (so `[bₙ] = [bₙ']` in Hochschild cohomology).
2. In characteristic `2`, this fails already at `n = 4` on `k[x]/(x²)` (`V = k × k`): there is a
   general unitriangular bar coalgebra automorphism `(id, ψ₂, 0)` carrying `(b₂, 0)` to
   `(b₂, ψ₂ ∪ ψ₂)`, yet `ψ₂ ∪ ψ₂` is not a Hochschild coboundary.
-/

namespace OMA.S_mo_455578

open scoped TensorProduct TensorPower

/-- Truncated reduced tensor coalgebra `⨁_{m=1}^n V^{⊗ m}` up to tensor length `n`. -/
abbrev TCoalg (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) : Type :=
  ∀ m : Fin n, ⨂[k]^(m.1 + 1) V

/-- Canonical projection from `TCoalg k V n` to the `(m.1 + 1)`-th tensor power. -/
def proj (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) (m : Fin n) :
    TCoalg k V n →ₗ[k] ⨂[k]^(m.1 + 1) V :=
  LinearMap.proj m

/-- Canonical inclusion of the `(m.1 + 1)`-th tensor power into `TCoalg k V n`. -/
noncomputable def incl (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) (m : Fin n) :
    ⨂[k]^(m.1 + 1) V →ₗ[k] TCoalg k V n :=
  LinearMap.single k (fun i : Fin n => ⨂[k]^(i.1 + 1) V) m

/-- Reduced deconcatenation coproduct on `TCoalg k V n`. -/
noncomputable def deconcat (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    TCoalg k V n →ₗ[k] TCoalg k V n ⊗[k] TCoalg k V n :=
  ∑ m : Fin n, ∑ i : Fin m.1,
    (TensorProduct.map
        (incl k V n ⟨i.1, Nat.lt_trans i.2 m.2⟩)
        (incl k V n ⟨m.1 - 1 - i.1, by omega⟩)).comp
      (((TensorPower.mulEquiv (R := k) (M := V)
          (n := i.1 + 1) (m := m.1 - 1 - i.1 + 1)).symm.toLinearMap).comp
        (((TensorPower.cast k V (show m.1 + 1 = (i.1 + 1) + (m.1 - 1 - i.1 + 1) by omega)).toLinearMap).comp
          (proj k V n m)))

/-- A unitriangular bar coalgebra automorphism of `TCoalg k V n` (modeling an `A_∞`-isomorphism
up to order `n` with linear part `id`). -/
def IsBarCoalgAuto (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ)
    (F : TCoalg k V n →ₗ[k] TCoalg k V n) : Prop :=
  (deconcat k V n).comp F = (TensorProduct.map F F).comp (deconcat k V n) ∧
  (∀ i j : Fin n, j.1 < i.1 → (proj k V n i).comp (F.comp (incl k V n j)) = 0) ∧
  (∀ i : Fin n, (proj k V n i).comp (F.comp (incl k V n i)) = LinearMap.id)

/-- Functorial `r`-th tensor power of a linear endomorphism `σ : V →ₗ[k] V`. -/
noncomputable def tensorPowMap (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
    (σ : V →ₗ[k] V) (r : ℕ) : ⨂[k]^r V →ₗ[k] ⨂[k]^r V :=
  PiTensorProduct.map (fun _ : Fin r => σ)

/-- The component `V^{⊗ (m + 2)} → V^{⊗ (m + 1)}` of the bar coderivation induced by `b₂`. -/
noncomputable def barDiff2Step (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
    (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) (m : ℕ) :
    ⨂[k]^(m + 2) V →ₗ[k] ⨂[k]^(m + 1) V :=
  ∑ r : Fin (m + 1),
    ((TensorPower.cast k V (show (r.1 + 1) + (m - r.1) = m + 1 by omega)).toLinearMap).comp
      (((TensorPower.mulEquiv (R := k) (M := V) (n := r.1 + 1) (m := m - r.1)).toLinearMap).comp
        ((TensorProduct.map
            ((TensorPower.mulEquiv (R := k) (M := V) (n := r.1) (m := 1)).toLinearMap)
            LinearMap.id).comp
          ((TensorProduct.map (TensorProduct.map (tensorPowMap k V σ r.1) b₂) LinearMap.id).comp
            ((TensorProduct.map
                ((TensorPower.mulEquiv (R := k) (M := V) (n := r.1) (m := 2)).symm.toLinearMap)
                LinearMap.id).comp
              (((TensorPower.mulEquiv (R := k) (M := V) (n := r.1 + 2) (m := m - r.1)).symm.toLinearMap).comp
                ((TensorPower.cast k V (show m + 2 = (r.1 + 2) + (m - r.1) by omega)).toLinearMap))))))

/-- The bar coderivation `D(b₂)` on `TCoalg k V n` induced by a binary multiplication `b₂`. -/
noncomputable def barDiff2 (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ)
    (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V) :
    TCoalg k V n →ₗ[k] TCoalg k V n :=
  ∑ m : Fin (n - 1),
    (incl k V n ⟨m.1, by omega⟩).comp
      ((barDiff2Step k V σ b₂ m.1).comp
        (((TensorPower.cast k V (show m.1 + 1 + 1 = m.1 + 2 by omega)).toLinearMap).comp
          (proj k V n ⟨m.1 + 1, by omega⟩)))

/-- The bar coderivation `D(bₙ)` on `TCoalg k V n` induced by an `n`-ary multiplication `bₙ`. -/
noncomputable def barDiffN (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ)
    (hn : 3 ≤ n) (bₙ : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V) :
    TCoalg k V n →ₗ[k] TCoalg k V n :=
  (incl k V n ⟨0, by omega⟩).comp
    (bₙ.comp
      (((TensorPower.cast k V (show n - 1 + 1 = n by omega)).toLinearMap).comp
        (proj k V n ⟨n - 1, by omega⟩)))

/-- The weight-`(n - 2)` coderivation on `TCoalg k V n` induced by `φ : V^{⊗ (n - 1)} → V`. -/
noncomputable def specCoderiv (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ)
    (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    TCoalg k V n →ₗ[k] TCoalg k V n :=
  (incl k V n ⟨0, by omega⟩).comp
    (φ.comp
      (((TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap).comp
        (proj k V n ⟨n - 2, by omega⟩))) +
  (incl k V n ⟨1, by omega⟩).comp
    (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
      (((TensorProduct.map φ LinearMap.id).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n - 1 + 1 = (n - 1) + 1 by omega)).toLinearMap)) +
        (TensorProduct.map LinearMap.id φ).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n - 1 + 1 = 1 + (n - 1) by omega)).toLinearMap))).comp
        (proj k V n ⟨n - 1, by omega⟩)))

/-- The special `A_∞`-isomorphism `(id, 0, ..., 0, φ)` on `TCoalg k V n`. -/
noncomputable def specBarAuto (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ)
    (hn : 3 ≤ n) (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    TCoalg k V n →ₗ[k] TCoalg k V n :=
  LinearMap.id + specCoderiv k V n hn φ

/-- The bar Hochschild differential `d_Hoch(φ) : V^{⊗ n} → V` of an `(n - 1)`-cochain `φ`. -/
noncomputable def hochDiff (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ)
    (hn : 3 ≤ n) (σ : V →ₗ[k] V) (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
    (φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V) :
    ⨂[k]^n V →ₗ[k] ⨂[k]^1 V :=
  φ.comp
    (((TensorPower.cast k V (show n - 2 + 1 = n - 1 by omega)).toLinearMap).comp
      ((barDiff2Step k V σ b₂ (n - 2)).comp
        ((TensorPower.cast k V (show n = n - 2 + 2 by omega)).toLinearMap))) -
  b₂.comp
    (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := 1)).toLinearMap).comp
      ((TensorProduct.map φ LinearMap.id).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := n - 1) (m := 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n = (n - 1) + 1 by omega)).toLinearMap)) +
       (TensorProduct.map LinearMap.id φ).comp
          (((TensorPower.mulEquiv (R := k) (M := V) (n := 1) (m := n - 1)).symm.toLinearMap).comp
            ((TensorPower.cast k V (show n = 1 + (n - 1) by omega)).toLinearMap))))

/-- Binary multiplication of the dual-numbers algebra `k[x]/(x²)` on `k × k`, as a map
`(k × k)^{⊗ 2} → (k × k)^{⊗ 1}`. -/
noncomputable def dualNumMul (k : Type) [CommRing k] :
    ⨂[k]^2 (k × k) →ₗ[k] ⨂[k]^1 (k × k) :=
  let e1 : ⨂[k]^1 (k × k) ≃ₗ[k] (k × k) := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  let mulBil : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
    LinearMap.mk₂ k (fun x y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
      (fun x₁ x₂ y => by ext <;> dsimp <;> ring)
      (fun c x y => by ext <;> dsimp <;> ring)
      (fun x y₁ y₂ => by ext <;> dsimp <;> ring)
      (fun c x y => by ext <;> dsimp <;> ring)
  e1.symm.toLinearMap.comp
    ((TensorProduct.lift mulBil).comp
      ((TensorProduct.map e1.toLinearMap e1.toLinearMap).comp
        (TensorPower.mulEquiv (R := k) (M := k × k) (n := 1) (m := 1)).symm.toLinearMap))

theorem main :
    (∀ (k V : Type) [CommRing k] [Algebra ℚ k] [AddCommGroup V] [Module k V]
        (n : ℕ) (hn : 3 ≤ n) (σ : V →ₗ[k] V)
        (b₂ : ⨂[k]^2 V →ₗ[k] ⨂[k]^1 V)
        (bₙ bₙ' : ⨂[k]^n V →ₗ[k] ⨂[k]^1 V),
      let D := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ
      let D' := barDiff2 k V n σ b₂ + barDiffN k V n hn bₙ'
      ((∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
          IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) ↔
       (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
          IsBarCoalgAuto k V n (specBarAuto k V n hn φ) ∧
          (specBarAuto k V n hn φ).comp D = D'.comp (specBarAuto k V n hn φ))) ∧
      ((∃ F : TCoalg k V n →ₗ[k] TCoalg k V n,
          IsBarCoalgAuto k V n F ∧ F.comp D = D'.comp F) ↔
       (∃ φ : ⨂[k]^(n - 1) V →ₗ[k] ⨂[k]^1 V,
          bₙ' - bₙ = hochDiff k V n hn σ b₂ φ))) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k] [CharP k 2],
      ∃ b₄' : ⨂[k]^4 (k × k) →ₗ[k] ⨂[k]^1 (k × k),
        (∃ F : TCoalg k (k × k) 4 →ₗ[k] TCoalg k (k × k) 4,
          IsBarCoalgAuto k (k × k) 4 F ∧
          F.comp (barDiff2 k (k × k) 4 LinearMap.id (dualNumMul k)) =
            (barDiff2 k (k × k) 4 LinearMap.id (dualNumMul k) +
              barDiffN k (k × k) 4 (by omega) b₄').comp F) ∧
        (∀ φ : ⨂[k]^3 (k × k) →ₗ[k] ⨂[k]^1 (k × k),
          b₄' ≠ hochDiff k (k × k) 4 (by omega) LinearMap.id (dualNumMul k) φ)) := by
  sorry

end OMA.S_mo_455578
