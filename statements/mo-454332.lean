import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Evaluation Maps on Symmetric Powers Defined by Points in `Sym^p(V)`

MathOverflow 454332: *Map `Sym^{mp}(V*) → K^q` defined by `q` points in `Sym^p(V)`*.

Let `K` be a field and `V = K^n`.
1. **Classical case (`p = 1`)**: For any `q` nonzero, pairwise non-collinear points
   `x_1, ..., x_q ∈ K^n` and every `m ≥ q - 1`, the homogeneous evaluation map
   `Sym^m(V*) → K^q`, `f ↦ (f(x_1), ..., f(x_q))`, is surjective.
2. **General case (`p ≥ 1`, `char K = 0`)**: For any `q` nonzero, pairwise non-collinear
   homogeneous polynomials `P_1, ..., P_q ∈ Sym^p(V)` of degree `p ≥ 1`, there exists `M` such
   that for all `m ≥ M`:
   - the `m`-th powers `P_1^m, ..., P_q^m` are linearly independent in `Sym^{pm}(V)`, and
   - the dual evaluation map `Φ_m : Sym^{pm}(V*) → K^q`, `L ↦ (L(P_1^m), ..., L(P_q^m))`,
     is surjective.
-/

namespace OMA.S_mo_454332

/-- A family of vectors (or polynomials) over `K` is nonzero and pairwise non-collinear. -/
def PairwiseNonCollinear (K : Type 0) [Field K] {W : Type 0} [AddCommGroup W] [Module K W]
    {q : ℕ} (v : Fin q → W) : Prop :=
  (∀ i : Fin q, v i ≠ 0) ∧ ∀ i j : Fin q, i ≠ j → ∀ c : K, v i ≠ c • v j

/-- Evaluation of homogeneous polynomials of degree `m` on `q` points `x_1, ..., x_q ∈ K^n`. -/
noncomputable def evalPoints {K : Type 0} [Field K] {n q : ℕ} (x : Fin q → Fin n → K) (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin n) K m →ₗ[K] (Fin q → K) where
  toFun f i := MvPolynomial.eval (x i) f.1
  map_add' f g := funext fun i => by
    change MvPolynomial.eval (x i) (f.1 + g.1) =
      MvPolynomial.eval (x i) f.1 + MvPolynomial.eval (x i) g.1
    exact map_add (MvPolynomial.eval (x i)) f.1 g.1
  map_smul' c f := funext fun i => by
    change MvPolynomial.eval (x i) (c • f.1) = c * MvPolynomial.eval (x i) f.1
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- The linear map `Φ_m : Sym^{pm}(V*) → K^q` dual to `e_i ↦ P_i^m ∈ Sym^{pm}(V)`. -/
noncomputable def evalPowers {K : Type 0} [Field K] {n q p : ℕ}
    (P : Fin q → MvPolynomial (Fin n) K) (hP : ∀ i, (P i).IsHomogeneous p) (m : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Fin n) K (p * m) →ₗ[K] K) →ₗ[K] (Fin q → K) where
  toFun L i := L ⟨(P i) ^ m, (hP i).pow m⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Main theorem for MO 454332 (*Map `Sym^{mp}(V*) → K^q` defined by `q` points in `Sym^p(V)`*):
1. For any field `K`, `q` nonzero pairwise non-collinear points `x_1, ..., x_q ∈ K^n`, and
   every `m ≥ q - 1`, `evalPoints x m : Sym^m(V*) → K^q` is surjective.
2. For any field `K` of characteristic `0`, any `p ≥ 1`, and `q` nonzero pairwise non-collinear
   homogeneous polynomials `P_1, ..., P_q` of degree `p` in `n` variables, there exists `M : ℕ`
   such that for all `m ≥ M`, the powers `P_1^m, ..., P_q^m` are linearly independent over `K`.
3. Under the same hypotheses, there exists `M : ℕ` such that for all `m ≥ M`, the evaluation
   map `evalPowers P hP m : Sym^{pm}(V*) → K^q` is surjective. -/
theorem main :
    (∀ (K : Type 0) [Field K] (n q m : ℕ) (x : Fin q → Fin n → K),
      PairwiseNonCollinear K x → q - 1 ≤ m →
      Function.Surjective (evalPoints x m)) ∧
    (∀ (K : Type 0) [Field K] [CharZero K] (n q p : ℕ)
      (P : Fin q → MvPolynomial (Fin n) K),
      1 ≤ p → (∀ i, (P i).IsHomogeneous p) → PairwiseNonCollinear K P →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → LinearIndependent K (fun i : Fin q => (P i) ^ m)) ∧
    (∀ (K : Type 0) [Field K] [CharZero K] (n q p : ℕ)
      (P : Fin q → MvPolynomial (Fin n) K) (hP : ∀ i, (P i).IsHomogeneous p),
      1 ≤ p → PairwiseNonCollinear K P →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Function.Surjective (evalPowers P hP m)) := by
  sorry

end OMA.S_mo_454332
