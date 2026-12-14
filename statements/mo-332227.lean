import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MvPolynomial.Eval

namespace OMA.S_mo_332227

/-- Embed a finitely supported vector `v : J d →₀ K` as a degree-`d` linear form
in the graded polynomial algebra `MvPolynomial (Σ d, J d) K`. -/
noncomputable def linearForm {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (v : J d →₀ K) : MvPolynomial (Σ d : ℕ, J d) K :=
  v.sum fun j c => MvPolynomial.C c * MvPolynomial.X ⟨d, j⟩

/-- Functorial `K`-algebra map on free commutative graded algebras induced by a
degree-preserving linear map `f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)`. -/
noncomputable def symMap {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) :
    MvPolynomial (Σ d : ℕ, I d) K →ₐ[K] MvPolynomial (Σ d : ℕ, J d) K :=
  MvPolynomial.aeval (fun x : Σ d : ℕ, I d => linearForm x.1 (f x.1 (Finsupp.single x.2 1)))

/-- Weighted homogeneity of total degree `n` in `MvPolynomial (Σ d, I d) K`,
where each variable `X ⟨d, i⟩` has weight `d`. -/
def IsWeightedHomog {K : Type} [CommSemiring K] {I : ℕ → Type} (n : ℕ)
    (p : MvPolynomial (Σ d : ℕ, I d) K) : Prop :=
  ∀ m ∈ p.support, (m.sum fun v e => e * v.1) = n

/-- The degree-`n` homogeneous component of `MvPolynomial (Σ d, I d) K` as a `K`-submodule. -/
def weightedHomogSubmodule (K : Type) [CommRing K] (I : ℕ → Type) (n : ℕ) :
    Submodule K (MvPolynomial (Σ d : ℕ, I d) K) where
  carrier := { p | IsWeightedHomog n p }
  zero_mem' := fun m hm => by simp at hm
  add_mem' := fun {p q} hp hq m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hm
    by_cases hpm : MvPolynomial.coeff m p = 0
    · rw [hpm, zero_add] at hm
      exact hq m (MvPolynomial.mem_support_iff.mpr hm)
    · exact hp m (MvPolynomial.mem_support_iff.mpr hpm)
  smul_mem' := fun c {p} hp m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hm
    have hpm : MvPolynomial.coeff m p ≠ 0 := fun h => hm (by simp [h])
    exact hp m (MvPolynomial.mem_support_iff.mpr hpm)

/-- Graded generator index set for `H_*(BO; ℚ) ≅ ℚ[p_1, p_2, ...]`:
one Pontryagin generator in each positive degree divisible by `4`. -/
def BOIndex (d : ℕ) : Type :=
  if 0 < d ∧ d % 4 = 0 then PUnit else PEmpty

/--
MathOverflow 332227 (Injectivity on rational homotopy implies surjectivity on rational
cohomology for `BO → BTOP`, without assuming `H^*(BTOP; ℚ)` is finitely generated):

1. Over any field `K`, every injective linear map `T : A →ₗ[K] B` between arbitrary
   (possibly infinite-dimensional) vector spaces admits a linear retraction and hence
   induces a surjective dual map `(B →ₗ[K] K) → (A →ₗ[K] K)`.
2. For any graded generator families `I, J : ℕ → Type` (with no finite-type assumption)
   and any degreewise-injective linear map `f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)`:
   - the induced free commutative algebra map `symMap f` admits a `K`-algebra retraction
     and is therefore injective;
   - `symMap f` preserves weighted degree `n` and restricts in every degree `n` to an
     injective linear map `Φ_n : H_n(Sym I) →ₗ[K] H_n(Sym J)`;
   - dualizing `Φ_n` yields a surjective cohomology map
     `(H_n(Sym J) →ₗ[K] K) → (H_n(Sym I) →ₗ[K] K)` in every degree `n`.
3. Specializing to `BOIndex` (`ℚ[p_1, p_2, ...]`) and any graded generator family `J`
   for `BTOP` yields degreewise injectivity on rational homology and surjectivity on
   rational cohomology without finite-generation hypotheses on `BTOP`.
-/
theorem main :
    (∀ {K A B : Type} [Field K] [AddCommGroup A] [Module K A]
        [AddCommGroup B] [Module K B] (T : A →ₗ[K] B),
      Function.Injective T →
      (∃ R : B →ₗ[K] A, R.comp T = LinearMap.id) ∧
      Function.Surjective (fun α : B →ₗ[K] K => α.comp T)) ∧
    (∀ {K : Type} [Field K] {I J : ℕ → Type}
        (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)),
      (∀ d : ℕ, Function.Injective (f d)) →
      (∃ Ψ : MvPolynomial (Σ d : ℕ, J d) K →ₐ[K] MvPolynomial (Σ d : ℕ, I d) K,
        Ψ.comp (symMap f) = AlgHom.id K _) ∧
      Function.Injective (symMap f) ∧
      (∀ n : ℕ, ∃ Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n,
        (∀ p : weightedHomogSubmodule K I n, (Φ p).1 = symMap f p.1) ∧
        Function.Injective Φ ∧
        Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ))) ∧
    (∀ {K : Type} [Field K] {J : ℕ → Type}
        (f : ∀ d : ℕ, (BOIndex d →₀ K) →ₗ[K] (J d →₀ K)),
      (∀ d : ℕ, Function.Injective (f d)) →
      ∀ n : ℕ, ∃ Φ : weightedHomogSubmodule K BOIndex n →ₗ[K] weightedHomogSubmodule K J n,
        (∀ p : weightedHomogSubmodule K BOIndex n, (Φ p).1 = symMap f p.1) ∧
        Function.Injective Φ ∧
        Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ)) := by
  sorry

end OMA.S_mo_332227
