import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace OMA.S_mo_485444

/-!
# Species of the Trivial Source Ring Evaluated on Non-Trivial-Source Modules (MO 485444)

Let `A(G) = a_k(G) ⊗ K` be the Green ring (representation ring) of finite-dimensional
`kG`-modules over a field `k` of characteristic `p ∣ |G|`, extended to an algebraically closed
field `K` of characteristic zero (such as `ℂ`), and let `A(G, Triv) ⊆ A(G)` be the trivial source
subalgebra. A species of `A(G)` is a `K`-algebra homomorphism `t : A(G) →ₐ[K] K`.

We establish both the positive general evaluation formulae and the sharp non-uniqueness
obstruction on Auslander-Reiten sequences for arbitrary order `p ≥ 3`:
1. General Green ring evaluation formulae: for any commutative `K`-algebra `A` and species
   `t : A →ₐ[K] K`, (a) any Brauer (short-exact-additive) species vanishing on an Auslander-Reiten
   element `α(T) = T + τT - E` satisfies `t E = t T + t τT`; (b) any non-Brauer species vanishing
   on a projective ideal `P` satisfies the iterated Heller syzygy formula
   `t (Ω^[n] M) = t Ωk ^ n * t M` for all `n : ℕ` (with `t Ωk ^ d = 1` and `t (Ω^[d] M) = t M`
   whenever `Ωk ^ d - 1 ∈ P`).
2. Exact Green-Srinivasan structure of `A(C_p) ≅ K[X] / ⟨(X - 2) · U_{p-1}(X)⟩` for every
   `p ≥ 2`, where `J_r = U_{r-1}(J_2)` (`1 ≤ r ≤ p`), `J_2 · J_r = J_{r-1} + J_{r+1}` for
   `2 ≤ r ≤ p - 1`, and `J_r · J_p = r • J_p` for `1 ≤ r ≤ p`.
3. Complete species classification on `A(C_p)` for every `p ≥ 2`: every species `t` evaluates
   `t(J_r) = U_{r-1}(t(J_2))`, splitting into the unique Brauer extension (`t(J_2) = 2`,
   `t(J_r) = r`, `t(2 J_1 - J_2) = 0`) and the non-Brauer extensions (`U_{p-1}(t(J_2)) = 0`,
   `t(J_p) = 0`, `t(2 J_1 - J_2) ≠ 0`), which biject with roots of `U_{p-1}`.
4. Sharp obstruction for every `p ≥ 3`: the unique non-Brauer trivial-source species on
   `A(C_p, Triv)` (`J_1 ↦ 1`, `J_p ↦ 0`) has a `Finset` of exactly `p - 1` pairwise distinct
   extensions to `A(C_p)`, yielding distinct species `t₁, t₂` agreeing identically on
   `A(C_p, Triv)` that take distinct values `t₁(J_2) ≠ t₂(J_2)` on the middle term `J_2` of the
   Auslander-Reiten sequence `0 → J_1 → J_2 → J_1 → 0` terminating in the trivial module `J_1`.
-/

/-- Normalized Chebyshev polynomials of the second kind `U_n(X)` satisfying
`U_0 = 1`, `U_1 = X`, and `U_{n+2} = X · U_{n+1} - U_n`. -/
noncomputable def chebyshevU (K : Type*) [CommRing K] : ℕ → Polynomial K
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebyshevU K (n + 1) - chebyshevU K n

/-- The defining ideal `⟨(X - 2) · U_{p-1}(X)⟩` of the complexified Green ring `A(C_p)`. -/
noncomputable def cyclicGreenIdeal (K : Type*) [CommRing K] (p : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(Polynomial.X - 2) * chebyshevU K (p - 1)}

/-- The complexified Green ring `A(C_p) = K[X] / ⟨(X - 2) · U_{p-1}(X)⟩` of a cyclic group
of order `p` in characteristic `p`. -/
abbrev cyclicGreenRing (K : Type*) [CommRing K] (p : ℕ) : Type _ :=
  Polynomial K ⧸ cyclicGreenIdeal K p

/-- The class `[J_r] ∈ A(C_p)` of the `r`-dimensional indecomposable `kC_p`-module (`1 ≤ r ≤ p`),
realized as `U_{r-1}(J_2)`. -/
noncomputable def cyclicIndec (K : Type*) [CommRing K] (p r : ℕ) : cyclicGreenRing K p :=
  Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) (chebyshevU K (r - 1))

/-- The trivial source subalgebra `A(C_p, Triv) ⊆ A(C_p)`, generated over `K` by the
indecomposable trivial source modules `J_1 = 1` and `J_p`. -/
noncomputable def cyclicTrivSubalg (K : Type*) [CommRing K] (p : ℕ) :
    Subalgebra K (cyclicGreenRing K p) :=
  Algebra.adjoin K {cyclicIndec K p p}

theorem main :
    ∀ {K : Type*} [Field K] [CharZero K] [IsAlgClosed K],
    (∀ {A : Type*} [CommRing A] [Algebra K A] (t : A →ₐ[K] K),
      (∀ T τT E : A, t (T + τT - E) = 0 → t E = t T + t τT) ∧
      (∀ (P : Ideal A), (∀ x ∈ P, t x = 0) →
        ∀ (Ω : A → A) (Ωk : A) (d : ℕ),
          (∀ M : A, Ω M - Ωk * M ∈ P) →
          Ωk ^ d - 1 ∈ P →
          t Ωk ^ d = 1 ∧
          (∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M) ∧
          (∀ M : A, t (Ω^[d] M) = t M))) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ r : ℕ, 2 ≤ r → r ≤ p - 1 →
        cyclicIndec K p 2 * cyclicIndec K p r =
          cyclicIndec K p (r - 1) + cyclicIndec K p (r + 1)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ p →
        cyclicIndec K p r * cyclicIndec K p p = (r : K) • cyclicIndec K p p)) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ t : cyclicGreenRing K p →ₐ[K] K,
        (∀ r : ℕ, 1 ≤ r →
          t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2))) ∧
        ((t (cyclicIndec K p 2) = 2 ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ p → t (cyclicIndec K p r) = (r : K)) ∧
          t (cyclicIndec K p 1 + cyclicIndec K p 1 - cyclicIndec K p 2) = 0) ∨
         ((chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 ∧
          t (cyclicIndec K p p) = 0 ∧
          t (cyclicIndec K p 1 + cyclicIndec K p 1 - cyclicIndec K p 2) ≠ 0))) ∧
      (∀ lam : K, (chebyshevU K (p - 1)).eval lam = 0 →
        ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam)) ∧
    (∀ p : ℕ, 3 ≤ p →
      (∃ S : Finset K, S.card = p - 1 ∧
        ∀ lam : K, lam ∈ S ↔ (chebyshevU K (p - 1)).eval lam = 0) ∧
      (∃ t₁ t₂ : cyclicGreenRing K p →ₐ[K] K,
        (∀ x ∈ cyclicTrivSubalg K p, t₁ x = t₂ x) ∧
        t₁ (cyclicIndec K p p) = 0 ∧
        t₁ (cyclicIndec K p 2) ≠ t₂ (cyclicIndec K p 2))) := by
  sorry

end OMA.S_mo_485444
