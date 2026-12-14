import Mathlib.LinearAlgebra.Matrix.Trace

namespace OMA.S_mo_501818

/-!
# Invertible Bimodules and Noncommutative Picard Exact Sequences (MO 501818)

Let `R` be a commutative ring and `A` an associative `R`-algebra (modelling a sheaf of
noncommutative algebras `𝒜`, such as `ℰnd(E)` locally isomorphic to `M_n(R)`). We formalize
the fundamental Fröhlich-Bass exact sequences for the noncommutative Picard group `Pic_R(A)`
and the exact Morita equivalence `Bimod_R(M_n(R)) ≃ Mod(R)` yielding `Pic_R(M_n(R)) ≅ Pic(R)`:

1. **Twisted bimodules and the exact sequence `1 → Inn(A) → Aut(A) → Pic(A)`**:
   - Two twisted `(A, A)`-bimodules `₁A_α` and `₁A_β` (`α, β : A ≃+* A`) are isomorphic as
     `(A, A)`-bimodules iff `α.symm.trans β` is inner (`∃ u : Aˣ, ∀ a, β a = u⁻¹ * α a * u`).
   - In particular, `₁A_α ≅ ₁A_id` iff `α` is inner (`ker(Aut(A) → Pic(A)) = Inn(A)`), and
     `Inn(A)` is closed under composition, inversion, and conjugation in `Aut(A)` (normal subgroup).
   - **Action on the center `Z(A)`**: Every `α : A ≃+* A` preserves `Z(A) = {z | ∀ a, z * a = a * z}`,
     and every inner automorphism acts as the identity on `Z(A)`, yielding the canonical
     homomorphism `Out(A) → Aut(Z(A))` with kernel `Out_{Z(A)}(A)`.
2. **Exact Morita equivalence for `M_n(R)` (arbitrary `n ≥ 1`, arbitrary commutative ring `R`)**:
   - The center of `M_n(R)` consists precisely of scalar matrices:
     `(∀ B : M_n(R), A * B = B * A) ↔ ∃! c : R, A = c • 1`.
   - For any `R`-central `(M_n(R), M_n(R))`-bimodule `M`, the matrix-centralizer extraction
     `moritaExtract x = (∑ k, E_{k i} • (op E_{j k} • x))_{i,j}` and reconstruction
     `moritaBuild Y = ∑ i, ∑ j, E_{i j} • Y i j` give mutually inverse `(M_n(R), M_n(R))`-bimodule
     equivalences between `M` and `M_n(M^{M_n(R)})`, proving `Bimod_R(M_n(R)) ≃ Mod(R)` and
     explaining why `Pic(ℰnd(E)) ≅ Pic(X) ≅ H¹(X, 𝒪_Xˣ)`.
-/

/-- Existence of an `(A, A)`-bimodule isomorphism between the twisted bimodules `₁A_α` and `₁A_β`. -/
def twistedBimoduleIso {A : Type*} [Ring A] (α β : A ≃+* A) : Prop :=
  ∃ f : A ≃+ A, (∀ a x : A, f (a * x) = a * f x) ∧ (∀ x b : A, f (x * α b) = f x * β b)

/-- Predicate expressing that a ring automorphism `γ : A ≃+* A` is inner (`a ↦ u⁻¹ * a * u`). -/
def isInnerAut {A : Type*} [Ring A] (γ : A ≃+* A) : Prop :=
  ∃ u : Aˣ, ∀ a : A, γ a = (u⁻¹ : Aˣ) * a * u

/-- Morita extraction map `M → M_n(M)` sending `x` to `(∑ k, E_{k i} • (op E_{j k} • x))_{i,j}`,
landing in the matrix-centralizer `M^{M_n(R)}`. -/
def moritaExtract {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}
    [Module (Matrix (Fin n) (Fin n) R) M] [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]
    (x : M) : Matrix (Fin n) (Fin n) M :=
  fun i j => ∑ k : Fin n,
    Matrix.single k i (1 : R) • (MulOpposite.op (Matrix.single j k (1 : R)) • x)

/-- Morita reconstruction map `M_n(M) → M` sending `Y` to `∑ i, ∑ j, E_{i j} • Y i j`. -/
def moritaBuild {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}
    [Module (Matrix (Fin n) (Fin n) R) M]
    (Y : Matrix (Fin n) (Fin n) M) : M :=
  ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (1 : R) • Y i j

theorem main :
    (∀ {A : Type*} [Ring A],
      (∀ α β : A ≃+* A,
        twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β)) ∧
      (∀ α : A ≃+* A,
        twistedBimoduleIso (RingEquiv.refl A) α ↔ isInnerAut α) ∧
      (isInnerAut (RingEquiv.refl A) ∧
       (∀ α β : A ≃+* A, isInnerAut α → isInnerAut β → isInnerAut (α.trans β)) ∧
       (∀ α : A ≃+* A, isInnerAut α → isInnerAut α.symm) ∧
       (∀ α γ : A ≃+* A, isInnerAut γ → isInnerAut ((α.symm.trans γ).trans α))) ∧
      (∀ (α : A ≃+* A) (z : A),
        (∀ a : A, z * a = a * z) → ∀ a : A, α z * a = a * α z) ∧
      (∀ (γ : A ≃+* A), isInnerAut γ →
        ∀ z : A, (∀ a : A, z * a = a * z) → γ z = z)) ∧
    (∀ {R : Type*} [CommRing R] (n : ℕ), 1 ≤ n →
      ∀ A : Matrix (Fin n) (Fin n) R,
        (∀ B : Matrix (Fin n) (Fin n) R, A * B = B * A) ↔
          ∃! c : R, A = c • (1 : Matrix (Fin n) (Fin n) R)) ∧
    (∀ {R M : Type*} [CommRing R] [AddCommGroup M] (n : ℕ)
      [Module (Matrix (Fin n) (Fin n) R) M]
      [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]
      [SMulCommClass (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M],
      (∀ (c : R) (m : M),
        (c • (1 : Matrix (Fin n) (Fin n) R)) • m =
          MulOpposite.op (c • (1 : Matrix (Fin n) (Fin n) R)) • m) →
      (∀ (x : M) (i j : Fin n) (A : Matrix (Fin n) (Fin n) R),
        A • moritaExtract (R := R) x i j =
          MulOpposite.op A • moritaExtract (R := R) x i j) ∧
      (∀ x : M, moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x) ∧
      (∀ Y : Matrix (Fin n) (Fin n) M,
        (∀ (i j : Fin n) (A : Matrix (Fin n) (Fin n) R),
          A • Y i j = MulOpposite.op A • Y i j) →
        moritaExtract (R := R) (moritaBuild (R := R) Y) = Y ∧
        (∀ A : Matrix (Fin n) (Fin n) R,
          A • moritaBuild (R := R) Y =
            moritaBuild (R := R) (fun i j =>
              ∑ k : Fin n, (A i k • (1 : Matrix (Fin n) (Fin n) R)) • Y k j)) ∧
        (∀ A : Matrix (Fin n) (Fin n) R,
          MulOpposite.op A • moritaBuild (R := R) Y =
            moritaBuild (R := R) (fun i j =>
              ∑ k : Fin n, (A k j • (1 : Matrix (Fin n) (Fin n) R)) • Y i k)))) := by
  sorry

end OMA.S_mo_501818
