import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Periodic Group Cohomology with Finite `silp` Yields a Finite-Projective-Dimension `Q`-Extension (MO 295004)

For a group `G`, let `ℤ[G] = MonoidAlgebra ℤ G` be its integral group ring and `TrivialZ G` be `ℤ`
equipped with the trivial `G`-action (via the augmentation map).

Suppose `ℤ` admits a projective resolution `res` over `ℤ[G]` that is `q`-periodic after `k` steps
(`q ≥ 1`), and that cohomology with projective coefficients vanishes above degree `s` (as holds
whenever `silp ℤ[G] ≤ s`, in particular whenever `spli ℤ[G] < ∞`). Then for every positive
multiple `Q = m * q` with `Q ≥ s` (in particular `Q = q` when `q ≥ s`, and `Q = (s + 1) * q`
unconditionally):

1. There exists a `Q`-extension of `ℤ[G]`-modules
   `0 → ℤ → X → P'_{Q-2} → ⋯ → P'_0 → ℤ → 0`
   where each `P'_i` is a projective `ℤ[G]`-module and `X` has finite projective dimension over
   `ℤ[G]`.
2. There exists a chain map `f : res[Q] → res` that is bijective in all degrees `i ≥ k` (so its
   `Q`-cocycle `res.ε ∘ f 0` induces the periodicity isomorphisms in cohomology above degree `k`).
-/

namespace OMA.S_mo_295004

universe u

/-- The trivial `ℤ[G]`-module `ℤ` lifted to universe `u`, where `MonoidAlgebra ℤ G` acts through
the augmentation homomorphism `∑ c_g · g ↦ ∑ c_g`. -/
def TrivialZ (_G : Type u) : Type u :=
  ULift.{u} ℤ

instance (G : Type u) : AddCommGroup (TrivialZ G) :=
  inferInstanceAs (AddCommGroup (ULift.{u} ℤ))

/-- Augmentation ring homomorphism `ℤ[G] →+* ℤ`. -/
noncomputable def augmentation (G : Type u) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

noncomputable instance (G : Type u) [Group G] : Module (MonoidAlgebra ℤ G) (TrivialZ G) :=
  Module.compHom (ULift.{u} ℤ) (augmentation G)

/-- A projective resolution `⋯ → P 2 → P 1 → P 0 → M → 0` of an `R`-module `M`. -/
structure ProjResolution (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    Type (u + 1) where
  P : ℕ → Type u
  [addP : ∀ i, AddCommGroup (P i)]
  [modP : ∀ i, Module R (P i)]
  [projP : ∀ i, Module.Projective R (P i)]
  ε : P 0 →ₗ[R] M
  d : (i : ℕ) → P (i + 1) →ₗ[R] P i
  surj_ε : Function.Surjective ε
  exact_zero : LinearMap.ker ε = LinearMap.range (d 0)
  exact_succ : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i + 1))

instance {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (res : ProjResolution R M) (i : ℕ) : AddCommGroup (res.P i) := res.addP i

instance {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (res : ProjResolution R M) (i : ℕ) : Module R (res.P i) := res.modP i

instance {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (res : ProjResolution R M) (i : ℕ) : Module.Projective R (res.P i) := res.projP i

/-- An `R`-module `X` has finite projective dimension if it admits a projective resolution that
vanishes (`Subsingleton`) above some finite degree `L`. -/
def HasFiniteProjDim (R : Type u) [Ring R] (X : Type u) [AddCommGroup X] [Module R X] : Prop :=
  ∃ (L : ℕ) (res : ProjResolution R X), ∀ i > L, Subsingleton (res.P i)

/-- Vanishing of the `(j + 1)`-st cohomology group `H^{j+1}(res, A) = 0`: every `(j + 1)`-cocycle
`c : P (j + 1) →ₗ[R] A` (`c ∘ d (j + 1) = 0`) is a coboundary `b ∘ d j`. -/
def CohomologyVanishesAt {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (res : ProjResolution R M) (j : ℕ) (A : Type u) [AddCommGroup A] [Module R A] : Prop :=
  ∀ c : res.P (j + 1) →ₗ[R] A,
    c.comp (res.d (j + 1)) = 0 → ∃ b : res.P j →ₗ[R] A, c = b.comp (res.d j)

/-- A projective resolution `res` is `q`-periodic after `k` steps if there is a family of
`R`-linear isomorphisms `P (q + i) ≃ₗ[R] P i` for `i ≥ k` commuting with the differentials. -/
def IsPeriodicResolution {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (res : ProjResolution R M) (q k : ℕ) : Prop :=
  ∃ f : ∀ i, k ≤ i → res.P (q + i) ≃ₗ[R] res.P i,
    ∀ (i : ℕ) (hi : k ≤ i),
      (f i hi).toLinearMap.comp (res.d (q + i)) =
        (res.d i).comp (f (i + 1) (Nat.le_succ_of_le hi)).toLinearMap

/-- A `Q`-extension (`Q ≥ 1`) of `M` by `M` of the form
`0 → M → X → P'_{Q-2} → ⋯ → P'_0 → M → 0`
where `E 0 ≃ M`, `E 1 = X` has finite projective dimension, `E 2, …, E Q` are projective, and
`E (Q + 1) ≃ M`. -/
structure QExtension (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]
    (Q : ℕ) : Type (u + 1) where
  E : Fin (Q + 2) → Type u
  [addE : ∀ i, AddCommGroup (E i)]
  [modE : ∀ i, Module R (E i)]
  leftEquiv : E ⟨0, Nat.zero_lt_succ _⟩ ≃ₗ[R] M
  rightEquiv : E ⟨Q + 1, Nat.lt_succ_self _⟩ ≃ₗ[R] M
  projMid : ∀ i : Fin (Q + 2), 2 ≤ i.val → i.val ≤ Q → Module.Projective R (E i)
  finProjDim : HasFiniteProjDim R (E ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ Q)⟩)
  d : (i : Fin (Q + 1)) → E i.castSucc →ₗ[R] E i.succ
  inj_first : Function.Injective (d ⟨0, Nat.zero_lt_succ Q⟩)
  surj_last : Function.Surjective (d ⟨Q, Nat.lt_succ_self Q⟩)
  exact_mid : ∀ i : Fin Q, LinearMap.ker (d i.succ) = LinearMap.range (d i.castSucc)

instance {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M] {Q : ℕ}
    (ext : QExtension R M Q) (i : Fin (Q + 2)) : AddCommGroup (ext.E i) := ext.addE i

instance {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M] {Q : ℕ}
    (ext : QExtension R M Q) (i : Fin (Q + 2)) : Module R (ext.E i) := ext.modE i

/-- **Main Theorem (MO 295004)**: Let `G` be a group, `res` a projective resolution of the trivial
`ℤ[G]`-module `ℤ` that is `q`-periodic after `k` steps (`1 ≤ q`), and suppose cohomology with
projective coefficients vanishes above degree `s` (as holds when `silp ℤ[G] ≤ s`, in particular
when `spli ℤ[G] < ∞`). Then for every positive multiple `Q = m * q` with `s ≤ Q` (in particular
for `Q = q` when `s ≤ q`, and for `Q = (s + 1) * q` unconditionally):
1. There exists a `Q`-extension `0 → ℤ → X → P'_{Q-2} → ⋯ → P'_0 → ℤ → 0` with each `P'_i`
   projective and `X` of finite projective dimension over `ℤ[G]`.
2. There exists a degree-`Q` chain map `f : res[Q] → res` that is bijective in all degrees
   `i ≥ k`. -/
theorem main :
    ∀ (G : Type u) [Group G] (q k s : ℕ), 1 ≤ q →
      ∀ (res : ProjResolution (MonoidAlgebra ℤ G) (TrivialZ G)),
        IsPeriodicResolution res q k →
        (∀ (P : Type u) [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
            [Module.Projective (MonoidAlgebra ℤ G) P] (j : ℕ),
          s ≤ j → CohomologyVanishesAt res j P) →
        ∀ (m : ℕ), 1 ≤ m → s ≤ m * q →
          Nonempty (QExtension (MonoidAlgebra ℤ G) (TrivialZ G) (m * q)) ∧
          ∃ f : (i : ℕ) → res.P (m * q + i) →ₗ[MonoidAlgebra ℤ G] res.P i,
            (∀ i, (f i).comp (res.d (m * q + i)) = (res.d i).comp (f (i + 1))) ∧
            (∀ i, k ≤ i → Function.Bijective (f i)) := by
  sorry

end OMA.S_mo_295004
