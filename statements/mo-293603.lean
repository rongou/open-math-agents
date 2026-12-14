import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_293603

/-!
# Hochschild Cohomology of an Algebra and of Non-Negative Chain Complexes of Modules (MO-293603)

For an associative unital `k`-algebra `A`, we formalize the relationship between the Hochschild
cohomology of `A` and the natural endotransformations of the identity functor on `A-Mod` and on
the category `Ch_{≥ 0}(A-Mod)` of non-negative chain complexes of left `A`-modules:

1. **Hochschild cochain complex `(C^•(A, A), δ^•)`**: explicit Hochschild differential
   `hochschildDiff n : ((Fin n → A) → A) → ((Fin (n + 1) → A) → A)` satisfying
   `δ^{n+1} ∘ δ^n = 0` for every `n : ℕ`.
2. **Low-degree cohomology identifications**:
   - `HH^0(A) = ker(δ^0)` coincides exactly with the center `Z(A) = { z : A | ∀ a, a * z = z * a }`.
   - `HH^1(A)` is `ker(δ^1) / im(δ^0)`, where `ker(δ^1)` consists precisely of derivations
     `f (a * b) = a * f b + f a * b` and `im(δ^0)` consists precisely of inner derivations
     `a ↦ a * z - z * a`.
3. **Module-category identification `HH^0(A) ≃ Nat(id_{A-Mod}, id_{A-Mod})`**:
   every natural `A`-linear endomorphism `η` of `id_{A-Mod}` is given by left multiplication
   `m ↦ z • m` for a unique central element `z ∈ Z(A)`.
4. **Chain-complex category identification `HH^0(A) ≃ Nat(id_{Ch_{≥0}(A-Mod)}, id_{Ch_{≥0}(A-Mod)})`**:
   every natural endomorphism `Θ` of the identity functor on `Ch_{≥0}(A-Mod)` is given in every
   degree `n : ℕ` on every complex `X` by left multiplication `x ↦ z • x` for a unique central
   element `z ∈ Z(A)` (proved via the sphere-disk complexes `S^n(A) ↪ D^n(A) ↠ S^{n+1}(A)`).
5. **Non-commutative Morita witness (`A = M_2(k)`)**:
   the center `HH^0(M_2(k))` consists precisely of scalar matrices `c • 1`, so every natural
   endomorphism of `id_{Ch_{≥0}(M_2(k)-Mod)}` is scalar multiplication by a unique `c : k`.
-/

/-- Product of two adjacent entries `i` and `i + 1` in a tuple `a : Fin (n + 1) → A`,
producing a tuple in `Fin n → A`. -/
def faceMul {A : Type*} [Mul A] {n : Nat} (i : Fin n) (a : Fin (n + 1) → A) : Fin n → A :=
  fun j =>
    if hlt : j.1 < i.1 then a ⟨j.1, by omega⟩
    else if heq : j.1 = i.1 then a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩
    else a ⟨j.1 + 1, by omega⟩

/-- The Hochschild coboundary `δ^n : ((Fin n → A) → A) → ((Fin (n + 1) → A) → A)`. -/
def hochschildDiff {A : Type*} [Ring A] (n : Nat) (f : (Fin n → A) → A) :
    (Fin (n + 1) → A) → A :=
  fun a =>
    a 0 * f (fun j => a j.succ) +
    (∑ i : Fin n, ((-1 : Int) ^ (i.1 + 1)) • f (faceMul i a)) +
    ((-1 : Int) ^ (n + 1)) • (f (fun j => a j.castSucc) * a (Fin.last n))

/-- A natural `A`-linear endomorphism of the identity functor on `A-Mod`. -/
structure NatEndIdMod (A : Type) [Ring A] where
  app : ∀ (M : Type) [AddCommGroup M] [Module A M], M →ₗ[A] M
  natural : ∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (g : M →ₗ[A] N) (m : M), app N (g m) = g (app M m)

/-- A non-negative chain complex in `A-Mod`. -/
structure NonnegChainComplex (A : Type) [Ring A] where
  obj : Nat → Type
  addCommGroup : ∀ n, AddCommGroup (obj n)
  module : ∀ n, @Module A (obj n) _ (addCommGroup n).toAddCommMonoid
  d : ∀ n, @LinearMap A A _ _ (RingHom.id A) (obj (n + 1)) (obj n)
    (addCommGroup (n + 1)).toAddCommMonoid (addCommGroup n).toAddCommMonoid
    (module (n + 1)) (module n)
  d_comp_d : ∀ n (x : obj (n + 2)), d n (d (n + 1) x) = (addCommGroup n).zero

instance {A : Type} [Ring A] (X : NonnegChainComplex A) (n : Nat) :
    AddCommGroup (X.obj n) := X.addCommGroup n

instance {A : Type} [Ring A] (X : NonnegChainComplex A) (n : Nat) :
    Module A (X.obj n) := X.module n

/-- A morphism of non-negative chain complexes in `A-Mod`. -/
structure ChainMap {A : Type} [Ring A] (X Y : NonnegChainComplex A) where
  f : ∀ n, X.obj n →ₗ[A] Y.obj n
  comm : ∀ n (x : X.obj (n + 1)), f n (X.d n x) = Y.d n (f (n + 1) x)

/-- A natural endomorphism of the identity functor on `Ch_{≥ 0}(A-Mod)`. -/
structure NatEndIdCh (A : Type) [Ring A] where
  app : ∀ (X : NonnegChainComplex A), ChainMap X X
  natural : ∀ (X Y : NonnegChainComplex A) (φ : ChainMap X Y) (n : Nat) (x : X.obj n),
    (app Y).f n (φ.f n x) = φ.f n ((app X).f n x)

theorem main :
    -- (1) Hochschild cochain complex identity `δ^{n+1} ∘ δ^n = 0` for all `n`
    (∀ (A : Type) [Ring A] (n : Nat) (f : (Fin n → A) → A),
        hochschildDiff (n + 1) (hochschildDiff n f) = 0) ∧
    -- (2) Low-degree identifications: `ker(δ^0) = Z(A)` and `HH^1(A) = Der(A) / InnDer(A)`
    (∀ (A : Type) [Ring A] (f : (Fin 0 → A) → A),
        hochschildDiff 0 f = 0 ↔ ∀ a : A, a * f Fin.elim0 = f Fin.elim0 * a) ∧
    (∀ (A : Type) [Ring A] (f : (Fin 1 → A) → A),
        (hochschildDiff 1 f = 0 ↔
          ∀ a b : A, f (fun _ => a * b) = a * f (fun _ => b) + f (fun _ => a) * b) ∧
        ((∃ g : (Fin 0 → A) → A, hochschildDiff 0 g = f) ↔
          ∃ z : A, ∀ a : A, f (fun _ => a) = a * z - z * a)) ∧
    -- (3) Exact identification `Z(A) ≃ NatEndIdMod A`
    (∀ (A : Type) [Ring A] (η : NatEndIdMod A),
        ∃! z : A, (∀ a : A, a * z = z * a) ∧
          ∀ (M : Type) [AddCommGroup M] [Module A M] (m : M), η.app M m = z • m) ∧
    -- (4) Exact identification `Z(A) ≃ NatEndIdCh A` (on `Ch_{≥ 0}(A-Mod)`)
    (∀ (A : Type) [Ring A] (Θ : NatEndIdCh A),
        ∃! z : A, (∀ a : A, a * z = z * a) ∧
          ∀ (X : NonnegChainComplex A) (n : Nat) (x : X.obj n), (Θ.app X).f n x = z • x) ∧
    -- (5) Non-commutative Morita witness: `HH^0(M_2(k)) ≃ k` and `NatEndIdCh (M_2(k)) ≃ k`
    (∀ (k : Type) [CommRing k] (Θ : NatEndIdCh (Matrix (Fin 2) (Fin 2) k)),
        ∃! c : k,
          ∀ (X : NonnegChainComplex (Matrix (Fin 2) (Fin 2) k)) (n : Nat) (x : X.obj n),
            (Θ.app X).f n x = (c • (1 : Matrix (Fin 2) (Fin 2) k)) • x) := by
  sorry

end OMA.S_mo_293603
