import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Cyclic vector theorem and simplicity of the ring of differential operators (MathOverflow 91344)

Over a differential field `(K, δ)` of characteristic zero (in one variable):
1. There exists a ring of differential operators `D = K[δ]` (characterized by the Leibniz
   commutation law `d * ι a = ι a * d + ι (δ a)` and the free left `K`-basis `{d^i | i ∈ ℕ}`).
2. For every such ring of differential operators `D = K[δ]`, the simplicity of `D`
   (`IsSimpleRing D`) and the cyclic vector theorem for all finite-dimensional differential
   modules over `(K, δ)` are logically equivalent, and both are equivalent to `δ ≠ 0`.
-/

namespace OMA.S_mo_91344

/-- An additive map `δ : K →+ K` is a derivation on `K` if it satisfies the Leibniz rule. -/
def IsDerivation {K : Type*} [Field K] (δ : K →+ K) : Prop :=
  ∀ a b : K, δ (a * b) = δ a * b + a * δ b

/-- `(D, ι, d)` is a ring of differential operators `K[δ]` over `(K, δ)` if `d` satisfies
the Leibniz commutation relation with `ι(K)` and `{d^i | i ∈ ℕ}` is a free left `K`-basis. -/
def IsDiffOpRing {K : Type*} [Field K] (δ : K →+ K) (D : Type*) [Ring D]
    (ι : K →+* D) (d : D) : Prop :=
  (∀ a : K, d * ι a = ι a * d + ι (δ a)) ∧
  Function.Bijective (fun p : ℕ →₀ K => p.sum fun i c => ι c * d ^ i)

/-- A differential module structure `(V, conn)` over `(K, δ)`. -/
def IsDiffModule {K : Type*} [Field K] (δ : K →+ K) {V : Type*}
    [AddCommGroup V] [Module K V] (conn : V →+ V) : Prop :=
  ∀ (a : K) (v : V), conn (a • v) = δ a • v + a • conn v

/-- A differential module `(V, conn)` has a cyclic vector `v ∈ V` if `{conn^[n] v | n ∈ ℕ}`
spans `V` over `K`. -/
def HasCyclicVector (K : Type*) [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (conn : V →+ V) : Prop :=
  ∃ v : V, Submodule.span K (Set.range fun n : ℕ => conn^[n] v) = ⊤

universe u

/-- Every finite-dimensional differential module over `(K, δ)` admits a cyclic vector. -/
def CyclicVectorProperty (K : Type u) [Field K] (δ : K →+ K) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (conn : V →+ V),
    IsDiffModule δ conn → HasCyclicVector K conn

theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] (δ : K →+ K), IsDerivation δ →
      (∃ (D : Type u) (_ : Ring D) (ι : K →+* D) (d : D), IsDiffOpRing δ D ι d) ∧
      (∀ (D : Type u) [Ring D] (ι : K →+* D) (d : D), IsDiffOpRing δ D ι d →
        (IsSimpleRing D ↔ CyclicVectorProperty K δ) ∧
        (IsSimpleRing D ↔ δ ≠ 0)) := by
  sorry

end OMA.S_mo_91344
