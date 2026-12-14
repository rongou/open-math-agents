import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Two-Term DGLA Controlling Deformations of Non-Associative Algebras (MO 280989)

We formalize the two-term differential graded Lie algebra (DGLA) concentrated in degrees `0`
and `1` that classifies formal deformations of an arbitrary (not necessarily associative)
algebra `(V, μ)` over a commutative `ℚ`-algebra `k`:

1. Equivalence of formal deformations of `(V, μ)` coincides exactly with DGLA gauge equivalence
   of Maurer–Cartan elements in `L.g1`.
2. Order-`r` equivalence of deformations agreeing below order `r` is obstructed precisely by
   the cohomology class `[star' r - star r]` in `H¹(L) = L.g1 / range L.d`.
3. If `H¹(L) = 0` (`Function.Surjective L.d`), then `(V, μ)` is formally rigid: every formal
   deformation of `μ` is equivalent to the trivial deformation.
-/

namespace OMA.S_mo_280989

universe u v

/-- A differential graded Lie algebra (DGLA) concentrated in degrees `0` and `1` over a
commutative ring `k`. Since degrees `≥ 2` vanish, `d ∘ d = 0` and `[g1, g1] = 0` hold
automatically. -/
structure TwoTermDGLA (k : Type u) [CommRing k] : Type (max u (v + 1)) where
  g0 : Type v
  g1 : Type v
  [add0 : AddCommGroup g0]
  [mod0 : Module k g0]
  [add1 : AddCommGroup g1]
  [mod1 : Module k g1]
  bracket00 : g0 →ₗ[k] g0 →ₗ[k] g0
  bracket01 : g0 →ₗ[k] g1 →ₗ[k] g1
  d : g0 →ₗ[k] g1
  bracket00_self : ∀ a : g0, bracket00 a a = 0
  jacobi00 : ∀ a b c : g0,
    bracket00 a (bracket00 b c) + bracket00 b (bracket00 c a) + bracket00 c (bracket00 a b) = 0
  jacobi01 : ∀ (a b : g0) (x : g1),
    bracket01 (bracket00 a b) x = bracket01 a (bracket01 b x) - bracket01 b (bracket01 a x)
  d_bracket00 : ∀ a b : g0,
    d (bracket00 a b) = bracket01 a (d b) - bracket01 b (d a)

instance {k : Type u} [CommRing k] (L : TwoTermDGLA.{u, v} k) : AddCommGroup L.g0 := L.add0
instance {k : Type u} [CommRing k] (L : TwoTermDGLA.{u, v} k) : Module k L.g0 := L.mod0
instance {k : Type u} [CommRing k] (L : TwoTermDGLA.{u, v} k) : AddCommGroup L.g1 := L.add1
instance {k : Type u} [CommRing k] (L : TwoTermDGLA.{u, v} k) : Module k L.g1 := L.mod1

/-- Two formal deformations `star', star : ℕ → (V →ₗ[k] V →ₗ[k] V)` of a bilinear product are
equivalent through order `r` via a formal gauge transformation `φ : ℕ → Module.End k V`
(`φ 0 = id`) if `φ(a ⋆' b) = φ(a) ⋆ φ(b)` holds at every degree `m ≤ r`. -/
def DeformEquivUpto {k : Type u} {V : Type v} [CommRing k] [AddCommGroup V] [Module k V]
    (star' star : ℕ → (V →ₗ[k] V →ₗ[k] V)) (φ : ℕ → Module.End k V) (r : ℕ) : Prop :=
  φ 0 = LinearMap.id ∧
    ∀ m ≤ r, ∀ a b : V,
      ∑ i ∈ Finset.range (m + 1), φ i (star' (m - i) a b) =
        ∑ i ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (m + 1 - i), star (m - i - j) (φ i a) (φ j b)

/-- Two formal deformations `star', star : ℕ → (V →ₗ[k] V →ₗ[k] V)` are formally equivalent if
there exists a formal gauge transformation `φ` with `φ 0 = id` intertwining them at all orders. -/
def DeformEquiv {k : Type u} {V : Type v} [CommRing k] [AddCommGroup V] [Module k V]
    (star' star : ℕ → (V →ₗ[k] V →ₗ[k] V)) : Prop :=
  ∃ φ : ℕ → Module.End k V,
    φ 0 = LinearMap.id ∧
      ∀ (m : ℕ) (a b : V),
        ∑ i ∈ Finset.range (m + 1), φ i (star' (m - i) a b) =
          ∑ i ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (m + 1 - i), star (m - i - j) (φ i a) (φ j b)

/-- The formal adjoint operator `ad_α` on `ℕ → L.g1` induced by a degree-0 series `α : ℕ → L.g0`
via the Cauchy product `m ↦ ∑ i ≤ m, [α i, y (m - i)]`. -/
def adSeries {k : Type u} [CommRing k] (L : TwoTermDGLA.{u, v} k) (α : ℕ → L.g0)
    (y : ℕ → L.g1) : ℕ → L.g1 :=
  fun m => ∑ i ∈ Finset.range (m + 1), L.bracket01 (α i) (y (m - i))

/-- The standard DGLA gauge action of `exp(α)` (`α : ℕ → L.g0`, `α 0 = 0`) on a Maurer–Cartan
series `x : ℕ → L.g1` (`x 0 = 0`):
`exp(ad_α)(x) + ((exp(ad_α) - 1) / ad_α)(d α)`. -/
noncomputable def dglaGaugeAct {k : Type u} [CommRing k] [Algebra ℚ k]
    (L : TwoTermDGLA.{u, v} k) (α : ℕ → L.g0) (x : ℕ → L.g1) : ℕ → L.g1 :=
  fun m =>
    (∑ r ∈ Finset.range (m + 1),
      algebraMap ℚ k ((r.factorial : ℚ)⁻¹) • ((adSeries L α)^[r] x m)) +
    (∑ r ∈ Finset.range m,
      algebraMap ℚ k (((r + 1).factorial : ℚ)⁻¹) •
        ((adSeries L α)^[r] (fun i => L.d (α i)) m))

/-- Two Maurer–Cartan series `x', x : ℕ → L.g1` are gauge equivalent in `L` if there exists a
degree-0 formal series `α : ℕ → L.g0` with `α 0 = 0` such that `x' = dglaGaugeAct L α x`. -/
def DGLAGaugeEquiv {k : Type u} [CommRing k] [Algebra ℚ k]
    (L : TwoTermDGLA.{u, v} k) (x' x : ℕ → L.g1) : Prop :=
  ∃ α : ℕ → L.g0, α 0 = 0 ∧ x' = dglaGaugeAct L α x

/-- The perturbation series `m ↦ if m = 0 then 0 else star m` associated to a formal deformation
`star` of `μ`. -/
def perturb {k : Type u} {V : Type v} [CommRing k] [AddCommGroup V] [Module k V]
    (star : ℕ → (V →ₗ[k] V →ₗ[k] V)) : ℕ → (V →ₗ[k] V →ₗ[k] V) :=
  fun m => if m = 0 then 0 else star m

/-- The trivial formal deformation `μ + 0·ε + 0·ε² + ⋯` of a bilinear product `μ`. -/
def trivialDeform {k : Type u} {V : Type v} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : V →ₗ[k] V →ₗ[k] V) : ℕ → (V →ₗ[k] V →ₗ[k] V) :=
  fun m => if m = 0 then μ else 0

/-- **Main Theorem (MO 280989)**: For any commutative `ℚ`-algebra `k`, any `k`-module `V`, and
any (not necessarily associative) bilinear multiplication `μ : V →ₗ[k] V →ₗ[k] V`, there exists
a two-term DGLA `L : TwoTermDGLA k` with `L.g0 = Module.End k V` and `L.g1 = (V →ₗ[k] V →ₗ[k] V)`
(with the canonical module structures) such that:
1. Two formal deformations of `μ` are equivalent iff their perturbation series are DGLA gauge
   equivalent in `L`.
2. Two formal deformations of `μ` agreeing below order `r ≥ 1` are equivalent through order `r`
   by a gauge transformation trivial below order `r` iff `star' r - star r ∈ LinearMap.range L.d`.
3. If `H¹(L) = 0` (`Function.Surjective L.d`), every formal deformation of `μ` is equivalent
   to the trivial deformation `trivialDeform μ`. -/
theorem main :
    ∀ (k : Type u) [CommRing k] [Algebra ℚ k] (V : Type v) [AddCommGroup V] [Module k V]
      (μ : V →ₗ[k] V →ₗ[k] V),
      ∃ (L : TwoTermDGLA.{u, v} k) (e0 : L.g0 ≃ₗ[k] Module.End k V)
        (e1 : L.g1 ≃ₗ[k] (V →ₗ[k] V →ₗ[k] V)),
        (∀ (star' star : ℕ → (V →ₗ[k] V →ₗ[k] V)),
          star' 0 = μ → star 0 = μ →
            (DeformEquiv star' star ↔
              DGLAGaugeEquiv L (fun m => e1.symm (perturb star' m))
                (fun m => e1.symm (perturb star m)))) ∧
        (∀ (r : ℕ) (_ : 1 ≤ r) (star' star : ℕ → (V →ₗ[k] V →ₗ[k] V)),
          star' 0 = μ → star 0 = μ → (∀ i < r, star' i = star i) →
            ((∃ φ : ℕ → Module.End k V,
                (∀ i, 0 < i → i < r → φ i = 0) ∧ DeformEquivUpto star' star φ r) ↔
              e1.symm (star' r - star r) ∈ LinearMap.range L.d)) ∧
        (Function.Surjective L.d →
          ∀ (star : ℕ → (V →ₗ[k] V →ₗ[k] V)), star 0 = μ →
            DeformEquiv star (trivialDeform μ)) ∧
        (∀ (f : Module.End k V) (a b : V),
          e1 (L.d (e0.symm f)) a b = f (μ a b) - μ (f a) b - μ a (f b)) := by
  sorry

end OMA.S_mo_280989
