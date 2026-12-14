import Mathlib.Analysis.MeanInequalities

/-!
# MathOverflow 488033: Unifying Three Versions of the Maximal Ergodic Theorem

On any finite weighted measure space `(X, w)` with nonnegative weights `w : X → ℝ`, we formalize
a unified framework connecting all three classical versions of the Maximal Ergodic Theorem for
Dunford-Schwartz operators (linear contractions on both `L¹` and `L∞`):

1. **Master Localized Weak-Type `(1,1)` to Strong-Type `(p,p)` Principle**: any nonnegative
   maximal function `M` satisfying the localized weak-type `(1,1)` inequality
   `λ * μ({M > c * λ} ∪ {|f| > λ}) ≤ ∫_{M > c * λ ∨ |f| > λ} |f|` obeys the explicit strong-type
   `(p,p)` bound for all `p > 1`, and the sharper Hopf inequality (`c = 1`, no `{|f| > λ}` term)
   yields the sharp Wiener-Doob constant `(p / (p - 1)) ^ p`.
2. **Version 1 (Hopf-Dunford-Schwartz Maximal Ergodic Theorem)**: for any positive
   Dunford-Schwartz operator `T` and `f ≥ 0`, the Cesaro maximal function `cesaroMax T n f`
   satisfies the sharp localized weak-type `(1,1)` inequality and hence the `(p / (p - 1)) ^ p`
   strong-type `(p,p)` bound for all `p > 1`.
3. **Version 3 (Rota-Dunford-Schwartz Maximal Inequality for `T₀ = I`, `T_{j+1} ∘ T_j = T_{j+1}`)**:
   for any sequence of Dunford-Schwartz operators with `T₀ = I` and `T_{j+1} T_j = T_{j+1}`,
   the maximal function `seqMax T n f` satisfies the localized weak-type `(1,1)` inequality at
   level `2a` and hence the strong-type `(p,p)` bound for all `p > 1`.
4. **Version 2 (Stein's Maximal Ergodic Theorem for positive self-adjoint Dunford-Schwartz
   contractions)**: combining Version 1 at `p = 2` with an elementary discrete square-function
   estimate yields the universal `L²` bound `‖powerMax P n f‖₂² ≤ 18 ‖f‖₂²` (independent of
   `n`, `X`, `w`, and `P`) alongside the `L∞` contraction bound.
-/

open scoped BigOperators

namespace OMA.S_mo_488033

/-- A linear operator on a finite weighted measure space `(X, w)` is a Dunford-Schwartz operator
if it is a contraction in both `L¹(X, w)` and `L∞(X)`. -/
def IsDunfordSchwartz {X : Type*} [Fintype X] (w : X → ℝ) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  (∀ f, ∑ x, w x * |T f x| ≤ ∑ x, w x * |f x|) ∧
  (∀ f C, 0 ≤ C → (∀ x, |f x| ≤ C) → ∀ x, |T f x| ≤ C)

/-- A linear operator `T` is positive if it maps nonnegative functions to nonnegative functions. -/
def IsPositiveOp {X : Type*} (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x

/-- A linear operator `T` is self-adjoint with respect to the weighted inner product `w`. -/
def IsSelfAdjointOp {X : Type*} [Fintype X] (w : X → ℝ) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  ∀ f g, ∑ x, w x * T f x * g x = ∑ x, w x * f x * T g x

/-- The `k`-step Cesaro average `(1 / k) ∑_{i=0}^{k-1} T^i f`. -/
noncomputable def cesaroAvg {X : Type*} (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (k : ℕ) (f : X → ℝ) (x : X) :
    ℝ :=
  (∑ i ∈ Finset.range k, (T^[i] f) x) / (k : ℝ)

/-- The maximal Cesaro average `max_{1 ≤ k ≤ n + 1} (1 / k) ∑_{i=0}^{k-1} T^i f`. -/
noncomputable def cesaroMax {X : Type*} (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (n : ℕ) (f : X → ℝ) (x : X) :
    ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => cesaroAvg T (k + 1) f x)

/-- The maximal operator `max_{0 ≤ j ≤ n} |T_j f|` for a sequence of operators `T`. -/
noncomputable def seqMax {X : Type*} (T : ℕ → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (n : ℕ) (f : X → ℝ)
    (x : X) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => |T j f x|)

/-- The maximal operator `max_{0 ≤ j ≤ n} |P^j f|` for iterates of a single operator `P`. -/
noncomputable def powerMax {X : Type*} (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (n : ℕ) (f : X → ℝ) (x : X) :
    ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => |(P^[j] f) x|)

open Classical in
theorem main :
    (∀ (X : Type) [Fintype X] (w : X → ℝ) (_hw : ∀ x, 0 ≤ w x) (M f : X → ℝ)
      (_hM : ∀ x, 0 ≤ M x) (c p : ℝ) (_hc : 0 < c) (_hp : 1 < p),
      ((∀ t : ℝ, 0 < t →
          t * ∑ x ∈ Finset.univ.filter (fun x => M x > c * t ∨ |f x| > t), w x ≤
            ∑ x ∈ Finset.univ.filter (fun x => M x > c * t ∨ |f x| > t), w x * |f x|) →
        ∑ x, w x * (M x) ^ p ≤
          (2 * c ^ p * (2 ^ (p - 1) + p) / (p - 1)) * ∑ x, w x * |f x| ^ p) ∧
      ((∀ t : ℝ, 0 < t →
          t * ∑ x ∈ Finset.univ.filter (fun x => M x > t), w x ≤
            ∑ x ∈ Finset.univ.filter (fun x => M x > t), w x * |f x|) →
        ∑ x, w x * (M x) ^ p ≤ (p / (p - 1)) ^ p * ∑ x, w x * |f x| ^ p)) ∧
    (∀ (X : Type) [Fintype X] (w : X → ℝ) (_hw : ∀ x, 0 ≤ w x) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (_hDS : IsDunfordSchwartz w T) (_hpos : IsPositiveOp T) (n : ℕ) (f : X → ℝ)
      (_hf : ∀ x, 0 ≤ f x),
      (∀ t : ℝ, 0 < t →
        t * ∑ x ∈ Finset.univ.filter (fun x => cesaroMax T n f x > t), w x ≤
          ∑ x ∈ Finset.univ.filter (fun x => cesaroMax T n f x > t), w x * f x) ∧
      (∀ p : ℝ, 1 < p →
        ∑ x, w x * (cesaroMax T n f x) ^ p ≤
          (p / (p - 1)) ^ p * ∑ x, w x * (f x) ^ p)) ∧
    (∀ (X : Type) [Fintype X] (w : X → ℝ) (_hw : ∀ x, 0 ≤ w x)
      (T : ℕ → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (n : ℕ)
      (_hDS : ∀ j ≤ n, IsDunfordSchwartz w (T j))
      (_h0 : T 0 = LinearMap.id)
      (_hcomp : ∀ j < n, ∀ g, T (j + 1) (T j g) = T (j + 1) g)
      (f : X → ℝ),
      (∀ a : ℝ, 0 < a →
        a * ∑ x ∈ Finset.univ.filter (fun x => seqMax T n f x > 2 * a ∨ |f x| > a), w x ≤
          ∑ x ∈ Finset.univ.filter (fun x => seqMax T n f x > 2 * a ∨ |f x| > a),
            w x * |f x|) ∧
      (∀ p : ℝ, 1 < p →
        ∑ x, w x * (seqMax T n f x) ^ p ≤
          (2 * (2 : ℝ) ^ p * (2 ^ (p - 1) + p) / (p - 1)) * ∑ x, w x * |f x| ^ p)) ∧
    (∀ (X : Type) [Fintype X] (w : X → ℝ) (_hw : ∀ x, 0 ≤ w x) (P : (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (_hDS : IsDunfordSchwartz w P) (_hpos : IsPositiveOp P) (_hsa : IsSelfAdjointOp w P)
      (n : ℕ) (f : X → ℝ),
      (∑ x, w x * (powerMax P n f x) ^ 2 ≤ 18 * ∑ x, w x * (f x) ^ 2) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ x, |f x| ≤ C) → ∀ x, powerMax P n f x ≤ C)) := by
  sorry

end OMA.S_mo_488033
