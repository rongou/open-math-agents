import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Explicit L∞-algebra structure on L ⊗ N*(Δ¹) (MO-325814)

We give the explicit closed-form Lawrence-Sullivan / Dupont L∞-algebra structure
on the tensor product `L ⊗ N*(Δ¹)` of any real Lie algebra `(L, [·, ·])` with the
normalized cochains `N*(Δ¹) = ℝ e₀ ⊕ ℝ e₁ ⊕ ℝ e₀₁` on the 1-simplex:
- Degree-0 component: `L × L` (representing `x₀ ⊗ e₀ + x₁ ⊗ e₁`).
- Degree-1 component: `L` (representing `y ⊗ e₀₁`).
- Differential `ℓ₁(x₀, x₁) = x₁ - x₀` (and `0` in degree 1).
- Binary brackets `ℓ₂⁰⁰((x₀, x₁), (x'₀, x'₁)) = ([x₀, x'₀], [x₁, x'₁])` and
  `ℓ₂⁰¹((x₀, x₁), y) = (1 / 2) • [x₀ + x₁, y]`.
- Higher brackets (`n ≥ 2`): using the exact Bernoulli numbers `B_n`,
  `ℓ_{n+1}((x₀, x₁), y₁, …, y_n) = (B_n / n!) • ∑_{σ ∈ S_n} ad_{y_{σ(1)}} ⋯ ad_{y_{σ(n)}}(x₁ - x₀)`.

We prove:
1. Exact Bernoulli values `B₀ = 1, B₁ = -1/2, B₂ = 1/6, B₃ = 0, B₄ = -1/30` and
   vanishing of all odd Bernoulli numbers `B_{2k+1} = 0` (`k ≥ 1`), so all even-arity
   higher brackets `ℓ_{2k+2}` (`k ≥ 1`) vanish identically.
2. Endpoint evaluations `ev₀, ev₁ : L × L → L` are Lie homomorphisms and the diagonal
   inclusion `ι(x) = (x, x)` is a strict L∞-morphism (`ℓ₁(ι x) = 0`, `ℓ₂⁰⁰(ι x, ι x') = ι [x, x']`,
   and all higher brackets on `ι x` vanish).
3. Graded symmetry of `ℓ_{n+1}` in all degree-1 inputs, the degree-0 Jacobi identity, and
   the full all-orders Stasheff L∞ generalized Jacobi identities on `(x, x', y, …, y)` for
   every `m ∈ ℕ` (including the `m = 0` Leibniz rule and `m = 1` homotopy Jacobiator).
-/

namespace OMA.S_mo_325814

def bernoulliQ : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    -((Finset.univ : Finset (Fin (n + 1))).sum
      (fun k => ((Nat.choose (n + 2) k.1 : ℚ) * bernoulliQ k.1))) /
      (n + 2 : ℚ)

def bernCoeff (n : ℕ) : ℚ :=
  if n = 1 then 0 else bernoulliQ n / (Nat.factorial n : ℚ)

def isRealLieAlg {L : Type*} [AddCommGroup L] [Module ℝ L] (br : L → L → L) : Prop :=
  (∀ x y z, br (x + y) z = br x z + br y z) ∧
  (∀ x y z, br x (y + z) = br x y + br x z) ∧
  (∀ (c : ℝ) x y, br (c • x) y = c • br x y) ∧
  (∀ (c : ℝ) x y, br x (c • y) = c • br x y) ∧
  (∀ x, br x x = 0) ∧
  (∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0)

def adList {L : Type*} (br : L → L → L) : List L → L → L
  | [], x => x
  | y :: ys, x => br y (adList br ys x)

def adPow {L : Type*} (br : L → L → L) (y : L) : ℕ → L → L
  | 0, x => x
  | k + 1, x => br y (adPow br y k x)

def ell1 {L : Type*} [AddCommGroup L] (x : L × L) : L :=
  x.2 - x.1

def ell2_00 {L : Type*} (br : L → L → L) (x x' : L × L) : L × L :=
  (br x.1 x'.1, br x.2 x'.2)

noncomputable def ell2_01 {L : Type*} [AddCommGroup L] [Module ℝ L] (br : L → L → L)
    (x : L × L) (y : L) : L :=
  ((1 / 2 : ℝ)) • br (x.1 + x.2) y

noncomputable def ellHigher {L : Type*} [AddCommGroup L] [Module ℝ L] (br : L → L → L)
    (n : ℕ) (x : L × L) (ys : Fin n → L) : L :=
  ((bernCoeff n : ℚ) : ℝ) •
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sum
      (fun σ => adList br (List.ofFn (fun i => ys (σ i))) (x.2 - x.1))

noncomputable def ellDiag {L : Type*} [AddCommGroup L] [Module ℝ L] (br : L → L → L)
    (x : L × L) (y : L) : ℕ → L
  | 0 => ell1 x
  | 1 => ell2_01 br x y
  | k + 2 => ((bernoulliQ (k + 2) : ℚ) : ℝ) • adPow br y (k + 2) (x.2 - x.1)

noncomputable def ellInsert {L : Type*} [AddCommGroup L] [Module ℝ L] (br : L → L → L)
    (x : L × L) (z y : L) : ℕ → L
  | 0 => ell2_01 br x z
  | r + 1 =>
    (((bernCoeff (r + 2) * (Nat.factorial (r + 1) : ℚ)) : ℚ) : ℝ) •
      (Finset.range (r + 2)).sum
        (fun j => adPow br y j (br z (adPow br y (r + 1 - j) (x.2 - x.1))))

theorem main :
    (bernoulliQ 0 = 1 ∧ bernoulliQ 1 = -1 / 2 ∧ bernoulliQ 2 = 1 / 6 ∧
      bernoulliQ 3 = 0 ∧ bernoulliQ 4 = -1 / 30 ∧
      ∀ k : ℕ, bernoulliQ (2 * k + 3) = 0) ∧
    (∀ (L : Type) [AddCommGroup L] [Module ℝ L] (br : L → L → L),
      isRealLieAlg br →
      (∀ x x' : L × L, (ell2_00 br x x').1 = br x.1 x'.1 ∧
        (ell2_00 br x x').2 = br x.2 x'.2) ∧
      (∀ x : L, ell1 (x, x) = 0) ∧
      (∀ x x' : L, ell2_00 br (x, x) (x', x') = (br x x', br x x')) ∧
      (∀ (n : ℕ) (x : L) (ys : Fin n → L), ellHigher br n (x, x) ys = 0) ∧
      (∀ (k : ℕ) (x : L × L) (ys : Fin (2 * k + 3) → L),
        ellHigher br (2 * k + 3) x ys = 0)) ∧
    (∀ (L : Type) [AddCommGroup L] [Module ℝ L] (br : L → L → L),
      isRealLieAlg br →
      (∀ (n : ℕ) (x : L × L) (ys : Fin n → L) (τ : Equiv.Perm (Fin n)),
        ellHigher br n x (fun i => ys (τ i)) = ellHigher br n x ys) ∧
      (∀ (n : ℕ) (x : L × L) (y : L),
        2 ≤ n → ellHigher br n x (fun _ => y) = ellDiag br x y n) ∧
      (∀ x y z : L × L,
        ell2_00 br x (ell2_00 br y z) + ell2_00 br y (ell2_00 br z x) +
          ell2_00 br z (ell2_00 br x y) = 0) ∧
      (∀ (m : ℕ) (x x' : L × L) (y : L),
        ellDiag br (ell2_00 br x x') y m +
          (Finset.range (m + 1)).sum (fun k =>
            ((Nat.choose m k : ℕ) : ℝ) •
              (ellInsert br x' (ellDiag br x y k) y (m - k) -
                ellInsert br x (ellDiag br x' y k) y (m - k))) = 0)) := by
  sorry

end OMA.S_mo_325814
