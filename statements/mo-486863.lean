import Mathlib.Tactic.Ring

namespace OMA.S_mo_486863

/-!
# Reductivity of Integral Models Associated to Concave Functions in Bruhat–Tits Theory (MO-486863)

Let `G` be a split reductive group over a henselian discretely valued field `k`
with ring of integers `o`, maximal split torus `S`, root system `Φ = Φ(S)`,
and apartment `A(S) ≅ X_*(S) ⊗ ℚ`. To a point `x ∈ A(S)` and a concave function
`f : Φ ∪ {0} → ℚ` (satisfying `f(0) ≥ 0`, `f(α) + f(-α) ≥ f(0)`, and
`f(α) + f(β) ≥ f(α + β)` whenever `α, β, α + β ∈ Φ`), Bruhat–Tits / Yu
associate a smooth affine `o`-group scheme `G_{x,f}` with root-subgroup
filtration jumps `n_α(x, f) = ⌈f(α) - ⟨α, x⟩⌉ ∈ ℤ`.

When `f = 0`, `G_{x,0} = G_x` is reductive over `o` iff `x` is hyperspecial
(`∀ α ∈ Φ, ⟨α, x⟩ ∈ ℤ`). For general concave `(x, f)`, the special fiber of
`G_{x,f}` is reductive iff `f(0) = 0` and every opposite root pair satisfies
`n_α(x, f) + n_{-α}(x, f) = 0`.

This file formalizes the complete equivalent characterization:
1. **Non-negativity & Parahoric Case (`f = 0`)**: For any concave `(f₀, f)`,
   `n_α(x, f) + n_{-α}(x, f) ≥ 0`; when `f = 0`, reductivity of `G_{x,0}` is
   equivalent to `x` being hyperspecial.
2. **Main Equivalence Theorem**: `G_{x,f}` is reductive over `o` iff
   `f(0) = 0`, `f(-α) = -f(α)`, and `f(α) - ⟨α, x⟩ ∈ ℤ` for all `α ∈ Φ`, iff
   `f(0) = 0` and there exists `y ∈ A(S)` such that `f(α) = ⟨α, y⟩` for all
   `α ∈ Φ` and `x - y` is hyperspecial (so `G_{x,f}` has the exact same root
   filtration jumps as the hyperspecial parahoric model `G_{x - y}`).
3. **Additivity Forcing & Apartment Shift Invariance**: Any concave function
   with `f(α) + f(-α) = 0` for all `α ∈ Φ` is strictly additive on root sums
   and has `f(0) = 0`; shifting `(x, f)` to `(x + y, f + ⟨·, y⟩)` preserves
   concavity and all filtration jumps.
4. **Obstructions to Reductivity**: If `f(0) > 0` or `f(α) + f(-α) > 0` for
   some root `α`, then `G_{x,f}` is not reductive over `o`.
-/

/-- Vectors in the rational apartment `A(S) = ℚ^d` (and dual root space `ℚ^d`). -/
abbrev Vec (d : Nat) := Fin d → ℚ

/-- Sum of a `ℚ`-valued function over `Fin n`. -/
def sumFinQ : {n : Nat} → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumFinQ (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Canonical pairing `⟨α, x⟩ = ∑_j α_j x_j` on `ℚ^d`. -/
def dotQ {d : Nat} (u v : Vec d) : ℚ :=
  sumFinQ (fun j => u j * v j)

/-- Ceiling `⌈q⌉ ∈ ℤ` of a rational number `q`, defined constructively via
Euclidean division `⌈a / b⌉ = -((-a) / b)`. -/
def ratCeil (q : ℚ) : Int :=
  -((-q.num) / (q.den : Int))

/-- Inductive generation of roots from a simple basis by root addition and negation. -/
inductive RootGen {d numRoots r : Nat}
    (simple : Fin r → Fin numRoots) (roots : Fin numRoots → Vec d)
    (negIdx : Fin numRoots → Fin numRoots) : Fin numRoots → Prop where
  | of_simple (k : Fin r) : RootGen simple roots negIdx (simple k)
  | of_neg {α : Fin numRoots} :
      RootGen simple roots negIdx α →
      RootGen simple roots negIdx (negIdx α)
  | of_add {α β γ : Fin numRoots} :
      RootGen simple roots negIdx α →
      RootGen simple roots negIdx β →
      (∀ j : Fin d, roots α j + roots β j = roots γ j) →
      RootGen simple roots negIdx γ

/-- Finite root system `Φ ⊂ ℚ^d` with negation involution, simple roots,
fundamental coweights (dual basis to the simple roots), and generation of all
roots from simple roots via root sums and negations. -/
structure RootSys (d : Nat) where
  numRoots : Nat
  roots : Fin numRoots → Vec d
  negIdx : Fin numRoots → Fin numRoots
  roots_neg : ∀ α : Fin numRoots, ∀ j : Fin d, roots (negIdx α) j = -(roots α j)
  rank : Nat
  simple : Fin rank → Fin numRoots
  coweight : Fin rank → Vec d
  simple_coweight_dual : ∀ (k l : Fin rank),
    dotQ (roots (simple k)) (coweight l) = if k = l then 1 else 0
  generated : ∀ α : Fin numRoots, RootGen simple roots negIdx α

/-- Concavity of a function `(f₀, f) : Φ ∪ {0} → ℚ` in Bruhat–Tits theory. -/
def IsConcave {d : Nat} (R : RootSys d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ) : Prop :=
  0 ≤ f₀ ∧
  (∀ α : Fin R.numRoots, f₀ ≤ f α + f (R.negIdx α)) ∧
  (∀ α β γ : Fin R.numRoots,
    (∀ j : Fin d, R.roots α j + R.roots β j = R.roots γ j) →
    f γ ≤ f α + f β)

/-- Bruhat–Tits root-subgroup filtration jump `n_α(x, f) = ⌈f(α) - ⟨α, x⟩⌉ ∈ ℤ`. -/
def rootJump {d : Nat} (R : RootSys d) (x : Vec d) (f : Fin R.numRoots → ℚ)
    (α : Fin R.numRoots) : Int :=
  ratCeil (f α - dotQ (R.roots α) x)

/-- Bruhat–Tits / Yu reductivity criterion for the special fiber of `G_{x,f}`:
torus depth `f(0) = 0` and `n_α(x, f) + n_{-α}(x, f) = 0` for all `α ∈ Φ`. -/
def IsSpecialFiberReductive {d : Nat} (R : RootSys d) (x : Vec d)
    (f₀ : ℚ) (f : Fin R.numRoots → ℚ) : Prop :=
  f₀ = 0 ∧ ∀ α : Fin R.numRoots, rootJump R x f α + rootJump R x f (R.negIdx α) = 0

/-- A point `z ∈ A(S)` is hyperspecial when `⟨α, z⟩ ∈ ℤ` for all `α ∈ Φ`. -/
def IsHyperspecial {d : Nat} (R : RootSys d) (z : Vec d) : Prop :=
  ∀ α : Fin R.numRoots, ∃ m : Int, dotQ (R.roots α) z = (m : ℚ)

/-- Vector subtraction in `A(S) = ℚ^d`. -/
def vecSub {d : Nat} (x y : Vec d) : Vec d :=
  fun j => x j - y j

/-- Vector addition in `A(S) = ℚ^d`. -/
def vecAdd {d : Nat} (x y : Vec d) : Vec d :=
  fun j => x j + y j

/-- Part 1: Non-negativity of opposite-root jump sums for every concave
function, and exact recovery of the classical parahoric reductivity theorem
(`f = 0`) in terms of hyperspecial points. -/
def Part1 : Prop :=
  ∀ {d : Nat} (R : RootSys d) (x : Vec d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ),
    (IsConcave R f₀ f →
      ∀ α : Fin R.numRoots, 0 ≤ rootJump R x f α + rootJump R x f (R.negIdx α)) ∧
    (IsSpecialFiberReductive R x 0 (fun _ => 0) ↔ IsHyperspecial R x)

/-- Part 2: Main equivalent characterization of reductivity of `G_{x,f}` for
any concave function `(f₀, f)`:
reductivity ↔ (`f₀ = 0`, oddness `f(-α) = -f(α)`, integrality `f(α) - ⟨α, x⟩ ∈ ℤ`)
↔ `f₀ = 0` and `f(α) = ⟨α, y⟩` for some `y ∈ A(S)` such that `x - y` is
hyperspecial (and then `G_{x,f}` has the same jumps as `G_{x - y}`). -/
def Part2 : Prop :=
  ∀ {d : Nat} (R : RootSys d) (x : Vec d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ),
    IsConcave R f₀ f →
    (IsSpecialFiberReductive R x f₀ f ↔
      f₀ = 0 ∧
      (∀ α : Fin R.numRoots, f (R.negIdx α) = -f α) ∧
      (∀ α : Fin R.numRoots, ∃ m : Int, f α - dotQ (R.roots α) x = (m : ℚ))) ∧
    (IsSpecialFiberReductive R x f₀ f ↔
      f₀ = 0 ∧
      ∃ y : Vec d,
        (∀ α : Fin R.numRoots, f α = dotQ (R.roots α) y) ∧
        IsHyperspecial R (vecSub x y) ∧
        (∀ α : Fin R.numRoots, rootJump R x f α = rootJump R (vecSub x y) (fun _ => 0) α))

/-- Part 3: Additivity forcing for opposite-sum-zero concave functions, and
apartment shift invariance of concavity and filtration jumps. -/
def Part3 : Prop :=
  ∀ {d : Nat} (R : RootSys d) (x y : Vec d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ),
    IsConcave R f₀ f →
    ((∀ α : Fin R.numRoots, f α + f (R.negIdx α) = 0) →
      (0 < R.numRoots → f₀ = 0) ∧
      ∀ α β γ : Fin R.numRoots,
        (∀ j : Fin d, R.roots α j + R.roots β j = R.roots γ j) →
        f γ = f α + f β) ∧
    (IsConcave R f₀ (fun α => f α + dotQ (R.roots α) y) ∧
      ∀ α : Fin R.numRoots,
        rootJump R (vecAdd x y) (fun β => f β + dotQ (R.roots β) y) α = rootJump R x f α)

/-- Part 4: Obstructions to reductivity — strictly positive torus depth or
strictly positive opposite-root sum forces non-reductivity of `G_{x,f}`. -/
def Part4 : Prop :=
  ∀ {d : Nat} (R : RootSys d) (x : Vec d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ),
    (0 < f₀ → ¬ IsSpecialFiberReductive R x f₀ f) ∧
    ((∃ α : Fin R.numRoots, 0 < f α + f (R.negIdx α)) →
      ¬ IsSpecialFiberReductive R x f₀ f)

/-- Main theorem combining all four parts of the Bruhat–Tits concave-function
reductivity characterization. -/
theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_486863
