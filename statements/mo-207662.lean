import Mathlib.Tactic.Ring

/-!
# Indecomposable Classes on a Del Pezzo Surface (mo-207662)

Let `X_k` be `P^2` blown up at `k` general points (`0 ≤ k ≤ 8`), with homology lattice
`H_2(X_k, Z) = Z L ⊕ ⨁_{i=1}^k Z E_i`, intersection pairing `L^2 = 1`, `E_i^2 = -1`,
`L · E_i = 0`, `E_i · E_j = 0` (`i ≠ j`), and anticanonical class `-K_{X_k} = 3 L - ∑ E_i`.

We formalize the classification of indecomposable effective curve classes on `X_k`:

1. **Hodge Index Bound, Adjunction, and Universal Indecomposability (`Part1`)**:
   - `(-K_{X_k})^2 = 9 - k` and `β^2 - (-K_{X_k} · β)` is always even (adjunction).
   - For every effective cone `Eff` on which `-K_{X_k}` is positive (`∀ γ, Eff γ → 1 ≤ -K · γ`),
     every effective class `β` with `-K_{X_k} · β = 1` is indecomposable.
   - Hodge index inequality: `(9 - k) β^2 ≤ (-K_{X_k} · β)^2` for all `0 ≤ k ≤ 8`.
   - Consequently, for `k ≤ 7`, every class with `-K · β = 1` and `β^2 ≥ -1` must be a
     `(-1)`-curve (`β^2 = -1`); for `k = 8`, it must be either a `(-1)`-curve or uniquely
     `-K_{X_8}` (`β^2 = 1`).

2. **Exact Classification of Indecomposable Classes for `k = 0, 1, 2` (`Part2`)**:
   - `k = 0` (`P^2`): unique indecomposable class `L`.
   - `k = 1` (`F_1`): exactly `E_1` and `L - E_1` (while `L = (L - E_1) + E_1` is decomposable).
   - `k = 2`: exactly the three `(-1)`-curves `E_1`, `E_2`, and `L - E_1 - E_2`.

3. **Exact Degree Bounds and Low-Degree Classification of `(-1)`-Curves for `0 ≤ k ≤ 8` (`Part3`)**:
   - Every `(-1)`-curve (`β^2 = -1` and `-K_{X_k} · β = 1`) satisfies the sharp quadratic
     bound `(9 - k) n^2 - 6 n + (1 - k) ≤ 0`, hence `0 ≤ n ≤ maxDeg k` (`0, 0, 1, 1, 1, 2, 2, 3, 6`
     for `k = 0, ..., 8`), and no `(-1)`-curves exist on `P^2` (`k = 0`).
   - Exact classification of `(-1)`-curves of degree `n = 0` (the `k` exceptional divisors `E_i`),
     `n = 1` (the lines `L - E_i - E_j` through 2 points), and `n = 2` (the conics
     `2 L - ∑_{r=1}^5 E_{i_r}` through 5 points).

4. **Decomposability of `-K_{X_k}` for `3 ≤ k ≤ 7` vs. Indecomposability of `-K_{X_8}` (`Part4`)**:
   - For `k = 3, 6, 7`, `-K_{X_k}` decomposes explicitly as a sum of `(-1)`-curves
     (with `6, 3, 2` summands respectively).
   - For `k = 8`, `-K_{X_8}` has `-K_{X_8} · (-K_{X_8}) = 1`, is indecomposable in every
     `-K_{X_8}`-positive effective cone containing it, and is the unique class with
     `-K_{X_8} · β = 1` and `β^2 ≥ 0`.
-/

namespace OMA.S_mo_207662

/-! ## Del Pezzo Homology Lattice `H_2(X_k, Z)` -/

def finIntSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finIntSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨k, Nat.lt_succ_self k⟩

structure DPClass (k : Nat) where
  n : Int
  m : Fin k → Int

def dpAdd {k : Nat} (β γ : DPClass k) : DPClass k :=
  ⟨β.n + γ.n, fun i => β.m i + γ.m i⟩

def dpZero (k : Nat) : DPClass k :=
  ⟨0, fun _ => 0⟩

def dpLine (k : Nat) : DPClass k :=
  ⟨1, fun _ => 0⟩

def dpExcep {k : Nat} (i : Fin k) : DPClass k :=
  ⟨0, fun j => if j = i then 1 else 0⟩

def dpDot {k : Nat} (β γ : DPClass k) : Int :=
  β.n * γ.n - finIntSum k (fun i => β.m i * γ.m i)

def antiCan (k : Nat) : DPClass k :=
  ⟨3, fun _ => -1⟩

def acDeg {k : Nat} (β : DPClass k) : Int :=
  dpDot (antiCan k) β

def IsExceptional {k : Nat} (β : DPClass k) : Prop :=
  dpDot β β = -1 ∧ acDeg β = 1

def IsIndecomposable {k : Nat} (Eff : DPClass k → Prop) (β : DPClass k) : Prop :=
  Eff β ∧ ∀ β₁ β₂ : DPClass k, Eff β₁ → Eff β₂ → dpAdd β₁ β₂ ≠ β

/-! ## Part 1: Hodge Index Bound, Adjunction, and Universal Indecomposability -/

def Part1 : Prop :=
  (∀ k : Nat, dpDot (antiCan k) (antiCan k) = 9 - (k : Int)) ∧
  (∀ (k : Nat) (β : DPClass k), 2 ∣ (dpDot β β - acDeg β)) ∧
  (∀ (k : Nat) (Eff : DPClass k → Prop) (β : DPClass k),
    (∀ γ, Eff γ → 1 ≤ acDeg γ) → Eff β → acDeg β = 1 → IsIndecomposable Eff β) ∧
  (∀ (k : Nat), k ≤ 8 → ∀ β : DPClass k,
    (9 - (k : Int)) * dpDot β β ≤ acDeg β * acDeg β) ∧
  (∀ (k : Nat), k ≤ 7 → ∀ β : DPClass k,
    acDeg β = 1 → -1 ≤ dpDot β β → IsExceptional β) ∧
  (∀ β : DPClass 8,
    acDeg β = 1 → -1 ≤ dpDot β β → IsExceptional β ∨ β = antiCan 8)

/-! ## Part 2: Exact Classification of Indecomposable Classes for `k = 0, 1, 2` -/

def Eff0 (β : DPClass 0) : Prop :=
  1 ≤ β.n

def Eff1 (β : DPClass 1) : Prop :=
  β ≠ dpZero 1 ∧ 0 ≤ β.n ∧ 0 ≤ β.n + β.m ⟨0, Nat.zero_lt_one⟩

def dpSubExcep1 : DPClass 1 :=
  ⟨1, fun _ => -1⟩

def dpLine2 : DPClass 2 :=
  ⟨1, fun _ => -1⟩

def Eff2 (β : DPClass 2) : Prop :=
  ∃ a b c : Nat, 1 ≤ a + b + c ∧
    β.n = (c : Int) ∧
    β.m ⟨0, by omega⟩ = (a : Int) - (c : Int) ∧
    β.m ⟨1, by omega⟩ = (b : Int) - (c : Int)

def Part2 : Prop :=
  (∀ β : DPClass 0, IsIndecomposable Eff0 β ↔ β = dpLine 0) ∧
  (∀ β : DPClass 1, IsIndecomposable Eff1 β ↔ β = dpExcep ⟨0, Nat.zero_lt_one⟩ ∨ β = dpSubExcep1) ∧
  (¬ IsIndecomposable Eff1 (dpLine 1)) ∧
  (∀ β : DPClass 2, IsIndecomposable Eff2 β ↔
    β = dpExcep ⟨0, by omega⟩ ∨ β = dpExcep ⟨1, by omega⟩ ∨ β = dpLine2) ∧
  (¬ IsIndecomposable Eff2 (dpLine 2))

/-! ## Part 3: Sharp Degree Bounds and Classification of `(-1)`-Curves -/

def maxExcepDeg : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 6
  | _ => 0

def Part3 : Prop :=
  (∀ β : DPClass 0, ¬ IsExceptional β) ∧
  (∀ (k : Nat), k ≤ 8 → ∀ β : DPClass k, IsExceptional β →
    (9 - (k : Int)) * β.n * β.n - 6 * β.n + (1 - (k : Int)) ≤ 0 ∧
    0 ≤ β.n ∧ β.n ≤ (maxExcepDeg k : Int)) ∧
  (∀ (k : Nat) (β : DPClass k), IsExceptional β → β.n = 0 →
    ∃ i : Fin k, β = dpExcep i) ∧
  (∀ (k : Nat) (β : DPClass k), IsExceptional β → β.n = 1 →
    (∀ i : Fin k, β.m i = 0 ∨ β.m i = -1) ∧ finIntSum k β.m = -2) ∧
  (∀ (k : Nat) (β : DPClass k), IsExceptional β → β.n = 2 →
    (∀ i : Fin k, β.m i = 0 ∨ β.m i = -1) ∧ finIntSum k β.m = -5)

/-! ## Part 4: Decomposability of `-K_{X_k}` (`k ≤ 7`) vs. Indecomposability of `-K_{X_8}` -/

def dpListSum {k : Nat} : List (DPClass k) → DPClass k
  | [] => dpZero k
  | β :: rest => dpAdd β (dpListSum rest)

def Part4 : Prop :=
  (∃ cs : List (DPClass 3), cs.length = 6 ∧ (∀ c ∈ cs, IsExceptional c) ∧ dpListSum cs = antiCan 3) ∧
  (∃ cs : List (DPClass 6), cs.length = 3 ∧ (∀ c ∈ cs, IsExceptional c) ∧ dpListSum cs = antiCan 6) ∧
  (∃ cs : List (DPClass 7), cs.length = 2 ∧ (∀ c ∈ cs, IsExceptional c) ∧ dpListSum cs = antiCan 7) ∧
  (∀ (Eff : DPClass 8 → Prop),
    (∀ γ, Eff γ → 1 ≤ acDeg γ) → Eff (antiCan 8) → IsIndecomposable Eff (antiCan 8)) ∧
  (∀ β : DPClass 8, acDeg β = 1 → 0 ≤ dpDot β β → β = antiCan 8)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_207662
