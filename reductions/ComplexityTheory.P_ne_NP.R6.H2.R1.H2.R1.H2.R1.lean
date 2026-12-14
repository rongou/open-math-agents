import OMAReductions.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2
-- Credit: @Zauberio

/-!
# Stockmeyer–Wrathall Bounded-Alternation Quantified Circuit Reduction for `PH ⊈ Σ₂ᵖ`

We eliminate the abstract language quantifier `∃ L : DecisionProblem` from
`ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2` (`PH ⊈ Σ₂ᵖ`) by pinning the canonical
computable `Σ_k^p`-complete family of bounded-alternation quantified NAND circuits
`QCirc k : DecisionProblem` (Stockmeyer 1976; Wrathall 1976; Arora–Barak Theorem 5.11):

* On input `x : List Bool`, a leading unary run of `w - 1` `true` bits (terminated by
  `false`, so `w = (x.takeWhile id).length + 1 ≥ 1`) sets the binary wire-pointer width `w`,
  and the remaining bits `bits = x.drop w` encode `bits.length / (2 * w)` NAND gates of
  `2 * w` bits each over initial wires `false :: true :: vars`.
* For level `k : ℕ`, `QCirc k x` evaluates `∃ y₁ ∀ y₂ ⋯ Q_k y_k` over `k` alternating
  blocks of length `x.length` each via computable Boolean tree recursion (`anyBits`/`allBits`).

We split `PH ⊈ Σ₂ᵖ` into two independent hypotheses:
* `H1` (**Concrete `Σ_k^p` Membership**, provable): for every `k : ℕ`, `QCirc k ∈ Σ_k^p`
  (requiring only polynomial-time NAND circuit evaluation and outer-to-inner length-guard
  induction on `k`, without Cook–Levin).
* `H2` (**Concrete Bounded-Alternation QBF Separation**, open): there exists `k : ℕ` such
  that `QCirc k ∉ Σ₂ᵖ`. Since `QCirc k` is `Σ_k^p`-complete for every `k ≥ 1`, `H2` is
  equivalent to `PH ⊈ Σ₂ᵖ` (and to `Π₂ᵖ ⊈ Σ₂ᵖ`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1

open ComplexityTheory

/--
**H1 (`∀ k, QCirc k ∈ Σ_k^p`)**: for every alternation level `k : ℕ`, the concrete
`k`-alternating quantified NAND-circuit language `QCirc k` lies in the `k`-th existential
level `(ph k).1` of the Polynomial Hierarchy.
-/
def H1 : Prop :=
  let pair : List Bool → List Bool → List Bool := fun a b =>
    a.flatMap (fun bit => [true, bit]) ++ [false, false] ++ b
  let ph : ℕ → (DecisionProblem → Prop) × (DecisionProblem → Prop) :=
    Nat.rec (fun L => IsPolyTime L, fun L => IsPolyTime L) (fun _ ih =>
      (fun L => ∃ (p : Polynomial ℕ) (M : DecisionProblem), ih.2 M ∧ ∀ x : List Bool,
          L x = true ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ M (pair x y) = true,
       fun L => ∃ (p : Polynomial ℕ) (M : DecisionProblem), ih.1 M ∧ ∀ x : List Bool,
          L x = true ↔ ∀ y : List Bool, y.length ≤ p.eval x.length → M (pair x y) = true))
  let evalNAND : List Bool → List Bool → Bool := fun x vars =>
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: vars)
    wires.getLastD false
  let anyBits : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
  let allBits : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
  let quant : ℕ → Bool → ℕ → (List Bool → Bool) → Bool := fun k =>
    Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
      (fun _ _ f => f [])
      (fun _ ih ex m f =>
        if ex then anyBits m (fun y => ih false m (fun rest => f (y ++ rest)))
        else allBits m (fun y => ih true m (fun rest => f (y ++ rest)))) k
  ∀ k : ℕ, (ph k).1 (fun x => quant k true x.length (evalNAND x))

/--
**H2 (`∃ k, QCirc k ∉ Σ₂ᵖ`)**: there exists an alternation level `k : ℕ` for which the
concrete `k`-alternating quantified NAND-circuit language `QCirc k` does not lie in `Σ₂ᵖ`.
-/
def H2 : Prop :=
  let InSigma2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true
  let evalNAND : List Bool → List Bool → Bool := fun x vars =>
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: vars)
    wires.getLastD false
  let anyBits : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
  let allBits : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
  let quant : ℕ → Bool → ℕ → (List Bool → Bool) → Bool := fun k =>
    Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
      (fun _ _ f => f [])
      (fun _ ih ex m f =>
        if ex then anyBits m (fun y => ih false m (fun rest => f (y ++ rest)))
        else allBits m (fun y => ih true m (fun rest => f (y ++ rest)))) k
  ∃ k : ℕ, ¬ InSigma2 (fun x => quant k true x.length (evalNAND x))

/--
Instantiating the existential language in `PH ⊈ Σ₂ᵖ` with `QCirc k` directly reduces
`OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1.H2` to `H1` and `H2`.
-/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1.H2 := by
  intro hMem ⟨k, hNotSig2⟩
  exact ⟨k, _, hMem k, hNotSig2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1
