import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3
import Mathlib

/-!
# De Morgan Karp Reduction from 3-DNF-TAUT (`coNP`-complete) to 3-UNSAT (`ComplexityTheory.NP_ne_coNP.R3.H2`)

Reduces `OMA.R_ComplexityTheory_NP_ne_coNP_R3.H2` (explicit signed-unary 3-SAT is not in `coNP`)
to the canonical `coNP`-complete tautology problem `3-DNF-TAUT ∉ NP` via De Morgan duality:

* `H1` (**Polynomial-Time De Morgan Reduction `3-DNF-TAUT ≤ₚ 3-UNSAT`**): there is a
  length-non-increasing map `g : List Bool → List Bool` (flipping every literal polarity bit of a
  valid signed-unary 3-DNF formula, and mapping invalid encodings to the satisfiable empty 3-CNF
  `[]`) such that for every polynomial `p` and poly-time verifier `V`, the bounded pullback
  `V'(y, w) = decide (w.length ≤ p.eval (g y).length) && V (g y, w)` is computable in polynomial
  time, and `y ∈ 3-DNF-TAUT ↔ g y ∉ 3-SAT`.
* `H2` (**3-DNF Tautology Hardness**): explicit signed-unary `3-DNF-TAUT` is not in `NP`.
* `main`: Chains `H1` and `H2` to deduce `3-SAT ∉ coNP`.
-/

-- Reduction ComplexityTheory.NP_ne_coNP.R3.H2.R1 of step ComplexityTheory.NP_ne_coNP.R3.H2
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1

open ComplexityTheory

/-- Polynomial-time De Morgan Karp reduction from explicit signed-unary `3-DNF-TAUT` to the
complement of explicit signed-unary `3-SAT`, together with polynomial-time verifier pullback. -/
def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length+1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  ∃ g : List Bool → List Bool,
    (∀ y, (g y).length ≤ y.length) ∧
    (∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool), IsPolyTime V →
      ∃ V' : (List Bool × List Bool) → Bool, IsPolyTime V' ∧
        ∀ y w, V' (y, w) = (decide (w.length ≤ p.eval (g y).length) && V (g y, w))) ∧
    (∀ y, D y = true ↔ L (g y) = false)

/-- Explicit signed-unary `3-DNF-TAUT` is not in `NP`. -/
def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more => bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits; let (b,rest) ← lit rest; let (c,rest) ← lit rest; some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ prev bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits; let cs ← prev rest; some (c::cs))
  let D := fun (y : List Bool) =>
    @decide (∀ w : List Bool, w.length = y.length+1 →
      (match formula y.length y with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
  D ∉ NP

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R3.H2 := by
  rintro ⟨g, hlen, hpull, hequiv⟩ hnotNP hcoNP
  obtain ⟨p, V, hV_poly, hV_spec⟩ := hcoNP
  obtain ⟨V', hV'_poly, hV'_eq⟩ := hpull p V hV_poly
  have eval_mono : ∀ (q : Polynomial ℕ) {a b : ℕ}, a ≤ b → q.eval a ≤ q.eval b := by
    intro q a b hab
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)
  apply hnotNP
  refine ⟨p, V', hV'_poly, fun y => ?_⟩
  have hspec := hV_spec (g y)
  have hcb : ∀ b : Bool, (bᶜ = true) ↔ b = false := fun b => by cases b <;> decide
  rw [Pi.compl_apply, hcb] at hspec
  refine (hequiv y).trans (hspec.trans ?_)
  constructor
  · rintro ⟨w, hw_le, hwV⟩
    refine ⟨w, le_trans hw_le (eval_mono p (hlen y)), ?_⟩
    rw [hV'_eq, decide_eq_true hw_le, Bool.true_and, hwV]
  · rintro ⟨w, _, hwV'⟩
    rw [hV'_eq, Bool.and_eq_true, decide_eq_true_eq] at hwV'
    exact ⟨w, hwV'.1, hwV'.2⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R1
