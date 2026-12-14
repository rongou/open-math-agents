import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.NP_ne_coNP.R3 of NP ≠ coNP
-- Credit: @Sy-Zhang
-- The language and its verifier are those of reduction ComplexityTheory.P_ne_NP.R1.H2.R2 (credit @NotoriousPyro).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.lean

/-!
# NP ≠ coNP from one fixed language: explicit 3-SAT is not in coNP

This reduction moves the target onto the explicit signed-unary 3-SAT language that the
`P ≠ NP` tree already uses (reduction `ComplexityTheory.P_ne_NP.R1.H2.R2` by @NotoriousPyro):
an input is a list of clauses of three signed literals, a literal is its polarity followed by
the unary index of its variable, a witness is an assignment of length `x.length + 1`, and
`L x = true` exactly when some witness satisfies every clause.

* `H1`: the verifier `R` runs in polynomial time. This is word for word the statement of the
  step `ComplexityTheory.P_ne_NP.R1.H2.R2.H1`, which is proved on main (by @Zauberio).
* `H2`: `L ∉ coNP`. This is the open part.

`main` is short: `H1` puts `L` in `NP` with witness bound `X + 1`, so `NP = coNP` would put
`L` in `coNP`.

How strong is `H2`? It implies the target by `main`. Conversely, once Cook-Levin is available
for this encoding (every `NP` language reduces to `L` in polynomial time), the target implies
`H2`, because `NP` is closed under polynomial-time many-one reductions. That closure and the
resulting implication are kernel-checked in the proof file of `H1`; Cook-Levin itself is not
formalized here. So this is a restatement of the target about one concrete language, not
progress on it. Its use: lower bounds for restricted proof systems are statements about
unsatisfiable formulas, and they now have a fixed language in this tree to attach to; and the
same language carries the open step `¬ IsPolyTime L` of the `P ≠ NP` tree, which `H2` implies.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R3

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  IsPolyTime R

def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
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
  L ∉ coNP

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  intro hverify hhard eq
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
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
  have hNP : L ∈ NP := by
    refine ⟨Polynomial.X + 1, R, hverify, fun x => ?_⟩
    simp only [L, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hR⟩
      exact ⟨w, by simp [hw], hR⟩
    · rintro ⟨w, -, hR⟩
      have hle : w.length = x.length+1 := by
        change (decide (w.length = x.length+1) && _) = true at hR
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
        exact hR.1
      exact ⟨w, hle, hR⟩
  exact hhard (eq ▸ hNP)

end OMA.R_ComplexityTheory_NP_ne_coNP_R3
