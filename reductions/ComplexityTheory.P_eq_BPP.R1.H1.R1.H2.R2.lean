import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1

/-!
# Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2:
identity-randomness padding collapse

Collapses PRG fooling over all nonconstant randomness polynomials (`0 < p.natDegree`)
directly to strictly identity-length randomness (`|r| = |x|`, eliminating `p`).
`H1` proves the padding collapse; `H2` is the identity-length PRG core.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2

/-- Identity-length PRG fooling (`|r| = |x|`) implies PRG fooling for every growing
randomness polynomial `p` (`0 < p.natDegree`) via deterministic input padding. -/
def H1 : Prop :=
  (∀ (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin x.length → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ x.length| < (1 : ℚ) / 6) →
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    0 < p.natDegree →
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

/-- Pseudorandom generators fooling all polynomial-time predicates using strictly
identity-length randomness (`|r| = |x|`). -/
def H2 : Prop :=
  ∀ (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin x.length → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ x.length| < (1 : ℚ) / 6

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2
