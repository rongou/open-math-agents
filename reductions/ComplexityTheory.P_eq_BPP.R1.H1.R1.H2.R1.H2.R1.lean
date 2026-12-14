import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1

/-!
Randomness Padding Collapse for PRGs:
PRG fooling for arbitrary superlinear polynomial randomness length `p` (`2 ≤ p.natDegree`)
reduces to PRG fooling for linear randomness length (`p.natDegree = 1`, specifically `Polynomial.X`)
by padding input `x` into `delimit x ++ List.replicate (p.eval x.length) false`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    p.natDegree = 1 →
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
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6) →
  (∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    2 ≤ p.natDegree →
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
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6)

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    p.natDegree = 1 →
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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1
