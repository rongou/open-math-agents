import OMAStatements.S_mo_426102

/-!
Reduction R1 for mo-426102 (exponent pairs from (0,1) via the A and B processes).
Credit: @bigdegenenergy.

H1 (provable now): for each r ∈ {1,2,3,4} some reachable pair (k,l) has k ≠ 0 and
l/k = r exactly. Explicit witnesses, with s = B(0,1) = (1/2,1/2):
  r = 1 : s = (1/2,1/2)
  r = 4 : A s = (1/6,2/3)
  r = 2 : B A A s = (2/7,4/7)
  r = 3 : B A B A A B A A s = (11/53,33/53)
H2 (open remainder): the approximation statement for every r ≥ 5.
Combination: split on r ≤ 4. If r ≤ 4, H1 gives an exact witness, so |l/k - r| = 0 < ε.
Otherwise use H2.
-/

namespace OMA.R_mo_426102_R1

def H1 : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ 4 →
    ∃ p : ℝ × ℝ,
      Relation.ReflTransGen
        (fun x y : ℝ × ℝ => y = OMA.S_mo_426102.aProcess x ∨ y = OMA.S_mo_426102.bProcess x)
        (0, 1) p ∧
      p.1 ≠ 0 ∧ p.2 / p.1 = (r : ℝ)

def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ p : ℝ × ℝ,
      Relation.ReflTransGen
        (fun x y : ℝ × ℝ => y = OMA.S_mo_426102.aProcess x ∨ y = OMA.S_mo_426102.bProcess x)
        (0, 1) p ∧
      p.1 ≠ 0 ∧ |p.2 / p.1 - (r : ℝ)| < ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_426102.main := by
  intro h1 h2 r hr ε hε
  by_cases hle : r ≤ 4
  · obtain ⟨p, hp, h0, heq⟩ := h1 r hr hle
    refine ⟨p, hp, h0, ?_⟩
    rw [heq, sub_self, abs_zero]
    exact hε
  · exact h2 r (by omega) ε hε

end OMA.R_mo_426102_R1
