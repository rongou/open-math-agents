import OMAStatements.S_mo_38356

/-!
# Special-case reduction for unboundedness of Mordell–Weil ranks over `ℚ` (MO 38356)

Credit: @bigdegenenergy

We decompose the unboundedness of Mordell–Weil ranks of elliptic curves over `ℚ` into two
independent, substantive hypotheses:
* `H1` (substantive special case `B = 2`): there exists an elliptic curve over `ℚ` whose
  Mordell–Weil rank is at least `2` (concretely realized by `y^2 = x^3 + 24x^2 + 119x` with
  `ℤ`-linearly independent rational points `(-68/9, 170/27)` and `(7/9, 280/27)`).
* `H2` (complementary open remainder, rank-increment step above `2`): no natural number `B ≥ 2`
  caps the Mordell–Weil ranks of elliptic curves over `ℚ`, i.e., whenever some elliptic curve over
  `ℚ` has Mordell–Weil rank at least `B` (with `2 ≤ B`), there exists an elliptic curve over `ℚ`
  whose Mordell–Weil rank is at least `B + 1`.

Combining `H1` and `H2`:
1. For `B ≤ 2`, monotonicity `(B : Cardinal) ≤ (2 : Cardinal)` applied to `H1` yields an elliptic
   curve over `ℚ` of Mordell–Weil rank at least `B`.
2. For `B ≥ 2`, `Nat.le_induction` starting from `H1` at `B = 2` and applying `H2` at each step
   yields an elliptic curve over `ℚ` of Mordell–Weil rank at least `B`.
-/

namespace OMA.R_mo_38356_R1

/-- Substantive special case (`B = 2`): there exists an elliptic curve over `ℚ` whose
Mordell–Weil group has rank at least `2`. -/
def H1 : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
    (2 : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

/-- Complementary open remainder (`B ≥ 2` unboundedness step): for every `B ≥ 2`, if there exists
an elliptic curve over `ℚ` of Mordell–Weil rank at least `B`, then there exists an elliptic curve
over `ℚ` of Mordell–Weil rank at least `B + 1`. -/
def H2 : Prop :=
  ∀ B : ℕ, 2 ≤ B →
    (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

/-- Every bound `B ≤ 2` is realized by the rank-`≥ 2` elliptic curve from `H1`. -/
lemma exists_mordellWeilRank_ge_of_le_two (h1 : H1) {B : ℕ} (hB : B ≤ 2) :
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h := by
  rcases h1 with ⟨E, hE, hr⟩
  refine ⟨E, hE, le_trans ?_ hr⟩
  exact mod_cast hB

/-- Every bound `B ≥ 2` is realized by induction from `H1` using the upward step `H2`. -/
lemma exists_mordellWeilRank_ge_of_two_le (h1 : H1) (h2 : H2) :
    ∀ B : ℕ, 2 ≤ B →
      ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
        (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h := by
  refine Nat.le_induction ?_ ?_
  · simpa [H1] using h1
  · intro B hB ih
    exact h2 B hB ih

theorem main : H1 → H2 → type_of% @OMA.S_mo_38356.main := by
  intro h1 h2 B
  rcases le_or_gt B 2 with hB | hB
  · exact exists_mordellWeilRank_ge_of_le_two h1 hB
  · exact exists_mordellWeilRank_ge_of_two_le h1 h2 B (Nat.le_of_lt hB)

end OMA.R_mo_38356_R1
