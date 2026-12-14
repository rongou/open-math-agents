import OMAStatements.S_mo_50661

/-!
# Reduction of MathOverflow 50661 (unboundedness of integral points on elliptic curves)

-- Credit: @bigdegenenergy

We decompose the unboundedness question for integral points on globally minimal elliptic curves
over `ℚ` into two logically independent hypotheses whose conjunction is equivalent to the target:

* `H1` (substantive classical threshold `N = 4`): there exists a globally minimal Weierstrass curve
  over `ℚ` whose set of integral points is finite and has cardinality at least `4`. This is
  provable unconditionally via Euler's determination of all integral points `(2, ±2), (5, ±11)` on
  the Mordell curve `y² = x³ - 4` (`Δ = -6912`, which is 12th-power-free).
* `H2` (complementary open strict-growth step above threshold `4`): for every globally minimal
  Weierstrass curve `W` over `ℚ` with finitely many integral points and at least `4` integral
  points, there exists a globally minimal Weierstrass curve `W'` over `ℚ` with finitely many
  integral points and strictly more integral points than `W`.

Starting from the threshold curve given by `H1`, iterating the strict-growth step `H2` by induction
produces globally minimal elliptic curves over `ℚ` with at least `k + 4` (and hence at least `k`)
finitely many integral points for every `k : ℕ`.
-/

namespace OMA.R_mo_50661_R1

/-- Substantive classical threshold (`4` integral points): there exists a globally minimal
Weierstrass curve over `ℚ` whose set of integral points is finite and has cardinality at least
`4`. -/
def H1 : Prop :=
  ∃ W : WeierstrassCurve ℚ, OMA.S_mo_50661.IsGlobalMinimal W ∧
    4 ≤ (OMA.S_mo_50661.integralPoints W).ncard ∧ (OMA.S_mo_50661.integralPoints W).Finite

/-- Complementary open strict-growth step above threshold `4`: every globally minimal Weierstrass
curve over `ℚ` with finitely many integral points and at least `4` integral points is exceeded in
integral point count by another globally minimal Weierstrass curve over `ℚ` with finitely many
integral points. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℚ,
    OMA.S_mo_50661.IsGlobalMinimal W →
    4 ≤ (OMA.S_mo_50661.integralPoints W).ncard →
    (OMA.S_mo_50661.integralPoints W).Finite →
    ∃ W' : WeierstrassCurve ℚ, OMA.S_mo_50661.IsGlobalMinimal W' ∧
      (OMA.S_mo_50661.integralPoints W).ncard < (OMA.S_mo_50661.integralPoints W').ncard ∧
      (OMA.S_mo_50661.integralPoints W').Finite

lemma exists_ncard_ge_add_four (h1 : H1) (h2 : H2) :
    ∀ k : ℕ, ∃ W : WeierstrassCurve ℚ, OMA.S_mo_50661.IsGlobalMinimal W ∧
      k + 4 ≤ (OMA.S_mo_50661.integralPoints W).ncard ∧
      (OMA.S_mo_50661.integralPoints W).Finite
  | 0 => by
      simpa [H1] using h1
  | k + 1 => by
      obtain ⟨W, hmin, hcard, hfin⟩ := exists_ncard_ge_add_four h1 h2 k
      have h4 : 4 ≤ (OMA.S_mo_50661.integralPoints W).ncard := by omega
      obtain ⟨W', hmin', hlt, hfin'⟩ := h2 W hmin h4 hfin
      exact ⟨W', hmin', by omega, hfin'⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_50661.main := by
  intro h1 h2 N
  obtain ⟨W, hmin, hcard, hfin⟩ := exists_ncard_ge_add_four h1 h2 N
  exact ⟨W, hmin, by omega, hfin⟩

end OMA.R_mo_50661_R1
