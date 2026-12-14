import OMAStatements.S_mo_140203

namespace OMA.P_mo_140203

open OMA.S_mo_140203

/-! ### Elementary `Rat` positivity helpers -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  cases @Rat.le_total 0 x with
  | inl hx => exact Rat.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hmul

private theorem rat_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  cases @Rat.le_total 0 x with
  | inl hle =>
    have hpos : 0 < x := by grind
    exact Rat.mul_pos hpos hpos
  | inr hle =>
    have hnpos : 0 < -x := by grind
    have hmul : 0 < (-x) * (-x) := Rat.mul_pos hnpos hnpos
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hmul

/-! ### Part 1: Degree obstruction and symplectic tangency -/

private theorem degree_and_symplectic_basics :
    (∀ n : Nat, 2 ≤ n → 2 < 2 * n) ∧
    (∀ u v : Rat × Rat, omega2 u v = -omega2 v u ∧ omega2 u u = 0) ∧
    (∀ u v : Rat × Rat × Rat × Rat, omega4 u v = -omega4 v u ∧ omega4 u u = 0) ∧
    (∀ g : Rat × Rat, dot2 g (sympJ g) = 0) := by
  refine ⟨fun n hn => by omega, ?_, ?_, ?_⟩
  · intro u v
    unfold omega2
    constructor <;> grind
  · intro u v
    unfold omega4
    constructor <;> grind
  · intro g
    unfold dot2 sympJ
    grind

/-! ### Part 2: Gel'fand–Leray normalization and coarea rescaling -/

private theorem gelfand_leray_pairings (g : Rat × Rat) (hg : 0 < sqNorm2 g) :
    dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
  have hne : sqNorm2 g ≠ 0 := by grind
  unfold sqNorm2 dot2 at hne
  constructor
  · unfold dualNormal sqNorm2 dot2
    grind
  · unfold gelfandLeray omega2 dualNormal sympJ sqNorm2 dot2
    grind

private theorem coarea_rescaling :
    ∀ dSigma dE norm c : Rat, 0 < norm → 0 < c →
      (dSigma / norm) * dE = dSigma * (dE / norm) ∧
      (dSigma / (c * norm)) * (c * dE) = (dSigma / norm) * dE := by
  intro dSigma dE norm c hnorm hc
  have hn : norm ≠ 0 := by grind
  have hc0 : c ≠ 0 := by grind
  have hcn : c * norm ≠ 0 := by grind
  constructor <;> grind

/-! ### Part 3: Anisotropic harmonic oscillator witness -/

private theorem osc_grad_norm_pos {a b q p : Rat} (ha : 0 < a) (hb : 0 < b)
    (hqp : q ≠ 0 ∨ p ≠ 0) : 0 < sqNorm2 (oscGrad a b q p) := by
  unfold sqNorm2 dot2 oscGrad
  cases hqp with
  | inl hq =>
    have haq : a * q ≠ 0 := by grind
    have h1 : 0 < (a * q) * (a * q) := rat_sq_pos haq
    have h2 : 0 ≤ (b * p) * (b * p) := rat_sq_nonneg (b * p)
    grind
  | inr hp =>
    have hbp : b * p ≠ 0 := by grind
    have h1 : 0 ≤ (a * q) * (a * q) := rat_sq_nonneg (a * q)
    have h2 : 0 < (b * p) * (b * p) := rat_sq_pos hbp
    grind

private theorem anisotropic_oscillator_witness :
    (∀ a b q p : Rat, 0 < a → 0 < b → (q ≠ 0 ∨ p ≠ 0) →
      0 < sqNorm2 (oscGrad a b q p) ∧
      dot2 (oscGrad a b q p) (sympJ (oscGrad a b q p)) = 0 ∧
      gelfandLeray (oscGrad a b q p) (sympJ (oscGrad a b q p)) = -1) ∧
    (oscH 1 4 2 0 = 2 ∧ oscH 1 4 0 1 = 2 ∧
     sqNorm2 (oscGrad 1 4 2 0) = 4 ∧ sqNorm2 (oscGrad 1 4 0 1) = 16 ∧
     gelfandLeray (oscGrad 1 4 2 0) (sympJ (oscGrad 1 4 2 0)) = -1 ∧
     gelfandLeray (oscGrad 1 4 0 1) (sympJ (oscGrad 1 4 0 1)) = -1) := by
  constructor
  · intro a b q p ha hb hqp
    have hpos : 0 < sqNorm2 (oscGrad a b q p) := osc_grad_norm_pos ha hb hqp
    refine ⟨hpos, ?_, (gelfand_leray_pairings (oscGrad a b q p) hpos).2⟩
    unfold dot2 sympJ oscGrad
    grind
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold oscH; grind
    · unfold oscH; grind
    · unfold sqNorm2 dot2 oscGrad; grind
    · unfold sqNorm2 dot2 oscGrad; grind
    · unfold gelfandLeray omega2 dualNormal sympJ sqNorm2 dot2 oscGrad; grind
    · unfold gelfandLeray omega2 dualNormal sympJ sqNorm2 dot2 oscGrad; grind

end OMA.P_mo_140203

open OMA.S_mo_140203 OMA.P_mo_140203 in
theorem OMA.solution : type_of% @OMA.S_mo_140203.main :=
  ⟨degree_and_symplectic_basics,
   ⟨gelfand_leray_pairings, coarea_rescaling⟩,
   anisotropic_oscillator_witness⟩
