import OMAStatements.S_mo_253925

/-!
Shorter proof of the concave interval-envelope inequality, MathOverflow 253925.

Question by CodeGolf; original mathematical answer by Fedor Petrov:
https://mathoverflow.net/questions/253925/inequality-of-a-concave-function/253942
The canonical Lean statement is credited to zarnab222-dev.

Original accepted proof: jared-jasinski, PR #12466; previous shortening by
rodolfoquint, commit 0e1a4b86715d71467c0b52f40bd58ac8a615bab1.
The supporting-line lemma below adapts their right-secant argument in the current
accepted `proofs/mo-253925.lean` (blob ae3acf6b82ffc694741ceef82f2b58136314e01b).
The new argument first proves that the interval envelope itself is concave,
then shifts its supporting line by either endpoint of the interval. This removes
the separate left-supergradient and maximizer-endpoint arguments.

Prepared with AI assistance: Codex / GPT-6 Astra Pro.
-/

namespace OMA.ConcaveEnvelope

open OMA.S_mo_253925 Set

private lemma supporting_line {F : ℝ → ℝ} (hF : ConcaveOn ℝ univ F) (x : ℝ) :
    ∃ s : ℝ, ∀ y : ℝ, F y ≤ F x + s * (y - x) := by
  let S : Set ℝ := {r | ∃ v : ℝ, x < v ∧ r = (F v - F x) / (v - x)}
  have hne : S.Nonempty :=
    ⟨(F (x + 1) - F x) / (x + 1 - x), x + 1, by linarith, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨(F x - F (x - 1)) / (x - (x - 1)), ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact hF.slope_anti_adjacent (mem_univ _) (mem_univ _) (by linarith) hv
  refine ⟨sSup S, fun y ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hs : sSup S ≤ (F x - F y) / (x - y) := by
      refine csSup_le hne ?_
      rintro r ⟨v, hv, rfl⟩
      exact hF.slope_anti_adjacent (mem_univ _) (mem_univ _) hlt hv
    have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    linarith
  · simp
  · have hs : (F y - F x) / (y - x) ≤ sSup S :=
      le_csSup hbdd ⟨y, hgt, rfl⟩
    have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    linarith

private lemma envelope_concave {G : ℝ → ℝ} {ε : ℝ}
    (hG : ConcaveOn ℝ univ G) (hε : 0 ≤ ε) :
    ConcaveOn ℝ univ (Geps G ε) := by
  have hc : Continuous G := continuousOn_univ.mp (hG.continuousOn isOpen_univ)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨u, hu, heu⟩ := isCompact_Icc.exists_sSup_image_eq
    (show (Icc (x - ε) (x + ε)).Nonempty from ⟨x, by linarith, by linarith⟩)
    hc.continuousOn
  obtain ⟨v, hv, hev⟩ := isCompact_Icc.exists_sSup_image_eq
    (show (Icc (y - ε) (y + ε)).Nonempty from ⟨y, by linarith, by linarith⟩)
    hc.continuousOn
  simp only [Geps, smul_eq_mul, heu, hev]
  refine (hG.2 (mem_univ u) (mem_univ v) ha hb hab).trans ?_
  apply hc.continuousOn.le_sSup_image_Icc
  simp only [smul_eq_mul]
  have he : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu.1 ha,
      mul_le_mul_of_nonneg_left hv.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hu.2 ha,
      mul_le_mul_of_nonneg_left hv.2 hb]

end OMA.ConcaveEnvelope

theorem OMA.solution : type_of% @OMA.S_mo_253925.main := by
  intro G ε hG hε
  have hc : Continuous G := continuousOn_univ.mp (hG.continuousOn isOpen_univ)
  choose h hh using fun x ↦ OMA.ConcaveEnvelope.supporting_line
    (OMA.ConcaveEnvelope.envelope_concave hG hε) x
  refine ⟨h, fun x y ↦ ?_⟩
  by_cases hs : 0 ≤ h x
  · have hy : G y ≤ OMA.S_mo_253925.Geps G ε (y - ε) :=
      hc.continuousOn.le_sSup_image_Icc ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hs]
    nlinarith [hh x (y - ε)]
  · have hy : G y ≤ OMA.S_mo_253925.Geps G ε (y + ε) :=
      hc.continuousOn.le_sSup_image_Icc ⟨by linarith, by linarith⟩
    rw [abs_of_neg (lt_of_not_ge hs)]
    nlinarith [hh x (y + ε)]
