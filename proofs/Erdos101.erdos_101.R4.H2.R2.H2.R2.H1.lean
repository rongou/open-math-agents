import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! A degree-bounded cover of a polynomial zero set by irreducible factors. -/

open MvPolynomial

private lemma factor_cover (F : MvPolynomial (Fin 2) ℝ) (hn : F ≠ 0)
    (hp : 0 < F.totalDegree) :
    ∃ s : Finset (MvPolynomial (Fin 2) ℝ), s.Nonempty ∧ s.card ≤ F.totalDegree ∧
      (∀ g ∈ s, Irreducible g ∧ g.totalDegree ≤ F.totalDegree) ∧
      ∀ x : Fin 2 → ℝ, eval x F = 0 → ∃ g ∈ s, eval x g = 0 := by
  classical
  have nu : ¬ IsUnit F := fun h =>
    (Nat.ne_of_gt hp) (isUnit_iff_totalDegree_of_isReduced.mp h).2
  rcases irreducible_or_factor nu with hi | ⟨a, b, ha, hb, hab⟩
  · exact ⟨{F}, by simp, by simp only [Finset.card_singleton]; omega, by simpa using hi,
      fun x hx => ⟨F, by simp, hx⟩⟩
  have nz := mul_ne_zero_iff.mp (hab ▸ hn : a * b ≠ 0)
  have pos (g : MvPolynomial (Fin 2) ℝ) (hg : g ≠ 0) (hu : ¬ IsUnit g) :
      0 < g.totalDegree := by
    by_contra! hz
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have hc : g.coeff 0 ≠ 0 := fun h => hg (by simpa [h] using he)
    exact hu (isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hc, Nat.eq_zero_of_le_zero hz⟩)
  have da := pos a nz.1 ha
  have db := pos b nz.2 hb
  have deg : F.totalDegree = a.totalDegree + b.totalDegree := by
    rw [hab, totalDegree_mul_of_isDomain nz.1 nz.2]
  obtain ⟨s, hs, cs, gs, rs⟩ := factor_cover a nz.1 da
  obtain ⟨t, ht, ct, gt, rt⟩ := factor_cover b nz.2 db
  refine ⟨s ∪ t, hs.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (deg ▸ Nat.add_le_add cs ct)
  · intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · exact ⟨(gs g h).1, (gs g h).2.trans (by omega)⟩
    · exact ⟨(gt g h).1, (gt g h).2.trans (by omega)⟩
  · intro x hx
    rw [hab, map_mul, mul_eq_zero] at hx
    rcases hx with h | h
    · obtain ⟨g, hg, hr⟩ := rs x h
      exact ⟨g, Finset.mem_union_left _ hg, hr⟩
    · obtain ⟨g, hg, hr⟩ := rt x h
      exact ⟨g, Finset.mem_union_right _ hg, hr⟩
termination_by F.totalDegree
decreasing_by all_goals omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2.H1 := by
  classical
  intro d F hn hp hd
  obtain ⟨s, ⟨g, hg⟩, hc, hs, hr⟩ := factor_cover F hn hp
  let e := s.equivFin
  let pick (i : Fin (d + 1)) : ↥s :=
    if h : i.val < s.card then e.symm ⟨i.val, h⟩ else ⟨g, hg⟩
  refine ⟨fun i => (pick i).val, fun i =>
    ⟨(hs _ (pick i).property).1, (hs _ (pick i).property).2.trans hd⟩, ?_⟩
  intro p h
  obtain ⟨q, hq, hz⟩ := hr _ h
  let j := e ⟨q, hq⟩
  refine ⟨⟨j.val, by have := j.isLt; omega⟩, ?_⟩
  simpa [pick, j.isLt, j] using hz
