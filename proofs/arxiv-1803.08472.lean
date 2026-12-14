import OMAStatements.S_arxiv_1803_08472
import Mathlib

open Set OMA.S_arxiv_1803_08472
private def region : Set (ℝ × ℝ) := {p | 3*p.1+2*p.2 ≥ 6 ∧ 4*p.1+p.2 ≤ 8 ∧ p.2-p.1 ≤ 3}
private lemma bounds {p} (h : p ∈ triangle) : p ∈ region := by
  apply mem_convexHull_iff.mp h region _ _
  · intro x hx
    simp [vertices] at hx
    rcases hx with rfl|rfl|rfl <;> norm_num [region]
  · rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb hab
    change 6 ≤ 3*(a*x.1+b*y.1)+2*(a*x.2+b*y.2) ∧ 4*(a*x.1+b*y.1)+(a*x.2+b*y.2) ≤ 8 ∧ (a*x.2+b*y.2)-(a*x.1+b*y.1) ≤ 3
    constructor
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy)]
    constructor
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx'),mul_nonneg hb (sub_nonneg.mpr hy')]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx''),mul_nonneg hb (sub_nonneg.mpr hy'')]
private lemma inside (x y : ℝ) (h : (x,y) ∈ region) : (x,y) ∈ triangle := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  change (x,y) ∈ convexHull ℝ vertices
  rw [convexHull_eq]
  refine ⟨Fin 3, Finset.univ, ![(8-4*x-y)/5,(3*x+2*y-6)/5,(3+x-y)/5], ![(0,3),(1,4),(2,0)], ?_, ?_, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i hi; fin_cases i <;> simp [vertices]
  · ext <;> simp [Finset.centerMass, Fin.sum_univ_three] <;> ring_nf <;> norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  constructor <;> ext d <;> constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    obtain ⟨h₁,h₂,h₃⟩ := bounds h
    change y-x = _ at e
    constructor
    · exact_mod_cast (show (-2:ℝ) ≤ (d:ℝ) by linarith  )
    · exact_mod_cast (show (d:ℝ) ≤ 3 by linarith)
  · rintro ⟨hl,hu⟩
    have l : (-2:ℝ) ≤ d := by exact_mod_cast hl
    have u : (d:ℝ) ≤ 3 := by exact_mod_cast hu
    refine ⟨((6-2*d)/5,(6+3*d)/5), inside _ _ ?_, ?_⟩
    · simp only [region, mem_setOf_eq, Prod.fst, Prod.snd]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · dsimp; ring
  · rintro ⟨x,y,h,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := bounds h
    dsimp at h₁ h₂ h₃
    norm_cast at h₁ h₂ h₃
    simp; omega
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨2,0,inside _ _ (by norm_num [region]),by decide⟩
    · exact ⟨1,2,inside _ _ (by norm_num [region]),by decide⟩
    · exact ⟨1,3,inside _ _ (by norm_num [region]),by decide⟩
    · exact ⟨0,3,inside _ _ (by norm_num [region]),by decide⟩
