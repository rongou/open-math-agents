import OMAStatements.S_arxiv_2202_12034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _ x
  dsimp only
  set Δ := OMA.S_arxiv_2202_12034.LatticeHull A
  constructor
  · rintro ⟨a, ha, b, hb, hab, hmin⟩
    let l : StrongDual ℝ (Fin n → ℝ) := ∑ i, (-(x i)) • ContinuousLinearMap.proj i
    have hl : ∀ z, l z = -(dotProduct z x) := by
      intro z
      simp [l, dotProduct, mul_comm]
    refine ⟨{y ∈ Δ | ∀ c ∈ Δ, dotProduct y x ≤ dotProduct c x}, ?_, ?_, ?_⟩
    · intro _
      refine ⟨l, ?_⟩
      ext y
      simp only [Set.mem_sep_iff, hl, neg_le_neg_iff]
    · intro hs
      exact hab (hs ⟨ha, fun c hc => (hmin c hc).1⟩ ⟨hb, fun c hc => (hmin c hc).2⟩)
    · intro y hy c hc
      exact hy.2 c hc
  · rintro ⟨F, hF, hns, hx⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hns
    exact ⟨a, hF.subset ha, b, hF.subset hb, hab, fun c hc => ⟨hx a ha c hc, hx b hb c hc⟩⟩
