import OMAStatements.S_arxiv_2205_08197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 _ _
  have key : ∀ u v : ℤ, 3 * (10 * v - 5 * e₅ - 2 * e₆) ^ 2 -
      (-390 * u + 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆) ^ 2 =
      390 * OMA.S_arxiv_2205_08197.linking u v e₃ e₄ e₅ e₆ - 364 := by
    intro u v
    unfold OMA.S_arxiv_2205_08197.linking OMA.S_arxiv_2205_08197.shift
    linear_combination (-130) * h3 + 39 * h4 + (-195) * h5 + (-78) * h6
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hch, hl, hX, hY⟩, -⟩
    dsimp only at hch hl hX hY
    have hv : (X + 5 * e₅ + 2 * e₆) / 10 = v := by omega
    have hu : (300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y) / 390 = u := by omega
    dsimp only
    rw [hv, hu]
    refine ⟨?_, ⟨v, by omega⟩, ⟨u, by omega⟩, hch⟩
    have hk := key u v
    rw [hl, ← hX, ← hY] at hk
    linarith
  · intro h
    dsimp only at h
    obtain ⟨hP, ⟨v, hv⟩, hd2, hch⟩ := h
    have hv' : (X + 5 * e₅ + 2 * e₆) / 10 = v := by omega
    rw [hv'] at hd2 hch
    obtain ⟨u, hu⟩ := hd2
    have hu' : (300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y) / 390 = u := by omega
    rw [hu'] at hch
    have hX : X = 10 * v - 5 * e₅ - 2 * e₆ := by omega
    have hY : Y = -390 * u + 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ := by omega
    refine ⟨(u, v), ⟨hch, ?_, hX, hY⟩, ?_⟩
    · have hk := key u v
      rw [← hX, ← hY] at hk
      show OMA.S_arxiv_2205_08197.linking u v e₃ e₄ e₅ e₆ = 1 - 4 * n
      linarith
    · rintro ⟨u', v'⟩ ⟨-, -, hX', hY'⟩
      dsimp only at hX' hY'
      have e1 : v' = v := by omega
      have e2 : u' = u := by omega
      rw [e1, e2]
