import OMAStatements.S_arxiv_2211_00570

open OMA.S_arxiv_2211_00570

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r _ n
  have hn : n ≠ 0 := by
    change ((2 * r + 1 : ℕ) : ℂ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero (2 * r)
  constructor
  · intro τ
    funext p q
    simp only [meridian, thetaSection, ← Complex.exp_add]
    congr 1
    field_simp [hn]
    ring
  · intro f p q
    simp only [meridian, longitude, ← mul_assoc, ← Complex.exp_add]
    congr 2
    field_simp [hn]
    ring
