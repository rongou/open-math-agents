import OMAReductions.R_opg_p_vs_np_R1
import Mathlib

/-! The language `L` is in NP with witness bound `X^d + d`: witnesses of exact length `|x|^d + d`
satisfy the bound, and conversely every accepted witness has exactly that length. Since `L` is not
decidable in polynomial time, `L ∈ NPClass \ PClass`. -/

open OMA.S_opg_p_vs_np in
theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hEq
  have hNP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, by simp [hw], hRw⟩
    · rintro ⟨w, _, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← hEq] at hNP
  exact hnot hNP
