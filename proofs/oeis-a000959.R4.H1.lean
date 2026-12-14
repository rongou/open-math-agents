import OMAReductions.R_oeis_a000959_R4

/-!
A finite computation: the heads of Gilbreath's rows for `b 2` up to depth 200, checked by
kernel reduction (`decide +kernel`).
-/

namespace OMA.P_a000959R4H1F1h

open OMA.S_oeis_a000959

theorem heads : ∀ k < 201, 1 ≤ k → gilbreath (b 2) k 0 = 1 := by
  decide +kernel

theorem sol : OMA.R_oeis_a000959_R4.H1 := by
  intro k hk1 hk2
  exact heads k (by omega) hk1

end OMA.P_a000959R4H1F1h

theorem OMA.solution : OMA.R_oeis_a000959_R4.H1 := OMA.P_a000959R4H1F1h.sol
