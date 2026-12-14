import OMAReductions.R_oeis_a113604_R1

/-! Every starting value at most 200 outside the multiples of three reaches
a prime in at most fourteen applications of the digit-sum map.
@ruxiao also outlined this bounded-iterate approach in desk note #949316. -/

open OMA.S_oeis_a113604

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem bounded_hitting_time :
    ∀ n : Fin 201, 0 < n.val → ¬ 3 ∣ n.val → ∃ j : Fin 15, (f^[j.val] n.val).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hn hpos hv
  by_contra h
  obtain ⟨j, hj⟩ := bounded_hitting_time ⟨n, by omega⟩ hpos h
  exact hv j.val hj
