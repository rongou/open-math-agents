import OMAReductions.R_oeis_a339624_R1_H2_R1_H2_R1

-- Step oeis-a339624.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a339624.R1.H2.R1.H2.R1
-- Credit: @AaronChapman

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checked_band : ∀ i : Fin 15, ∀ j : Fin 20,
    ¬ OMA.S_oeis_a339624.Pal ((i.val + 26) ^ (j.val + 21)) := by
  unfold OMA.S_oeis_a339624.Pal
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H2_R1.H2 := by
  intro n k hn0 hn1 hk0 hk1
  let i : Fin 15 := ⟨n - 26, by omega⟩
  let j : Fin 20 := ⟨k - 21, by omega⟩
  have hi : i.val + 26 = n := by dsimp [i]; omega
  have hj : j.val + 21 = k := by dsimp [j]; omega
  simpa only [hi, hj] using checked_band i j