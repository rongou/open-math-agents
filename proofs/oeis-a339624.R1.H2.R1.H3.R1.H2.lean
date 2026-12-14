import OMAReductions.R_oeis_a339624_R1_H2_R1_H3_R1

-- Step oeis-a339624.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a339624.R1.H2.R1.H3.R1
-- Credit: @sashaMSU

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checked_band : ∀ i : Fin 24, ∀ j : Fin 18,
    ¬ OMA.S_oeis_a339624.Pal ((i.val + 2) ^ (j.val + 23)) := by
  unfold OMA.S_oeis_a339624.Pal
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H3_R1.H2 := by
  intro n k hn hnmax hk hkmax
  let i : Fin 24 := ⟨n - 2, by omega⟩
  let j : Fin 18 := ⟨k - 23, by omega⟩
  have hi : i.val + 2 = n := by dsimp [i]; omega
  have hj : j.val + 23 = k := by dsimp [j]; omega
  simpa only [hi, hj] using checked_band i j

