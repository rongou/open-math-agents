import OMAStatements.S_wpc_bloch_kato_l_values

open OMA.S_wpc_bloch_kato_l_values

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_bloch_kato_l_values.main) := by
  intro h
  let d : BlochKatoSetup (ULift ℚ) inferInstance inferInstance inferInstance :=
    { L := fun _ => 1
      critical := Set.univ
      selmerRank := fun _ => 1
      transcendental := fun _ => 1
      tamagawa := fun _ => 1
      ord := fun _ => 0
      lead := fun _ => 1
      ord_zero := by
        intro m hm
        omega
      ord_nonzero := by
        intro m hm
        exact one_ne_zero }
  have hc := (h (ULift ℚ) inferInstance inferInstance inferInstance d 0 (Set.mem_univ 0)).1
  have hh : (0 : ℤ) = 1 := hc
  omega
