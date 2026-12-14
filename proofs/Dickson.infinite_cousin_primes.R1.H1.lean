import OMAReductions.R_Dickson_infinite_cousin_primes_R1

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := fun h =>
  Set.infinite_coe_iff.2 <| Set.infinite_of_forall_exists_gt fun N =>
    have ⟨k, _, _, h1, h5⟩ := h (N + 1)
    ⟨6 * k + 1, ⟨Nat.prime_iff.1 h1, Nat.prime_iff.1 h5⟩, by omega⟩
