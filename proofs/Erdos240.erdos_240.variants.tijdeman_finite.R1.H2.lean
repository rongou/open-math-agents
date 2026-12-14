import OMAReductions.R_Erdos240_erdos_240_variants_tijdeman_finite_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H2 := by
  intro P _ ⟨q, hq⟩ h
  have hinf : (Set.ofPred (· ∈ Erdos675.composedOf P)).Infinite :=
    Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (h hq).two_le) fun k => ⟨pow_pos (h hq).pos k, fun r hr hd => by rwa [(Nat.prime_dvd_prime_iff_eq hr (h hq)).1 (hr.dvd_of_dvd_pow hd)]⟩
  have hm := Nat.nth_mem_of_infinite hinf
  refine ⟨Nat.nth_strictMono hinf, hm, fun p hp i => not_lt.1 fun hl => not_le.2 (lt_mul_of_one_lt_left (hm i).1 (h hp).one_lt) (Nat.le_nth_of_lt_nth_succ hl ⟨mul_pos (h hp).pos (hm i).1, fun r hr hd => (hr.dvd_mul.1 hd).elim (fun hd => by rwa [(Nat.prime_dvd_prime_iff_eq hr (h hp)).1 hd]) ((hm i).2 r hr)⟩)⟩
