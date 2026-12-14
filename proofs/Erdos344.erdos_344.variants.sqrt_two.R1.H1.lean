import OMAReductions.R_Erdos344_erdos_344_variants_sqrt_two_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos344_erdos_344_variants_sqrt_two_R1.H1 := by
  classical
  intro A hA
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  have sq (M) (h : N ≤ M) : 2 * M ≤ (A ∩ Set.Icc 1 M).ncard ^ 2 := by exact_mod_cast (Real.sqrt_le_iff.1 (hN M h)).2
  set p : ℕ → Prop := fun n => n ∈ A ∧ 0 < n
  have hinf : (Set.ofPred p).Infinite := fun hf => by
    have := Nat.pow_le_pow_left (Set.ncard_le_ncard (s := A ∩ Set.Icc 1 (N + (Set.ofPred p).ncard ^ 2 + 1)) (t := Set.ofPred p) (fun x hx => ⟨hx.1, hx.2.1⟩) hf) 2
    have := sq (N + (Set.ofPred p).ncard ^ 2 + 1) (by omega)
    omega
  have hm := Nat.nth_mem_of_infinite hinf
  refine ⟨_, Nat.nth_strictMono hinf, hm, eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩⟩
  have hc := Nat.count_nth_of_infinite hinf n
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset] at hc
  have e : A ∩ Set.Icc 1 (Nat.nth p n - 1) = ↑((Finset.range (Nat.nth p n)).filter p) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    have := (hm n).2
    exact ⟨fun h => ⟨by omega, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, by omega⟩⟩
  have h2 : n ≤ Nat.nth p n := (Nat.nth_strictMono hinf).id_le n
  have := sq (Nat.nth p n - 1) (by omega)
  rw [e, hc] at this
  have := (hm n).2
  omega
