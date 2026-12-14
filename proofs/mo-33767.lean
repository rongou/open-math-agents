import OMAStatements.S_mo_33767
import Mathlib

-- Problem: The fraction of groups with normal Hall subgroup
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- First part: a subgroup of order 3^k has index two, hence is normal. Second part: for a normal
-- subgroup N of index m every m-th power lies in N. Index 3 puts all transpositions into N, so N is
-- everything; index 8 puts all three-cycles into N, so N contains the alternating group.

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  constructor
  · intro G _ _ k hG
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := k)
      (by rw [hG]; exact dvd_mul_right _ _)
    refine ⟨H, ?_, hH⟩
    apply Subgroup.normal_of_index_eq_two
    have h := H.card_mul_index
    rw [hH, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  · rintro ⟨N, hN, hc | hc⟩
    · have hidx : N.index = 3 := by
        have h := N.card_mul_index
        rw [hc, h24] at h
        omega
      have hsw : {σ : Equiv.Perm (Fin 4) | σ.IsSwap} ⊆ (N : Set (Equiv.Perm (Fin 4))) := by
        intro σ hσ
        obtain ⟨x, y, hxy, rfl⟩ := hσ
        have h := N.pow_index_mem (Equiv.swap x y)
        rw [hidx, show 3 = 2 + 1 from rfl, pow_succ, pow_two, Equiv.swap_mul_self, one_mul] at h
        exact h
      have htop : N = ⊤ := by
        rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
        exact (Subgroup.closure_le N).mpr hsw
      rw [htop, Subgroup.card_top, h24] at hc
      omega
    · have hidx : N.index = 8 := by
        have h := N.card_mul_index
        rw [hc, h24] at h
        omega
      have h3 : {σ : Equiv.Perm (Fin 4) | σ.IsThreeCycle} ⊆ (N : Set (Equiv.Perm (Fin 4))) := by
        intro σ hσ
        have ho : σ ^ 3 = 1 := by
          have h := pow_orderOf_eq_one σ
          rwa [Equiv.Perm.IsThreeCycle.orderOf hσ] at h
        have h := N.pow_mem (N.pow_index_mem σ) 2
        rw [hidx, ← pow_mul, show 8 * 2 = 3 * 5 + 1 from rfl, pow_succ, pow_mul, ho, one_pow,
          one_mul] at h
        exact h
      have hle : alternatingGroup (Fin 4) ≤ N := by
        rw [← Equiv.Perm.closure_three_cycles_eq_alternating]
        exact (Subgroup.closure_le N).mpr h3
      have hcard := Subgroup.card_le_of_le hle
      have h2 := two_mul_card_alternatingGroup (α := Fin 4)
      rw [Fintype.card_perm, Fintype.card_fin] at h2
      rw [Nat.card_eq_fintype_card, hc] at hcard
      have h4 : Nat.factorial 4 = 24 := rfl
      omega
