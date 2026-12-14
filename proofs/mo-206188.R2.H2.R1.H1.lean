import OMAReductions.R_mo_206188_R2_H2_R1

-- Step mo-206188.R2.H2.R1.H1: hypothesis H1 of reduction mo-206188.R2.H2.R1
-- Credit: @MatEE404
-- H1 := abelian chief factor A / B: if H A <g> = G for some g, then H B <g'> = G for some g'.
-- Proof: otherwise, for each a in A, H B <g a> lies in a maximal subgroup M_a. A is not in M_a
-- (H A <g a> = G), so M_a A = G. M_a ∩ A is normalized by M_a and, as A / B is abelian, by A, so it
-- is normal and lies between B and A; hence it is B. Then |M_a| = |B| [G : A] for every a, and all
-- M_a contain H, so they coincide. This subgroup contains g and every g a, hence A: contradiction.

theorem OMA.solution : OMA.R_mo_206188_R2_H2_R1.H1 := by
  intro G _ _ H B A huniq hBn hAn hBA hchief hcomm hex
  obtain ⟨g, hg⟩ := hex
  classical
  by_contra hno
  push_neg at hno
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  have hcard : ∀ M : Subgroup G, B ≤ M → IsCoatom M → ¬ A ≤ M →
      Nat.card M = Nat.card B * A.index := by
    intro M hBM hM hAM
    have hsup : M ⊔ A = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left (fun h => hAM (le_sup_right.trans h.symm.le)))
    have hBMA : B ≤ M ⊓ A := le_inf hBM hBA.le
    have hnorm : (M ⊓ A).Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      rw [eq_top_iff, ← hsup]
      apply sup_le
      · intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          rw [Subgroup.mem_inf] at hy ⊢
          exact ⟨M.mul_mem (M.mul_mem hx hy.1) (M.inv_mem hx), hAn.conj_mem y hy.2 x⟩
        · intro hy
          rw [Subgroup.mem_inf] at hy ⊢
          have e : y = x⁻¹ * (x * y * x⁻¹) * x⁻¹⁻¹ := by group
          rw [e]
          exact ⟨M.mul_mem (M.mul_mem (M.inv_mem hx) hy.1) (M.inv_mem (M.inv_mem hx)),
            hAn.conj_mem _ hy.2 x⁻¹⟩
      · intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hyA : y ∈ A := (Subgroup.mem_inf.mp hy).2
          have hc := hcomm y⁻¹ (A.inv_mem hyA) x hx
          have e : x * y * x⁻¹ = y * (y⁻¹ * x * y⁻¹⁻¹ * x⁻¹) := by group
          rw [e]
          exact (M ⊓ A).mul_mem hy (hBMA hc)
        · intro hy
          have hzA : x * y * x⁻¹ ∈ A := (Subgroup.mem_inf.mp hy).2
          have hc := hcomm (x * y * x⁻¹)⁻¹ (A.inv_mem hzA) x⁻¹ (A.inv_mem hx)
          have e : y = (x * y * x⁻¹) * ((x * y * x⁻¹)⁻¹ * x⁻¹ * (x * y * x⁻¹)⁻¹⁻¹ * x⁻¹⁻¹) := by
            group
          rw [e]
          exact (M ⊓ A).mul_mem hy (hBMA hc)
    have hMA : M ⊓ A = B := by
      rcases hchief (M ⊓ A) hnorm hBMA inf_le_right with h | h
      · exact h
      · exact absurd (h.symm.le.trans inf_le_left) hAM
    have h1 : A.relIndex M = A.index := by
      rw [← Subgroup.relIndex_sup_right, hsup, Subgroup.relIndex_top_right]
    calc Nat.card M = (⊥ : Subgroup G).relIndex M := (Subgroup.relIndex_bot_left M).symm
      _ = (⊥ : Subgroup G).relIndex (A ⊓ M) * (A ⊓ M).relIndex M :=
          (Subgroup.relIndex_mul_relIndex ⊥ (A ⊓ M) M bot_le inf_le_right).symm
      _ = Nat.card B * A.index := by
          rw [Subgroup.relIndex_bot_left, Subgroup.inf_relIndex_right, h1, inf_comm, hMA]
  have htop : ∀ a ∈ A, H ⊔ A ⊔ Subgroup.zpowers (g * a) = ⊤ := by
    intro a ha
    rw [eq_top_iff, ← hg]
    apply sup_le le_sup_left
    rw [Subgroup.zpowers_le]
    have hm : (g * a) * a⁻¹ ∈ H ⊔ A ⊔ Subgroup.zpowers (g * a) :=
      Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        (Subgroup.mem_sup_left (Subgroup.mem_sup_right (A.inv_mem ha)))
    rwa [mul_inv_cancel_right] at hm
  have hM : ∀ a ∈ A, ∃ M : Subgroup G, H ≤ M ∧ g * a ∈ M ∧ ¬ A ≤ M ∧
      Nat.card M = Nat.card B * A.index := by
    intro a ha
    rcases IsCoatomic.eq_top_or_exists_le_coatom (H ⊔ B ⊔ Subgroup.zpowers (g * a)) with
      h | ⟨M, hMc, hKM⟩
    · exact absurd h (hno _)
    · have hAM : ¬ A ≤ M := by
        intro hAM
        apply hMc.1
        rw [eq_top_iff, ← htop a ha]
        exact sup_le (sup_le (le_sup_left.trans (le_sup_left.trans hKM)) hAM)
          (le_sup_right.trans hKM)
      exact ⟨M, le_sup_left.trans (le_sup_left.trans hKM),
        hKM (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)), hAM,
        hcard M (le_sup_right.trans (le_sup_left.trans hKM)) hMc hAM⟩
  obtain ⟨M0, hHM0, hg0, hAM0, hc0⟩ := hM 1 A.one_mem
  rw [mul_one] at hg0
  apply hAM0
  intro a ha
  obtain ⟨Ma, hHMa, hga, _, hca⟩ := hM a ha
  have hEq := huniq Ma M0 hHMa hHM0 (hca.trans hc0.symm)
  rw [hEq] at hga
  have e : a = g⁻¹ * (g * a) := by group
  rw [e]
  exact M0.mul_mem (M0.inv_mem hg0) hga
