import OMAStatements.S_mo_267090

open OMA.S_mo_267090

theorem OMA.solution : type_of% @OMA.S_mo_267090.main := by
  intro G _ _ p _ hG A hA hcent hprime
  refine ⟨?_, ?_⟩
  · haveI : Group.IsNilpotent G := hG.isNilpotent
    have hlt := normalizerCondition_of_isNilpotent (G := G) A (lt_top_iff_ne_top.mpr hA)
    obtain ⟨x, hx, hxA⟩ := SetLike.exists_of_lt hlt
    exact ⟨x, hx, hxA⟩
  · intro x hx a ha
    constructor
    · intro hcomm
      by_contra haZ
      apply hx
      rw [← hcent, Subgroup.mem_centralizer_iff]
      intro b hb
      haveI : Fact (Nat.card (A ⧸ (Subgroup.center G).subgroupOf A)).Prime := ⟨hprime⟩
      have hne : (QuotientGroup.mk ⟨a, ha⟩ : A ⧸ (Subgroup.center G).subgroupOf A) ≠ 1 := by
        rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        exact haZ
      have htop := zpowers_eq_top_of_prime_card rfl hne
      have hb' : (QuotientGroup.mk ⟨b, hb⟩ : A ⧸ (Subgroup.center G).subgroupOf A) ∈
          Subgroup.zpowers (QuotientGroup.mk ⟨a, ha⟩ : A ⧸ (Subgroup.center G).subgroupOf A) := by
        rw [htop]; exact Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb'
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hk
      have hz : (a ^ k)⁻¹ * b ∈ Subgroup.center G := by simpa using hk
      have hb_eq : b = a ^ k * ((a ^ k)⁻¹ * b) := by group
      have h1 : Commute x (a ^ k) := (Commute.symm hcomm).zpow_right k
      have h2 : Commute x ((a ^ k)⁻¹ * b) := (Subgroup.mem_center_iff.mp hz x)
      rw [hb_eq]
      exact ((h1.mul_right h2).eq).symm
    · intro haZ
      exact (Subgroup.mem_center_iff.mp haZ x).symm
