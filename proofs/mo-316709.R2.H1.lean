import OMAReductions.R_mo_316709_R2

/-!
Credit: @bigdegenenergy

Step H1 of reduction R2 of mo-316709: two disjoint left cosets of finite-index subgroups have
indices with gcd at least 2.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_mo_316709_R2.H1 := by
  intro G _ A B a b hA hB hd
  by_contra hlt
  have hApos : 0 < A.index := Nat.pos_of_ne_zero hA
  have hpos : 0 < Nat.gcd A.index B.index := Nat.gcd_pos_of_pos_left _ hApos
  have hcop : Nat.Coprime A.index B.index := by
    unfold Nat.Coprime; omega
  have h1 : A.index ∣ (A ⊓ B).index := Subgroup.index_dvd_of_le inf_le_left
  have h2 : B.index ∣ (A ⊓ B).index := Subgroup.index_dvd_of_le inf_le_right
  have h3 : A.index * B.index ∣ (A ⊓ B).index := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have h4 : (A ⊓ B).index ≠ 0 := Subgroup.index_inf_ne_zero hA hB
  have h5 : (A ⊓ B).index ≤ A.index * B.index := Subgroup.index_inf_le
  have h6 : (A ⊓ B).index = A.index * B.index :=
    le_antisymm h5 (Nat.le_of_dvd (Nat.pos_of_ne_zero h4) h3)
  have h7 : (A ⊓ B).relIndex A = B.index := by
    have := Subgroup.relIndex_mul_index (inf_le_left : A ⊓ B ≤ A)
    exact Nat.eq_of_mul_eq_mul_right hApos (by rw [this, h6, mul_comm])
  have h7' : ((A ⊓ B).subgroupOf A).index = B.index := h7
  haveI : B.FiniteIndex := ⟨hB⟩
  haveI : ((A ⊓ B).subgroupOf A).FiniteIndex := ⟨by rw [h7']; exact hB⟩
  let φ : A ⧸ (A ⊓ B).subgroupOf A → G ⧸ B :=
    Quotient.lift (fun x : A => (QuotientGroup.mk (x : G) : G ⧸ B)) (by
      intro x y h
      have h' := QuotientGroup.leftRel_apply.mp h
      rw [Subgroup.mem_subgroupOf] at h'
      have h'' : ((x : G))⁻¹ * (y : G) ∈ B := by
        have := h'.2
        simpa using this
      exact QuotientGroup.eq.mpr h'')
  have hinj : Function.Injective φ := by
    intro q1 q2
    induction q1 using QuotientGroup.induction_on with
    | H x =>
    induction q2 using QuotientGroup.induction_on with
    | H y =>
    intro h
    have h' : ((x : G))⁻¹ * (y : G) ∈ B := QuotientGroup.eq.mp h
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    refine ⟨?_, ?_⟩
    · exact A.mul_mem (A.inv_mem x.2) y.2
    · simpa using h'
  have hcard : Nat.card (G ⧸ B) ≤ Nat.card (A ⧸ (A ⊓ B).subgroupOf A) := by
    rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card, h7']
  have hbij : Function.Bijective φ := hinj.bijective_of_nat_card_le hcard
  obtain ⟨q, hq⟩ := hbij.2 (QuotientGroup.mk (a⁻¹ * b))
  induction q using QuotientGroup.induction_on with
  | H x =>
  have hx : ((x : G))⁻¹ * (a⁻¹ * b) ∈ B := QuotientGroup.eq.mp hq
  have hmem1 : a * (x : G) ∈ a • (A : Set G) := by
    rw [mem_leftCoset_iff]
    simpa using x.2
  have hmem2 : a * (x : G) ∈ b • (B : Set G) := by
    rw [mem_leftCoset_iff, SetLike.mem_coe]
    have : b⁻¹ * (a * (x : G)) = ((x : G)⁻¹ * (a⁻¹ * b))⁻¹ := by group
    rw [this]
    exact B.inv_mem hx
  exact Set.disjoint_left.mp hd hmem1 hmem2
