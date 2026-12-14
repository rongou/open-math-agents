import OMAStatements.S_mo_242299

/-!
# Reducing subgroup intervals to minimally transitive actions

If K meets every coset of H, restriction U ↦ U ∩ K is injective on the
overgroups of H and preserves the index of the stabilizer. Descending in
the group order therefore suffices. A normal stabilizer is settled by the
correspondence theorem. The two remaining cases are separated by solvability.
Source: https://mathoverflow.net/questions/242299
Afires（项目发起与研究协调）. Platform account: @balacccpbule-ux.
-/

namespace OMA.R_mo_242299_R2

/-- Minimally transitive solvable actions with nonnormal stabilizer. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Group.IsSolvable G →
    (¬ H.Normal) → (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

/-- Minimally transitive nonsolvable actions with nonnormal stabilizer. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), (¬ Group.IsSolvable G) →
    (¬ H.Normal) → (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

variable {G : Type} [Group G] {H K : Subgroup G}

/-- Taking coset representatives in K gives the index identity. -/
theorem index_restrict (h : ∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) : (H.subgroupOf K).index = H.index := by
  let f : K ⧸ H.subgroupOf K → G ⧸ H :=
    Quotient.map' K.subtype fun a b => by
      simp_rw [QuotientGroup.leftRel_eq]
      exact id
  have hinj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro a b hab
    change ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) at hab
    apply QuotientGroup.eq.mpr
    change (a : G)⁻¹ * (b : G) ∈ H
    exact (QuotientGroup.eq (s := H) (a := (a : G)) (b := (b : G))).mp hab
  have hsurj : Function.Surjective f := by
    refine Quotient.ind' ?_
    intro g
    obtain ⟨k, hk⟩ := h g
    exact ⟨QuotientGroup.mk k, QuotientGroup.eq.mpr hk⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- Different overgroups still differ after restriction to K. -/
theorem interval_le [Finite G] (h : ∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) :
    Nat.card {U : Subgroup G // H ≤ U} ≤
      Nat.card {V : Subgroup K // H.subgroupOf K ≤ V} := by
  let f (U : {U : Subgroup G // H ≤ U}) :
      {V : Subgroup K // H.subgroupOf K ≤ V} :=
    ⟨U.val.subgroupOf K, fun _ hx => U.property hx⟩
  apply Nat.card_le_card_of_injective f
  intro U V heq
  apply Subtype.ext
  ext g
  obtain ⟨k, hk⟩ := h g
  have equal : (k : G) ∈ U.val ↔ (k : G) ∈ V.val := by
    change k ∈ (f U).val ↔ k ∈ (f V).val
    rw [heq]
  have recover (W : {W : Subgroup G // H ≤ W}) :
      g ∈ W.val ↔ (k : G) ∈ W.val := by
    have hW := W.property hk
    constructor
    · intro hg
      simpa using W.val.mul_mem hg (W.val.inv_mem hW)
    · intro hk'
      simpa using W.val.mul_mem hk' hW
  exact (recover U).trans (equal.trans (recover V).symm)

/-- In particular a transitive subgroup with normal stabilizer supplies a
comparison group explicitly, namely K / (K ∩ H). -/
theorem normal_stabilizer [Finite G] (h : ∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) [(H.subgroupOf K).Normal] :
    Nat.card (K ⧸ H.subgroupOf K) = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup (K ⧸ H.subgroupOf K)) := by
  exact ⟨index_restrict h, (interval_le h).trans
    (Nat.card_congr (QuotientGroup.comapMk'OrderIso (H.subgroupOf K)).symm.toEquiv).le⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_242299.main := by
  intro hs hn G inst fin H
  change ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)
  generalize heq : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hnormal : H.Normal
    · let := hnormal
      exact ⟨G ⧸ H, inferInstance, rfl,
        (Nat.card_congr (QuotientGroup.comapMk'OrderIso H).symm.toEquiv).le⟩
    by_cases hmin : ∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤
    · by_cases solv : Group.IsSolvable G
      · exact hs G H solv hnormal hmin
      · exact hn G H solv hnormal hmin
    push Not at hmin
    obtain ⟨K, hmeet, hprop⟩ := hmin
    have hsmall : Nat.card K < n := by
      rw [← heq, ← K.index_mul_card]
      simpa only [one_mul] using
        (Nat.mul_lt_mul_of_pos_right (K.one_lt_index_of_ne_top hprop) (Nat.card_pos (α := K)))
    obtain ⟨Γ, grp, size, bound⟩ := ih (Nat.card K) hsmall K (H.subgroupOf K) rfl
    exact ⟨Γ, grp, size.trans (index_restrict hmeet), (interval_le hmeet).trans bound⟩

end OMA.R_mo_242299_R2
