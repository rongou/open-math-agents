import OMAReductions.R_mo_206188_R2

/-!
# MO 206188, reduction R2.H2.R1: chief-factor split (abelian vs non-abelian)

Given a finite group `G` and a non-normal subgroup `H ≤ G` with at most one subgroup of each
order containing `H`, consider `P N : Prop := ∃ g : G, H ⊔ N ⊔ Subgroup.zpowers g = ⊤`.
If `P ⊥` fails, choose a minimal normal subgroup `A` with `P A` and a maximal normal subgroup
`B < A` of `G`. Then `A / B` is a chief factor of `G` with `P A` and `¬ P B`.

* `H1` (abelian chief-factor case, elementarily provable): when `[A, A] ≤ B`, every maximal
  proper subgroup `M ≥ H ⊔ B` not containing `A` satisfies `M ⊓ A = B` and `M ⊔ A = ⊤`,
  uniquely determining `Nat.card M` and forcing `A ≤ M`, contradiction.
* `H2` (non-abelian chief-factor case): the remaining open obstruction when `[A, A] ≰ B`.
-/

namespace OMA.R_mo_206188_R2_H2_R1

open scoped Classical

/-- Abelian chief-factor step: if `A / B` is an abelian chief factor of `G` and
`H ⊔ A ⊔ ⟨g⟩ = ⊤` for some `g`, then `H ⊔ B ⊔ ⟨g'⟩ = ⊤` for some `g'`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H B A : Subgroup G),
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    B.Normal → A.Normal → B < A →
    (∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
    (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B) →
    (∃ g : G, H ⊔ A ⊔ Subgroup.zpowers g = ⊤) →
    ∃ g : G, H ⊔ B ⊔ Subgroup.zpowers g = ⊤

/-- Non-abelian chief-factor step: the remaining open obstruction when `[A, A] ≰ B`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H B A : Subgroup G),
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    B.Normal → A.Normal → B < A →
    (∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B) →
    (∃ g : G, H ⊔ A ⊔ Subgroup.zpowers g = ⊤) →
    ∃ g : G, H ⊔ B ⊔ Subgroup.zpowers g = ⊤

private lemma natCard_lt_of_lt {G : Type} [Group G] [Finite G] {K L : Subgroup G}
    (h : K < L) : Nat.card K < Nat.card L := by
  haveI : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card {x : G // x ∈ K} < Fintype.card {x : G // x ∈ L}
  rw [Fintype.card_subtype, Fintype.card_subtype]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h.le (Finset.mem_filter.mp hx).2⟩
  · intro heq
    apply h.ne
    ext x
    have := Finset.ext_iff.mp heq x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this

theorem main : H1 → H2 → OMA.R_mo_206188_R2.H2 := by
  intro h1 h2 G _ _ H _ huniq
  by_contra hnone
  have hPbot : ¬ ∃ g : G, H ⊔ (⊥ : Subgroup G) ⊔ Subgroup.zpowers g = ⊤ := by
    rintro ⟨g, hg⟩
    rw [sup_bot_eq] at hg
    exact hnone ⟨g, hg⟩
  have hexA : ∃ n : ℕ, ∃ N : Subgroup G, N.Normal ∧
      (∃ g : G, H ⊔ N ⊔ Subgroup.zpowers g = ⊤) ∧ Nat.card N = n :=
    ⟨Nat.card (⊤ : Subgroup G), ⊤, inferInstance, ⟨1, by simp⟩, rfl⟩
  obtain ⟨A, hAn, hPA, hAcard⟩ := Nat.find_spec hexA
  have hAmin : ∀ N : Subgroup G, N.Normal → (∃ g : G, H ⊔ N ⊔ Subgroup.zpowers g = ⊤) →
      Nat.find hexA ≤ Nat.card N := fun N hNn hPN => Nat.find_min' hexA ⟨N, hNn, hPN, rfl⟩
  have hAne : A ≠ ⊥ := by
    intro hA0
    rw [hA0] at hPA
    exact hPbot hPA
  have hexB : ∃ d : ℕ, ∃ B : Subgroup G, B.Normal ∧ B < A ∧ Nat.card A - Nat.card B = d :=
    ⟨Nat.card A - Nat.card (⊥ : Subgroup G), ⊥, inferInstance, bot_lt_iff_ne_bot.mpr hAne, rfl⟩
  obtain ⟨B, hBn, hBA, hBdiff⟩ := Nat.find_spec hexB
  have hBmin : ∀ N : Subgroup G, N.Normal → N < A → Nat.find hexB ≤ Nat.card A - Nat.card N :=
    fun N hNn hNA => Nat.find_min' hexB ⟨N, hNn, hNA, rfl⟩
  have hchief : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N = B ∨ N = A := by
    intro N hNn hBN hNA
    by_cases h1eq : N = B
    · exact Or.inl h1eq
    · by_cases h2eq : N = A
      · exact Or.inr h2eq
      · exfalso
        have hlt1 : B < N := lt_of_le_of_ne hBN (Ne.symm h1eq)
        have hlt2 : N < A := lt_of_le_of_ne hNA h2eq
        have hc1 : Nat.card B < Nat.card N := natCard_lt_of_lt hlt1
        have hc2 : Nat.card N < Nat.card A := natCard_lt_of_lt hlt2
        have hd : Nat.find hexB ≤ Nat.card A - Nat.card N := hBmin N hNn hlt2
        omega
  have hPB : ∃ g : G, H ⊔ B ⊔ Subgroup.zpowers g = ⊤ := by
    by_cases hab : ∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ B
    · exact h1 G H B A huniq hBn hAn hBA hchief hab hPA
    · exact h2 G H B A huniq hBn hAn hBA hchief hab hPA
  have hltBA : Nat.card B < Nat.card A := natCard_lt_of_lt hBA
  have hleAB : Nat.find hexA ≤ Nat.card B := hAmin B hBn hPB
  omega

end OMA.R_mo_206188_R2_H2_R1
