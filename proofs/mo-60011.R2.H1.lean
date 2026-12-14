import OMAReductions.R_mo_60011_R2
import Mathlib

/-!
# Proof of `mo-60011.R2.H1`: binary trees in non-amenable finitely generated groups

-- Credit: @bigdegenenergy

We prove `OMA.R_mo_60011_R2.H1` (Benjamini–Schramm): every finitely generated group `G`
satisfying uniform right product expansion `(1 + ε) * |F| ≤ |F * K|` admits a finite
generating set `S` whose Cayley graph `Cay(G, S)` contains a rooted infinite binary tree.

The proof iterates `K` to obtain a finite set `T = K ^ n` with `3 * |F| ≤ |F * T|`, enlarges
`T` by a finite generating set `S₀` to get `S = S₀ ∪ T`, applies infinite Hall's Marriage
Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) to the family
`t (g, b) = (S.image (g * ·)).erase 1` on `G × Bool → Finset G` to obtain an injective map
`ψ : G × Bool → G` avoiding `1`, and constructs the binary tree embedding `φ : List Bool → G`
recursively from the root `1`.
-/

open scoped Pointwise

namespace OMA.P_mo_60011_R2_H1

open OMA.S_mo_60011

/-- Iterating uniform right product expansion by a finite set `K` gives exponential expansion
under powers `K ^ n`. -/
private lemma card_mul_pow_ge {G : Type} [Group G] [DecidableEq G]
    (K : Finset G) (ε : ℝ) (hε : 0 < ε)
    (hK : ∀ F : Finset G, (1 + ε) * (F.card : ℝ) ≤ ((F * K).card : ℝ)) :
    ∀ (n : ℕ) (F : Finset G), (1 + ε) ^ n * (F.card : ℝ) ≤ ((F * K ^ n).card : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro F
    simp
  | succ n ih =>
    intro F
    have hpos : (0 : ℝ) ≤ 1 + ε := by linarith
    calc (1 + ε) ^ (n + 1) * (F.card : ℝ)
      _ = (1 + ε) * ((1 + ε) ^ n * (F.card : ℝ)) := by ring
      _ ≤ (1 + ε) * ((F * K ^ n).card : ℝ) := mul_le_mul_of_nonneg_left (ih F) hpos
      _ ≤ (((F * K ^ n) * K).card : ℝ) := hK (F * K ^ n)
      _ = ((F * K ^ (n + 1)).card : ℝ) := by rw [pow_succ, mul_assoc]

/-- From an injective map `ψ : G × Bool → G` avoiding `1` and moving by right multiplication
by elements of `S`, we obtain a rooted binary tree in `Cay(G, S)`. -/
private def treeOfInjective {G : Type} [Group G] (ψ : G × Bool → G) : List Bool → G
  | [] => 1
  | b :: l => ψ (treeOfInjective ψ l, b)

private lemma treeOfInjective_injective {G : Type} [Group G]
    (ψ : G × Bool → G) (hψ_inj : Function.Injective ψ)
    (hψ_ne : ∀ p : G × Bool, ψ p ≠ 1) :
    Function.Injective (treeOfInjective ψ) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b₂ l₂' =>
      exact False.elim (hψ_ne (treeOfInjective ψ l₂', b₂) h.symm)
  | cons b₁ l₁' ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      exact False.elim (hψ_ne (treeOfInjective ψ l₁', b₁) h)
    | cons b₂ l₂' =>
      have hpair : (treeOfInjective ψ l₁', b₁) = (treeOfInjective ψ l₂', b₂) := hψ_inj h
      rcases Prod.mk.inj hpair with ⟨hl, hb⟩
      rw [hb, ih hl]

end OMA.P_mo_60011_R2_H1

theorem OMA.solution : OMA.R_mo_60011_R2.H1 := by
  intro G _ hfg ⟨K, ε, hε, hK⟩
  classical
  have hK_card : ∀ F : Finset G, (1 + ε) * (F.card : ℝ) ≤ ((F * K).card : ℝ) := by
    intro F
    have h := hK F
    rwa [← Finset.coe_mul, Set.ncard_coe_finset] at h
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / ε)
  have hpow : (3 : ℝ) ≤ (1 + ε) ^ n := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
    have hbern : 1 + (n : ℝ) * ε ≤ (1 + ε) ^ n := one_add_mul_le_pow (by linarith) n
    linarith
  have hT : ∀ F : Finset G, 3 * F.card ≤ (F * K ^ n).card := by
    intro F
    have hreal : (3 : ℝ) * (F.card : ℝ) ≤ ((F * K ^ n).card : ℝ) := by
      calc (3 : ℝ) * (F.card : ℝ)
        _ ≤ (1 + ε) ^ n * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ ≤ ((F * K ^ n).card : ℝ) :=
            OMA.P_mo_60011_R2_H1.card_mul_pow_ge K ε hε hK_card n F
    exact_mod_cast hreal
  obtain ⟨_, S₀, _, hS₀⟩ := (Group.fg_iff' (G := G)).mp hfg
  refine ⟨S₀ ∪ K ^ n, ?_, ?_⟩
  · apply eq_top_iff.mpr
    rw [← hS₀]
    exact Subgroup.closure_mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx)))
  · set S : Finset G := S₀ ∪ K ^ n
    have hS_exp : ∀ F : Finset G, 3 * F.card ≤ (F * S).card := by
      intro F
      refine le_trans (hT F) (Finset.card_le_card ?_)
      exact Finset.mul_subset_mul_left Finset.subset_union_right
    set t : G × Bool → Finset G := fun p => (S.image (p.1 * ·)).erase 1
    have hHall : ∀ A : Finset (G × Bool), A.card ≤ (A.biUnion t).card := by
      intro A
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp
      · set F : Finset G := A.image Prod.fst
        have hFne : F.Nonempty := hAne.image Prod.fst
        have hFpos : 1 ≤ F.card := hFne.card_pos
        have hA_le : A.card ≤ 2 * F.card := by
          have hsub : A ⊆ F ×ˢ (Finset.univ : Finset Bool) := by
            intro p hp
            exact Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ p.2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
          omega
        have hFS_sub : (F * S).erase 1 ⊆ A.biUnion t := by
          intro y hy
          rw [Finset.mem_erase] at hy
          rcases hy with ⟨hy1, hyFS⟩
          rw [Finset.mem_mul] at hyFS
          rcases hyFS with ⟨g, hgF, s, hsS, rfl⟩
          rcases Finset.mem_image.mp hgF with ⟨p, hpA, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨p, hpA, ?_⟩
          rw [Finset.mem_erase]
          exact ⟨hy1, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
        have hFS_card : (F * S).card ≤ ((F * S).erase 1).card + 1 := by
          by_cases h1 : (1 : G) ∈ F * S
          · rw [Finset.card_erase_of_mem h1]
            have hpos : 0 < (F * S).card := Finset.card_pos.mpr ⟨1, h1⟩
            omega
          · rw [Finset.erase_eq_of_notMem h1]
            omega
        have h3 := hS_exp F
        have hbi := Finset.card_le_card hFS_sub
        omega
    obtain ⟨ψ, hψ_inj, hψ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    have hψ_ne : ∀ p : G × Bool, ψ p ≠ 1 := fun p => (Finset.mem_erase.mp (hψ_mem p)).1
    refine ⟨OMA.P_mo_60011_R2_H1.treeOfInjective ψ,
      OMA.P_mo_60011_R2_H1.treeOfInjective_injective ψ hψ_inj hψ_ne, ?_⟩
    intro b l
    have hmem : ψ (OMA.P_mo_60011_R2_H1.treeOfInjective ψ l, b) ∈
        S.image (OMA.P_mo_60011_R2_H1.treeOfInjective ψ l * ·) :=
      (Finset.mem_erase.mp (hψ_mem (OMA.P_mo_60011_R2_H1.treeOfInjective ψ l, b))).2
    rcases Finset.mem_image.mp hmem with ⟨s, hsS, hs_eq⟩
    exact ⟨s, Or.inl (Finset.mem_coe.mpr hsS), hs_eq.symm⟩
