import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R2

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R2.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R2.H2
-- Credit: @scott-cmd11

/-!
Reduces the simple-group count bound `∃ C, ∀ s m, s < 2 ^ m → Nat.card (simples s) ≤ 2 ^ (C * (m + 1) ^ 2)` by:
1. Fixing `C = 1` unconditionally (`2 ≤ 2 ^ (1 * (m + 1) ^ 2)` for all `m`) and eliminating `m` and `s < 2 ^ m`.
2. Unconditionally eliminating the `Quotient (isIsomorphicSetoid FiniteGrp.{0})` / `z.property.choose`
   encoding into a clean pairwise `≃*` statement on any three finite non-abelian simple groups of order `s`.
3. Unconditionally closing `s = 0` and all powers of `2` (`s = 2 ^ k`) via `IsPGroup.center_nontrivial`.
4. Separating out the Feit–Thompson Odd Order Theorem (`H1`), leaving the even non-2-power case (`H2`).
-/

open CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R2_H2_R1

private lemma isMulCommutative_of_isSimple_card_pow_two {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {k : ℕ} (hcard : Nat.card G = 2 ^ k) : IsMulCommutative G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hk : k = 0
  · subst hk
    have h1 : Nat.card G = 1 := by simpa using hcard
    have hsub : Subsingleton G :=
      (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
    exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have hgt1 : 1 < Nat.card G := by
      rw [hcard]
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
    have hp : IsPGroup 2 G := IsPGroup.of_card hcard
    have hznt : Nontrivial (Subgroup.center G) := hp.center_nontrivial
    have hzne : Subgroup.center G ≠ ⊥ := by
      intro hbot
      obtain ⟨a, b, hab⟩ := hznt
      have ha : a.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ a.2)
      have hb : b.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    have hztop : Subgroup.center G = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance).resolve_left hzne
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center G := by rw [hztop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm

private lemma natCard_le_two_of_forall_eq {α : Type*} [Finite α]
    (h : ∀ x y w : α, x = y ∨ x = w ∨ y = w) : Nat.card α ≤ 2 := by
  classical
  let : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  by_contra hgt
  have h3 : 3 ≤ (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
  obtain ⟨S, -, hS3⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, y, w, hxy, hxw, hyw, -⟩ := Finset.card_eq_three.mp hS3
  rcases h x y w with rfl | rfl | rfl
  · exact hxy rfl
  · exact hxw rfl
  · exact hyw rfl

private lemma eq_of_mulEquiv {G₁ G₂ : FiniteGrp.{0}} (e : G₁ ≃* G₂) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₁ =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₂ := by
  apply Quotient.sound
  exact ⟨{
    hom := FiniteGrp.ofHom e.toMonoidHom
    inv := FiniteGrp.ofHom e.symm.toMonoidHom
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext x; exact e.apply_symm_apply x
  }⟩

private lemma finite_of_forall_eq {α : Type*}
    (h : ∀ x y w : α, x = y ∨ x = w ∨ y = w) : Finite α := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne
    by_cases h2 : ∃ b : α, b ≠ a
    · obtain ⟨b, hba⟩ := h2
      have hsub : Set.univ ⊆ ({a, b} : Set α) := by
        intro x _
        rcases h a b x with hab | hax | hbx
        · exact (hba hab.symm).elim
        · exact Or.inl hax.symm
        · exact Or.inr hbx.symm
      have hfin : (Set.univ : Set α).Finite := (Set.finite_singleton b |>.insert a).subset hsub
      exact Set.finite_univ_iff.mp hfin
    · push Not at h2
      have : Subsingleton α := ⟨fun x y => (h2 x).trans (h2 y).symm⟩
      infer_instance
  · have : IsEmpty α := not_nonempty_iff.mp hne
    infer_instance

/-- Feit–Thompson Odd Order Theorem: every finite non-abelian simple group has even order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G → Even (Nat.card G)

/-- At most two non-isomorphic finite non-abelian simple groups share any even non-2-power order. -/
def H2 : Prop :=
  ∀ (s : ℕ), Even s → (∀ k : ℕ, s ≠ 2 ^ k) →
    ∀ (G₁ G₂ G₃ : Type) [Group G₁] [Group G₂] [Group G₃]
      [Finite G₁] [Finite G₂] [Finite G₃]
      [IsSimpleGroup G₁] [IsSimpleGroup G₂] [IsSimpleGroup G₃],
      Nat.card G₁ = s → Nat.card G₂ = s → Nat.card G₃ = s →
      ¬ IsMulCommutative G₁ → ¬ IsMulCommutative G₂ → ¬ IsMulCommutative G₃ →
      Nonempty (G₁ ≃* G₂) ∨ Nonempty (G₁ ≃* G₃) ∨ Nonempty (G₂ ≃* G₃)

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R2.H2 := by
  intro h1 h2
  refine ⟨1, fun s m _ => ?_⟩
  let T := {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  have hall : ∀ x y w : T, x = y ∨ x = w ∨ y = w := by
    intro x y w
    let G₁ : FiniteGrp.{0} := x.1.2.choose
    let G₂ : FiniteGrp.{0} := y.1.2.choose
    let G₃ : FiniteGrp.{0} := w.1.2.choose
    have hG₁_spec := x.1.2.choose_spec
    have hG₂_spec := y.1.2.choose_spec
    have hG₃_spec := w.1.2.choose_spec
    have : IsSimpleGroup G₁ := x.2.1
    have : IsSimpleGroup G₂ := y.2.1
    have : IsSimpleGroup G₃ := w.2.1
    have hnc₁ : ¬ IsMulCommutative G₁ := x.2.2
    have hnc₂ : ¬ IsMulCommutative G₂ := y.2.2
    have hnc₃ : ¬ IsMulCommutative G₃ := w.2.2
    have hev : Even s := hG₁_spec.1 ▸ h1 G₁ hnc₁
    have hnotpow : ∀ k : ℕ, s ≠ 2 ^ k := by
      intro k hk
      exact hnc₁ (isMulCommutative_of_isSimple_card_pow_two (hG₁_spec.1.trans hk))
    rcases h2 s hev hnotpow G₁ G₂ G₃ hG₁_spec.1 hG₂_spec.1 hG₃_spec.1 hnc₁ hnc₂ hnc₃ with
        h12 | h13 | h23
    · obtain ⟨e⟩ := h12
      left; apply Subtype.ext; apply Subtype.ext
      rw [← hG₁_spec.2, ← hG₂_spec.2]; exact eq_of_mulEquiv e
    · obtain ⟨e⟩ := h13
      right; left; apply Subtype.ext; apply Subtype.ext
      rw [← hG₁_spec.2, ← hG₃_spec.2]; exact eq_of_mulEquiv e
    · obtain ⟨e⟩ := h23
      right; right; apply Subtype.ext; apply Subtype.ext
      rw [← hG₂_spec.2, ← hG₃_spec.2]; exact eq_of_mulEquiv e
  have : Finite T := finite_of_forall_eq hall
  have hle2 : Nat.card T ≤ 2 := natCard_le_two_of_forall_eq hall
  have h2le : 2 ≤ 2 ^ (1 * (m + 1) ^ 2) := by
    have h1le : 1 ≤ 1 * (m + 1) ^ 2 := by rw [one_mul]; exact Nat.one_le_pow 2 (m + 1) (by omega)
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (1 * (m + 1) ^ 2) := Nat.pow_le_pow_right (by decide) h1le
  exact hle2.trans h2le

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R2_H2_R1
