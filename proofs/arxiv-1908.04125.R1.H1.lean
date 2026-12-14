import OMAReductions.R_arxiv_1908_04125_R1

/-!
# Exact factorization lemma for minimal logarithmic signatures (`arxiv-1908.04125.R1.H1`)

If a finite group `G` has subgroups `A, B` with `A ⊓ B = ⊥` and `|A| * |B| = |G|`, then the
multiplication map `A × B → G` is bijective. Pushing forward a minimal logarithmic signature of `A`
and one of `B` into `G` and concatenating the resulting block lists yields a logarithmic signature
of `G` whose length is the sum of the two lengths, hence minimal by additivity of the prime-factor
weight `weight_mul`.
-/

open OMA.R_arxiv_1908_04125_R1

theorem OMA.solution : OMA.R_arxiv_1908_04125_R1.H1 := by
  intro G _ _ A B hAB hcard hA hB
  obtain ⟨α, hα, hαl⟩ := hA
  obtain ⟨β, hβ, hβl⟩ := hB
  let ιA : A ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let ιB : B ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let mulAB : A × B → G := fun p => (p.1 : G) * (p.2 : G)
  have hmul_inj : Function.Injective mulAB := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    change (a₁ : G) * (b₁ : G) = (a₂ : G) * (b₂ : G) at h
    have hdiff : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
      calc
        (a₂ : G)⁻¹ * (a₁ : G) = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
        _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [h]
        _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
    have hmemA : (a₂ : G)⁻¹ * (a₁ : G) ∈ A := A.mul_mem (A.inv_mem a₂.2) a₁.2
    have hmemB : (a₂ : G)⁻¹ * (a₁ : G) ∈ B := by
      rw [hdiff]
      exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    have hmem_bot : (a₂ : G)⁻¹ * (a₁ : G) ∈ (⊥ : Subgroup G) := by
      rw [← hAB]
      exact ⟨hmemA, hmemB⟩
    have ha_one : (a₂ : G)⁻¹ * (a₁ : G) = 1 := Subgroup.mem_bot.mp hmem_bot
    have hb_one : (b₂ : G) * (b₁ : G)⁻¹ = 1 := hdiff ▸ ha_one
    have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp ha_one).symm
    have hb : b₁ = b₂ := Subtype.ext (mul_inv_eq_one.mp hb_one).symm
    exact Prod.ext ha hb
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype B := Fintype.ofFinite B
  have hcard_prod : Fintype.card (A × B) = Fintype.card G := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hcard]
  have hmul_bij : Function.Bijective mulAB :=
    (Fintype.bijective_iff_injective_and_card mulAB).mpr ⟨hmul_inj, hcard_prod⟩
  refine ⟨α.map (fun X => X.map ιA) ++ β.map (fun Y => Y.map ιB), ?_, ?_⟩
  · intro g
    obtain ⟨⟨a, b⟩, hab⟩ := hmul_bij.2 g
    obtain ⟨k₁, ⟨hk₁, hk₁p⟩, hk₁u⟩ := hα a
    obtain ⟨k₂, ⟨hk₂, hk₂p⟩, hk₂u⟩ := hβ b
    refine ⟨k₁.map ιA ++ k₂.map ιB, ⟨?_, ?_⟩, ?_⟩
    · exact List.rel_append (forall₂_map_embedding ιA α k₁ hk₁)
        (forall₂_map_embedding ιB β k₂ hk₂)
    · rw [List.prod_append, prod_map_subtype A k₁, prod_map_subtype B k₂, hk₁p, hk₂p]
      exact hab
    · rintro l ⟨hl, hlp⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split _ _ _ l hl
      obtain ⟨m₁, hm₁, rfl⟩ := forall₂_of_map_embedding ιA α l₁ h₁
      obtain ⟨m₂, hm₂, rfl⟩ := forall₂_of_map_embedding ιB β l₂ h₂
      have heq : mulAB (m₁.prod, m₂.prod) = mulAB (a, b) := by
        change ((m₁.prod : A) : G) * ((m₂.prod : B) : G) = (a : G) * (b : G)
        rw [← prod_map_subtype A m₁, ← prod_map_subtype B m₂, ← List.prod_append, hlp, ← hab]
      have hpair := hmul_inj heq
      have hm₁p : m₁.prod = a := congrArg Prod.fst hpair
      have hm₂p : m₂.prod = b := congrArg Prod.snd hpair
      have e₁ : m₁ = k₁ := hk₁u m₁ ⟨hm₁, hm₁p⟩
      have e₂ : m₂ = k₂ := hk₂u m₂ ⟨hm₂, hm₂p⟩
      rw [e₁, e₂]
  · have hA0 : Nat.card A ≠ 0 := Nat.card_pos.ne'
    have hB0 : Nat.card B ≠ 0 := Nat.card_pos.ne'
    rw [← hcard, weight_mul hA0 hB0, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    congr 1
    · rw [← hαl]
      congr 1
      apply List.map_congr_left
      intro X _
      simp
    · rw [← hβl]
      congr 1
      apply List.map_congr_left
      intro Y _
      simp
