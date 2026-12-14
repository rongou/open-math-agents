import OMAReductions.R_mo_206188_R2

/-!
# MO 206188, reduction R2, step H1 (normal case)

Credit: @bigdegenenergy

If `H` is normal, then `G ⧸ H` has at most one subgroup of each order (pull back along the
quotient map and compare indices). So `#{a | a ^ n = 1} ≤ n` for every `n > 0`, which makes
`G ⧸ H` cyclic. Lifting a generator gives the result.
-/

namespace OMA.P_mo_206188_R2_H1

theorem fib_le (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q]
    (hQ : ∀ A B : Subgroup Q, Nat.card A = Nat.card B → A = B) (d : ℕ) :
    (Finset.univ.filter (fun a : Q => orderOf a = d)).card ≤ Nat.totient d := by
  by_cases h : ∃ g : Q, orderOf g = d
  · obtain ⟨g, hg⟩ := h
    have hK : Fintype.card (Subgroup.zpowers g) = d := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
    have key := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers g) (d := d)
      (hK ▸ dvd_refl _)
    calc (Finset.univ.filter (fun a : Q => orderOf a = d)).card
        ≤ ((Finset.univ.filter (fun a : Subgroup.zpowers g => orderOf a = d)).map
            (Function.Embedding.subtype _)).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have heq : Subgroup.zpowers a = Subgroup.zpowers g :=
            hQ _ _ (by rw [Nat.card_zpowers, Nat.card_zpowers, ha, hg])
          have hmem : a ∈ Subgroup.zpowers g := heq ▸ Subgroup.mem_zpowers a
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coe_subtype]
          exact ⟨⟨a, hmem⟩, by rw [Subgroup.orderOf_mk, ha], rfl⟩
      _ = Nat.totient d := by rw [Finset.card_map, key]
  · push_neg at h
    have : Finset.univ.filter (fun a : Q => orderOf a = d) = ∅ := by
      ext a; simp [h a]
    rw [this]; simp

theorem cyc (Q : Type) [Group Q] [Finite Q]
    (hQ : ∀ A B : Subgroup Q, Nat.card A = Nat.card B → A = B) : IsCyclic Q := by
  classical
  haveI := Fintype.ofFinite Q
  apply isCyclic_of_card_pow_eq_one_le
  intro n hn
  rw [Finset.card_eq_sum_card_fiberwise (f := orderOf) (t := n.divisors)]
  · refine le_trans (Finset.sum_le_sum (fun d _ => ?_)) (Nat.sum_totient n).le
    refine le_trans (Finset.card_le_card ?_) (fib_le Q hQ d)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.2
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨orderOf_dvd_of_pow_eq_one ha, hn.ne'⟩

end OMA.P_mo_206188_R2_H1

open OMA.P_mo_206188_R2_H1 in
theorem OMA.solution : OMA.R_mo_206188_R2.H1 := by
  intro G _ _ H hN hyp
  let f := QuotientGroup.mk' H
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective H
  have hQ : ∀ A B : Subgroup (G ⧸ H), Nat.card A = Nat.card B → A = B := by
    intro A B hAB
    have hidx : A.index = B.index := by
      have h1 := A.card_mul_index
      have h2 := B.card_mul_index
      have hpos : 0 < Nat.card A := Nat.card_pos
      rw [hAB] at h1
      have hpos' : 0 < Nat.card B := Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_left hpos' (h1.trans h2.symm)
    have hker : ∀ C : Subgroup (G ⧸ H), H ≤ C.comap f := by
      intro C x hx
      simp only [Subgroup.mem_comap]
      have : f x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [this]; exact C.one_mem
    have hcK : Nat.card (A.comap f) = Nat.card (B.comap f) := by
      have i1 : (A.comap f).index = (B.comap f).index := by
        rw [Subgroup.index_comap_of_surjective _ hf, Subgroup.index_comap_of_surjective _ hf, hidx]
      have h1 := (A.comap f).card_mul_index
      have h2 := (B.comap f).card_mul_index
      rw [i1] at h1
      have hpos : 0 < (B.comap f).index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
      exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
    have := hyp _ _ (hker A) (hker B) hcK
    rw [← Subgroup.map_comap_eq_self_of_surjective hf A,
      ← Subgroup.map_comap_eq_self_of_surjective hf B, this]
  haveI := cyc (G ⧸ H) hQ
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ H)
  obtain ⟨g, rfl⟩ := hf q
  refine ⟨g, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hq (f x))
  have hk' : (QuotientGroup.mk (g ^ k) : G ⧸ H) = QuotientGroup.mk x := by
    rw [QuotientGroup.mk_zpow]; exact hk
  have hmem : (g ^ k)⁻¹ * x ∈ H := QuotientGroup.eq.mp hk'
  have : x = g ^ k * ((g ^ k)⁻¹ * x) := by group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers g k))
    (Subgroup.mem_sup_left hmem)
