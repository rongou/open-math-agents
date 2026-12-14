import OMAReductions.R_opg_goldbergs_conjecture_R1
open Finset

-- Step opg-goldbergs-conjecture.R1.H2: the counting lemma of the Goldberg-Seymour reduction.
-- Step of the reduction in PR #50422 by wispiANt.
-- Method: direct counting proof, no certificate and no computation. A colour missing at an end
-- of the uncoloured edge shows |U| is odd; every colour class has at least (|U| - 1) / 2 edges
-- inside U; summing over the k colours and adding the uncoloured edge gives the bound.
-- Source: Chen, Jing, Zang, arXiv:1901.10316v2, Theorem 2.2, (iv) implies (i)
-- (Stiebitz, Scheide, Toft, Favrholdt, Graph Edge Coloring, Theorem 1.4).

namespace OMA.GoldbergH2

theorem card_ends {V : Type} [Fintype V] [DecidableEq V] (z : Sym2 V) (h : ¬ z.IsDiag) :
    (univ.filter fun v => v ∈ z).card = 2 := by
  revert h
  induction z using Sym2.ind
  rename_i p q
  intro h
  have hpq : p ≠ q := fun hpq => h (Sym2.mk_isDiag_iff.mpr hpq)
  have hs : (univ.filter fun v => v ∈ s(p, q)) = {p, q} := by
    ext v
    simp [Sym2.mem_iff]
  rw [hs]
  exact card_pair hpq

theorem H2_statement :
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ,
    (∀ v : V, (univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
    ∀ (F : Finset E) (e : E), e ∈ F →
    ∀ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) →
      (∀ v ∈ ends e, v ∈ U) →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) →
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b) →
      k * (U.card / 2) < (F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).card := by
  intro V E _ _ _ ends hloop k hdeg F e he U ψ hprop heU helem hclosed hstrong
  classical
  obtain ⟨x, hx⟩ : ∃ x, x ∈ ends e := by
    have h2 := card_ends (ends e) (hloop e)
    obtain ⟨x, hx⟩ := card_pos.mp
      (by omega : 0 < (univ.filter fun v => v ∈ ends e).card)
    exact ⟨x, by simpa using hx⟩
  have hxU := heU x hx
  obtain ⟨α0, hα0⟩ : ∃ α0 : Fin k, ¬ ∃ a ∈ F, a ≠ e ∧ x ∈ ends a ∧ ψ a = α0 := by
    by_contra hcon
    push_neg at hcon
    have hsub : (univ : Finset (Fin k)) ⊆
        (F.filter (fun a => a ≠ e ∧ x ∈ ends a)).image ψ := by
      intro α _
      obtain ⟨a, haF, hae, hxa, hψ⟩ := hcon α
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨haF, hae, hxa⟩, hψ⟩
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := F.filter (fun a => a ≠ e ∧ x ∈ ends a)) (f := ψ)
    have h3 : F.filter (fun a => a ≠ e ∧ x ∈ ends a) ⊆
        (univ.filter fun a => x ∈ ends a).erase e := by
      intro a ha
      simp only [mem_filter] at ha
      simp [ha.2.1, ha.2.2]
    have h4 := card_le_card h3
    have h5 := card_erase_of_mem (s := univ.filter fun a => x ∈ ends a) (a := e)
      (by simpa using hx)
    have h6 := hdeg x
    simp only [card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨I, hI⟩ : ∃ I : Fin k → Finset E, ∀ α a,
      a ∈ I α ↔ a ∈ F ∧ a ≠ e ∧ ψ a = α ∧ ∀ v, v ∈ ends a → v ∈ U :=
    ⟨fun α => F.filter (fun a => a ≠ e ∧ ψ a = α ∧ ∀ v, v ∈ ends a → v ∈ U),
      fun α a => by simp only [mem_filter]⟩
  have hCeq0 : ∀ α, ((I α).biUnion fun a => univ.filter fun v => v ∈ ends a).card
      = 2 * (I α).card := by
    intro α
    rw [card_biUnion]
    · rw [sum_congr rfl (fun a _ => card_ends (ends a) (hloop a)), sum_const,
        smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      show Disjoint _ _
      rw [disjoint_left]
      intro v hva hvb
      simp only [mem_filter, mem_univ, true_and] at hva hvb
      have ha' := (hI α a).mp ha
      have hb' := (hI α b).mp hb
      exact hprop a ha'.1 b hb'.1 ha'.2.1 hb'.2.1 hab ⟨v, hva, hvb⟩
        (ha'.2.2.1.trans hb'.2.2.1.symm)
  obtain ⟨C, hCmem, hCeq⟩ : ∃ C : Fin k → Finset V,
      (∀ α v, v ∈ C α ↔ ∃ a ∈ I α, v ∈ ends a) ∧ ∀ α, (C α).card = 2 * (I α).card :=
    ⟨fun α => (I α).biUnion fun a => univ.filter fun v => v ∈ ends a,
      fun α v => by simp [mem_biUnion], hCeq0⟩
  have hlow : ∀ α, U.card ≤ 2 * (I α).card + 1 := by
    intro α
    rw [← hCeq α]
    by_cases hA : ∃ x' ∈ U, ¬ ∃ a ∈ F, a ≠ e ∧ x' ∈ ends a ∧ ψ a = α
    · obtain ⟨x', hx'U, hx'⟩ := hA
      have hsub : U ⊆ insert x' (C α) := by
        intro u hu
        by_cases hux : u = x'
        · simp [hux]
        · apply mem_insert_of_mem
          rcases helem u hu x' hx'U hux α with ⟨a, haF, hae, hua, hψ⟩ | h
          · refine (hCmem α u).mpr ⟨a, (hI α a).mpr ⟨haF, hae, hψ, ?_⟩, hua⟩
            intro v hv
            by_contra hvU
            obtain ⟨b, hbF, hbe, hxb, hψb⟩ :=
              hclosed a haF hae ⟨u, hu, hua⟩ ⟨v, hvU, hv⟩ x' hx'U
            exact hx' ⟨b, hbF, hbe, hxb, hψb.trans hψ⟩
          · exact absurd h hx'
      exact (card_le_card hsub).trans (card_insert_le _ _)
    · push_neg at hA
      by_cases hB : U ⊆ C α
      · exact (card_le_card hB).trans (Nat.le_succ _)
      · rw [not_subset] at hB
        obtain ⟨u0, hu0U, hu0C⟩ := hB
        obtain ⟨b0, hb0F, hb0e, hu0b, hψb0⟩ := hA u0 hu0U
        have hnot : ∀ u ∈ U, u ∉ C α → ∀ a ∈ F, a ≠ e → u ∈ ends a → ψ a = α →
            ∃ w, w ∉ U ∧ w ∈ ends a := by
          intro u hu huC a haF hae hua hψ
          by_contra hcon
          refine huC ((hCmem α u).mpr ⟨a, (hI α a).mpr ⟨haF, hae, hψ, ?_⟩, hua⟩)
          intro v hv
          by_contra hvU
          exact hcon ⟨v, hvU, hv⟩
        obtain ⟨w0, hw0U, hw0b⟩ := hnot u0 hu0U hu0C b0 hb0F hb0e hu0b hψb0
        have hsub : U ⊆ C α ∪ ((univ.filter fun v => v ∈ ends b0).filter
            fun v => v ∈ U) := by
          intro u hu
          by_cases huC : u ∈ C α
          · exact mem_union_left _ huC
          · apply mem_union_right
            obtain ⟨a, haF, hae, hua, hψ⟩ := hA u hu
            have hab : a = b0 := by
              by_contra hab
              obtain ⟨w, hwU, hwa⟩ := hnot u hu huC a haF hae hua hψ
              exact hstrong a haF b0 hb0F hae hb0e hab ⟨u, hu, hua⟩ ⟨w, hwU, hwa⟩
                ⟨u0, hu0U, hu0b⟩ ⟨w0, hw0U, hw0b⟩ (hψ.trans hψb0.symm)
            subst hab
            simp [hua, hu]
        have hS : ((univ.filter fun v => v ∈ ends b0).filter
            fun v => v ∈ U).card ≤ 1 := by
          have h2 := card_ends (ends b0) (hloop b0)
          have := card_lt_card
            (filter_ssubset.mpr ⟨w0, by simpa using hw0b, hw0U⟩ :
              ((univ.filter fun v => v ∈ ends b0).filter fun v => v ∈ U) ⊂
                (univ.filter fun v => v ∈ ends b0))
          omega
        have h1 := card_le_card hsub
        have h2 := card_union_le (C α)
          ((univ.filter fun v => v ∈ ends b0).filter fun v => v ∈ U)
        omega
  have hup : 2 * (I α0).card + 1 ≤ U.card := by
    rw [← hCeq α0]
    have hsub : C α0 ⊆ U.erase x := by
      intro v hv
      obtain ⟨a, ha, hva⟩ := (hCmem α0 v).mp hv
      obtain ⟨haF, hae, hψ, hall⟩ := (hI α0 a).mp ha
      refine mem_erase.mpr ⟨?_, hall v hva⟩
      rintro rfl
      exact hα0 ⟨a, haF, hae, hva, hψ⟩
    have h1 := card_le_card hsub
    have h2 := card_erase_of_mem hxU
    have h3 := card_pos.mpr ⟨x, hxU⟩
    omega
  have heG : e ∈ F.filter (fun a => ∀ v : V, v ∈ ends a → v ∈ U) :=
    mem_filter.mpr ⟨he, heU⟩
  have hcardG := card_erase_of_mem heG
  have hfib := card_eq_sum_card_fiberwise (f := ψ)
    (s := (F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).erase e) (t := univ)
    (by intro a _; exact mem_univ _)
  have hIeq : ∀ α, ((F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).erase e).filter
      (fun a => ψ a = α) = I α := by
    intro α
    ext a
    rw [hI]
    simp only [mem_filter, mem_erase]
    tauto
  rw [sum_congr rfl (fun α _ => congrArg card (hIeq α))] at hfib
  have hsum : (univ : Finset (Fin k)).card • (U.card / 2) ≤ ∑ α, (I α).card :=
    card_nsmul_le_sum _ _ _ (fun α _ => by
      have := hlow α
      have := hlow α0
      omega)
  rw [smul_eq_mul, card_univ, Fintype.card_fin] at hsum
  have hpos := card_pos.mpr ⟨e, heG⟩
  omega

end OMA.GoldbergH2

theorem OMA.solution : OMA.R_opg_goldbergs_conjecture_R1.H2 :=
  OMA.GoldbergH2.H2_statement
