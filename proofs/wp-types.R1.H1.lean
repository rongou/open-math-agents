import OMAReductions.R_wp_types_R1

namespace OMA.Aux

open FirstOrder FirstOrder.Language

lemma conj_exists {L : FirstOrder.Language.{0,0}} (n : ℕ) (t : Finset (L.Formula (Fin n))) :
    ∃ ψ : L.Formula (Fin n), ∀ (K : Type) (sK : L.Structure K) (w : Fin n → K),
      ψ.Realize w ↔ ∀ φ ∈ t, φ.Realize w := by
  classical
  refine Finset.induction_on t ?_ ?_
  · refine ⟨⊤, fun K sK w => ?_⟩
    first | simp | simp [Formula.Realize]
  · intro a t _ ih
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨a ⊓ ψ, fun K sK w => ?_⟩
    rw [Finset.forall_mem_insert, ← hψ K sK w]
    first | exact Formula.realize_inf | simp [Formula.Realize]

lemma sent_exists {L : FirstOrder.Language.{0,0}} (n : ℕ) (ψ : L.Formula (Fin n)) :
    ∃ θ : L.Sentence, ∀ (K : Type) (sK : L.Structure K),
      Sentence.Realize K θ ↔ ∀ v : Fin n → K, ¬ ψ.Realize v := by
  classical
  first
  | exact ⟨Formula.iAlls (Fin n) (ψ.not.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)), fun K sK => by
      first
      | (unfold Sentence.Realize
         simp [Formula.realize_iAlls, Formula.realize_relabel, Formula.realize_not, Sum.elim_comp_inr])
      | simp [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Formula.realize_not, Sum.elim_comp_inr]⟩
  | exact ⟨Formula.iAlls (β := Fin n) (ψ.not.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)), fun K sK => by
      first
      | (unfold Sentence.Realize
         simp [Formula.realize_iAlls, Formula.realize_relabel, Formula.realize_not, Sum.elim_comp_inr])
      | simp [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Formula.realize_not, Sum.elim_comp_inr]⟩
  | exact ⟨Formula.iAlls (f := (Sum.inr : Fin n → Empty ⊕ Fin n)) ψ.not, fun K sK => by
      first
      | simp [Sentence.Realize, Formula.realize_iAlls]
      | (unfold Sentence.Realize; rw [Formula.realize_iAlls]; simp)⟩

lemma model_iff_emb {L : FirstOrder.Language} {M N : Type*} {sM : L.Structure M}
    {sN : L.Structure N} (f : M ↪ₑ[L] N) (T : L.Theory) : M ⊨ T ↔ N ⊨ T := by
  simp only [Theory.model_iff, f.map_sentence]

lemma omit_down {L : FirstOrder.Language} {M N : Type*} {sM : L.Structure M}
    {sN : L.Structure N} (f : N ↪ₑ[L] M) (Γ : Set (OMA.S_wp_types.PartialType L))
    (h : ∀ p ∈ Γ, ∀ v : Fin p.1 → M, ∃ φ ∈ p.2, ¬ φ.Realize v) :
    ∀ p ∈ Γ, ∀ v : Fin p.1 → N, ∃ φ ∈ p.2, ¬ φ.Realize v := by
  intro p hp v
  obtain ⟨φ, hφ, hn⟩ := h p hp (f ∘ v)
  exact ⟨φ, hφ, fun hr => hn ((f.map_formula φ v).2 hr)⟩

lemma omit_up {L : FirstOrder.Language.{0,0}} {M N : Type} {sM : L.Structure M}
    {sN : L.Structure N} (f : M ↪ₑ[L] N) (Γ : Set (OMA.S_wp_types.PartialType L))
    (hfin : ∀ p ∈ Γ, p.2.Finite)
    (h : ∀ p ∈ Γ, ∀ v : Fin p.1 → M, ∃ φ ∈ p.2, ¬ φ.Realize v) :
    ∀ p ∈ Γ, ∀ v : Fin p.1 → N, ∃ φ ∈ p.2, ¬ φ.Realize v := by
  intro p hp v
  obtain ⟨t, ht⟩ := (hfin p hp).exists_finset_coe
  obtain ⟨ψ, hψ⟩ := conj_exists p.1 t
  obtain ⟨θ, hθ⟩ := sent_exists p.1 ψ
  have hM : Sentence.Realize M θ := by
    rw [hθ M sM]
    intro w hw
    rw [hψ M sM] at hw
    obtain ⟨φ, hφ, hn⟩ := h p hp w
    exact hn (hw φ (by rw [← Finset.mem_coe, ht]; exact hφ))
  have hN : Sentence.Realize N θ := by
    first
    | exact (f.map_sentence θ).1 hM
    | exact (f.map_sentence θ).2 hM
  have hv := (hθ N sN).1 hN v
  rw [hψ N sN] at hv
  by_contra hcon
  push_neg at hcon
  exact hv (fun φ hφ => hcon φ (by rw [← ht]; exact Finset.mem_coe.2 hφ))

end OMA.Aux

theorem OMA.solution : OMA.R_wp_types_R1.H1 := by
  unfold OMA.R_wp_types_R1.H1
  intro L _ T Γ hΓ hcase hom
  obtain ⟨M, s, hM, hT, homit⟩ := hom
  letI : L.Structure M := s
  have hLc : L.card ≤ Cardinal.aleph0 := by
    first
    | exact Cardinal.mk_le_aleph0
    | exact (Cardinal.mk_le_aleph0 : Cardinal.mk L.Symbols ≤ _)
  have hc0 : Cardinal.aleph0 ≤ Cardinal.continuum := Cardinal.aleph0_lt_continuum.le
  haveI hMinf : Infinite M := by
    rw [Cardinal.infinite_iff, hM]
    exact Cardinal.aleph0_le_aleph _
  haveI : Nonempty M := by
    first
    | infer_instance
    | exact Cardinal.mk_ne_zero_iff.1 (by rw [hM]; exact (lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_aleph _)).ne')
  rcases hcase with hle | hfin
  · obtain ⟨S, -, hS⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq (L := L) (M := M)
      (∅ : Set M) Cardinal.continuum hc0 (by simp)
      (by first
          | (simp only [Cardinal.lift_id, Cardinal.lift_uzero]; exact hLc.trans hc0)
          | simpa using hLc.trans hc0
          | exact hLc.trans hc0)
      (by first
          | (simp only [Cardinal.lift_id, Cardinal.lift_uzero]; rw [hM]; exact hle)
          | simpa [hM] using hle
          | (rw [hM]; exact hle))
    refine ⟨S, inferInstance, ?_, ?_, ?_⟩
    · first
      | (simp only [Cardinal.lift_id, Cardinal.lift_uzero] at hS; exact hS)
      | simpa using hS
      | exact hS
    · exact (OMA.Aux.model_iff_emb S.subtype T).2 hT
    · exact OMA.Aux.omit_down S.subtype Γ homit
  · obtain ⟨N, hemb, hN⟩ := FirstOrder.Language.exists_elementaryEmbedding_card_eq (L := L) (M := M)
      (κ := Cardinal.continuum) hc0
      (by first
          | (simp only [Cardinal.lift_id, Cardinal.lift_uzero]; exact hLc.trans hc0)
          | simpa using hLc.trans hc0
          | exact hLc.trans hc0)
    refine ⟨N, N.str, hN, ?_, ?_⟩
    · rcases hemb with h | h
      · have f := h.some
        first
        | exact (OMA.Aux.model_iff_emb f T).1 hT
        | exact (OMA.Aux.model_iff_emb f T).2 hT
      · have f := h.some
        first
        | exact (OMA.Aux.model_iff_emb f T).1 hT
        | exact (OMA.Aux.model_iff_emb f T).2 hT
    · rcases hemb with h | h
      · have f := h.some
        first
        | exact OMA.Aux.omit_down f Γ homit
        | exact OMA.Aux.omit_up f Γ hfin homit
      · have f := h.some
        first
        | exact OMA.Aux.omit_down f Γ homit
        | exact OMA.Aux.omit_up f Γ hfin homit
