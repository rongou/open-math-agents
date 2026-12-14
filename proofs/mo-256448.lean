import OMAStatements.S_mo_256448

namespace OMA.Aux

variable {B : Type} [BooleanAlgebra B]

lemma l2 (a b c : B) : (a ⊔ c) ⊔ b \ c = (a ⊔ b) ⊔ c := by
  rw [sup_assoc, sup_assoc, sup_sdiff_self_right, sup_comm c b]
lemma l3 (a b c : B) : a \ c ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := by
  rw [sup_comm, l2, sup_comm b a]
lemma l4 (a b c : B) : (a ⊓ b) ⊔ c = (a ⊔ c) ⊓ (b ⊔ c) := sup_inf_right _ _ _
lemma l6 (a b c : B) : a \ c ⊓ b \ c = (a ⊓ b) \ c := inf_sdiff.symm
lemma l5 (a b c : B) : a \ c ⊓ (b ⊔ c) = (a ⊓ b) \ c := by
  simp only [sdiff_eq, inf_sup_left, inf_assoc, compl_inf_self, inf_bot_eq, sup_bot_eq]
  rw [inf_comm cᶜ b]
lemma l7 (a b c : B) : (a ⊔ c) ⊓ b \ c = (a ⊓ b) \ c := by
  rw [inf_comm, l5, inf_comm]
lemma s1 (a c : B) : symmDiff a (a \ c) ≤ c := by
  rw [symmDiff_def, sdiff_sdiff_right_self, sdiff_sdiff_self]
  simp
lemma s2 (a c : B) : symmDiff a (a ⊔ c) ≤ c := by
  rw [symmDiff_def, sdiff_eq_bot_iff.2 le_sup_left, sup_sdiff_left_self]
  simp

end OMA.Aux

open Order in
theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hg, hb⟩
    have h0 : g (x \ y) = ⊥ := by rw [map_sdiff]; exact sdiff_eq_bot_iff.2 hg
    refine ⟨fun e => ?_, ?_⟩
    · rw [e, map_top] at h0; exact top_ne_bot h0
    · have := hb (x \ y); rwa [h0, symmDiff_bot] at this
  · rintro ⟨hne, hle⟩
    classical
    have hdisj : Disjoint ((PFilter.principal (⊤ : A) : PFilter A) : Set A)
        ((Ideal.principal (x \ y) : Ideal A) : Set A) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      have h1 : (⊤ : A) ≤ z := PFilter.mem_principal.1 hz
      have h2 : z ≤ x \ y := Ideal.mem_principal.1 hz'
      exact hne (top_le_iff.1 (h1.trans h2))
    obtain ⟨J, hJ, hIJ, hJd⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
    have hxy : x \ y ∈ J := hIJ (Ideal.mem_principal_self)
    have htop : (⊤ : A) ∉ J := fun ht =>
      Set.disjoint_left.1 hJd (PFilter.mem_principal.2 le_rfl) ht
    have hbot : (⊥ : A) ∈ J := J.bot_mem
    have hsup : ∀ z w : A, z ⊔ w ∈ J ↔ z ∈ J ∧ w ∈ J := fun z w => Ideal.sup_mem_iff
    have hinf : ∀ z w : A, z ⊓ w ∈ J ↔ z ∈ J ∨ w ∈ J := fun z w =>
      ⟨hJ.mem_or_mem, fun h' => h'.elim (fun hz => J.lower inf_le_left hz)
        (fun hw => J.lower inf_le_right hw)⟩
    set c := h (x \ y)
    let g : BoundedLatticeHom A B :=
      { toFun := fun z => if z ∈ J then h z \ c else h z ⊔ c
        map_sup' := by
          intro z w
          simp only [hsup, map_sup]
          by_cases hz : z ∈ J <;> by_cases hw : w ∈ J
          · rw [if_pos ⟨hz, hw⟩, if_pos hz, if_pos hw, sup_sdiff]
          · rw [if_neg (fun h' => hw h'.2), if_pos hz, if_neg hw, OMA.Aux.l3]
          · rw [if_neg (fun h' => hz h'.1), if_neg hz, if_pos hw, OMA.Aux.l2]
          · rw [if_neg (fun h' => hz h'.1), if_neg hz, if_neg hw, sup_sup_distrib_right]
        map_inf' := by
          intro z w
          simp only [hinf, map_inf]
          by_cases hz : z ∈ J <;> by_cases hw : w ∈ J
          · rw [if_pos (Or.inl hz), if_pos hz, if_pos hw, OMA.Aux.l6]
          · rw [if_pos (Or.inl hz), if_pos hz, if_neg hw, OMA.Aux.l5]
          · rw [if_pos (Or.inr hw), if_neg hz, if_pos hw, OMA.Aux.l7]
          · rw [if_neg (by tauto), if_neg hz, if_neg hw, OMA.Aux.l4]
        map_top' := by simp [htop]
        map_bot' := by simp [hbot] }
    refine ⟨g, ?_, fun z => ?_⟩
    · have : g (x \ y) = ⊥ := by
        show (if x \ y ∈ J then h (x \ y) \ c else h (x \ y) ⊔ c) = ⊥
        rw [if_pos hxy, sdiff_self]
      rw [map_sdiff] at this
      exact sdiff_eq_bot_iff.1 this
    · refine le_trans ?_ hle
      show symmDiff (h z) (if z ∈ J then h z \ c else h z ⊔ c) ≤ c
      split_ifs
      · exact OMA.Aux.s1 _ _
      · exact OMA.Aux.s2 _ _
