import OMAStatements.S_mo_435179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  unfold OMA.S_mo_435179.DeMorganian
  constructor
  · intro hD a
    have h1 : ((aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)) ⊓ aᶜ ≤ w :=
      le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    have h2 : ((aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)) ⊓ aᶜᶜ ≤ w :=
      le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
    have h3 : ((aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)) ⊓ (aᶜ ⊔ aᶜᶜ) ≤ w := by
      rw [inf_sup_left]; exact sup_le h1 h2
    have hv : w ⊔ ((aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)) = w := by
      refine hD (w ⊔ ((aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w))) le_sup_left ⟨[aᶜ], ?_, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        exact compl_compl_compl a
      · simp only [List.foldr_cons, List.foldr_nil, inf_top_eq]
        apply le_antisymm
        · rw [inf_sup_right]
          exact sup_le le_rfl (le_inf h3 inf_le_right)
        · exact inf_le_inf_right _ le_sup_left
    exact le_sup_right.trans hv.le
  · intro h
    have aux : ∀ (us : List L), (∀ u ∈ us, (uᶜ)ᶜ = u) → ∀ v : L,
        v ⊓ us.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → v ≤ w := by
      intro us
      induction us with
      | nil => intro _ v hv; simpa using hv
      | cons u us ih =>
        intro hreg v hv
        have hu : (uᶜ)ᶜ = u := hreg u (List.mem_cons.mpr (Or.inl rfl))
        have ih' := ih (fun u' hu' => hreg u' (List.mem_cons.mpr (Or.inr hu')))
        have h1 : v ⊓ (u ⊔ uᶜ) ≤ w := by
          apply ih'
          rw [List.foldr_cons] at hv
          rw [inf_assoc]; exact hv
        have h2 : v ⊓ u ≤ w := (inf_le_inf_left _ le_sup_left).trans h1
        have h3 : v ⊓ uᶜ ≤ w := (inf_le_inf_left _ le_sup_right).trans h1
        refine le_trans (le_inf ?_ ?_) (h u)
        · exact le_himp_iff.mpr h3
        · rw [hu]; exact le_himp_iff.mpr h2
    rintro v hwv ⟨us, hreg, heq⟩
    exact le_antisymm (aux us hreg v (heq.le.trans inf_le_left)) hwv
