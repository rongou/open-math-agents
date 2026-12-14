import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1
import Mathlib

open SimpleGraph ReconstructionConjecture
open scoped BigOperators

namespace OMA.Proof_Reconstruction_UniqueDegGap

private lemma ncard_neighborSet_eq_deg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card' (G.neighborSet v)]
  simp [Set.toFinset_card]

private lemma delete_edges_add_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  apply Nat.sub_add_cancel
  simpa only [G.card_incidenceFinset_eq_degree] using
    Finset.card_le_card (G.incidenceFinset_subset v)

private lemma sum_edges_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card) + 2 * G.edgeFinset.card =
      Fintype.card V * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  simp [delete_edges_add_deg]

private lemma deck_degrees_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V) (hσ : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set V))) :
    ∀ v : V, G.degree v = H.degree (σ v) := by
  have hv : ∀ v : V,
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card = (H.induce ({σ v}ᶜ : Set V)).edgeFinset.card :=
    fun v => (hσ v).some.card_edgeFinset_eq
  have hsum : (∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card) =
      ∑ w : V, (H.induce ({w}ᶜ : Set V)).edgeFinset.card :=
    Fintype.sum_equiv σ _ _ hv
  have hG := sum_edges_delete G
  have hH := sum_edges_delete H
  rw [← hsum] at hH
  have hsplit : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  rw [hsplit, Nat.add_mul] at hG hH
  have he : G.edgeFinset.card = H.edgeFinset.card :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2) (by omega)
  intro v
  have h1 := delete_edges_add_deg G v
  have h2 := delete_edges_add_deg H (σ v)
  rw [he, hv v] at h1
  omega

private lemma degree_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).degree x = G.degree x.1 - if G.Adj v x.1 then 1 else 0 := by
  classical
  have hf : G.neighborFinset x.1 ∩ ({v}ᶜ : Set V).toFinset = (G.neighborFinset x.1).erase v := by
    ext u
    simp [and_comm]
  have he := congrArg Finset.card (G.map_neighborFinset_induce x)
  simp only [Finset.card_map, card_neighborFinset_eq_degree, hf] at he
  rw [he]
  by_cases h : G.Adj v x.1
  · simp [h, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm)]
  · have h' : v ∉ G.neighborFinset x.1 := fun h0 => h ((G.mem_neighborFinset _ _).mp h0).symm
    simp [h, Finset.erase_eq_of_notMem h']

private def extendIso {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (v w : V) (φ : G.induce ({v}ᶜ : Set V) ≃g H.induce ({w}ᶜ : Set V))
    (hiff : ∀ x : ({v}ᶜ : Set V), G.Adj v x.1 ↔ H.Adj w (φ x).1) : G ≃g H where
  toFun x := if hx : x = v then w else (φ ⟨x, hx⟩).1
  invFun y := if hy : y = w then v else (φ.symm ⟨y, hy⟩).1
  left_inv x := by
    by_cases hx : x = v
    · subst hx; simp
    · simp only [dif_neg hx]
      have hne : (φ ⟨x, hx⟩).1 ≠ w := (φ ⟨x, hx⟩).2
      simp only [dif_neg hne]
      have hsym := φ.symm_apply_apply ⟨x, hx⟩
      exact congrArg Subtype.val hsym
  right_inv y := by
    by_cases hy : y = w
    · subst hy; simp
    · simp only [dif_neg hy]
      have hne : (φ.symm ⟨y, hy⟩).1 ≠ v := (φ.symm ⟨y, hy⟩).2
      simp only [dif_neg hne]
      have hsym := φ.apply_symm_apply ⟨y, hy⟩
      exact congrArg Subtype.val hsym
  map_rel_iff' {a b} := by
    change H.Adj (if hx : a = v then w else (φ ⟨a, hx⟩).1)
      (if hy : b = v then w else (φ ⟨b, hy⟩).1) ↔ G.Adj a b
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha; subst hb
      rw [dif_pos rfl]
      exact ⟨fun h => (H.ne_of_adj h rfl).elim, fun h => (G.ne_of_adj h rfl).elim⟩
    · subst ha
      rw [dif_pos rfl, dif_neg hb]
      exact (hiff ⟨b, hb⟩).symm
    · subst hb
      rw [dif_neg ha, dif_pos rfl]
      rw [H.adj_comm, G.adj_comm]
      exact (hiff ⟨a, ha⟩).symm
    · rw [dif_neg ha, dif_neg hb]
      exact φ.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

end OMA.Proof_Reconstruction_UniqueDegGap

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1.H1 := by
  classical
  intro V _ G H hn hHyp ⟨v, hgap⟩
  obtain ⟨σ, hσ⟩ := hHyp
  have hdeg_eq : ∀ x : V, G.degree x = H.degree (σ x) :=
    OMA.Proof_Reconstruction_UniqueDegGap.deck_degrees_eq hn G H σ hσ
  have hgap_deg : ∀ u w : V, G.Adj v u → G.degree u ≠ G.degree w + 1 := by
    intro u w hvu
    have h1 := hgap u w hvu
    rwa [OMA.Proof_Reconstruction_UniqueDegGap.ncard_neighborSet_eq_deg G u,
      OMA.Proof_Reconstruction_UniqueDegGap.ncard_neighborSet_eq_deg G w] at h1
  obtain ⟨φ⟩ := hσ v
  have hfwd : ∀ x : ({v}ᶜ : Set V), G.Adj v x.1 → H.Adj (σ v) (φ x).1 := by
    intro x hxv
    have hdeg_pos : 1 ≤ G.degree x.1 := by
      have hmem : v ∈ G.neighborFinset x.1 := (G.mem_neighborFinset x.1 v).mpr hxv.symm
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hmem⟩
    have hdx : (G.induce ({v}ᶜ : Set V)).degree x = G.degree x.1 - 1 := by
      rw [OMA.Proof_Reconstruction_UniqueDegGap.degree_induce_compl G v x, if_pos hxv]
    have hφdeg : (H.induce ({σ v}ᶜ : Set V)).degree (φ x) = (G.induce ({v}ᶜ : Set V)).degree x := by
      simp [φ.degree_eq x]
    by_contra hnot
    have hHdeg : (H.induce ({σ v}ᶜ : Set V)).degree (φ x) = H.degree (φ x).1 := by
      rw [OMA.Proof_Reconstruction_UniqueDegGap.degree_induce_compl H (σ v) (φ x), if_neg hnot,
        Nat.sub_zero]
    have hG_eq : G.degree (σ.symm (φ x).1) = H.degree (φ x).1 := by
      have htmp := hdeg_eq (σ.symm (φ x).1)
      rwa [σ.apply_symm_apply] at htmp
    have hbad : G.degree x.1 = G.degree (σ.symm (φ x).1) + 1 := by omega
    exact hgap_deg x.1 (σ.symm (φ x).1) hxv hbad
  let SG : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun x => G.Adj v x.1)
  let SH : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun x => H.Adj (σ v) (φ x).1)
  have hsub : SG ⊆ SH := by
    intro x hx
    simp only [SG, SH, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hfwd x hx
  have hcardG : SG.card = G.degree v := by
    have himg : SG.image Subtype.val = G.neighborFinset v := by
      ext y
      simp only [SG, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_neighborFinset]
      constructor
      · rintro ⟨x, hxv, rfl⟩; exact hxv
      · intro hvy
        have hne : y ≠ v := hvy.ne'
        exact ⟨⟨y, hne⟩, hvy, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      G.card_neighborFinset_eq_degree]
  have hcardH : SH.card = H.degree (σ v) := by
    have hinj : Function.Injective (fun x : ({v}ᶜ : Set V) => (φ x).1) :=
      Subtype.val_injective.comp φ.injective
    have himg : SH.image (fun x => (φ x).1) = H.neighborFinset (σ v) := by
      ext y
      simp only [SH, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_neighborFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hvy
        have hne : y ≠ σ v := hvy.ne'
        refine ⟨φ.symm ⟨y, hne⟩, ?_, ?_⟩
        · simpa [φ.apply_symm_apply] using hvy
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hne⟩)
    rw [← Finset.card_image_of_injective _ hinj, himg, H.card_neighborFinset_eq_degree]
  have heq : SG = SH := Finset.eq_of_subset_of_card_le hsub (by rw [hcardG, hcardH, hdeg_eq v])
  have hiff : ∀ x : ({v}ᶜ : Set V), G.Adj v x.1 ↔ H.Adj (σ v) (φ x).1 := by
    intro x
    have hx := Finset.ext_iff.mp heq x
    simpa only [SG, SH, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  exact ⟨OMA.Proof_Reconstruction_UniqueDegGap.extendIso v (σ v) φ hiff⟩
