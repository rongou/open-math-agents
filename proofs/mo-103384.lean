import OMAStatements.S_mo_103384
import Mathlib

/- Crux:
  For every n : ℕ, every F : Finset (Finset ℕ), every σ : Finset ℕ,
  and every v : ℕ, if 2 ≤ n, IsClosedPseudomanifold n F, σ ∈ F,
  and (∀ T ∈ F, v ∉ T), then for every ρ : Finset ℕ with ρ.card = n,
  writing G := stellarSubdivFacets F σ v,
  (v ∉ ρ → faceDeg G ρ = faceDeg F ρ) and
  (v ∈ ρ → faceDeg G ρ = if ρ.erase v ⊆ σ then 2 else 0).
-/

open Finset
open OMA.S_mo_103384

private theorem mem_faces {F : Finset (Finset ℕ)} {m : ℕ} {τ : Finset ℕ} :
    τ ∈ facesOfCard F m ↔ τ.card = m ∧ ∃ T ∈ F, τ ⊆ T := by
  simp only [facesOfCard, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨T, hT, hsub, hcard⟩
    exact ⟨hcard, T, hT, hsub⟩
  · rintro ⟨hcard, T, hT, hsub⟩
    exact ⟨T, hT, hsub, hcard⟩

private theorem fVec_top {n : ℕ} {F : Finset (Finset ℕ)}
    (h : ∀ T ∈ F, (T : Finset ℕ).card = n + 1) : fVec F n = F.card := by
  unfold fVec
  congr 1
  ext τ
  rw [mem_faces]
  constructor
  · rintro ⟨hc, T, hT, hs⟩
    rwa [eq_of_subset_of_card_le hs (by rw [hc, h T hT])]
  · exact fun hτ => ⟨h τ hτ, τ, hτ, Subset.rfl⟩

private theorem insert_injective_fresh {v : ℕ} {s : Finset (Finset ℕ)}
    (hv : ∀ τ ∈ s, v ∉ τ) :
    Set.InjOn (fun τ => insert v τ) (↑s : Set (Finset ℕ)) := by
  intro A hA B hB hab
  have hab' := congrArg (fun t : Finset ℕ => t.erase v) hab
  simpa [erase_insert, hv A hA, hv B hB] using hab'

private theorem stellar_image_inj {σ : Finset ℕ} {v : ℕ} (hv : v ∉ σ) :
    Set.InjOn (fun w => insert v (σ.erase w)) (↑σ : Set ℕ) := by
  intro a ha b hb hab
  change insert v (σ.erase a) = insert v (σ.erase b) at hab
  by_contra hne
  have h : a ∈ insert v (σ.erase b) :=
    mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
  rw [← hab, mem_insert, mem_erase] at h
  exact h.elim (fun e => hv (e ▸ ha)) (fun h => h.1 rfl)

private theorem subset_new_facet {ρ σ : Finset ℕ} {v w : ℕ} (hv : v ∉ σ)
    (hw : w ∈ σ) :
    ρ ⊆ insert v (σ.erase w) ↔ ρ.erase v ⊆ σ ∧ w ∉ ρ := by
  have hwv : w ≠ v := fun e => hv (e ▸ hw)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxv, hxρ⟩ := mem_erase.mp hx
      exact (mem_erase.mp ((mem_insert.mp (h hxρ)).resolve_left hxv)).2
    · intro hwρ
      exact (mem_erase.mp ((mem_insert.mp (h hwρ)).resolve_left hwv)).1 rfl
  · rintro ⟨h, hwρ⟩ x hx
    by_cases hxv : x = v
    · exact mem_insert.mpr (Or.inl hxv)
    · exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => hwρ (e ▸ hx), h (mem_erase.mpr ⟨hxv, hx⟩)⟩)

private theorem stellar_degree {F : Finset (Finset ℕ)} {σ ρ : Finset ℕ} {v : ℕ}
    (hσ : σ ∈ F) (hv : ∀ T ∈ F, v ∉ T) :
    faceDeg (stellarSubdivFacets F σ v) ρ =
      ((F.filter (fun T => ρ ⊆ T)).erase σ).card +
      (if ρ.erase v ⊆ σ then (σ \ ρ).card else 0) := by
  classical
  have hvσ := hv σ hσ
  have hd : Disjoint (F.erase σ) (σ.image fun w => insert v (σ.erase w)) := by
    apply disjoint_left.mpr
    intro T hT hnew
    obtain ⟨w, _, rfl⟩ := mem_image.mp hnew
    exact hv _ (mem_of_mem_erase hT) (mem_insert_self _ _)
  have hf : (F.erase σ).filter (fun T => ρ ⊆ T) =
      (F.filter (fun T => ρ ⊆ T)).erase σ := by
    ext T
    simp only [mem_filter, mem_erase]
    tauto
  have hn : ((σ.image fun w => insert v (σ.erase w)).filter (fun T => ρ ⊆ T)) =
      ((σ \ ρ).filter (fun _ => ρ.erase v ⊆ σ)).image
        (fun w => insert v (σ.erase w)) := by
    ext T
    simp only [mem_filter, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      obtain ⟨hsub, hwρ⟩ := (subset_new_facet hvσ hw).mp h
      exact ⟨w, ⟨⟨hw, hwρ⟩, hsub⟩, rfl⟩
    · rintro ⟨w, ⟨⟨hw, hwρ⟩, hsub⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (subset_new_facet hvσ hw).mpr ⟨hsub, hwρ⟩⟩
  have hi : Set.InjOn (fun w => insert v (σ.erase w))
      (↑((σ \ ρ).filter fun _ => ρ.erase v ⊆ σ) : Set ℕ) := by
    apply (stellar_image_inj hvσ).mono
    intro w hw
    exact (mem_sdiff.mp (mem_filter.mp hw).1).1
  unfold faceDeg stellarSubdivFacets
  rw [filter_union, card_union_of_disjoint
    (hd.mono (filter_subset _ _) (filter_subset _ _)), hf, hn, card_image_of_injOn hi]
  split_ifs <;> simp_all

private theorem stellar_ridge_degree {n : ℕ} {F : Finset (Finset ℕ)}
    {σ ρ : Finset ℕ} {v : ℕ} (hσ : σ ∈ F) (hs : σ.card = n + 1)
    (hv : ∀ T ∈ F, v ∉ T) (hr : ρ.card = n) :
    (v ∉ ρ → faceDeg (stellarSubdivFacets F σ v) ρ = faceDeg F ρ) ∧
    (v ∈ ρ → faceDeg (stellarSubdivFacets F σ v) ρ =
      if ρ.erase v ⊆ σ then 2 else 0) := by
  classical
  rw [stellar_degree hσ hv]
  constructor
  · intro hvr
    rw [erase_eq_of_notMem hvr]
    by_cases hsub : ρ ⊆ σ
    · have hm : σ ∈ F.filter (fun T => ρ ⊆ T) := mem_filter.mpr ⟨hσ, hsub⟩
      have hp := card_pos.mpr ⟨σ, hm⟩
      rw [if_pos hsub, card_erase_of_mem hm, card_sdiff_of_subset hsub, hs, hr]
      unfold faceDeg
      omega
    · have hm : σ ∉ F.filter (fun T => ρ ⊆ T) := fun h => hsub (mem_filter.mp h).2
      rw [if_neg hsub, erase_eq_of_notMem hm, Nat.add_zero]
      rfl
  · intro hvr
    have hn : 0 < n := hr ▸ card_pos.mpr ⟨v, hvr⟩
    have hf : F.filter (fun T => ρ ⊆ T) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨hTF, hsub⟩ := mem_filter.mp hT
      exact hv T hTF (hsub hvr)
    have hd : σ \ ρ = σ \ ρ.erase v := by
      ext x
      simp only [mem_sdiff, mem_erase]
      constructor
      · exact fun ⟨hx, hnot⟩ => ⟨hx, fun h => hnot h.2⟩
      · exact fun ⟨hx, hnot⟩ =>
          ⟨hx, fun h => hnot ⟨fun e => hv σ hσ (e ▸ hx), h⟩⟩
    rw [hf, erase_empty, card_empty, Nat.zero_add]
    by_cases hsub : ρ.erase v ⊆ σ
    · rw [if_pos hsub, if_pos hsub, hd, card_sdiff_of_subset hsub,
        card_erase_of_mem hvr, hs, hr]
      omega
    · rw [if_neg hsub, if_neg hsub]

private theorem faceDeg_pos {F : Finset (Finset ℕ)} {τ : Finset ℕ} :
    0 < faceDeg F τ ↔ ∃ T ∈ F, τ ⊆ T := by
  rw [faceDeg, card_pos]
  change (∃ T, T ∈ F.filter (fun T => τ ⊆ T)) ↔ _
  simp

private theorem stellar_pure {n : ℕ} {F : Finset (Finset ℕ)}
    {σ : Finset ℕ} {v : ℕ} (hF : ∀ T ∈ F, (T : Finset ℕ).card = n + 1)
    (hσ : σ ∈ F) (hv : ∀ T ∈ F, v ∉ T) :
    ∀ T ∈ stellarSubdivFacets F σ v, (T : Finset ℕ).card = n + 1 := by
  intro T hT
  rcases mem_union.mp hT with hT | hT
  · exact hF T (mem_of_mem_erase hT)
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hT
    rw [card_insert_of_notMem (fun h => hv σ hσ (mem_of_mem_erase h)),
      card_erase_of_mem hw, hF σ hσ]
    omega

private theorem stellar_closed {n : ℕ} {F : Finset (Finset ℕ)}
    {σ : Finset ℕ} {v : ℕ} (hF : IsClosedPseudomanifold n F)
    (hσ : σ ∈ F) (hv : ∀ T ∈ F, v ∉ T) :
    IsClosedPseudomanifold n (stellarSubdivFacets F σ v) := by
  refine ⟨?_, stellar_pure hF.2.1 hσ hv, ?_⟩
  · have hp : 0 < σ.card := by rw [hF.2.1 σ hσ]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hp
    exact ⟨_, mem_union_right _ (mem_image_of_mem _ hw)⟩
  · intro ρ hr he
    have hp := faceDeg_pos.mpr he
    change faceDeg (stellarSubdivFacets F σ v) ρ = 2
    obtain ⟨ho, hn⟩ := stellar_ridge_degree hσ (hF.2.1 σ hσ) hv hr
    by_cases hvr : v ∈ ρ
    · rw [hn hvr] at hp ⊢
      split_ifs at hp ⊢ <;> omega
    · rw [ho hvr] at hp ⊢
      exact hF.2.2 ρ hr (faceDeg_pos.mp hp)

private theorem stellar_facet_count {n : ℕ} {F : Finset (Finset ℕ)}
    {σ : Finset ℕ} {v : ℕ} (hF : IsClosedPseudomanifold n F)
    (hσ : σ ∈ F) (hv : ∀ T ∈ F, v ∉ T) :
    fVec (stellarSubdivFacets F σ v) n = fVec F n + n := by
  rw [fVec_top (stellar_pure hF.2.1 hσ hv), fVec_top hF.2.1]
  have hd : Disjoint (F.erase σ) (σ.image fun w => insert v (σ.erase w)) := by
    apply disjoint_left.mpr
    intro T hT hnew
    obtain ⟨w, _, rfl⟩ := mem_image.mp hnew
    exact hv _ (mem_of_mem_erase hT) (mem_insert_self _ _)
  have hp : 0 < F.card := card_pos.mpr ⟨σ, hσ⟩
  unfold stellarSubdivFacets
  rw [card_union_of_disjoint hd, card_erase_of_mem hσ,
    card_image_of_injOn (stellar_image_inj (hv σ hσ)), hF.2.1 σ hσ]
  omega

private theorem omit_of_card_lt {s t : Finset ℕ} (hs : s ⊆ t)
    (hlt : s.card < t.card) : ∃ w ∈ t, w ∉ s := by
  have hp : 0 < (t \ s).card := by rw [card_sdiff_of_subset hs]; omega
  obtain ⟨w, hw⟩ := card_pos.mp hp
  exact ⟨w, (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩

private theorem stellar_faces {n m : ℕ} {F : Finset (Finset ℕ)}
    {σ : Finset ℕ} {v : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hσ : σ ∈ F) (hs : σ.card = n + 1) (hv : ∀ T ∈ F, v ∉ T) :
    facesOfCard (stellarSubdivFacets F σ v) m =
      facesOfCard F m ∪ (σ.powersetCard (m - 1)).image (fun τ => insert v τ) := by
  ext τ
  rw [mem_union, mem_faces, mem_faces]
  constructor
  · rintro ⟨hc, T, hT, hsub⟩
    rcases mem_union.mp hT with hT | hT
    · exact Or.inl ⟨hc, T, mem_of_mem_erase hT, hsub⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hT
      have he := ((subset_new_facet (hv σ hσ) hw).mp hsub).1
      by_cases hvt : v ∈ τ
      · exact Or.inr (mem_image.mpr ⟨τ.erase v,
          mem_powersetCard.mpr ⟨he, by rw [card_erase_of_mem hvt, hc]⟩, insert_erase hvt⟩)
      · rw [erase_eq_of_notMem hvt] at he
        exact Or.inl ⟨hc, σ, hσ, he⟩
  · rintro (⟨hc, T, hT, hsub⟩ | hnew)
    · refine ⟨hc, ?_⟩
      by_cases hTσ : T = σ
      · subst T
        obtain ⟨w, hw, hwt⟩ := omit_of_card_lt hsub (by omega)
        exact ⟨_, mem_union_right _ (mem_image_of_mem _ hw),
          (subset_new_facet (hv σ hσ) hw).mpr ⟨(erase_subset _ _).trans hsub, hwt⟩⟩
      · exact ⟨T, mem_union_left _ (mem_erase.mpr ⟨hTσ, hT⟩), hsub⟩
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp hnew
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hS
      have hvS : v ∉ S := fun h => hv σ hσ (hsub h)
      obtain ⟨w, hw, hwS⟩ := omit_of_card_lt hsub (by omega)
      refine ⟨by rw [card_insert_of_notMem hvS, hc]; omega,
        _, mem_union_right _ (mem_image_of_mem _ hw), ?_⟩
      apply (subset_new_facet (hv σ hσ) hw).mpr
      refine ⟨by simpa [erase_insert, hvS] using hsub, ?_⟩
      exact fun h => (mem_insert.mp h).elim (fun e => hv σ hσ (e ▸ hw)) hwS

private theorem stellar_face_count {n m : ℕ} {F : Finset (Finset ℕ)}
    {σ : Finset ℕ} {v : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hσ : σ ∈ F) (hs : σ.card = n + 1) (hv : ∀ T ∈ F, v ∉ T) :
    (facesOfCard (stellarSubdivFacets F σ v) m).card =
      (facesOfCard F m).card + (n + 1).choose (n + 1 - (m - 1)) := by
  have hd : Disjoint (facesOfCard F m)
      ((σ.powersetCard (m - 1)).image (fun τ => insert v τ)) := by
    apply disjoint_left.mpr
    intro τ ht hnew
    obtain ⟨_, T, hT, hsub⟩ := mem_faces.mp ht
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hnew
    exact hv T hT (hsub (mem_insert_self _ _))
  have hi := insert_injective_fresh (v := v) (s := σ.powersetCard (m - 1))
    (fun τ ht hvτ => hv σ hσ ((mem_powersetCard.mp ht).1 hvτ))
  rw [stellar_faces hm hmn hσ hs hv, card_union_of_disjoint hd,
    card_image_of_injOn hi, card_powersetCard, hs, Nat.choose_symm (by omega)]

private theorem incidence_sum {n m : ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ T ∈ F, (T : Finset ℕ).card = n + 1) :
    (∑ τ ∈ facesOfCard F m, faceDeg F τ) = (n + 1).choose m * F.card := by
  classical
  calc
    _ = ∑ τ ∈ facesOfCard F m, ∑ T ∈ F, if τ ⊆ T then 1 else 0 := by
      apply sum_congr rfl
      intro τ _
      rw [faceDeg, ← sum_filter]
      simp
    _ = ∑ T ∈ F, ∑ τ ∈ facesOfCard F m, if τ ⊆ T then 1 else 0 :=
      sum_comm
    _ = ∑ T ∈ F, (n + 1).choose m := by
      apply sum_congr rfl
      intro T hT
      have he : (facesOfCard F m).filter (fun τ => τ ⊆ T) = T.powersetCard m := by
        ext τ
        simp only [mem_filter, mem_faces, mem_powersetCard]
        exact ⟨fun ⟨⟨hc, _⟩, hsub⟩ => ⟨hsub, hc⟩,
          fun ⟨hsub, hc⟩ => ⟨⟨hc, T, hT, hsub⟩, hsub⟩⟩
      rw [← sum_filter, he]
      simp [hF T hT]
    _ = _ := by simp [Nat.mul_comm]

private theorem ridge_count {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) :
    2 * fVec F (n - 1) = (n + 1) * fVec F n := by
  have h := incidence_sum (m := n) hF.2.1
  have hsum : (∑ τ ∈ facesOfCard F n, faceDeg F τ) =
      ∑ _ ∈ facesOfCard F n, 2 := by
    apply sum_congr rfl
    intro τ hτ
    obtain ⟨hc, he⟩ := mem_faces.mp hτ
    exact hF.2.2 τ hc he
  have hc := Nat.choose_symm (show n ≤ n + 1 by omega)
  have hcn : (n + 1).choose n = n + 1 := by
    rw [← hc, show n + 1 - n = 1 by omega, Nat.choose_one_right]
  rw [hsum, hcn, ← fVec_top hF.2.1] at h
  simpa [fVec, show n - 1 + 1 = n by omega, Nat.mul_comm] using h

private theorem bone_count_pos {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) : 0 < fVec F (n - 2) := by
  obtain ⟨T, hT⟩ := hF.1
  have hTc := hF.2.1 T hT
  obtain ⟨τ, hsub, hc⟩ := exists_subset_card_eq (s := T) (n := n - 2 + 1) (by omega)
  exact card_pos.mpr ⟨τ, mem_faces.mpr ⟨hc, T, hT, hsub⟩⟩

private theorem ridge_neighbor {n : ℕ} {F : Finset (Finset ℕ)} {T : Finset ℕ}
    {a : ℕ} (hF : IsClosedPseudomanifold n F) (hT : T ∈ F) (ha : a ∈ T) :
    ∃ U ∈ F, U ≠ T ∧ T.erase a ⊆ U := by
  have hc : (T.erase a).card = n := by
    rw [card_erase_of_mem ha, hF.2.1 T hT]
    omega
  have htwo := hF.2.2 (T.erase a) hc ⟨T, hT, erase_subset _ _⟩
  have hm : T ∈ F.filter (fun U => T.erase a ⊆ U) :=
    mem_filter.mpr ⟨hT, erase_subset _ _⟩
  have hp : 0 < ((F.filter (fun U => T.erase a ⊆ U)).erase T).card := by
    rw [card_erase_of_mem hm, htwo]
    decide
  obtain ⟨U, hU⟩ := card_pos.mp hp
  obtain ⟨hne, hmem⟩ := mem_erase.mp hU
  exact ⟨U, (mem_filter.mp hmem).1, hne, (mem_filter.mp hmem).2⟩

private theorem bone_degree_ge {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) :
    ∀ τ ∈ facesOfCard F (n - 1), 3 ≤ faceDeg F τ := by
  intro τ hτ
  obtain ⟨hc, T, hT, hsub⟩ := mem_faces.mp hτ
  have hTc := hF.2.1 T hT
  have hd : (T \ τ).card = 2 := by
    rw [card_sdiff_of_subset hsub, hTc, hc]
    omega
  obtain ⟨a, ha⟩ : (T \ τ).Nonempty := card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : ((T \ τ).erase a).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem ha, hd]
    decide)
  obtain ⟨hba, hb'⟩ := mem_erase.mp hb
  obtain ⟨haT, haτ⟩ := mem_sdiff.mp ha
  obtain ⟨hbT, hbτ⟩ := mem_sdiff.mp hb'
  obtain ⟨A, hA, hAT, hAs⟩ := ridge_neighbor hF hT haT
  obtain ⟨B, hB, hBT, hBs⟩ := ridge_neighbor hF hT hbT
  have hAB : A ≠ B := by
    intro he
    subst B
    apply hAT
    apply (eq_of_subset_of_card_le ?_ (by rw [hF.2.1 T hT, hF.2.1 A hA])).symm
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact hBs (mem_erase.mpr ⟨Ne.symm hba, haT⟩)
    · exact hAs (mem_erase.mpr ⟨hxa, hx⟩)
  have hτA : τ ⊆ A := fun _ hx => hAs (mem_erase.mpr
    ⟨fun he => haτ (he ▸ hx), hsub hx⟩)
  have hτB : τ ⊆ B := fun _ hx => hBs (mem_erase.mpr
    ⟨fun he => hbτ (he ▸ hx), hsub hx⟩)
  have h3 : ({A, B, T} : Finset (Finset ℕ)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hAB, hAT]),
      card_insert_of_notMem (by simp [hBT]), card_singleton]
  rw [← h3]
  apply card_le_card
  intro U hU
  simp only [mem_insert, mem_singleton] at hU
  obtain rfl | rfl | rfl := hU
  · exact mem_filter.mpr ⟨hA, hτA⟩
  · exact mem_filter.mpr ⟨hB, hτB⟩
  · exact mem_filter.mpr ⟨hT, hsub⟩

private theorem avg_ge_three {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) : (3 : ℚ) ≤ avgBoneDeg n F := by
  have hpos : (0 : ℚ) < (fVec F (n - 2) : ℚ) := by exact_mod_cast bone_count_pos hn hF
  have hcard : (facesOfCard F (n - 1)).card = fVec F (n - 2) := by
    simp only [fVec]
    rw [show n - 2 + 1 = n - 1 by omega]
  rw [avgBoneDeg, le_div_iff₀ hpos]
  calc
    _ = ∑ _ ∈ facesOfCard F (n - 1), (3 : ℚ) := by simp [hcard, mul_comm]
    _ ≤ _ := sum_le_sum (fun τ ht => by exact_mod_cast bone_degree_ge hn hF τ ht)

private theorem choose_two_rat (n : ℕ) :
    ((n + 1).choose 2 : ℚ) = (n : ℚ) * (n + 1) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).2
  have h : (n + 1).choose 2 * 2 = n * (n + 1) := by
    simpa [Nat.mul_comm] using Nat.choose_succ_right_eq (n + 1) 1
  exact_mod_cast h

private theorem bone_incidence_sum {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) :
    (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n := by
  have h := incidence_sum (m := n - 1) hF.2.1
  rw [fVec_top hF.2.1, ← Nat.choose_symm (show 2 ≤ n + 1 by omega),
    show n + 1 - 2 = n - 1 by omega]
  exact h

private theorem avg_as_facets {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) :
    avgBoneDeg n F =
      ((n + 1).choose 2 : ℚ) * (fVec F n : ℚ) / (fVec F (n - 2) : ℚ) := by
  have h := bone_incidence_sum hn hF
  have hq : (∑ τ ∈ facesOfCard F (n - 1), (faceDeg F τ : ℚ)) =
      ((n + 1).choose 2 : ℚ) * (fVec F n : ℚ) := by exact_mod_cast h
  rw [avgBoneDeg, hq]

private theorem avg_formula {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) :
    avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) *
      ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) := by
  rw [avg_as_facets hn hF, choose_two_rat]
  ring

private theorem avg_as_ridges {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) :
    avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ)) := by
  have hr : (2 : ℚ) * (fVec F (n - 1) : ℚ) = (n + 1) * (fVec F n : ℚ) := by
    exact_mod_cast ridge_count hn hF
  rw [avg_formula hn hF]
  calc
    _ = (n : ℚ) * (((n + 1) * (fVec F n : ℚ)) / 2 / (fVec F (n - 2) : ℚ)) := by ring
    _ = _ := by rw [← hr]; ring

private theorem simplex_faces {n m : ℕ} (hm : m ≤ n + 1) :
    facesOfCard (simplexBoundaryFacets n) m = (range (n + 2)).powersetCard m := by
  ext τ
  rw [mem_faces, mem_powersetCard]
  constructor
  · rintro ⟨hc, T, hT, hsub⟩
    exact ⟨hsub.trans (mem_powersetCard.mp hT).1, hc⟩
  · rintro ⟨hsub, hc⟩
    obtain ⟨T, hτT, hTr, hTc⟩ := exists_subsuperset_card_eq hsub
      (n := n + 1) (by omega) (by simp)
    exact ⟨hc, T, mem_powersetCard.mpr ⟨hTr, hTc⟩, hτT⟩

private theorem simplex_degree {n : ℕ} {τ : Finset ℕ}
    (hτ : τ ⊆ range (n + 2)) : faceDeg (simplexBoundaryFacets n) τ = n + 2 - τ.card := by
  let S := range (n + 2)
  have hSc : S.card = n + 2 := card_range _
  have hfilter : (S.powersetCard (n + 1)).filter (fun T => τ ⊆ T) =
      (S \ τ).image (fun w => S.erase w) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hTS, hc⟩, hτT⟩
      obtain ⟨w, hw, hwT⟩ := omit_of_card_lt hTS (by omega)
      have hT : T ⊆ S.erase w := fun _ hx =>
        mem_erase.mpr ⟨fun e => hwT (e ▸ hx), hTS hx⟩
      have he : T = S.erase w := eq_of_subset_of_card_le hT (by
        rw [card_erase_of_mem hw, hSc, hc]
        omega)
      exact ⟨w, ⟨hw, fun h => hwT (hτT h)⟩, he.symm⟩
    · rintro ⟨w, ⟨hw, hwτ⟩, rfl⟩
      exact ⟨⟨erase_subset _ _, by rw [card_erase_of_mem hw, hSc]; omega⟩,
        fun _ hx => mem_erase.mpr ⟨fun e => hwτ (e ▸ hx), hτ hx⟩⟩
  have hi : Set.InjOn (fun w => S.erase w) (↑(S \ τ) : Set ℕ) := by
    intro a ha b hb hab
    change S.erase a = S.erase b at hab
    by_contra hab'
    have h : a ∈ S.erase b := mem_erase.mpr ⟨hab', (mem_sdiff.mp ha).1⟩
    rw [← hab] at h
    exact (mem_erase.mp h).1 rfl
  change ((S.powersetCard (n + 1)).filter (fun T => τ ⊆ T)).card = _
  rw [hfilter, card_image_of_injOn hi, card_sdiff_of_subset hτ, hSc]

private theorem simplex_closed (n : ℕ) : IsClosedPseudomanifold n (simplexBoundaryFacets n) := by
  refine ⟨?_, fun T hT => (mem_powersetCard.mp hT).2, ?_⟩
  · obtain ⟨T, hsub, hc⟩ := exists_subset_card_eq
      (s := range (n + 2)) (n := n + 1) (by simp)
    exact ⟨T, mem_powersetCard.mpr ⟨hsub, hc⟩⟩
  · rintro ρ hc ⟨T, hT, hsub⟩
    change faceDeg (simplexBoundaryFacets n) ρ = 2
    rw [simplex_degree (hsub.trans (mem_powersetCard.mp hT).1), hc]
    omega

private theorem simplex_fVec {n k : ℕ} (hk : k ≤ n) :
    fVec (simplexBoundaryFacets n) k = (n + 2).choose (n + 2 - (k + 1)) := by
  rw [fVec, simplex_faces (by omega), card_powersetCard, card_range,
    Nat.choose_symm (by omega)]

private theorem simplex_bone_degree {n : ℕ} (hn : 2 ≤ n) :
    ∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      faceDeg (simplexBoundaryFacets n) τ = 3 := by
  intro τ hτ
  rw [simplex_faces (by omega), mem_powersetCard] at hτ
  rw [simplex_degree hτ.1, hτ.2]
  omega

private theorem simplex_average {n : ℕ} (hn : 2 ≤ n) :
    avgBoneDeg n (simplexBoundaryFacets n) = 3 := by
  have hp : (0 : ℚ) < (fVec (simplexBoundaryFacets n) (n - 2) : ℚ) := by
    exact_mod_cast bone_count_pos hn (simplex_closed n)
  have hc : (facesOfCard (simplexBoundaryFacets n) (n - 1)).card =
      fVec (simplexBoundaryFacets n) (n - 2) := by
    rw [fVec, show n - 2 + 1 = n - 1 by omega]
  rw [avgBoneDeg, div_eq_iff hp.ne', ← hc]
  calc
    _ = ∑ _ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1), (3 : ℚ) := by
      apply sum_congr rfl
      intro τ hτ
      rw [simplex_bone_degree hn τ hτ]
      norm_num
    _ = _ := by simp [mul_comm]

private theorem weighted_average_order {a c x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    let b := (a * x + c * y) / (x + y)
    (a < c → a < b ∧ b < c) ∧ (c < a → c < b ∧ b < a) ∧ (a = c → b = c) := by
  dsimp only
  have hp := add_pos hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro h
    constructor
    · apply (lt_div_iff₀ hp).2
      nlinarith only [mul_lt_mul_of_pos_right h hy]
    · apply (div_lt_iff₀ hp).2
      nlinarith only [mul_lt_mul_of_pos_right h hx]
  · intro h
    constructor
    · apply (lt_div_iff₀ hp).2
      nlinarith only [mul_lt_mul_of_pos_right h hx]
    · apply (div_lt_iff₀ hp).2
      nlinarith only [mul_lt_mul_of_pos_right h hy]
  · intro h
    rw [h, ← mul_add, mul_div_cancel_right₀ _ hp.ne']

private theorem stellar_motion {n : ℕ} {F G : Finset (Finset ℕ)} (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) (hG : IsClosedPseudomanifold n G)
    (hTop : fVec G n = fVec F n + n)
    (hBone : fVec G (n - 2) = fVec F (n - 2) + (n + 1).choose 3) :
    let c : ℚ := (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)
    (avgBoneDeg n F < c → avgBoneDeg n F < avgBoneDeg n G ∧ avgBoneDeg n G < c) ∧
    (c < avgBoneDeg n F → c < avgBoneDeg n G ∧ avgBoneDeg n G < avgBoneDeg n F) ∧
    (avgBoneDeg n F = c → avgBoneDeg n G = c) := by
  let c : ℚ := (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)
  let x : ℚ := fVec F (n - 2)
  let y : ℚ := (n + 1).choose 3
  change (avgBoneDeg n F < c → _) ∧ (c < avgBoneDeg n F → _) ∧
    (avgBoneDeg n F = c → _)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast bone_count_pos hn hF
  have hy : 0 < y := by
    dsimp [y]
    exact_mod_cast Nat.choose_pos (show 3 ≤ n + 1 by omega)
  have hnq : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hchoose : 3 * y = ((n + 1).choose 2 : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    dsimp [y]
    have h : 3 * (n + 1).choose 3 = (n + 1).choose 2 * (n - 1) := by
      simpa [Nat.mul_comm, show n + 1 - 2 = n - 1 by omega] using
        Nat.choose_succ_right_eq (n + 1) 2
    exact_mod_cast h
  have hc : c * y = ((n + 1).choose 2 : ℚ) * (n : ℚ) := by
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hnq.ne').2
    calc
      _ = (n : ℚ) * (3 * y) := by ring
      _ = _ := by rw [hchoose]; ring
  have hOld : avgBoneDeg n F * x = ((n + 1).choose 2 : ℚ) * (fVec F n : ℚ) :=
    (eq_div_iff hx.ne').1 (avg_as_facets hn hF)
  have hNew : avgBoneDeg n G = (avgBoneDeg n F * x + c * y) / (x + y) := by
    rw [avg_as_facets hn hG, hTop, hBone, hOld, hc]
    push_cast
    change _ / (x + y) = _
    ring
  rw [hNew]
  exact weighted_average_order hx hy

theorem OMA.solution : type_of% @OMA.S_mo_103384.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n F hn hF
    exact ⟨ridge_count hn hF, bone_incidence_sum hn hF, bone_count_pos hn hF,
      avg_formula hn hF, avg_as_ridges hn hF⟩
  · intro n F hn hF
    exact ⟨bone_degree_ge hn hF, avg_ge_three hn hF⟩
  · intro n hn
    refine ⟨simplex_closed n, ?_, ?_, ?_, simplex_bone_degree hn, simplex_average hn⟩
    · simpa only [show n + 2 - (n + 1) = 1 by omega, Nat.choose_one_right] using
        simplex_fVec (n := n) (k := n) le_rfl
    · simpa only [show n + 2 - (n - 1 + 1) = 2 by omega] using
        simplex_fVec (n := n) (k := n - 1) (by omega)
    · simpa only [show n + 2 - (n - 2 + 1) = 3 by omega] using
        simplex_fVec (n := n) (k := n - 2) (by omega)
  · intro n F σ v hn hF hσ hv
    let G := stellarSubdivFacets F σ v
    have hG : IsClosedPseudomanifold n G := stellar_closed hF hσ hv
    have hTop : fVec G n = fVec F n + n := stellar_facet_count hF hσ hv
    have hRidge : fVec G (n - 1) = fVec F (n - 1) + (n + 1).choose 2 := by
      simpa only [fVec, show n - 1 + 1 = n by omega,
        show n + 1 - (n - 1) = 2 by omega] using
        stellar_face_count (n := n) (m := n) (by omega) le_rfl hσ (hF.2.1 σ hσ) hv
    have hBone : fVec G (n - 2) = fVec F (n - 2) + (n + 1).choose 3 := by
      simpa only [fVec, show n - 2 + 1 = n - 1 by omega,
        show n + 1 - (n - 1 - 1) = 3 by omega] using
        stellar_face_count (n := n) (m := n - 1) (by omega) (by omega) hσ (hF.2.1 σ hσ) hv
    exact ⟨hG, hTop, hRidge, hBone, stellar_motion hn hF hG hTop hBone⟩
