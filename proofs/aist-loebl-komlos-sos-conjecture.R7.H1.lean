import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R7

-- Step aist-loebl-komlos-sos-conjecture.R7.H1: hypothesis H1 of reduction aist-loebl-komlos-sos-conjecture.R7
-- H1: LKS for spanning trees (k + 1 = n): a vertex of degree n - 1 is universal; map the smaller colour class of the tree into the universal vertices.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/aist-loebl-komlos-sos-conjecture.R1.lean (lemma lks_spanning, adapted)

namespace OMA.P_aist_lks_R7_H1

open SimpleGraph

lemma lks_spanning {n k : ℕ} (hn : n = k + 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_card : k + 1 ≤ 2 * S.card := by
    rw [← hn]
    exact hS
  have huniv : ∀ v ∈ S, ∀ w : Fin n, w ≠ v → G.Adj v w := by
    intro v hv w hwv
    have hdv : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
    change k ≤ (G.neighborFinset v).card at hdv
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
    have heq : G.neighborFinset v = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega
    have hw_mem : w ∈ G.neighborFinset v := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
    exact (G.mem_neighborFinset v w).mp hw_mem
  let col : T.Coloring (Fin 2) := hT.coloringTwo
  let A : Finset (Fin (k + 1)) := Finset.univ.filter fun x => col x = 0
  let B : Finset (Fin (k + 1)) := Finset.univ.filter fun x => col x = 1
  have hAB_sum : A.card + B.card = k + 1 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h0 : col x = 0 := (Finset.mem_filter.mp hxA).2
      have h1 : col x = 1 := (Finset.mem_filter.mp hxB).2
      exact absurd (h0.symm.trans h1) (by decide)
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      have hx2 := (col x).isLt
      have : (col x).val = 0 ∨ (col x).val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hmin : ∃ P : Finset (Fin (k + 1)), P.card ≤ S.card ∧
      (∀ x y : Fin (k + 1), T.Adj x y → x ∈ P ∨ y ∈ P) := by
    by_cases hAB : A.card ≤ B.card
    · refine ⟨A, by omega, fun x y hxy => ?_⟩
      have hne : col x ≠ col y := col.valid hxy
      have hx2 := (col x).isLt
      have hy2 := (col y).isLt
      have hne_val : (col x).val ≠ (col y).val := fun h => hne (Fin.ext h)
      have hx_or : (col x).val = 0 ∨ (col y).val = 0 := by omega
      rcases hx_or with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext h⟩)
    · refine ⟨B, by omega, fun x y hxy => ?_⟩
      have hne : col x ≠ col y := col.valid hxy
      have hx2 := (col x).isLt
      have hy2 := (col y).isLt
      have hne_val : (col x).val ≠ (col y).val := fun h => hne (Fin.ext h)
      have hx_or : (col x).val = 1 ∨ (col y).val = 1 := by omega
      rcases hx_or with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext h⟩)
  rcases hmin with ⟨P, hPS, hP_cover⟩
  let eP : P ≃ Fin (Fintype.card ↥P) := Fintype.equivFin P
  let eS : Fin (Fintype.card ↥S) ≃ S := (Fintype.equivFin S).symm
  have hPS' : Fintype.card ↥P ≤ Fintype.card ↥S := by
    simpa only [Fintype.card_coe] using hPS
  let g : P → S := fun x => eS (Fin.castLE hPS' (eP x))
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 := eS.injective hab
    have h2 : eP a = eP b := Fin.ext (by simpa using congrArg Fin.val h1)
    exact eP.injective h2
  let img : Finset (Fin n) := P.attach.image fun x => (g x).1
  have himg_sub : img ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact (g x).2
  have himg_card : img.card = P.card := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ (fun a b hab => hg_inj (Subtype.ext hab)),
      Finset.card_attach]
  have hcompl_card : Fintype.card (↥(Finset.univ \ P)) = Fintype.card (↥(Finset.univ \ img)) := by
    simp only [Fintype.card_coe]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, himg_card, hn]
  let hrem : ↥(Finset.univ \ P) ≃ ↥(Finset.univ \ img) := Fintype.equivOfCardEq hcompl_card
  let f : Fin (k + 1) → Fin n := fun x =>
    if hx : x ∈ P then (g ⟨x, hx⟩).1
    else (hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hg_inj (Subtype.ext hxy))
    · exfalso
      simp only [f, dif_pos hx, dif_neg hy] at hxy
      have h1 : (g ⟨x, hx⟩).1 ∈ img :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      have h2 := (Finset.mem_sdiff.mp
        (hrem ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      exact h2 (by rw [← hxy]; exact h1)
    · exfalso
      simp only [f, dif_neg hx, dif_pos hy] at hxy
      have h1 : (g ⟨y, hy⟩).1 ∈ img :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      have h2 := (Finset.mem_sdiff.mp
        (hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      exact h2 (by rw [hxy]; exact h1)
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      have h1 := hrem.injective (Subtype.ext hxy)
      exact congrArg Subtype.val h1
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hxy
  have hne : f x ≠ f y := fun h => T.ne_of_adj hxy (hf_inj h)
  rcases hP_cover x y hxy with hxP | hyP
  · have hfxS : f x ∈ S := by
      simp only [f, dif_pos hxP]
      exact (g ⟨x, hxP⟩).2
    exact huniv (f x) hfxS (f y) hne.symm
  · have hfyS : f y ∈ S := by
      simp only [f, dif_pos hyP]
      exact (g ⟨y, hyP⟩).2
    exact (huniv (f y) hfyS (f x) hne).symm

end OMA.P_aist_lks_R7_H1

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R7.H1 := by
  intro n k _ hs G _ hS T hT
  exact OMA.P_aist_lks_R7_H1.lks_spanning hs.symm G hS T hT
