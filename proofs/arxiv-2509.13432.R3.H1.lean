import OMAReductions.R_arxiv_2509_13432_R3

-- Step arxiv-2509.13432.R3.H1: hypothesis H1 of reduction arxiv-2509.13432.R3
-- Credit: @saques
-- A vertex-transitive loopless digraph with all out-degrees 2 has all in-degrees 2 (double counting),
-- so Hall's theorem gives a perfect out-neighbour matching F₀; the other out-neighbour F₁ is then
-- injective too (a collision would give some vertex three in-neighbours).

namespace OMA.P_arxiv_2509_13432_R3_H1

open OMA.S_arxiv_2509_13432 Finset

theorem factor : ∀ (n : ℕ), 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
      (∀ x y, Relation.ReflTransGen edge x y) →
        vertexTransitive edge →
          (∀ v, {u | edge v u}.ncard = 2) →
            ∃ F : Fin 2 → Equiv.Perm (Fin n),
              (∀ v i, edge v (F i v)) ∧ (∀ v u, edge v u → ∃! i, F i v = u) := by
  classical
  intro n hn edge _ _ hvt hdeg
  -- out- and in-neighbourhoods as finsets
  let out : Fin n → Finset (Fin n) := fun v => univ.filter (fun u => edge v u)
  let inn : Fin n → Finset (Fin n) := fun u => univ.filter (fun v => edge v u)
  have hout : ∀ v, (out v).card = 2 := by
    intro v
    have : {u | edge v u} = ((out v : Finset (Fin n)) : Set (Fin n)) := by
      ext u; simp [out]
    rw [← hdeg v, this, Set.ncard_coe_finset]
  -- all in-degrees agree
  have hinv : ∀ x y, (inn y).card = (inn x).card := by
    intro x y
    obtain ⟨σ, hσ, hσe⟩ := hvt x y
    have : inn y = (inn x).image σ := by
      ext u
      simp only [inn, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hu
        refine ⟨σ.symm u, ?_, by simp⟩
        rw [← hσe, Equiv.apply_symm_apply, hσ]; exact hu
      · rintro ⟨w, hw, rfl⟩
        rw [← hσ, hσe]; exact hw
    rw [this, card_image_of_injective _ σ.injective]
  let x0 : Fin n := ⟨0, hn⟩
  have hin_le : ∀ u, (inn u).card ≤ 2 := by
    intro u
    rw [hinv x0 u]
    have h := card_mul_le_card_mul' (s := (univ : Finset (Fin n))) (t := univ) (r := edge)
      (n := (inn x0).card) (m := 2)
      (fun b _ => by
        rw [← hinv x0 b]
        apply le_of_eq
        congr 1)
      (fun a _ => by
        rw [← hout a]
        apply le_of_eq
        congr 1)
    have hpos : 0 < (univ : Finset (Fin n)).card := by simp; omega
    exact le_of_mul_le_mul_left h hpos
  -- Hall's condition
  have hall : ∀ A : Finset (Fin n), A.card ≤ (univ.filter (fun b => ∃ a ∈ A, edge a b)).card := by
    intro A
    set B := univ.filter (fun b => ∃ a ∈ A, edge a b)
    have h := card_mul_le_card_mul (s := A) (t := B) (r := edge) (m := 2) (n := 2)
      (fun a ha => by
        rw [← hout a]
        apply card_le_card
        intro u hu
        simp only [out, mem_filter, mem_univ, true_and] at hu
        simp only [mem_bipartiteAbove, B, mem_filter, mem_univ, true_and]
        exact ⟨⟨a, ha, hu⟩, hu⟩)
      (fun b _ => by
        refine le_trans (card_le_card ?_) (hin_le b)
        intro v hv
        simp only [mem_bipartiteBelow] at hv
        simp [inn, hv.2])
    omega
  obtain ⟨f, hfinj, hfe⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp
    (fun A => by convert hall A)
  have hfbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
  -- the other out-neighbour
  have hrest : ∀ v, ((out v).erase (f v)).card = 1 := by
    intro v
    rw [card_erase_of_mem (by simp [out, hfe v]), hout v]
  let g : Fin n → Fin n := fun v => Classical.choose (card_eq_one.mp (hrest v))
  have hg : ∀ v, (out v).erase (f v) = {g v} := fun v =>
    Classical.choose_spec (card_eq_one.mp (hrest v))
  have hgmem : ∀ v, g v ∈ (out v).erase (f v) := by
    intro v; rw [hg v]; exact mem_singleton_self _
  have hge : ∀ v, edge v (g v) := by
    intro v; have := hgmem v; simp [out] at this; exact this.2
  have hgf : ∀ v, g v ≠ f v := by
    intro v; have := hgmem v; simp [out] at this; exact this.1
  have hginj : Function.Injective g := by
    intro v w hvw
    by_contra hne
    set u := g v
    obtain ⟨x, hx⟩ := hfbij.2 u
    have hxv : x ≠ v := by rintro rfl; exact hgf x hx.symm
    have hxw : x ≠ w := by rintro rfl; exact hgf x (hvw.symm.trans hx.symm) |>.elim
    have hsub : ({x, v, w} : Finset (Fin n)) ⊆ inn u := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp [inn, ← hx, hfe y]
      · simp [inn, u, hge y]
      · simp [inn, u, hvw, hge y]
    have h3 : ({x, v, w} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxv, hxw]), card_pair hne]
    have := card_le_card hsub
    have := hin_le u
    omega
  have hgbij : Function.Bijective g := (Finite.injective_iff_bijective).mp hginj
  let F0 : Equiv.Perm (Fin n) := Equiv.ofBijective f hfbij
  let F1 : Equiv.Perm (Fin n) := Equiv.ofBijective g hgbij
  refine ⟨![F0, F1], ?_, ?_⟩
  · intro v i
    fin_cases i
    · exact hfe v
    · exact hge v
  · intro v u huv
    by_cases hu : u = f v
    · refine ⟨0, by simp [F0, hu], ?_⟩
      intro j hj
      fin_cases j
      · rfl
      · exfalso
        simp [F1] at hj
        exact hgf v (hj.trans hu)
    · have hmem : u ∈ (out v).erase (f v) := by simp [out, hu, huv]
      rw [hg v, mem_singleton] at hmem
      refine ⟨1, by simp [F1, hmem], ?_⟩
      intro j hj
      fin_cases j
      · exfalso
        simp [F0] at hj
        exact hu hj.symm
      · rfl

end OMA.P_arxiv_2509_13432_R3_H1

theorem OMA.solution : OMA.R_arxiv_2509_13432_R3.H1 :=
  OMA.P_arxiv_2509_13432_R3_H1.factor
