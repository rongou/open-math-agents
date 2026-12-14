import OMAReductions.R_mo_303500_R1

/-!
Drisko's row-Latin rectangle theorem, in the form used by the reduction.
A. A. Drisko, Transversals in Row-Latin Rectangles, JCTA 84 (1998), 181–195.
https://doi.org/10.1006/jcta.1998.2894

Starting with a largest partial transversal and an uncovered column, try one
unused row at a time. The cells in that row across the reachable columns have
distinct symbols, so they cannot all hit the matched symbols of those columns.
A new symbol either extends the transversal or makes a new column reachable.

Credit: @ultrongr
-/

namespace OMA.DriskoTransversal

open Finset

variable {C R V : Type*} [DecidableEq C] [DecidableEq R] [DecidableEq V]

private def Good (a : R → C → V) (D : Finset C) (f : C → R) : Prop :=
  Set.InjOn f D ∧ Set.InjOn (fun c => a (f c) c) D

private theorem insert_update_inj {T : Type*} [DecidableEq T]
    {D : Finset C} {c : C} {g : C → T} {v : T}
    (hg : Set.InjOn g D) (hv : v ∉ D.image g) :
    Set.InjOn (Function.update g c v) (↑(insert c D) : Set C) := by
  intro x hx y hy hxy
  by_cases hxc : x = c
  · subst x
    by_cases hyc : y = c
    · exact hyc.symm
    · simp only [Function.update_self, Function.update_of_ne hyc] at hxy
      exact False.elim (hv (mem_image.mpr ⟨y, (mem_insert.mp hy).resolve_left hyc, hxy.symm⟩))
  · have hx' := (mem_insert.mp hx).resolve_left hxc
    by_cases hyc : y = c
    · subst y
      simp only [Function.update_self, Function.update_of_ne hxc] at hxy
      exact False.elim (hv (mem_image.mpr ⟨x, hx', hxy⟩))
    · simp only [Function.update_of_ne hxc, Function.update_of_ne hyc] at hxy
      exact hg hx' ((mem_insert.mp hy).resolve_left hyc) hxy

private theorem good_insert {a : R → C → V} {D : Finset C} {f : C → R}
    {c : C} {r : R} (hf : Good a D f)
    (hr : r ∉ D.image f) (hv : a r c ∉ D.image (fun z => a (f z) z)) :
    Good a (insert c D) (Function.update f c r) := by
  refine ⟨insert_update_inj hf.1 hr, ?_⟩
  have eq : (fun z => a (Function.update f c r z) z) =
      Function.update (fun z => a (f z) z) c (a r c) := by
    funext z
    by_cases h : z = c
    · subst z
      simp
    · simp [Function.update_of_ne h]
  rw [eq]
  exact insert_update_inj hf.2 hv

private theorem augmentation {n : ℕ} [Fintype C] (a : Fin n → C → V)
    (ha : ∀ r, Function.Injective (a r)) (D : Finset C) (base : C → Fin n)
    (hbase : Good a D base) (x : C) (hx : x ∉ D) (hn : 2 * D.card < n)
    (noAugment : ¬ ∃ f, Good a (insert x D) f) : False := by
  let E := insert x D
  let values := D.image (fun c => a (base c) c)
  let used := D.image base
  have hE : E.card = D.card + 1 := card_insert_of_notMem hx
  have hxE : x ∈ E := mem_insert_self _ _
  let Reach (S : Finset C) (T : Finset (Fin n)) : Prop :=
    ∀ y ∈ S, ∃ f : C → Fin n,
      Good a (E.erase y) f ∧
      (E.erase y).image (fun c => a (f c) c) = values ∧
      (E.erase y).image f ⊆ used ∪ T ∧
      (∀ z ∈ E, z ∉ S → f z = base z)
  have build (t : ℕ) (ht : t ≤ E.card) :
      ∃ S : Finset C, ∃ T : Finset (Fin n),
        x ∈ S ∧ S ⊆ E ∧ S.card = t + 1 ∧ T.card = t ∧ Reach S T := by
    induction t with
    | zero =>
      refine ⟨{x}, ∅, by simp, by simpa using hxE, by simp, by simp, ?_⟩
      intro y hy
      have he : y = x := mem_singleton.mp hy
      subst y
      have hD : E.erase x = D := erase_insert hx
      exact ⟨base, by simpa only [hD] using hbase, by rw [hD], by simp [hD, used], fun _ _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨S, T, hxS, hSE, hS, hT, hreach⟩ := ih (by omega)
      have hrows : (used ∪ T).card < n := by
        have hu : used.card ≤ D.card := card_image_le
        have h := card_union_le used T
        omega
      obtain ⟨row, hrow⟩ : ∃ row : Fin n, row ∉ used ∪ T := by
        by_contra! h
        have htop : used ∪ T = univ := eq_univ_of_forall h
        simp [htop] at hrows
      let occupied := (S.erase x).image (fun c => a (base c) c)
      have hoccupied : occupied.card < S.card :=
        lt_of_le_of_lt card_image_le (card_erase_lt_of_mem hxS)
      obtain ⟨y, hy, hout⟩ : ∃ y ∈ S, a row y ∉ occupied := by
        by_contra! h
        have hsub : S.image (a row) ⊆ occupied := by
          intro v hv
          obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
          exact h c hc
        have h := card_le_card hsub
        rw [card_image_of_injective _ (ha row)] at h
        omega
      obtain ⟨f, hf, hfvalues, hfrows, hfixed⟩ := hreach y hy
      have hyE := hSE hy
      have hyRows : row ∉ (E.erase y).image f := fun h => hrow (hfrows h)
      have hit : a row y ∈ values := by
        by_contra hm
        apply noAugment
        refine ⟨Function.update f y row, ?_⟩
        have hfill : insert y (E.erase y) = insert x D := insert_erase (s := E) hyE
        rw [← hfill]
        exact good_insert hf hyRows (by rwa [hfvalues])
      obtain ⟨z, hzD, hsym⟩ := mem_image.mp hit
      have hzE : z ∈ E := mem_insert_of_mem hzD
      have hzS : z ∉ S := by
        intro hz
        exact hout (mem_image.mpr ⟨z, mem_erase.mpr ⟨fun h => hx (h ▸ hzD), hz⟩, hsym⟩)
      have hzy : z ≠ y := fun h => hzS (h ▸ hy)
      have hfz : f z = base z := hfixed z hzE hzS
      let D' := (E.erase y).erase z
      have hzIn : z ∈ E.erase y := mem_erase.mpr ⟨hzy, hzE⟩
      have hDomains : insert y D' = E.erase z := by
        ext c
        simp only [D', mem_insert, mem_erase]
        by_cases h : c = y
        · subst c
          simp [hzy.symm, hyE]
        · tauto
      have hf' : Good a D' f := ⟨hf.1.mono (erase_subset _ _), hf.2.mono (erase_subset _ _)⟩
      have hv' : a row y ∉ D'.image (fun c => a (f c) c) := by
        intro hc
        obtain ⟨c, hc, he⟩ := mem_image.mp hc
        have hsame : a (f c) c = a (f z) z := by rwa [hfz, hsym]
        exact (mem_erase.mp hc).1 (hf.2 (mem_erase.mp hc).2 hzIn hsame)
      have hg' := good_insert hf'
        (fun h => hyRows (image_subset_image (erase_subset _ _) h)) hv'
      rw [hDomains] at hg'
      let g := Function.update f y row
      have hgv : (E.erase z).image (fun c => a (g c) c) = values := by
        rw [← hfvalues]
        ext v
        constructor
        · intro h
          obtain ⟨c, hc, rfl⟩ := mem_image.mp h
          by_cases hcy : c = y
          · subst c
            exact mem_image.mpr ⟨z, hzIn, by simp [g, hfz, hsym]⟩
          · exact mem_image.mpr ⟨c, mem_erase.mpr ⟨hcy, (mem_erase.mp hc).2⟩,
              by simp [g, Function.update_of_ne hcy]⟩
        · intro h
          obtain ⟨c, hc, rfl⟩ := mem_image.mp h
          by_cases hcz : c = z
          · subst c
            exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hzy.symm, hyE⟩,
              by simp [g, hfz, hsym]⟩
          · exact mem_image.mpr ⟨c, mem_erase.mpr ⟨hcz, (mem_erase.mp hc).2⟩,
              by simp [g, Function.update_of_ne (mem_erase.mp hc).1]⟩
      have hgr : (E.erase z).image g ⊆ used ∪ insert row T := by
        intro r hr
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hr
        by_cases hcy : c = y
        · subst c
          simp [g]
        · have h := hfrows (mem_image.mpr
            ⟨c, mem_erase.mpr ⟨hcy, (mem_erase.mp hc).2⟩, rfl⟩)
          have hi : g c = f c := Function.update_of_ne hcy _ _
          rw [hi]
          exact union_subset_union_right (subset_insert _ _) h
      have hrowT : row ∉ T := fun h => hrow (mem_union_right _ h)
      refine ⟨insert z S, insert row T, mem_insert_of_mem hxS, insert_subset hzE hSE,
        by rw [card_insert_of_notMem hzS, hS], by rw [card_insert_of_notMem hrowT, hT], ?_⟩
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · refine ⟨g, hg', hgv, hgr, fun w hw hwout => ?_⟩
        have hwS : w ∉ S := fun h => hwout (mem_insert_of_mem h)
        have hwy : w ≠ y := fun h => hwS (h ▸ hy)
        simp [g, Function.update_of_ne hwy, hfixed w hw hwS]
      · obtain ⟨f', hf', hv', hr', he'⟩ := hreach c hc
        exact ⟨f', hf', hv', hr'.trans (union_subset_union_right (subset_insert _ _)),
          fun w hw h => he' w hw (fun hs => h (mem_insert_of_mem hs))⟩
  obtain ⟨S, _, _, hSE, hS, _, _⟩ := build E.card le_rfl
  have h := card_le_card hSE
  omega

private theorem transversal {n : ℕ} [Fintype C] (a : Fin n → C → V)
    (ha : ∀ r, Function.Injective (a r)) (hn : 2 * Fintype.card C ≤ n + 1) :
    ∃ r : C → Fin n, Function.Injective r ∧ Function.Injective fun c => a (r c) c := by
  classical
  by_cases hC : IsEmpty C
  · let := hC
    exact ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · have hn0 : 0 < n := by
      have : Nonempty C := not_isEmpty_iff.mp hC
      have := Fintype.card_pos (α := C)
      omega
    let P (D : Finset C) := ∃ f, Good a D f
    let m := Nat.findGreatest (fun m => ∃ D : Finset C, D.card = m ∧ P D) (Fintype.card C)
    have hm : ∃ D : Finset C, D.card = m ∧ P D := by
      refine Nat.findGreatest_spec (P := fun j => ∃ D : Finset C, D.card = j ∧ P D)
        (m := 0) (Nat.zero_le _) ?_
      refine ⟨∅, rfl, (fun _ => ⟨0, hn0⟩), ?_⟩
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    obtain ⟨D, hD, f, hf⟩ := hm
    by_cases hfull : D = univ
    · subst D
      exact ⟨f, fun _ _ h => hf.1 (by simp) (by simp) h,
        fun _ _ h => hf.2 (by simp) (by simp) h⟩
    · obtain ⟨x, hx⟩ : ∃ x : C, x ∉ D := by
        by_contra! h
        exact hfull (eq_univ_of_forall h)
      have hc : (insert x D).card = D.card + 1 := card_insert_of_notMem hx
      have hle : (insert x D).card ≤ Fintype.card C := card_le_univ _
      have hno : ¬ ∃ f, Good a (insert x D) f := by
        intro he
        have hh : (insert x D).card ≤ m := Nat.le_findGreatest hle ⟨insert x D, rfl, he⟩
        omega
      exact False.elim (augmentation a ha D f hf x hx (by omega) hno)

end OMA.DriskoTransversal

theorem OMA.solution : OMA.R_mo_303500_R1.H1 := by
  intro n s a hn ha
  apply OMA.DriskoTransversal.transversal (fun i (k : s) => a i k) ha
  simpa using hn
