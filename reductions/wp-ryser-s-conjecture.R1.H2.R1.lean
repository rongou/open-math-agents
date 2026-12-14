import OMAReductions.R_wp_ryser_s_conjecture_R1

/-!
For any finite hypergraph without empty edges, pairing intersecting edges
yields twice the transversal number at most the number of edges plus the
matching number. Thus Ryser holds whenever |H| ≤ (2r−3)ν+1.
For the remaining families with ν ≥ 2, induction also eliminates any family
in which deleting at most r−1 vertices decreases the matching number.
-/

namespace OMA.R_wp_ryser_s_conjecture_R1_H2_R1


theorem pairCover {V : Type} [DecidableEq V] (H : Finset (Finset V))
    (hne : ∀ e ∈ H, e.Nonempty) :
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
        2 * T.card ≤ H.card + M.card := by
  classical
  induction H using Finset.strongInduction with
  | H H ih =>
    by_cases hp : ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ ¬ Disjoint e f
    · obtain ⟨e, he, f, hf, hef, hmeet⟩ := hp
      obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hmeet
      let S := (H.erase e).erase f
      have hsub : S ⊆ H := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hfs : f ∈ H.erase e := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
      have hcard : S.card + 2 = H.card := by
        dsimp [S]
        have h1 := Finset.card_erase_add_one hfs
        have h2 := Finset.card_erase_add_one he
        omega
      have hlt : S ⊂ H := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun eq => by rw [eq] at hcard; omega⟩
      obtain ⟨T, ht, M, hM, hdis, hsize⟩ := ih S hlt (fun g hg => hne g (hsub hg))
      refine ⟨insert v T, ?_, M, hM.trans hsub, hdis, ?_⟩
      · intro g hg
        by_cases hge : g = e
        · subst g; exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_insert_self _ _⟩⟩
        by_cases hgf : g = f
        · subst g; exact ⟨v, Finset.mem_inter.mpr ⟨hvf, Finset.mem_insert_self _ _⟩⟩
        obtain ⟨w, hw⟩ := ht g (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge,hg⟩⟩)
        exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩
      · have := Finset.card_insert_le v T
        omega
    · choose pick hpick using hne
      let T := H.attach.image (fun i => pick i.1 i.2)
      have ht : T.card ≤ H.card := by simpa [T] using
        (Finset.card_image_le (s := H.attach) (f := fun i => pick i.1 i.2))
      refine ⟨T, ?_, H, fun _ h => h, ?_, by omega⟩
      · intro e he
        refine ⟨pick e he, Finset.mem_inter.mpr ⟨hpick e he, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨⟨e,he⟩, Finset.mem_attach _ _, rfl⟩
      · intro e he f hf hef
        by_contra hn
        exact hp ⟨e,he,f,hf,hef,hn⟩

private theorem maximumMatching {V : Type} [DecidableEq V] (H : Finset (Finset V)) :
    ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      ∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) → N.card ≤ M.card := by
  classical
  let C := H.powerset.filter fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
  have empty : (∅ : Finset (Finset V)) ∈ C := by simp [C]
  obtain ⟨M, hm, hmax⟩ := C.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨hsub, hdis⟩ := Finset.mem_filter.mp hm
  exact ⟨M, Finset.mem_powerset.mp hsub, hdis, fun N hN hNd =>
    hmax N (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hN,hNd⟩)⟩

/-- Dense intersecting families. -/
def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)),
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (∀ e ∈ H, ∀ f ∈ H, ¬ Disjoint e f) →
    2 * r - 1 ≤ H.card →
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧ T.card ≤ r - 1

/-- Dense families of matching number at least two in which deleting any
set of at most r−1 vertices leaves a maximum matching intact. -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)) (k : ℕ), 2 ≤ k →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (∀ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ k) →
    2 * ((r - 1) * k) + 2 ≤ H.card + k →
    (∀ S : Finset V, S.card ≤ r - 1 →
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
        M.card = k ∧ ∀ e ∈ M, Disjoint e S) →
    ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧ T.card ≤ (r - 1) * k

theorem main : H1 → H2 → OMA.R_wp_ryser_s_conjecture_R1.H2 := by
  classical
  intro one many r hr V _ _ part H hpart hinter
  clear hinter
  induction H using Finset.strongInduction with
  | H H ih =>
    obtain ⟨M, hM, hdis, hmax⟩ := maximumMatching H
    have hne (e) (he : e ∈ H) : e.Nonempty := by
      obtain ⟨v,hv,_⟩ := hpart e he ⟨0, by omega⟩
      exact ⟨v,hv.1⟩
    obtain ⟨T, ht, N, hN, hdN, hb⟩ := pairCover H hne
    have hn := hmax N hN hdN
    by_cases small : H.card + M.card ≤ 2 * ((r-1) * M.card) + 1
    · exact ⟨T,ht,M,hM,hdis,by omega⟩
    have hmpos : 0 < M.card := by
      by_contra! hz
      have hh : H.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e,he⟩ := hh
      have h := hmax {e} (Finset.singleton_subset_iff.mpr he) (by simp)
      have hh1 : 1 ≤ M.card := by simpa only [Finset.card_singleton] using h
      have hpos : 0 < M.card := Nat.lt_of_lt_of_le Nat.zero_lt_one hh1
      exact (by omega : False)
    by_cases hm : M.card = 1
    · have hints : ∀ e ∈ H, ∀ f ∈ H, ¬ Disjoint e f := by
        intro e he f hf hd
        have hef : e ≠ f := by
          rintro rfl
          obtain ⟨x,hx⟩ := hne e he
          exact (Finset.not_disjoint_iff.mpr ⟨x,hx,hx⟩) hd
        have h := hmax {e,f} (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)) (by
          intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hd
          · exact hd.symm
          · exact (hab rfl).elim)
        simp [hef, hm] at h
      have hcount : 2*r - 1 ≤ H.card := by
        simp [hm] at small
        omega
      obtain ⟨U,hu,hc⟩ := one r hr V part H hpart hints hcount
      exact ⟨U,hu,M,hM,hdis,by simpa [hm] using hc⟩
    by_cases robust : ∀ S : Finset V, S.card ≤ r - 1 →
        ∃ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) ∧
          N.card = M.card ∧ ∀ e ∈ N, Disjoint e S
    · obtain ⟨U,hu,hc⟩ := many r hr V part H M.card (by omega) hpart hmax (by omega) robust
      exact ⟨U,hu,M,hM,hdis,hc⟩
    push Not at robust
    obtain ⟨S,hS,hkill⟩ := robust
    let F := H.filter (fun e => Disjoint e S)
    have hFH : F ⊆ H := Finset.filter_subset _ _
    have loss (N) (hnF : N ⊆ F) (hnD : ∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) :
        N.card < M.card := by
      have hnH := hnF.trans hFH
      have hle := hmax N hnH hnD
      by_contra! hge
      obtain ⟨e,he,hn⟩ := hkill N hnH hnD (by omega)
      exact hn (Finset.mem_filter.mp (hnF he)).2
    have hlt : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr
      ⟨hFH, fun h => by have := loss M (h ▸ hM) hdis; omega⟩
    obtain ⟨U,hu,P,hP,hdP,hbP⟩ := ih F hlt (fun e he => hpart e (hFH he))
    refine ⟨U ∪ S, ?_, M,hM,hdis,?_⟩
    · intro e he
      by_cases hes : Disjoint e S
      · obtain ⟨x,hx⟩ := hu e (Finset.mem_filter.mpr ⟨he,hes⟩)
        exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩⟩
      · obtain ⟨x,hxe,hxs⟩ := Finset.not_disjoint_iff.mp hes
        exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_union_right _ hxs⟩⟩
    · have hstep := Nat.mul_le_mul_left (r-1) (loss P hP hdP)
      rw [Nat.mul_succ] at hstep
      have := Finset.card_union_le U S
      omega

end OMA.R_wp_ryser_s_conjecture_R1_H2_R1
