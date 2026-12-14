import OMAReductions.R_opg_seymours_r_graph_conjecture_R3

-- Credit: @bigdegenenergy

private lemma konig_bipartite_aux :
    ∀ r : ℕ, ∀ (U W E : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype E]
      (fst : E → U) (snd : E → W),
      (∀ u : U, (Finset.univ.filter fun e => fst e = u).card = r) →
      (∀ w : W, (Finset.univ.filter fun e => snd e = w).card = r) →
      ∃ c : E → Fin r, ∀ e f, e ≠ f → (fst e = fst f ∨ snd e = snd f) → c e ≠ c f := by
  intro r
  induction r with
  | zero =>
    intro U W E _ _ _ _ _ fst snd hfst _
    have hempty : IsEmpty E := ⟨fun e => by
      have hpos : 0 < (Finset.univ.filter fun e' => fst e' = fst e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
      rw [hfst (fst e)] at hpos
      omega⟩
    exact ⟨fun e => (hempty.false e).elim, fun e => (hempty.false e).elim⟩
  | succ k ih =>
    intro U W E _ _ _ _ _ fst snd hfst hsnd
    classical
    let t : U → Finset W := fun u => (Finset.univ.filter fun e => fst e = u).image snd
    have hhall : ∀ S : Finset U, S.card ≤ (S.biUnion t).card := by
      intro S
      let E_S : Finset E := Finset.univ.filter fun e => fst e ∈ S
      have hcard_left : E_S.card = S.card * (k + 1) := by
        have hpart : E_S.card = ∑ u ∈ S, (Finset.univ.filter fun e => fst e = u).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp [E_S]
          · intro u _ v _ huv
            rw [Function.onFun, Finset.disjoint_left]
            intro e heu hev
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heu hev
            exact huv (heu.symm.trans hev)
        rw [hpart]
        simp [hfst]
      have hsub : E_S ⊆ Finset.univ.filter fun e => snd e ∈ S.biUnion t := by
        intro e he
        simp only [E_S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact Finset.mem_biUnion.mpr ⟨fst e, he, Finset.mem_image.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩, rfl⟩⟩
      have hcard_right : (Finset.univ.filter fun e => snd e ∈ S.biUnion t).card =
          (S.biUnion t).card * (k + 1) := by
        have hpart : (Finset.univ.filter fun e => snd e ∈ S.biUnion t).card =
            ∑ w ∈ S.biUnion t, (Finset.univ.filter fun e => snd e = w).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp
          · intro w₁ _ w₂ _ hw
            rw [Function.onFun, Finset.disjoint_left]
            intro e he₁ he₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
            exact hw (he₁.symm.trans he₂)
        rw [hpart]
        simp [hsnd]
      have hle : S.card * (k + 1) ≤ (S.biUnion t).card * (k + 1) := by
        calc S.card * (k + 1) = E_S.card := hcard_left.symm
          _ ≤ (Finset.univ.filter fun e => snd e ∈ S.biUnion t).card := Finset.card_le_card hsub
          _ = (S.biUnion t).card * (k + 1) := hcard_right
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    have hphi : ∀ u : U, ∃ e : E, fst e = u ∧ snd e = g u := by
      intro u
      have hu := hg_mem u
      simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hu
    let φ : U → E := fun u => (hphi u).choose
    have hφ_fst : ∀ u : U, fst (φ u) = u := fun u => (hphi u).choose_spec.1
    have hφ_snd : ∀ u : U, snd (φ u) = g u := fun u => (hphi u).choose_spec.2
    have hcard_eq : Fintype.card U = Fintype.card W := by
      have h1 : Fintype.card E = Fintype.card U * (k + 1) := by
        have hpart : (Finset.univ : Finset E).card =
            ∑ u : U, (Finset.univ.filter fun e => fst e = u).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp
          · intro u _ v _ huv
            rw [Function.onFun, Finset.disjoint_left]
            intro e heu hev
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heu hev
            exact huv (heu.symm.trans hev)
        simp only [Finset.card_univ] at hpart
        rw [hpart]
        simp [hfst]
      have h2 : Fintype.card E = Fintype.card W * (k + 1) := by
        have hpart : (Finset.univ : Finset E).card =
            ∑ w : W, (Finset.univ.filter fun e => snd e = w).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp
          · intro w₁ _ w₂ _ hw
            rw [Function.onFun, Finset.disjoint_left]
            intro e he₁ he₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
            exact hw (he₁.symm.trans he₂)
        simp only [Finset.card_univ] at hpart
        rw [hpart]
        simp [hsnd]
      exact Nat.mul_right_cancel (Nat.succ_pos k) (h1.symm.trans h2)
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩
    let M : Finset E := Finset.univ.image φ
    let E' := {e : E // e ∉ M}
    let fst' : E' → U := fun e => fst e.1
    let snd' : E' → W := fun e => snd e.1
    have hfst' : ∀ u : U, (Finset.univ.filter fun e' : E' => fst' e' = u).card = k := by
      intro u
      have hbi : (Finset.univ.filter fun e' : E' => fst' e' = u).card =
          (Finset.univ.filter fun e : E => e ∉ M ∧ fst e = u).card := by
        refine Finset.card_bij (fun e' _ => e'.1) ?_ ?_ ?_
        · intro e' he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
          exact ⟨e'.2, he'⟩
        · intro e₁ _ e₂ _ h
          exact Subtype.ext h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
      rw [hbi]
      have hdisj : Finset.univ.filter (fun e : E => fst e = u) =
          insert (φ u) (Finset.univ.filter fun e : E => e ∉ M ∧ fst e = u) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, M,
          Finset.mem_image]
        constructor
        · intro he
          by_cases hm : ∃ u', φ u' = e
          · rcases hm with ⟨u', rfl⟩
            left
            rw [hφ_fst u'] at he
            subst he
            rfl
          · right
            exact ⟨hm, he⟩
        · rintro (rfl | ⟨_, he⟩)
          · exact hφ_fst u
          · exact he
      have hnotmem : φ u ∉ Finset.univ.filter (fun e : E => e ∉ M ∧ fst e = u) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hnm
        exact False.elim (hnm (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))
      have hcard := congrArg Finset.card hdisj
      rw [hfst u, Finset.card_insert_of_notMem hnotmem] at hcard
      omega
    have hsnd' : ∀ w : W, (Finset.univ.filter fun e' : E' => snd' e' = w).card = k := by
      intro w
      obtain ⟨u, hu⟩ := hg_bij.2 w
      have hbi : (Finset.univ.filter fun e' : E' => snd' e' = w).card =
          (Finset.univ.filter fun e : E => e ∉ M ∧ snd e = w).card := by
        refine Finset.card_bij (fun e' _ => e'.1) ?_ ?_ ?_
        · intro e' he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
          exact ⟨e'.2, he'⟩
        · intro e₁ _ e₂ _ h
          exact Subtype.ext h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
      rw [hbi]
      have hdisj : Finset.univ.filter (fun e : E => snd e = w) =
          insert (φ u) (Finset.univ.filter fun e : E => e ∉ M ∧ snd e = w) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, M,
          Finset.mem_image]
        constructor
        · intro he
          by_cases hm : ∃ u', φ u' = e
          · rcases hm with ⟨u', rfl⟩
            left
            rw [hφ_snd u'] at he
            have hu' : u' = u := hg_inj (he.trans hu.symm)
            subst hu'
            rfl
          · right
            exact ⟨hm, he⟩
        · rintro (rfl | ⟨_, he⟩)
          · rw [hφ_snd u, hu]
          · exact he
      have hnotmem : φ u ∉ Finset.univ.filter (fun e : E => e ∉ M ∧ snd e = w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hnm
        exact False.elim (hnm (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))
      have hcard := congrArg Finset.card hdisj
      rw [hsnd w, Finset.card_insert_of_notMem hnotmem] at hcard
      omega
    obtain ⟨c', hc'⟩ := ih U W E' fst' snd' hfst' hsnd'
    refine ⟨fun e => if h : e ∈ M then Fin.last k else (c' ⟨e, h⟩).castSucc, ?_⟩
    intro e f hef hshare
    by_cases he : e ∈ M <;> by_cases hf : f ∈ M
    · simp only [M, Finset.mem_image, Finset.mem_univ, true_and] at he hf
      rcases he with ⟨u₁, rfl⟩
      rcases hf with ⟨u₂, rfl⟩
      have hu : u₁ ≠ u₂ := fun h => hef (congrArg φ h)
      rcases hshare with hfst_eq | hsnd_eq
      · rw [hφ_fst u₁, hφ_fst u₂] at hfst_eq
        exact False.elim (hu hfst_eq)
      · rw [hφ_snd u₁, hφ_snd u₂] at hsnd_eq
        exact False.elim (hu (hg_inj hsnd_eq))
    · simp only [dif_pos he, dif_neg hf]
      exact (Fin.castSucc_ne_last _).symm
    · simp only [dif_neg he, dif_pos hf]
      exact Fin.castSucc_ne_last _
    · simp only [dif_neg he, dif_neg hf]
      intro hceq
      have hc'eq : c' ⟨e, he⟩ = c' ⟨f, hf⟩ := Fin.castSucc_inj.mp hceq
      have hne' : (⟨e, he⟩ : E') ≠ ⟨f, hf⟩ := fun h => hef (congrArg Subtype.val h)
      exact hc' ⟨e, he⟩ ⟨f, hf⟩ hne' hshare hc'eq

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R3.H1 := by
  intro U W E _ _ _ _ _ fst snd r hfst hsnd
  exact konig_bipartite_aux r U W E fst snd hfst hsnd
