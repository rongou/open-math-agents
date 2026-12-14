import OMAReductions.R_arxiv_2202_10388_R2
import Mathlib

/-!
Credit: @bigdegenenergy

Step H1 of the reduction R2 for arXiv 2202.10388: the case k = 1 (trees, Chvatal's theorem).
A connected graph with e(H) - v(H) <= -1 is a tree; for a tree T on m vertices,
R(T, K_n) <= (m - 1)(n - 1) + 1.
-/

theorem arxR2H1_core (d : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ (n : ℕ) (S : Finset (Fin N)), S.card = n →
      (∃ C ⊆ S, C.Nonempty ∧ ∀ v ∈ C, d ≤ (C.filter (G.Adj v)).card) ∨
      (∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) ∧ S.card ≤ d * I.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    by_cases hall : ∀ v ∈ S, d ≤ (S.filter (G.Adj v)).card
    · by_cases hne : S.Nonempty
      · exact Or.inl ⟨S, subset_rfl, hne, hall⟩
      · right
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨∅, by simp, by simp, ?_⟩
        simp [hne]
    · push_neg at hall
      obtain ⟨v, hv, hlt⟩ := hall
      have hsub : S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) ⊆ S := Finset.filter_subset _ _
      have hcover : S ⊆ S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) ∪ insert v (S.filter (G.Adj v)) := by
        intro w hw
        by_cases h1 : w = v
        · simp [h1]
        · by_cases h2 : G.Adj v w
          · simp [hw, h2]
          · simp [hw, h1, h2]
      have hc1 := Finset.card_le_card hcover
      have hc2 := Finset.card_union_le (S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w))
        (insert v (S.filter (G.Adj v)))
      have hc3 := Finset.card_insert_le v (S.filter (G.Adj v))
      have hvn : v ∉ S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) := by simp
      have hlt2 : (S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)).card < n := by
        rw [← hS]
        apply Finset.card_lt_card
        refine ⟨hsub, ?_⟩
        intro hh
        exact hvn (hh hv)
      rcases ih _ hlt2 (S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) rfl with
        ⟨C, hCS, hCne, hC⟩ | ⟨I, hIS, hI, hcard⟩
      · exact Or.inl ⟨C, hCS.trans hsub, hCne, hC⟩
      · right
        have hvI : v ∉ I := fun h => hvn (hIS h)
        refine ⟨insert v I, ?_, ?_, ?_⟩
        · intro w hw
          rw [Finset.mem_insert] at hw
          rcases hw with rfl | hw
          · exact hv
          · exact hsub (hIS hw)
        · intro a ha b hb hab
          rw [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · have := hIS hb
            rw [Finset.mem_filter] at this
            exact this.2.2
          · have := hIS ha
            rw [Finset.mem_filter] at this
            intro hadj
            exact this.2.2 hadj.symm
          · exact hI a ha b hb hab
        · rw [Finset.card_insert_of_notMem hvI]
          nlinarith

theorem arxR2H1_embed (d : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) (hCne : C.Nonempty) (hC : ∀ v ∈ C, d ≤ (C.filter (G.Adj v)).card) :
    ∀ (k : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → Fintype.card V = k + 1 →
      k ≤ d →
      ∃ f : V → Fin N, Function.Injective f ∧ (∀ v, f v ∈ C) ∧
        ∀ a b, T.Adj a b → G.Adj (f a) (f b) := by
  intro k
  induction k with
  | zero =>
    intro V _ T hT hcard _
    obtain ⟨c, hc⟩ := hCne
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun _ => c, ?_, fun _ => hc, ?_⟩
    · intro a b _
      exact Subsingleton.elim a b
    · intro a b hab
      exact absurd (Subsingleton.elim a b) hab.ne
  | succ k ih =>
    intro V _ T hT hcard hkd
    classical
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hp, hpu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hℓ
    have hpne : p ∈ ({ℓ} : Set V)ᶜ := by
      intro h
      exact hp.ne.symm h
    have hT' : (T.induce ({ℓ} : Set V)ᶜ).IsTree :=
      ⟨hT.1.induce_compl_singleton_of_degree_eq_one hℓ, hT.2.induce _⟩
    have hcard' : Fintype.card (↥(({ℓ} : Set V)ᶜ)) = k + 1 := by
      rw [Fintype.card_compl_set]
      simp [hcard]
    obtain ⟨f', hinj, hmem, hhom⟩ := ih (↥(({ℓ} : Set V)ᶜ)) (T.induce ({ℓ} : Set V)ᶜ) hT' hcard'
      (by omega)
    have hex : ∃ x ∈ C, G.Adj (f' ⟨p, hpne⟩) x ∧ x ∉ Finset.univ.image f' := by
      by_contra hcon
      push_neg at hcon
      have hsub : C.filter (G.Adj (f' ⟨p, hpne⟩)) ⊆ (Finset.univ.image f').erase (f' ⟨p, hpne⟩) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_erase]
        exact ⟨hx.2.ne.symm, hcon x hx.1 hx.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard'] at h1
      have h2 := hC _ (hmem ⟨p, hpne⟩)
      omega
    obtain ⟨x, hxC, hxadj, hxn⟩ := hex
    have hxn' : ∀ w, f' w ≠ x := by
      intro w hw
      exact hxn (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩)
    refine ⟨fun v => if h : v = ℓ then x else f' ⟨v, h⟩, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
      · rw [ha, hb]
      · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        exact absurd hab.symm (hxn' _)
      · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        exact absurd hab (hxn' _)
      · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
        have := hinj hab
        exact congrArg Subtype.val this
    · intro v
      by_cases hv : v = ℓ
      · simp [hv, hxC]
      · simp only [hv, dif_neg, not_false_eq_true]
        exact hmem _
    · have key : ∀ b, T.Adj ℓ b → b = p := fun b hb => hpu b hb
      intro a b hab
      by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
      · exact absurd (ha.trans hb.symm) hab.ne
      · have hbp : b = p := key b (ha ▸ hab)
        subst hbp
        simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true]
        exact hxadj.symm
      · have hap : a = p := key a (hb ▸ hab.symm)
        subst hap
        simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true]
        exact hxadj
      · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true]
        exact hhom ⟨a, ha⟩ ⟨b, hb⟩ (by simpa using hab)

theorem arxR2H1_ram (d : ℕ) (H : SimpleGraph (Fin (d + 1))) (hH : H.IsTree) (n : ℕ) :
    d * n + 1 ∈ {N : ℕ | ∀ G : SimpleGraph (Fin N),
    (∃ f : Fin (d + 1) → Fin N, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
    ∃ s : Finset (Fin N), Gᶜ.IsNClique (n + 1) s} := by
  classical
  intro G
  rcases arxR2H1_core d G _ Finset.univ rfl with ⟨C, -, hCne, hC⟩ | ⟨I, -, hI, hcard⟩
  · left
    obtain ⟨f, hinj, -, hhom⟩ := arxR2H1_embed d G C hCne hC d (Fin (d + 1)) H hH (by simp) le_rfl
    exact ⟨f, hinj, hhom⟩
  · right
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    by_cases hn : n + 1 ≤ I.card
    · obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hn
      refine ⟨t, ?_, htc⟩
      intro a ha b hb hab
      exact ⟨hab, hI a (hts ha) b (hts hb) hab⟩
    · exfalso
      have : I.card ≤ n := by omega
      have h2 : d * I.card ≤ d * n := Nat.mul_le_mul_left d this
      omega

theorem arxR2H1_isTree (m : ℕ) (H : SimpleGraph (Fin m)) (hH : H.Connected)
    (hE : ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ -1)) : H.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hH, ?_⟩
  have h1 := hH.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at h1 ⊢
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
  omega

theorem OMA.solution : OMA.R_arxiv_2202_10388_R2.H1 := by
  intro m H hH hE
  have hT := arxR2H1_isTree m H hH hE
  have hm : m ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ := hH.nonempty
    exact v.elim0
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := Nat.exists_eq_succ_of_ne_zero hm
  apply Asymptotics.IsBigO.of_bound ((d : ℝ) + 1)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hle : OMA.S_arxiv_2202_10388.ramsey H (n' + 1) ≤ d * n' + 1 := by
    unfold OMA.S_arxiv_2202_10388.ramsey
    exact Nat.sInf_le (arxR2H1_ram d H hT n')
  have h2 : (OMA.S_arxiv_2202_10388.ramsey H (n' + 1) : ℝ) ≤ ((d * n' + 1 : ℕ) : ℝ) := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_natCast]
  push_cast at h2 ⊢
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg n' : (0 : ℝ) ≤ n')]
