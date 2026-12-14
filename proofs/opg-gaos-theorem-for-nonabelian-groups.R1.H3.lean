import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1

-- Step opg-gaos-theorem-for-nonabelian-groups.R1.H3: hypothesis H3 of reduction opg-gaos-theorem-for-nonabelian-groups.R1
-- Credit: @LordMike
-- Gao's theorem E(G) = D(G) + |G| - 1 for finite abelian G (W. Gao, J. Number Theory 58 (1996)), following the
-- proof in M. DeVos, lecture notes 'Subsequence sums II: length = |G|' (SFU, 2006), Lemma 5.4 and Theorem 5.5,
-- with Scherk's theorem proved by the Dyson e-transform.

open OMA.S_opg_gaos_theorem_for_nonabelian_groups
open Finset
open scoped Pointwise

namespace GaoStep

/-- G1 (bridge). In a commutative group, an ordered product-one subsequence is the same as a
set of positions with product one. -/
lemma hasProdOneSubseq_iff {G : Type*} [CommGroup G] {m : ℕ} (a : Fin m → G) (ℓ : ℕ) :
    HasProdOneSubseq a ℓ ↔ ∃ I : Finset (Fin m), I.card = ℓ ∧ ∏ i ∈ I, a i = 1 := by
  constructor
  · rintro ⟨j, hj, hp⟩
    refine ⟨Finset.univ.image j, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hj]; simp
    · rw [Finset.prod_image (fun x _ y _ h => hj h)]
      rw [List.prod_ofFn] at hp
      exact hp
  · rintro ⟨I, hI, hp⟩
    refine ⟨fun i => I.orderEmbOfFin hI i, (I.orderEmbOfFin hI).injective, ?_⟩
    rw [List.prod_ofFn]
    have himg : Finset.image (I.orderEmbOfFin hI) Finset.univ = I := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact (Set.ext_iff.mp (Finset.range_orderEmbOfFin I hI) x).trans Finset.mem_coe
    have h := Finset.prod_image (f := a) (s := Finset.univ)
      (g := I.orderEmbOfFin hI) (fun x _ y _ h => (I.orderEmbOfFin hI).injective h)
    rw [himg] at h
    exact h.symm.trans hp

lemma s_nonempty (G : Type*) [Group G] [Fintype G] :
    ∃ m : ℕ, ∀ a : Fin m → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ := by
  classical
  refine ⟨Fintype.card G * (Fintype.card G - 1) + 1, fun a => ?_⟩
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := a)
    (n := Fintype.card G - 1) (by simp)
  have hpos := Fintype.card_pos (α := G)
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter (fun x => a x = y)) (n := Fintype.card G) (by omega)
  refine ⟨Fintype.card G, hpos, fun i => T.orderEmbOfFin hTc i,
    (T.orderEmbOfFin hTc).injective, ?_⟩
  have hv : ∀ i, a (T.orderEmbOfFin hTc i) = y := by
    intro i
    have := hT (T.orderEmbOfFin_mem hTc i)
    simpa using this
  simp only [hv, List.ofFn_const, List.prod_replicate]
  rw [← Nat.card_eq_fintype_card]; exact pow_card_eq_one'

/-- G2 (shared with H1). The `s`-set contains `|G|` (prefix products + pigeonhole), so `s G`
belongs to it. Valid for every finite group. -/
lemma s_mem (G : Type*) [Group G] [Fintype G] :
    ∀ a : Fin (s G) → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ := by
  have h : s G ∈ {m : ℕ | ∀ a : Fin m → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ} :=
    Nat.sInf_mem (s_nonempty G)
  exact h

/-- G3. Davenport property in set form: any `≥ s G` positions contain a nonempty product-one
subset of size `≤ s G`. (From G1, G2: restrict to `s G` of the positions.) -/
lemma exists_short_of_s_le {G : Type*} [CommGroup G] [Fintype G] {m : ℕ} (a : Fin m → G)
    (X : Finset (Fin m)) (hX : s G ≤ X.card) :
    ∃ J ⊆ X, J.Nonempty ∧ J.card ≤ s G ∧ ∏ i ∈ J, a i = 1 := by
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := X) (n := s G) hX
  obtain ⟨ℓ, hℓ, hsub⟩ := s_mem G (fun i => a (T.orderEmbOfFin hTc i))
  obtain ⟨I, hI, hp⟩ := (hasProdOneSubseq_iff _ ℓ).1 hsub
  refine ⟨I.map (T.orderEmbOfFin hTc).toEmbedding, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact hT (T.orderEmbOfFin_mem hTc y)
  · rw [← Finset.card_pos, Finset.card_map, hI]; exact hℓ
  · rw [Finset.card_map, hI]
    have := Finset.card_le_univ I
    simp at this
    omega
  · rw [Finset.prod_map]; exact hp

/-- Stuck case: every `e ∈ A \ {1}` has `e • B ⊆ A`. -/
lemma scherk_stuck {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] (A B : Finset G)
    (hA : (1 : G) ∈ A) (hB : (1 : G) ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1)
    (hs : ∀ e ∈ A, e ≠ 1 → e • B ⊆ A) :
    A.card + B.card ≤ (A * B).card + 1 := by
  have hmul : ∀ a ∈ A.erase 1, ∀ b ∈ B, a * b ∈ A.erase 1 := by
    intro a ha b hb
    have ha1 := Finset.ne_of_mem_erase ha
    have haA := Finset.mem_of_mem_erase ha
    refine Finset.mem_erase.2 ⟨fun hab => ha1 (h a haA b hb hab).1, ?_⟩
    exact hs a haA ha1 (Finset.smul_mem_smul_finset hb)
  have hdisj : Disjoint (A.erase 1) B := by
    rw [Finset.disjoint_left]
    intro b hbA hbB
    have key : ∀ n : ℕ, b ^ (n + 1) ∈ A.erase 1 := by
      intro n
      induction n with
      | zero => simpa using hbA
      | succ n ih => rw [pow_succ]; exact hmul _ ih b hbB
    have := key (orderOf b - 1)
    rw [Nat.sub_add_cancel (orderOf_pos b), pow_orderOf_eq_one] at this
    simp at this
  have hsub : (A.erase 1 ∪ B) ⊆ A * B := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_mul.2 ⟨x, Finset.mem_of_mem_erase hx, 1, hB, mul_one x⟩
    · exact Finset.mem_mul.2 ⟨1, hA, x, hx, one_mul x⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 := Finset.card_erase_add_one hA
  omega

lemma scherk {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] (A B : Finset G)
    (hA : (1 : G) ∈ A) (hB : (1 : G) ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  induction' hn : B.card using Nat.strong_induction_on with n ih generalizing A B
  by_cases hs : ∀ e ∈ A, e ≠ 1 → e • B ⊆ A
  · subst hn; exact scherk_stuck A B hA hB h hs
  · push Not at hs
    obtain ⟨e, heA, he1, hnot⟩ := hs
    have hc := Finset.mulDysonETransform.card e (A, B)
    have hsub := Finset.mulDysonETransform.subset e (A, B)
    simp only [Finset.mulDysonETransform_fst, Finset.mulDysonETransform_snd] at hc hsub
    have hB'lt : (B ∩ e⁻¹ • A).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsb => hnot ?_⟩
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.1 hy
      have h5 := Finset.mem_inter.1 (hsb hb)
      obtain ⟨a, ha, hab⟩ := Finset.mem_smul_finset.1 h5.2
      have h6 : e * b = a := by
        simp only [smul_eq_mul] at hab ⊢
        rw [← hab]; group
      simpa [h6] using ha
    have h7 := ih _ hB'lt (A ∪ e • B) (B ∩ e⁻¹ • A)
      (Finset.mem_union_left _ hA)
      (Finset.mem_inter.2 ⟨hB, Finset.mem_smul_finset.2 ⟨e, heA, by simp⟩⟩)
      (by
        intro a ha b hb hab
        have hbB := (Finset.mem_inter.1 hb).1
        obtain ⟨a2, ha2, hea⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hb).2
        simp only [smul_eq_mul] at hea
        have hebA : e * b ∈ A := by
          have : e * b = a2 := by rw [← hea]; group
          rwa [this]
        rcases Finset.mem_union.1 ha with ha | ha
        · exact h a ha b hbB hab
        · obtain ⟨c, hc', rfl⟩ := Finset.mem_smul_finset.1 ha
          simp only [smul_eq_mul] at hab
          have h3 : (e * b) * c = 1 := by rw [mul_right_comm]; exact hab
          have h4 : e * b = 1 := (h _ hebA c hc' h3).1
          exact absurd (h e heA b hbB h4).1 he1)
      rfl
    have := Finset.card_le_card hsub
    omega


lemma card_le_card_prods {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (a : Fin m → G) (ρ : ℕ) (W : Finset (Fin m))
    (hmult : ∀ g : G, (W.filter (fun i => a i = g)).card ≤ ρ)
    (hfree : ∀ J ⊆ W, J.Nonempty → J.card ≤ ρ → ∏ i ∈ J, a i ≠ 1) :
    W.card + 1 ≤ ((W.powerset.filter (fun J => J.card ≤ ρ)).image (fun J => ∏ i ∈ J, a i)).card := by
  induction ρ generalizing W with
  | zero =>
    have hW : W = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hmem : i ∈ W.filter (fun j => a j = a i) := by simp [hi]
      have h1 := hmult (a i)
      have h2 := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    subst hW
    simp only [Finset.card_empty, zero_add]
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_image.mpr ⟨∅, by simp, by simp⟩⟩
  | succ ρ ih =>
    classical
    set row : Finset (Fin m) := W.filter (fun i => ∀ j ∈ W, j < i → a j ≠ a i) with hrow
    have hrowW : row ⊆ W := Finset.filter_subset _ _
    set W2 : Finset (Fin m) := W \ row with hW2
    have hW2W : W2 ⊆ W := Finset.sdiff_subset
    have hcard : W2.card + row.card = W.card := Finset.card_sdiff_add_card_eq_card hrowW
    have hinj : Set.InjOn a (row : Set (Fin m)) := by
      intro i hi i' hi' hii
      simp only [Finset.coe_filter, hrow, Set.mem_ofPred_eq] at hi hi'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hi'.2 i hi.1 hlt hii
      · exact hi.2 i' hi'.1 hlt hii.symm
    have himg : (row.image a).card = row.card := Finset.card_image_of_injOn hinj
    have hone : (1 : G) ∉ row.image a := by
      intro h1
      obtain ⟨r, hr, hr1⟩ := Finset.mem_image.mp h1
      have hrW := hrowW hr
      exact hfree {r} (by simpa using hrW) (by simp) (by simp) (by simpa using hr1)
    set B : Finset G := insert 1 (row.image a) with hBdef
    have hBcard : B.card = row.card + 1 := by
      rw [hBdef, Finset.card_insert_of_notMem hone, himg]
    have hmult2 : ∀ g : G, (W2.filter (fun i => a i = g)).card ≤ ρ := by
      intro g
      by_cases hne : (W.filter (fun i => a i = g)).Nonempty
      · set i0 := (W.filter (fun i => a i = g)).min' hne with hi0
        have hi0mem : i0 ∈ W.filter (fun i => a i = g) := Finset.min'_mem _ _
        have hi0row : i0 ∈ row := by
          rw [hrow, Finset.mem_filter]
          refine ⟨(Finset.mem_filter.mp hi0mem).1, ?_⟩
          intro j hj hjlt hjeq
          have hjm : j ∈ W.filter (fun i => a i = g) :=
            Finset.mem_filter.mpr ⟨hj, hjeq.trans (Finset.mem_filter.mp hi0mem).2⟩
          have := Finset.min'_le _ _ hjm
          omega
        have hsub : W2.filter (fun i => a i = g) ⊆ (W.filter (fun i => a i = g)).erase i0 := by
          intro i hi
          simp only [Finset.mem_filter, hW2, Finset.mem_sdiff] at hi
          simp only [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hi.1.1, hi.2⟩
          rintro rfl
          exact hi.1.2 hi0row
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi0mem] at h1
        have h2 := hmult g
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have : W2.filter (fun i => a i = g) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro i hi
          have h1 := Finset.mem_filter.mp hi
          have hm : i ∈ W.filter (fun i => a i = g) := Finset.mem_filter.mpr ⟨hW2W h1.1, h1.2⟩
          rw [hne] at hm; simp at hm
        rw [this]; simp
    have hfree2 : ∀ J ⊆ W2, J.Nonempty → J.card ≤ ρ → ∏ i ∈ J, a i ≠ 1 :=
      fun J hJ hne hc => hfree J (hJ.trans hW2W) hne (by omega)
    have ih2 := ih W2 hmult2 hfree2
    set A : Finset G := (W2.powerset.filter (fun J => J.card ≤ ρ)).image (fun J => ∏ i ∈ J, a i)
      with hA
    have hA1 : (1 : G) ∈ A := Finset.mem_image.mpr ⟨∅, by simp, by simp⟩
    have hB1 : (1 : G) ∈ B := Finset.mem_insert_self _ _
    have hcond : ∀ x ∈ A, ∀ y ∈ B, x * y = 1 → x = 1 ∧ y = 1 := by
      intro x hx y hy hxy
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simpa using hxy
      · exfalso
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
        have hrW2 : r ∉ J := fun h => (Finset.mem_sdiff.mp (hJ.1 h)).2 hr
        refine hfree (insert r J) ?_ (by simp) ?_ ?_
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hrowW hr
          · exact hW2W (hJ.1 hi)
        · rw [Finset.card_insert_of_notMem hrW2]; omega
        · rw [Finset.prod_insert hrW2, mul_comm]; exact hxy
    have hsch := scherk A B hA1 hB1 hcond
    have hsub : A * B ⊆ (W.powerset.filter (fun J => J.card ≤ ρ + 1)).image
        (fun J => ∏ i ∈ J, a i) := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_image.mpr ⟨J, by
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hJ.1.trans hW2W, by omega⟩, by simp⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        have hrW2 : r ∉ J := fun h => (Finset.mem_sdiff.mp (hJ.1 h)).2 hr
        refine Finset.mem_image.mpr ⟨insert r J, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact hrowW hr
            · exact hW2W (hJ.1 hi)
          · rw [Finset.card_insert_of_notMem hrW2]; omega
        · rw [Finset.prod_insert hrW2]; exact mul_comm _ _
    have hle := Finset.card_le_card hsub
    omega

lemma exists_short_of_card_le {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (a : Fin m → G) (ρ : ℕ) (X : Finset (Fin m))
    (hmult : ∀ g : G, (X.filter (fun i => a i = g)).card ≤ ρ) (hX : Fintype.card G ≤ X.card) :
    ∃ J ⊆ X, J.Nonempty ∧ J.card ≤ ρ ∧ ∏ i ∈ J, a i = 1 := by
  by_contra hcon
  push Not at hcon
  have h5 := card_le_card_prods a ρ X hmult (fun J hJ hne hc => hcon J hJ hne hc)
  have h6 := Finset.card_le_univ
    ((X.powerset.filter (fun J => J.card ≤ ρ)).image (fun J => ∏ i ∈ J, a i))
  omega


lemma flex_extend {G : Type*} [CommGroup G] {m : ℕ} (a : Fin m → G)
    (U V : Finset (Fin m)) (u t : ℕ) (hUV : Disjoint U V)
    (hU : ∀ k ≤ u, ∃ J ⊆ U, J.card = k ∧ ∏ i ∈ J, a i = 1)
    (hV : ∀ X ⊆ V, t ≤ X.card → ∃ J ⊆ X, J.Nonempty ∧ J.card ≤ u ∧ ∏ i ∈ J, a i = 1) :
    ∃ W ⊆ V, (V \ W).card < t ∧
      ∀ k ≤ u + W.card, ∃ J ⊆ U ∪ W, J.card = k ∧ ∏ i ∈ J, a i = 1 := by
  classical
  induction' hn : V.card using Nat.strong_induction_on with n ih generalizing U V u
  by_cases ht : V.card < t
  · refine ⟨∅, Finset.empty_subset _, by simpa using ht, ?_⟩
    intro k hk
    simpa using hU k hk
  · obtain ⟨J, hJV, hJne, hJu, hJp⟩ := hV V subset_rfl (not_lt.mp ht)
    have hJcard : 0 < J.card := Finset.card_pos.mpr hJne
    have hlt : (V \ J).card < n := by
      rw [Finset.card_sdiff_of_subset hJV]; have := Finset.card_le_card hJV; omega
    have hdisj : Disjoint (U ∪ J) (V \ J) :=
      Finset.disjoint_union_left.mpr
        ⟨hUV.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
    have hU' : ∀ k ≤ u + J.card, ∃ J' ⊆ U ∪ J, J'.card = k ∧ ∏ i ∈ J', a i = 1 := by
      intro k hk
      by_cases hku : k ≤ u
      · obtain ⟨J', h1, h2, h3⟩ := hU k hku
        exact ⟨J', h1.trans Finset.subset_union_left, h2, h3⟩
      · obtain ⟨J', h1, h2, h3⟩ := hU (k - J.card) (by omega)
        have hd : Disjoint J' J := (hUV.mono_left h1).mono_right hJV
        refine ⟨J' ∪ J, Finset.union_subset_union h1 subset_rfl, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hd]; omega
        · rw [Finset.prod_union hd, h3, hJp, one_mul]
    have hV' : ∀ X ⊆ V \ J, t ≤ X.card →
        ∃ J' ⊆ X, J'.Nonempty ∧ J'.card ≤ u + J.card ∧ ∏ i ∈ J', a i = 1 := by
      intro X hX hXt
      obtain ⟨J', h1, h2, h3, h4⟩ := hV X (hX.trans Finset.sdiff_subset) hXt
      exact ⟨J', h1, h2, by omega, h4⟩
    obtain ⟨W', hW'V, hW'c, hW'f⟩ := ih (V \ J).card hlt (U ∪ J) (V \ J) (u + J.card) hdisj hU' hV' rfl
    have hdJ : Disjoint J W' := (Finset.disjoint_sdiff.mono_right hW'V)
    refine ⟨J ∪ W', Finset.union_subset hJV (hW'V.trans Finset.sdiff_subset), ?_, ?_⟩
    · have : V \ (J ∪ W') = (V \ J) \ W' := by ext x; simp; tauto
      rw [this]; exact hW'c
    · intro k hk
      rw [Finset.card_union_of_disjoint hdJ] at hk
      obtain ⟨J', h1, h2, h3⟩ := hW'f k (by omega)
      refine ⟨J', h1.trans ?_, h2, h3⟩
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto

lemma gao_normalized {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (a : Fin m → G) (hm : s G + Fintype.card G - 1 ≤ m)
    (hmax : ∀ g : G, (univ.filter (fun i => a i = g)).card ≤ (univ.filter (fun i => a i = 1)).card) :
    ∃ I : Finset (Fin m), I.card = Fintype.card G ∧ ∏ i ∈ I, a i = 1 := by
  set R : Finset (Fin m) := univ.filter (fun i => a i = 1) with hR
  have hUR : ∀ k ≤ R.card, ∃ J ⊆ R, J.card = k ∧ ∏ i ∈ J, a i = 1 := by
    intro k hk
    obtain ⟨J, h1, h2⟩ := Finset.exists_subset_card_eq hk
    refine ⟨J, h1, h2, Finset.prod_eq_one fun i hi => ?_⟩
    have := h1 hi
    simpa [hR] using this
  have hcomp : R.card + (Rᶜ).card = m := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ R
    simp only [Fintype.card_fin] at this ⊢
    omega
  have hd1 : Disjoint R Rᶜ := disjoint_compl_right
  have hV1 : ∀ X ⊆ Rᶜ, Fintype.card G ≤ X.card →
      ∃ J ⊆ X, J.Nonempty ∧ J.card ≤ R.card ∧ ∏ i ∈ J, a i = 1 := by
    intro X _ hX
    refine exists_short_of_card_le a R.card X (fun g => ?_) hX
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ X))).trans (hmax g)
  obtain ⟨W1, hW1, hW1c, hW1f⟩ := flex_extend a R Rᶜ R.card (Fintype.card G) hd1 hUR hV1
  have hc1 : (Rᶜ \ W1).card = (Rᶜ).card - W1.card := Finset.card_sdiff_of_subset hW1
  have hW1le : W1.card ≤ (Rᶜ).card := Finset.card_le_card hW1
  have hd2 : Disjoint (R ∪ W1) (Rᶜ \ W1) :=
    Finset.disjoint_union_left.mpr
      ⟨hd1.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  have hcR : (R ∪ W1).card = R.card + W1.card :=
    Finset.card_union_of_disjoint (hd1.mono_right hW1)
  have hS : s G ≤ R.card + W1.card := by omega
  have hV2 : ∀ X ⊆ Rᶜ \ W1, s G ≤ X.card →
      ∃ J ⊆ X, J.Nonempty ∧ J.card ≤ R.card + W1.card ∧ ∏ i ∈ J, a i = 1 := by
    intro X _ hX
    obtain ⟨J, h1, h2, h3, h4⟩ := exists_short_of_s_le a X hX
    exact ⟨J, h1, h2, by omega, h4⟩
  obtain ⟨W2, hW2, hW2c, hW2f⟩ :=
    flex_extend a (R ∪ W1) (Rᶜ \ W1) (R.card + W1.card) (s G) hd2 hW1f hV2
  have hc2 : ((Rᶜ \ W1) \ W2).card = (Rᶜ \ W1).card - W2.card :=
    Finset.card_sdiff_of_subset hW2
  have hW2le : W2.card ≤ (Rᶜ \ W1).card := Finset.card_le_card hW2
  obtain ⟨J, hJ, hJc, hJp⟩ := hW2f (Fintype.card G) (by omega)
  exact ⟨J, hJc, hJp⟩


/-- G9 (shift). Multiplying every term by `g⁻¹` (g of maximal multiplicity) keeps products of
`|G|` terms (`pow_card_eq_one`); with G8 and G1 this gives Gao's theorem. -/
lemma gao {G : Type*} [CommGroup G] [Fintype G] :
    s' G ≤ s G + Fintype.card G - 1 := by
  classical
  apply Nat.sInf_le
  intro a
  -- element of maximal multiplicity
  obtain ⟨g, -, hg⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun g => (Finset.univ.filter (fun i => a i = g)).card) Finset.univ_nonempty
  set b : Fin (s G + Fintype.card G - 1) → G := fun i => a i * g⁻¹ with hb
  have hmax : ∀ h : G, (univ.filter (fun i => b i = h)).card ≤
      (univ.filter (fun i => b i = 1)).card := by
    intro h
    have e1 : ∀ k : G, (univ.filter (fun i => b i = k)).card =
        (univ.filter (fun i => a i = k * g)).card := by
      intro k
      congr 1
      ext i
      simp only [hb, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_inv_eq_iff_eq_mul]
    rw [e1, e1, one_mul]
    exact hg _ (Finset.mem_univ _)
  obtain ⟨I, hI, hp⟩ := gao_normalized b le_rfl hmax
  rw [hasProdOneSubseq_iff]
  refine ⟨I, hI, ?_⟩
  have : ∏ i ∈ I, a i = (∏ i ∈ I, b i) * g ^ I.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [hb]
  rw [this, hp, hI, ← Nat.card_eq_fintype_card, pow_card_eq_one', one_mul]

end GaoStep

theorem OMA.solution : OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H3 := by
  intro G _ _ hc _
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  exact GaoStep.gao
