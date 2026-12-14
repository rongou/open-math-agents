import OMAStatements.S_mo_198959

open OMA.S_mo_198959

private lemma mem_staircase {n : ℕ} {p : ℕ × ℕ} :
    p ∈ staircase n ↔ p.1 + p.2 + 1 < n := by
  simp only [staircase, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma card_staircase (n : ℕ) : (staircase n).card = Nat.choose n 2 := by
  induction n with
  | zero =>
    simp [staircase]
  | succ k ih =>
    have hsplit : staircase (k + 1) =
        staircase k ∪ (Finset.range k).image (fun r => (r, k - 1 - r)) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_union, mem_staircase, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases hlt : r + c + 1 < k
        · exact Or.inl hlt
        · right
          refine ⟨r, by omega, ?_⟩
          ext <;> dsimp <;> omega
      · rintro (h | ⟨r', hr', heq⟩)
        · omega
        · cases heq
          omega
    have hdisj : Disjoint (staircase k) ((Finset.range k).image (fun r => (r, k - 1 - r))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_staircase] at hp1
      rcases Finset.mem_image.mp hp2 with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      dsimp at hp1
      omega
    have hinj : Set.InjOn (fun r => (r, k - 1 - r)) (Finset.range k : Set ℕ) := by
      intro a _ b _ hab
      exact (Prod.mk.inj hab).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
      Finset.card_range, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma mem_skewStaircase {n : ℕ} {p : ℕ × ℕ} :
    p ∈ skewStaircase n ↔ p.1 + p.2 + 1 < 2 * n ∧ ¬ (p.1 < n ∧ p.2 < n) := by
  simp only [skewStaircase, Finset.mem_filter, mem_staircase]

private def skewEquivSum (n : ℕ) :
    { p // p ∈ skewStaircase n } ≃ { p // p ∈ staircase n } ⊕ { p // p ∈ staircase n } where
  toFun p :=
    if h : p.1.1 < n then
      Sum.inl ⟨(p.1.1, p.1.2 - n), by
        have hp := mem_skewStaircase.mp p.2
        rw [mem_staircase]; dsimp; omega⟩
    else
      Sum.inr ⟨(p.1.1 - n, p.1.2), by
        have hp := mem_skewStaircase.mp p.2
        rw [mem_staircase]; dsimp; omega⟩
  invFun
    | Sum.inl p => ⟨(p.1.1, p.1.2 + n), by
        have hp := mem_staircase.mp p.2
        rw [mem_skewStaircase]; dsimp; omega⟩
    | Sum.inr p => ⟨(p.1.1 + n, p.1.2), by
        have hp := mem_staircase.mp p.2
        rw [mem_skewStaircase]; dsimp; omega⟩
  left_inv p := by
    have hp := mem_skewStaircase.mp p.2
    by_cases h : p.1.1 < n
    · simp only [dif_pos h]; apply Subtype.ext; apply Prod.ext <;> (dsimp; try omega)
    · simp only [dif_neg h]; apply Subtype.ext; apply Prod.ext <;> (dsimp; try omega)
  right_inv
    | Sum.inl p => by
      have hp := mem_staircase.mp p.2
      have h : p.1.1 < n := by omega
      simp only [dif_pos h]; congr 1; apply Subtype.ext; apply Prod.ext <;> (dsimp; try omega)
    | Sum.inr p => by
      have hp := mem_staircase.mp p.2
      have h : ¬ (p.1.1 + n < n) := by omega
      simp only [dif_neg h]; congr 1; apply Subtype.ext; apply Prod.ext <;> (dsimp; try omega)

private lemma card_skewStaircase (n : ℕ) :
    (skewStaircase n).card = 2 * (staircase n).card := by
  have h := Fintype.card_congr (skewEquivSum n)
  simp only [Fintype.card_coe, Fintype.card_sum] at h
  omega

private lemma orderIsoOfFin_symm_heq {N k : ℕ} {A B : Finset (Fin N)}
    (hAB : A = B) (hA : A.card = k) (hB : B.card = k) (i : Fin k) :
    (B.orderIsoOfFin hB).symm ⟨(A.orderIsoOfFin hA i).1, hAB ▸ (A.orderIsoOfFin hA i).2⟩ = i := by
  subst hAB
  exact (A.orderIsoOfFin hA).symm_apply_apply i

private def toL (n : ℕ) (p : { p // p ∈ staircase n }) : { p // p ∈ skewStaircase n } :=
  (skewEquivSum n).symm (Sum.inl p)

private def toR (n : ℕ) (p : { p // p ∈ staircase n }) : { p // p ∈ skewStaircase n } :=
  (skewEquivSum n).symm (Sum.inr p)

private def sytToA (n : ℕ) (T : SYT (skewStaircase n)) :
    { A : Finset (Fin (skewStaircase n).card) // A.card = (staircase n).card } :=
  ⟨Finset.univ.image (fun p => T.1 (toL n p)), by
    have hinj : Function.Injective (fun p => T.1 (toL n p)) := fun a b hab =>
      Sum.inl_injective ((skewEquivSum n).symm.injective (T.1.injective hab))
    rw [Finset.card_image_of_injective _ hinj]
    simp⟩

private noncomputable def sytToL (n : ℕ) (T : SYT (skewStaircase n)) : SYT (staircase n) :=
  let A := sytToA n T
  let eA := A.1.orderIsoOfFin A.2
  have hmem : ∀ p, T.1 (toL n p) ∈ A.1 := fun p =>
    Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  let f : { p // p ∈ staircase n } → Fin (staircase n).card :=
    fun p => eA.symm ⟨T.1 (toL n p), hmem p⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 := congrArg (fun x => (eA x).1) hpq
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact Sum.inl_injective ((skewEquivSum n).symm.injective (T.1.injective h1))
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩), by
    constructor
    · intro p q hr hc
      change f p < f q
      rw [← eA.lt_iff_lt]
      simp only [f, OrderIso.apply_symm_apply, Subtype.mk_lt_mk]
      exact T.2.1 (toL n p) (toL n q) hr (by dsimp [toL, skewEquivSum]; omega)
    · intro p q hc hr
      change f p < f q
      rw [← eA.lt_iff_lt]
      simp only [f, OrderIso.apply_symm_apply, Subtype.mk_lt_mk]
      exact T.2.2 (toL n p) (toL n q) (by dsimp [toL, skewEquivSum]; omega) hr⟩

private noncomputable def sytToR (n : ℕ) (T : SYT (skewStaircase n)) : SYT (staircase n) :=
  let A := sytToA n T
  have hAc : A.1ᶜ.card = (staircase n).card := by
    rw [Finset.card_compl, Fintype.card_fin, A.2, card_skewStaircase]
    omega
  let eAc := A.1ᶜ.orderIsoOfFin hAc
  have hmem : ∀ p, T.1 (toR n p) ∈ A.1ᶜ := by
    intro p
    rw [Finset.mem_compl]
    intro hm
    rcases Finset.mem_image.mp hm with ⟨q, -, hq⟩
    exact Sum.inl_ne_inr ((skewEquivSum n).symm.injective (T.1.injective hq))
  let f : { p // p ∈ staircase n } → Fin (staircase n).card :=
    fun p => eAc.symm ⟨T.1 (toR n p), hmem p⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    have h1 := congrArg (fun x => (eAc x).1) hpq
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact Sum.inr_injective ((skewEquivSum n).symm.injective (T.1.injective h1))
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩), by
    constructor
    · intro p q hr hc
      change f p < f q
      rw [← eAc.lt_iff_lt]
      simp only [f, OrderIso.apply_symm_apply, Subtype.mk_lt_mk]
      exact T.2.1 (toR n p) (toR n q) (by dsimp [toR, skewEquivSum]; omega) hc
    · intro p q hc hr
      change f p < f q
      rw [← eAc.lt_iff_lt]
      simp only [f, OrderIso.apply_symm_apply, Subtype.mk_lt_mk]
      exact T.2.2 (toR n p) (toR n q) hc (by dsimp [toR, skewEquivSum]; omega)⟩

private noncomputable def sytInv (n : ℕ)
    (A : { A : Finset (Fin (skewStaircase n).card) // A.card = (staircase n).card })
    (TL TR : SYT (staircase n)) : SYT (skewStaircase n) :=
  have hAc : A.1ᶜ.card = (staircase n).card := by
    rw [Finset.card_compl, Fintype.card_fin, A.2, card_skewStaircase]
    omega
  let eA := A.1.orderIsoOfFin A.2
  let eAc := A.1ᶜ.orderIsoOfFin hAc
  let f : { p // p ∈ skewStaircase n } → Fin (skewStaircase n).card := fun p =>
    match skewEquivSum n p with
    | Sum.inl q => (eA (TL.1 q)).1
    | Sum.inr q => (eAc (TR.1 q)).1
  have hinj : Function.Injective f := by
    intro p₁ p₂ h
    dsimp [f] at h
    cases h1 : skewEquivSum n p₁ with
    | inl q₁ =>
      cases h2 : skewEquivSum n p₂ with
      | inl q₂ =>
        rw [h1, h2] at h
        have hq : q₁ = q₂ := TL.1.injective (eA.injective (Subtype.ext h))
        subst hq
        exact (skewEquivSum n).injective (h1.trans h2.symm)
      | inr q₂ =>
        rw [h1, h2] at h
        dsimp at h
        exact absurd (h ▸ (eA (TL.1 q₁)).2) (Finset.mem_compl.mp (eAc (TR.1 q₂)).2)
    | inr q₁ =>
      cases h2 : skewEquivSum n p₂ with
      | inl q₂ =>
        rw [h1, h2] at h
        dsimp at h
        exact absurd (h.symm ▸ (eA (TL.1 q₂)).2) (Finset.mem_compl.mp (eAc (TR.1 q₁)).2)
      | inr q₂ =>
        rw [h1, h2] at h
        have hq : q₁ = q₂ := TR.1.injective (eAc.injective (Subtype.ext h))
        subst hq
        exact (skewEquivSum n).injective (h1.trans h2.symm)
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩), by
    constructor
    · intro p q hr hc
      change f p < f q
      dsimp [f]
      by_cases hp : p.1.1 < n
      · have hq : q.1.1 < n := hr ▸ hp
        simp only [skewEquivSum, Equiv.coe_fn_mk, dif_pos hp, dif_pos hq]
        exact eA.strictMono (TL.2.1 _ _ hr (by
          have := mem_skewStaircase.mp p.2; have := mem_skewStaircase.mp q.2
          dsimp; omega))
      · have hq : ¬ q.1.1 < n := hr ▸ hp
        simp only [skewEquivSum, Equiv.coe_fn_mk, dif_neg hp, dif_neg hq]
        exact eAc.strictMono (TR.2.1 _ _ (by dsimp; omega) hc)
    · intro p q hc hr
      change f p < f q
      dsimp [f]
      have hp_skew := mem_skewStaircase.mp p.2
      have hq_skew := mem_skewStaircase.mp q.2
      by_cases hp : p.1.1 < n
      · have hq : q.1.1 < n := by omega
        simp only [skewEquivSum, Equiv.coe_fn_mk, dif_pos hp, dif_pos hq]
        exact eA.strictMono (TL.2.2 _ _ (by dsimp; omega) hr)
      · have hq : ¬ q.1.1 < n := by omega
        simp only [skewEquivSum, Equiv.coe_fn_mk, dif_neg hp, dif_neg hq]
        exact eAc.strictMono (TR.2.2 _ _ hc (by dsimp; omega))⟩

private noncomputable def sytEquiv (n : ℕ) :
    SYT (skewStaircase n) ≃
      { A : Finset (Fin (skewStaircase n).card) // A.card = (staircase n).card } ×
        SYT (staircase n) × SYT (staircase n) where
  toFun T := (sytToA n T, sytToL n T, sytToR n T)
  invFun x := sytInv n x.1 x.2.1 x.2.2
  left_inv T := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    change (match skewEquivSum n p with
      | Sum.inl q => ((sytToA n T).1.orderIsoOfFin (sytToA n T).2 ((sytToL n T).1 q)).1
      | Sum.inr q => ((sytToA n T).1ᶜ.orderIsoOfFin _ ((sytToR n T).1 q)).1) = T.1 p
    cases h : skewEquivSum n p with
    | inl q =>
      have hp : p = toL n q := by simpa [toL] using congrArg (skewEquivSum n).symm h
      subst hp
      simp [sytToL, Equiv.ofBijective_apply]
    | inr q =>
      have hp : p = toR n q := by simpa [toR] using congrArg (skewEquivSum n).symm h
      subst hp
      simp [sytToR, Equiv.ofBijective_apply]
  right_inv := fun ⟨A, TL, TR⟩ => by
    have hAeq : (sytToA n (sytInv n A TL TR)).1 = A.1 := by
      ext x
      simp only [sytToA, sytInv, toL, Finset.mem_image, Finset.mem_univ, true_and,
        Equiv.ofBijective_apply, Equiv.apply_symm_apply]
      constructor
      · rintro ⟨p, rfl⟩
        exact (A.1.orderIsoOfFin A.2 (TL.1 p)).2
      · intro hx
        refine ⟨TL.1.symm ((A.1.orderIsoOfFin A.2).symm ⟨x, hx⟩), ?_⟩
        simp
    refine Prod.ext (Subtype.ext hAeq) (Prod.ext (Subtype.ext (Equiv.ext ?_)) (Subtype.ext (Equiv.ext ?_)))
    · intro p
      simp only [sytToL, sytInv, toL, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
      exact orderIsoOfFin_symm_heq hAeq.symm A.2 (sytToA n (sytInv n A TL TR)).2 (TL.1 p)
    · intro p
      have hAceq : A.1ᶜ = (sytToA n (sytInv n A TL TR)).1ᶜ := congrArg compl hAeq.symm
      simp only [sytToR, sytInv, toR, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
      exact orderIsoOfFin_symm_heq hAceq _ _ (TR.1 p)

theorem OMA.solution : type_of% @OMA.S_mo_198959.main := by
  intro n
  have hpow : Fintype.card
      { A : Finset (Fin (skewStaircase n).card) // A.card = (staircase n).card } =
      (skewStaircase n).card.choose (staircase n).card := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun A : Finset (Fin (skewStaircase n).card) =>
        A.card = (staircase n).card) =
        Finset.powersetCard (staircase n).card (Finset.univ : Finset (Fin (skewStaircase n).card)) := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch : (skewStaircase n).card.choose (staircase n).card =
      (2 * n.choose 2).choose (n.choose 2) := by
    rw [card_skewStaircase, card_staircase]
  rw [Fintype.card_congr (sytEquiv n), Fintype.card_prod, Fintype.card_prod, hpow, hch, sq]
