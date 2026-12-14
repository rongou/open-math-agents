import OMAStatements.S_mo_304576

/-
Crux:
∀ {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A B : C} (f : A ⟶ B),
  ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
    j ≫ q = 𝟙 A ∧
    isTrivFib F q ∧
    F.isWeq j ∧
    F.isFib p ∧
    j ≫ p = f ∧
    RightHomotopic F (q ≫ f) p
-/

open CategoryTheory OMA.S_mo_304576

private theorem mappingPathFactorization {C : Type*} [Category C]
    (F : CategoryOfFibrantObjects C) {A B : C} (f : A ⟶ B) :
    ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
      j ≫ q = 𝟙 A ∧ isTrivFib F q ∧ F.isWeq j ∧ F.isFib p ∧
      j ≫ p = f ∧ RightHomotopic F (q ≫ f) p := by
  let T := F.pathObject B
  let S := F.binProd A B
  let endpoints := T.prodXX.lift T.d₀ T.d₁
  let base := T.prodXX.lift (S.fst ≫ f) S.snd
  obtain ⟨P, hP, _⟩ := F.pullbackAlongFib base endpoints T.pair_fib
  let q := P.fst ≫ S.fst
  let p := P.fst ≫ S.snd
  have h₀ : q ≫ f = P.snd ≫ T.d₀ := by
    simpa only [q, base, endpoints, Category.assoc, BinProdData.lift_fst] using
      congrArg (fun k => k ≫ T.prodXX.fst) P.comm
  have h₁ : p = P.snd ≫ T.d₁ := by
    simpa only [p, base, endpoints, Category.assoc, BinProdData.lift_snd] using
      congrArg (fun k => k ≫ T.prodXX.snd) P.comm

  have hd₀ : F.isWeq T.d₀ := F.twoOutOfThree_left T.refl_weq (by
    rw [T.refl_d₀]
    exact F.isWeq_iso (Iso.refl B))
  obtain ⟨Q, _, hQ⟩ := F.pullbackAlongFib f T.d₀ T.d₀_fib
  let a : P.obj ⟶ Q.obj := Q.lift q P.snd h₀
  let k : Q.obj ⟶ S.obj := S.lift Q.fst (Q.snd ≫ T.d₁)
  have hk : k ≫ base = Q.snd ≫ endpoints := by
    apply T.prodXX.lift_uniq
    · simp only [base, endpoints, Category.assoc, BinProdData.lift_fst]
      rw [← Category.assoc]
      simpa only [k, BinProdData.lift_fst] using Q.comm
    · simp only [base, endpoints, k, Category.assoc, BinProdData.lift_snd]
  let b : Q.obj ⟶ P.obj := P.lift k Q.snd hk
  have ha₁ : a ≫ Q.fst = q := Q.lift_fst q P.snd h₀
  have ha₂ : a ≫ Q.snd = P.snd := Q.lift_snd q P.snd h₀
  have hb₁ : b ≫ P.fst = k := P.lift_fst k Q.snd hk
  have hb₂ : b ≫ P.snd = Q.snd := P.lift_snd k Q.snd hk
  have hbq : b ≫ q = Q.fst := by
    change b ≫ (P.fst ≫ S.fst) = Q.fst
    rw [← Category.assoc, hb₁]
    exact S.lift_fst Q.fst (Q.snd ≫ T.d₁)
  have hbp : b ≫ p = Q.snd ≫ T.d₁ := by
    change b ≫ (P.fst ≫ S.snd) = Q.snd ≫ T.d₁
    rw [← Category.assoc, hb₁]
    exact S.lift_snd Q.fst (Q.snd ≫ T.d₁)
  let e : P.obj ≅ Q.obj :=
    { hom := a
      inv := b
      hom_inv_id := by
        apply P.lift_uniq
        · apply S.lift_uniq
          · simp only [Category.assoc, Category.id_comp]
            change a ≫ b ≫ q = q
            rw [hbq, ha₁]
          · simp only [Category.assoc, Category.id_comp]
            change a ≫ b ≫ p = p
            rw [hbp, ← Category.assoc, ha₂, h₁]
        · simp only [Category.assoc, hb₂, ha₂, Category.id_comp]
      inv_hom_id := by
        apply Q.lift_uniq
        · simp only [Category.assoc, ha₁, hbq, Category.id_comp]
        · simp only [Category.assoc, ha₂, hb₂, Category.id_comp] }
  have hq : F.isWeq q := by
    rw [← ha₁]
    exact F.twoOutOfThree_comp (F.isWeq_iso e) (hQ hd₀)

  have hs : 𝟙 A ≫ f = (f ≫ T.refl) ≫ T.d₀ := by
    rw [Category.assoc, T.refl_d₀, Category.id_comp, Category.comp_id]
  let s : A ⟶ Q.obj := Q.lift (𝟙 A) (f ≫ T.refl) hs
  let j : A ⟶ P.obj := s ≫ b
  have hjq : j ≫ q = 𝟙 A := by
    change (s ≫ b) ≫ q = 𝟙 A
    rw [Category.assoc, hbq]
    exact Q.lift_fst (𝟙 A) (f ≫ T.refl) hs
  have hjp : j ≫ p = f := by
    have hs₂ : s ≫ Q.snd = f ≫ T.refl := Q.lift_snd _ _ hs
    change (s ≫ b) ≫ p = f
    rw [Category.assoc, hbp, ← Category.assoc, hs₂, Category.assoc, T.refl_d₁,
      Category.comp_id]
  have hj : F.isWeq j := F.twoOutOfThree_right hq (by
    rw [hjq]
    exact F.isWeq_iso (Iso.refl A))
  exact ⟨P.obj, j, q, p, hjq, ⟨F.isFib_comp hP (F.binProd_fst_fib A B), hq⟩, hj,
    F.isFib_comp hP (F.binProd_snd_fib A B), hjp, ⟨P.snd, h₀.symm, h₁.symm⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_304576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ F A
    constructor
    · constructor
      · intro h E p hp
        exact h p hp (𝟙 A)
      · intro h E B p hp f
        obtain ⟨P, hP, hPweq⟩ := F.pullbackAlongFib f p hp.1
        obtain ⟨s, hs⟩ := h P.fst ⟨hP, hPweq hp.2⟩
        refine ⟨s ≫ P.snd, ?_⟩
        rw [Category.assoc, ← P.comm, ← Category.assoc, hs, Category.id_comp]
    · intro bot init hinit
      constructor
      · intro h E Y p hp u v _
        obtain ⟨l, hl⟩ := h p hp v
        exact ⟨l, hinit _ _, hl⟩
      · intro h E Y p hp v
        obtain ⟨l, _, hl⟩ := h p hp (init E) v (hinit _ _)
        exact ⟨l, hl⟩
  · intro C _ F A B f
    exact mappingPathFactorization F f
  · intro C _ F A X Y hA w hw g
    obtain ⟨E, j, q, p, _, _, hj, hp, hjp, H, h₀, h₁⟩ :=
      mappingPathFactorization F w
    have hpweq : F.isWeq p := F.twoOutOfThree_left hj (hjp.symm ▸ hw)
    obtain ⟨u, hu⟩ := hA p ⟨hp, hpweq⟩ g
    refine ⟨u ≫ q, u ≫ H, ?_, ?_⟩
    · simp only [Category.assoc, h₀]
    · simp only [Category.assoc, h₁, hu]
  · intro C _ cyl A X i
    constructor
    · intro h Y f H hH
      exact h.2 H f hH
    · intro h
      exact ⟨(cyl.e₀.naturality i).symm, fun H f hH => h f H hH⟩
