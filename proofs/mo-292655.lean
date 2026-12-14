import OMAStatements.S_mo_292655

-- Crux (q16): For every field k, k-linear pretriangulated category C
-- with integer shifts and finite biproducts, type ι, and family S : ι → C,
-- assume that for every i j : ι with i ≠ j every f : S i ⟶ S j is zero,
-- and that for every i : ι and f : S i ⟶ S i there is c : k with f = c • 𝟙 (S i).
-- For every a : ℤ and every distinguished triangle A ⟶ X ⟶ B ⟶ A⟦1⟧,
-- if A and B are finite sums of objects (S i)⟦a⟧ and (S j)⟦a+1⟧ respectively,
-- there exist a finite sum B' of objects (S j)⟦a+1⟧, a finite sum A' of
-- objects (S i)⟦a⟧, and maps making B' ⟶ X ⟶ A' ⟶ B'⟦1⟧ distinguished.
-- The sums may be empty.

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open scoped ZeroObject

namespace OMA

section Tower

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ a : ℤ, (shiftFunctor C a).Additive] [Pretriangulated C]
variable {ι : Type*}

private def q0 (S : ι → C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ i (a : S i ⟶ X), a ≫ f = 0

private inductive GhostChain (S : ι → C) (P : ObjectProperty C) :
    (m : ℕ) → {X Y : C} → (X ⟶ Y) → Prop
  | nil {X : C} (hX : P X) : GhostChain S P 0 (𝟙 X)
  | cons {m : ℕ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (hX : P X) (hf : q0 S f) (hg : GhostChain S P m g) :
      GhostChain S P (m + 1) (f ≫ g)

private lemma GhostChain.src {S : ι → C} {P : ObjectProperty C}
    {m : ℕ} {X Y : C} {f : X ⟶ Y} (hf : GhostChain S P m f) : P X := by
  cases hf <;> assumption

private lemma q1 (T : Triangle C) (hT : T ∈ distTriang C) {Z : C}
    (h₁ : ∀ f : Z ⟶ T.obj₁, f = 0) (h₃ : ∀ f : Z ⟶ T.obj₃, f = 0)
    (f : Z ⟶ T.obj₂) : f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f (h₃ _)
  rw [h₁ g, zero_comp]

private lemma q2 (T : Triangle C) (hT : T ∈ distTriang C) {Z : C}
    (h₁ : ∀ f : T.obj₁ ⟶ Z, f = 0) (h₃ : ∀ f : T.obj₃ ⟶ Z, f = 0)
    (f : T.obj₂ ⟶ Z) : f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f (h₁ _)
  rw [h₃ g, comp_zero]

private lemma q3 {k : Type*} [Field k] [Linear k C]
    (S : ι → C) (i : ι)
    (P : ObjectProperty C)
    (hP : ∀ T : Triangle C, T ∈ distTriang C → P T.obj₁ → P T.obj₃ → P T.obj₂)
    (hSi : P (S i))
    (horth : ∀ j, j ≠ i → ∀ f : S j ⟶ S i, f = 0)
    (hscalar : ∀ f : S i ⟶ S i, ∃ t : k, f = t • 𝟙 (S i))
    (hneg : ∀ f : (S i)⟦(1 : ℤ)⟧ ⟶ S i, f = 0)
    (h₂ : ∀ f : (S i)⟦(-1 : ℤ)⟧ ⟶ (S i)⟦(1 : ℤ)⟧, f = 0)
    (δ₀ : S i ⟶ (S i)⟦(1 : ℤ)⟧) (hδ₀ : δ₀ ≠ 0) (m : ℕ) :
    ∃ (X : C) (a : S i ⟶ X) (f : X ⟶ S i) (δ : X ⟶ (S i)⟦(1 : ℤ)⟧),
      (∀ j (b : S j ⟶ X), ∃ c : S j ⟶ S i, b = c ≫ a) ∧
      (∀ g : X⟦(-1 : ℤ)⟧ ⟶ (S i)⟦(1 : ℤ)⟧, g = 0) ∧
      GhostChain S P m f ∧ f ≠ 0 ∧ a ≫ δ = δ₀ := by
  classical
  induction m with
  | zero =>
    refine ⟨S i, 𝟙 _, 𝟙 _, δ₀, ?_, h₂, .nil hSi, ?_, by simp⟩
    · exact fun _ b => ⟨b, by simp⟩
    · intro h
      exact hδ₀ (by simpa using congrArg (fun g => g ≫ δ₀) h)
  | succ m ih =>
    obtain ⟨X, a, f, δ, hfac, hX, hf, hf₀, haδ⟩ := ih
    obtain ⟨Y, b, q, hT⟩ := distinguished_cocone_triangle₂ δ
    let T := Triangle.mk b q δ
    have hqδ : q ≫ δ = 0 := comp_distTriang_mor_zero₂₃ T hT
    have hq : q0 S q := by
      intro j g
      obtain ⟨c, hc⟩ := hfac j (g ≫ q)
      have hz : c ≫ δ₀ = 0 := by
        rw [← haδ, ← Category.assoc, ← hc, Category.assoc]
        exact (congrArg (fun d => g ≫ d) hqδ).trans comp_zero
      have hc₀ : c = 0 := by
        by_cases h : j = i
        · subst j
          obtain ⟨t, rfl⟩ := hscalar c
          rw [Linear.smul_comp, Category.id_comp] at hz
          rcases smul_eq_zero.mp hz with ht | hd
          · simp [ht]
          · exact (hδ₀ hd).elim
        · exact horth j h c
      simp [hc, hc₀]
    have hY : ∀ g : Y⟦(-1 : ℤ)⟧ ⟶ (S i)⟦(1 : ℤ)⟧, g = 0 :=
      q2 _ (Triangle.shift_distinguished T hT (-1)) h₂ hX
    have hfq : q ≫ f ≠ 0 := by
      intro hz
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T hT f hz
      change f = δ ≫ g at hg
      exact hf₀ (hg.trans ((congrArg (fun t => δ ≫ t) (hneg g)).trans comp_zero))
    obtain ⟨δ', hδ'⟩ := Triangle.yoneda_exact₂ T.invRotate
      (inv_rot_of_distTriang T hT) δ₀ (hX _)
    refine ⟨Y, b, q ≫ f, δ', ?_, hY, .cons (hP T hT hSi hf.src) hq hf, hfq, hδ'.symm⟩
    intro j g
    exact Triangle.coyoneda_exact₂ T hT g (hq j g)

end Tower

section Filtration

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ a : ℤ, (shiftFunctor C a).Additive] [Pretriangulated C]

open ObjectProperty

private def q4 (L : ℤ → ObjectProperty C) : List ℤ → ObjectProperty C
  | [] => fun X => IsZero X
  | d :: ds => (L d).extensionProduct (q4 L ds)

private lemma q5 (a : ℤ) (ds : List ℤ) :
    (ds.orderedInsert (· ≥ ·) a).length = ds.length + 1 := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    by_cases hab : a ≥ b
    · simp [List.orderedInsert, hab]
    · simp [List.orderedInsert, hab, ih, Nat.add_assoc]

private lemma q6 [IsTriangulated C] {L : ℤ → ObjectProperty C}
    (swap : ∀ a b, a < b → (L a).extensionProduct (L b) ≤ (L b).extensionProduct (L a))
    (a : ℤ) (ds : List ℤ) :
    (L a).extensionProduct (q4 L ds) ≤ q4 L (ds.orderedInsert (· ≥ ·) a) := by
  induction ds with
  | nil => exact le_rfl
  | cons b ds ih =>
    by_cases hab : a ≥ b
    · simp only [List.orderedInsert, if_pos hab, q4]
      exact le_rfl
    · simp only [List.orderedInsert, if_neg hab, q4]
      rw [← extensionProduct_assoc]
      exact (monotone_extensionProduct_left _ (swap a b (lt_of_not_ge hab))).trans
        (by rw [extensionProduct_assoc]; exact monotone_extensionProduct_right _ ih)

private lemma q7 [IsTriangulated C] {L : ℤ → ObjectProperty C}
    (swap : ∀ a b, a < b → (L a).extensionProduct (L b) ≤ (L b).extensionProduct (L a))
    (ds : List ℤ) :
    ∃ es : List ℤ, es.length = ds.length ∧ es.Pairwise (· ≥ ·) ∧ q4 L ds ≤ q4 L es := by
  induction ds with
  | nil => exact ⟨[], rfl, .nil, le_rfl⟩
  | cons a ds ih =>
    obtain ⟨es, hlen, hsort, hle⟩ := ih
    refine ⟨es.orderedInsert (· ≥ ·) a, by rw [q5, hlen, List.length_cons],
      hsort.orderedInsert a es, ?_⟩
    exact (monotone_extensionProduct_right (L a) hle).trans (q6 swap a es)

private lemma q8 {L : ℤ → ObjectProperty C} {a b : ℤ}
    (hzero : ∀ {A B : C}, L a A → L b B → ∀ f : B ⟶ A⟦(1 : ℤ)⟧, f = 0) :
    (L a).extensionProduct (L b) ≤ (L b).extensionProduct (L a) := by
  intro X hX
  obtain ⟨A, B, f, g, h, hT, hA, hB⟩ := hX
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT (hzero hA hB h)
  have hBA : (L b).extensionProduct (L a) (B ⊞ A) :=
    ⟨B, A, biprod.inl, biprod.snd, 0, binaryBiproductTriangle_distinguished B A, hB, hA⟩
  exact ((L b).extensionProduct (L a)).prop_of_iso (biprod.braiding B A ≪≫ e.symm) hBA

private lemma q9 {X Y : C} {a b : ℤ}
    (h : ∀ g : X ⟶ Y⟦b - a⟧, g = 0)
    (f : X⟦a⟧ ⟶ Y⟦b⟧) : f = 0 := by
  let F := shiftFunctor C (-a)
  let eX : X ≅ F.obj (X⟦a⟧) :=
    ((shiftFunctorZero C ℤ).app X).symm ≪≫
      (shiftFunctorAdd' C a (-a) 0 (add_neg_cancel a)).app X
  let eY : Y⟦b - a⟧ ≅ F.obj (Y⟦b⟧) :=
    (shiftFunctorAdd' C b (-a) (b-a) (sub_eq_add_neg b a).symm).app Y
  have h' : eX.hom ≫ F.map f ≫ eY.inv = 0 := h _
  apply F.map_injective
  rw [F.map_zero, ← cancel_mono eY.inv, ← cancel_epi eX.hom]
  simpa only [zero_comp, comp_zero] using h'

variable {ι : Type} [HasFiniteBiproducts C]

private def q10 (S : ι → C) (a : ℤ) : ObjectProperty C :=
  fun X => ∃ (r : ℕ) (s : Fin r → ι), Nonempty (X ≅ ⨁ fun j => (S (s j))⟦a⟧)

private noncomputable def q11 {r : ℕ} (X : Fin (r + 1) → C)
    (i : Fin (r + 1)) : X i ⊞ (⨁ fun j => X (i.succAbove j)) ≅ ⨁ X where
  hom := biprod.desc (biproduct.ι X i) (biproduct.desc fun j => biproduct.ι X (i.succAbove j))
  inv := biprod.lift (biproduct.π X i) (biproduct.lift fun j => biproduct.π X (i.succAbove j))
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp
      · apply biproduct.hom_ext
        intro j
        simp [biproduct.ι_π, (Fin.succAbove_ne i j).symm]
    · apply biproduct.hom_ext'
      intro j
      apply biprod.hom_ext
      · simp [biproduct.ι_π, Fin.succAbove_ne i j]
      · apply biproduct.hom_ext
        intro l
        by_cases h : j = l
        · subst l
          simp
        · simp [biproduct.ι_π, h, fun he => h (Fin.succAbove_right_injective he)]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · have hh : biproduct.ι X i ≫
          biproduct.lift (fun l => biproduct.π X (i.succAbove l)) = 0 := by
        apply biproduct.hom_ext
        intro l
        simp [biproduct.ι_π, (Fin.succAbove_ne i l).symm]
      simp only [biprod.lift_eq, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      simp [← Category.assoc, hh]
    · have hh : biproduct.ι X (i.succAbove l) ≫
          biproduct.lift (fun j => biproduct.π X (i.succAbove j)) =
          biproduct.ι (fun j => X (i.succAbove j)) l := by
        apply biproduct.hom_ext
        intro j
        by_cases h : l = j
        · subst j
          simp
        · simp [biproduct.ι_π, h, fun he => h (Fin.succAbove_right_injective he)]
      simp only [biprod.lift_eq, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      simp [← Category.assoc, hh, Fin.succAbove_ne i l]

private noncomputable def q12 (X : Bool → C) :
    X false ⊞ X true ≅ ∏ᶜ X where
  hom := Pi.lift fun j => match j with
    | false => biprod.fst
    | true => biprod.snd
  inv := biprod.lift (Pi.π X false) (Pi.π X true)
  hom_inv_id := by apply biprod.hom_ext <;> simp
  inv_hom_id := by apply Pi.hom_ext; intro j; cases j <;> simp

private lemma q13 {X Y : Bool → C} (f : ∀ j, X j ⟶ Y j) :
    biprod.map (f false) (f true) ≫ (q12 Y).hom =
      (q12 X).hom ≫ Limits.Pi.map f := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, Pi.map_π]
  cases j
  · rw [show (q12 Y).hom ≫ Pi.π Y false = biprod.fst from Pi.lift_π _ _,
      ← Category.assoc,
      show (q12 X).hom ≫ Pi.π X false = biprod.fst from Pi.lift_π _ _,
      biprod.map_fst]
  · rw [show (q12 Y).hom ≫ Pi.π Y true = biprod.snd from Pi.lift_π _ _,
      ← Category.assoc,
      show (q12 X).hom ≫ Pi.π X true = biprod.snd from Pi.lift_π _ _,
      biprod.map_snd]

private lemma q14 (T U : Triangle C) (hT : T ∈ distTriang C)
    (hU : U ∈ distTriang C) {A B : C} (p : A ⟶ B) [IsIso p]
    (e₁ : T.obj₁ ≅ A ⊞ U.obj₁) (e₂ : T.obj₂ ≅ B ⊞ U.obj₂)
    (h : T.mor₁ ≫ e₂.hom = e₁.hom ≫ biprod.map p U.mor₁) :
    Nonempty (T.obj₃ ≅ U.obj₃) := by
  obtain ⟨Z, f, g, hp⟩ := distinguished_cocone_triangle p
  let V := Triangle.mk p f g
  have hZ : IsZero Z := Triangle.isZero₃_of_isIso₁ V hp (show IsIso p from inferInstance)
  let W : Bool → Triangle C := fun j => match j with
    | false => V
    | true => U
  have hW : ∀ j, W j ∈ distTriang C := by intro j; cases j; exact hp; exact hU
  let e₁' : A ⊞ U.obj₁ ≅ (productTriangle W).obj₁ :=
    q12 (fun j => (W j).obj₁)
  let e₂' : B ⊞ U.obj₂ ≅ (productTriangle W).obj₂ :=
    q12 (fun j => (W j).obj₂)
  have hz : biprod.map p U.mor₁ ≫ e₂'.hom = e₁'.hom ≫ (productTriangle W).mor₁ := by
    exact q13 (fun j => (W j).mor₁)
  let e := isoTriangleOfIso₁₂ T (productTriangle W) hT (productTriangle_distinguished W hW)
    (e₁ ≪≫ e₁') (e₂ ≪≫ e₂') (by
      change T.mor₁ ≫ (e₂.hom ≫ e₂'.hom) = (e₁.hom ≫ e₁'.hom) ≫ _
      rw [← Category.assoc T.mor₁, h, Category.assoc, hz, ← Category.assoc])
  refine ⟨Triangle.π₃.mapIso e ≪≫ ?_⟩
  let Y : Bool → C := fun j => (W j).obj₃
  change (∏ᶜ Y) ≅ U.obj₃
  refine ⟨Pi.π Y true, Pi.lift (fun j => match j with | false => 0 | true => 𝟙 _), ?_, by simp⟩
  apply Pi.hom_ext
  intro j
  cases j
  · exact hZ.eq_of_tgt _ _
  · simp

private lemma q15 {k : Type*} [Field k] [Linear k C]
    (S : ι → C) (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hscalar : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    {i j : ι} {a : ℤ} (f : (S i)⟦a⟧ ⟶ (S j)⟦a⟧) (hf : f ≠ 0) : IsIso f := by
  let F := shiftFunctor C a
  let f' : S i ⟶ S j := F.preimage f
  have hm : F.map f' = f := F.map_preimage f
  have hf' : f' ≠ 0 := by
    intro h
    exact hf (by rw [← hm, h, F.map_zero])
  have hij : i = j := by
    by_contra h
    exact hf' (horth i j h f')
  subst j
  obtain ⟨c, hc⟩ := hscalar i f'
  have hcn : c ≠ 0 := by
    intro h
    exact hf' (by simp [hc, h])
  let e : S i ≅ S i :=
    ⟨f', c⁻¹ • 𝟙 _, by rw [hc]; simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hcn],
      by rw [hc]; simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hcn]⟩
  rw [← hm]
  exact (F.mapIso e).isIso_hom

private lemma q16 {k : Type*} [Field k] [Linear k C]
    (S : ι → C) (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hscalar : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (a : ℤ) :
    (q10 S a).extensionProduct (q10 S (a+1)) ≤
      (q10 S (a+1)).extensionProduct (q10 S a) := by
  classical
  intro X hX
  obtain ⟨A, B, f₁, f₂, h, hT, ⟨s, u, ⟨eA⟩⟩, ⟨t, v, ⟨eB⟩⟩⟩ := hX
  induction t generalizing s A B X with
  | zero =>
    have hz : IsZero (⨁ fun j => (S (v j))⟦a+1⟧) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply biproduct.hom_ext'
      intro j
      exact Fin.elim0 j
    have hz : IsZero B := hz.of_iso eB
    have hh : h = 0 := hz.eq_of_src _ _
    obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hh
    exact ((q10 S (a+1)).extensionProduct (q10 S a)).prop_of_iso
      (biprod.braiding B A ≪≫ e.symm)
      ⟨B, A, biprod.inl, biprod.snd, 0, binaryBiproductTriangle_distinguished B A,
        ⟨0, v, ⟨eB⟩⟩, ⟨s, u, ⟨eA⟩⟩⟩
  | succ t ih =>
    by_cases hh : h = 0
    · obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hh
      exact ((q10 S (a+1)).extensionProduct (q10 S a)).prop_of_iso
        (biprod.braiding B A ≪≫ e.symm)
        ⟨B, A, biprod.inl, biprod.snd, 0, binaryBiproductTriangle_distinguished B A,
          ⟨t+1, v, ⟨eB⟩⟩, ⟨s, u, ⟨eA⟩⟩⟩
    let F := shiftFunctor C (1 : ℤ)
    let Y : Fin (t+1) → C := fun j => (S (v j))⟦a+1⟧
    let Z : Fin s → C := fun j => (S (u j))⟦a+1⟧
    let W : Fin s → C := fun j => (S (u j))⟦a⟧
    let adj (j : Fin s) : F.obj (W j) ≅ Z j :=
      ((shiftFunctorAdd' C a 1 (a+1) rfl).app (S (u j))).symm
    let EA : F.obj A ≅ ⨁ Z :=
      F.mapIso eA ≪≫ F.mapBiproduct W ≪≫ biproduct.mapIso adj
    let d : (⨁ Y) ⟶ ⨁ Z := eB.inv ≫ h ≫ EA.hom
    have hd : d ≠ 0 := by
      intro hd
      apply hh
      apply (cancel_epi eB.inv).mp
      apply (cancel_mono EA.hom).mp
      simpa only [d, Category.assoc, comp_zero, zero_comp] using hd
    have hp : ∃ j l, biproduct.ι Y j ≫ d ≫ biproduct.π Z l ≠ 0 := by
      by_contra! hz
      apply hd
      apply biproduct.hom_ext'
      intro j
      apply biproduct.hom_ext
      intro l
      simpa only [Category.assoc, comp_zero, zero_comp] using hz j l
    obtain ⟨j, l, hp⟩ := hp
    cases s with
    | zero => exact Fin.elim0 l
    | succ s =>
      let E₁ := q11 Y j
      let E₂ := q11 Z l
      let D := E₁.hom ≫ d ≫ E₂.inv
      let p := biprod.inl ≫ D ≫ biprod.fst
      have hp' : p = biproduct.ι Y j ≫ d ≫ biproduct.π Z l := by
        simp [p, D, E₁, E₂, q11]
      letI : IsIso p := q15 S horth hscalar _ (hp' ▸ hp)
      obtain ⟨L, R, g, hdiag⟩ := Biprod.gaussian D
      let A' := ⨁ fun k => W (l.succAbove k)
      let B' := ⨁ fun k => Y (j.succAbove k)
      let EA' : F.obj A' ≅ ⨁ fun k => Z (l.succAbove k) :=
        F.mapBiproduct _ ≪≫ biproduct.mapIso (fun k => adj (l.succAbove k))
      obtain ⟨X', l', r', hT'⟩ := distinguished_cocone_triangle₂ (g ≫ EA'.inv)
      let T := Triangle.mk f₁ f₂ h
      let T' := Triangle.mk l' r' (g ≫ EA'.inv)
      let e₁ := eB ≪≫ E₁.symm ≪≫ L.symm
      let e₂ := EA ≪≫ E₂.symm ≪≫ R ≪≫ biprod.mapIso (Iso.refl _) EA'.symm
      have hcomm : T.rotate.rotate.mor₁ ≫ e₂.hom =
          e₁.hom ≫ biprod.map p T'.rotate.rotate.mor₁ := by
        change h ≫ e₂.hom = e₁.hom ≫ biprod.map p (g ≫ EA'.inv)
        have hcomp : biprod.map p g ≫ (biprod.mapIso (Iso.refl (Z l)) EA'.symm).hom =
            biprod.map p (g ≫ EA'.inv) := by
          apply biprod.hom_ext <;> simp [biprod.mapIso]
        rw [← hcomp, ← hdiag]
        simp [e₁, e₂, D, d, Category.assoc]
      obtain ⟨e⟩ := q14 T.rotate.rotate T'.rotate.rotate
        (rot_of_distTriang _ (rot_of_distTriang T hT))
        (rot_of_distTriang _ (rot_of_distTriang T' hT')) p e₁ e₂ hcomm
      have hX' := ih (s := s) (u := fun k => u (l.succAbove k))
        (v := fun k => v (j.succAbove k)) (A := A') (B := B') (X := X') l' r'
        (g ≫ EA'.inv) hT' (Iso.refl _) (Iso.refl _)
      exact ((q10 S (a+1)).extensionProduct (q10 S a)).prop_of_iso
        (F.preimageIso e).symm hX'

private lemma q17 (S : ι → C)
    (hneg : ∀ i j (m : ℤ), m < 0 → ∀ f : S i ⟶ (S j)⟦m⟧, f = 0)
    {a b : ℤ} (hab : a + 1 < b) :
    (q10 S a).extensionProduct (q10 S b) ≤ (q10 S b).extensionProduct (q10 S a) := by
  apply q8
  intro A B hA hB f
  obtain ⟨r, s, ⟨eA⟩⟩ := hA
  obtain ⟨t, v, ⟨eB⟩⟩ := hB
  let F := shiftFunctor C (1 : ℤ)
  let Y : Fin r → C := fun j => (S (s j))⟦a⟧
  let Z : Fin t → C := fun j => (S (v j))⟦b⟧
  let d := eB.inv ≫ f ≫ F.map eA.hom
  have hd : d = 0 := by
    apply biproduct.hom_ext'
    intro j
    apply (cancel_mono (F.mapBiproduct Y).hom).mp
    apply biproduct.hom_ext
    intro k
    have hk : (F.mapBiproduct Y).hom ≫ biproduct.π (F.obj ∘ Y) k =
        F.map (biproduct.π Y k) := by
      rw [Functor.mapBiproduct_hom]
      exact biproduct.lift_π _ _
    simp only [Category.assoc, comp_zero, zero_comp]
    rw [hk]
    let e := (shiftFunctorAdd' C a 1 (a+1) rfl).app (S (s k))
    have h := q9 (a := b) (b := a+1)
      (hneg (v j) (s k) (a+1-b) (by omega))
      (biproduct.ι Z j ≫ d ≫ F.map (biproduct.π Y k) ≫ e.inv)
    exact (cancel_mono e.inv).mp (by
      simpa only [Category.assoc, biproduct.lift_π_assoc, zero_comp] using h)
  have he : IsIso (F.map eA.hom) := inferInstance
  rw [← cancel_mono (F.map eA.hom), ← cancel_epi eB.inv]
  simpa only [zero_comp, comp_zero] using hd

private lemma q18 {L : ℤ → ObjectProperty C} {ds : List ℤ} {Z : C}
    (hneg : ∀ d ∈ ds, ∀ {A : C}, L d A → ∀ f : Z ⟶ A, f = 0)
    {X : C} (hX : q4 L ds X) (f : Z ⟶ X) : f = 0 := by
  induction ds generalizing X with
  | nil => exact (show IsZero X from hX).eq_of_tgt _ _
  | cons d ds ih =>
    obtain ⟨A, B, a, b, c, hT, hA, hB⟩ := hX
    exact q1 (Triangle.mk a b c) hT (hneg d (by simp) hA)
      (ih (fun e he => hneg e (by simp [he])) hB) f

private lemma q19 {S : ι → C} {P : ObjectProperty C}
    {L : ℤ → ObjectProperty C}
    (hpos : ∀ {d : ℤ} {U V : C}, 0 < d → L d U → P V → ∀ f : U ⟶ V, f = 0)
    (hneg : ∀ {d : ℤ} {U V : C}, d < 0 → L d U → P V → ∀ f : V ⟶ U, f = 0)
    (hzero : ∀ {U V W : C}, L 0 U → ∀ {q : V ⟶ W}, q0 S q →
      ∀ g : U ⟶ V, g ≫ q = 0)
    {ds : List ℤ} (hsort : ds.Pairwise (· ≥ ·))
    {X Y U V : C} {q : X ⟶ Y} (hq : GhostChain S P ds.length q)
    (hU : q4 L ds U) (hV : P V) (a : V ⟶ U) (b : U ⟶ X) : a ≫ b ≫ q = 0 := by
  induction ds generalizing X Y U with
  | nil =>
    rw [(show IsZero U from hU).eq_of_tgt a 0, zero_comp]
  | cons d ds ih =>
    have hX := hq.src
    by_cases hd : d < 0
    · have hall : ∀ e ∈ d :: ds, e < 0 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hd
        · exact lt_of_le_of_lt ((List.pairwise_cons.mp hsort).1 _ he) hd
      have ha := q18 (fun e he {_} h => hneg (hall e he) h hV) hU a
      rw [ha, zero_comp]
    · obtain ⟨A, B, l, r, t, hT, hA, hB⟩ := hU
      cases hq with
      | @cons _ _ _ _ q' q'' _ hf hg =>
        have hz : (l ≫ b) ≫ q' = 0 := by
          rcases eq_or_lt_of_le (le_of_not_gt hd) with h | h
          · subst d
            exact hzero hA hf _
          · rw [hpos h hA hX (l ≫ b), zero_comp]
        obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ (Triangle.mk l r t) hT (b ≫ q') (by
          change l ≫ b ≫ q' = 0
          simpa only [Category.assoc] using hz)
        change a ≫ b ≫ q' ≫ q'' = 0
        have hc' : b ≫ q' = r ≫ c := hc
        rw [← Category.assoc b, hc']
        rw [Category.assoc r c, ← Category.assoc a r]
        exact ih (List.pairwise_cons.mp hsort).2 hg hB (a ≫ r) c

private lemma q20 {L : ℤ → ObjectProperty C} {ds : List ℤ} {X Y : C}
    (e : X ≅ Y) (hX : q4 L ds X) : q4 L ds Y := by
  cases ds with
  | nil => exact (show IsZero X from hX).of_iso e.symm
  | cons d ds => exact ((L d).extensionProduct (q4 L ds)).prop_of_iso e hX

private lemma q21 [IsTriangulated C] (L : ℤ → ObjectProperty C)
    (ds es : List ℤ) :
    (q4 L ds).extensionProduct (q4 L es) ≤ q4 L (ds ++ es) := by
  induction ds with
  | nil =>
    intro X hX
    obtain ⟨A, B, f, g, h, hT, hA, hB⟩ := hX
    letI : IsIso g := (Triangle.isZero₁_iff_isIso₂ (Triangle.mk f g h) hT).mp hA
    exact q20 (asIso g).symm hB
  | cons d ds ih =>
    change ((L d).extensionProduct (q4 L ds)).extensionProduct (q4 L es) ≤
      (L d).extensionProduct (q4 L (ds ++ es))
    rw [extensionProduct_assoc]
    exact monotone_extensionProduct_right _ ih

private lemma q22 {L : ℤ → ObjectProperty C} {d : ℤ} {X : C}
    (hX : L d X) : q4 L [d] X := by
  let Q : ObjectProperty C := fun Z => IsZero Z
  letI : Q.ContainsZero := ⟨⟨0, isZero_zero C, isZero_zero C⟩⟩
  exact le_extensionProduct_left (P := L d) (Q := Q) X hX

private lemma q23 {S : ι → C} {d : ℤ} {X : C} (a : ℤ) (hX : q10 S d X) :
    q10 S (d + a) (X⟦a⟧) := by
  obtain ⟨r, s, ⟨e⟩⟩ := hX
  refine ⟨r, s, ⟨(shiftFunctor C a).mapIso e ≪≫ (shiftFunctor C a).mapBiproduct _ ≪≫ ?_⟩⟩
  exact biproduct.mapIso fun j => ((shiftFunctorAdd' C d a (d+a) rfl).app (S (s j))).symm

private lemma q24 {S : ι → C} {ds : List ℤ} {X : C} (a : ℤ)
    (hX : q4 (q10 S) ds X) : q4 (q10 S) (ds.map (· + a)) (X⟦a⟧) := by
  induction ds generalizing X with
  | nil => exact Functor.map_isZero _ (show IsZero X from hX)
  | cons d ds ih =>
    obtain ⟨A, B, f, g, h, hT, hA, hB⟩ := hX
    let T := (shiftFunctor (Triangle C) a).obj (Triangle.mk f g h)
    exact ⟨A⟦a⟧, B⟦a⟧, T.mor₁, T.mor₂, T.mor₃,
      Triangle.shift_distinguished _ hT a, q23 a hA, ih hB⟩

private lemma q25 {S : ι → C} {d : ℤ} {J : Type} [Finite J]
    (X : J → C) (hX : ∀ j, q10 S d (X j)) : q10 S d (∏ᶜ X) := by
  classical
  choose r s e using hX
  obtain ⟨t, ⟨eF⟩⟩ := Finite.exists_equiv_fin ((j : J) × Fin (r j))
  let f : ((j : J) × Fin (r j)) → C := fun p => (S (s p.1 p.2))⟦d⟧
  refine ⟨t, fun j => s (eF.symm j).1 (eF.symm j).2,
    ⟨(biproduct.isoProduct X).symm ≪≫ biproduct.mapIso (fun j => (e j).some) ≪≫ ?_⟩⟩
  exact biproductBiproductIso (fun j => Fin (r j)) (fun j k => (S (s j k))⟦d⟧) ≪≫
    (biproduct.reindex eF.symm f).symm

private lemma q26 {S : ι → C} {ds : List ℤ} {J : Type} [Finite J]
    (X : J → C) (hX : ∀ j, q4 (q10 S) ds (X j)) : q4 (q10 S) ds (∏ᶜ X) := by
  classical
  induction ds generalizing X with
  | nil =>
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Pi.hom_ext
    intro j
    exact (show IsZero (X j) from hX j).eq_of_tgt _ _
  | cons d ds ih =>
    choose A B f g h hT hA hB using hX
    let T := productTriangle (fun j => Triangle.mk (f j) (g j) (h j))
    exact ⟨∏ᶜ A, ∏ᶜ B, T.mor₁, T.mor₂, T.mor₃,
      productTriangle_distinguished _ hT, q25 A hA, ih B hB⟩

private def q27 (S : ι → C) : ObjectProperty C :=
  fun X => ∃ ds, q4 (q10 S) ds X

private lemma q28 [IsTriangulated C] (S : ι → C) :
    (q27 S).retractClosure.IsTriangulated := by
  let P := q27 S
  refine { toContainsZero := ⟨⟨0, isZero_zero C, P.le_retractClosure _ ⟨[], isZero_zero C⟩⟩⟩
           toIsStableUnderShift := ⟨fun a => ⟨?_⟩⟩
           toIsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' ?_ }
  · intro X hX
    obtain ⟨Y, ⟨ds, hY⟩, ⟨r⟩⟩ := (P.prop_retractClosure_iff X).mp hX
    exact (P.prop_retractClosure_iff (X⟦a⟧)).mpr
      ⟨Y⟦a⟧, ⟨_, q24 a hY⟩, ⟨r.map (shiftFunctor C a)⟩⟩
  · intro T hT hA hB
    have ht : P.retractClosure.extensionProduct P.retractClosure T.obj₂ :=
      ⟨_, _, T.mor₁, T.mor₂, T.mor₃, hT, hA, hB⟩
    obtain ⟨W, hW, hr⟩ := ((P.extensionProduct P).prop_retractClosure_iff _).mp
      (extensionProduct_retractClosure_retractClosure_le P P _ ht)
    refine (P.prop_retractClosure_iff _).mpr ⟨W, ?_, hr⟩
    obtain ⟨A, B, a, b, c, hT', ⟨ds, hA'⟩, ⟨es, hB'⟩⟩ := hW
    exact ⟨ds ++ es, q21 (q10 S) ds es _ ⟨A, B, a, b, c, hT', hA', hB'⟩⟩

private def q29 (S : ι → C) : ObjectProperty C := fun X =>
  (∀ i (d : ℤ), 0 < d → ∀ f : (S i)⟦d⟧ ⟶ X, f = 0) ∧
  (∀ i (d : ℤ), d < 0 → ∀ f : X ⟶ (S i)⟦d⟧, f = 0)

private lemma q30 (S : ι → C)
    (hneg : ∀ i j (d : ℤ), d < 0 → ∀ f : S i ⟶ (S j)⟦d⟧, f = 0) (i : ι) :
    q29 S (S i) := by
  refine ⟨?_, fun j d hd => hneg i j d hd⟩
  intro j d hd f
  let e := (shiftFunctorZero C ℤ).app (S i)
  apply (cancel_mono e.inv).mp
  rw [zero_comp]
  exact q9 (hneg j i (0-d) (by omega)) (f ≫ e.inv)

private lemma q31 {S : ι → C} (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : q29 S T.obj₁) (h₃ : q29 S T.obj₃) : q29 S T.obj₂ :=
  ⟨fun i d hd => q1 T hT (h₁.1 i d hd) (h₃.1 i d hd),
   fun i d hd => q2 T hT (h₁.2 i d hd) (h₃.2 i d hd)⟩

private lemma q32 {S : ι → C} {d : ℤ} {U V : C}
    (hd : 0 < d) (hU : q10 S d U) (hV : q29 S V) (f : U ⟶ V) :
    f = 0 := by
  obtain ⟨r, s, ⟨e⟩⟩ := hU
  apply (cancel_epi e.inv).mp
  rw [comp_zero]
  apply biproduct.hom_ext'
  intro j
  rw [comp_zero]
  exact hV.1 (s j) d hd _

private lemma q33 {S : ι → C} {d : ℤ} {U V : C}
    (hd : d < 0) (hU : q10 S d U) (hV : q29 S V) (f : V ⟶ U) :
    f = 0 := by
  obtain ⟨r, s, ⟨e⟩⟩ := hU
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  apply biproduct.hom_ext
  intro j
  rw [zero_comp]
  exact hV.2 (s j) d hd _

private lemma q34 {S : ι → C} {U V W : C}
    (hU : q10 S 0 U) {q : V ⟶ W} (hq : q0 S q) (g : U ⟶ V) :
    g ≫ q = 0 := by
  obtain ⟨r, s, ⟨e⟩⟩ := hU
  apply (cancel_epi e.inv).mp
  rw [comp_zero]
  apply biproduct.hom_ext'
  intro j
  rw [comp_zero]
  let z := (shiftFunctorZero C ℤ).app (S (s j))
  apply (cancel_epi z.inv).mp
  rw [comp_zero]
  simpa only [Category.assoc] using hq (s j)
    (z.inv ≫ biproduct.ι (fun j => (S (s j))⟦(0 : ℤ)⟧) j ≫ e.inv ≫ g)

private lemma q35 {S : ι → C} {P : ObjectProperty C} (hP : P ≤ q29 S)
    (ds : List ℤ) (hsort : ds.Pairwise (· ≥ ·)) {X Y : C}
    (hX : (q4 (q10 S) ds).retractClosure X)
    {q : X ⟶ Y} (hq : GhostChain S P ds.length q) : q = 0 := by
  obtain ⟨U, hU, ⟨r⟩⟩ := ((q4 (q10 S) ds).prop_retractClosure_iff X).mp hX
  have hz := q19
    (fun hd hu hv => q32 hd hu (hP _ hv))
    (fun hd hu hv => q33 hd hu (hP _ hv))
    (fun {_ _ _} hu {_} hq' => q34 hu hq') hsort hq hU hq.src r.i r.r
  simpa only [← Category.assoc, r.retract, Category.id_comp] using hz

private lemma q36 [IsTriangulated C] {k : Type*} [Field k]
    [Linear k C] (S : ι → C) (i : ι) (P : ObjectProperty C)
    (hP : ∀ T : Triangle C, T ∈ distTriang C → P T.obj₁ → P T.obj₃ → P T.obj₂)
    (hPzero : P ≤ q29 S) (hSi : P (S i))
    (horth : ∀ j, j ≠ i → ∀ f : S j ⟶ S i, f = 0)
    (hscalar : ∀ f : S i ⟶ S i, ∃ t : k, f = t • 𝟙 (S i))
    (h₂ : ∀ f : (S i)⟦(-1 : ℤ)⟧ ⟶ (S i)⟦(1 : ℤ)⟧, f = 0)
    (swap : ∀ a b, a < b →
      (q10 S a).extensionProduct (q10 S b) ≤ (q10 S b).extensionProduct (q10 S a))
    (huniform : ∃ m : ℕ, ∀ X, P X → ∃ ds : List ℤ, ds.length = m ∧
      (q4 (q10 S) ds).retractClosure X) :
    Subsingleton (S i ⟶ (S i)⟦(1 : ℤ)⟧) := by
  refine ⟨fun f g => ?_⟩
  by_contra hne
  obtain ⟨m, hm⟩ := huniform
  have hn : f - g ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨X, _, q, _, _, _, hq, hnq, _⟩ := q3 S i P hP hSi horth
    hscalar ((hPzero _ hSi).1 i 1 (by decide)) h₂ (f-g) hn m
  obtain ⟨ds, hlen, hX⟩ := hm X hq.src
  obtain ⟨es, he, hsorted, hle⟩ := q7 swap ds
  have hX' : (q4 (q10 S) es).retractClosure X := by
    obtain ⟨U, hU, hr⟩ := ((q4 (q10 S) ds).prop_retractClosure_iff X).mp hX
    exact ((q4 (q10 S) es).prop_retractClosure_iff X).mpr ⟨U, hle _ hU, hr⟩
  exact hnq (q35 hPzero es hsorted hX' (by rwa [he, hlen]))

private def q37 (R : C) : ObjectProperty C :=
  fun X => ∃ p : ℕ, Nonempty (Retract X (∏ᶜ fun _ : Fin p => R))

private def q38 (R : C) : ObjectProperty C :=
  fun X => ∃ a : ℤ, (q37 (R⟦a⟧)).extensionProduct
    (q37 (R⟦a+1⟧)) X

private lemma q39 {S : ι → C} {ds : List ℤ} {R X : C}
    (hR : (q4 (q10 S) ds).retractClosure R) (hX : q37 R X) :
    (q4 (q10 S) ds).retractClosure X := by
  obtain ⟨U, hU, ⟨r⟩⟩ := ((q4 (q10 S) ds).prop_retractClosure_iff R).mp hR
  obtain ⟨p, ⟨q⟩⟩ := hX
  let r' : Retract (∏ᶜ fun _ : Fin p => R) (∏ᶜ fun _ : Fin p => U) :=
    ⟨Pi.lift (fun j => Pi.π (fun _ : Fin p => R) j ≫ r.i),
      Pi.lift (fun j => Pi.π (fun _ : Fin p => U) j ≫ r.r), by
        apply Pi.hom_ext
        intro j
        simp only [Category.assoc, Pi.lift_π, Category.id_comp]
        rw [← Category.assoc, Pi.lift_π, Category.assoc, r.retract, Category.comp_id]⟩
  exact ((q4 (q10 S) ds).prop_retractClosure_iff X).mpr
    ⟨_, q26 _ (fun _ => hU), ⟨q.trans r'⟩⟩

private lemma q40 [IsTriangulated C] {S : ι → C}
    {R : C} {P : ObjectProperty C} (hR : (q27 S).retractClosure R)
    (hP : P ≤ q38 R) :
    ∃ m : ℕ, ∀ X, P X → ∃ ds : List ℤ, ds.length = m ∧
      (q4 (q10 S) ds).retractClosure X := by
  obtain ⟨U, ⟨ds, hU⟩, ⟨r⟩⟩ := ((q27 S).prop_retractClosure_iff R).mp hR
  have hshift (a : ℤ) : (q4 (q10 S) (ds.map (· + a))).retractClosure (R⟦a⟧) :=
    ((q4 (q10 S) (ds.map (· + a))).prop_retractClosure_iff _).mpr
      ⟨_, q24 a hU, ⟨r.map (shiftFunctor C a)⟩⟩
  refine ⟨ds.length + ds.length, fun X hX => ?_⟩
  obtain ⟨a, A, B, f, g, h, hT, hA, hB⟩ := hP X hX
  let p := ds.map (· + a)
  let q := ds.map (· + (a+1))
  let W := q4 (q10 S) (p ++ q)
  refine ⟨p ++ q, by simp [p, q], ?_⟩
  have he : ((q4 (q10 S) p).extensionProduct (q4 (q10 S) q)).retractClosure X :=
    extensionProduct_retractClosure_retractClosure_le _ _ _
      ⟨A, B, f, g, h, hT, q39 (hshift a) hA,
        q39 (hshift (a+1)) hB⟩
  obtain ⟨Y, hY, hr⟩ := (prop_retractClosure_iff _ _).mp he
  exact (W.prop_retractClosure_iff X).mpr ⟨Y, q21 (q10 S) p q _ hY, hr⟩

private lemma q41 (S : ι → C) (i : ι) :
    q27 S (S i) := by
  refine ⟨[0], q22 ⟨1, fun _ => i, ⟨?_⟩⟩⟩
  exact ((shiftFunctorZero C ℤ).app (S i)).symm ≪≫
    (biproductUniqueIso (fun _ : Fin 1 => (S i)⟦(0 : ℤ)⟧)).symm

end Filtration

section Hereditary

open S_mo_292655
open Abelian

universe u v

private abbrev q42 (Λ : Type v) [Ring Λ] := ModuleCat.{max u v} Λᵐᵒᵖ

private noncomputable abbrev q43 {Λ : Type v} [Ring Λ] (M : q42.{u,v} Λ)
    (d : ℤ) : ModuleDerivedCategory.{u,v} Λ :=
  (DerivedCategory.singleFunctor (q42.{u,v} Λ) d).obj M

private lemma q44 {Λ : Type v} [Ring Λ]
    (hΛ : IsHereditary.{u,v} Λ) (M N : q42.{u,v} Λ) {a b : ℤ} (hab : b + 2 ≤ a)
    (f : q43 M a ⟶ q43 N b) : f = 0 := by
  let F := shiftFunctor (ModuleDerivedCategory.{u,v} Λ) a
  let j : ℕ := (a-b).toNat
  have hj : (j : ℤ) = a-b := Int.toNat_of_nonneg (by omega)
  let eM : F.obj (q43 M a) ≅ q43 M 0 :=
    ((DerivedCategory.singleFunctors (q42.{u,v} Λ)).shiftIso a 0 a (add_zero a)).app M
  let eN : F.obj (q43 N b) ≅ (q43 N 0)⟦(j : ℤ)⟧ :=
    ((DerivedCategory.singleFunctors (q42.{u,v} Λ)).shiftIso a (b-a) b (by omega)).app N ≪≫
    (((DerivedCategory.singleFunctors (q42.{u,v} Λ)).shiftIso (j : ℤ) (b-a) 0
      (by omega)).app N).symm
  let E : Ext M N j ≃+ (q43 M 0 ⟶ (q43 N 0)⟦(j : ℤ)⟧) := Ext.homAddEquiv
  letI : HasProjectiveDimensionLT M 2 := (projectiveDimension_le_iff M 1).mp (hΛ M)
  have hj' : 2 ≤ j := by omega
  have h : E.symm (eM.inv ≫ F.map f ≫ eN.hom) = 0 :=
    Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 hj'
  have hvan : eM.inv ≫ F.map f ≫ eN.hom = 0 := by
    simpa only [AddEquiv.apply_symm_apply, map_zero] using congrArg E h
  apply F.map_injective
  rw [F.map_zero, ← cancel_mono eN.hom, ← cancel_epi eM.inv]
  simpa only [comp_zero, zero_comp] using hvan

private lemma q45 {Λ : Type v} [Ring Λ]
    (X : ModuleDerivedCategory.{u,v} Λ) (l b : ℤ) (hlb : l ≤ b + 1)
    (hGE : DerivedCategory.TStructure.t.IsGE X l)
    (hLE : DerivedCategory.TStructure.t.IsLE X (b+1)) :
    let t : TStructure (ModuleDerivedCategory.{u,v} Λ) := DerivedCategory.TStructure.t
    let T := (t.triangleLEGT b).obj X
    t.IsGE T.obj₁ l ∧ t.IsLE T.obj₁ b ∧ t.IsGE T.obj₃ (b+1) ∧ t.IsLE T.obj₃ (b+1) := by
  let t : TStructure (ModuleDerivedCategory.{u,v} Λ) := DerivedCategory.TStructure.t
  let T := (t.triangleLEGT b).obj X
  have hT : T ∈ distTriang _ := t.triangleLEGT_distinguished b X
  have hA : t.IsLE T.obj₁ b := by
    change t.IsLE ((t.truncLE b).obj X) b
    infer_instance
  have hB : t.IsGE T.obj₃ (b+1) := by
    change t.IsGE ((t.truncGT b).obj X) (b+1)
    infer_instance
  letI := hA
  letI := hB
  have h₁ : t.IsGE (T.obj₃⟦(-1 : ℤ)⟧) (b+2) :=
    t.isGE_shift T.obj₃ (b+1) (-1) (b+2) (by omega)
  letI := h₁
  have h₁' : t.IsGE T.invRotate.obj₁ l :=
    t.isGE_of_ge (T.obj₃⟦(-1 : ℤ)⟧) l (b+2) (by omega)
  have h₃ : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (b-1) :=
    t.isLE_shift T.obj₁ b 1 (b-1) (by omega)
  letI := h₃
  have h₃' : t.IsLE T.rotate.obj₃ (b+1) :=
    t.isLE_of_le (T.obj₁⟦(1 : ℤ)⟧) (b-1) (b+1) (by omega)
  exact ⟨t.isGE₂ T.invRotate (inv_rot_of_distTriang _ hT) l h₁' hGE,
    hA, hB, t.isLE₂ T.rotate (rot_of_distTriang _ hT) (b+1) hLE h₃'⟩

private lemma q46 {Λ : Type v} [Ring Λ]
    (hΛ : IsHereditary.{u,v} Λ) (M : q42.{u,v} Λ) (a l : ℤ)
    (m : ℕ) (X : ModuleDerivedCategory.{u,v} Λ) (ha : l + m + 1 ≤ a)
    (hGE : DerivedCategory.TStructure.t.IsGE X l)
    (hLE : DerivedCategory.TStructure.t.IsLE X (l+m))
    (f : q43 M a ⟶ X⟦(1 : ℤ)⟧) : f = 0 := by
  let F := shiftFunctor (ModuleDerivedCategory.{u,v} Λ) (1 : ℤ)
  have pure (Y : ModuleDerivedCategory.{u,v} Λ) (d : ℤ)
      (hd : d+1 ≤ a) (h₁ : DerivedCategory.TStructure.t.IsGE Y d)
      (h₂ : DerivedCategory.TStructure.t.IsLE Y d)
      (g : q43 M a ⟶ Y⟦(1 : ℤ)⟧) : g = 0 := by
    letI := h₁
    letI := h₂
    obtain ⟨N, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y d
    let e' : F.obj Y ≅ q43 N (d-1) := F.mapIso e ≪≫
      ((DerivedCategory.singleFunctors (q42.{u,v} Λ)).shiftIso 1 (d-1) d
        (by omega)).app N
    have hz := q44 hΛ M N (a := a) (b := d-1) (by omega) (g ≫ e'.hom)
    exact (cancel_mono e'.hom).mp (by simpa only [zero_comp] using hz)
  induction m generalizing X with
  | zero => exact pure X l (by omega) hGE (by simpa using hLE) f
  | succ m ih =>
    let t : TStructure (ModuleDerivedCategory.{u,v} Λ) := DerivedCategory.TStructure.t
    let b : ℤ := l+m
    let T := (t.triangleLEGT b).obj X
    have hb : l + (m+1 : ℕ) = b+1 := by dsimp [b]; omega
    obtain ⟨hA₁, hA₂, hB₁, hB₂⟩ :=
      q45 X l b (by dsimp [b]; omega) hGE (hb ▸ hLE)
    exact q1 ((shiftFunctor (Triangle _) (1 : ℤ)).obj T)
      (Triangle.shift_distinguished _ (t.triangleLEGT_distinguished b X) 1)
      (ih T.obj₁ (by omega) hA₁ hA₂) (pure T.obj₃ (b+1) (by dsimp [b]; omega) hB₁ hB₂) f

private lemma q47 {k : Type*} [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] (X : C) (h : Module.finrank k (X ⟶ X) = 1) :
    𝟙 X ≠ 0 ∧ ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := by
  have hn : 𝟙 X ≠ 0 := by
    intro hid
    have hz (f : X ⟶ X) : f = 0 := by
      rw [← Category.id_comp f, hid, zero_comp]
    letI : Subsingleton (X ⟶ X) := ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k) (M := X ⟶ X)).symm.trans h)
  refine ⟨hn, fun f => ?_⟩
  have hs := (finrank_eq_one_iff_of_nonzero (𝟙 X) hn).mp h
  have hf : f ∈ Submodule.span k {𝟙 X} := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
  exact ⟨c, hc.symm⟩

private lemma q48 {k : Type*} [Field k] {C : Type*} [Category C]
    [HasZeroObject C] [Preadditive C] [Linear k C] [HasBinaryBiproducts C]
    {X A B : C} (e : X ≅ A ⊞ B) (h : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    IsZero A ∨ IsZero B := by
  let p : X ⟶ A := e.hom ≫ biprod.fst
  let i : A ⟶ X := biprod.inl ≫ e.inv
  let q : X ⟶ B := e.hom ≫ biprod.snd
  have hip : i ≫ p = 𝟙 A := by simp [i, p]
  have hiq : i ≫ q = 0 := by simp [i, q]
  obtain ⟨c, hc⟩ := h (p ≫ i)
  by_cases hcz : c = 0
  · have hz : p ≫ i = 0 := by simp [hc, hcz]
    have hi : i = 0 := by rw [← Category.id_comp i, ← hip, Category.assoc, hz, comp_zero]
    exact Or.inl ((IsZero.iff_id_eq_zero A).mpr (by rw [← hip, hi, zero_comp]))
  · have hq : q = 0 := by
      have hz : (p ≫ i) ≫ q = 0 := by rw [Category.assoc, hiq, comp_zero]
      rw [hc, Linear.smul_comp, Category.id_comp] at hz
      exact (smul_eq_zero.mp hz).resolve_left hcz
    exact Or.inr ((IsZero.iff_id_eq_zero B).mpr (by
      have hz : (biprod.inr ≫ e.inv) ≫ q = 𝟙 B := by simp [q]
      rw [← hz, hq, comp_zero]))

private lemma q49 {k : Type u} [Field k] {Λ : Type v} [Ring Λ]
    [Algebra k Λ] (hΛ : IsHereditary.{u,v} Λ) (X : ModuleDerivedCategory.{u,v} Λ)
    (hX : DerivedCategory.TStructure.t.bounded X)
    (hfin : Module.finrank k (X ⟶ X) = 1) :
    ∃ (d : ℤ) (M : q42.{u,v} Λ), Nonempty (X ≅ q43 M d) := by
  let t : TStructure (ModuleDerivedCategory.{u,v} Λ) := DerivedCategory.TStructure.t
  obtain ⟨⟨l, hl⟩, ⟨b, hb⟩⟩ :
      (∃ l, t.IsGE X l) ∧ (∃ b, t.IsLE X b) := hX
  have hlb : l ≤ b := by
    by_contra! h
    letI := hl
    letI := hb
    exact (q47 X hfin).1 ((t.isZero X b l h).eq_of_src _ _)
  let m := (b-l).toNat
  have hm : b = l + m := by dsimp [m]; omega
  clear_value m
  rw [hm] at hb
  clear hm hlb b
  induction m generalizing X with
  | zero =>
    letI := hl
    haveI : t.IsLE X l := by simpa using hb
    obtain ⟨M, hM⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X l
    exact ⟨l, M, hM⟩
  | succ m ih =>
    let b : ℤ := l+m
    let T := (t.triangleLEGT b).obj X
    have hT : T ∈ distTriang _ := t.triangleLEGT_distinguished b X
    have hb' : l + (m+1 : ℕ) = b+1 := by dsimp [b]; omega
    obtain ⟨hA₁, hA₂, hB₁, hB₂⟩ := q45 X l b (by dsimp [b]; omega) hl (hb' ▸ hb)
    letI := hB₁
    letI := hB₂
    obtain ⟨M, ⟨eB⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ (b+1)
    have hz : T.mor₃ = 0 := by
      have h := q46 hΛ M (b+1) l m T.obj₁ (by rfl)
        hA₁ hA₂ (eB.inv ≫ T.mor₃)
      exact (cancel_epi eB.inv).mp (by simpa only [comp_zero] using h)
    obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang T hT hz
    rcases q48 e (q47 X hfin).2 with hA | hB
    · letI : IsIso T.mor₂ := (Triangle.isZero₁_iff_isIso₂ T hT).mp hA
      let e' : T.obj₂ ≅ T.obj₃ := asIso T.mor₂
      exact ⟨b+1, M, ⟨e' ≪≫ eB⟩⟩
    · letI : IsIso T.mor₁ := (Triangle.isZero₃_iff_isIso₁ T hT).mp hB
      have he := ((Linear.homCongr k (asIso T.mor₁) (asIso T.mor₁))).finrank_eq
      obtain ⟨d, N, ⟨eA⟩⟩ := ih T.obj₁ (he.trans hfin) hA₁ hA₂
      exact ⟨d, N, ⟨(asIso T.mor₁).symm ≪≫ eA⟩⟩

private lemma q50 {Λ : Type v} [Ring Λ]
    (hΛ : IsHereditary.{u,v} Λ) {X : ModuleDerivedCategory.{u,v} Λ}
    {d : ℤ} {M : q42.{u,v} Λ} (e : X ≅ q43 M d)
    (f : X⟦(-1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧) : f = 0 := by
  let C := ModuleDerivedCategory.{u,v} Λ
  let U := DerivedCategory.singleFunctors (q42.{u,v} Λ)
  let eMinus : X⟦(-1 : ℤ)⟧ ≅ q43 M (d+1) :=
    (shiftFunctor C (-1 : ℤ)).mapIso e ≪≫ (U.shiftIso (-1) (d+1) d (by omega)).app M
  let ePlus : X⟦(1 : ℤ)⟧ ≅ q43 M (d-1) :=
    (shiftFunctor C (1 : ℤ)).mapIso e ≪≫ (U.shiftIso 1 (d-1) d (by omega)).app M
  rw [← cancel_mono ePlus.hom, ← cancel_epi eMinus.inv, zero_comp, comp_zero]
  exact q44 hΛ M M (a := d+1) (b := d-1) (by omega) _

private lemma q51 {R : Type*} [Ring R] [IsNoetherianRing R]
    (T : ShortComplex (ModuleCat R)) (hT : T.Exact)
    [Module.Finite R T.X₁] [Module.Finite R T.X₃] : Module.Finite R T.X₂ := by
  have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker T).mp hT
  letI : Module.Finite R T.g.hom.ker := he ▸ Module.Finite.range T.f.hom
  letI : Module.Finite R T.g.hom.range := inferInstance
  letI : Module.Finite R (T.X₂ ⧸ T.g.hom.ker) :=
    Module.Finite.equiv T.g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient T.g.hom.ker

private lemma q52 {Λ : Type v} [Ring Λ] (M : q42.{u,v} Λ)
    [Module.Finite Λᵐᵒᵖ M] (d : ℤ) : BoundedFiniteCohomology Λ (q43 M d) := by
  have hGE : DerivedCategory.TStructure.t.IsGE (q43 M d) d := inferInstance
  have hLE : DerivedCategory.TStructure.t.IsLE (q43 M d) d := inferInstance
  refine ⟨⟨⟨d, hGE⟩, ⟨d, hLE⟩⟩, fun j => ?_⟩
  rcases lt_trichotomy j d with hj | hj | hj
  · have hz := (DerivedCategory.isGE_iff (q43 M d) d).mp hGE j hj
    letI : Subsingleton ((DerivedCategory.homologyFunctor (q42.{u,v} Λ) j).obj (q43 M d)) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    infer_instance
  · subst j
    let e : (DerivedCategory.homologyFunctor (q42.{u,v} Λ) d).obj (q43 M d) ≅ M :=
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (q42.{u,v} Λ) d).app M
    exact Module.Finite.equiv e.symm.toLinearEquiv
  · have hz := (DerivedCategory.isLE_iff (q43 M d) d).mp hLE j hj
    letI : Subsingleton ((DerivedCategory.homologyFunctor (q42.{u,v} Λ) j).obj (q43 M d)) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    infer_instance

private abbrev q53 (Λ : Type v) [Ring Λ] : q42.{u,v} Λ :=
  ModuleCat.of Λᵐᵒᵖ (ULift.{u} Λᵐᵒᵖ)

private abbrev q54 (Λ : Type v) [Ring Λ] (p : ℕ) : q42.{u,v} Λ :=
  ModuleCat.of Λᵐᵒᵖ (Fin p → ULift.{u} Λᵐᵒᵖ)

private lemma q55 {Λ : Type v} [Ring Λ] (p : ℕ) :
    Projective (q54.{u,v} Λ p) :=
  ModuleCat.projective_of_free ((Pi.basisFun Λᵐᵒᵖ (Fin p)).map
    (LinearEquiv.piCongrRight fun _ : Fin p => ULift.moduleEquiv.symm))

private lemma q56 {Λ : Type v} [Ring Λ] (M : q42.{u,v} Λ)
    [Module.Finite Λᵐᵒᵖ M] :
    ∃ (p : ℕ) (f : q54.{u,v} Λ p ⟶ M), Epi f := by
  obtain ⟨p, s, hs⟩ := Module.Finite.exists_fin (R := Λᵐᵒᵖ) (M := M)
  let E : (Fin p → ULift.{u} Λᵐᵒᵖ) ≃ₗ[Λᵐᵒᵖ] (Fin p →₀ Λᵐᵒᵖ) :=
    (LinearEquiv.piCongrRight fun _ : Fin p => ULift.moduleEquiv).trans
      (Finsupp.linearEquivFunOnFinite Λᵐᵒᵖ Λᵐᵒᵖ (Fin p)).symm
  let f := Finsupp.linearCombination Λᵐᵒᵖ s
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hs]
  exact ⟨p, ModuleCat.ofHom (f.comp E.toLinearMap),
    (ModuleCat.epi_iff_surjective _).mpr (hf.comp E.surjective)⟩

private lemma q57 {Λ : Type v} [Ring Λ] {M : q42.{u,v} Λ}
    {p : ℕ} (r : Retract M (q54.{u,v} Λ p)) (a : ℤ) :
    q37 (q43 (q53.{u,v} Λ) 0⟦a⟧) (q43 M 0⟦a⟧) := by
  let F := DerivedCategory.singleFunctor (q42.{u,v} Λ) 0 ⋙
    shiftFunctor (ModuleDerivedCategory.{u,v} Λ) a
  let X : Fin p → q42.{u,v} Λ := fun _ => q53.{u,v} Λ
  let e : F.obj (q54.{u,v} Λ p) ≅ ∏ᶜ fun j => F.obj (X j) :=
    F.mapIso (ModuleCat.piIsoPi X).symm ≪≫ PreservesProduct.iso F X
  exact ⟨p, ⟨(r.map F).trans ⟨e.hom, e.inv, e.hom_inv_id⟩⟩⟩

private lemma q58 {Λ : Type v} [Ring Λ]
    {R X Y : ModuleDerivedCategory.{u,v} Λ} (e : X ≅ Y)
    (h : q37 R X) : q37 R Y := by
  obtain ⟨p, ⟨r⟩⟩ := h
  exact ⟨p, ⟨(show Retract Y X from ⟨e.inv, e.hom, e.inv_hom_id⟩).trans r⟩⟩

private lemma q59 {Λ : Type v} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (hΛ : IsHereditary.{u,v} Λ) (M : q42.{u,v} Λ)
    [Module.Finite Λᵐᵒᵖ M] (d : ℤ) {X : ModuleDerivedCategory.{u,v} Λ}
    (e : X ≅ q43 M d) :
    q38 (q43 (q53.{u,v} Λ) 0) X := by
  obtain ⟨p, f, hf⟩ := q56 M
  let Q := q54.{u,v} Λ p
  let K := kernel f
  let E := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hE : E.ShortExact :=
    { exact := ShortComplex.exact_kernel f
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := hf }
  letI : Module.Finite Λᵐᵒᵖ Q := inferInstanceAs (Module.Finite Λᵐᵒᵖ (Fin p → ULift.{u} Λᵐᵒᵖ))
  letI : Module.Finite Λᵐᵒᵖ K :=
    Module.Finite.of_injective (kernel.ι f).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hQ : HasProjectiveDimensionLT Q 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (q55 p)
  letI : Projective K := projective_iff_hasProjectiveDimensionLT_one.mpr
    (hE.hasProjectiveDimensionLT_X₁ 1 hQ ((projectiveDimension_le_iff M 1).mp (hΛ M)))
  obtain ⟨p', f', hf'⟩ := q56 K
  let rK : Retract K (q54.{u,v} Λ p') :=
    ⟨Projective.factorThru (𝟙 K) f', f', Projective.factorThru_comp _ _⟩
  let C := ModuleDerivedCategory.{u,v} Λ
  let R := q43 (q53.{u,v} Λ) 0
  let a : ℤ := -d
  let T := hE.singleTriangle.rotate
  let V := (shiftFunctor (Triangle C) a).obj T
  have hT : T ∈ distTriang C := rot_of_distTriang _ hE.singleTriangle_distinguished
  have hV : V ∈ distTriang C := Triangle.shift_distinguished T hT a
  have hA : q37 (R⟦a⟧) V.obj₁ :=
    q57 (p := p) ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩ a
  have hB : q37 (R⟦a+1⟧) V.obj₃ := by
    have eK : V.obj₃ ≅ (q43 K 0)⟦a+1⟧ :=
      ((shiftFunctorAdd' C 1 a (a+1) (by omega)).app (q43 K 0)).symm
    exact q58 eK.symm (q57 rK (a+1))
  let W := (q37 (R⟦a⟧)).extensionProduct (q37 (R⟦a+1⟧))
  have hW : W V.obj₂ := ⟨_, _, V.mor₁, V.mor₂, V.mor₃, hV, hA, hB⟩
  let e' : V.obj₂ ≅ q43 M d :=
    ((DerivedCategory.singleFunctors (q42.{u,v} Λ)).shiftIso a d 0 (by dsimp [a]; omega)).app M
  exact ⟨a, W.prop_of_iso (e' ≪≫ e.symm) hW⟩

private def q60 {Λ : Type v} [Ring Λ] (d : ℤ) :
    ObjectProperty (ModuleDerivedCategory.{u,v} Λ) := fun X =>
  DerivedCategory.TStructure.t.IsGE X d ∧ DerivedCategory.TStructure.t.IsLE X d ∧
    Module.Finite Λᵐᵒᵖ ((DerivedCategory.homologyFunctor (q42.{u,v} Λ) d).obj X)

private lemma q61 {Λ : Type v} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (d : ℤ) (T : Triangle (ModuleDerivedCategory.{u,v} Λ)) (hT : T ∈ distTriang _)
    (h₁ : q60 d T.obj₁) (h₃ : q60 d T.obj₃) :
    q60 d T.obj₂ := by
  let t : TStructure (ModuleDerivedCategory.{u,v} Λ) := DerivedCategory.TStructure.t
  refine ⟨t.isGE₂ T hT d h₁.1 h₃.1, t.isLE₂ T hT d h₁.2.1 h₃.2.1, ?_⟩
  let F := DerivedCategory.homologyFunctor (q42.{u,v} Λ) d
  let E := (shortComplexOfDistTriangle T hT).map F
  letI : Module.Finite Λᵐᵒᵖ E.X₁ := h₁.2.2
  letI : Module.Finite Λᵐᵒᵖ E.X₃ := h₃.2.2
  exact q51 E (F.map_distinguished_exact T hT)

private lemma q62 {Λ : Type v} [Ring Λ]
    {M : q42.{u,v} Λ} {X : ModuleDerivedCategory.{u,v} Λ} {d : ℤ}
    (e : X ≅ q43 M d) (hX : BoundedFiniteCohomology Λ X) : q60 d X := by
  let t : TStructure (ModuleDerivedCategory.{u,v} Λ) := DerivedCategory.TStructure.t
  exact ⟨t.isGE_of_iso e.symm d, t.isLE_of_iso e.symm d, hX.2 d⟩

private lemma q63 {Λ : Type v} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (hΛ : IsHereditary.{u,v} Λ) (d : ℤ) :
    q60 (Λ := Λ) d ≤ q38 (q43 (q53.{u,v} Λ) 0) := by
  intro X hX
  letI := hX.1
  letI := hX.2.1
  obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X d
  let F := DerivedCategory.homologyFunctor (q42.{u,v} Λ) d
  let e' : F.obj X ≅ M :=
    F.mapIso e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso (q42.{u,v} Λ) d).app M
  letI : Module.Finite Λᵐᵒᵖ (F.obj X) := hX.2.2
  letI : Module.Finite Λᵐᵒᵖ M := Module.Finite.equiv e'.toLinearEquiv
  exact q59 hΛ M d e

end Hereditary

end OMA

open OMA OMA.S_mo_292655 in
theorem OMA.solution : type_of% @OMA.S_mo_292655.main := by
  intro k _ _ Λ _ _ _ hΛ n S hS i
  obtain ⟨hbounded, hnegative, hdistinct, hfin, hgen⟩ := hS
  have hneg (j j' : Fin n) (d : ℤ) (hd : d < 0) (f : S j ⟶ (S j')⟦d⟧) :
      f = 0 := @Subsingleton.elim _ (hnegative j j' d hd) _ _
  have horth (j j' : Fin n) (hj : j ≠ j') (f : S j ⟶ S j') :
      f = 0 := @Subsingleton.elim _ (hdistinct j j' hj) _ _
  have hscalar j := (q47 (S j) (hfin j)).2
  obtain ⟨d, M, ⟨e⟩⟩ := q49 hΛ (S i) (hbounded i).1 (hfin i)
  have h₂ := q50 hΛ e
  have hfiltration : BoundedFiniteCohomology Λ ≤ (q27 S).retractClosure :=
    hgen _ (q28 S) inferInstance
      (fun j => (q27 S).le_retractClosure _ (q41 S j))
  haveI : Module.Finite k Λᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k : Λ ≃ₗ[k] Λᵐᵒᵖ)
  haveI : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k _
  let P : ObjectProperty (ModuleDerivedCategory Λ) :=
    fun X => q29 S X ∧ q60 d X
  have hP (T : Triangle (ModuleDerivedCategory Λ)) (hT : T ∈ distTriang _) :
      P T.obj₁ → P T.obj₃ → P T.obj₂ := fun h₁ h₃ =>
    ⟨q31 T hT h₁.1 h₃.1, q61 d T hT h₁.2 h₃.2⟩
  have hSi : P (S i) :=
    ⟨q30 S hneg i, q62 e (hbounded i)⟩
  let R := q43 (q53 Λ) 0
  have hR : (q27 S).retractClosure R :=
    hfiltration R (q52 (q53 Λ) 0)
  have hPtwo : P ≤ q38 R := fun X hX =>
    q63 hΛ d X hX.2
  have hswap (a b : ℤ) (hab : a < b) :
      (q10 S a).extensionProduct (q10 S b) ≤
        (q10 S b).extensionProduct (q10 S a) := by
    by_cases hb : b = a+1
    · subst b
      exact q16 S horth hscalar a
    · exact q17 S hneg (by omega)
  exact q36 S i P hP (fun _ hX => hX.1) hSi
    (fun j hj => horth j i hj) (hscalar i) h₂ hswap (q40 hR hPtwo)
