import OMAStatements.S_mo_359947
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Int.Defs

open OMA.S_mo_359947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359947.main) := by
  intro hmain
  let τ : TopologicalSpace Bool :=
    { IsOpen := fun s => s = ∅ ∨ s = {true} ∨ s = Set.univ
      isOpen_univ := Or.inr (Or.inr rfl)
      isOpen_inter := by
        rintro s t (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
      isOpen_sUnion := by
        intro S hS
        by_cases hu : Set.univ ∈ S
        · right; right
          exact Set.eq_univ_of_forall fun b => Set.mem_sUnion.mpr ⟨Set.univ, hu, trivial⟩
        · by_cases ht : ({true} : Set Bool) ∈ S
          · right; left
            ext b
            constructor
            · rintro ⟨s, hsS, hbs⟩
              rcases hS s hsS with rfl | rfl | rfl
              · exact False.elim hbs
              · exact hbs
              · exact False.elim (hu hsS)
            · intro hb
              exact Set.mem_sUnion.mpr ⟨{true}, ht, hb⟩
          · left
            ext b
            simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro s hsS hbs
            rcases hS s hsS with rfl | rfl | rfl
            · exact hbs
            · exact ht hsS
            · exact hu hsS }
  have hfalse_open : ∀ W : Set Bool, IsOpen W → false ∈ W → W = Set.univ := by
    rintro W (rfl | rfl | rfl) hW
    · exact False.elim hW
    · simp at hW
    · rfl
  let Fsub (U : Set Bool) : AddSubgroup (U → ℤ) :=
    { carrier := {f | ∀ x y : U, f x = f y}
      add_mem' := fun hf hg x y => by simp [hf x y, hg x y]
      zero_mem' := fun _ _ => rfl
      neg_mem' := fun hf x y => by simp [hf x y] }
  let Gsub (U : Set Bool) : AddSubgroup (U → ℤ) :=
    { carrier := {f | (∀ x y : U, f x = f y) ∧ (∀ h : false ∈ U, f ⟨false, h⟩ = 0)}
      add_mem' := fun hf hg => ⟨fun x y => by simp [hf.1 x y, hg.1 x y], fun h => by simp [hf.2 h, hg.2 h]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
      neg_mem' := fun hf => ⟨fun x y => by simp [hf.1 x y], fun h => by simp [hf.2 h]⟩ }
  let F : AbPresheaf Bool :=
    { sect := fun U => Fsub U
      instAddCommGroup := fun _ => inferInstance
      res := fun {_ _} hVU =>
        { toFun := fun f => ⟨fun y => f.1 ⟨y.1, hVU y.2⟩, fun x y => f.2 _ _⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      res_id := fun _ _ => rfl
      res_comp := fun _ _ _ => rfl }
  let G : AbPresheaf Bool :=
    { sect := fun U => Gsub U
      instAddCommGroup := fun _ => inferInstance
      res := fun {_ _} hVU =>
        { toFun := fun f => ⟨fun y => f.1 ⟨y.1, hVU y.2⟩, fun x y => f.2.1 _ _, fun h => f.2.2 (hVU h)⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      res_id := fun _ _ => rfl
      res_comp := fun _ _ _ => rfl }
  have hcover_self : ∀ (U : Set Bool) (_hU : IsOpen U) (ι : Type) (V : ι → Set Bool)
      (_hV : ∀ i, IsOpen (V i)) (hcov : (⋃ i, V i) = U) (x : U), ∃ i, V i = U := by
    intro U hU ι V hV hcov x
    rcases hU with rfl | rfl | rfl
    · exact False.elim x.2
    · have ht : true ∈ ⋃ i, V i := by rw [hcov]; rfl
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      refine ⟨i, ?_⟩
      rcases hV i with h0 | h1 | h2
      · rw [h0] at hi; exact False.elim hi
      · exact h1
      · have hsub : V i ⊆ {true} := hcov ▸ Set.subset_iUnion V i
        rw [h2] at hsub
        have : (false : Bool) ∈ ({true} : Set Bool) := hsub trivial
        simp at this
    · have hf : false ∈ ⋃ i, V i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
      exact ⟨i, hfalse_open (V i) (hV i) hi⟩
  have hF_sheaf : IsSheaf F := by
    intro U hU ι V hV hcov
    constructor
    · intro s t hst
      apply Subtype.ext
      funext x
      have hx : x.1 ∈ ⋃ i, V i := by rw [hcov]; exact x.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have h := congrArg (fun f : F.sect (V i) => f.1 ⟨x.1, hi⟩) (hst i)
      exact h
    · intro s hs
      by_cases hne : Nonempty U
      · obtain ⟨x₀⟩ := hne
        obtain ⟨i₀, hi₀⟩ := hcover_self U hU ι V hV hcov x₀
        refine ⟨⟨fun x => (s i₀).1 ⟨x.1, hi₀.symm ▸ x.2⟩, fun x y => (s i₀).2 _ _⟩, fun i => ?_⟩
        apply Subtype.ext
        funext y
        have hyU : y.1 ∈ U := (hcov ▸ Set.subset_iUnion V i) y.2
        have hyi₀ : y.1 ∈ V i₀ := hi₀.symm ▸ hyU
        have h := congrArg (fun f : F.sect (V i₀ ∩ V i) => f.1 ⟨y.1, hyi₀, y.2⟩) (hs i₀ i)
        exact h
      · refine ⟨0, fun i => ?_⟩
        apply Subtype.ext
        funext y
        exact False.elim (hne ⟨⟨y.1, (hcov ▸ Set.subset_iUnion V i) y.2⟩⟩)
  have hG_sheaf : IsSheaf G := by
    intro U hU ι V hV hcov
    constructor
    · intro s t hst
      apply Subtype.ext
      funext x
      have hx : x.1 ∈ ⋃ i, V i := by rw [hcov]; exact x.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have h := congrArg (fun f : G.sect (V i) => f.1 ⟨x.1, hi⟩) (hst i)
      exact h
    · intro s hs
      by_cases hne : Nonempty U
      · obtain ⟨x₀⟩ := hne
        obtain ⟨i₀, hi₀⟩ := hcover_self U hU ι V hV hcov x₀
        refine ⟨⟨fun x => (s i₀).1 ⟨x.1, hi₀.symm ▸ x.2⟩,
          fun x y => (s i₀).2.1 _ _,
          fun hf => (s i₀).2.2 (hi₀.symm ▸ hf)⟩, fun i => ?_⟩
        apply Subtype.ext
        funext y
        have hyU : y.1 ∈ U := (hcov ▸ Set.subset_iUnion V i) y.2
        have hyi₀ : y.1 ∈ V i₀ := hi₀.symm ▸ hyU
        have h := congrArg (fun f : G.sect (V i₀ ∩ V i) => f.1 ⟨y.1, hyi₀, y.2⟩) (hs i₀ i)
        exact h
      · refine ⟨0, fun i => ?_⟩
        apply Subtype.ext
        funext y
        exact False.elim (hne ⟨⟨y.1, (hcov ▸ Set.subset_iUnion V i) y.2⟩⟩)
  have hsub : IsSubsheaf G F := by
    refine ⟨hG_sheaf, hF_sheaf, fun U =>
      { toFun := fun f => ⟨f.1, f.2.1⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }, ?_, ?_⟩
    · intro U _ a b hab
      apply Subtype.ext
      exact congrArg (fun f : F.sect U => f.1) hab
    · intro _ _ _ _
      rfl
  have hcont_const : ∀ (A : Type) (V : Set Bool) (_hV : IsOpen V) (f : V → A),
      (∀ x : V, ∃ O : Set Bool, IsOpen O ∧ x.1 ∈ O ∧ ∀ y : V, y.1 ∈ O → f y = f x) ↔
      ∀ x y : V, f x = f y := by
    intro A V hV f
    constructor
    · intro hf x y
      rcases hV with rfl | rfl | rfl
      · exact False.elim x.2
      · have hx : x = y := Subtype.ext (x.2.trans y.2.symm)
        rw [hx]
      · obtain ⟨O, hO, hfalseO, hconst⟩ := hf ⟨false, trivial⟩
        have hOuniv := hfalse_open O hO hfalseO
        have hfx : f x = f ⟨false, trivial⟩ := hconst x (by rw [hOuniv]; trivial)
        have hfy : f y = f ⟨false, trivial⟩ := hconst y (by rw [hOuniv]; trivial)
        exact hfx.trans hfy.symm
    · intro hconst x
      exact ⟨Set.univ, isOpen_univ, trivial, fun y _ => hconst y x⟩
  have hF_loc : IsLocallyConstant F := by
    intro _
    refine ⟨Set.univ, isOpen_univ, trivial, ℤ, inferInstance, ?_, ?_⟩
    · intro V _ hV
      exact
        { toFun := fun f => ⟨f.1, (hcont_const ℤ V hV f.1).mpr f.2⟩
          invFun := fun f => ⟨f.1, (hcont_const ℤ V hV f.1).mp f.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · intro _ _ _ _ _ _ _ _
      rfl
  have hG_loc := hmain Bool G F hsub hF_loc
  obtain ⟨W, hW, hfalseW, A, _, e, he⟩ := hG_loc false
  have hWuniv : W = Set.univ := hfalse_open W hW hfalseW
  have hopen_true : IsOpen ({true} : Set Bool) := Or.inr (Or.inl rfl)
  let s0 : G.sect {true} := 0
  let s1 : G.sect {true} := ⟨fun _ => 1, fun _ _ => rfl, fun h => by simp at h⟩
  have hs01 : s0 ≠ s1 := by
    intro h
    have := congrArg (fun f : G.sect {true} => f.1 ⟨true, rfl⟩) h
    exact zero_ne_one this
  let a0 : A := (e {true} (hWuniv ▸ Set.subset_univ _) hopen_true s0).1 ⟨true, rfl⟩
  let a1 : A := (e {true} (hWuniv ▸ Set.subset_univ _) hopen_true s1).1 ⟨true, rfl⟩
  have ha01 : a0 ≠ a1 := by
    intro h
    apply hs01
    apply (e {true} (hWuniv ▸ Set.subset_univ _) hopen_true).injective
    apply Subtype.ext
    funext ⟨b, hb⟩
    have hb' : b = true := hb
    subst hb'
    exact h
  let c0 : LocConst Bool A Set.univ :=
    ⟨fun _ => a0, (hcont_const A Set.univ isOpen_univ (fun _ => a0)).mpr (fun _ _ => rfl)⟩
  let c1 : LocConst Bool A Set.univ :=
    ⟨fun _ => a1, (hcont_const A Set.univ isOpen_univ (fun _ => a1)).mpr (fun _ _ => rfl)⟩
  let t0 : G.sect Set.univ := (e Set.univ (hWuniv ▸ Set.Subset.refl _) isOpen_univ).symm c0
  let t1 : G.sect Set.univ := (e Set.univ (hWuniv ▸ Set.Subset.refl _) isOpen_univ).symm c1
  have ht01 : t0 = t1 := by
    apply Subtype.ext
    funext x
    have h0 : t0.1 x = 0 := (t0.2.1 x ⟨false, trivial⟩).trans (t0.2.2 trivial)
    have h1 : t1.1 x = 0 := (t1.2.1 x ⟨false, trivial⟩).trans (t1.2.2 trivial)
    exact h0.trans h1.symm
  have hc01 : c0 = c1 := by
    have := congrArg (e Set.univ (hWuniv ▸ Set.Subset.refl _) isOpen_univ) ht01
    simpa [t0, t1] using this
  exact ha01 (congrArg (fun f : LocConst Bool A Set.univ => f.1 ⟨true, trivial⟩) hc01)
