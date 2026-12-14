import OMAStatements.S_mo_5647

namespace OMA.P_mo_5647

open OMA.S_mo_5647

/-! ## Part 1: Constant Pointed Simplicial Weak Equivalences & Nisnevich Site Criterion -/

private theorem const_option_weq_iff {A B : Type} (f : A → B) :
    IsSimpWeakEquivConst (constSimpMap (optionMap f)) ↔ IsBijective f := by
  constructor
  · intro hweq
    rcases hweq 0 with ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hopt : optionMap f (some x) = optionMap f (some y) := congrArg some hxy
      exact Option.some.inj (hinj (some x) (some y) hopt)
    · intro y
      rcases hsurj (some y) with ⟨o, ho⟩
      cases o with
      | none => cases ho
      | some x => exact ⟨x, Option.some.inj ho⟩
  · intro hbij n
    rcases hbij with ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some b => cases hxy
      | some a =>
        cases y with
        | none => cases hxy
        | some b => exact congrArg some (hinj a b (Option.some.inj hxy))
    · intro y
      cases y with
      | none => exact ⟨none, rfl⟩
      | some b =>
        rcases hsurj b with ⟨a, ha⟩
        exact ⟨some a, congrArg some ha⟩

private theorem part1_proof : part1_simplicial_stalk_and_isomorphism_criterion := by
  refine ⟨fun _ _ f => const_option_weq_iff f, ?_⟩
  intro S X Y f
  constructor
  · intro hstalks
    have hbij : ∀ p : S.Pt, IsBijective ((S.stalk p).map (S.yoneda.map f)) :=
      fun p => (const_option_weq_iff ((S.stalk p).map (S.yoneda.map f))).mp (hstalks p)
    rcases S.conservative (S.yoneda.map f) hbij with ⟨ψ, hφψ, hψφ⟩
    rcases S.yoneda_full ψ with ⟨g, hg⟩
    refine ⟨g, ?_, ?_⟩
    · apply S.yoneda_faithful
      rw [S.yoneda.map_comp, hg, hφψ, S.yoneda.map_id]
    · apply S.yoneda_faithful
      rw [S.yoneda.map_comp, hg, hψφ, S.yoneda.map_id]
  · intro hiso p
    rcases hiso with ⟨g, hfg, hgf⟩
    apply (const_option_weq_iff ((S.stalk p).map (S.yoneda.map f))).mpr
    let u : (S.stalk p).obj (S.yoneda.obj X) → (S.stalk p).obj (S.yoneda.obj Y) :=
      (S.stalk p).map (S.yoneda.map f)
    let v : (S.stalk p).obj (S.yoneda.obj Y) → (S.stalk p).obj (S.yoneda.obj X) :=
      (S.stalk p).map (S.yoneda.map g)
    have huv : ∀ y, u (v y) = y := fun y => by
      have h1 : setCat.comp u v = setCat.id ((S.stalk p).obj (S.yoneda.obj Y)) := by
        dsimp only [u, v]
        rw [← (S.stalk p).map_comp, ← S.yoneda.map_comp, hfg, S.yoneda.map_id, (S.stalk p).map_id]
      exact congrFun h1 y
    have hvu : ∀ x, v (u x) = x := fun x => by
      have h1 : setCat.comp v u = setCat.id ((S.stalk p).obj (S.yoneda.obj X)) := by
        dsimp only [u, v]
        rw [← (S.stalk p).map_comp, ← S.yoneda.map_comp, hgf, S.yoneda.map_id, (S.stalk p).map_id]
      exact congrFun h1 x
    refine ⟨?_, ?_⟩
    · intro x1 x2 hx
      rw [← hvu x1, ← hvu x2]
      exact congrArg v hx
    · intro y
      exact ⟨v y, huv y⟩

/-! ## Part 2: Refutation of Residue-Field-Only Stalk Conjecture -/

private theorem fpsZero_ne_fpsT : fpsZero ≠ fpsT :=
  fun h => Bool.noConfusion (congrFun h 1)

private theorem fpsZero_ne_fpsOne : fpsZero ≠ fpsOne :=
  fun h => Bool.noConfusion (congrFun h 0)

private theorem fpsOne_ne_fpsT : fpsOne ≠ fpsT :=
  fun h => Bool.noConfusion (congrFun h 0)

private theorem part2_proof : part2_stalk_not_just_residue_field_points := by
  refine ⟨⟨fpsZero, fpsT, fpsZero_ne_fpsT, rfl⟩, ?_⟩
  intro hne
  rcases hne with ⟨e⟩
  have inj : ∀ a b : Nat → Bool, e.toFun a = e.toFun b → a = b := fun a b hab => by
    have h1 := congrArg e.invFun hab
    rw [e.left_inv, e.left_inv] at h1
    exact h1
  cases h0 : e.toFun fpsZero <;> cases h1 : e.toFun fpsOne <;> cases ht : e.toFun fpsT
  · exact fpsZero_ne_fpsOne (inj _ _ (h0.trans h1.symm))
  · exact fpsZero_ne_fpsOne (inj _ _ (h0.trans h1.symm))
  · exact fpsZero_ne_fpsT (inj _ _ (h0.trans ht.symm))
  · exact fpsOne_ne_fpsT (inj _ _ (h1.trans ht.symm))
  · exact fpsOne_ne_fpsT (inj _ _ (h1.trans ht.symm))
  · exact fpsZero_ne_fpsT (inj _ _ (h0.trans ht.symm))
  · exact fpsZero_ne_fpsOne (inj _ _ (h0.trans h1.symm))
  · exact fpsZero_ne_fpsOne (inj _ _ (h0.trans h1.symm))

/-! ## Part 3: Dense Open Immersion G_m ↪ A^1 Counterexample at H = F_2[[t]] -/

private theorem xorSum_false : ∀ (n : Nat) (h : Nat → Bool),
    (∀ k : Nat, k ≤ n → h k = false) → xorSum n h = false
  | 0, h, hk => hk 0 (Nat.le_refl 0)
  | m + 1, h, hk => by
    dsimp only [xorSum]
    rw [xorSum_false m h (fun k hkm => hk k (Nat.le_succ_of_le hkm)), hk (m + 1) (Nat.le_refl _)]
    rfl

private theorem fpsMul_one_one : fpsMul fpsOne fpsOne = fpsOne := by
  funext n
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [fpsMul, fpsOne]
    apply xorSum_false
    intro k _
    cases k with
    | zero => rfl
    | succ j => rfl

private theorem gmToA1_ne_fpsT (u : FpsUnit) : gmToA1Fps u ≠ fpsT := by
  rcases u with ⟨f, g, hfg⟩
  intro hf
  dsimp only [gmToA1Fps] at hf
  subst hf
  have h0 : fpsMul fpsT g 0 = fpsOne 0 := congrFun hfg 0
  exact Bool.noConfusion h0

private theorem part3_proof : part3_dense_open_immersion_not_weak_equiv := by
  refine ⟨⟨⟨fpsOne, fpsOne, fpsMul_one_one⟩⟩, ?_, gmToA1_ne_fpsT, ?_⟩
  · intro u v huv
    cases u
    cases v
    dsimp only [gmToA1Fps] at huv
    subst huv
    rfl
  · intro hweq
    have hbij : IsBijective gmToA1Fps := (const_option_weq_iff gmToA1Fps).mp hweq
    rcases hbij.2 fpsT with ⟨u, hu⟩
    exact gmToA1_ne_fpsT u hu

end OMA.P_mo_5647

theorem OMA.solution : type_of% @OMA.S_mo_5647.main :=
  ⟨OMA.P_mo_5647.part1_proof,
   OMA.P_mo_5647.part2_proof,
   OMA.P_mo_5647.part3_proof⟩
