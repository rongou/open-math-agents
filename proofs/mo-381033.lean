import OMAStatements.S_mo_381033

namespace OMA.S_mo_381033

section ModHelpers

variable {R : RawCommRing}

private theorem mod_add_zero {M : RawMod R} (hM : IsMod M) (x : M.car) : M.add x M.zero = x := by
  rw [hM.add_comm, hM.zero_add]

private theorem mod_neg_add {M : RawMod R} (hM : IsMod M) (x : M.car) : M.add (M.neg x) x = M.zero := by
  rw [hM.add_comm, hM.add_neg]

private theorem mod_add_left_cancel {M : RawMod R} (hM : IsMod M) {a b c : M.car}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← hM.add_assoc, ← hM.add_assoc, mod_neg_add hM, hM.zero_add, hM.zero_add] at h1
  exact h1

private theorem mod_eq_neg_of_add_eq_zero {M : RawMod R} (hM : IsMod M) {a b : M.car}
    (h : M.add a b = M.zero) : b = M.neg a := by
  apply mod_add_left_cancel hM (a := a)
  rw [h, hM.add_neg]

private theorem mod_neg_add_distrib {M : RawMod R} (hM : IsMod M) (a b : M.car) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  symm
  apply mod_eq_neg_of_add_eq_zero hM
  rw [hM.add_assoc, ← hM.add_assoc b, hM.add_comm b (M.neg a), hM.add_assoc (M.neg a),
      hM.add_neg, mod_add_zero hM, hM.add_neg]

private theorem mod_add_add_add_comm {M : RawMod R} (hM : IsMod M) (a b c d : M.car) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [hM.add_assoc, ← hM.add_assoc b, hM.add_comm b c, hM.add_assoc c, ← hM.add_assoc]

private theorem mod_smul_zero {M : RawMod R} (hM : IsMod M) (r : R.car) : M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel hM (a := M.smul r M.zero)
  rw [← hM.smul_add, hM.zero_add, mod_add_zero hM]

private theorem mod_smul_neg {M : RawMod R} (hM : IsMod M) (r : R.car) (x : M.car) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_eq_neg_of_add_eq_zero hM
  rw [← hM.smul_add, hM.add_neg, mod_smul_zero hM]

private theorem lin_map_zero {M N : RawMod R} {f : M.car → N.car}
    (hM : IsMod M) (hN : IsMod N) (hf : IsLinMap M N f) : f M.zero = N.zero := by
  apply mod_add_left_cancel hN (a := f M.zero)
  rw [← hf.map_add, hM.zero_add, mod_add_zero hN]

private theorem bilin_zero_left {M₁ M₂ N : RawMod R} {f : M₁.car → M₂.car → N.car}
    (hM₁ : IsMod M₁) (hN : IsMod N) (hf : IsBilinMap M₁ M₂ N f) (y : M₂.car) :
    f M₁.zero y = N.zero := by
  apply mod_add_left_cancel hN (a := f M₁.zero y)
  rw [← hf.map_add_left, hM₁.zero_add, mod_add_zero hN]

private theorem bilin_zero_right {M₁ M₂ N : RawMod R} {f : M₁.car → M₂.car → N.car}
    (hM₂ : IsMod M₂) (hN : IsMod N) (hf : IsBilinMap M₁ M₂ N f) (x : M₁.car) :
    f x M₂.zero = N.zero := by
  apply mod_add_left_cancel hN (a := f x M₂.zero)
  rw [← hf.map_add_right, hM₂.zero_add, mod_add_zero hN]

private theorem bilin_neg_left {M₁ M₂ N : RawMod R} {f : M₁.car → M₂.car → N.car}
    (hM₁ : IsMod M₁) (hN : IsMod N) (hf : IsBilinMap M₁ M₂ N f) (x : M₁.car) (y : M₂.car) :
    f (M₁.neg x) y = N.neg (f x y) := by
  apply mod_eq_neg_of_add_eq_zero hN
  rw [← hf.map_add_left, hM₁.add_neg, bilin_zero_left hM₁ hN hf]

private theorem bilin_neg_right {M₁ M₂ N : RawMod R} {f : M₁.car → M₂.car → N.car}
    (hM₂ : IsMod M₂) (hN : IsMod N) (hf : IsBilinMap M₁ M₂ N f) (x : M₁.car) (y : M₂.car) :
    f x (M₂.neg y) = N.neg (f x y) := by
  apply mod_eq_neg_of_add_eq_zero hN
  rw [← hf.map_add_right, hM₂.add_neg, bilin_zero_right hM₂ hN hf]

private theorem unitMod_isMod (R : RawCommRing) (hR : IsCommRing R) : IsMod (unitMod R) where
  add_assoc := hR.add_assoc
  zero_add := hR.zero_add
  add_neg := hR.add_neg
  add_comm := hR.add_comm
  smul_add := hR.left_distrib
  add_smul r s x := by
    dsimp [unitMod]
    rw [hR.mul_comm (R.add r s) x, hR.left_distrib, hR.mul_comm x r, hR.mul_comm x s]
  mul_smul := hR.mul_assoc
  one_smul := hR.one_mul

private theorem ring_mul_bilin (R : RawCommRing) (hR : IsCommRing R) :
    IsBilinMap (unitMod R) (unitMod R) (unitMod R) R.mul where
  map_add_left x₁ x₂ y := by
    dsimp [unitMod]
    rw [hR.mul_comm (R.add x₁ x₂) y, hR.left_distrib, hR.mul_comm y x₁, hR.mul_comm y x₂]
  map_smul_left r x y := hR.mul_assoc r x y
  map_add_right x y₁ y₂ := hR.left_distrib x y₁ y₂
  map_smul_right r x y := by
    dsimp [unitMod]
    rw [← hR.mul_assoc x r y, hR.mul_comm x r, hR.mul_assoc]

end ModHelpers

section Part1

private theorem evalAtUnit_isPoissonAlg (R : RawCommRing) (T : RawPoissonMonad R)
    (hR : IsCommRing R) (hT : IsPoissonMonad R T) :
    IsPoissonAlg (evalAtUnit R T) := by
  have hU := unitMod_isMod R hR
  have hmul := ring_mul_bilin R hR
  refine ⟨hT.obj_mod (unitMod R) hU,
    hT.lift₂_bilin hU hU hU hmul, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact hT.lift₂_assoc R.mul R.mul R.mul R.mul hU hU hU hU hU hU hmul hmul hmul hmul
      hR.mul_assoc x y z
  · intro x y
    exact hT.lift₂_comm R.mul R.mul hU hR.mul_comm x y
  · intro x
    dsimp [evalAtUnit]
    rw [hT.lift₂_eta_left R.mul R.one x hU hU hU hmul]
    have hfun : (fun b : (unitMod R).car => R.mul R.one b) = (fun b : (unitMod R).car => b) := by
      funext b
      exact hR.one_mul b
    rw [hfun, hT.map_id]
  · refine ⟨hT.br₂_bilin hU hU hU hmul,
      hT.br₂_self R.mul hU hU hmul hR.mul_comm, ?_⟩
    exact hT.br₂_jacobi R.mul R.mul hU hU hmul hmul
      (fun a b c => by
        rw [← hR.mul_assoc, hR.mul_comm a b, hR.mul_assoc, hR.mul_comm a c])
      hR.mul_comm
  · intro x y z
    exact hT.br₂_leibniz R.mul R.mul R.mul R.mul R.mul R.mul
      hU hU hU hU hU hU hU hmul hmul hmul hmul hmul hmul
      (fun a b c => (hR.mul_assoc a b c).symm)
      (fun a b c => by rw [← hR.mul_assoc, hR.mul_comm a b, hR.mul_assoc])
      x y z

private theorem evalAtUnit_hom (R : RawCommRing) (T₁ T₂ : RawPoissonMonad R)
    (α : ∀ M : RawMod R, (T₁.obj M).car → (T₂.obj M).car)
    (hR : IsCommRing R) (hα : IsPoissonMonadHom T₁ T₂ α) :
    IsPoissonHom (evalAtUnit R T₁) (evalAtUnit R T₂) (α (unitMod R)) where
  lin := hα.comp_lin (unitMod R) (unitMod_isMod R hR)
  map_one := hα.comp_eta (unitMod R) R.one
  map_mul x y := hα.comp_lift₂ (M₁ := unitMod R) (M₂ := unitMod R) (N := unitMod R) R.mul x y
  map_br x y := hα.comp_br₂ (M₁ := unitMod R) (M₂ := unitMod R) (N := unitMod R) R.mul x y

private theorem proof_part1 : part1_unit_evaluation :=
  ⟨evalAtUnit_isPoissonAlg, evalAtUnit_hom⟩

end Part1

section Part2

private theorem quadMod_isMod {R : RawCommRing} (M : RawMod R) (hM : IsMod M) :
    IsMod (quadMod M) where
  add_assoc _ _ _ :=
    Prod.ext (hM.add_assoc _ _ _) (Prod.ext (hM.add_assoc _ _ _)
      (Prod.ext (hM.add_assoc _ _ _) (hM.add_assoc _ _ _)))
  zero_add _ :=
    Prod.ext (hM.zero_add _) (Prod.ext (hM.zero_add _)
      (Prod.ext (hM.zero_add _) (hM.zero_add _)))
  add_neg _ :=
    Prod.ext (hM.add_neg _) (Prod.ext (hM.add_neg _)
      (Prod.ext (hM.add_neg _) (hM.add_neg _)))
  add_comm _ _ :=
    Prod.ext (hM.add_comm _ _) (Prod.ext (hM.add_comm _ _)
      (Prod.ext (hM.add_comm _ _) (hM.add_comm _ _)))
  smul_add _ _ _ :=
    Prod.ext (hM.smul_add _ _ _) (Prod.ext (hM.smul_add _ _ _)
      (Prod.ext (hM.smul_add _ _ _) (hM.smul_add _ _ _)))
  add_smul _ _ _ :=
    Prod.ext (hM.add_smul _ _ _) (Prod.ext (hM.add_smul _ _ _)
      (Prod.ext (hM.add_smul _ _ _) (hM.add_smul _ _ _)))
  mul_smul _ _ _ :=
    Prod.ext (hM.mul_smul _ _ _) (Prod.ext (hM.mul_smul _ _ _)
      (Prod.ext (hM.mul_smul _ _ _) (hM.mul_smul _ _ _)))
  one_smul _ :=
    Prod.ext (hM.one_smul _) (Prod.ext (hM.one_smul _)
      (Prod.ext (hM.one_smul _) (hM.one_smul _)))

private theorem mod_add4_comm {R : RawCommRing} {M : RawMod R} (hM : IsMod M)
    (a b c d e f g h : M.car) :
    M.add (M.add (M.add a b) (M.add c d)) (M.add (M.add e f) (M.add g h)) =
      M.add (M.add (M.add a e) (M.add b f)) (M.add (M.add c g) (M.add d h)) := by
  rw [mod_add_add_add_comm hM (M.add a b) (M.add c d) (M.add e f) (M.add g h),
      mod_add_add_add_comm hM a b e f, mod_add_add_add_comm hM c d g h]

private theorem perm9 {R : RawCommRing} {M : RawMod R} (hM : IsMod M)
    (a b c d e f g h i : M.car) :
    M.add (M.add (M.add (M.add a b) (M.add c d)) e) (M.add (M.add f g) (M.add h i)) =
      M.add (M.add a (M.add (M.add b e) (M.add g i))) (M.add (M.add c f) (M.add d h)) := by
  have step1 : M.add (M.add (M.add a b) (M.add c d)) e =
      M.add (M.add a (M.add b e)) (M.add c d) := by
    rw [hM.add_assoc (M.add a b), hM.add_comm (M.add c d) e, ← hM.add_assoc (M.add a b),
        hM.add_assoc a b e]
  have step2 : M.add (M.add f g) (M.add h i) = M.add (M.add g i) (M.add f h) := by
    rw [hM.add_comm f g, hM.add_comm h i, mod_add_add_add_comm hM]
  rw [step1, step2, mod_add_add_add_comm hM, hM.add_assoc a (M.add b e) (M.add g i),
      mod_add_add_add_comm hM c d f h]

private theorem sympPoissonMonad_valid (R : RawCommRing) :
    IsPoissonMonad R (sympPoissonMonad R) := by
  refine ⟨fun M hM => quadMod_isMod M hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- map_lin
    intro M N f _ _ hf
    refine ⟨fun x y => ?_, fun r x => ?_⟩
    · exact Prod.ext (hf.map_add _ _) (Prod.ext (hf.map_add _ _)
        (Prod.ext (hf.map_add _ _) (hf.map_add _ _)))
    · exact Prod.ext (hf.map_smul _ _) (Prod.ext (hf.map_smul _ _)
        (Prod.ext (hf.map_smul _ _) (hf.map_smul _ _)))
  · -- map_id
    intro _ _; rfl
  · -- map_comp
    intro _ _ _ _ _ _; rfl
  · -- eta_lin
    intro M hM
    refine ⟨fun x y => ?_, fun r x => ?_⟩
    · exact Prod.ext rfl (Prod.ext (hM.zero_add _).symm
        (Prod.ext (hM.zero_add _).symm (hM.zero_add _).symm))
    · exact Prod.ext rfl (Prod.ext (mod_smul_zero hM r).symm
        (Prod.ext (mod_smul_zero hM r).symm (mod_smul_zero hM r).symm))
  · -- eta_nat
    intro M N f hM hN hf x
    dsimp [sympPoissonMonad]
    have hz := lin_map_zero hM hN hf
    exact Prod.ext rfl (Prod.ext hz (Prod.ext hz hz))
  · -- mu_lin
    intro M hM
    refine ⟨fun x y => ?_, fun r x => ?_⟩
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext rfl (Prod.ext (mod_add_add_add_comm hM _ _ _ _)
        (Prod.ext (mod_add_add_add_comm hM _ _ _ _) ?_))
      dsimp only
      exact (mod_add4_comm hM _ _ _ _ _ _ _ _).symm
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext rfl (Prod.ext (hM.smul_add _ _ _).symm
        (Prod.ext (hM.smul_add _ _ _).symm ?_))
      dsimp only
      rw [hM.smul_add, hM.smul_add, hM.smul_add]
  · -- mu_assoc
    intro M hM x
    dsimp [sympPoissonMonad, quadMod]
    refine Prod.ext rfl (Prod.ext (hM.add_assoc _ _ _).symm
      (Prod.ext (hM.add_assoc _ _ _).symm ?_))
    dsimp only
    exact (perm9 hM x.1.1.2.2.2 x.1.2.2.2.1 x.1.2.1.2.2.1 x.1.2.2.1.2.1
      x.2.2.2.1.1 x.2.1.1.2.2.1 x.2.1.2.2.1.1 x.2.2.1.1.2.1 x.2.2.1.2.1.1).symm
  · -- mu_eta_left
    intro M hM x
    dsimp [sympPoissonMonad, quadMod]
    refine Prod.ext rfl (Prod.ext (mod_add_zero hM _) (Prod.ext (mod_add_zero hM _) ?_))
    dsimp only
    rw [mod_add_zero hM, hM.zero_add, mod_add_zero hM]
  · -- mu_eta_right
    intro M hM x
    dsimp [sympPoissonMonad, quadMod]
    refine Prod.ext rfl (Prod.ext (hM.zero_add _) (Prod.ext (hM.zero_add _) ?_))
    dsimp only
    rw [hM.zero_add, hM.zero_add, mod_add_zero hM]
  · -- lift₂_bilin
    intro M₁ M₂ N f _ _ hN hf
    refine ⟨fun x₁ x₂ y => ?_, fun r x y => ?_, fun x y₁ y₂ => ?_, fun r x y => ?_⟩
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (hf.map_add_left _ _ _)
        (Prod.ext (by dsimp only; rw [hf.map_add_left, hf.map_add_left, mod_add_add_add_comm hN])
        (Prod.ext (by dsimp only; rw [hf.map_add_left, hf.map_add_left, mod_add_add_add_comm hN]) ?_))
      dsimp only
      rw [hf.map_add_left, hf.map_add_left, hf.map_add_left, hf.map_add_left]
      exact (mod_add4_comm hN _ _ _ _ _ _ _ _).symm
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (hf.map_smul_left _ _ _)
        (Prod.ext (by dsimp only; rw [hf.map_smul_left, hf.map_smul_left, hN.smul_add])
        (Prod.ext (by dsimp only; rw [hf.map_smul_left, hf.map_smul_left, hN.smul_add]) ?_))
      dsimp only
      rw [hf.map_smul_left, hf.map_smul_left, hf.map_smul_left, hf.map_smul_left,
          hN.smul_add, hN.smul_add, hN.smul_add]
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (hf.map_add_right _ _ _)
        (Prod.ext (by dsimp only; rw [hf.map_add_right, hf.map_add_right, mod_add_add_add_comm hN])
        (Prod.ext (by dsimp only; rw [hf.map_add_right, hf.map_add_right, mod_add_add_add_comm hN]) ?_))
      dsimp only
      rw [hf.map_add_right, hf.map_add_right, hf.map_add_right, hf.map_add_right]
      exact (mod_add4_comm hN _ _ _ _ _ _ _ _).symm
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (hf.map_smul_right _ _ _)
        (Prod.ext (by dsimp only; rw [hf.map_smul_right, hf.map_smul_right, hN.smul_add])
        (Prod.ext (by dsimp only; rw [hf.map_smul_right, hf.map_smul_right, hN.smul_add]) ?_))
      dsimp only
      rw [hf.map_smul_right, hf.map_smul_right, hf.map_smul_right, hf.map_smul_right,
          hN.smul_add, hN.smul_add, hN.smul_add]
  · -- lift₂_assoc
    intro M₁ M₂ M₃ N₁₂ N₂₃ N f₁₂ g₁ f₂₃ g₂ _ _ _ _ _ hN _ hg₁ _ hg₂ hassoc x y z
    dsimp [sympPoissonMonad, quadMod]
    refine Prod.ext (hassoc _ _ _)
      (Prod.ext (by dsimp only; rw [hg₁.map_add_left, hg₂.map_add_right, hassoc, hassoc, hassoc, hN.add_assoc])
      (Prod.ext (by dsimp only; rw [hg₁.map_add_left, hg₂.map_add_right, hassoc, hassoc, hassoc, hN.add_assoc]) ?_))
    dsimp only
    rw [hg₁.map_add_left, hg₁.map_add_left, hg₁.map_add_left, hg₁.map_add_left, hg₁.map_add_left,
        hg₂.map_add_right, hg₂.map_add_right, hg₂.map_add_right, hg₂.map_add_right, hg₂.map_add_right,
        hassoc, hassoc, hassoc, hassoc, hassoc, hassoc, hassoc, hassoc, hassoc]
    let t1 := g₂ x.1 (f₂₃ y.1 z.2.2.2)
    let t2 := g₂ x.1 (f₂₃ y.2.2.2 z.1)
    let t3 := g₂ x.2.2.2 (f₂₃ y.1 z.1)
    let t4 := g₂ x.2.1 (f₂₃ y.2.2.1 z.1)
    let t5 := g₂ x.2.2.1 (f₂₃ y.2.1 z.1)
    let t6 := g₂ x.1 (f₂₃ y.2.1 z.2.2.1)
    let t7 := g₂ x.2.1 (f₂₃ y.1 z.2.2.1)
    let t8 := g₂ x.1 (f₂₃ y.2.2.1 z.2.1)
    let t9 := g₂ x.2.2.1 (f₂₃ y.1 z.2.1)
    change N.add (N.add t1 (N.add (N.add t2 t3) (N.add t4 t5))) (N.add (N.add t6 t7) (N.add t8 t9)) =
      N.add (N.add (N.add (N.add t1 t2) (N.add t6 t8)) t3) (N.add (N.add t7 t4) (N.add t9 t5))
    rw [hN.add_assoc t1, hN.add_assoc t1, hN.add_assoc t1, hN.add_assoc t1]
    apply congrArg (N.add t1)
    rw [mod_add_add_add_comm hN t6 t7 t8 t9,
        mod_add_add_add_comm hN (N.add t2 t3) (N.add t4 t5) (N.add t6 t8) (N.add t7 t9),
        hN.add_assoc t2 t3 (N.add t6 t8), hN.add_comm t3 (N.add t6 t8), ← hN.add_assoc t2 (N.add t6 t8) t3,
        hN.add_comm (N.add t4 t5) (N.add t7 t9), mod_add_add_add_comm hN t7 t9 t4 t5]
  · -- lift₂_comm
    intro M₁ M₂ N f g hN hcomm x y
    dsimp [sympPoissonMonad, quadMod]
    refine Prod.ext (hcomm _ _)
      (Prod.ext (by dsimp only; rw [hcomm, hcomm, hN.add_comm])
      (Prod.ext (by dsimp only; rw [hcomm, hcomm, hN.add_comm]) ?_))
    dsimp only
    rw [hcomm, hcomm, hcomm, hcomm, hN.add_comm (g y.2.2.2 x.1), hN.add_comm (g y.2.2.1 x.2.1)]
  · -- lift₂_eta_left
    intro M₁ M₂ N f a y hM₁ _ hN hf
    dsimp [sympPoissonMonad, quadMod]
    have hz1 := bilin_zero_left hM₁ hN hf y.1
    have hz2 := bilin_zero_left hM₁ hN hf y.2.1
    have hz3 := bilin_zero_left hM₁ hN hf y.2.2.1
    refine Prod.ext rfl (Prod.ext (by dsimp only; rw [hz1, mod_add_zero hN])
      (Prod.ext (by dsimp only; rw [hz1, mod_add_zero hN]) ?_))
    dsimp only
    rw [hz1, hz2, hz3, mod_add_zero hN, hN.zero_add, mod_add_zero hN]
  · -- br₂_bilin
    intro M₁ M₂ N f _ _ hN hf
    refine ⟨fun x₁ x₂ y => ?_, fun r x y => ?_, fun x y₁ y₂ => ?_, fun r x y => ?_⟩
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (hN.zero_add _).symm (Prod.ext (hN.zero_add _).symm
        (Prod.ext (hN.zero_add _).symm ?_))
      rw [hf.map_add_left, hf.map_add_left, mod_neg_add_distrib hN, mod_add_add_add_comm hN]
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (mod_smul_zero hN r).symm (Prod.ext (mod_smul_zero hN r).symm
        (Prod.ext (mod_smul_zero hN r).symm ?_))
      rw [hf.map_smul_left, hf.map_smul_left, hN.smul_add, mod_smul_neg hN]
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (hN.zero_add _).symm (Prod.ext (hN.zero_add _).symm
        (Prod.ext (hN.zero_add _).symm ?_))
      rw [hf.map_add_right, hf.map_add_right, mod_neg_add_distrib hN, mod_add_add_add_comm hN]
    · dsimp [sympPoissonMonad, quadMod]
      refine Prod.ext (mod_smul_zero hN r).symm (Prod.ext (mod_smul_zero hN r).symm
        (Prod.ext (mod_smul_zero hN r).symm ?_))
      rw [hf.map_smul_right, hf.map_smul_right, hN.smul_add, mod_smul_neg hN]
  · -- br₂_self
    intro M N f _ hN _ hsymm x
    dsimp [sympPoissonMonad, quadMod]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    rw [hsymm x.2.2.1 x.2.1, hN.add_neg]
  · -- br₂_jacobi
    intro M N f g hM hN _ hg _ _ x y z
    dsimp [sympPoissonMonad, quadMod]
    have hz1 := bilin_zero_right hM hN hg x.2.1
    have hz2 := bilin_zero_right hM hN hg x.2.2.1
    have hz3 := bilin_zero_right hM hN hg y.2.1
    have hz4 := bilin_zero_right hM hN hg y.2.2.1
    have hz5 := bilin_zero_right hM hN hg z.2.1
    have hz6 := bilin_zero_right hM hN hg z.2.2.1
    refine Prod.ext (by rw [hN.zero_add, hN.zero_add])
      (Prod.ext (by rw [hN.zero_add, hN.zero_add])
      (Prod.ext (by rw [hN.zero_add, hN.zero_add]) ?_))
    rw [hz1, hz2, hz3, hz4, hz5, hz6, hN.add_neg, hN.zero_add, hN.zero_add]
  · -- br₂_leibniz
    intro M₁ M₂ M₃ N₁₂ N₂₃ N₁₃ N f₂₃ g₁ f₁₂ g₂ f₁₃ g₃ _ _ _ hN₁₂ _ hN₁₃ hN _ hg₁ _ hg₂ _ hg₃ h1 h2 x y z
    dsimp [sympPoissonMonad, quadMod]
    have hz1 := bilin_zero_left hN₁₂ hN hg₂ z.1
    have hz2 := bilin_zero_left hN₁₂ hN hg₂ z.2.1
    have hz3 := bilin_zero_left hN₁₂ hN hg₂ z.2.2.1
    have hz7 := bilin_zero_left hN₁₂ hN hg₂ z.2.2.2
    have hz4 := bilin_zero_right hN₁₃ hN hg₃ y.1
    have hz5 := bilin_zero_right hN₁₃ hN hg₃ y.2.1
    have hz6 := bilin_zero_right hN₁₃ hN hg₃ y.2.2.1
    have hz8 := bilin_zero_right hN₁₃ hN hg₃ y.2.2.2
    refine Prod.ext (by dsimp only; rw [hz1, hz4, hN.zero_add])
      (Prod.ext (by dsimp only; rw [hz1, hz2, hz4, hz5, hN.zero_add, hN.zero_add])
      (Prod.ext (by dsimp only; rw [hz1, hz3, hz4, hz6, hN.zero_add, hN.zero_add]) ?_))
    dsimp only
    rw [hz2, hz3, hz7, hz5, hz6, hz8, hN.zero_add, mod_add_zero hN,
        mod_add_zero hN, mod_add_zero hN, mod_add_zero hN]
    rw [hg₁.map_add_right, hg₁.map_add_right, mod_neg_add_distrib hN,
        hg₂.map_add_left, bilin_neg_left hN₁₂ hN hg₂,
        hg₃.map_add_right, bilin_neg_right hN₁₃ hN hg₃,
        h2, h1, h2, h1,
        hN.add_comm (g₃ y.1 (f₁₃ x.2.1 z.2.2.1)),
        hN.add_comm (N.neg (g₃ y.1 (f₁₃ x.2.2.1 z.2.1))),
        mod_add_add_add_comm hN]

private theorem proof_part2 : part2_symplectic_monad := by
  intro R hR
  have hM := sympPoissonMonad_valid R
  exact ⟨hM, evalAtUnit_isPoissonAlg R (sympPoissonMonad R) hR hM⟩

end Part2

section Part3

private theorem badLie_isLie : IsLieStructure (evalAtUnit intRing (badLieMonad intRing)) := by
  have hneg : ∀ a : Int, Int.neg a = -a := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x₁ x₂ y => ?_, fun r x y => ?_, fun x y₁ y₂ => ?_, fun r x y => ?_⟩
    · dsimp [evalAtUnit, badLieMonad, quadMod, unitMod, intRing]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      dsimp only
      simp only [hneg]
      rw [Int.add_mul, Int.add_mul, Int.neg_add, Int.add_assoc, ← Int.add_assoc (x₂.1 * y.2.1),
          Int.add_comm (x₂.1 * y.2.1) (-(x₁.2.1 * y.1)), Int.add_assoc (-(x₁.2.1 * y.1)),
          ← Int.add_assoc]
    · dsimp [evalAtUnit, badLieMonad, quadMod, unitMod, intRing]
      refine Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm
        (Prod.ext (Int.mul_zero r).symm ?_))
      dsimp only
      simp only [hneg]
      rw [Int.mul_add, Int.mul_neg, Int.mul_assoc, Int.mul_assoc]
    · dsimp [evalAtUnit, badLieMonad, quadMod, unitMod, intRing]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      dsimp only
      simp only [hneg]
      rw [Int.mul_add, Int.mul_add, Int.neg_add, Int.add_assoc, ← Int.add_assoc (x.1 * y₂.2.1),
          Int.add_comm (x.1 * y₂.2.1) (-(x.2.1 * y₁.1)), Int.add_assoc (-(x.2.1 * y₁.1)),
          ← Int.add_assoc]
    · dsimp [evalAtUnit, badLieMonad, quadMod, unitMod, intRing]
      refine Prod.ext (Int.mul_zero r).symm (Prod.ext (Int.mul_zero r).symm
        (Prod.ext (Int.mul_zero r).symm ?_))
      dsimp only
      simp only [hneg]
      rw [Int.mul_add, Int.mul_neg, ← Int.mul_assoc x.1 r, Int.mul_comm x.1 r, Int.mul_assoc,
          ← Int.mul_assoc x.2.1 r, Int.mul_comm x.2.1 r, Int.mul_assoc]
  · intro x
    dsimp [evalAtUnit, badLieMonad, quadMod, unitMod, intRing]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    dsimp only
    simp only [hneg]
    rw [Int.mul_comm x.2.1 x.1, Int.add_right_neg]
  · intro x y z
    dsimp [evalAtUnit, badLieMonad, quadMod, unitMod, intRing]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    dsimp only
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero]
    rfl

private theorem badLie_not_poisson :
    ¬ IsPoissonAlg (evalAtUnit intRing (badLieMonad intRing)) := by
  intro hP
  have hL := hP.leibniz (0, 1, 0, 0) (1, 0, 0, 0) (1, 0, 0, 0)
  cases hL

private theorem proof_part3 : part3_witnesses := by
  refine ⟨rfl, ?_, badLie_isLie, badLie_not_poisson⟩
  intro h
  cases h

end Part3

end OMA.S_mo_381033

theorem OMA.solution : type_of% @OMA.S_mo_381033.main :=
  ⟨OMA.S_mo_381033.proof_part1, OMA.S_mo_381033.proof_part2, OMA.S_mo_381033.proof_part3⟩
