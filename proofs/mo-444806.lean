import OMAStatements.S_mo_444806

open CategoryTheory
open scoped TensorProduct
open OMA.S_mo_444806

namespace OMA.P_mo_444806

noncomputable def grassmannProj (q : ℕ) : Grassmann q →ₐ[ℝ] Grassmann 0 :=
  ExteriorAlgebra.lift ℝ ⟨0, by intro x; simp⟩

noncomputable def grassmannIncl (q : ℕ) : Grassmann 0 →ₐ[ℝ] Grassmann q :=
  ExteriorAlgebra.lift ℝ ⟨0, by intro x; simp⟩

lemma grassmannParity_zero : grassmannParity 0 = AlgHom.id ℝ (Grassmann 0) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim v 0
  rw [hv]
  change grassmannParity 0 (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)) =
    ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)
  rw [map_zero, map_zero]

lemma grassmannProj_comp_incl (q : ℕ) :
    (grassmannProj q).comp (grassmannIncl q) = AlgHom.id ℝ (Grassmann 0) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim v 0
  rw [hv]
  change grassmannProj q (grassmannIncl q (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ))) =
    ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)
  rw [map_zero, map_zero, map_zero]

lemma grassmannProj_comp_parity (q : ℕ) :
    (grassmannProj q).comp (grassmannParity q) = grassmannProj q := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  simp [grassmannProj, grassmannParity]

lemma grassmannParity_comp_incl (q : ℕ) :
    (grassmannParity q).comp (grassmannIncl q) = grassmannIncl q := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim v 0
  rw [hv]
  change grassmannParity q (grassmannIncl q (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ))) =
    grassmannIncl q (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ))
  rw [map_zero, map_zero, map_zero]

abbrev reduceObj (X : FormalChart false) : FormalChart true :=
  ⟨X.dim, 0, X.weil, fun _ => rfl⟩

lemma parity_eq_id_of_oddDim_zero {p : Bool} (X : FormalChart p) (h : X.oddDim = 0) :
    X.parity = AlgHom.id ℝ X.functions := by
  cases X with
  | mk dim oddDim weil even_if_required =>
    subst h
    dsimp [FormalChart.parity]
    rw [grassmannParity_zero]
    exact Algebra.TensorProduct.map_id

lemma parity_eq_id_true (Y : FormalChart true) : Y.parity = AlgHom.id ℝ Y.functions :=
  parity_eq_id_of_oddDim_zero Y (Y.even_if_required rfl)

noncomputable def chartProj (X : FormalChart false) :
    X.functions →ₐ[ℝ] (reduceObj X).functions :=
  Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
    (grassmannProj X.oddDim)

noncomputable def chartIncl (X : FormalChart false) :
    (reduceObj X).functions →ₐ[ℝ] X.functions :=
  Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
    (grassmannIncl X.oddDim)

lemma chartProj_comp_chartIncl (X : FormalChart false) :
    (chartProj X).comp (chartIncl X) = AlgHom.id ℝ (reduceObj X).functions := by
  dsimp [chartProj, chartIncl]
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, grassmannProj_comp_incl]
  exact Algebra.TensorProduct.map_id

lemma chartProj_comp_parity (X : FormalChart false) :
    (chartProj X).comp X.parity = chartProj X := by
  dsimp [chartProj, FormalChart.parity]
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, grassmannProj_comp_parity]

lemma parity_comp_chartIncl (X : FormalChart false) :
    X.parity.comp (chartIncl X) = chartIncl X := by
  dsimp [chartIncl, FormalChart.parity]
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, grassmannParity_comp_incl]

lemma algHom_comp_chartIncl_chartProj {X : FormalChart false} {q : Bool} {Y : FormalChart q}
    (f : X.functions →ₐ[ℝ] Y.functions) (hf : f.comp X.parity = f) :
    f.comp ((chartIncl X).comp (chartProj X)) = f := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    simp [chartIncl, chartProj, Algebra.TensorProduct.map_tmul]
  · apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hfx : f (X.parity (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)) =
        f (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) := by
      simpa using congrArg (fun g => g (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)) hf
    have h2 : (2 : ℝ) • f (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) = 0 := by
      rw [two_smul]
      nth_rw 2 [← hfx]
      have hadd : f (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) +
          f (X.parity (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)) =
          f ((1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) + X.parity (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)) :=
        (f.map_add' _ _).symm
      have hpar : X.parity (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) =
          1 ⊗ₜ[ℝ] (-(ExteriorAlgebra.ι ℝ v)) := by
        simp [FormalChart.parity, grassmannParity]
      have hfz : f 0 = 0 := f.map_zero'
      rw [hadd, hpar, ← TensorProduct.tmul_add, add_neg_cancel, TensorProduct.tmul_zero, hfz]
    have h0 : f (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by norm_num)
    change f ((chartIncl X) ((chartProj X) (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v))) =
      f (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)
    rw [h0, chartProj, Algebra.TensorProduct.map_tmul]
    have hgp : grassmannProj X.oddDim (ExteriorAlgebra.ι ℝ v) = 0 := by
      simp [grassmannProj]
    have hiz : (chartIncl X) 0 = 0 := (chartIncl X).map_zero'
    have hfz : f 0 = 0 := f.map_zero'
    rw [hgp, TensorProduct.tmul_zero, hiz, hfz]

noncomputable def reduce : FormalChart false ⥤ FormalChart true where
  obj := reduceObj
  map {X Y} f :=
    ⟨(chartProj X).comp (f.val.comp (chartIncl Y)), by
      rw [parity_eq_id_true, parity_eq_id_true, AlgHom.id_comp, AlgHom.comp_id]⟩
  map_id X := Subtype.ext (by
    change (chartProj X).comp ((AlgHom.id ℝ X.functions).comp (chartIncl X)) =
      AlgHom.id ℝ (reduceObj X).functions
    rw [AlgHom.id_comp, chartProj_comp_chartIncl])
  map_comp {X Y Z} f g := Subtype.ext (by
    dsimp
    have hpf : ((chartProj X).comp f.val).comp Y.parity = (chartProj X).comp f.val := by
      rw [AlgHom.comp_assoc, ← f.property, ← AlgHom.comp_assoc, chartProj_comp_parity]
    have hkey := algHom_comp_chartIncl_chartProj ((chartProj X).comp f.val) hpf
    calc
      (chartProj X).comp ((f.val.comp g.val).comp (chartIncl Z))
          = ((chartProj X).comp f.val).comp (g.val.comp (chartIncl Z)) := by
            simp [AlgHom.comp_assoc]
      _ = (((chartProj X).comp f.val).comp ((chartIncl Y).comp (chartProj Y))).comp
            (g.val.comp (chartIncl Z)) := by
            rw [hkey]
      _ = ((chartProj X).comp (f.val.comp (chartIncl Y))).comp
            ((chartProj Y).comp (g.val.comp (chartIncl Z))) := by
            simp [AlgHom.comp_assoc])

lemma reduce_map_openInclusion (X : FormalChart false) (c : OpenChart X.dim) :
    reduce.map (X.openInclusion c) = (reduceObj X).openInclusion c := by
  apply Subtype.ext
  change (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
      (grassmannProj X.oddDim)).comp
    ((Algebra.TensorProduct.map
        (Algebra.TensorProduct.map c.pullback (AlgHom.id ℝ X.weil.carrier))
        (AlgHom.id ℝ (Grassmann X.oddDim))).comp
      (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
        (grassmannIncl X.oddDim))) =
    Algebra.TensorProduct.map
      (Algebra.TensorProduct.map c.pullback (AlgHom.id ℝ X.weil.carrier))
      (AlgHom.id ℝ (Grassmann 0))
  rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
  rw [AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp, grassmannProj_comp_incl]

noncomputable def inclToReduce (X : FormalChart false) :
    X ⟶ includeOrdinary.obj (reduceObj X) :=
  ⟨chartIncl X, by
    change X.parity.comp (chartIncl X) = (chartIncl X).comp (reduceObj X).parity
    rw [parity_comp_chartIncl, parity_eq_id_true, AlgHom.comp_id]⟩

lemma reduce_map_inclToReduce (X : FormalChart false) :
    reduce.map (inclToReduce X) = 𝟙 (reduceObj X) := by
  apply Subtype.ext
  change (chartProj X).comp ((chartIncl X).comp (chartIncl (includeOrdinary.obj (reduceObj X)))) =
    AlgHom.id ℝ (reduceObj X).functions
  have h1 : (chartIncl X).comp (chartIncl (includeOrdinary.obj (reduceObj X))) =
      chartIncl X := by
    change (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
        (grassmannIncl X.oddDim)).comp
      (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
        (grassmannIncl 0)) =
      Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier))
        (grassmannIncl X.oddDim)
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    congr 1
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv]
    change grassmannIncl X.oddDim (grassmannIncl 0 (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ))) =
      grassmannIncl X.oddDim (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ))
    rw [map_zero, map_zero]
  rw [h1]
  exact chartProj_comp_chartIncl X

lemma reduce_map_includeOrdinary_zero {d₁ d₂ : ℕ} {w₁ w₂ : Weil}
    {h₁ : true = true → 0 = 0} {h₂ : true = true → 0 = 0}
    (f : (⟨d₁, 0, w₁, h₁⟩ : FormalChart true) ⟶ ⟨d₂, 0, w₂, h₂⟩) :
    (reduce.map (includeOrdinary.map f) :
      (⟨d₁, 0, w₁, h₁⟩ : FormalChart true) ⟶ ⟨d₂, 0, w₂, h₂⟩) = f := by
  apply Subtype.ext
  let fv : (SmoothFunctions d₂ ⊗[ℝ] w₂.carrier) ⊗[ℝ] Grassmann 0 →ₐ[ℝ]
      (SmoothFunctions d₁ ⊗[ℝ] w₁.carrier) ⊗[ℝ] Grassmann 0 := f.val
  change (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions d₁ ⊗[ℝ] w₁.carrier))
      (grassmannProj 0)).comp
      (fv.comp (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions d₂ ⊗[ℝ] w₂.carrier))
        (grassmannIncl 0))) = fv
  have hp : (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions d₁ ⊗[ℝ] w₁.carrier))
      (grassmannProj 0)) = AlgHom.id ℝ _ := by
    have hgp : grassmannProj 0 = AlgHom.id ℝ (Grassmann 0) := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv]
      change grassmannProj 0 (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)) =
        ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)
      rw [map_zero, map_zero]
    rw [hgp]
    exact Algebra.TensorProduct.map_id
  have hi : (Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions d₂ ⊗[ℝ] w₂.carrier))
      (grassmannIncl 0)) = AlgHom.id ℝ _ := by
    have hgi : grassmannIncl 0 = AlgHom.id ℝ (Grassmann 0) := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv]
      change grassmannIncl 0 (ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)) =
        ExteriorAlgebra.ι ℝ (0 : Fin 0 → ℝ)
      rw [map_zero, map_zero]
    rw [hgi]
    exact Algebra.TensorProduct.map_id
  rw [hp, hi, AlgHom.id_comp, AlgHom.comp_id]

lemma reduce_map_inclToReduce_comp_zero (X : FormalChart false) {d : ℕ} {w : Weil}
    {hq : true = true → 0 = 0}
    (f : reduce.obj X ⟶ ⟨d, 0, w, hq⟩) :
    (reduce.map (inclToReduce X ≫ includeOrdinary.map f)).val = f.val := by
  rw [Functor.map_comp]
  have h1 : (reduce.map (inclToReduce X)).val = AlgHom.id ℝ (reduce.obj X).functions :=
    congrArg Subtype.val (reduce_map_inclToReduce X)
  have h2 : (reduce.map (includeOrdinary.map f)).val = f.val :=
    congrArg Subtype.val (reduce_map_includeOrdinary_zero f)
  change (reduce.map (inclToReduce X)).val.comp (reduce.map (includeOrdinary.map f)).val = f.val
  rw [h1, h2]
  exact AlgHom.id_comp f.val

noncomputable def adjIncludeReduce : includeOrdinary ⊣ reduce :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun f =>
            let fv : X.functions →ₐ[ℝ] Y.functions := f.val
            ⟨fv.comp (chartIncl X), by
              rw [parity_eq_id_true, parity_eq_id_true, AlgHom.id_comp, AlgHom.comp_id]⟩
          invFun := fun g =>
            let gv : (reduceObj X).functions →ₐ[ℝ] Y.functions := g.val
            ⟨gv.comp (chartProj X), by
              change Y.parity.comp (gv.comp (chartProj X)) =
                (gv.comp (chartProj X)).comp X.parity
              rw [parity_eq_id_true, AlgHom.id_comp, AlgHom.comp_assoc, chartProj_comp_parity]⟩
          left_inv := fun f => Subtype.ext (by
            let fv : X.functions →ₐ[ℝ] Y.functions := f.val
            change (fv.comp (chartIncl X)).comp (chartProj X) = fv
            have hf : fv.comp X.parity = fv := by
              have hprop : Y.parity.comp fv = fv.comp X.parity := f.property
              rw [parity_eq_id_true, AlgHom.id_comp] at hprop
              exact hprop.symm
            rw [AlgHom.comp_assoc]
            exact algHom_comp_chartIncl_chartProj fv hf)
          right_inv := fun g => Subtype.ext (by
            let gv : (reduceObj X).functions →ₐ[ℝ] Y.functions := g.val
            change (gv.comp (chartProj X)).comp (chartIncl X) = gv
            rw [AlgHom.comp_assoc, chartProj_comp_chartIncl, AlgHom.comp_id]) }
      homEquiv_naturality_left_symm := fun {Y' Y X} h g => Subtype.ext (by
        let hv : Y.functions →ₐ[ℝ] Y'.functions := h.val
        let gv : (reduceObj X).functions →ₐ[ℝ] Y.functions := g.val
        change (hv.comp gv).comp (chartProj X) = hv.comp (gv.comp (chartProj X))
        exact (AlgHom.comp_assoc hv gv (chartProj X)).symm)
      homEquiv_naturality_right := fun {Y X X'} f k => Subtype.ext (by
        let fv : X.functions →ₐ[ℝ] Y.functions := f.val
        let kv : X'.functions →ₐ[ℝ] X.functions := k.val
        change (fv.comp kv).comp (chartIncl X') =
          (fv.comp (chartIncl X)).comp ((chartProj X).comp (kv.comp (chartIncl X')))
        have hf : fv.comp X.parity = fv := by
          have hprop : Y.parity.comp fv = fv.comp X.parity := f.property
          rw [parity_eq_id_true, AlgHom.id_comp] at hprop
          exact hprop.symm
        have hkey := algHom_comp_chartIncl_chartProj fv hf
        calc
          (fv.comp kv).comp (chartIncl X')
              = fv.comp (kv.comp (chartIncl X')) := by
                simp [AlgHom.comp_assoc]
          _ = (fv.comp ((chartIncl X).comp (chartProj X))).comp
                (kv.comp (chartIncl X')) := by
                rw [hkey]
          _ = (fv.comp (chartIncl X)).comp
                ((chartProj X).comp (kv.comp (chartIncl X'))) := by
                simp [AlgHom.comp_assoc]) }

def chartPrecoverage (p : Bool) : Precoverage (FormalChart p) where
  coverings X := {R | ∃ U : Set (OpenChart X.dim), OpenChart.IsGoodCover U ∧
    R = Presieve.ofArrows (fun _ : U => X) (fun c => X.openInclusion c.val)}

lemma chartTopology_eq (p : Bool) :
    chartTopology p = (chartPrecoverage p).toGrothendieck := rfl

lemma includeOrdinary_isCocontinuous :
    includeOrdinary.IsCocontinuous (chartTopology true) (chartTopology false) := by
  constructor
  intro Y S hS
  have hgen : ∀ (Z : FormalChart false) (T : Sieve Z),
      T ∈ chartTopology false Z →
      ∀ (Y : FormalChart true) (f : includeOrdinary.obj Y ⟶ Z),
        (T.pullback f).functorPullback includeOrdinary ∈ chartTopology true Y := by
    intro Z T hT
    rw [chartTopology_eq, Precoverage.mem_toGrothendieck_iff] at hT
    induction hT with
    | of Z R hR =>
      intro Y f
      rcases hR with ⟨U, hU, rfl⟩
      let R' : Presieve (reduce.obj Z) :=
        Presieve.ofArrows (fun _ : U => reduce.obj Z) (fun c => (reduce.obj Z).openInclusion c.val)
      have hR' : R' ∈ chartPrecoverage true (reduce.obj Z) := ⟨U, hU, rfl⟩
      have hT' : (Sieve.generate R').pullback (adjIncludeReduce.homEquiv Y Z f) ∈
          chartTopology true Y :=
        (chartTopology true).pullback_stable _ (Precoverage.generate_mem_toGrothendieck hR')
      refine (chartTopology true).superset_covering ?_ hT'
      intro Y' u hu
      rcases hu with ⟨W, h, g, hg, heq⟩
      cases hg with
      | mk c =>
        refine ⟨Z, (adjIncludeReduce.homEquiv Y' Z).symm h, Z.openInclusion c.val,
          Presieve.ofArrows.mk c, ?_⟩
        have hopen : (reduce.obj Z).openInclusion c.val = reduce.map (Z.openInclusion c.val) :=
          (reduce_map_openInclusion Z c.val).symm
        calc
          (adjIncludeReduce.homEquiv Y' Z).symm h ≫ Z.openInclusion c.val
              = (adjIncludeReduce.homEquiv Y' Z).symm (h ≫ reduce.map (Z.openInclusion c.val)) := by
                rw [← Adjunction.homEquiv_naturality_right_symm]
          _ = (adjIncludeReduce.homEquiv Y' Z).symm (u ≫ adjIncludeReduce.homEquiv Y Z f) := by
                rw [← hopen, heq]
          _ = includeOrdinary.map u ≫ f := by
                rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    | top Z =>
      intro Y f
      exact (chartTopology true).top_mem Y
    | pullback Z T _ W g ih =>
      intro Y f
      simpa [Sieve.pullback_comp] using ih Y (f ≫ g)
    | transitive Z T R _ _ ihT ihR =>
      intro Y f
      refine (chartTopology true).transitive (ihT Y f) _ ?_
      intro Y' u hu
      have h := ihR hu Y' (𝟙 (includeOrdinary.obj Y'))
      simpa [Sieve.functorPullback_pullback, Sieve.pullback_comp] using h
  simpa using hgen (includeOrdinary.obj Y) S hS Y (𝟙 (includeOrdinary.obj Y))

lemma reduce_isContinuous :
    reduce.IsContinuous (chartTopology false) (chartTopology true) := by
  haveI : includeOrdinary.IsCocontinuous (chartTopology true) (chartTopology false) :=
    includeOrdinary_isCocontinuous
  exact adjIncludeReduce.isContinuous_of_isCocontinuous
    (chartTopology true) (chartTopology false)

lemma reduce_isCocontinuous :
    reduce.IsCocontinuous (chartTopology false) (chartTopology true) := by
  constructor
  intro X S hS
  have hgen : ∀ (Z : FormalChart true) (T : Sieve Z),
      T ∈ chartTopology true Z →
      ∀ (X : FormalChart false) (f : reduce.obj X ⟶ Z),
        (T.pullback f).functorPullback reduce ∈ chartTopology false X := by
    intro Z T hT
    rw [chartTopology_eq, Precoverage.mem_toGrothendieck_iff] at hT
    induction hT with
    | of Z R hR =>
      intro X f
      rcases hR with ⟨U, hU, rfl⟩
      cases Z with
      | mk d q w hq =>
        have hq0 : q = 0 := hq rfl
        subst hq0
        let Z0 : FormalChart true := ⟨d, 0, w, hq⟩
        let R' : Presieve (includeOrdinary.obj Z0) :=
          Presieve.ofArrows (fun _ : U => includeOrdinary.obj Z0)
            (fun c => (includeOrdinary.obj Z0).openInclusion c.val)
        have hR' : R' ∈ chartPrecoverage false (includeOrdinary.obj Z0) := ⟨U, hU, rfl⟩
        let ftilde : X ⟶ includeOrdinary.obj Z0 := inclToReduce X ≫ includeOrdinary.map f
        have hT' : (Sieve.generate R').pullback ftilde ∈ chartTopology false X :=
          (chartTopology false).pullback_stable _ (Precoverage.generate_mem_toGrothendieck hR')
        refine (chartTopology false).superset_covering ?_ hT'
        intro X' u hu
        rcases hu with ⟨W, h, g, hg, heq⟩
        cases hg with
        | mk c =>
          have hgoal : (reduce.map h : reduce.obj X' ⟶ Z0) ≫ Z0.openInclusion c.val =
              reduce.map u ≫ f := by
            apply Subtype.ext
            have h1 := congrArg (fun k => (reduce.map k).val) heq
            have hopen : (reduce.map ((includeOrdinary.obj Z0).openInclusion c.val)).val =
                (Z0.openInclusion c.val).val :=
              congrArg Subtype.val (reduce_map_openInclusion (includeOrdinary.obj Z0) c.val)
            have hfmap : (reduce.map ftilde).val = f.val :=
              reduce_map_inclToReduce_comp_zero X f
            change (reduce.map h).val.comp (Z0.openInclusion c.val).val =
              (reduce.map u).val.comp f.val
            rw [← hopen, ← hfmap]
            simp only [Functor.map_comp] at h1
            exact h1
          exact ⟨Z0, reduce.map h, Z0.openInclusion c.val, Presieve.ofArrows.mk c, hgoal⟩
    | top Z =>
      intro X f
      exact (chartTopology false).top_mem X
    | pullback Z T _ W g ih =>
      intro X f
      simpa [Sieve.pullback_comp] using ih X (f ≫ g)
    | transitive Z T R _ _ ihT ihR =>
      intro X f
      refine (chartTopology false).transitive (ihT X f) _ ?_
      intro X' u hu
      have h := ihR hu X' (𝟙 (reduce.obj X'))
      simpa [Sieve.functorPullback_pullback, Sieve.pullback_comp] using h
  simpa using hgen (reduce.obj X) S hS X (𝟙 (reduce.obj X))

noncomputable def ranIsoWhiskering :
    includeOrdinary.op.ran ≅
      (Functor.whiskeringLeft (FormalChart false)ᵒᵖ (FormalChart true)ᵒᵖ (Type 1)).obj reduce.op :=
  (includeOrdinary.op.ranAdjunction (Type 1)).rightAdjointUniq
    (adjIncludeReduce.op.whiskerLeft (C := Type 1))

noncomputable def discIsoPushforward :
    haveI : reduce.IsContinuous (chartTopology false) (chartTopology true) := reduce_isContinuous
    disc ≅ reduce.sheafPushforwardContinuous (Type 1) (chartTopology false) (chartTopology true) := by
  haveI : reduce.IsContinuous (chartTopology false) (chartTopology true) := reduce_isContinuous
  let e1 : disc ≅
      (sheafToPresheaf (chartTopology true) (Type 1) ⋙
        (Functor.whiskeringLeft (FormalChart false)ᵒᵖ (FormalChart true)ᵒᵖ (Type 1)).obj
          reduce.op) ⋙
        presheafToSheaf (chartTopology false) (Type 1) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ ranIsoWhiskering) _
  let e2 : sheafToPresheaf (chartTopology true) (Type 1) ⋙
      (Functor.whiskeringLeft (FormalChart false)ᵒᵖ (FormalChart true)ᵒᵖ (Type 1)).obj reduce.op ≅
      reduce.sheafPushforwardContinuous (Type 1) (chartTopology false) (chartTopology true) ⋙
        sheafToPresheaf (chartTopology false) (Type 1) :=
    (reduce.sheafPushforwardContinuousCompSheafToPresheafIso
      (Type 1) (chartTopology false) (chartTopology true)).symm
  let e3 : sheafToPresheaf (chartTopology false) (Type 1) ⋙
      presheafToSheaf (chartTopology false) (Type 1) ≅ 𝟭 SuperDubuc :=
    asIso (sheafificationAdjunction (chartTopology false) (Type 1)).counit
  exact e1 ≪≫ Functor.isoWhiskerRight e2 _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ e3 ≪≫ Functor.rightUnitor _

end OMA.P_mo_444806

theorem OMA.solution : type_of% @OMA.S_mo_444806.main := by
  haveI : OMA.P_mo_444806.reduce.IsContinuous (chartTopology false) (chartTopology true) :=
    OMA.P_mo_444806.reduce_isContinuous
  haveI : OMA.P_mo_444806.reduce.IsCocontinuous (chartTopology false) (chartTopology true) :=
    OMA.P_mo_444806.reduce_isCocontinuous
  refine ⟨OMA.P_mo_444806.reduce.sheafPushforwardCocontinuous
    (Type 1) (chartTopology false) (chartTopology true), ⟨?_⟩⟩
  exact (OMA.P_mo_444806.reduce.sheafAdjunctionCocontinuous
    (Type 1) (chartTopology false) (chartTopology true)).ofNatIsoLeft
    OMA.P_mo_444806.discIsoPushforward.symm
