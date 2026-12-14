import OMAStatements.S_mo_321968

/-
Crux. For every universe u and simplicial sets E B : SSet.{u}, let p : E ⟶ B
have the right lifting property for every horn inclusion, and suppose
for each n : ℕ and f g : Δ[n] ⟶ E, if H : Δ[n] ⊗ Δ[1] ⟶ E has
ends f and g, ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ f and
H ≫ p = fst _ _ ≫ f ≫ p, then f = g.
For every n : ℕ, k : Fin (n+2), a : Λ[n+1,k] ⟶ Sing |E| and
b : Δ[n+1] ⟶ Sing |B| with a ≫ Sing |p| = Λ[n+1,k].ι ≫ b,
there exists l : Δ[n+1] ⟶ Sing |E| with Λ[n+1,k].ι ≫ l = a
and l ≫ Sing |p| = b.
Finite chart transport checked in scratch/Utest.py.

Proof guide
The theorem realizeMin proves the crux. Transport along a simplicial
homotopy is monic by induction on dimension using minimality and a
relative prism filler. Extending the reverse lift along that monomorphism
gives the inverse. Contracting the base simplex gives minChart.

The graph of each simplex is monic. Applying realizePB to the graph
and realizing products with simplices gives geoChart. The lemma
compactSlides pulls these charts back to compact Hausdorff parameter
spaces. It inducts on the maximum cell dimension in the image.
Near lower cells, radial projection on each top cell fixes its boundary.
The lemma cellTest checks continuity across the attaching maps.
The invariant Reached in advance and traverse keeps the lift fixed
at every parameter where the path is constant.

The lemma fiberDetection uses realizeMin to restrict weak equivalences
over minimal fibrations. Then minimalDescent applies this to the two
pieces of the glued fibration. The final step uses mapping path
comparisons for the vertical maps of the cube.
-/

universe u v

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

private theorem lifTPul {C : Type u} [Category.{v} C]
    {X' X Y' Y U V : C} {a : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {b : Y' ⟶ Y} (h : IsPullback a p' p b)
    {i : U ⟶ V} [HasLiftingProperty i p'] {s : U ⟶ X} {t : V ⟶ Y'}
    (sq : CommSq s i p (t ≫ b)) : sq.HasLift := by
  have hst : s ≫ p = (i ≫ t) ≫ b := by rw [Category.assoc, sq.w]
  have sq' : CommSq (h.lift s (i ≫ t) hst) i p' t :=
    ⟨h.lift_snd _ _ _⟩
  exact CommSq.HasLift.mk'
    { l := sq'.lift ≫ a
      fac_left := by rw [← Category.assoc, sq'.fac_left, h.lift_fst]
      fac_right := by rw [Category.assoc, h.w, ← Category.assoc, sq'.fac_right] }

private theorem facSTPus {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D}
    (h : IsPushout f g j k) {n : ℕ} (t : Δ[n] ⟶ D) :
    (∃ b : Δ[n] ⟶ B, b ≫ j = t) ∨ (∃ c : Δ[n] ⟶ C, c ≫ k = t) := by
  let N := Opposite.op ⦋n⦌
  have hN : IsPushout (f.app N) (g.app N) (j.app N) (k.app N) :=
    h.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj N)
  rcases Types.eq_or_eq_of_isPushout hN (SSet.yonedaEquiv t) with ⟨b, hb⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨SSet.yonedaEquiv.symm b, ?_⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm hb).trans (Equiv.symm_apply_apply _ _)
  · refine Or.inr ⟨SSet.yonedaEquiv.symm c, ?_⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm hc).trans (Equiv.symm_apply_apply _ _)

private theorem fibrationOfCartesianPushout {A B C D B' C' D' : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D}
    {j' : B' ⟶ D'} {k' : C' ⟶ D'} {pB : B' ⟶ B} {pC : C' ⟶ C}
    {pD : D' ⟶ D} [Fibration pB] [Fibration pC]
    (h : IsPushout f g j k) (hB : IsPullback j' pB pD j)
    (hC : IsPullback k' pC pD k) : Fibration pD := by
  classical
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k₀⟩⟩ := hi
  constructor
  intro s t sq
  rcases facSTPus h t with ⟨b, rfl⟩ | ⟨c, rfl⟩
  · exact lifTPul hB sq
  · exact lifTPul hC sq

private theorem simPOCFib
    {A B C D A' B' C' D' : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D} [Mono f]
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {j' : B' ⟶ D'} {k' : C' ⟶ D'}
    {pA : A' ⟶ A} {pB : B' ⟶ B} {pC : C' ⟶ C} {pD : D' ⟶ D}
    [Fibration pB] [Fibration pC]
    (h : IsPushout f g j k) (h' : IsPushout f' g' j' k')
    (hf : IsPullback f' pA pB f) (hg : IsPullback g' pA pC g)
    (hj : CommSq j' pB pD j) (hk : CommSq k' pC pD k) :
    IsPullback j' pB pD j ∧ IsPullback k' pC pD k ∧ Fibration pD := by
  obtain ⟨hB, hC⟩ := (Adhesive.van_kampen h _ _ _ _ _ _ _ _ hf hg hj hk h'.toCommSq).mp h'
  exact ⟨hB, hC, fibrationOfCartesianPushout h hB hC⟩

-- The representative subcomplex is constructed before the retraction.
private theorem equDOOFac {S : SSet} {n : ℕ}
    {i j : Fin (n + 1)} {x y : S _⦋n⦌} (hij : i ≤ j)
    (h : ∀ k, S.δ k (S.σ i x) = S.δ k (S.σ j y)) :
    S.σ i x = S.σ j y := by
  rcases hij.eq_or_lt with rfl | hij
  · exact congrArg (S.σ i) (by simpa using h i.castSucc)
  cases n with
  | zero => exact False.elim (by omega)
  | succ n =>
    have hj : j ≠ 0 := Fin.ne_zero_of_lt hij
    have hi : i ≠ Fin.last (n + 1) := Fin.ne_last_of_lt hij
    obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    let j' := j.pred hj
    have hj' : j'.succ = j := Fin.succ_pred j hj
    rw [← hj'] at h ⊢
    have hij' : i' ≤ j' := by
      have hval : i'.val < j'.val + 1 := by
        simpa [← hj'] using (Fin.lt_iff_val_lt_val.mp hij)
      omega
    have hx : x = S.σ j' (S.δ i'.castSucc y) := by
      rw [← SSet.δ_comp_σ_of_le_apply (by simpa using hij')]
      simpa using h i'.castSucc.castSucc
    have heq : S.σ i'.castSucc x = S.σ j'.succ (S.σ i' (S.δ i'.castSucc y)) := by
      rw [hx, SSet.σ_comp_σ_apply hij']
    have hy : S.σ i' (S.δ i'.castSucc y) = y := by
      have hface := h j'.succ.castSucc
      rw [heq, SSet.δ_comp_σ_self_apply, SSet.δ_comp_σ_self_apply] at hface
      exact hface
    rw [heq, hy]

private theorem equDOEFac {S : SSet} {n : ℕ} {x y : S _⦋n + 1⦌}
    (hx : x ∈ S.degenerate (n + 1)) (hy : y ∈ S.degenerate (n + 1))
    (h : ∀ k, S.δ k x = S.δ k y) : x = y := by
  simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hx hy
  obtain ⟨i, x, rfl⟩ := hx
  obtain ⟨j, y, rfl⟩ := hy
  rcases le_total i j with hle | hle
  · exact equDOOFac hle h
  · exact (equDOOFac hle (fun k => (h k).symm)).symm

open Opposite

private def BouIns {E : SSet} (M : E.Subcomplex)
    (n : ℕ) (x : E _⦋n⦌) : Prop :=
  match n, x with
  | 0, _ => True
  | n + 1, x => ∀ i, E.δ i x ∈ M.obj (op ⦋n⦌)

private theorem degOEOEpi {E : SSet} {m n : ℕ} (x : E _⦋n⦌)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) [Epi θ] :
    E.map θ.op x ∈ E.degenerate m ∨ ∃ h : m = n, (h ▸ E.map θ.op x) = x := by
  rcases (SimplexCategory.le_of_epi θ).eq_or_lt with h | h
  · subst m
    right
    exact ⟨rfl, by simp [SimplexCategory.eq_id_of_epi θ]⟩
  · exact Or.inl ⟨n, h, θ, ⟨x, rfl⟩⟩

private theorem memAUDeg {E : SSet} {M : E.Subcomplex}
    {n : ℕ} {x : E _⦋n⦌} (hx : BouIns M n x)
    {m : ℕ} {y : E _⦋m⦌} (hy : y ∈ (M ⊔ SSet.Subcomplex.ofSimplex x).obj (op ⦋m⦌))
    (hyM : y ∉ M.obj (op ⦋m⦌)) :
    ∃ (θ : ⦋m⦌ ⟶ ⦋n⦌), Epi θ ∧ E.map θ.op x = y := by
  have hy' : y ∈ (SSet.Subcomplex.ofSimplex x).obj (op ⦋m⦌) :=
    Or.resolve_left (show y ∈ M.obj (op ⦋m⦌) ∨
      y ∈ (SSet.Subcomplex.ofSimplex x).obj (op ⦋m⦌) from hy) hyM
  obtain ⟨θ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff x y).mp hy'
  refine ⟨θ, ?_, rfl⟩
  rw [SimplexCategory.epi_iff_surjective]
  cases n with
  | zero =>
    intro j
    refine ⟨0, ?_⟩
    exact Subsingleton.elim (α := Fin 1) _ _
  | succ n =>
    by_contra hθ
    obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hθ
    apply hyM
    rw [op_comp, Functor.map_comp]
    exact M.map θ'.op (hx i)

private theorem degISOFac {E : SSet} {M : E.Subcomplex}
    {n : ℕ} {x : E _⦋n⦌} (hx : x ∈ E.degenerate n) (hM : BouIns M n x) :
    x ∈ M.obj (op ⦋n⦌) := by
  cases n with
  | zero => simp at hx
  | succ n =>
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, y, rfl⟩ := hx
    have hy : y ∈ M.obj (op ⦋n⦌) := by
      simpa using hM i.castSucc
    exact M.map (SimplexCategory.σ i).op hy

private theorem eIDASFac {E : SSet} {R : (n : ℕ) → E _⦋n⦌ → E _⦋n⦌ → Prop}
    (hfaces : ∀ {n x y}, R (n + 1) x y → ∀ i, E.δ i x = E.δ i y)
    {n : ℕ} {x y : E _⦋n⦌} (hx : x ∈ E.degenerate n) (hy : y ∈ E.degenerate n)
    (h : R n x y) : x = y := by
  cases n with
  | zero => simp at hx
  | succ n => exact equDOEFac hx hy (hfaces h)

private def SepRep {E : SSet}
    (R : (n : ℕ) → E _⦋n⦌ → E _⦋n⦌ → Prop) (M : E.Subcomplex) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃x y : E _⦋n⦌⦄, x ∈ M.obj (op ⦋n⦌) →
    (y ∈ M.obj (op ⦋n⦌) ∨ y ∈ E.degenerate n) → R n x y → x = y

private theorem adjRep {E : SSet} {R : (n : ℕ) → E _⦋n⦌ → E _⦋n⦌ → Prop}
    (hsym : ∀ {n x y}, R n x y → R n y x)
    (hfaces : ∀ {n x y}, R (n + 1) x y → ∀ i, E.δ i x = E.δ i y)
    {M : E.Subcomplex} (hM : SepRep R M)
    {n : ℕ} {x : E _⦋n⦌} (hx : BouIns M n x)
    (hnew : ∀ y ∈ M.obj (op ⦋n⦌), ¬ R n x y) :
    SepRep R (M ⊔ SSet.Subcomplex.ofSimplex x) := by
  classical
  have hnew' (y : E _⦋n⦌) (hy : y ∈ E.degenerate n) : ¬ R n x y := by
    intro h
    apply hnew y (degISOFac hy ?_) h
    cases n with
    | zero => trivial
    | succ n =>
      intro i
      rw [← hfaces h i]
      exact hx i
  have classify {m : ℕ} {y : E _⦋m⦌}
      (hy : y ∈ (M ⊔ SSet.Subcomplex.ofSimplex x).obj (op ⦋m⦌)) :
      (y ∈ M.obj (op ⦋m⦌) ∨ y ∈ E.degenerate m) ∨ ∃ h : m = n, (h ▸ y) = x := by
    by_cases h : y ∈ M.obj (op ⦋m⦌)
    · exact Or.inl (Or.inl h)
    · obtain ⟨θ, hθ, rfl⟩ := memAUDeg hx hy h
      exact (degOEOEpi x θ).imp Or.inr id
  intro m y z hy hz h
  have hz' : (z ∈ M.obj (op ⦋m⦌) ∨ z ∈ E.degenerate m) ∨ ∃ e : m = n, (e ▸ z) = x :=
    hz.elim classify (fun hd => Or.inl (Or.inr hd))
  rcases classify hy with (hy | hy) | ⟨e, hy⟩
  · rcases hz' with hz | ⟨e, hz⟩
    · exact hM hy hz h
    · subst m
      change z = x at hz
      subst z
      exact (hnew y hy (hsym h)).elim
  · rcases hz' with (hz | hz) | ⟨e, hz⟩
    · exact (hM hz (Or.inr hy) (hsym h)).symm
    · exact eIDASFac hfaces hy hz h
    · subst m
      change z = x at hz
      subst z
      exact (hnew' y hy (hsym h)).elim
  · subst m
    change y = x at hy
    subst y
    rcases hz' with (hz | hz) | ⟨_, rfl⟩
    · exact (hnew z hz h).elim
    · exact (hnew' z hz h).elim
    · rfl

private theorem repOSub {E : SSet}
    {R : (n : ℕ) → E _⦋n⦌ → E _⦋n⦌ → Prop}
    (hrefl : ∀ n (x : E _⦋n⦌), R n x x)
    (hsym : ∀ {n x y}, R n x y → R n y x)
    (hfaces : ∀ {n x y}, R (n + 1) x y → ∀ i, E.δ i x = E.δ i y)
    {P M₀ : E.Subcomplex} (hle : M₀ ≤ P) (hM₀ : SepRep R M₀)
    (hcover : ∀ n (x : E _⦋n⦌), x ∈ P.obj (op ⦋n⦌) → BouIns M₀ n x →
      ∃ y ∈ M₀.obj (op ⦋n⦌), R n x y) :
    ∃ M : E.Subcomplex, M ⊓ P = M₀ ∧ SepRep R M ∧
      ∀ n (x : E _⦋n⦌), BouIns M n x → ∃ y ∈ M.obj (op ⦋n⦌), R n x y := by
  classical
  let S : Set E.Subcomplex := {M | M ⊓ P ≤ M₀ ∧ SepRep R M}
  have hchain (c : Set E.Subcomplex) (hcS : c ⊆ S) (hc : IsChain (· ≤ ·) c)
      (z₀ : E.Subcomplex) (_ : z₀ ∈ c) : ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    let V := ⨆ M : c, (M : E.Subcomplex)
    have hmem {m : SimplexCategoryᵒᵖ} {x : E.obj m} (hx : x ∈ V.obj m) :
        ∃ M : c, x ∈ (M : E.Subcomplex).obj m := by
      simpa only [V, Subfunctor.iSup_obj, Set.mem_iUnion] using hx
    refine ⟨V, ⟨?_, ?_⟩, fun z hz => le_iSup (fun M : c => (M : E.Subcomplex)) ⟨z, hz⟩⟩
    · intro m x hx
      have hx' : x ∈ V.obj m ∧ x ∈ P.obj m := hx
      obtain ⟨M, hxM⟩ := hmem hx'.1
      exact (hcS M.2).1 m ⟨hxM, hx'.2⟩
    · intro n x y hx hy h
      obtain ⟨M, hxM⟩ := hmem hx
      rcases hy with hy | hy
      · obtain ⟨N, hyN⟩ := hmem hy
        rcases hc.total M.2 N.2 with hMN | hNM
        · exact (hcS N.2).2 (hMN _ hxM) (Or.inl hyN) h
        · exact (hcS M.2).2 hxM (Or.inl (hNM _ hyN)) h
      · exact (hcS M.2).2 hxM (Or.inr hy) h
  obtain ⟨M, hMle, hM⟩ :=
    zorn_le_nonempty₀ S hchain M₀ ⟨inf_le_left, hM₀⟩
  have hMP : M ⊓ P = M₀ := le_antisymm hM.prop.1 (le_inf hMle hle)
  refine ⟨M, hMP, hM.prop.2, ?_⟩
  intro n x hx
  by_contra! hnew
  have hxP : x ∉ P.obj (op ⦋n⦌) := by
    intro hxP
    have hb : BouIns M₀ n x := by
      rw [← hMP]
      cases n with
      | zero => trivial
      | succ n => exact fun i => ⟨hx i, P.map (SimplexCategory.δ i).op hxP⟩
    obtain ⟨y, hy, hxy⟩ := hcover n x hxP hb
    exact hnew y (hMle _ hy) hxy
  have hplus : M ⊔ SSet.Subcomplex.ofSimplex x ∈ S := by
    refine ⟨?_, adjRep (R := R) hsym hfaces hM.prop.2 hx hnew⟩
    rintro ⟨m⟩ y ⟨hy, hyP⟩
    induction m using SimplexCategory.rec with
    | mk m =>
      by_cases hyM : y ∈ M.obj (op ⦋m⦌)
      · exact hM.prop.1 _ ⟨hyM, hyP⟩
      · obtain ⟨θ, hθ, rfl⟩ := memAUDeg hx hy hyM
        apply (hxP ?_).elim
        rw [← SSet.Subcomplex.ofSimplex_le_iff, ← SSet.Subcomplex.ofSimplex_map_of_epi θ]
        exact (SSet.Subcomplex.ofSimplex_le_iff _ _).mpr hyP
  have hback : M ⊔ SSet.Subcomplex.ofSimplex x ≤ M := hM.le_of_ge hplus le_sup_left
  have hxM : x ∈ M.obj (op ⦋n⦌) :=
    hback _ (Or.inr (SSet.Subcomplex.mem_ofSimplex_obj x))
  exact hnew x hxM (hrefl n x)

open MonoidalCategory CartesianMonoidalCategory

-- A horn homotopy with a prescribed boundary extends over the full prism.
private theorem extAPHor {X Y E B : SSet} {i : X ⟶ Y} [Mono i]
    {p : E ⟶ B} [Fibration p] {n : ℕ} [NeZero n] (k : Fin (n + 1))
    (a : Y ⊗ (Λ[n, k] : SSet) ⟶ E) (b : X ⊗ Δ[n] ⟶ E)
    (base : Y ⊗ Δ[n] ⟶ B)
    (hab : i ▷ (Λ[n, k] : SSet) ≫ a = X ◁ Λ[n, k].ι ≫ b)
    (ha : a ≫ p = Y ◁ Λ[n, k].ι ≫ base)
    (hb : b ≫ p = i ▷ Δ[n] ≫ base) :
    ∃ h : Y ⊗ Δ[n] ⟶ E,
      Y ◁ Λ[n, k].ι ≫ h = a ∧ i ▷ Δ[n] ≫ h = b ∧ h ≫ p = base := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i Λ[n, k].ι
  haveI : HasLiftingProperty sq.ι p :=
    (SSet.anodyneExtensions_pushoutObjObjι sq (SSet.anodyneExtensions.horn_ι k)) p
      (mem_fibrations p)
  let l := sq.isPushout.desc a b hab
  have hsq : CommSq l sq.ι p base := by
    constructor
    apply sq.hom_ext
    · simpa [l] using ha
    · simpa [l] using hb
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · change ((curriedTensor SSet).obj Y).map Λ[n, k].ι ≫ hsq.lift = a
    rw [← sq.inl_ι_assoc, hsq.fac_left]
    simp [l]
  · change ((curriedTensor SSet).map i).app Δ[n] ≫ hsq.lift = b
    rw [← sq.inr_ι_assoc, hsq.fac_left]
    simp [l]

private theorem intSta (Y : SSet) :
    Y ◁ Λ[1, (0 : Fin 2)].ι = fst _ _ ≫ SSet.ι₀ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  change (x.1, x.2.1) = SSet.ι₀.app m x.1
  apply Prod.ext (SSet.ι₀_app_fst _).symm
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with
  | mk m =>
    apply SSet.stdSimplex.ext
    intro j
    have h := (SSet.mem_horn_iff 0 x.2.1).mp x.2.2
    have hj : x.2.1 j ≠ 1 := by
      intro hex
      apply h
      rw [Set.eq_univ_iff_forall]
      intro k
      fin_cases k
      · exact Or.inr rfl
      · exact Or.inl ⟨j, hex⟩
    have hz : x.2.1 j = 0 := by
      apply Fin.ext
      change (x.2.1 j).val = 0
      have hk := Fin.is_lt (x.2.1 j)
      have hval : (x.2.1 j).val ≠ 1 := fun he => hj (Fin.ext he)
      omega
    exact hz

private theorem extFHom {X Y E B : SSet} {i : X ⟶ Y} [Mono i]
    {p : E ⟶ B} [Fibration p] {f : Y ⟶ E} (K : X ⊗ Δ[1] ⟶ E)
    (h₀ : SSet.ι₀ ≫ K = i ≫ f)
    (hB : K ≫ p = fst _ _ ≫ i ≫ f ≫ p) :
    ∃ H : Y ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H = f ∧ i ▷ Δ[1] ≫ H = K ∧
      H ≫ p = fst _ _ ≫ f ≫ p := by
  obtain ⟨H, hH₀, hHX, hHB⟩ := extAPHor (p := p) 0
    (fst _ _ ≫ f) K (fst _ _ ≫ f ≫ p)
    (by rw [intSta, Category.assoc, h₀, whiskerRight_fst_assoc])
    (by simp [intSta])
    (by rw [hB, whiskerRight_fst_assoc])
  refine ⟨H, ?_, hHX, hHB⟩
  rw [intSta, Category.assoc] at hH₀
  let z : Δ[0] ⟶ (Λ[1, (0 : Fin 2)] : SSet) := SSet.horn.ι 0 1 (by simp)
  let j : Y ⟶ Y ⊗ (Λ[1, (0 : Fin 2)] : SSet) :=
    lift (𝟙 Y) (SSet.const (SSet.yonedaEquiv z))
  simpa [j] using congrArg (fun h => j ≫ h) hH₀

open MonoidalClosed

private theorem intervalδ₀ (Y : SSet) :
    Y ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst _ _ ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem intervalδ₁ (Y : SSet) :
    Y ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst _ _ ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem horPDat {X Y E B : SSet} {i : X ⟶ Y} [Mono i]
    {p : E ⟶ B} [Fibration p] {k : Fin 3}
    {l m : Δ[0] ⟶ Δ[1]} {a b : Δ[1] ⟶ (Λ[2, k] : SSet)}
    (sq : IsPushout l m a b) (H F : Y ⊗ Δ[1] ⟶ E) (K : X ⊗ Δ[2] ⟶ E) (base : Y ⟶ B)
    (hab : Y ◁ l ≫ H = Y ◁ m ≫ F)
    (hH : H ≫ p = fst _ _ ≫ base) (hF : F ≫ p = fst _ _ ≫ base)
    (hK : K ≫ p = fst _ _ ≫ i ≫ base)
    (hKa : i ▷ Δ[1] ≫ H = X ◁ a ≫ X ◁ Λ[2, k].ι ≫ K)
    (hKb : i ▷ Δ[1] ≫ F = X ◁ b ≫ X ◁ Λ[2, k].ι ≫ K) :
    ∃ T : Y ⊗ Δ[2] ⟶ E,
      (Y ◁ a ≫ Y ◁ Λ[2, k].ι) ≫ T = H ∧
      (Y ◁ b ≫ Y ◁ Λ[2, k].ι) ≫ T = F ∧
      i ▷ Δ[2] ≫ T = K ∧ T ≫ p = fst _ _ ≫ base := by
  have hY := sq.map ((curriedTensor SSet).obj Y)
  have hX := sq.map ((curriedTensor SSet).obj X)
  let J := hY.desc H F hab
  have ha : Y ◁ a ≫ J = H := hY.inl_desc _ _ _
  have hb : Y ◁ b ≫ J = F := hY.inr_desc _ _ _
  have hJK : i ▷ (Λ[2, k] : SSet) ≫ J = X ◁ Λ[2,k].ι ≫ K := by
    apply hX.hom_ext
    · change X ◁ a ≫ i ▷ (Λ[2, k] : SSet) ≫ J = _
      rwa [whisker_exchange_assoc, ha]
    · change X ◁ b ≫ i ▷ (Λ[2, k] : SSet) ≫ J = _
      rwa [whisker_exchange_assoc, hb]
  have hJB : J ≫ p = Y ◁ Λ[2, k].ι ≫ fst _ _ ≫ base := by
    apply hY.hom_ext
    · change Y ◁ a ≫ J ≫ p = _
      simpa [reassoc_of% ha] using hH
    · change Y ◁ b ≫ J ≫ p = _
      simpa [reassoc_of% hb] using hF
  obtain ⟨T, hT, hTK, hTB⟩ := extAPHor k J K (fst _ _ ≫ base)
    hJK hJB (by rwa [whiskerRight_fst_assoc])
  exact ⟨T, by rwa [Category.assoc, hT], by rwa [Category.assoc, hT], hTK, hTB⟩

private theorem triVer (Y : SSet) :
    (SSet.ι₀ ≫ Y ◁ SSet.stdSimplex.δ (1 : Fin 3) =
      SSet.ι₀ ≫ Y ◁ SSet.stdSimplex.δ (2 : Fin 3)) ∧
    (SSet.ι₀ ≫ Y ◁ SSet.stdSimplex.δ (0 : Fin 3) =
      SSet.ι₁ ≫ Y ◁ SSet.stdSimplex.δ (2 : Fin 3)) ∧
    (SSet.ι₁ ≫ Y ◁ SSet.stdSimplex.δ (0 : Fin 3) =
      SSet.ι₁ ≫ Y ◁ SSet.stdSimplex.δ (1 : Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc,
        SSet.ι₁_snd_assoc, SSet.const_comp]
      rfl

private theorem revFHom {X Y E B : SSet} {i : X ⟶ Y} [Mono i]
    {p : E ⟶ B} [Fibration p] {f g : Y ⟶ E} {H : Y ⊗ Δ[1] ⟶ E}
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g)
    (hi : i ▷ Δ[1] ≫ H = fst _ _ ≫ i ≫ f)
    (hp : H ≫ p = fst _ _ ≫ f ≫ p) :
    ∃ H' : Y ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H' = g ∧ SSet.ι₁ ≫ H' = f ∧
      i ▷ Δ[1] ≫ H' = fst _ _ ≫ i ≫ g ∧ H' ≫ p = fst _ _ ≫ g ≫ p := by
  have hig : i ≫ g = i ≫ f := by
    simpa [h₁] using congrArg (fun t => SSet.ι₁ ≫ t) hi
  have hpg : g ≫ p = f ≫ p := by
    simpa [reassoc_of% h₁] using congrArg (fun t => SSet.ι₁ ≫ t) hp
  obtain ⟨T, hT₂, hT₁, hiT, hpT⟩ :=
    horPDat (i := i) (p := p) SSet.horn₂₀.isPushout H (fst _ _ ≫ f)
      (fst _ _ ≫ i ≫ f) (f ≫ p)
      (by simp [intervalδ₀, Category.assoc, h₀]) hp (by simp) (by simp)
      (by simpa using hi) (by simp)
  simp only [← whiskerLeft_comp, SSet.horn.ι_ι] at hT₂ hT₁
  refine ⟨Y ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ T, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, (triVer Y).2.1, Category.assoc, hT₂, h₁]
  · rw [← Category.assoc, (triVer Y).2.2, Category.assoc, hT₁]
    simp
  · rw [← whisker_exchange_assoc, hiT, whiskerLeft_fst_assoc, hig]
  · rw [Category.assoc, hpT, whiskerLeft_fst_assoc, hpg]

private theorem colTEnd :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by decide
  let G : SimplexCategory ⥤ SSet := SSet.stdSimplex
  change G.map (SimplexCategory.δ (0 : Fin 3)) ≫ G.map (SimplexCategory.σ (1 : Fin 2)) = _
  rw [← G.map_comp, h, G.map_comp]
  change G.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.stdSimplex.δ (0 : Fin 2) = _
  simp [SSet.stdSimplex.δ_zero_eq_const]

private theorem conFHom {X Y E B : SSet} {i : X ⟶ Y} [Mono i]
    {p : E ⟶ B} [Fibration p] {f g r : Y ⟶ E} {H F : Y ⊗ Δ[1] ⟶ E}
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g)
    (f₀ : SSet.ι₀ ≫ F = g) (f₁ : SSet.ι₁ ≫ F = r)
    (hFi : i ▷ Δ[1] ≫ F = fst _ _ ≫ i ≫ g)
    (hp : H ≫ p = fst _ _ ≫ f ≫ p)
    (fp : F ≫ p = fst _ _ ≫ f ≫ p) :
    ∃ T : Y ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ T = f ∧ SSet.ι₁ ≫ T = r ∧
      i ▷ Δ[1] ≫ T = i ▷ Δ[1] ≫ H ∧ T ≫ p = fst _ _ ≫ f ≫ p := by
  have hσ₀ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ' (X := SSet.stdSimplex) (by decide : (2 : Fin 3) = (1 : Fin 2).succ)
  have hσ₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self' (X := SSet.stdSimplex)
      (by decide : (1 : Fin 3) = (1 : Fin 2).castSucc)
  have hconst (W : SSet) :
      W ◁ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]) =
        fst _ _ ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  obtain ⟨T, hT₂, hT₀, hiT, hpT⟩ :=
    horPDat (i := i) (p := p) SSet.horn₂₁.isPushout H F
      (X ◁ SSet.stdSimplex.σ (1 : Fin 2) ≫ i ▷ Δ[1] ≫ H) (f ≫ p)
      (by simp [intervalδ₀, intervalδ₁, Category.assoc, h₁, f₀]) hp fp
      (by simp only [Category.assoc, hp, whiskerRight_fst_assoc, whiskerLeft_fst_assoc])
      (by rw [← whiskerLeft_comp_assoc, SSet.horn.ι_ι, ← whiskerLeft_comp_assoc, hσ₀]; simp)
      (by rw [← whiskerLeft_comp_assoc, SSet.horn.ι_ι, ← whiskerLeft_comp_assoc,
        colTEnd, hconst, Category.assoc, SSet.ι₁_comp_assoc, h₁, hFi])
  simp only [← whiskerLeft_comp, SSet.horn.ι_ι] at hT₂ hT₀
  refine ⟨Y ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ T, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, (triVer Y).1, Category.assoc, hT₂, h₀]
  · rw [← Category.assoc, ← (triVer Y).2.2, Category.assoc, hT₀, f₁]
  · rw [← whisker_exchange_assoc, hiT, ← whiskerLeft_comp_assoc, hσ₁]
    simp
  · rw [Category.assoc, hpT, whiskerLeft_fst_assoc]

open BraidedCategory

private noncomputable def pathEval {E : SSet.{u}} (s : ∀ {W : SSet.{u}}, W ⟶ W ⊗ Δ[1]) :
    (ihom Δ[1]).obj E ⟶ E :=
  s ≫ (β_ _ _).hom ≫ (ihom.ev Δ[1]).app E

private noncomputable def pathCurry {X E : SSet.{u}} (H : X ⊗ Δ[1] ⟶ E) :
    X ⟶ (ihom Δ[1]).obj E :=
  curry ((β_ _ _).hom ≫ H)

private noncomputable def pathUncurry {X E : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj E) :
    X ⊗ Δ[1] ⟶ E :=
  (β_ _ _).hom ≫ uncurry h

private theorem patCUnc {X E : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj E) :
    pathCurry (pathUncurry h) = h := by
  simp [pathCurry, pathUncurry, ← Category.assoc]

private theorem patUCur {X E : SSet.{u}} (H : X ⊗ Δ[1] ⟶ E) :
    pathUncurry (pathCurry H) = H := by
  simp [pathCurry, pathUncurry]

private theorem patULef {X Y E : SSet.{u}} (f : X ⟶ Y) (h : Y ⟶ (ihom Δ[1]).obj E) :
    pathUncurry (f ≫ h) = f ▷ Δ[1] ≫ pathUncurry h := by
  simp [pathUncurry, uncurry_natural_left, braiding_naturality_left_assoc]

private theorem patURig {X E B : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj E) (p : E ⟶ B) :
    pathUncurry (h ≫ (ihom Δ[1]).map p) = pathUncurry h ≫ p := by
  simp [pathUncurry, uncurry_natural_right]

private theorem patCLef {X Y E : SSet.{u}} (f : X ⟶ Y) (H : Y ⊗ Δ[1] ⟶ E) :
    pathCurry (f ▷ Δ[1] ≫ H) = f ≫ pathCurry H := by
  rw [← patCUnc (f ≫ pathCurry H), patULef, patUCur]

private theorem patCRig {X E B : SSet.{u}} (H : X ⊗ Δ[1] ⟶ E) (p : E ⟶ B) :
    pathCurry (H ≫ p) = pathCurry H ≫ (ihom Δ[1]).map p := by
  rw [← patCUnc (pathCurry H ≫ (ihom Δ[1]).map p),
    patURig, patUCur]

private theorem patUE₀ {X E : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj E) :
    SSet.ι₀ ≫ pathUncurry h = h ≫ pathEval SSet.ι₀ := by
  simp [pathUncurry, pathEval, uncurry_eq, ← braiding_naturality_left_assoc, ← SSet.ι₀_comp_assoc]

private theorem patUE₁ {X E : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj E) :
    SSet.ι₁ ≫ pathUncurry h = h ≫ pathEval SSet.ι₁ := by
  simp [pathUncurry, pathEval, uncurry_eq, ← braiding_naturality_left_assoc, ← SSet.ι₁_comp_assoc]

private noncomputable def constPath (B : SSet.{u}) : B ⟶ (ihom Δ[1]).obj B :=
  pathCurry (fst _ _)

private noncomputable def fibPLef {E B : SSet.{u}} (p : E ⟶ B) :
    (ihom Δ[1]).obj E ⟶ (ihom Δ[1]).obj B ⊗ E :=
  lift ((ihom Δ[1]).map p) (pathEval SSet.ι₁)

private noncomputable def fibPRig {M E B : SSet.{u}} (j : M ⟶ E) :
    B ⊗ M ⟶ (ihom Δ[1]).obj B ⊗ E :=
  lift (fst _ _ ≫ constPath B) (snd _ _ ≫ j)

private noncomputable abbrev FiberPaths {M E B : SSet.{u}} (j : M ⟶ E) (p : E ⟶ B) :=
  pullback (fibPLef p) (fibPRig (B := B) j)

private noncomputable def fibPSta {M E B : SSet.{u}} (j : M ⟶ E) (p : E ⟶ B) :
    FiberPaths j p ⟶ E :=
  pullback.fst _ _ ≫ pathEval SSet.ι₀

private noncomputable def fibPEnd {M E B : SSet.{u}} (j : M ⟶ E) (p : E ⟶ B) :
    FiberPaths j p ⟶ M :=
  pullback.snd _ _ ≫ snd _ _

private noncomputable def fibPHom {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (a : X ⟶ FiberPaths j p) : X ⊗ Δ[1] ⟶ E :=
  pathUncurry (a ≫ pullback.fst _ _)

private theorem fibPHLef {M E B X Y : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (g : X ⟶ Y) (a : Y ⟶ FiberPaths j p) :
    fibPHom (g ≫ a) = g ▷ Δ[1] ≫ fibPHom a := by
  simp [fibPHom, patULef]

private theorem fibPHSta {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (a : X ⟶ FiberPaths j p) :
    SSet.ι₀ ≫ fibPHom a = a ≫ fibPSta j p := by
  simp [fibPHom, patUE₀, fibPSta]

private theorem fibPHEnd {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (a : X ⟶ FiberPaths j p) :
    SSet.ι₁ ≫ fibPHom a = a ≫ fibPEnd j p ≫ j := by
  simp only [fibPHom, patUE₁, fibPEnd, Category.assoc]
  have h := pullback.condition (f := fibPLef p) (g := fibPRig (B := B) j)
  have h' := (reassoc_of% h) (snd _ _)
  rw [show fibPLef p ≫ snd _ _ = pathEval SSet.ι₁ from lift_snd _ _,
    show fibPRig (B := B) j ≫ snd _ _ = snd _ _ ≫ j from lift_snd _ _] at h'
  exact congrArg (fun t => a ≫ t) h'

private theorem fibPHBRaw {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (a : X ⟶ FiberPaths j p) :
    fibPHom a ≫ p = fst _ _ ≫ a ≫ pullback.snd _ _ ≫ fst B M := by
  let b : X ⟶ B := a ≫ pullback.snd _ _ ≫ fst _ _
  have h := pullback.condition (f := fibPLef p) (g := fibPRig (B := B) j)
  have hb : (a ≫ pullback.fst _ _) ≫ (ihom Δ[1]).map p = b ≫ constPath B := by
    have h' := (reassoc_of% h) (fst _ _)
    rw [show fibPLef p ≫ fst _ _ = (ihom Δ[1]).map p from lift_fst _ _,
      show fibPRig (B := B) j ≫ fst _ _ = fst _ _ ≫ constPath B from lift_fst _ _] at h'
    simpa only [b, Category.assoc] using congrArg (fun t => a ≫ t) h'
  rw [fibPHom, ← patURig, hb, patULef, constPath,
    patUCur, whiskerRight_fst]

private theorem fibPHBas {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (a : X ⟶ FiberPaths j p) :
    fibPHom a ≫ p = fst _ _ ≫ a ≫ fibPSta j p ≫ p := by
  have H := fibPHBRaw a
  have he := congrArg (fun t => SSet.ι₀ ≫ t) H
  rw [reassoc_of% (fibPHSta a), SSet.ι₀_fst_assoc] at he
  rw [H, he]

private noncomputable def lifFPat {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (H : X ⊗ Δ[1] ⟶ E) (b : X ⟶ B) (r : X ⟶ M)
    (hBase : H ≫ p = fst _ _ ≫ b) (hEnd : SSet.ι₁ ≫ H = r ≫ j) :
    X ⟶ FiberPaths j p := by
  refine pullback.lift (pathCurry H) (lift b r) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simpa [fibPLef, fibPRig, constPath, ← patCLef, ← patCRig] using
      congrArg pathCurry hBase
  · simpa [fibPLef, fibPRig, ← patUE₁, patUCur] using hEnd

private theorem lifFPHom {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (H : X ⊗ Δ[1] ⟶ E) (b : X ⟶ B) (r : X ⟶ M)
    (hBase : H ≫ p = fst _ _ ≫ b) (hEnd : SSet.ι₁ ≫ H = r ≫ j) :
    fibPHom (lifFPat H b r hBase hEnd) = H := by
  rw [fibPHom, lifFPat, pullback.lift_fst, patUCur]

private theorem fibPExt {M E B X : SSet.{u}} {j : M ⟶ E} [Mono j] {p : E ⟶ B}
    {a b : X ⟶ FiberPaths j p} (h : fibPHom a = fibPHom b) : a = b := by
  apply pullback.hom_ext
  · simpa [fibPHom, patCUnc] using congrArg pathCurry h
  · apply CartesianMonoidalCategory.hom_ext
    · have he := congrArg (fun t => SSet.ι₀ ≫ t ≫ p) h
      simpa only [fibPHBRaw, SSet.ι₀_fst_assoc, Category.assoc] using he
    · rw [← cancel_mono j, Category.assoc, Category.assoc]
      simpa [fibPHEnd, fibPEnd] using congrArg (fun t => SSet.ι₁ ≫ t) h

private def FibRel {E B : SSet} (p : E ⟶ B) (n : ℕ) (x y : E _⦋n⦌) : Prop :=
  ∃ H : Δ[n] ⊗ Δ[1] ⟶ E,
    SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm x ∧
    SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm y ∧
    ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x ∧
    H ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ p

private theorem fibRRef {E B : SSet} (p : E ⟶ B) (n : ℕ) (x : E _⦋n⦌) :
    FibRel p n x x := by
  refine ⟨fst _ _ ≫ SSet.yonedaEquiv.symm x, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem fibRSym {E B : SSet} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {x y : E _⦋n⦌} (h : FibRel p n x y) :
    FibRel p n y x := by
  obtain ⟨H, h₀, h₁, hi, hp⟩ := h
  exact revFHom h₀ h₁ hi hp

private theorem fibRFac {E B : SSet} {p : E ⟶ B}
    {n : ℕ} {x y : E _⦋n + 1⦌} (h : FibRel p (n + 1) x y) (i : Fin (n + 2)) :
    E.δ i x = E.δ i y := by
  obtain ⟨H, _, h₁, hi, _⟩ := h
  have hxy : ∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm y =
      ∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm x := by
    simpa [h₁] using congrArg (fun t => SSet.ι₁ ≫ t) hi
  apply SSet.yonedaEquiv.symm.injective
  simpa only [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm] using
    congrArg (fun t => SSet.boundary.ι i ≫ t) hxy.symm

private theorem staLBou {E B : SSet} {p : E ⟶ B} [Fibration p]
    {M : E.Subcomplex}
    (hcover : ∀ n (x : E _⦋n⦌), BouIns M n x →
      ∃ y ∈ M.obj (op ⦋n⦌), FibRel p n x y) (n : ℕ) :
    HasLiftingProperty ∂Δ[n].ι (fibPSta M.ι p) := by
  constructor
  intro a f sq
  let K := fibPHom a
  have h₀ : SSet.ι₀ ≫ K = ∂Δ[n].ι ≫ f :=
    (fibPHSta a).trans sq.w
  have hK : K ≫ p = fst _ _ ≫ ∂Δ[n].ι ≫ f ≫ p := by
    rw [fibPHBas, reassoc_of% sq.w]
  obtain ⟨H, hH₀, hHi, hHp⟩ := extFHom K h₀ hK
  let g := SSet.ι₁ ≫ H
  have h₁ : ∂Δ[n].ι ≫ g = (a ≫ fibPEnd M.ι p) ≫ M.ι := by
    have he := congrArg (fun t => SSet.ι₁ ≫ t) hHi
    simpa [g, K, Category.assoc, fibPHEnd] using he
  have hboundary : BouIns M n (SSet.yonedaEquiv g) := by
    cases n with
    | zero => trivial
    | succ n =>
        intro i
        let e := SSet.boundary.ι i ≫ a ≫ fibPEnd M.ι p
        have he : SSet.stdSimplex.δ i ≫ g = e ≫ M.ι := by
          simpa [e] using congrArg (fun t => SSet.boundary.ι i ≫ t) h₁
        have hface := congrArg SSet.yonedaEquiv he
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at hface
        exact hface ▸ (SSet.yonedaEquiv e).property
  obtain ⟨y, hy, F, hF₀, hF₁, hFi, hFp⟩ := hcover n (SSet.yonedaEquiv g) hboundary
  simp only [Equiv.symm_apply_apply] at hF₀ hFi hFp
  have hg : g ≫ p = f ≫ p := by
    simpa [g] using congrArg (fun t => SSet.ι₁ ≫ t) hHp
  rw [hg] at hFp
  obtain ⟨T, hT₀, hT₁, hTi, hTp⟩ := conFHom hH₀ rfl hF₀ hF₁ hFi hHp hFp
  let r : Δ[n] ⟶ M := SSet.yonedaEquiv.symm ⟨y, hy⟩
  have hr : r ≫ M.ι = SSet.yonedaEquiv.symm y := by
    exact SSet.yonedaEquiv_symm_comp (X := (M : SSet)) (Y := E) (n := ⦋n⦌) ⟨y, hy⟩ M.ι
  let l := lifFPat T (f ≫ p) r hTp (hT₁.trans hr.symm)
  have hl : fibPHom l = T := lifFPHom _ _ _ _ _
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply fibPExt
    rw [fibPHLef, hl, hTi, hHi]
  · rw [← fibPHSta, hl, hT₀]

private theorem retFFPat {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {M P M₀ : E.Subcomplex} (hMP : P ⊓ M = M₀) (h₀P : M₀ ≤ P)
    (hcover : ∀ n (x : E _⦋n⦌), BouIns M n x →
      ∃ y ∈ M.obj (op ⦋n⦌), FibRel p n x y)
    (K : (P : SSet) ⊗ Δ[1] ⟶ E) (r₀ : (P : SSet) ⟶ (M₀ : SSet))
    (hK₀ : SSet.ι₀ ≫ K = P.ι) (hK₁ : SSet.ι₁ ≫ K = r₀ ≫ M₀.ι)
    (hKbase : K ≫ p = fst _ _ ≫ P.ι ≫ p)
    (hKfixed : SSet.Subcomplex.homOfLE h₀P ▷ Δ[1] ≫ K = fst _ _ ≫ M₀.ι) :
    ∃ H : E ⊗ Δ[1] ⟶ E, ∃ r : E ⟶ M,
      SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ M.ι ∧
      H ≫ p = fst _ _ ≫ p ∧ M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι ∧
      P.ι ▷ Δ[1] ≫ H = K := by
  have h₀M : M₀ ≤ M := hMP ▸ inf_le_right
  let a : (P : SSet) ⟶ FiberPaths M.ι p :=
    lifFPat (j := M.ι) (p := p) K (P.ι ≫ p) (r₀ ≫ SSet.Subcomplex.homOfLE h₀M) hKbase (by simpa using hK₁)
  let b : (M : SSet) ⟶ FiberPaths M.ι p :=
    lifFPat (j := M.ι) (p := p) (fst _ _ ≫ M.ι) (M.ι ≫ p) (𝟙 (M : SSet)) (by simp) (by simp)
  have ha : fibPHom a = K := lifFPHom _ _ _ _ _
  have hb : fibPHom b = fst _ _ ≫ M.ι := lifFPHom _ _ _ _ _
  let L : SSet.Subcomplex.BicartSq M₀ P M (P ⊔ M) := ⟨rfl, hMP⟩
  have hjoin := L.isPushout
  have hab : SSet.Subcomplex.homOfLE L.le₁₂ ≫ a = SSet.Subcomplex.homOfLE L.le₁₃ ≫ b := by
    apply fibPExt
    rw [fibPHLef, fibPHLef, ha, hb, whiskerRight_fst_assoc]
    exact hKfixed
  let s := hjoin.desc a b hab
  have hsP : SSet.Subcomplex.homOfLE L.le₂₄ ≫ s = a := hjoin.inl_desc _ _ _
  have hsM : SSet.Subcomplex.homOfLE L.le₃₄ ≫ s = b := hjoin.inr_desc _ _ _
  have rl : (MorphismProperty.monomorphisms SSet.{u}).rlp (fibPSta M.ι p) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact staLBou hcover n
  letI := rl (P ⊔ M).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq s (P ⊔ M).ι (fibPSta M.ι p) (𝟙 E) := by
    constructor
    apply hjoin.hom_ext
    · rw [← Category.assoc, hsP, ← fibPHSta, ha, hK₀]
      rfl
    · rw [← Category.assoc, hsM, ← fibPHSta, hb]
      simp
  let l := sq.lift
  refine ⟨fibPHom l, l ≫ fibPEnd M.ι p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fibPHSta]
    exact sq.fac_right
  · rw [fibPHEnd, Category.assoc]
  · rw [fibPHBas, ← Category.assoc l, sq.fac_right, Category.id_comp]
  · rw [← fibPHLef]
    have he : M.ι ≫ l = b := by
      calc
        M.ι ≫ l = (SSet.Subcomplex.homOfLE L.le₃₄ ≫ (P ⊔ M).ι) ≫ l := rfl
        _ = b := by rw [Category.assoc, sq.fac_left, hsM]
    rw [he, hb]
  · rw [← fibPHLef]
    have he : P.ι ≫ l = a := by
      rw [← SSet.Subcomplex.homOfLE_ι L.le₂₄, Category.assoc, sq.fac_left, hsP]
    rw [he, ha]

private theorem preRCov {E B : SSet.{u}} {p : E ⟶ B}
    {P M₀ : E.Subcomplex} (h₀P : M₀ ≤ P)
    (K : (P : SSet) ⊗ Δ[1] ⟶ E) (r₀ : (P : SSet) ⟶ (M₀ : SSet))
    (hK₀ : SSet.ι₀ ≫ K = P.ι) (hK₁ : SSet.ι₁ ≫ K = r₀ ≫ M₀.ι)
    (hKbase : K ≫ p = fst _ _ ≫ P.ι ≫ p)
    (hKfixed : SSet.Subcomplex.homOfLE h₀P ▷ Δ[1] ≫ K = fst _ _ ≫ M₀.ι)
    (n : ℕ) (x : E _⦋n⦌) (hx : x ∈ P.obj (op ⦋n⦌))
    (hd : BouIns M₀ n x) :
    ∃ y ∈ M₀.obj (op ⦋n⦌), FibRel p n x y := by
  let xP : Δ[n] ⟶ P := SSet.yonedaEquiv.symm ⟨x, hx⟩
  have hxP : xP ≫ P.ι = SSet.yonedaEquiv.symm x := by
    exact SSet.yonedaEquiv_symm_comp (X := (P : SSet)) (Y := E) (n := ⦋n⦌) ⟨x, hx⟩ P.ι
  let y := SSet.yonedaEquiv (xP ≫ r₀)
  have hy : (xP ≫ r₀) ≫ M₀.ι = SSet.yonedaEquiv.symm y.val := by
    exact (congrArg (fun t => t ≫ M₀.ι) (SSet.yonedaEquiv.symm_apply_apply (xP ≫ r₀)).symm).trans
      (SSet.yonedaEquiv_symm_comp (n := ⦋n⦌) y M₀.ι)
  have hb (n : ℕ) (x : E _⦋n⦌) (hx : x ∈ P.obj (op ⦋n⦌))
      (hd : BouIns M₀ n x) :
      ∃ b : (∂Δ[n] : SSet) ⟶ M₀,
        b ≫ SSet.Subcomplex.homOfLE h₀P = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (⟨x, hx⟩ : P _⦋n⦌) := by
    cases n with
    | zero =>
      have hinit : IsInitial (∂Δ[0] : SSet.{u}) := by
        rw [SSet.boundary_zero]
        exact SSet.Subcomplex.isInitialBot
      exact ⟨hinit.to M₀, SSet.boundary.hom_ext₀⟩
    | succ n =>
      let f : (∂Δ[n + 1] : SSet) ⟶ E := ∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm x
      have hfac : SSet.Subcomplex.range f ≤ M₀ := by
        intro m z hz
        obtain ⟨⟨w, hw⟩, rfl⟩ := hz
        simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hw
        obtain ⟨i, hi⟩ := hw
        rw [SSet.stdSimplex.face_singleton_compl, SSet.Subcomplex.mem_ofSimplex_obj_iff] at hi
        obtain ⟨v, hv⟩ := hi
        change (SSet.yonedaEquiv.symm x).app m w ∈ M₀.obj m
        rw [← hv, ← CategoryTheory.comp_apply, NatTrans.naturality,
          CategoryTheory.comp_apply]
        apply M₀.map
        change (SSet.yonedaEquiv.symm x).app _
          (SSet.yonedaEquiv (SSet.stdSimplex.δ i)) ∈ _
        rw [← SSet.yonedaEquiv_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
          Equiv.apply_symm_apply]
        exact hd i
      refine ⟨SSet.Subcomplex.lift f hfac, ?_⟩
      rw [← cancel_mono P.ι, Category.assoc, SSet.Subcomplex.homOfLE_ι,
        SSet.Subcomplex.lift_ι, Category.assoc]
      exact congrArg (fun t => ∂Δ[n + 1].ι ≫ t)
        (SSet.yonedaEquiv_symm_comp (X := (P : SSet)) (Y := E) (n := ⦋n + 1⦌) ⟨x, hx⟩ P.ι).symm
  obtain ⟨b, hb⟩ := hb n x hx hd
  refine ⟨y.val, y.property, xP ▷ Δ[1] ≫ K, ?_, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, hK₀, hxP]
  · rw [SSet.ι₁_comp_assoc, hK₁, ← Category.assoc, hy]
  · rw [← reassoc_of% comp_whiskerRight, ← hb, reassoc_of% comp_whiskerRight, hKfixed,
      whiskerRight_fst_assoc, ← SSet.Subcomplex.homOfLE_ι h₀P, ← Category.assoc b, hb,
      Category.assoc, hxP]
  · rw [Category.assoc, hKbase, whiskerRight_fst_assoc, reassoc_of% hxP]

private theorem relMRet {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {P M₀ : E.Subcomplex} (h₀P : M₀ ≤ P) (hM₀ : SepRep (FibRel p) M₀)
    (K : (P : SSet) ⊗ Δ[1] ⟶ E) (r₀ : (P : SSet) ⟶ (M₀ : SSet))
    (hK₀ : SSet.ι₀ ≫ K = P.ι) (hK₁ : SSet.ι₁ ≫ K = r₀ ≫ M₀.ι)
    (hKbase : K ≫ p = fst _ _ ≫ P.ι ≫ p)
    (hKfixed : SSet.Subcomplex.homOfLE h₀P ▷ Δ[1] ≫ K = fst _ _ ≫ M₀.ι) :
    ∃ M : E.Subcomplex, M ⊓ P = M₀ ∧ SepRep (FibRel p) M ∧
      Fibration (M.ι ≫ p) ∧
      ∃ H : E ⊗ Δ[1] ⟶ E, ∃ r : E ⟶ M,
        SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ M.ι ∧ M.ι ≫ r = 𝟙 (M : SSet) ∧
        H ≫ p = fst _ _ ≫ p ∧ M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι ∧ P.ι ▷ Δ[1] ≫ H = K := by
  obtain ⟨M, hMP, hM, hcover⟩ := repOSub
    (fibRRef p) (fun h => fibRSym h) (fun h => fibRFac h) h₀P hM₀
    (preRCov h₀P K r₀ hK₀ hK₁ hKbase hKfixed)
  obtain ⟨H, r, hH₀, hH₁, hHp, hHM, hHP⟩ :=
    retFFPat ((inf_comm P M).trans hMP) h₀P hcover K r₀ hK₀ hK₁ hKbase hKfixed
  have hret : M.ι ≫ r = 𝟙 (M : SSet) := by
    rw [← cancel_mono M.ι, Category.assoc, ← hH₁, ← SSet.ι₁_comp_assoc, hHM]
    simp
  have hrp : r ≫ M.ι ≫ p = p := by
    have he := congrArg (fun t => SSet.ι₁ ≫ t) hHp
    simpa [reassoc_of% hH₁] using he
  have hFib : Fibration (M.ι ≫ p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro X Y i hi
    haveI := ((SSet.modelCategoryQuillen.fibration_iff _).mp (inferInstance : Fibration p)) i hi
    constructor
    intro a b sq
    have sq' : CommSq (a ≫ M.ι) i p b := ⟨by simpa using sq.w⟩
    refine CommSq.HasLift.mk' { l := sq'.lift ≫ r, fac_left := ?_, fac_right := ?_ }
    · rw [← Category.assoc, sq'.fac_left, Category.assoc, hret, Category.comp_id]
    · rw [Category.assoc, hrp, sq'.fac_right]
  exact ⟨M, hMP, hM, hFib, H, r, hH₀, hH₁, hret, hHp, hHM, hHP⟩

private theorem intBPus :
    IsPushout (SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u})).to Δ[0])
      (SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u})).to Δ[0])
      (SSet.boundary.ι (1 : Fin 2)) (SSet.boundary.ι (0 : Fin 2)) := by
  let sq : SSet.Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (SSet.stdSimplex.face {0}) (SSet.stdSimplex.face {1}) ∂Δ[1] :=
    ⟨by
        rw [SSet.boundary_eq_iSup]
        have h₀ : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
        have h₁ : ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} := by decide
        apply le_antisymm
        · apply sup_le
          · rw [← h₁]
            exact le_iSup (fun i : Fin 2 => SSet.stdSimplex.face.{u} {i}ᶜ) (1 : Fin 2)
          · rw [← h₀]
            exact le_iSup (fun i : Fin 2 => SSet.stdSimplex.face.{u} {i}ᶜ) (0 : Fin 2)
        · apply iSup_le
          intro i
          fin_cases i
          · change SSet.stdSimplex.face {0}ᶜ ≤ _
            rw [h₀]
            exact le_sup_right
          · change SSet.stdSimplex.face {1}ᶜ ≤ _
            rw [h₁]
            exact le_sup_left,
      by simp [SSet.stdSimplex.face_inter_face]⟩
  refine sq.isPushout.of_iso' (Iso.refl _) (SSet.stdSimplex.faceSingletonIso 0)
    (SSet.stdSimplex.faceSingletonIso 1) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply SSet.Subcomplex.isInitialBot.hom_ext
  · apply SSet.Subcomplex.isInitialBot.hom_ext
  · apply (cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).mp
    decide
  · apply (cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).mp
    decide

private noncomputable def simZSec (X : SSet.{u}) : X ⟶ X ⊗ Δ[0] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))

private theorem simZSfst (X : SSet.{u}) :
    simZSec X ≫ fst X Δ[0] = 𝟙 X := by
  simp [simZSec]

private theorem fstsZSec (X : SSet.{u}) :
    fst X Δ[0] ≫ simZSec X = 𝟙 (X ⊗ Δ[0]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [simZSec]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private noncomputable def intB₀ (X : SSet.{u}) : X ⟶ X ⊗ (∂Δ[1] : SSet) :=
  simZSec X ≫ X ◁ SSet.boundary.ι (1 : Fin 2)

private noncomputable def intB₁ (X : SSet.{u}) : X ⟶ X ⊗ (∂Δ[1] : SSet) :=
  simZSec X ≫ X ◁ SSet.boundary.ι (0 : Fin 2)

private theorem intB₀whi (X : SSet.{u}) :
    intB₀ X ≫ X ◁ ∂Δ[1].ι = SSet.ι₀ := by
  rw [intB₀, Category.assoc, ← whiskerLeft_comp, SSet.boundary.ι_ι,
    intervalδ₀, reassoc_of% (simZSfst X)]

private theorem intB₁whi (X : SSet.{u}) :
    intB₁ X ≫ X ◁ ∂Δ[1].ι = SSet.ι₁ := by
  rw [intB₁, Category.assoc, ← whiskerLeft_comp, SSet.boundary.ι_ι,
    intervalδ₁, reassoc_of% (simZSfst X)]

private theorem intBext {X Y : SSet.{u}}
    {a b : X ⊗ (∂Δ[1] : SSet) ⟶ Y}
    (h₀ : intB₀ X ≫ a = intB₀ X ≫ b)
    (h₁ : intB₁ X ≫ a = intB₁ X ≫ b) : a = b := by
  have hpush := intBPus.map ((curriedTensor SSet).obj X)
  apply hpush.hom_ext
  · change X ◁ SSet.boundary.ι (1 : Fin 2) ≫ a = X ◁ SSet.boundary.ι (1 : Fin 2) ≫ b
    simpa [intB₀, Category.assoc, reassoc_of% (fstsZSec X)]
      using congrArg (fun t => fst X Δ[0] ≫ t) h₀
  · change X ◁ SSet.boundary.ι (0 : Fin 2) ≫ a = X ◁ SSet.boundary.ι (0 : Fin 2) ≫ b
    simpa [intB₁, Category.assoc, reassoc_of% (fstsZSec X)]
      using congrArg (fun t => fst X Δ[0] ≫ t) h₁

private theorem intBdes {X Y : SSet.{u}} (a b : X ⟶ Y) :
    ∃ h : X ⊗ (∂Δ[1] : SSet) ⟶ Y,
      intB₀ X ≫ h = a ∧ intB₁ X ≫ h = b := by
  let J := ((curriedTensor SSet).obj X)
  have hpush := intBPus.map J
  have he : J.map (SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u})).to Δ[0]) ≫
      fst _ _ ≫ a = J.map (SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u})).to Δ[0]) ≫
      fst _ _ ≫ b := (SSet.Subcomplex.isInitialBot.isInitialObj J).hom_ext _ _
  let h := hpush.desc (fst _ _ ≫ a) (fst _ _ ≫ b) he
  have h₀ : X ◁ SSet.boundary.ι (1 : Fin 2) ≫ h = fst _ _ ≫ a := hpush.inl_desc _ _ _
  have h₁ : X ◁ SSet.boundary.ι (0 : Fin 2) ≫ h = fst _ _ ≫ b := hpush.inr_desc _ _ _
  refine ⟨h, ?_, ?_⟩
  · rw [intB₀, Category.assoc, h₀, reassoc_of% (simZSfst X)]
  · rw [intB₁, Category.assoc, h₁, reassoc_of% (simZSfst X)]

private theorem filRPOLif {Y E B : SSet.{u}} {S : Y.Subcomplex} {q : E ⟶ B}
    [HasLiftingProperty (S.unionProd ∂Δ[1]).ι q]
    {f g : Y ⟶ E} (hS : S.ι ≫ f = S.ι ≫ g) (hqfg : f ≫ q = g ≫ q) :
    ∃ H : Y ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
      S.ι ▷ Δ[1] ≫ H = fst _ _ ≫ S.ι ≫ f ∧ H ≫ q = fst _ _ ≫ f ≫ q := by
  let T := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hsec : simZSec (S : SSet) ≫ S.ι ▷ Δ[0] = S.ι ≫ simZSec Y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [simZSec]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₀ : intB₀ (S : SSet) ≫ S.ι ▷ (T : SSet) = S.ι ≫ intB₀ Y := by
    change (simZSec _ ≫ (S : SSet) ◁ SSet.boundary.ι (1 : Fin 2)) ≫
      S.ι ▷ (∂Δ[1] : SSet) = S.ι ≫ simZSec Y ≫ Y ◁ SSet.boundary.ι (1 : Fin 2)
    rw [Category.assoc, whisker_exchange, ← Category.assoc, hsec, Category.assoc]
  have h₁ : intB₁ (S : SSet) ≫ S.ι ▷ (T : SSet) = S.ι ≫ intB₁ Y := by
    change (simZSec _ ≫ (S : SSet) ◁ SSet.boundary.ι (0 : Fin 2)) ≫
      S.ι ▷ (∂Δ[1] : SSet) = S.ι ≫ simZSec Y ≫ Y ◁ SSet.boundary.ι (0 : Fin 2)
    rw [Category.assoc, whisker_exchange, ← Category.assoc, hsec, Category.assoc]
  obtain ⟨e, he₀, he₁⟩ := intBdes f g
  let J := SSet.Subcomplex.unionProd.isPushout S T
  have hglue : S.ι ▷ (T : SSet) ≫ e =
      (S : SSet) ◁ T.ι ≫ fst _ _ ≫ S.ι ≫ f := by
    apply intBext
    · rw [← Category.assoc, h₀, Category.assoc, he₀, ← Category.assoc,
        intB₀whi, SSet.ι₀_fst_assoc]
    · rw [← Category.assoc, h₁, Category.assoc, he₁, ← Category.assoc,
        intB₁whi, SSet.ι₁_fst_assoc, hS]
  let a := J.desc e (fst _ _ ≫ S.ι ≫ f) hglue
  let b := fst Y Δ[1] ≫ f ≫ q
  have ha : SSet.Subcomplex.unionProd.ι₁ S T ≫ a = e := J.inl_desc _ _ _
  have hb : SSet.Subcomplex.unionProd.ι₂ S T ≫ a = fst _ _ ≫ S.ι ≫ f := J.inr_desc _ _ _
  have hs : CommSq a (S.unionProd T).ι q b := by
    constructor
    apply J.hom_ext
    · rw [reassoc_of% ha, SSet.Subcomplex.unionProd.ι₁_ι_assoc]
      apply intBext
      · rw [reassoc_of% he₀, ← Category.assoc, intB₀whi]
        simp [b]
      · rw [reassoc_of% he₁, ← Category.assoc, intB₁whi]
        simp [b, hqfg]
    · rw [reassoc_of% hb, SSet.Subcomplex.unionProd.ι₂_ι_assoc]
      simp [b]
  refine ⟨hs.lift, ?_, ?_, ?_, hs.fac_right⟩
  · rw [← intB₀whi, ← SSet.Subcomplex.unionProd.ι₁_ι,
      Category.assoc, Category.assoc, hs.fac_left, ha, he₀]
  · rw [← intB₁whi, ← SSet.Subcomplex.unionProd.ι₁_ι,
      Category.assoc, Category.assoc, hs.fac_left, ha, he₁]
  · rw [← SSet.Subcomplex.unionProd.ι₂_ι, Category.assoc, hs.fac_left, hb]

private theorem filRPri {Y E B : SSet.{u}} {S : Y.Subcomplex} {q : E ⟶ B}
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q)
    {f g : Y ⟶ E} (hS : S.ι ≫ f = S.ι ≫ g) (hqfg : f ≫ q = g ≫ q) :
    ∃ H : Y ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
      S.ι ▷ Δ[1] ≫ H = fst _ _ ≫ S.ι ≫ f ∧ H ≫ q = fst _ _ ≫ f ≫ q := by
  letI := hq (S.unionProd ∂Δ[1]).ι (MorphismProperty.monomorphisms.infer_property _)
  exact filRPOLif hS hqfg

private def IsMinimal {E B : SSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (x y : E _⦋n⦌), FibRel p n x y → x = y

private theorem fibRmap {E F B C : SSet.{u}} {p : E ⟶ B} {q : F ⟶ C}
    (f : E ⟶ F) (b : B ⟶ C) (hf : f ≫ q = p ≫ b) {n : ℕ} {x y : E _⦋n⦌}
    (h : FibRel p n x y) : FibRel q n (f.app _ x) (f.app _ y) := by
  obtain ⟨H, h₀, h₁, hS, hp⟩ := h
  refine ⟨H ≫ f, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, h₁, SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, hS, Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp]
  · rw [Category.assoc, hf, ← Category.assoc, hp,
      Category.assoc, Category.assoc, ← hf, ← Category.assoc (SSet.yonedaEquiv.symm x),
      SSet.yonedaEquiv_symm_comp]

private theorem minOCSub {E B : SSet.{u}} {p : E ⟶ B} {M : E.Subcomplex}
    (hM : SepRep (FibRel p) M) : IsMinimal (M.ι ≫ p) := by
  intro n x y h
  apply Subtype.ext
  exact hM x.property (Or.inl y.property) (fibRmap M.ι (𝟙 B) (by simp) h)

private theorem minimalRetract {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ∃ (M : E.Subcomplex), IsMinimal (M.ι ≫ p) ∧ Fibration (M.ι ≫ p) ∧
      ∃ (H : E ⊗ Δ[1] ⟶ E) (r : E ⟶ M),
        SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ M.ι ∧ M.ι ≫ r = 𝟙 (M : SSet) ∧
        H ≫ p = fst _ _ ≫ p ∧ M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι := by
  let P : E.Subcomplex := ⊥
  have hP : SepRep (FibRel p) P := by
    intro n x y hx _ _
    exact (show False from hx).elim
  obtain ⟨M, _, hM, hp, H, r, h₀, h₁, hr, hBase, hfix, _⟩ :=
    relMRet (P := P) (M₀ := P) le_rfl hP
      (fst _ _ ≫ P.ι) (𝟙 (P : SSet)) (by simp) (by simp) (by simp) (by simp)
  exact ⟨M, minOCSub hM, hp, H, r, h₀, h₁, hr, hBase, hfix⟩

private theorem lifFPend {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (H : X ⊗ Δ[1] ⟶ E) (b : X ⟶ B) (r : X ⟶ M)
    (hBase : H ≫ p = fst _ _ ≫ b) (hEnd : SSet.ι₁ ≫ H = r ≫ j) :
    lifFPat (p := p) H b r hBase hEnd ≫ fibPEnd j p = r := by
  rw [fibPEnd, ← Category.assoc]
  dsimp only [lifFPat]
  rw [pullback.lift_snd, lift_snd]

private theorem fibPext {M E B X : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    {a b : X ⟶ FiberPaths j p} (h : fibPHom a = fibPHom b)
    (hr : a ≫ fibPEnd j p = b ≫ fibPEnd j p) : a = b := by
  apply pullback.hom_ext
  · simpa [fibPHom, patCUnc] using congrArg pathCurry h
  · apply CartesianMonoidalCategory.hom_ext
    · have he := congrArg (fun t => SSet.ι₀ ≫ t ≫ p) h
      simpa only [fibPHBRaw, SSet.ι₀_fst_assoc, Category.assoc] using he
    · simpa [fibPEnd] using hr

private def RelPLif {M E B : SSet.{u}} (j : M ⟶ E) (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ M) (f : Δ[n] ⟶ E), a ≫ j = ∂Δ[n].ι ≫ f →
    ∃ (g : Δ[n] ⟶ M) (H : Δ[n] ⊗ Δ[1] ⟶ E),
      ∂Δ[n].ι ≫ g = a ∧ SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ≫ j ∧
      ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ a ≫ j ∧ H ≫ p = fst _ _ ≫ f ≫ p

private theorem RelPLif.rlp {M E B : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    [Fibration p] (h : RelPLif j p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibPSta j p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a f sq
  let K := fibPHom a
  let b := a ≫ fibPEnd j p
  have hK₀ : SSet.ι₀ ≫ K = ∂Δ[n].ι ≫ f := (fibPHSta a).trans sq.w
  have hKp : K ≫ p = fst _ _ ≫ ∂Δ[n].ι ≫ f ≫ p := by
    rw [fibPHBas, reassoc_of% sq.w]
  obtain ⟨H, hH₀, hHi, hHp⟩ := extFHom K hK₀ hKp
  let g := SSet.ι₁ ≫ H
  have h₁ : b ≫ j = ∂Δ[n].ι ≫ g := by
    have he := congrArg (fun t => SSet.ι₁ ≫ t) hHi
    simpa [g, b, K, Category.assoc, fibPHEnd] using he.symm
  obtain ⟨c, F, hc, hF₀, hF₁, hFi, hFp⟩ := h n b g h₁
  have hg : g ≫ p = f ≫ p := by
    simpa [g] using congrArg (fun t => SSet.ι₁ ≫ t) hHp
  rw [hg] at hFp
  rw [h₁] at hFi
  obtain ⟨T, hT₀, hT₁, hTi, hTp⟩ :=
    conFHom hH₀ rfl hF₀ hF₁ hFi hHp hFp
  let l := lifFPat T (f ≫ p) c hTp hT₁
  have hl : fibPHom l = T := lifFPHom _ _ _ _ _
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply fibPext
    · rw [fibPHLef, hl, hTi, hHi]
    · rw [Category.assoc, lifFPend, hc]
  · rw [← fibPHSta, hl, hT₀]

private theorem RelPLif.of_retract {M E B : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E) (hr : j ≫ r = 𝟙 M)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 E) (h₁ : SSet.ι₁ ≫ H = r ≫ j)
    (hB : H ≫ p = fst _ _ ≫ p) (hfix : j ▷ Δ[1] ≫ H = fst _ _ ≫ j) :
    RelPLif j p := by
  intro n a f ha
  refine ⟨f ≫ r, f ▷ Δ[1] ≫ H, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← ha, Category.assoc, hr, Category.comp_id]
  · rw [SSet.ι₀_comp_assoc, h₀, Category.comp_id]
  · rw [SSet.ι₁_comp_assoc, h₁, Category.assoc]
  · rw [← comp_whiskerRight_assoc, ← ha, comp_whiskerRight_assoc, hfix, whiskerRight_fst_assoc]
  · rw [Category.assoc, hB, whiskerRight_fst_assoc]

private theorem RelPLif.comp {L M E B : SSet.{u}}
    {j : L ⟶ M} {k : M ⟶ E} {p : E ⟶ B} [Fibration p]
    (hk : RelPLif k p) (hj : RelPLif j (k ≫ p)) :
    RelPLif (j ≫ k) p := by
  intro n a f ha
  obtain ⟨g, H, hg, hH₀, hH₁, hHi, hHp⟩ := hk n (a ≫ j) f (by simpa using ha)
  obtain ⟨l, K, hl, hK₀, hK₁, hKi, hKp⟩ := hj n a g hg.symm
  have hgp : g ≫ k ≫ p = f ≫ p := by
    simpa [reassoc_of% hH₁] using congrArg (fun t => SSet.ι₁ ≫ t) hHp
  have hK₀' : SSet.ι₀ ≫ (K ≫ k) = g ≫ k := by rw [← Category.assoc, hK₀]
  have hK₁' : SSet.ι₁ ≫ (K ≫ k) = l ≫ (j ≫ k) := by simp [reassoc_of% hK₁]
  have hKi' : ∂Δ[n].ι ▷ Δ[1] ≫ (K ≫ k) = fst _ _ ≫ ∂Δ[n].ι ≫ g ≫ k := by
    simp only [← Category.assoc, hKi, hg]
  have hKp' : (K ≫ k) ≫ p = fst _ _ ≫ f ≫ p := by
    rw [Category.assoc, hKp, hgp]
  obtain ⟨T, hT₀, hT₁, hTi, hTp⟩ := conFHom hH₀ hH₁ hK₀' hK₁' hKi' hHp hKp'
  exact ⟨l, T, hl, hT₀, hT₁, hTi.trans (by simpa using hHi), hTp⟩

private theorem RelPLif.baseChange
    {M E B M' E' B' : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    {j' : M' ⟶ E'} {p' : E' ⟶ B'} {m : M' ⟶ M} {e : E' ⟶ E} {b : B' ⟶ B}
    (hM : IsPullback m (j' ≫ p') (j ≫ p) b) (hE : IsPullback e p' p b)
    (hj : j' ≫ e = m ≫ j) (h : RelPLif j p) :
    RelPLif j' p' := by
  intro n a f ha
  have h₀ : (a ≫ m) ≫ j = ∂Δ[n].ι ≫ f ≫ e := by
    rw [Category.assoc, ← hj, reassoc_of% ha]
  obtain ⟨g, H, hg, hH₀, hH₁, hHi, hHp⟩ := h n (a ≫ m) (f ≫ e) h₀
  have hgp : g ≫ j ≫ p = (f ≫ p') ≫ b := by
    have he := congrArg (fun k => SSet.ι₁ ≫ k) hHp
    simpa [Category.assoc, reassoc_of% hH₁, hE.w] using he
  let g' := hM.lift g (f ≫ p') (by simpa using hgp)
  have hg'e : g' ≫ m = g := hM.lift_fst _ _ _
  have hg'p : g' ≫ j' ≫ p' = f ≫ p' := hM.lift_snd _ _ _
  have hHb : H ≫ p = (fst _ _ ≫ f ≫ p') ≫ b := by
    simpa [Category.assoc, hE.w] using hHp
  let H' := hE.lift H (fst _ _ ≫ f ≫ p') hHb
  have hH'e : H' ≫ e = H := hE.lift_fst _ _ _
  have hH'p : H' ≫ p' = fst _ _ ≫ f ≫ p' := hE.lift_snd _ _ _
  refine ⟨g', H', ?_, ?_, ?_, ?_, hH'p⟩
  · apply hM.hom_ext
    · rw [Category.assoc, hg'e, hg]
    · rw [Category.assoc, hg'p, ← reassoc_of% ha]
  · apply hE.hom_ext
    · rw [Category.assoc, hH'e, hH₀]
    · rw [Category.assoc, hH'p, SSet.ι₀_fst_assoc]
  · apply hE.hom_ext
    · rw [Category.assoc, hH'e, hH₁, Category.assoc, hj, ← Category.assoc, hg'e]
    · rw [Category.assoc, hH'p, SSet.ι₁_fst_assoc, Category.assoc, hg'p]
  · apply hE.hom_ext
    · rw [Category.assoc, hH'e, hHi, Category.assoc, Category.assoc, Category.assoc, hj]
    · simp only [Category.assoc, hH'p, whiskerRight_fst_assoc, reassoc_of% ha]

private theorem strRORlp {M E B : SSet.{u}} {j : M ⟶ E} [Mono j]
    {p : E ⟶ B} (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (fibPSta j p)) :
    ∃ (H : E ⊗ Δ[1] ⟶ E) (r : E ⟶ M),
      SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ j ∧ j ≫ r = 𝟙 M ∧
      H ≫ p = fst _ _ ≫ p ∧ j ▷ Δ[1] ≫ H = fst _ _ ≫ j := by
  let a := lifFPat (j := j) (p := p) (fst _ _ ≫ j) (j ≫ p) (𝟙 M) (by simp) (by simp)
  have ha : fibPHom a = fst _ _ ≫ j := lifFPHom _ _ _ _ _
  let sq : CommSq a j (fibPSta j p) (𝟙 E) := ⟨by
    rw [← fibPHSta, ha, SSet.ι₀_fst_assoc, Category.comp_id]⟩
  letI := h j (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨fibPHom sq.lift, sq.lift ≫ fibPEnd j p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fibPHSta, sq.fac_right]
  · rw [fibPHEnd, Category.assoc]
  · rw [← Category.assoc, sq.fac_left]
    exact lifFPend _ _ _ _ _
  · rw [fibPHBas, reassoc_of% sq.fac_right]
  · rw [← fibPHLef, sq.fac_left, ha]

private theorem fibRocar {E E' B B' : SSet.{u}}
    {f : E' ⟶ E} {p' : E' ⟶ B'} {p : E ⟶ B} {b : B' ⟶ B} [Mono b]
    (h : IsPullback f p' p b) {n : ℕ} {x y : E' _⦋n⦌}
    (hxy : FibRel p n (f.app _ x) (f.app _ y)) : FibRel p' n x y := by
  obtain ⟨H, h₀, h₁, hi, hp⟩ := hxy
  simp only [← SSet.yonedaEquiv_symm_comp] at h₀ h₁ hi hp
  let X := SSet.yonedaEquiv.symm x
  let Y := SSet.yonedaEquiv.symm y
  change SSet.ι₀ ≫ H = X ≫ f at h₀
  change SSet.ι₁ ≫ H = Y ≫ f at h₁
  have hB : H ≫ p = (fst _ _ ≫ X ≫ p') ≫ b := by
    simpa only [Category.assoc, h.w] using hp
  have hY : Y ≫ p' = X ≫ p' := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← h.w]
    simpa only [Category.assoc, reassoc_of% h₁, SSet.ι₁_fst_assoc, X] using congrArg (fun t => SSet.ι₁ ≫ t) hp
  let K := h.lift H (fst _ _ ≫ X ≫ p') hB
  have hKf : K ≫ f = H := h.lift_fst _ _ _
  have hKp : K ≫ p' = fst _ _ ≫ X ≫ p' := h.lift_snd _ _ _
  refine ⟨K, ?_, ?_, ?_, hKp⟩
  · apply h.hom_ext
    · rw [Category.assoc, hKf, h₀]
    · rw [Category.assoc, hKp, SSet.ι₀_fst_assoc]
  · apply h.hom_ext
    · rw [Category.assoc, hKf, h₁]
    · rw [Category.assoc, hKp, SSet.ι₁_fst_assoc, hY]
  · apply h.hom_ext
    · simpa only [Category.assoc, hKf] using hi
    · simp only [Category.assoc, hKp, whiskerRight_fst_assoc, X]

private theorem preSPul {E B : SSet.{u}} (A : B.Subcomplex)
    (p : E ⟶ B) : IsPullback (A.preimage p).ι (A.fromPreimage p) p A.ι := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (A.preimage p).lift s.fst ?_) ?_ ?_ ?_⟩⟩
  · intro n y hy
    obtain ⟨x, rfl⟩ := hy
    change p.app n (s.fst.app n x) ∈ A.obj n
    have h : p.app n (s.fst.app n x) = (s.snd.app n x).val :=
      congrFun (congrArg (fun f => f.app n) s.condition) x
    rw [h]
    exact (s.snd.app n x).property
  · intro s
    rfl
  · intro s
    rw [← cancel_mono A.ι, Category.assoc, SSet.Subcomplex.fromPreimage_ι, ← Category.assoc]
    exact s.condition
  · intro s m hm _
    rw [← cancel_mono (A.preimage p).ι]
    exact hm

private theorem sepOMRet {E B : SSet.{u}} {p : E ⟶ B}
    {A : B.Subcomplex} {M : E.Subcomplex} (hMP : M ≤ A.preimage p)
    {r : (A.preimage p : SSet) ⟶ M}
    (hr : SSet.Subcomplex.homOfLE hMP ≫ r = 𝟙 (M : SSet))
    (hrB : r ≫ SSet.Subcomplex.homOfLE hMP ≫ A.fromPreimage p = A.fromPreimage p)
    (hm : IsMinimal (SSet.Subcomplex.homOfLE hMP ≫ A.fromPreimage p)) :
    SepRep (FibRel p) M := by
  intro n x y hx hy h
  have hyM : y ∈ M.obj (op ⦋n⦌) := by
    rcases hy with hy | hy
    · exact hy
    · apply degISOFac hy
      cases n with
      | zero => trivial
      | succ n =>
        intro i
        rw [← fibRFac h i]
        exact M.map (SimplexCategory.δ i).op hx
  let j := SSet.Subcomplex.homOfLE hMP
  let x' : (M : SSet) _⦋n⦌ := ⟨x, hx⟩
  let y' : (M : SSet) _⦋n⦌ := ⟨y, hyM⟩
  have hP := fibRocar (preSPul A p)
    (x := j.app _ x') (y := j.app _ y') h
  have hM := fibRmap r (𝟙 _) (by simpa [j] using hrB) hP
  have he := hm _ _ _ hM
  change r.app _ (j.app _ x') = r.app _ (j.app _ y') at he
  have hpoint (z : (M : SSet) _⦋n⦌) : r.app _ (j.app _ z) = z :=
    congrFun (congrArg (fun t => t.app (op ⦋n⦌)) hr) z
  rw [hpoint, hpoint] at he
  exact congrArg Subtype.val he

private theorem strMSLeg {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {A : B.Subcomplex} {M₀ : E.Subcomplex} (h₀P : M₀ ≤ A.preimage p)
    (hm : IsMinimal (SSet.Subcomplex.homOfLE h₀P ≫ A.fromPreimage p))
    (hl : RelPLif (SSet.Subcomplex.homOfLE h₀P) (A.fromPreimage p)) :
    ∃ M : E.Subcomplex, ∃ h₀M : M₀ ≤ M,
      IsPullback (SSet.Subcomplex.homOfLE h₀M)
        (SSet.Subcomplex.homOfLE h₀P ≫ A.fromPreimage p) (M.ι ≫ p) A.ι ∧
      IsMinimal (M.ι ≫ p) ∧ Fibration (M.ι ≫ p) ∧
      ∃ (H : E ⊗ Δ[1] ⟶ E) (r : E ⟶ M),
        SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ M.ι ∧ M.ι ≫ r = 𝟙 (M : SSet) ∧
        H ≫ p = fst _ _ ≫ p ∧ M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι := by
  let P := A.preimage p
  let j := SSet.Subcomplex.homOfLE h₀P
  have hp := preSPul A p
  haveI : Fibration (A.fromPreimage p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro _ _ i hi
    letI := (mem_fibrations p) i hi
    constructor
    intro s t sq
    have he : CommSq (s ≫ P.ι) i p (t ≫ A.ι) := ⟨by
      rw [Category.assoc, hp.w, ← Category.assoc, sq.w, Category.assoc]⟩
    have hl : he.lift ≫ p = t ≫ A.ι := he.fac_right
    let l := hp.lift he.lift t hl
    refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := hp.lift_snd _ _ _ }
    apply hp.hom_ext
    · rw [Category.assoc, hp.lift_fst]
      exact he.fac_left
    · rw [Category.assoc, hp.lift_snd, sq.w]
  obtain ⟨K, r₀, hK₀, hK₁, hr₀, hKbase, hKfix⟩ := strRORlp hl.rlp
  have hr₀B : r₀ ≫ j ≫ A.fromPreimage p = A.fromPreimage p := by
    simpa [j, reassoc_of% hK₁] using congrArg (fun t => SSet.ι₁ ≫ t) hKbase
  have hsep := sepOMRet h₀P hr₀ hr₀B hm
  obtain ⟨M, hM, hsepM, hfibM, H, r, h₀, h₁, hr, hB, hfix, _⟩ :=
    relMRet h₀P hsep (K ≫ P.ι) r₀
      (by rw [← Category.assoc, hK₀, Category.id_comp])
      (by rw [← Category.assoc, hK₁, Category.assoc]; rfl)
      (by
        change K ≫ (A.preimage p).ι ≫ p = fst _ _ ≫ (A.preimage p).ι ≫ p
        rw [hp.w, ← Category.assoc K, hKbase, Category.assoc])
      (by rw [← Category.assoc, hKfix, Category.assoc]; rfl)
  have h₀M : M₀ ≤ M := hM ▸ inf_le_left
  refine ⟨M, h₀M, ?_, minOCSub hsepM, hfibM, H, r, h₀, h₁, hr, hB, hfix⟩
  have hs : SSet.Subcomplex.homOfLE h₀M ≫ M.ι ≫ p =
      (j ≫ A.fromPreimage p) ≫ A.ι := by
    rw [SSet.Subcomplex.homOfLE_ι_assoc, Category.assoc]
    change M₀.ι ≫ p = j ≫ (A.fromPreimage p ≫ A.ι)
    rw [← hp.w]
    rfl
  refine ⟨⟨hs⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ M₀.lift (s.fst ≫ M.ι) ?_) ?_ ?_ ?_⟩⟩
  · intro n y hy
    obtain ⟨x, rfl⟩ := hy
    rw [← hM]
    refine ⟨(s.fst.app n x).property, ?_⟩
    change p.app n ((s.fst.app n x).val) ∈ A.obj n
    have h : p.app n ((s.fst.app n x).val) = (s.snd.app n x).val :=
      congrFun (congrArg (fun f => f.app n) s.condition) x
    rw [h]
    exact (s.snd.app n x).property
  · intro s
    rw [← cancel_mono M.ι, Category.assoc]
    rfl
  · intro s
    rw [← cancel_mono A.ι, Category.assoc, ← hs, ← Category.assoc]
    exact s.condition
  · intro s m hs₁ _
    rw [← cancel_mono M₀.ι]
    change m ≫ SSet.Subcomplex.homOfLE h₀M ≫ M.ι = s.fst ≫ M.ι
    rw [← Category.assoc, hs₁]

open OMA.S_mo_321968 MonoidalCategory
open scoped unitInterval Simplicial

private def cylinderInl {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    B ⟶ doubleMappingCylinder ab.hom ac.hom :=
  TopCat.ofHom ⟨fun b => Quot.mk _ (Sum.inl b), continuous_quot_mk.comp continuous_inl⟩

private def cylinderInr {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    C ⟶ doubleMappingCylinder ab.hom ac.hom :=
  TopCat.ofHom ⟨fun c => Quot.mk _ (Sum.inr (Sum.inr c)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

open Topology

private theorem conIKif {K : CompHaus.{u}} {X : Type v}
    [t : TopologicalSpace X] (f : C(K, X)) :
    Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} X] f := by
  let P := (S : CompHaus.{u}) × C(S, X)
  let e : (Σ j : P, j.1) → X := fun ⟨j, x⟩ => j.2 x
  have he : Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} X] e :=
    continuous_coinduced_rng
  let j : P := ⟨K, f⟩
  exact @Continuous.comp K (Σ j : P, (j.1 : Type u)) X inferInstance inferInstance
    (TopologicalSpace.compactlyGenerated.{u} X) (@Sigma.mk P (fun i => (i.1 : Type u)) j) e he
    (@continuous_sigmaMk P (fun i => (i.1 : Type u)) inferInstance j)

private theorem conKI (X : TopCat.{u}) :
    Continuous[TopologicalSpace.compactlyGenerated.{u} X, inferInstance] (id : X → X) :=
  continuous_from_compactlyGenerated id (fun _ g => g.continuous)

private def kification (X : TopCat.{u}) : TopCat.{u} :=
  @TopCat.of X (TopologicalSpace.compactlyGenerated.{u} X)

private def kifCou (X : TopCat.{u}) : kification X ⟶ X :=
  let t := TopologicalSpace.compactlyGenerated.{u} X
  @TopCat.ofHom X X t X.str
    (@ContinuousMap.mk X X t X.str id (conKI X))

private theorem sinKEqu (X : TopCat.{u}) :
    IsIso (TopCat.toSSet.map (kifCou X)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  let D := SimplexCategory.toTop.{u}.obj n.unop
  constructor
  · intro f g h
    change ULift (D ⟶ kification X) at f g
    have he : f.down ≫ kifCou X = g.down ≫ kifCou X := congrArg ULift.down h
    apply ULift.ext
    apply TopCat.ext
    intro a
    exact congrArg (fun q : D ⟶ X => q.hom a) he
  · intro g
    let Y := ULift.{u} (stdSimplex ℝ (Fin (n.unop.len + 1)))
    let K := CompHaus.of Y
    let g' : C(K, X) := g.down.hom
    let t := TopologicalSpace.compactlyGenerated.{u} X
    have hc : Continuous[inferInstance,t] (fun x : Y => g' x) :=
      @conIKif K X X.str g'
    let f' : D ⟶ kification X :=
      @TopCat.ofHom Y X inferInstance t
        (@ContinuousMap.mk Y X inferInstance t (fun x => g' x) hc)
    refine ⟨⟨f'⟩, ?_⟩
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro a
    rfl

open scoped unitInterval

private abbrev RawMPat {C D : TopCat.{u}} (cd : C ⟶ D) :=
  {p : C × C(I, D) // p.2 1 = cd p.1}

private def mapPSpa {C D : TopCat.{u}} (cd : C ⟶ D) : TopCat.{u} :=
  TopCat.of (RawMPat cd)

private def mapPEva {C D : TopCat.{u}} (cd : C ⟶ D) : mapPSpa cd ⟶ D :=
  TopCat.ofHom ⟨fun x => x.1.2 0, (continuous_eval_const 0).comp
    (continuous_snd.comp continuous_subtype_val)⟩

private def mapPCon {C D : TopCat.{u}} (cd : C ⟶ D) : C ⟶ mapPSpa cd := by
  have hc : Continuous (ContinuousMap.const I : D → C(I, D)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  exact TopCat.ofHom ⟨fun x => ⟨(x, ContinuousMap.const I (cd x)), rfl⟩,
    Continuous.subtype_mk (continuous_id.prodMk (hc.comp cd.hom.continuous)) _⟩

private abbrev rawPPul {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :=
  TopCat.of (PathPullback bd.hom cd.hom)

private def rawPPFst {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :
    rawPPul bd cd ⟶ B :=
  TopCat.ofHom ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩

private def rawPPSnd {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :
    rawPPul bd cd ⟶ mapPSpa cd :=
  TopCat.ofHom ⟨fun x => ⟨x.1.2, x.2.2⟩, Continuous.subtype_mk
    (continuous_snd.comp continuous_subtype_val) _⟩

private theorem rawPPuliPul {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :
    IsPullback (rawPPFst bd cd) (rawPPSnd bd cd) bd (mapPEva cd) := by
  have h : rawPPFst bd cd ≫ bd = rawPPSnd bd cd ≫ mapPEva cd := by
    ext x
    exact x.2.1.symm
  refine ⟨⟨h⟩, ⟨PullbackCone.IsLimit.mk h (fun s => ?_) ?_ ?_ ?_⟩⟩
  · refine TopCat.ofHom ⟨fun x => ⟨(s.fst x, (s.snd x).1), ?_, (s.snd x).2⟩, ?_⟩
    · exact (congrArg (fun f : s.pt ⟶ D => f x) s.condition).symm
    · exact Continuous.subtype_mk (s.fst.hom.continuous.prodMk
        (continuous_subtype_val.comp s.snd.hom.continuous)) _
  · intro s
    ext x
    rfl
  · intro s
    ext x
    rfl
  · intro s m h₁ h₂
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f : s.pt ⟶ B => f x) h₁)
      (congrArg (fun f : s.pt ⟶ mapPSpa cd => (f x).1) h₂)

private theorem mapPCdef {C D : TopCat.{u}} (cd : C ⟶ D) :
    ∃ H : C(mapPSpa cd × I, mapPSpa cd),
      (∀ z : mapPSpa cd, H (z, 0) = z) ∧
      (∀ z : mapPSpa cd, H (z, 1) = mapPCon cd z.1.1) ∧
      (∀ x : C, ∀ t : I, H (mapPCon cd x, t) = mapPCon cd x) := by
  let r (z : (mapPSpa cd × I) × I) : I :=
    ⟨(z.1.2 : ℝ) + (1 - (z.1.2 : ℝ)) * (z.2 : ℝ), by
      have h := mul_nonneg (sub_nonneg.mpr z.1.2.2.2) z.2.2.1
      have h' := mul_le_mul_of_nonneg_left z.2.2.2 (sub_nonneg.mpr z.1.2.2.2)
      exact ⟨by linarith [z.1.2.2.1], by linarith⟩⟩
  have hr : Continuous r := by apply Continuous.subtype_mk; fun_prop
  let F : (mapPSpa cd × I) × I → D := fun z => z.1.1.1.2 (r z)
  have hF : Continuous F := continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).prodMk hr)
  let P : C(mapPSpa cd × I, C(I, D)) :=
    ⟨fun z => ⟨fun s => F (z, s), hF.comp (continuous_const.prodMk continuous_id)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ hF⟩
  have hP (z : mapPSpa cd × I) : P z 1 = cd z.1.1.1 := by
    have h : r (z, 1) = 1 := by apply Subtype.ext; change (z.2 : ℝ) + (1 - (z.2 : ℝ)) * 1 = (1 : ℝ); ring
    change z.1.1.2 (r (z, 1)) = _
    rw [h]
    exact z.1.2
  let H : C(mapPSpa cd × I, mapPSpa cd) :=
    ⟨fun z => ⟨(z.1.1.1, P z), hP z⟩,
      Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk P.continuous) _⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change (z.1.1, P (z, 0)) = z.1
    refine Prod.ext (α := C) (β := C(I, D)) rfl (ContinuousMap.ext fun s => ?_)
    have hs : r ((z, 0), s) = s := by
      apply Subtype.ext
      change 0 + (1 - 0) * (s : ℝ) = (s : ℝ)
      ring
    change z.1.2 (r ((z, 0), s)) = z.1.2 s
    exact congrArg z.1.2 hs
  · intro z
    apply Subtype.ext
    change (z.1.1, P (z, 1)) = (z.1.1, ContinuousMap.const I (cd z.1.1))
    refine Prod.ext (α := C) (β := C(I, D)) rfl (ContinuousMap.ext fun s => ?_)
    have hs : r ((z, 1), s) = 1 := by
      apply Subtype.ext
      change 1 + (1 - 1) * (s : ℝ) = (1 : ℝ)
      ring
    change z.1.2 (r ((z, 1), s)) = cd z.1.1
    rw [hs]
    exact z.2
  · intro x t
    rfl

private lemma simMsAapp {n : ℕ} (i : Fin (n + 1))
    (x : stdSimplex ℝ (Fin n)) (j : Fin n) :
    stdSimplex.map i.succAbove x (i.succAbove j) = x j := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val _ = _
  rw [FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single j]
  · rfl
  · intro k hk hkj
    exact (hkj (Fin.succAbove_right_injective (Finset.mem_filter.mp hk).2)).elim
  · intro hj
    exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

private lemma simMsAzer {n : ℕ} (i : Fin (n + 1))
    (x : stdSimplex ℝ (Fin n)) : stdSimplex.map i.succAbove x i = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val _ = _
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun j hj => (Fin.succAbove_ne i j (Finset.mem_filter.mp hj).2).elim

private lemma simMsAinj {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (stdSimplex.map (S := ℝ) i.succAbove) := by
  intro x y eq
  ext j
  simpa only [simMsAapp] using
    congrArg (fun z : stdSimplex ℝ (Fin (n + 1)) => z (i.succAbove j)) eq

private noncomputable def simFInv {n : ℕ} (i : Fin (n + 1)) :
    C({x : stdSimplex ℝ (Fin (n + 1)) // x i = 0}, stdSimplex ℝ (Fin n)) := by
  refine ⟨fun x => ⟨fun j => x.val (i.succAbove j), by
    constructor
    · exact fun j => stdSimplex.zero_le x.val _
    · have hh := Fin.sum_univ_succAbove (x.val : Fin (n + 1) → ℝ) i
      rw [show (x.val : Fin (n + 1) → ℝ) i = 0 from x.property, zero_add] at hh
      exact hh.symm.trans (stdSimplex.sum_eq_one x.val)⟩,
    ?_⟩
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (((continuous_apply (i.succAbove j)).comp continuous_subtype_val).comp
    continuous_subtype_val)

private lemma simFIspe {n : ℕ} (i : Fin (n + 1))
    (x : {x : stdSimplex ℝ (Fin (n + 1)) // x i = 0}) :
    stdSimplex.map i.succAbove (simFInv i x) = x.val := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · rw [simMsAzer, x.property]
  · exact simMsAapp i (simFInv i x) j

private lemma simFZImp (i j : Fin 2) (hij : i < j)
    (x : stdSimplex ℝ (Fin 2)) (hi : x i = 0) (hj : x j = 0) : False := by
  have hsum := stdSimplex.sum_eq_one x
  have hsum' := Fin.sum_univ_succAbove (x : Fin 2 → ℝ) i
  have he : i.succAbove 0 = j := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.ne'
    have : k = 0 := Subsingleton.elim _ _
    rwa [this] at hk
  have hz : (∑ k, x k) = 0 := hsum'.trans (by simp only [Fin.sum_univ_one, hi, he, hj, add_zero])
  exact zero_ne_one (hz.symm.trans hsum)

private lemma simFCom {n : ℕ} {X : Type u} {i j : Fin (n + 3)}
    (f : stdSimplex ℝ (Fin (n + 2)) → X) (g : stdSimplex ℝ (Fin (n + 2)) → X)
    (hij : i < j)
    (h : ∀ z : stdSimplex ℝ (Fin (n + 1)),
      f (stdSimplex.map (j.pred (Fin.ne_zero_of_lt hij)).succAbove z) =
      g (stdSimplex.map (i.castPred (Fin.ne_last_of_lt hij)).succAbove z))
    (x : stdSimplex ℝ (Fin (n + 3))) (hi : x i = 0) (hj : x j = 0) :
    f (simFInv i ⟨x, hi⟩) = g (simFInv j ⟨x, hj⟩) := by
  let a := i.castPred (Fin.ne_last_of_lt hij)
  let b := j.pred (Fin.ne_zero_of_lt hij)
  have ha : a.castSucc = i := Fin.castSucc_castPred _ _
  have hb : b.succ = j := Fin.succ_pred _ _
  have hab : a ≤ b := by
    have hval := Fin.lt_iff_val_lt_val.mp hij
    rw [← ha, ← hb] at hval
    simp only [Fin.val_castSucc, Fin.val_succ] at hval
    exact Fin.le_iff_val_le_val.mpr (by omega)
  let y := simFInv i ⟨x, hi⟩
  have hby : y b = 0 := by
    change x (i.succAbove b) = 0
    rw [← ha, Fin.succAbove_castSucc_of_le _ _ hab, hb, hj]
  let z := simFInv b ⟨y, hby⟩
  have hzi : stdSimplex.map b.succAbove z = y := simFIspe b ⟨y, hby⟩
  have hd : (i.succAbove ∘ b.succAbove) = j.succAbove ∘ a.succAbove := by
    funext q
    have e := SimplexCategory.δ_comp_δ hab
    exact congrArg (fun (t : ⦋n⦌ ⟶ ⦋n + 2⦌) => t.toOrderHom q)
      (by simpa only [ha, hb] using e.symm)
  have hzj : stdSimplex.map a.succAbove z = simFInv j ⟨x, hj⟩ := by
    apply simMsAinj j
    rw [simFIspe, stdSimplex.map_comp_apply, ← hd,
      ← stdSimplex.map_comp_apply, hzi, simFIspe]
  exact (congrArg f hzi).symm.trans ((h z).trans (congrArg g hzj))

private theorem gluSFac {n : ℕ} {X : Type u} [TopologicalSpace X]
    (J : Set (Fin (n + 2))) (f : ∀ i : J, C(stdSimplex ℝ (Fin (n + 1)), X))
    (hf : ∀ (i j : J), i.val < j.val → ∀ (x : stdSimplex ℝ (Fin (n + 2)))
        (hi : x i.val = 0) (hj : x j.val = 0),
        f i (simFInv i.val ⟨x, hi⟩) = f j (simFInv j.val ⟨x, hj⟩)) :
    ∃ g : C({x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : J, x i.val = 0}, X),
      ∀ (i : J) (x : stdSimplex ℝ (Fin (n + 1))),
        g ⟨stdSimplex.map i.val.succAbove x, i, simMsAzer i.val x⟩ = f i x := by
  classical
  let A := {x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : J, x i.val = 0}
  let D (i : J) : Set A := {x | x.val i.val = 0}
  let G (x : A) : X := f x.property.choose
    (simFInv x.property.choose.val ⟨x.val, x.property.choose_spec⟩)
  have he (i : J) (x : A) (hi : x ∈ D i) :
      G x = f i (simFInv i.val ⟨x.val, hi⟩) := by
    let j := x.property.choose
    have hj : x.val j.val = 0 := x.property.choose_spec
    change f j (simFInv j.val ⟨x.val, hj⟩) = _
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · exact hf j i hlt x.val hj hi
    · obtain rfl : j = i := Subtype.ext heq
      rfl
    · exact (hf i j hgt x.val hi hj).symm
  have hG : Continuous G := by
    apply (locallyFinite_of_finite D).continuous
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact x.property
    · intro i
      exact isClosed_eq ((continuous_apply i.val).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · intro i
      rw [continuousOn_iff_continuous_restrict]
      have hh : Continuous (fun x : D i => f i (simFInv i.val
          ⟨x.val.val, x.property⟩)) :=
        (f i).continuous.comp ((simFInv i.val).continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
      exact hh.congr (fun x => (he i x.val x.property).symm)
  refine ⟨⟨G, hG⟩, fun i x => (he i _ (simMsAzer i.val x)).trans ?_⟩
  apply congrArg (f i)
  exact simMsAinj i.val (simFIspe i.val _)

private noncomputable def sinSMap {X : TopCat.{u}} {n : ℕ}
    (s : Δ[n] ⟶ TopCat.toSSet.obj X) : C(stdSimplex ℝ (Fin (n + 1)), X) :=
  X.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv s)

private theorem sinSMfac {X : TopCat.{u}} {n : ℕ}
    (s : Δ[n + 1] ⟶ TopCat.toSSet.obj X) (i : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    sinSMap (SSet.stdSimplex.δ i ≫ s) x =
      sinSMap s (stdSimplex.map i.succAbove x) := by
  simp only [sinSMap, SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply]

private theorem sinSMcom {X Y : TopCat.{u}} {n : ℕ}
    (s : Δ[n] ⟶ TopCat.toSSet.obj X) (f : X ⟶ Y)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    sinSMap (s ≫ TopCat.toSSet.map f) x = f (sinSMap s x) := by
  rw [sinSMap, SSet.yonedaEquiv_comp]
  rfl

private theorem sinSMinj {X : TopCat.{u}} {n : ℕ} :
    Function.Injective (sinSMap (X := X) (n := n)) :=
  (X.toSSetObjEquiv (op ⦋n⦌)).injective.comp SSet.yonedaEquiv.injective

private theorem sinHMap {X : TopCat.{u}} {n : ℕ} (k : Fin (n + 2))
    (s : (Λ[n + 1, k] : SSet) ⟶ TopCat.toSSet.obj X) :
    ∃ g : C({x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : Fin (n + 2), i ≠ k ∧ x i = 0}, X),
      ∀ (i : Fin (n + 2)) (hi : i ≠ k) (x : stdSimplex ℝ (Fin (n + 1))),
        g ⟨stdSimplex.map i.succAbove x, i, hi, simMsAzer i x⟩ =
          sinSMap (SSet.horn.ι k i hi ≫ s) x := by
  let J : Set (Fin (n + 2)) := {i | i ≠ k}
  have hc := SSet.horn.IsCompatible.of_hom s
  obtain ⟨g, hg⟩ := gluSFac J (fun i => sinSMap (SSet.horn.ι k i.val i.property ≫ s))
      (by
        cases n with
        | zero => exact fun i j hij x hi hj => (simFZImp i.val j.val hij x hi hj).elim
        | succ n =>
          intro i j hij x hi hj
          apply simFCom _ _ hij _ x hi hj
          intro z
          rw [← sinSMfac, ← sinSMfac, hc.δ_pred_comp _ _ _ _ hij])
  let e : C({x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : Fin (n + 2), i ≠ k ∧ x i = 0},
      {x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : J, x i.val = 0}) :=
    by
      have h (x : {x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : Fin (n + 2), i ≠ k ∧ x i = 0}) :
          ∃ i : J, x.val i.val = 0 := by
        obtain ⟨i, hi, hx⟩ := x.property
        exact ⟨⟨i, hi⟩, hx⟩
      exact ⟨fun x => ⟨x.val, h x⟩, Continuous.subtype_mk continuous_subtype_val h⟩
  exact ⟨g.comp e, fun i hi x => hg ⟨i, hi⟩ x⟩

private theorem mapPEAArc {C D : TopCat.{u}} (cd : C ⟶ D)
    {X : Type v} [TopologicalSpace X] (A : Set X) (F : C(X, D))
    (g : C(A, mapPSpa cd)) (hg : ∀ a : A, mapPEva cd (g a) = F a.val)
    (r : C(X, A)) (w : C(X, ℝ)) (L : C(X × ℝ, X))
    (hw : ∀ x, 0 ≤ w x)
    (hL₀ : ∀ x, L (x, 0) = x) (hL₁ : ∀ x, L (x, w x) = (r x).val)
    (hr : ∀ a : A, r a.val = a) (hwA : ∀ a : A, w a.val = 0) :
    ∃ G : C(X, mapPSpa cd),
      (∀ a : A, G a.val = g a) ∧ (∀ x, mapPEva cd (G x) = F x) := by
  classical
  let q : X × I → ℝ := fun z => (1 + w z.1) * (z.2 : ℝ) - w z.1
  have hq : Continuous q := by
    exact ((continuous_const.add (w.continuous.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).sub (w.continuous.comp continuous_fst)
  let clip : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hc : Continuous clip := continuous_projIcc
  have hiz (x : I) : clip (x : ℝ) = x := Set.projIcc_val zero_le_one x
  let G₀ : X × I → D := fun z => F (L (z.1, w z.1 + q z))
  let G₁ : X × I → D := fun z => (g (r z.1)).1.2 (clip (q z))
  have h₀ : Continuous G₀ := F.continuous.comp (L.continuous.comp
    (continuous_fst.prodMk ((w.continuous.comp continuous_fst).add hq)))
  have hp : Continuous (fun x : X => (g (r x)).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (g.continuous.comp r.continuous))
  have h₁ : Continuous G₁ := continuous_eval.comp ((hp.comp continuous_fst).prodMk (hc.comp hq))
  let S := q ⁻¹' Set.Iic 0
  let G' := S.piecewise G₀ G₁
  have hG' : Continuous G' := by
    apply Continuous.piecewise _ h₀ h₁
    intro z hz
    have hz' : q z = 0 := frontier_Iic_subset _ (hq.frontier_preimage_subset _ hz)
    change F (L (z.1, w z.1 + q z)) = (g (r z.1)).1.2 (clip (q z))
    rw [hz', add_zero, hL₁, ← show ((0 : I) : ℝ) = 0 from rfl, hiz]
    exact (hg (r z.1)).symm
  let P : C(X, C(I, D)) :=
    ⟨fun x => ⟨fun s => G' (x, s), hG'.comp (continuous_const.prodMk continuous_id)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ hG'⟩
  have hP₁ (x : X) : P x 1 = cd (g (r x)).1.1 := by
    have hq₁ : q (x, 1) = 1 := by simp [q]
    have hn : (x, (1 : I)) ∉ S := by simp [S, hq₁]
    change S.piecewise G₀ G₁ (x, 1) = _
    rw [Set.piecewise_eq_of_notMem S G₀ G₁ hn]
    change (g (r x)).1.2 (clip (q (x, 1))) = _
    rw [hq₁, ← show ((1 : I) : ℝ) = 1 from rfl, hiz]
    exact (g (r x)).2
  have hP₀ (x : X) : P x 0 = F x := by
    have hq₀ : q (x, 0) = -w x := by simp [q]
    have hn : (x, (0 : I)) ∈ S := by simpa [S, hq₀] using hw x
    change S.piecewise G₀ G₁ (x, 0) = _
    rw [Set.piecewise_eq_of_mem S G₀ G₁ hn]
    change F (L (x, w x + q (x, 0))) = _
    rw [hq₀, add_neg_cancel, hL₀]
  let G : C(X, mapPSpa cd) :=
    ⟨fun x => ⟨((g (r x)).1.1, P x), hP₁ x⟩, Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp
        (g.continuous.comp r.continuous))).prodMk P.continuous) _⟩
  refine ⟨G, ?_, hP₀⟩
  intro a
  apply Subtype.ext
  change ((g (r a.val)).1.1, P a.val) = (g a).1
  rw [hr]
  refine Prod.ext (α := C) (β := C(I, D)) rfl (ContinuousMap.ext fun s => ?_)
  have hq' : q (a.val, s) = (s : ℝ) := by simp [q, hwA]
  change S.piecewise G₀ G₁ (a.val, s) = _
  by_cases hs : s = 0
  · subst s
    exact (hP₀ a.val).trans (hg a).symm
  · have hn : (a.val, s) ∉ S := by
      change ¬q (a.val, s) ≤ 0
      rw [hq']
      exact not_le.mpr (lt_of_le_of_ne s.2.1 (fun e => hs (Subtype.ext e.symm)))
    rw [Set.piecewise_eq_of_notMem S G₀ G₁ hn]
    change (g (r a.val)).1.2 (clip (q (a.val, s))) = _
    rw [hq', hiz, hr]

private theorem geoHArc {ι : Type u} [Fintype ι] [Nontrivial ι] (k : ι) :
    let A := setOf (fun x : stdSimplex ℝ ι => ∃ i : ι, i ≠ k ∧ x i = 0)
    ∃ (r : C(stdSimplex ℝ ι, A)) (w : C(stdSimplex ℝ ι, ℝ))
      (L : C(stdSimplex ℝ ι × ℝ, stdSimplex ℝ ι)),
      (∀ x, 0 ≤ w x) ∧ (∀ x, L (x, 0) = x) ∧
      (∀ x, L (x, w x) = (r x).val) ∧
      (∀ a : A, r a.val = a) ∧ (∀ a : A, w a.val = 0) := by
  classical
  let S := Finset.univ.erase k
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_ne k
    exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
  let w (x : stdSimplex ℝ ι) := S.inf' hS x.val
  have hw : Continuous w := Continuous.finset_inf'_apply hS fun i _ =>
    (continuous_apply i).comp continuous_subtype_val
  have hw_nonneg (x : stdSimplex ℝ ι) : 0 ≤ w x := by
    dsimp only [w]
    rw [Finset.le_inf'_iff]
    exact fun i _ => x.2.1 i
  have hw_le (x : stdSimplex ℝ ι) (i : ι) (hi : i ≠ k) : w x ≤ x i :=
    Finset.inf'_le x.val (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  let shift (z : stdSimplex ℝ ι × ℝ) := max 0 (min (w z.1) z.2)
  have hd : Continuous shift := continuous_const.max ((hw.comp continuous_fst).min continuous_snd)
  have hd₀ (z : stdSimplex ℝ ι × ℝ) : 0 ≤ shift z := le_max_left _ _
  have hd₁ (z : stdSimplex ℝ ι × ℝ) : shift z ≤ w z.1 :=
    max_le (hw_nonneg z.1) (min_le_left _ _)
  have hshift (x : stdSimplex ℝ ι) : shift (x, w x) = w x := by
    simp [shift, hw_nonneg]
  let G (z : stdSimplex ℝ ι × ℝ) (i : ι) :=
    z.1 i - shift z + if i = k then (Fintype.card ι : ℝ) * shift z else 0
  have hG (z : stdSimplex ℝ ι × ℝ) : G z ∈ stdSimplex ℝ ι := by
    constructor
    · intro i
      by_cases hi : i = k
      · subst i
        have hc : (1 : ℝ) ≤ Fintype.card ι := by
          exact_mod_cast Fintype.card_pos
        have hp := hd₀ z
        have hh := mul_nonneg (sub_nonneg.mpr hc) hp
        dsimp only [G]
        rw [if_pos (rfl : k = k)]
        change 0 ≤ z.1.val k - shift z + (Fintype.card ι : ℝ) * shift z
        have := z.1.2.1 k
        nlinarith
      · have hh := (hd₁ z).trans (hw_le z.1 i hi)
        simpa only [G, hi, if_false, add_zero] using sub_nonneg.mpr hh
    · simp only [G, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [stdSimplex.sum_eq_one]
      ring
  let L : C(stdSimplex ℝ ι × ℝ, stdSimplex ℝ ι) :=
    ⟨fun z => ⟨G z, hG z⟩, Continuous.subtype_mk (continuous_pi fun i => by
      dsimp only [G]
      exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).sub hd).add
        (by split_ifs; exact continuous_const.mul hd; exact continuous_const)) _⟩
  let A := setOf (fun x : stdSimplex ℝ ι => ∃ i : ι, i ≠ k ∧ x i = 0)
  have hL₀ (x : stdSimplex ℝ ι) : L (x, 0) = x := by
    apply Subtype.ext
    funext i
    change G (x, 0) i = x i
    simp [G, shift, hw_nonneg]
  have hL₁ (x : stdSimplex ℝ ι) : L (x, w x) ∈ A := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hS x.val
    have hik := (Finset.mem_erase.mp hi).1
    refine ⟨i, hik, ?_⟩
    change G (x, w x) i = 0
    change w x = x i at he
    simp only [G, hshift, if_neg hik, add_zero]
    rw [he, sub_self]
  let r : C(stdSimplex ℝ ι, A) :=
    ⟨fun x => ⟨L (x, w x), hL₁ x⟩, Continuous.subtype_mk
      (L.continuous.comp (continuous_id.prodMk hw)) _⟩
  have hwA (a : A) : w a.val = 0 := by
    obtain ⟨i, hi, he⟩ := a.property
    exact le_antisymm ((hw_le a.val i hi).trans he.le) (hw_nonneg a.val)
  refine ⟨r, ⟨w, hw⟩, L, hw_nonneg, hL₀, fun _ => rfl, ?_, hwA⟩
  intro a
  apply Subtype.ext
  change L (a.val, w a.val) = a.val
  rw [hwA, hL₀]

private theorem sinMPEfib {C D : TopCat.{u}} (cd : C ⟶ D) :
    Fibration (TopCat.toSSet.map (mapPEva cd)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  constructor
  intro s t sq
  obtain ⟨g, hg⟩ := sinHMap k s
  let F := sinSMap t
  have he (a : {x : stdSimplex ℝ (Fin (n + 2)) // ∃ j : Fin (n + 2), j ≠ k ∧ x j = 0}) :
      mapPEva cd (g a) = F a.val := by
    obtain ⟨j, hj, hz⟩ := a.property
    let x := simFInv j ⟨a.val, hz⟩
    have hx : stdSimplex.map j.succAbove x = a.val := simFIspe j ⟨a.val, hz⟩
    have ha : (⟨stdSimplex.map j.succAbove x, j, hj, simMsAzer j x⟩ :
        {x : stdSimplex ℝ (Fin (n + 2)) // ∃ j : Fin (n + 2), j ≠ k ∧ x j = 0}) = a :=
      Subtype.ext hx
    have hw : (SSet.horn.ι k j hj ≫ s) ≫ TopCat.toSSet.map (mapPEva cd) =
        SSet.stdSimplex.δ j ≫ t := by
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι]
    rw [← ha, hg j hj, ← sinSMcom, hw, sinSMfac]
  obtain ⟨r, w, L, hw, hL₀, hL₁, hr, hwA⟩ := geoHArc k
  obtain ⟨G, hG, hp⟩ := mapPEAArc cd _ F g he r w L hw hL₀ hL₁ hr hwA
  let l := SSet.yonedaEquiv.symm ((mapPSpa cd).toSSetObjEquiv (op ⦋n + 1⦌) |>.symm G)
  have hl : sinSMap l = G := by simp [l, sinSMap]
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply SSet.horn.hom_ext'
    intro j hj
    rw [← Category.assoc, SSet.horn.ι_ι]
    apply sinSMinj
    apply ContinuousMap.ext
    intro x
    rw [sinSMfac, hl, ← hg j hj x]
    exact hG ⟨stdSimplex.map j.succAbove x, j, hj, simMsAzer j x⟩
  · apply sinSMinj
    apply ContinuousMap.ext
    intro x
    rw [sinSMcom, hl]
    exact hp x

private theorem sinKCom (X : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n k f hf
  let s := hf.desc
  obtain ⟨g, hg⟩ := sinHMap k s
  obtain ⟨r, _, _, _, _, _, hr, _⟩ := geoHArc k
  let G := g.comp r
  let l := SSet.yonedaEquiv.symm ((X.toSSetObjEquiv (op ⦋n + 1⦌)).symm G)
  have hl : sinSMap l = G := by simp [l, sinSMap]
  refine ⟨l, ?_⟩
  intro j hj
  rw [← hf.ι_desc j hj]
  apply sinSMinj
  apply ContinuousMap.ext
  intro x
  rw [sinSMfac, hl, ← hg j hj x]
  exact congrArg g (hr ⟨stdSimplex.map j.succAbove x, j, hj, simMsAzer j x⟩)

open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

private def mapPSou {C D : TopCat.{u}} (cd : C ⟶ D) :
    mapPSpa cd ⟶ C :=
  TopCat.ofHom ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

private noncomputable def sinPri {X Y : TopCat.{u}} (H : X ⊗ TopCat.I ⟶ Y) :
    TopCat.toSSet.obj X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y :=
  TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI ≫
    Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map H

private theorem sinPwRig {X Y Z : TopCat.{u}}
    (i : X ⟶ Y) (H : Y ⊗ TopCat.I ⟶ Z) :
    TopCat.toSSet.map i ▷ Δ[1] ≫ sinPri H = sinPri (i ▷ TopCat.I ≫ H) := by
  simp only [sinPri, ← MonoidalCategory.whisker_exchange_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, TopCat.toSSet.map_comp, Category.assoc]

private theorem sinPpro {X Y : TopCat.{u}} (i : X ⟶ Y) :
    sinPri (fst _ _ ≫ i) = fst _ _ ≫ TopCat.toSSet.map i := by
  simp only [sinPri, TopCat.toSSet.map_comp, Category.assoc,
    Functor.Monoidal.μ_fst_assoc, whiskerLeft_fst_assoc]

private theorem sinMPCret {C D : TopCat.{u}} (cd : C ⟶ D) :
    ∃ H : TopCat.toSSet.obj (mapPSpa cd) ⊗ Δ[1] ⟶ TopCat.toSSet.obj (mapPSpa cd),
      SSet.ι₀ ≫ H = 𝟙 _ ∧
      SSet.ι₁ ≫ H = TopCat.toSSet.map (mapPSou cd) ≫ TopCat.toSSet.map (mapPCon cd) ∧
      TopCat.toSSet.map (mapPCon cd) ▷ Δ[1] ≫ H = fst _ _ ≫ TopCat.toSSet.map (mapPCon cd) ∧
      TopCat.toSSet.map (mapPCon cd) ≫ TopCat.toSSet.map (mapPSou cd) = 𝟙 _ := by
  obtain ⟨K, h₀, h₁, hfix⟩ := mapPCdef cd
  let K' : mapPSpa cd ⊗ TopCat.I ⟶ mapPSpa cd :=
    TopCat.ofHom ⟨fun z => K (z.1, z.2.down), K.continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))⟩
  have e₀ : TopCat.ι₀ ≫ K' = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    exact h₀
  have e₁ : TopCat.ι₁ ≫ K' = mapPSou cd ≫ mapPCon cd := by
    apply ConcreteCategory.hom_ext
    exact h₁
  have efix : mapPCon cd ▷ TopCat.I ≫ K' = fst _ _ ≫ mapPCon cd := by
    apply ConcreteCategory.hom_ext
    intro z
    exact hfix z.1 z.2.down
  refine ⟨sinPri K', ?_, ?_, ?_, ?_⟩
  · simp only [sinPri, SSet.stdSimplex.ι₀_whiskerLeft_toSSetObjI_μ_assoc,
      ← TopCat.toSSet.map_comp, e₀, TopCat.toSSet.map_id]
  · simp only [sinPri, SSet.stdSimplex.ι₁_whiskerLeft_toSSetObjI_μ_assoc,
      ← TopCat.toSSet.map_comp, e₁]
  · rw [sinPwRig, efix, sinPpro]
  · rw [← TopCat.toSSet.map_comp, show mapPCon cd ≫ mapPSou cd = 𝟙 _ from rfl,
      TopCat.toSSet.map_id]

open scoped Topology

private def patCMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} q => ZerothHomotopy.sound (q.map f.hom.continuous))

private theorem patCMcom {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    patCMap (f ≫ g) = patCMap g ∘ patCMap f := by
  funext x
  induction x using ZerothHomotopy.rec with
  | mk x => rfl

private theorem homGMcom {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : X) :
    homotopyGroupMap (f ≫ g).hom n x =
      homotopyGroupMap g.hom n (f x) ∘ homotopyGroupMap f.hom n x := by
  funext a
  refine Quotient.inductionOn a ?_
  intro p
  rfl

private theorem weaHEosRet {X Y : TopCat.{u}}
    (i : X ⟶ Y) (r : Y ⟶ X) (hri : ∀ x, r (i x) = x) (H : C(Y × I, Y))
    (h₀ : ∀ y, H (y, 0) = y) (h₁ : ∀ y, H (y, 1) = i (r y))
    (hfix : ∀ x t, H (i x, t) = i x) : IsWeakHomotopyEquivalence i.hom := by
  change Function.Bijective (patCMap i) ∧ _
  constructor
  · have hleft : Function.LeftInverse (patCMap r) (patCMap i) := by
      intro a
      induction a using ZerothHomotopy.rec with
      | mk x => exact congrArg ZerothHomotopy.mk (hri x)
    refine ⟨hleft.injective, ?_⟩
    intro b
    induction b using ZerothHomotopy.rec with
    | mk y =>
      refine ⟨ZerothHomotopy.mk (r y), (ZerothHomotopy.sound ?_).symm⟩
      exact { toFun := fun t => H (y, t)
              continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
              source' := h₀ y
              target' := h₁ y }
  · intro n _ x
    let rLoop (b : GenLoop (Fin n) Y (i x)) : GenLoop (Fin n) X x :=
      ⟨r.hom.comp b.val, fun z hz => (congrArg r (b.property z hz)).trans (hri x)⟩
    let rMap : HomotopyGroup.Pi n Y (i x) → HomotopyGroup.Pi n X x :=
      Quotient.map rLoop fun a b h => ContinuousMap.HomotopicRel.comp_continuousMap h r.hom
    have hleft : Function.LeftInverse rMap (homotopyGroupMap i.hom n x) := by
      intro a
      refine Quotient.inductionOn a ?_
      intro p
      apply congrArg (Quotient.mk _)
      apply GenLoop.ext
      exact fun z => hri (p z)
    refine ⟨hleft.injective, ?_⟩
    intro b
    refine Quotient.inductionOn b ?_
    intro q
    refine ⟨Quotient.mk _ (rLoop q), ?_⟩
    apply Eq.symm
    apply Quotient.sound
    refine ⟨{ toHomotopy :=
                { toContinuousMap :=
                    ⟨fun z => H (q z.2, z.1), H.continuous.comp
                      ((q.val.continuous.comp continuous_snd).prodMk continuous_fst)⟩
                  map_zero_left := fun z => h₀ (q z)
                  map_one_left := fun z => h₁ (q z) }
              prop' := ?_ }⟩
    intro t z hz
    change H (q z, t) = q z
    have hq : q z = i x := q.property z hz
    rw [hq, hfix]

private theorem mapPCwHEqu {C D : TopCat.{u}} (cd : C ⟶ D) :
    IsWeakHomotopyEquivalence (mapPCon cd).hom := by
  obtain ⟨H, h₀, h₁, hfix⟩ := mapPCdef cd
  exact weaHEosRet
    (mapPCon cd) (mapPSou cd) (fun _ => rfl) H h₀ h₁ hfix

private def geoBou (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1))) :=
  setOf fun x => ∃ i, x i = 0

private theorem simMmgBou {n : ℕ} {m : SimplexCategory}
    (θ : m ⟶ ⦋n⦌) (hθ : ¬Function.Surjective θ.toOrderHom)
    (x : stdSimplex ℝ (Fin (m.len + 1))) :
    stdSimplex.map θ x ∈ geoBou n := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hθ
  refine ⟨i, ?_⟩
  change FunOnFinite.linearMap ℝ ℝ θ.toOrderHom x.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun j hj => hi ⟨j, (Finset.mem_filter.mp hj).2⟩ |>.elim

private noncomputable def geoBPar {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (x : (∂Δ[n] : SSet.{u}).obj m) :
    C(stdSimplex ℝ (Fin (m.unop.len + 1)), geoBou n) :=
  ⟨fun z => ⟨stdSimplex.map (SSet.stdSimplex.objEquiv x.val) z,
      simMmgBou _ x.property z⟩,
    Continuous.subtype_mk (stdSimplex.continuous_map _) _⟩

private theorem bouOEmap {n : ℕ} {m m' : SimplexCategory}
    (θ : m' ⟶ m) (x : (∂Δ[n] : SSet.{u}).obj (op m)) :
    SSet.stdSimplex.objEquiv (((∂Δ[n] : SSet.{u}).map θ.op x).val) =
      θ ≫ SSet.stdSimplex.objEquiv x.val := rfl

set_option maxHeartbeats 800000 in
private theorem geoBPnat {n : ℕ} {m m' : SimplexCategory}
    (θ : m' ⟶ m) (x : (∂Δ[n] : SSet.{u}).obj (op m)) :
    geoBPar ((∂Δ[n] : SSet.{u}).map θ.op x) =
      (geoBPar x).comp ⟨stdSimplex.map θ, stdSimplex.continuous_map _⟩ := by
  refine ContinuousMap.ext (fun z => ?_)
  let f := SSet.stdSimplex.objEquiv (((∂Δ[n] : SSet.{u}).map θ.op x).val)
  let g := SSet.stdSimplex.objEquiv x.val
  have hfg : f = θ ≫ g := bouOEmap θ x
  have h₁ : stdSimplex.map f z = stdSimplex.map (θ ≫ g) z :=
    congrArg (fun k : m' ⟶ ⦋n⦌ => stdSimplex.map k z) hfg
  have h₂ : stdSimplex.map (θ ≫ g) z = stdSimplex.map g (stdSimplex.map θ z) :=
    (stdSimplex.map_comp_apply θ.toOrderHom g.toOrderHom z).symm
  exact Subtype.ext (h₁.trans h₂)

private noncomputable def sinGBApp {X : TopCat.{u}} {n : ℕ}
    (g : C(geoBou n, X)) (m : SimplexCategoryᵒᵖ) (x : (∂Δ[n] : SSet.{u}).obj m) :
    (TopCat.toSSet.obj X).obj m :=
  (X.toSSetObjEquiv m).symm (g.comp (geoBPar x))

private theorem sinGBAnat {X : TopCat.{u}} {n : ℕ}
    (g : C(geoBou n, X)) {m m' : SimplexCategory}
    (θ : m' ⟶ m) (x : (∂Δ[n] : SSet.{u}).obj (op m)) :
    sinGBApp g (op m') ((∂Δ[n] : SSet.{u}).map θ.op x) =
      (TopCat.toSSet.obj X).map θ.op (sinGBApp g (op m) x) := by
  unfold sinGBApp
  rw [geoBPnat, ← ContinuousMap.comp_assoc]
  exact (TopCat.toSSetObjEquiv_symm_naturality θ _).symm

private noncomputable def sinGBou {X : TopCat.{u}} {n : ℕ}
    (g : C(geoBou n, X)) : (∂Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X where
  app m := ↾sinGBApp g m
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact sinGBAnat g θ.unop x

set_option maxHeartbeats 1000000 in
private theorem sinGBfac {X : TopCat.{u}} {n : ℕ}
    (g : C(geoBou (n + 1), X)) (i : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    sinSMap (SSet.boundary.ι i ≫ sinGBou g) x =
      g ⟨stdSimplex.map i.succAbove x, i, simMsAzer i x⟩ := by
  rw [sinSMap, SSet.yonedaEquiv_comp]
  simp only [sinGBou, sinGBApp, Equiv.apply_symm_apply]
  rfl

private theorem sinBLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι (TopCat.toSSet.map p))
    (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), Y)) (g : C(geoBou n, X))
    (h : ∀ x : geoBou n, p (g x) = f x.val) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), X),
      (∀ x : geoBou n, F x.val = g x) ∧ ∀ x, p (F x) = f x := by
  let s := sinGBou g
  let t := SSet.yonedaEquiv.symm ((Y.toSSetObjEquiv (op ⦋n⦌)).symm f)
  have ht : sinSMap t = f := by simp [t, sinSMap]
  have hs : CommSq s (SSet.boundary.{u} n).ι (TopCat.toSSet.map p) t := by
    constructor
    cases n with
    | zero => exact SSet.boundary.hom_ext₀
    | succ n =>
      apply SSet.boundary.hom_ext
      intro i
      simp only [← Category.assoc, SSet.boundary.ι_ι]
      apply sinSMinj
      ext x
      rw [sinSMcom, sinGBfac, sinSMfac, ht]
      exact h ⟨stdSimplex.map i.succAbove x, i, simMsAzer i x⟩
  letI := hp n
  refine ⟨sinSMap hs.lift, ?_, ?_⟩
  · intro a
    obtain ⟨i, hi⟩ := a.property
    cases n with
    | zero =>
      have hzero := stdSimplex.sum_eq_one a.val
      have hi0 : i = 0 := Fin.eq_zero i
      rw [hi0] at hi
      rw [Fin.sum_univ_one, hi] at hzero
      exact (zero_ne_one hzero).elim
    | succ n =>
      let x := simFInv i ⟨a.val, hi⟩
      have hx : stdSimplex.map i.succAbove x = a.val := simFIspe i ⟨a.val, hi⟩
      have hface : SSet.stdSimplex.δ i ≫ hs.lift = SSet.boundary.ι i ≫ s := by
        rw [← SSet.boundary.ι_ι, Category.assoc, hs.fac_left]
      rw [← hx, ← sinSMfac, hface, sinGBfac]
      exact congrArg g (Subtype.ext hx)
  · intro x
    rw [← sinSMcom, hs.fac_right, ht]

open Bornology

private def simCSet (n : ℕ) : Set (Fin n → ℝ) :=
  (Set.univ.pi fun _ => Set.Ici 0) ∩ {x | ∑ i, x i ≤ 1}

private def cubCSet (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ => Set.Icc 0 1

private noncomputable def simCha (n : ℕ) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ simCSet n where
  toFun x := ⟨fun i => x i.succ, by
    refine ⟨fun i _ => stdSimplex.zero_le x _, ?_⟩
    have h := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_succ] at h
    exact (le_add_of_nonneg_left (stdSimplex.zero_le x 0)).trans h.le⟩
  invFun x := ⟨Fin.cons (1 - ∑ i, x.val i) x.val, by
    constructor
    · intro j
      induction j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact sub_nonneg.mpr (show (∑ i, x.val i) ≤ 1 from x.property.2)
      | succ i =>
        rw [Fin.cons_succ]
        exact x.property.1 i (Set.mem_univ _)
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring⟩
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun _ => rfl) i
    have h := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_succ] at h
    change 1 - ∑ j : Fin n, x j.succ = x 0
    linarith
  right_inv x := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_apply _).comp continuous_subtype_val

private def cubeChart (n : ℕ) : (I^Fin n) ≃ₜ cubCSet n where
  toFun x := ⟨fun i => (x i).val, fun i _ => (x i).property⟩
  invFun x i := ⟨x.val i, x.property i (Set.mem_univ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) _
  continuous_invFun := continuous_pi fun i =>
    Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

private theorem iCsCSet (n : ℕ) : IsClosed (simCSet n) := by
  apply IsClosed.inter (isClosed_set_pi fun _ _ => isClosed_Ici)
  exact isClosed_le (by fun_prop) continuous_const

private theorem iCcCSet (n : ℕ) : IsClosed (cubCSet n) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

private theorem consCSet (n : ℕ) : Convex ℝ (simCSet n) := by
  refine (convex_pi fun _ _ => convex_Ici _).inter ?_
  let S : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hS (x : Fin n → ℝ) : S x = ∑ i, x i := by simp [S]
  simpa only [hS] using convex_halfSpace_le S.isLinear 1

private theorem simCSetscCSet (n : ℕ) :
    simCSet n ⊆ cubCSet n := by
  intro x hx i _
  refine ⟨hx.1 i (Set.mem_univ _), ?_⟩
  exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j (Set.mem_univ _))
    (Finset.mem_univ i)).trans hx.2

private theorem simCSint (n : ℕ) :
    interior (simCSet n) =
      (Set.univ.pi fun _ => Set.Ioi 0) ∩ {x | ∑ i, x i < 1} := by
  rw [simCSet, interior_inter, interior_pi_set Set.finite_univ]
  simp only [interior_Ici]
  congr 1
  cases n with
  | zero =>
    have h : ∀ (x : Fin 0 → ℝ), ∑ i, x i = 0 := fun x => Finset.sum_empty
    simp [h]
  | succ n =>
    let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hS (x : Fin (n + 1) → ℝ) : S x = ∑ i, x i := by simp [S]
    have hcont : Continuous S := S.toContinuousLinearMap.continuous
    have hsurj : Function.Surjective S := fun y => ⟨Pi.single 0 y, by rw [hS]; simp⟩
    have hopen := S.isOpenMap_of_finiteDimensional hsurj
    have hpre : S ⁻¹' Set.Iic 1 = {x | ∑ i, x i ≤ 1} := by ext x; simp [hS]
    rw [← hpre, ← hopen.preimage_interior_eq_interior_preimage hcont, interior_Iic]
    ext x
    simp [hS]

private theorem simCfro (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    (simCha n x).val ∈ frontier (simCSet n) ↔ ∃ i, x i = 0 := by
  rw [frontier, (iCsCSet n).closure_eq, simCSint]
  have hL := (simCha n x).property
  simp only [Set.mem_sdiff, hL, true_and, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioi]
  change (¬((∀ i : Fin n, 0 < x i.succ) ∧ ∑ i : Fin n, x i.succ < 1)) ↔ _
  have hsum := stdSimplex.sum_eq_one x
  rw [Fin.sum_univ_succ] at hsum
  have h0 : (∑ i : Fin n, x i.succ) < 1 ↔ 0 < x 0 := by constructor <;> intro h <;> linarith
  rw [h0]
  rw [← not_iff_not, not_not, not_exists]
  constructor
  · rintro ⟨hs, hz⟩ i
    induction i using Fin.cases with
    | zero => exact ne_of_gt hz
    | succ i => exact ne_of_gt (hs i)
  · intro h
    exact ⟨fun i => lt_of_le_of_ne (stdSimplex.zero_le x _) (Ne.symm (h _)),
      lt_of_le_of_ne (stdSimplex.zero_le x _) (Ne.symm (h _))⟩

private theorem cubCfro (n : ℕ) (x : I^Fin n) :
    (cubeChart n x).val ∈ frontier (cubCSet n) ↔ x ∈ _root_.Cube.boundary (Fin n) := by
  rw [frontier, (iCcCSet n).closure_eq]
  have hx := (cubeChart n x).property
  simp only [Set.mem_sdiff, hx, true_and]
  simp only [cubCSet, interior_pi_set Set.finite_univ,
    interior_Icc, Set.mem_univ_pi, Set.mem_Ioo, _root_.Cube.boundary, Set.mem_setOf_eq]
  change (¬∀ i : Fin n, 0 < (x i).val ∧ (x i).val < 1) ↔ _
  rw [not_forall]
  refine exists_congr fun i => ?_
  rw [not_and_or]
  push_neg
  exact or_congr
    ⟨fun h => Subtype.ext (le_antisymm h (x i).property.1),
      fun h => (congrArg Subtype.val h).le⟩
    ⟨fun h => Subtype.ext (le_antisymm (x i).property.2 h),
      fun h => (congrArg Subtype.val h).ge⟩

private theorem simCHom (n : ℕ) :
    ∃ e : stdSimplex ℝ (Fin (n + 1)) ≃ₜ (I^Fin n),
      ∀ x, e x ∈ _root_.Cube.boundary (Fin n) ↔ ∃ i, x i = 0 := by
  have hk : IsCompact (cubCSet n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded
  have hneL : (interior (simCSet n)).Nonempty := by
    rw [simCSint]
    refine ⟨fun _ => (n + 1 : ℝ)⁻¹, ⟨fun i _ => Set.mem_Ioi.mpr (by positivity), ?_⟩⟩
    change (∑ _ : Fin n, (n + 1 : ℝ)⁻¹) < 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hneK : (interior (cubCSet n)).Nonempty := by
    refine ⟨fun _ => (1 / 2 : ℝ), ?_⟩
    simp only [cubCSet, interior_pi_set Set.finite_univ, interior_Icc, Set.mem_univ_pi]
    intro i
    exact Set.mem_Ioo.mpr (by norm_num)
  obtain ⟨e, _, he, hf⟩ := exists_homeomorph_image_eq (consCSet n) hneL
    (Bornology.IsVonNBounded.subset (simCSetscCSet n) hb)
    (show Convex ℝ (cubCSet n) from convex_pi fun _ _ => convex_Icc _ _) hneK hb
  rw [(iCsCSet n).closure_eq, (iCcCSet n).closure_eq] at he
  let e' := e.sets (show simCSet n = e ⁻¹' cubCSet n by
    rw [← he, Set.preimage_image_eq _ e.injective])
  refine ⟨(simCha n).trans (e'.trans (cubeChart n).symm), fun x => ?_⟩
  rw [← simCfro, ← cubCfro]
  change e (simCha n x).val ∈ frontier (cubCSet n) ↔ _
  rw [← hf]
  exact ⟨fun ⟨y, hy, h⟩ => e.injective h ▸ hy, fun h => ⟨_, h, rfl⟩⟩

private def cubCBou (n : ℕ) : Set (I × I^Fin n) :=
  setOf fun z => z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ _root_.Cube.boundary (Fin n)

private def cubSFir (n : ℕ) : (I^Fin (n + 1)) ≃ₜ (I × I^Fin n) where
  toFun z := (z 0, fun i => z i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv z := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv z := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := by
    apply continuous_pi
    intro i
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd

private theorem cubSFbou {n : ℕ} (z : I^Fin (n + 1)) :
    cubSFir n z ∈ cubCBou n ↔ z ∈ _root_.Cube.boundary (Fin (n + 1)) := by
  change z 0 = 0 ∨ z 0 = 1 ∨ (∃ i : Fin n, z i.succ = 0 ∨ z i.succ = 1) ↔ _
  constructor
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨i.succ, hi⟩
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact hi.elim Or.inl (fun h => Or.inr (Or.inl h))
    | succ i => exact Or.inr (Or.inr ⟨i, hi⟩)

private def HasACBLif {X Y : TopCat.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (f : C(I^Fin n, Y)) (g : C(_root_.Cube.boundary (Fin n), X)),
    (∀ x : _root_.Cube.boundary (Fin n), p (g x) = f x.val) →
    ∃ F : C(I^Fin n, X),
      (∀ x : _root_.Cube.boundary (Fin n), F x.val = g x) ∧ ∀ x, p (F x) = f x

private theorem sinBLcub {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι (TopCat.toSSet.map p)) :
    HasACBLif p := by
  intro n f g h
  obtain ⟨e, he⟩ := simCHom n
  let eB : C(geoBou n, _root_.Cube.boundary (Fin n)) :=
    ⟨fun x => ⟨e x.val, (he x.val).mpr x.property⟩,
      Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _⟩
  obtain ⟨F, hFg, hFf⟩ := sinBLif p hp n (f.comp ⟨e, e.continuous⟩) (g.comp eB)
    (fun x => h (eB x))
  refine ⟨F.comp ⟨e.symm, e.symm.continuous⟩, ?_, ?_⟩
  · intro x
    have hx : e.symm x.val ∈ geoBou n :=
      (he _).mp (by simpa only [e.apply_symm_apply] using x.property)
    exact (hFg ⟨_, hx⟩).trans (congrArg g (Subtype.ext (e.apply_symm_apply _)))
  · intro x
    exact (hFf (e.symm x)).trans (congrArg f (e.apply_symm_apply x))

private theorem cubCLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasACBLif p) (n : ℕ) (f : C(I × I^Fin n, Y))
    (g : C(cubCBou n, X)) (h : ∀ x : cubCBou n, p (g x) = f x.val) :
    ∃ F : C(I × I^Fin n, X),
      (∀ x : cubCBou n, F x.val = g x) ∧ ∀ x, p (F x) = f x := by
  let e := cubSFir n
  let eB : C(_root_.Cube.boundary (Fin (n + 1)), cubCBou n) :=
    ⟨fun x => ⟨e x.val, (cubSFbou x.val).mpr x.property⟩,
      Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _⟩
  obtain ⟨F, hFg, hFf⟩ := hp (n + 1) (f.comp ⟨e, e.continuous⟩) (g.comp eB)
    (fun x => h (eB x))
  refine ⟨F.comp ⟨e.symm, e.symm.continuous⟩, ?_, ?_⟩
  · intro x
    have hx : e.symm x.val ∈ _root_.Cube.boundary (Fin (n + 1)) :=
      (cubSFbou (e.symm x.val)).mp
        (show e (e.symm x.val) ∈ cubCBou n by
          simpa only [e.apply_symm_apply] using x.property)
    exact (hFg ⟨_, hx⟩).trans (congrArg g (Subtype.ext (e.apply_symm_apply _)))
  · intro x
    exact (hFf (e.symm x)).trans (congrArg f (e.apply_symm_apply x))

private theorem iCcBou (n : ℕ) : IsClosed (_root_.Cube.boundary (Fin n)) := by
  rw [show _root_.Cube.boundary (Fin n) = ⋃ i : Fin n, {z | z i = 0} ∪ {z | z i = 1} by
    ext z
    simp [_root_.Cube.boundary]]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private theorem lifRCHom {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasACBLif p) (n : ℕ) (a b : C(I^Fin n, X))
    (hab : Set.EqOn a b (_root_.Cube.boundary (Fin n)))
    (H : (p.hom.comp a).HomotopyRel (p.hom.comp b) (_root_.Cube.boundary (Fin n))) :
    Nonempty (a.HomotopyRel b (_root_.Cube.boundary (Fin n))) := by
  let A : Set (I × I^Fin n) := {z | z.1 = 0}
  let B : Set (I × I^Fin n) := {z | z.1 = 1}
  let D : Set (I × I^Fin n) := Prod.snd ⁻¹' _root_.Cube.boundary (Fin n)
  have hA : IsClosed A := isClosed_eq continuous_fst continuous_const
  have hB : IsClosed B := isClosed_eq continuous_fst continuous_const
  have hD : IsClosed D := (iCcBou n).preimage continuous_snd
  let G (z : I × I^Fin n) : X := if z.1 = 1 then b z.2 else a z.2
  have hG₀ (z : I × I^Fin n) (hz : z.1 = 0) : G z = a z.2 := by
    simp [G, hz, zero_ne_one]
  have hG₁ (z : I × I^Fin n) (hz : z.1 = 1) : G z = b z.2 := if_pos hz
  have hGD (z : I × I^Fin n) (hz : z ∈ D) : G z = a z.2 := by
    simp [G, hab hz]
  have hcont : ContinuousOn G (cubCBou n) :=
    ((a.continuous.comp continuous_snd).continuousOn.congr hG₀).union_of_isClosed
      (((b.continuous.comp continuous_snd).continuousOn.congr hG₁).union_of_isClosed
        ((a.continuous.comp continuous_snd).continuousOn.congr hGD) hB hD) hA (hB.union hD)
  let g : C(cubCBou n, X) := ⟨_, continuousOn_iff_continuous_restrict.mp hcont⟩
  have he (z : cubCBou n) : p (g z) = H z.val := by
    obtain ⟨⟨t, x⟩, ht | ht | hx⟩ := z
    · change t = 0 at ht
      subst t
      exact (congrArg p (hG₀ (0, x) rfl)).trans (H.apply_zero x).symm
    · change t = 1 at ht
      subst t
      exact (congrArg p (hG₁ (1, x) rfl)).trans (H.apply_one x).symm
    · exact (congrArg p (hGD (t, x) hx)).trans (H.eq_fst t hx).symm
  obtain ⟨F, hF, _⟩ := cubCLif p hp n H.toHomotopy.toContinuousMap g he
  refine ⟨{ toHomotopy := { toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }
            prop' := ?_ }⟩
  · intro x
    exact (hF ⟨(0, x), Or.inl rfl⟩).trans (hG₀ (0, x) rfl)
  · intro x
    exact (hF ⟨(1, x), Or.inr (Or.inl rfl)⟩).trans (hG₁ (1, x) rfl)
  · intro t x hx
    exact (hF ⟨(t, x), Or.inr (Or.inr hx)⟩).trans (hGD (t, x) hx)

private theorem weaHEocBLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasACBLif p) : IsWeakHomotopyEquivalence p.hom := by
  have hEmpty (x : I^Fin 0) : x ∉ _root_.Cube.boundary (Fin 0) := fun ⟨i, _⟩ => i.elim0
  constructor
  · constructor
    · intro x y h
      induction x using ZerothHomotopy.rec with
      | mk x =>
        induction y using ZerothHomotopy.rec with
        | mk y =>
          have e : ZerothHomotopy.mk (p x) = ZerothHomotopy.mk (p y) := h
          obtain ⟨q⟩ : Joined (p x) (p y) := Quotient.exact e
          let a : C(I^Fin 0, X) := ContinuousMap.const _ x
          let b : C(I^Fin 0, X) := ContinuousMap.const _ y
          let H : (p.hom.comp a).HomotopyRel (p.hom.comp b) (_root_.Cube.boundary (Fin 0)) :=
            { toHomotopy := { toContinuousMap := q.toContinuousMap.comp ContinuousMap.fst
                              map_zero_left := fun _ => q.source
                              map_one_left := fun _ => q.target }
              prop' := fun _ z hz => (hEmpty z hz).elim }
          obtain ⟨F⟩ := lifRCHom p hp 0 a b (fun z hz => (hEmpty z hz).elim) H
          let z : I^Fin 0 := fun i => i.elim0
          exact ZerothHomotopy.sound {
            toFun := fun t => F (t, z)
            continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
            source' := F.apply_zero z
            target' := F.apply_one z }
    · intro y
      induction y using ZerothHomotopy.rec with
      | mk y =>
        letI : IsEmpty (_root_.Cube.boundary (Fin 0)) :=
          ⟨fun z => hEmpty z.val z.property⟩
        let g : C(_root_.Cube.boundary (Fin 0), X) :=
          ⟨fun z => (hEmpty z.val z.property).elim, continuous_of_discreteTopology⟩
        obtain ⟨F, _, hf⟩ := hp 0 (ContinuousMap.const _ y) g
          (fun z => (hEmpty z.val z.property).elim)
        let z : I^Fin 0 := fun i => i.elim0
        exact ⟨ZerothHomotopy.mk (F z), congrArg ZerothHomotopy.mk (hf z)⟩
  · intro n _ x
    let mapLoop (a : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (p x) :=
      ⟨p.hom.comp a.val, fun z hz => congrArg p (a.property z hz)⟩
    constructor
    · intro A B
      refine Quotient.inductionOn₂ A B ?_
      intro a b hh
      have hh' : Quotient.mk _ (mapLoop a) = Quotient.mk _ (mapLoop b) := hh
      have h : (mapLoop a).val.HomotopicRel (mapLoop b).val (_root_.Cube.boundary (Fin n)) :=
        Quotient.exact hh'
      obtain ⟨H⟩ := h
      obtain ⟨F⟩ := lifRCHom p hp n a.val b.val
        (fun z hz => (a.property z hz).trans (b.property z hz).symm) H
      exact Quotient.sound ⟨F⟩
    · intro B
      refine Quotient.inductionOn B ?_
      intro b
      let g : C(_root_.Cube.boundary (Fin n), X) := ContinuousMap.const _ x
      obtain ⟨F, hb, hf⟩ := hp n b.val g (fun z => (b.property z.val z.property).symm)
      let a : GenLoop (Fin n) X x := ⟨F, fun z hz => hb ⟨z, hz⟩⟩
      have ha : mapLoop a = b := GenLoop.ext _ _ hf
      exact ⟨Quotient.mk _ a, congrArg (Quotient.mk _) ha⟩

private theorem weaHEosBLif {X Y : TopCat.{u}}
    (p : X ⟶ Y) (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι (TopCat.toSSet.map p)) :
    IsWeakHomotopyEquivalence p.hom :=
  weaHEocBLif p (sinBLcub p hp)

private theorem sinBMap {X : TopCat.{u}} {n : ℕ}
    (s : (∂Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj X) :
    ∃ g : C(geoBou (n + 1), X),
      ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))),
        g ⟨stdSimplex.map i.succAbove x, i, simMsAzer i x⟩ =
          sinSMap (SSet.boundary.ι i ≫ s) x := by
  let J : Set (Fin (n + 2)) := Set.univ
  obtain ⟨g, hg⟩ := gluSFac J (fun i => sinSMap (SSet.boundary.ι i.val ≫ s))
      (by
        cases n with
        | zero => exact fun i j hij x hi hj => (simFZImp i.val j.val hij x hi hj).elim
        | succ n =>
          intro i j hij x hi hj
          apply simFCom _ _ hij _ x hi hj
          let a := i.val.castPred (Fin.ne_last_of_lt hij)
          let b := j.val.pred (Fin.ne_zero_of_lt hij)
          have ha : a.castSucc = i.val := Fin.castSucc_castPred _ _
          have hb : b.succ = j.val := Fin.succ_pred _ _
          have hab : a ≤ b := by
            have hval := Fin.lt_iff_val_lt_val.mp hij
            rw [← ha, ← hb] at hval
            simp only [Fin.val_castSucc, Fin.val_succ] at hval
            exact Fin.le_iff_val_le_val.mpr (by omega)
          have hc : SSet.stdSimplex.δ b ≫ SSet.boundary.ι i.val =
              SSet.stdSimplex.δ a ≫ SSet.boundary.ι j.val := by
            rw [← cancel_mono (SSet.boundary.{u} (n + 2)).ι]
            simp only [Category.assoc, SSet.boundary.ι_ι]
            change SSet.stdSimplex.map (SimplexCategory.δ b) ≫
                SSet.stdSimplex.map (SimplexCategory.δ i.val) =
              SSet.stdSimplex.map (SimplexCategory.δ a) ≫
                SSet.stdSimplex.map (SimplexCategory.δ j.val)
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            exact congrArg (SSet.stdSimplex.map) (by simpa only [ha, hb] using
              (SimplexCategory.δ_comp_δ hab).symm)
          intro z
          rw [← sinSMfac, ← sinSMfac, ← Category.assoc,
            ← Category.assoc, hc])
  have he (x : geoBou (n + 1)) : ∃ i : J, x.val i.val = 0 := by
    obtain ⟨i, hi⟩ := x.property
    exact ⟨⟨i, Set.mem_univ _⟩, hi⟩
  let e : C(geoBou (n + 1),
      {x : stdSimplex ℝ (Fin (n + 2)) // ∃ i : J, x i.val = 0}) :=
    ⟨fun x => ⟨x.val, he x⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  refine ⟨g.comp e, ?_⟩
  intro i x
  apply (congrArg g (Subtype.ext rfl)).trans (hg ⟨i, Set.mem_univ _⟩ x)

private theorem sinRogBLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : ∀ (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), Y)) (g : C(geoBou n, X)),
      (∀ x : geoBou n, p (g x) = f x.val) →
      ∃ F : C(stdSimplex ℝ (Fin (n + 1)), X),
        (∀ x : geoBou n, F x.val = g x) ∧ ∀ x, p (F x) = f x) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (TopCat.toSSet.map p) := by
  constructor
  intro s t sq
  let f := sinSMap t
  have h (g : C(geoBou n, X))
      (hg : ∀ a : geoBou n, p (g a) = f a.val)
      (hs : ∀ F : C(stdSimplex ℝ (Fin (n + 1)), X),
        (∀ a : geoBou n, F a.val = g a) →
        (SSet.boundary.{u} n).ι ≫ SSet.yonedaEquiv.symm ((X.toSSetObjEquiv (op ⦋n⦌)).symm F) = s) :
      sq.HasLift := by
    obtain ⟨F, hF, hpF⟩ := hp n f g hg
    let l := SSet.yonedaEquiv.symm ((X.toSSetObjEquiv (op ⦋n⦌)).symm F)
    have hl : sinSMap l = F := by simp [sinSMap, l]
    refine CommSq.HasLift.mk' { l := l, fac_left := hs F hF, fac_right := ?_ }
    apply sinSMinj
    ext x
    rw [sinSMcom, hl]
    exact hpF x
  cases n with
  | zero =>
    letI : IsEmpty (geoBou 0) := ⟨fun a => by
      obtain ⟨i, hi⟩ := a.property
      have hi0 : i = 0 := Fin.eq_zero i
      rw [hi0] at hi
      have hs := stdSimplex.sum_eq_one a.val
      rw [Fin.sum_univ_one, hi] at hs
      exact zero_ne_one hs⟩
    let g : C(geoBou 0, X) :=
      ⟨fun a => isEmptyElim a, continuous_of_discreteTopology⟩
    exact h g (fun a => isEmptyElim a) (fun _ _ => SSet.boundary.hom_ext₀)
  | succ n =>
    obtain ⟨g, hg⟩ := sinBMap s
    refine h g ?_ ?_
    · intro a
      obtain ⟨i, hi⟩ := a.property
      let x := simFInv i ⟨a.val, hi⟩
      have hx : stdSimplex.map i.succAbove x = a.val := simFIspe i ⟨a.val, hi⟩
      have ha : (⟨stdSimplex.map i.succAbove x, i, simMsAzer i x⟩ :
        geoBou (n + 1)) = a := Subtype.ext hx
      have hw : (SSet.boundary.ι i ≫ s) ≫ TopCat.toSSet.map p =
          SSet.stdSimplex.δ i ≫ t := by
        rw [Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι]
      rw [← ha, hg, ← sinSMcom, hw, sinSMfac]
    · intro F hF
      let l := SSet.yonedaEquiv.symm ((X.toSSetObjEquiv (op ⦋n + 1⦌)).symm F)
      have hl : sinSMap l = F := by simp [sinSMap, l]
      apply SSet.boundary.hom_ext
      intro i
      rw [← Category.assoc, SSet.boundary.ι_ι]
      apply sinSMinj
      ext x
      rw [sinSMfac, hl, ← hg i x]
      exact hF ⟨stdSimplex.map i.succAbove x, i, simMsAzer i x⟩

private theorem sinRocBLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasACBLif p) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (TopCat.toSSet.map p) := by
  apply sinRogBLif
  intro m f g h
  obtain ⟨e, he⟩ := simCHom m
  let eB : C(_root_.Cube.boundary (Fin m), geoBou m) :=
    ⟨fun x => ⟨e.symm x.val, (he (e.symm x.val)).mp (by simpa using x.property)⟩,
      Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _⟩
  obtain ⟨F, hFg, hFf⟩ := hp m (f.comp ⟨e.symm, e.symm.continuous⟩) (g.comp eB) (fun x => h (eB x))
  refine ⟨F.comp ⟨e, e.continuous⟩, ?_, ?_⟩
  · intro x
    exact (hFg ⟨e x.val, (he x.val).mpr x.property⟩).trans
      (congrArg g (Subtype.ext (e.symm_apply_apply x.val)))
  · intro x
    exact (hFf (e x)).trans (congrArg f (e.symm_apply_apply x))

private def cylHei {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    C(doubleMappingCylinder ab.hom ac.hom, I) := by
  let f : B ⊕ (A × I ⊕ C) → I := Sum.elim (fun _ => 0) (Sum.elim Prod.snd (fun _ => 1))
  have h : ∀ x y, CylinderGlue ab.hom ac.hom x y → f x = f y := by
    intro x y e
    cases e <;> rfl
  exact ⟨Quot.lift f h, continuous_quot_lift h (continuous_sum_dom.mpr
    ⟨continuous_const, continuous_sum_dom.mpr ⟨continuous_snd, continuous_const⟩⟩)⟩

private def cylPoi {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (a : A) (t : I) : doubleMappingCylinder ab.hom ac.hom :=
  Quot.mk _ (Sum.inr (Sum.inl (a, t)))

private theorem cylHinl {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) (b : B) :
    cylHei ab ac (cylinderInl ab ac b) = 0 := rfl

private theorem cylHpoi {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (a : A) (t : I) : cylHei ab ac (cylPoi ab ac a t) = t := rfl

private theorem cylOCov {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    let U := {x | ((cylHei ab ac x : I) : ℝ) < 2 / 3}
    let V := {x | 1 / 3 < ((cylHei ab ac x : I) : ℝ)}
    IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ := by
  dsimp only
  have h := continuous_subtype_val.comp (cylHei ab ac).continuous
  refine ⟨isOpen_lt h continuous_const, isOpen_lt continuous_const h, ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : ((cylHei ab ac x : I) : ℝ) < 2 / 3
  · exact Or.inl hx
  · exact Or.inr (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 3 < 2 / 3) (le_of_not_gt hx))

private def cylRep {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (k : C(I × I, I)) (k0 : ∀ s, k (0, s) = 0) (k1 : ∀ s, k (1, s) = 1) :
    C(doubleMappingCylinder ab.hom ac.hom × I, doubleMappingCylinder ab.hom ac.hom) := by
  let f (s : I) : B ⊕ (A × I ⊕ C) → doubleMappingCylinder ab.hom ac.hom :=
    Sum.elim (cylinderInl ab ac)
      (Sum.elim (fun x => cylPoi ab ac x.1 (k (x.2, s))) (cylinderInr ab ac))
  have hf (s : I) : ∀ x y, CylinderGlue ab.hom ac.hom x y → f s x = f s y := by
    intro x y e
    cases e with
    | zero a =>
      change cylPoi ab ac a (k (0, s)) = cylinderInl ab ac (ab a)
      rw [k0]
      exact Quot.sound (CylinderGlue.zero a)
    | one a =>
      change cylPoi ab ac a (k (1, s)) = cylinderInr ab ac (ac a)
      rw [k1]
      exact Quot.sound (CylinderGlue.one a)
  refine ⟨fun x => Quot.lift (f x.2) (hf x.2) x.1, ?_⟩
  apply isQuotientMap_quot_mk.continuous_lift_prod_left
  let F : B ⊕ (A × I ⊕ C) → C(I, doubleMappingCylinder ab.hom ac.hom) :=
    Sum.elim (fun b => ContinuousMap.const I (cylinderInl ab ac b))
      (Sum.elim (fun x => ⟨fun s => cylPoi ab ac x.1 (k (x.2, s)),
        continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
          (continuous_const.prodMk (k.continuous.comp (continuous_const.prodMk continuous_id)))))⟩)
        (fun c => ContinuousMap.const I (cylinderInr ab ac c)))
  have hF : Continuous F := by
    apply continuous_sum_dom.mpr
    refine ⟨ContinuousMap.continuous_const'.comp (cylinderInl ab ac).hom.continuous, ?_⟩
    apply continuous_sum_dom.mpr
    refine ⟨?_, ContinuousMap.continuous_const'.comp (cylinderInr ab ac).hom.continuous⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (k.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))
  have e (x : (B ⊕ (A × I ⊕ C)) × I) : F x.1 x.2 = f x.2 x.1 := by
    rcases x with ⟨b | a | c, s⟩ <;> rfl
  have h : Continuous (fun x : (B ⊕ (A × I ⊕ C)) × I => F x.1 x.2) :=
    continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)
  simpa only [e] using h

private noncomputable def cylIDec {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    doubleMappingCylinder ab.hom ac.hom → Option (A × I) := by
  classical
  let f : B ⊕ (A × I ⊕ C) → Option (A × I) :=
    Sum.elim (fun _ => none) (Sum.elim
      (fun x => if x.2 = 0 ∨ x.2 = 1 then none else some x)
      (fun _ => none))
  refine Quot.lift f ?_
  intro x y h
  cases h with
  | zero a => change (if (0 : I) = 0 ∨ (0 : I) = 1 then none else some (a, 0)) = none; simp
  | one a => change (if (1 : I) = 0 ∨ (1 : I) = 1 then none else some (a, 1)) = none; simp

private theorem cylIDinl {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) (b : B) :
    cylIDec ab ac (cylinderInl ab ac b) = none := rfl

private theorem cylIDinr {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) (c : C) :
    cylIDec ab ac (cylinderInr ab ac c) = none := rfl

private theorem cylIDpoi {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (x : A × I) (h0 : x.2 ≠ 0) (h1 : x.2 ≠ 1) :
    cylIDec ab ac (cylPoi ab ac x.1 x.2) = some x := by
  classical
  unfold cylIDec cylPoi
  dsimp only [Quot.lift_mk, Sum.elim_inr, Sum.elim_inl]
  exact if_neg (not_or.mpr ⟨h0, h1⟩)

private theorem cylIOEmb {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (W : Set I) (hW : IsOpen W) (h0 : (0 : I) ∉ W) (h1 : (1 : I) ∉ W) :
    IsOpenEmbedding (fun x : A × W => cylPoi ab ac x.1 x.2.val) := by
  let p (x : A × W) := cylPoi ab ac x.1 x.2.val
  have hp (x : A × W) : cylIDec ab ac (p x) = some (x.1, x.2.val) := by
    exact cylIDpoi ab ac (x.1, x.2.val)
      (fun h => h0 (h ▸ x.2.property)) (fun h => h1 (h ▸ x.2.property))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  · intro x y h
    have hh := congrArg (cylIDec ab ac) h
    rw [hp x, hp y] at hh
    have e : (x.1, x.2.val) = (y.1, y.2.val) := Option.some.inj hh
    have e₁ : x.1 = y.1 := congrArg (fun z : A × I => z.1) e
    have e₂ : x.2.val = y.2.val := congrArg (fun z : A × I => z.2) e
    exact Prod.ext e₁ (Subtype.ext e₂)
  · intro U hU
    let j (x : A × W) : B ⊕ (A × I ⊕ C) := Sum.inr (Sum.inl (x.1, x.2.val))
    have hj : IsOpenEmbedding j := IsOpenEmbedding.inr.comp
      (IsOpenEmbedding.inl.comp (IsOpenEmbedding.id.prodMap hW.isOpenEmbedding_subtypeVal))
    have hpre : Quot.mk (CylinderGlue ab.hom ac.hom) ⁻¹' (p '' U) = j '' U := by
      ext z
      constructor
      · rintro ⟨x, hx, he⟩
        have hz := congrArg (cylIDec ab ac) he
        change cylIDec ab ac (p x) = _ at hz
        rw [hp x] at hz
        rcases z with b | ⟨a,t⟩ | c
        · exact (Option.some_ne_none _ (hz.trans (cylIDinl ab ac b))).elim
        · by_cases ht0 : t = 0
          · subst t
            have e : cylPoi ab ac a 0 = cylinderInl ab ac (ab a) :=
              Quot.sound (CylinderGlue.zero a)
            change some (x.1, x.2.val) = cylIDec ab ac (cylPoi ab ac a 0) at hz
            rw [e, cylIDinl] at hz
            exact (Option.some_ne_none _ hz).elim
          by_cases ht1 : t = 1
          · subst t
            have e : cylPoi ab ac a 1 = cylinderInr ab ac (ac a) :=
              Quot.sound (CylinderGlue.one a)
            change some (x.1, x.2.val) = cylIDec ab ac (cylPoi ab ac a 1) at hz
            rw [e, cylIDinr] at hz
            exact (Option.some_ne_none _ hz).elim
          change some (x.1, x.2.val) = cylIDec ab ac (cylPoi ab ac a t) at hz
          rw [cylIDpoi ab ac (a, t) ht0 ht1] at hz
          have e := Option.some.inj hz
          exact ⟨x, hx, congrArg (fun z => Sum.inr (Sum.inl z)) e⟩
        · exact (Option.some_ne_none _ (hz.trans (cylIDinr ab ac c))).elim
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    apply isQuotientMap_quot_mk.isOpen_preimage.mp
    change IsOpen (Quot.mk (CylinderGlue ab.hom ac.hom) ⁻¹' (p '' U))
    rw [hpre]
    exact hj.isOpenMap U hU

private def cylLCla : C(I × I, I) :=
  ⟨fun x => ⟨(1 - (x.2 : ℝ)) * (x.1 : ℝ) + (x.2 : ℝ) * max 0 (3 * (x.1 : ℝ) - 2), by
    have hx0 := unitInterval.nonneg x.1
    have hx1 := unitInterval.le_one x.1
    have hy0 := unitInterval.nonneg x.2
    have hy1 := unitInterval.le_one x.2
    have hmax0 : 0 ≤ max 0 (3 * (x.1 : ℝ) - 2) := le_max_left _ _
    have hmax : max 0 (3 * (x.1 : ℝ) - 2) ≤ (x.1 : ℝ) := max_le hx0 (by linarith)
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hy1) hx0) (mul_nonneg hy0 hmax0),
      calc
        _ ≤ (1 - (x.2 : ℝ)) * x.1 + (x.2 : ℝ) * x.1 := by gcongr
        _ = (x.1 : ℝ) := by ring
        _ ≤ 1 := hx1⟩⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

private theorem cylLCzer (s : I) : cylLCla (0, s) = 0 := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * 0 + (s : ℝ) * max 0 (3 * 0 - 2) = 0
  simp

private theorem cylLCone (s : I) : cylLCla (1, s) = 1 := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * 1 + (s : ℝ) * max 0 (3 * 1 - 2) = 1
  norm_num

private theorem cylLCini (r : I) : cylLCla (r, 0) = r := by
  apply Subtype.ext
  change (1 - 0) * (r : ℝ) + 0 * max 0 (3 * (r : ℝ) - 2) = r
  simp

private theorem cylLCl (r s : I) : (cylLCla (r, s) : ℝ) ≤ r := by
  change (1 - (s : ℝ)) * (r : ℝ) + (s : ℝ) * max 0 (3 * (r : ℝ) - 2) ≤ r
  have hm : max 0 (3 * (r : ℝ) - 2) ≤ (r : ℝ) := max_le (unitInterval.nonneg r) (by
    linarith [unitInterval.le_one r])
  calc
    _ ≤ (1 - (s : ℝ)) * r + (s : ℝ) * r := by gcongr; exact unitInterval.nonneg s
    _ = (r : ℝ) := by ring

private theorem cylLCfin (r : I) (hr : (r : ℝ) < 2 / 3) :
    cylLCla (r, 1) = 0 := by
  apply Subtype.ext
  change (1 - 1) * (r : ℝ) + 1 * max 0 (3 * (r : ℝ) - 2) = 0
  simp [max_eq_left (show 3 * (r : ℝ) - 2 ≤ 0 by linarith)]

private theorem cylLCol {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    ∃ H : C(doubleMappingCylinder ab.hom ac.hom × I, doubleMappingCylinder ab.hom ac.hom),
      (∀ x, H (x, 0) = x) ∧
      (∀ b t, H (cylinderInl ab ac b, t) = cylinderInl ab ac b) ∧
      (∀ x t, (cylHei ab ac (H (x, t)) : ℝ) ≤ cylHei ab ac x) ∧
      (∀ x, (cylHei ab ac x : ℝ) < 2 / 3 →
        H (x, 1) ∈ Set.range (cylinderInl ab ac)) := by
  let H := cylRep ab ac cylLCla cylLCzer cylLCone
  have initMiddle (a : A) (r s : I) :
      H (cylPoi ab ac a r, s) = cylPoi ab ac a (cylLCla (r, s)) := rfl
  refine ⟨H, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro (b | ⟨a, r⟩ | c)
    · rfl
    · exact congrArg (cylPoi ab ac a) (cylLCini r)
    · rfl
  · intro x
    refine Quot.inductionOn x ?_
    intro z s
    rcases z with b | ⟨a, r⟩ | c
    · rfl
    · exact cylLCl r s
    · rfl
  · intro x
    refine Quot.inductionOn x ?_
    rintro (b | ⟨a, r⟩ | c) h
    · exact ⟨b, rfl⟩
    · refine ⟨ab a, ?_⟩
      change cylinderInl ab ac (ab a) = H (cylPoi ab ac a r, 1)
      rw [initMiddle, cylLCfin r h]
      exact (Quot.sound (CylinderGlue.zero a)).symm
    · change (1 : ℝ) < 2 / 3 at h
      norm_num at h

private def sinSInc {X : TopCat.{u}} (U : Set X) :
    TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def sinOSub {X : TopCat.{u}} (U : Set X) :
    (TopCat.toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (sinSInc U))

private theorem sinOSmem {X : TopCat.{u}} (U : Set X) (m : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj X).obj m) :
    x ∈ (sinOSub U).obj m ↔ ∀ z, X.toSSetObjEquiv m x z ∈ U := by
  constructor
  · rintro ⟨y, rfl⟩ z
    exact ((TopCat.of U).toSSetObjEquiv m y z).property
  · intro hx
    let y : C(stdSimplex ℝ (Fin (m.unop.len + 1)), U) :=
      ⟨fun z => ⟨X.toSSetObjEquiv m x z, hx z⟩,
        Continuous.subtype_mk (X.toSSetObjEquiv m x).continuous _⟩
    refine ⟨((TopCat.of U).toSSetObjEquiv m).symm y, ?_⟩
    apply (X.toSSetObjEquiv m).injective
    refine ContinuousMap.ext (fun z => ?_)
    change ((((TopCat.of U).toSSetObjEquiv m)
      (((TopCat.of U).toSSetObjEquiv m).symm y)) z).val = _
    rw [Equiv.apply_symm_apply]
    rfl

private theorem sinOSint {X : TopCat.{u}} (U V : Set X) :
    sinOSub (U ∩ V) = sinOSub U ⊓ sinOSub V := by
  ext m x
  change x ∈ (sinOSub (U ∩ V)).obj m ↔
    x ∈ (sinOSub U).obj m ∧ x ∈ (sinOSub V).obj m
  simp only [sinOSmem, Set.mem_inter_iff]
  exact forall_and

private noncomputable def smaSin {X : TopCat.{u}} (U V : Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  sinOSub U ⊔ sinOSub V

private theorem sinSItRiIso {X : TopCat.{u}} (U : Set X) :
    IsIso (Subfunctor.toRange (TopCat.toSSet.map (sinSInc U))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    apply ((TopCat.of U).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    exact congrArg (fun t => X.toSSetObjEquiv m t.val z) h
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩

private def cylFli {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    C(doubleMappingCylinder ab.hom ac.hom, doubleMappingCylinder ac.hom ab.hom) := by
  let f : B ⊕ (A × I ⊕ C) → doubleMappingCylinder ac.hom ab.hom :=
    Sum.elim (cylinderInr ac ab)
      (Sum.elim (fun x => cylPoi ac ab x.1 (unitInterval.symm x.2)) (cylinderInl ac ab))
  have h : ∀ z w, CylinderGlue ab.hom ac.hom z w → f z = f w := by
    intro z w e
    cases e with
    | zero a =>
      change cylPoi ac ab a (unitInterval.symm 0) = cylinderInr ac ab (ab a)
      rw [unitInterval.symm_zero]
      exact Quot.sound (CylinderGlue.one a)
    | one a =>
      change cylPoi ac ab a (unitInterval.symm 1) = cylinderInl ac ab (ac a)
      rw [unitInterval.symm_one]
      exact Quot.sound (CylinderGlue.zero a)
  refine ⟨Quot.lift f h, continuous_quot_lift h ?_⟩
  exact (cylinderInr ac ab).hom.continuous.sumElim
    ((continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))))).sumElim
      (cylinderInl ac ab).hom.continuous)

private theorem cylFhei {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (x : doubleMappingCylinder ab.hom ac.hom) :
    cylHei ac ab (cylFli ab ac x) = unitInterval.symm (cylHei ab ac x) := by
  refine Quot.inductionOn x ?_
  rintro (b | ⟨a,t⟩ | c)
  · exact unitInterval.symm_zero.symm
  · rfl
  · exact unitInterval.symm_one.symm

private theorem cylFfli {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (x : doubleMappingCylinder ab.hom ac.hom) :
    cylFli ac ab (cylFli ab ac x) = x := by
  refine Quot.inductionOn x ?_
  rintro (b | ⟨a,t⟩ | c)
  · rfl
  · exact congrArg (cylPoi ab ac a) (unitInterval.symm_symm t)
  · rfl

private theorem smaSleb {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ δ > 0, ∀ (m : SimplexCategory) (g : C(stdSimplex ℝ (Fin (m.len + 1)),
        stdSimplex ℝ (Fin (n + 1)))),
      (∀ y z, dist (g y) (g z) < δ) →
      (X.toSSetObjEquiv (op m)).symm (f.comp g) ∈ (smaSin U V).obj (op m) := by
  let W : Bool → Set X := fun b => if b then U else V
  have hW (b : Bool) : IsOpen (f ⁻¹' W b) := by
    cases b
    · exact hV.preimage f.continuous
    · exact hU.preimage f.continuous
  have hcover : Set.univ ⊆ ⋃ b, f ⁻¹' W b := by
    intro x hx
    have hx' : f x ∈ U ∪ V := hUV.symm ▸ Set.mem_univ _
    rcases hx' with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hsmall⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW hcover
  refine ⟨δ, hδ, ?_⟩
  intro m g hg
  obtain ⟨z⟩ := (inferInstance : Nonempty (stdSimplex ℝ (Fin (m.len + 1))))
  obtain ⟨b, hb⟩ := hsmall (g z) (Set.mem_univ _)
  have hr (y : stdSimplex ℝ (Fin (m.len + 1))) : f (g y) ∈ W b :=
    hb (Metric.mem_ball.mpr (hg y z))
  let x := (X.toSSetObjEquiv (op m)).symm (f.comp g)
  have he (y : stdSimplex ℝ (Fin (m.len + 1))) : X.toSSetObjEquiv (op m) x y = f (g y) :=
    congrArg (fun q : C(stdSimplex ℝ (Fin (m.len + 1)), X) => q y)
      ((X.toSSetObjEquiv (op m)).apply_symm_apply (f.comp g))
  change x ∈ (sinOSub U).obj (op m) ∪ (sinOSub V).obj (op m)
  cases b
  · right
    apply (sinOSmem V _ _).mpr
    intro y
    rw [he]
    exact hr y
  · left
    apply (sinOSmem U _ _).mpr
    intro y
    rw [he]
    exact hr y

private theorem kifCwHEqu (X : TopCat.{u}) :
    IsWeakHomotopyEquivalence (kifCou X).hom := by
  letI := sinKEqu X
  apply weaHEosBLif
  intro n
  infer_instance

private theorem weaHEcom {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsWeakHomotopyEquivalence f.hom)
    (hg : IsWeakHomotopyEquivalence g.hom) :
    IsWeakHomotopyEquivalence (f ≫ g).hom := by
  constructor
  · change Function.Bijective (patCMap (f ≫ g))
    rw [patCMcom]
    exact hg.1.comp hf.1
  · intro n hn x
    rw [homGMcom]
    exact (hg.2 n hn (f x)).comp (hf.2 n hn x)

private theorem weaHEcpos {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : IsWeakHomotopyEquivalence (f ≫ g).hom)
    (hg : IsWeakHomotopyEquivalence g.hom) :
    IsWeakHomotopyEquivalence f.hom := by
  constructor
  · change Function.Bijective (patCMap f)
    have hg₀ : Function.Bijective (patCMap g) := hg.1
    apply (Function.Bijective.of_comp_iff' hg₀ _).mp
    rw [← patCMcom]
    exact hfg.1
  · intro n hn x
    apply (Function.Bijective.of_comp_iff' (hg.2 n hn (f x)) _).mp
    rw [← homGMcom]
    exact hfg.2 n hn x

private def cubeOpenBox (n : ℕ) : Set (I × I^Fin n) :=
  {z | z.1 = 0 ∨ z.2 ∈ _root_.Cube.boundary (Fin n)}

private theorem cubOBArc (n : ℕ) :
    ∃ (r : C(I × I^Fin n, cubeOpenBox n)) (w : C(I × I^Fin n, ℝ))
      (L : C((I × I^Fin n) × ℝ, I × I^Fin n)),
      (∀ x, 0 ≤ w x) ∧ (∀ x, L (x, 0) = x) ∧
      (∀ x, L (x, w x) = (r x).val) ∧
      (∀ a : cubeOpenBox n, r a.val = a) ∧ (∀ a : cubeOpenBox n, w a.val = 0) := by
  let a (z : I × I^Fin n) (i : Fin (n + 1)) : ℝ :=
    Fin.cases ((2 - (z.1 : ℝ)) / 2) (fun j => abs (2 * (z.2 j : ℝ) - 1)) i
  let g (z : I × I^Fin n) : ℝ := Finset.univ.sup' Finset.univ_nonempty (a z)
  have ha (i : Fin (n + 1)) : Continuous (fun z => a z i) := by
    induction i using Fin.cases with
    | zero =>
      change Continuous (fun z : I × I^Fin n => (2 - (z.1 : ℝ)) / 2)
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const _
    | succ i =>
      change Continuous (fun z : I × I^Fin n => abs (2 * (z.2 i : ℝ) - 1))
      exact ((continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
  have hg : Continuous g := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ha i
  have hle (z : I × I^Fin n) (i : Fin (n + 1)) : a z i ≤ g z :=
    Finset.le_sup' (a z) (Finset.mem_univ i)
  have hpos (z : I × I^Fin n) : 0 < g z := by
    have h := hle z 0
    change (2 - (z.1 : ℝ)) / 2 ≤ g z at h
    linarith [z.1.property.2]
  have hle₁ (z : I × I^Fin n) : g z ≤ 1 := by
    apply Finset.sup'_le
    intro i _
    induction i using Fin.cases with
    | zero =>
      change (2 - (z.1 : ℝ)) / 2 ≤ 1
      linarith [z.1.property.1]
    | succ i =>
      change abs (2 * (z.2 i : ℝ) - 1) ≤ 1
      exact abs_le.mpr ⟨by linarith [(z.2 i).property.1], by linarith [(z.2 i).property.2]⟩
  let w : C(I × I^Fin n, ℝ) := ⟨fun z => (g z)⁻¹ - 1,
    (hg.inv₀ fun z => (hpos z).ne').sub continuous_const⟩
  have hw (z : I × I^Fin n) : 0 ≤ w z := by
    change 0 ≤ (g z)⁻¹ - 1
    rw [sub_nonneg, le_inv_comm₀ zero_lt_one (hpos z), inv_one]
    exact hle₁ z
  let scale (z : (I × I^Fin n) × ℝ) : ℝ := 1 + max 0 (min (w z.1) z.2)
  have hscaleContinuous : Continuous scale := continuous_const.add
    (continuous_const.max ((w.continuous.comp continuous_fst).min continuous_snd))
  have hscaleOne (z : (I × I^Fin n) × ℝ) : 1 ≤ scale z :=
    le_add_of_nonneg_right (le_max_left _ _)
  have hscaleBound (z : (I × I^Fin n) × ℝ) : scale z * g z.1 ≤ 1 := by
    have h : scale z ≤ (g z.1)⁻¹ := by
      change 1 + max 0 (min (w z.1) z.2) ≤ (g z.1)⁻¹
      have hmax := max_le (hw z.1) (min_le_left (w z.1) z.2)
      change max 0 (min (w z.1) z.2) ≤ (g z.1)⁻¹ - 1 at hmax
      linarith
    calc
      scale z * g z.1 ≤ (g z.1)⁻¹ * g z.1 := mul_le_mul_of_nonneg_right h (hpos _).le
      _ = 1 := inv_mul_cancel₀ (hpos _).ne'
  let T : (I × I^Fin n) × ℝ → ℝ := fun z => 2 - scale z * (2 - (z.1.1 : ℝ))
  let X (i : Fin n) : (I × I^Fin n) × ℝ → ℝ :=
    fun z => (1 + scale z * (2 * (z.1.2 i : ℝ) - 1)) / 2
  have hT (z : (I × I^Fin n) × ℝ) : T z ∈ Set.Icc (0 : ℝ) 1 := by
    have h := mul_le_mul_of_nonneg_left (hle z.1 0) (zero_le_one.trans (hscaleOne z))
    change scale z * ((2 - (z.1.1 : ℝ)) / 2) ≤ scale z * g z.1 at h
    have h' := mul_le_mul_of_nonneg_right (hscaleOne z) (show 0 ≤ 2 - (z.1.1 : ℝ) by
      linarith [z.1.1.property.2])
    change 0 ≤ T z ∧ T z ≤ 1
    dsimp only [T]
    constructor <;> nlinarith [hscaleBound z, z.1.1.property.2]
  have hX (i : Fin n) (z : (I × I^Fin n) × ℝ) : X i z ∈ Set.Icc (0 : ℝ) 1 := by
    have h := mul_le_mul_of_nonneg_left (hle z.1 i.succ) (zero_le_one.trans (hscaleOne z))
    change scale z * abs (2 * (z.1.2 i : ℝ) - 1) ≤ scale z * g z.1 at h
    have h' : abs (scale z * (2 * (z.1.2 i : ℝ) - 1)) ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hscaleOne z))]
      exact h.trans (hscaleBound z)
    obtain ⟨h₀, h₁⟩ := abs_le.mp h'
    change 0 ≤ X i z ∧ X i z ≤ 1
    dsimp only [X]
    constructor <;> linarith
  let L : C((I × I^Fin n) × ℝ, I × I^Fin n) :=
    ⟨fun z => (⟨T z, hT z⟩, fun i => ⟨X i z, hX i z⟩),
      (Continuous.subtype_mk
      (continuous_const.sub (hscaleContinuous.mul (continuous_const.sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))) _).prodMk
      (continuous_pi fun i => Continuous.subtype_mk ((continuous_const.add (hscaleContinuous.mul
        ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_fst)))).sub continuous_const))).div_const _) _ )⟩
  have hL₀ (z : I × I^Fin n) : L (z, 0) = z := by
    have h : scale (z, 0) = 1 := by simp [scale, min_eq_right (hw z)]
    refine Prod.ext (Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · change 2 - scale (z, 0) * (2 - (z.1 : ℝ)) = z.1
      rw [h]
      ring
    · change (1 + scale (z, 0) * (2 * (z.2 i : ℝ) - 1)) / 2 = z.2 i
      rw [h]
      ring
  have hL (z : I × I^Fin n) : L (z, w z) ∈ cubeOpenBox n := by
    have h : scale (z, w z) = (g z)⁻¹ := by
      change 1 + max 0 (min (w z) (w z)) = _
      rw [min_self, max_eq_right (hw z)]
      change 1 + ((g z)⁻¹ - 1) = _
      ring
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (a z)
    change g z = a z i at hi
    have hl := inv_mul_cancel₀ (hpos z).ne'
    have hl' : (g z)⁻¹ * a z i = 1 := by rw [← hi]; exact hl
    clear hl
    induction i using Fin.cases with
    | zero =>
      left
      apply Subtype.ext
      change 2 - scale (z, w z) * (2 - (z.1 : ℝ)) = 0
      rw [h]
      change (g z)⁻¹ * ((2 - (z.1 : ℝ)) / 2) = 1 at hl'
      linarith
    | succ i =>
      right
      refine ⟨i, ?_⟩
      change (g z)⁻¹ * abs (2 * (z.2 i : ℝ) - 1) = 1 at hl'
      by_cases hsign : 0 ≤ 2 * (z.2 i : ℝ) - 1
      · right
        apply Subtype.ext
        change (1 + scale (z, w z) * (2 * (z.2 i : ℝ) - 1)) / 2 = 1
        rw [h]
        rw [abs_of_nonneg hsign] at hl'
        linarith
      · left
        apply Subtype.ext
        change (1 + scale (z, w z) * (2 * (z.2 i : ℝ) - 1)) / 2 = 0
        rw [h]
        rw [abs_of_neg (lt_of_not_ge hsign), mul_neg] at hl'
        linarith
  have hwA (z : cubeOpenBox n) : w z.val = 0 := by
    have he : g z.val = 1 := le_antisymm (hle₁ _) (by
      obtain hz | ⟨i, hi | hi⟩ := z.property
      · have h := hle z.val 0
        change (2 - (z.val.1 : ℝ)) / 2 ≤ g z.val at h
        rw [hz] at h
        norm_num at h
        exact h
      · have h := hle z.val i.succ
        change abs (2 * (z.val.2 i : ℝ) - 1) ≤ g z.val at h
        rw [hi] at h
        norm_num at h
        exact h
      · have h := hle z.val i.succ
        change abs (2 * (z.val.2 i : ℝ) - 1) ≤ g z.val at h
        rw [hi] at h
        norm_num at h
        exact h)
    change (g z.val)⁻¹ - 1 = 0
    rw [he, inv_one, sub_self]
  let r : C(I × I^Fin n, cubeOpenBox n) :=
    ⟨fun z => ⟨L (z, w z), hL z⟩,
      Continuous.subtype_mk (L.continuous.comp (continuous_id.prodMk w.continuous)) _⟩
  exact ⟨r, w, L, hw, hL₀, fun _ => rfl, fun z => Subtype.ext (by
    change L (z.val, w z.val) = z.val
    rw [hwA, hL₀]), hwA⟩

private theorem mapPCOBLif {X Y : TopCat.{u}} (p : X ⟶ Y) (n : ℕ)
    (f : C(I × I^Fin n, Y)) (g : C(cubeOpenBox n, mapPSpa p))
    (h : ∀ a : cubeOpenBox n, mapPEva p (g a) = f a.val) :
    ∃ F : C(I × I^Fin n, mapPSpa p),
      (∀ a : cubeOpenBox n, F a.val = g a) ∧
      (∀ x, mapPEva p (F x) = f x) := by
  obtain ⟨r, w, L, hw, h₀, h₁, hr, hwA⟩ := cubOBArc n
  exact mapPEAArc p _ f g h r w L hw h₀ h₁ hr hwA

private theorem glueClosed {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    {U V : Set T} (hU : IsClosed U) (hV : IsClosed V) (a : C(U, Z)) (b : C(V, Z))
    (h : ∀ x (hx : x ∈ U) (hy : x ∈ V), a ⟨x, hx⟩ = b ⟨x, hy⟩) :
    ∃ f : C((U ∪ V : Set T), Z),
      (∀ x : U, f ⟨x.val, Or.inl x.property⟩ = a x) ∧
      (∀ x : V, f ⟨x.val, Or.inr x.property⟩ = b x) := by
  classical
  let A : Set (U ∪ V : Set T) := Subtype.val ⁻¹' U
  let B : Set (U ∪ V : Set T) := Subtype.val ⁻¹' V
  let f (z : (U ∪ V : Set T)) : Z :=
    if hz : z.val ∈ U then a ⟨z.val, hz⟩ else b ⟨z.val, z.property.resolve_left hz⟩
  have hA (z : A) : f z.val = a ⟨z.val.val, z.property⟩ := dif_pos z.property
  have hB (z : B) : f z.val = b ⟨z.val.val, z.property⟩ := by
    dsimp only [f]
    split
    · exact h _ ‹_› z.property
    · rfl
  have hfA : ContinuousOn f A := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (a.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _)).congr (fun z => (hA z).symm)
  have hfB : ContinuousOn f B := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (b.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _)).congr (fun z => (hB z).symm)
  have hc := hfA.union_of_isClosed hfB (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
  have he : A ∪ B = Set.univ := Set.eq_univ_of_forall fun z => z.property
  rw [he, continuousOn_univ] at hc
  refine ⟨⟨f, hc⟩, fun x => hA ⟨_, x.property⟩, fun x => hB ⟨_, x.property⟩⟩

private def HasCOBLif {X Y : TopCat.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (f : C(I × I^Fin n, Y)) (g : C(cubeOpenBox n, X)),
    (∀ a : cubeOpenBox n, p (g a) = f a.val) →
    ∃ F : C(I × I^Fin n, X),
      (∀ a : cubeOpenBox n, F a.val = g a) ∧ (∀ x, p (F x) = f x)

private theorem cubOBLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasCOBLif p) (n : ℕ) (f : C(I × I^Fin n, Y))
    (a : C(I^Fin n, X)) (b : C(I × _root_.Cube.boundary (Fin n), X))
    (hab : ∀ z : _root_.Cube.boundary (Fin n), a z.val = b (0, z))
    (ha : ∀ z, p (a z) = f (0, z))
    (hb : ∀ (t : I) (z : _root_.Cube.boundary (Fin n)), p (b (t, z)) = f (t, z.val)) :
    ∃ F : C(I × I^Fin n, X), (∀ z, F (0, z) = a z) ∧
      (∀ (t : I) (z : _root_.Cube.boundary (Fin n)), F (t, z.val) = b (t, z)) ∧
      (∀ x, p (F x) = f x) := by
  let U : Set (I × I^Fin n) := {z | z.1 = 0}
  let V : Set (I × I^Fin n) := Prod.snd ⁻¹' _root_.Cube.boundary (Fin n)
  let a' : C(U, X) := a.comp ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  let b' : C(V, X) := b.comp ⟨fun z => (z.val.1, ⟨z.val.2, z.property⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
      (continuous_snd.comp continuous_subtype_val) _)⟩
  obtain ⟨g, hg₀, hgB⟩ := glueClosed (isClosed_eq continuous_fst continuous_const)
    ((iCcBou n).preimage continuous_snd) a' b' (fun z hz hB => by
      change a z.2 = b (z.1, ⟨z.2, hB⟩)
      change z.1 = 0 at hz
      rw [hz]
      exact hab ⟨z.2, hB⟩)
  have h : ∀ z : cubeOpenBox n, p (g z) = f z.val := by
    rintro ⟨⟨t, z⟩, (ht | hB)⟩
    · change t = 0 at ht
      subst t
      exact (congrArg p (hg₀ ⟨(0, z), rfl⟩)).trans (ha z)
    · exact (congrArg p (hgB ⟨(t, z), hB⟩)).trans (hb t ⟨z, hB⟩)
  obtain ⟨F, hF, hpF⟩ := hp n f g h
  exact ⟨F, fun z => (hF ⟨(0, z), Or.inl rfl⟩).trans (hg₀ ⟨(0, z), rfl⟩),
    fun t z => (hF ⟨(t, z.val), Or.inr z.property⟩).trans (hgB ⟨(t, z.val), z.property⟩), hpF⟩

private theorem recCLif {X Y : TopCat.{u}} (p : X ⟶ Y) (hp : HasCOBLif p)
    {n : ℕ} (a : C(I^Fin n, X)) (b : C(I^Fin n, Y))
    (H : (p.hom.comp a).HomotopyRel b (_root_.Cube.boundary (Fin n))) :
    ∃ F : C(I^Fin n, X), (∀ z ∈ _root_.Cube.boundary (Fin n), F z = a z) ∧
      (∀ z, p (F z) = b z) := by
  let wall : C(I × _root_.Cube.boundary (Fin n), X) := a.comp
    ⟨fun z => z.2.val, continuous_subtype_val.comp continuous_snd⟩
  obtain ⟨G, _, hG, hbase⟩ := cubOBLif p hp n H.toHomotopy.toContinuousMap a wall
    (fun _ => rfl) (fun z => (H.apply_zero z).symm) (fun t z => (H.eq_fst t z.property).symm)
  refine ⟨G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩, ?_, ?_⟩
  · intro z hz
    exact hG 1 ⟨z, hz⟩
  · intro z
    exact (hbase (1, z)).trans (H.apply_one z)

private def mapBCub {X Y : TopCat.{u}} (p : X ⟶ Y) {n : ℕ} {x : X}
    (a : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (p x) :=
  ⟨p.hom.comp a.val, fun z hz => congrArg p (a.property z hz)⟩

private theorem weaHElBCub {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasCOBLif p) (he : IsWeakHomotopyEquivalence p.hom)
    {n : ℕ} (hn : 0 < n) {x : X} (b : GenLoop (Fin n) Y (p x)) :
    ∃ a : GenLoop (Fin n) X x, ∀ z, p (a z) = b z := by
  obtain ⟨A, hA⟩ := (he.2 n hn x).2 (Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  change Quotient.mk _ (mapBCub p a) = Quotient.mk _ b at hA
  have h : (p.hom.comp a.val).HomotopicRel b.val (_root_.Cube.boundary (Fin n)) :=
    Quotient.exact hA
  obtain ⟨H⟩ := h
  obtain ⟨F, hF, hbase⟩ := recCLif p hp a.val b.val H
  exact ⟨⟨F, fun z hz => (hF z hz).trans (a.property z hz)⟩, hbase⟩

private theorem cubBWGlu {X : TopCat.{u}} (n : ℕ)
    (a : C(I × cubeOpenBox n, X)) (b : C(I × I^Fin n, X))
    (h : ∀ (t : I) (z : _root_.Cube.boundary (Fin n)),
      a (t, ⟨(1, z.val), Or.inr z.property⟩) = b (t, z.val)) :
    ∃ f : C(I × cubCBou n, X),
      (∀ (t : I) (z : cubeOpenBox n),
        f (t, ⟨z.val, z.property.imp_right Or.inr⟩) = a (t, z)) ∧
      (∀ (t : I) (z : I^Fin n), f (t, ⟨(1, z), Or.inr (Or.inl rfl)⟩) = b (t, z)) := by
  let U : Set (I × (I × I^Fin n)) := Prod.snd ⁻¹' cubeOpenBox n
  let V : Set (I × (I × I^Fin n)) := {z | z.2.1 = 1}
  have hU : IsClosed U := ((isClosed_eq continuous_fst continuous_const).union
    ((iCcBou n).preimage continuous_snd)).preimage continuous_snd
  have hV : IsClosed V := isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
  let a' : C(U, X) := a.comp ⟨fun z => (z.val.1, ⟨z.val.2, z.property⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
      (continuous_snd.comp continuous_subtype_val) _)⟩
  let b' : C(V, X) := b.comp ⟨fun z => (z.val.1, z.val.2.2),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩
  obtain ⟨f, ha, hb⟩ := glueClosed hU hV a' b' (fun ⟨t, s, z⟩ hU hV => by
    change s = 1 at hV
    subst s
    have hz : z ∈ _root_.Cube.boundary (Fin n) :=
      hU.resolve_left (fun h => one_ne_zero h)
    exact h t ⟨z, hz⟩)
  have hq (z : I × cubCBou n) : (z.1, z.2.val) ∈ U ∪ V := by
    rcases z.2.property with h₀ | h₁ | hB
    · exact Or.inl (Or.inl h₀)
    · exact Or.inr h₁
    · exact Or.inl (Or.inr hB)
  let q : C(I × cubCBou n, (U ∪ V : Set _)) :=
    ⟨fun z => ⟨(z.1, z.2.val), hq z⟩,
      Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) hq⟩
  exact ⟨f.comp q, fun t z => ha ⟨(t, z.val), z.property⟩,
    fun t z => hb ⟨(t, 1, z), rfl⟩⟩

private theorem weaHEnITot {X Y : TopCat.{u}} (p : X ⟶ Y)
    (he : IsWeakHomotopyEquivalence p.hom) {n : ℕ} {x : X} (a : GenLoop (Fin n) X x)
    (hpA : ∀ z, p (a z) = p x) :
    Nonempty (a.val.HomotopyRel (GenLoop.const : GenLoop (Fin n) X x).val
      (_root_.Cube.boundary (Fin n))) := by
  cases n with
  | zero =>
    let z₀ : I^Fin 0 := fun i => i.elim0
    have hh : ZerothHomotopy.mk (a z₀) = ZerothHomotopy.mk x :=
      he.1.1 (congrArg ZerothHomotopy.mk (hpA z₀))
    obtain ⟨q⟩ : Joined (a z₀) x := Quotient.exact hh
    exact ⟨{
      toHomotopy := {
        toContinuousMap := q.toContinuousMap.comp ContinuousMap.fst
        map_zero_left := fun z => q.source.trans (congrArg a (Subsingleton.elim z₀ z))
        map_one_left := fun _ => q.target }
      prop' := fun _ _ ⟨i, _⟩ => i.elim0 }⟩
  | succ n =>
    let b : GenLoop (Fin (n + 1)) X x := GenLoop.const
    have e : mapBCub p a = mapBCub p b :=
      GenLoop.ext _ _ hpA
    have hh : (Quotient.mk _ a : HomotopyGroup.Pi (n + 1) X x) = Quotient.mk _ b :=
      (he.2 (n + 1) (Nat.zero_lt_succ _) x).1 (congrArg (Quotient.mk _) e)
    exact Quotient.exact hh

private theorem weaHEnIFib {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasCOBLif p) (he : IsWeakHomotopyEquivalence p.hom)
    {n : ℕ} {x : X} (a : GenLoop (Fin n) X x) (hpA : ∀ z, p (a z) = p x) :
    ∃ H : a.val.HomotopyRel (GenLoop.const : GenLoop (Fin n) X x).val (_root_.Cube.boundary (Fin n)),
      ∀ z, p (H z) = p x := by
  obtain ⟨H⟩ := weaHEnITot p he a hpA
  let e := cubSFir n
  let b : GenLoop (Fin (n + 1)) Y (p x) := ⟨p.hom.comp (H.toHomotopy.toContinuousMap.comp
    ⟨e, e.continuous⟩), fun z hz => by
      have hB := (cubSFbou z).mpr hz
      change p (H (e z)) = p x
      obtain ht | ht | hw := hB
      · have h : (e z).1 = 0 := ht
        rw [show e z = (0, (e z).2) from Prod.ext h rfl, H.apply_zero]
        exact hpA _
      · have h : (e z).1 = 1 := ht
        rw [show e z = (1, (e z).2) from Prod.ext h rfl, H.apply_one]
        rfl
      · rw [show e z = ((e z).1, (e z).2) from rfl, H.eq_fst _ hw, a.property _ hw]⟩
  obtain ⟨K, hK⟩ := weaHElBCub p hp he (Nat.zero_lt_succ _) b
  let hrev : C(I × (I × I^Fin n), X) := H.toHomotopy.toContinuousMap.comp
    ⟨fun z => (unitInterval.symm z.1, z.2.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)⟩
  let krev : C(I × (I × I^Fin n), X) := K.val.comp ⟨fun z => e.symm (unitInterval.symm z.1, z.2.2),
    e.symm.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))⟩
  let side : C(I × cubeOpenBox n, X) := hrev.comp
    ⟨fun z => (z.1, z.2.val), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  let top : C(I × I^Fin n, X) := krev.comp ⟨fun z => (z.1, 1, z.2),
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩
  have hKboundary (z : cubCBou n) : K (e.symm z.val) = x :=
    K.property _ ((cubSFbou _).mp (by simpa [e] using z.property))
  have hcompat (t : I) (z : _root_.Cube.boundary (Fin n)) :
      side (t, ⟨(1, z.val), Or.inr z.property⟩) = top (t, z.val) := by
    change H (unitInterval.symm t, z.val) = K (e.symm (unitInterval.symm t, z.val))
    rw [H.eq_fst _ z.property, a.property _ z.property]
    exact (hKboundary ⟨_, Or.inr (Or.inr z.property)⟩).symm
  obtain ⟨W, hWa, hWb⟩ := cubBWGlu n side top hcompat
  let w : C(I × _root_.Cube.boundary (Fin (n + 1)), X) := W.comp
    ⟨fun z => (z.1, ⟨e z.2.val, (cubSFbou _).mpr z.2.property⟩),
      continuous_fst.prodMk (Continuous.subtype_mk
        (e.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)⟩
  let base : C(I × I^Fin (n + 1), Y) := p.hom.comp (hrev.comp
    ⟨fun z => (z.1, e z.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩)
  have hside (t : I) (z : cubeOpenBox n) : W (t, ⟨z.val, z.property.imp_right Or.inr⟩) =
      H (unitInterval.symm t, z.val.2) := hWa t z
  have htop (t : I) (z : I^Fin n) : W (t, ⟨(1, z), Or.inr (Or.inl rfl)⟩) =
      K (e.symm (unitInterval.symm t, z)) := hWb t z
  have hKproj (s : I) (z : I^Fin n) : p (K (e.symm (s, z))) = p (H (s, z)) :=
    (hK (e.symm (s, z))).trans (congrArg (fun q => p (H q)) (e.apply_symm_apply _))
  have hwall₀ (z : _root_.Cube.boundary (Fin (n + 1))) : x = w (0, z) := by
    change x = W (0, ⟨e z.val, _⟩)
    have hz := (cubSFbou z.val).mpr z.property
    obtain h₀ | h₁ | hB := hz
    · rw [hside 0 ⟨e z.val, Or.inl h₀⟩, unitInterval.symm_zero, H.apply_one]
      rfl
    · change (e z.val).1 = 1 at h₁
      have eq : e z.val = (1, (e z.val).2) := Prod.ext h₁ rfl
      rw [show (⟨e z.val, _⟩ : cubCBou n) =
          ⟨(1, (e z.val).2), Or.inr (Or.inl rfl)⟩ from Subtype.ext eq, htop,
        unitInterval.symm_zero]
      exact (hKboundary ⟨_, Or.inr (Or.inl rfl)⟩).symm
    · rw [hside 0 ⟨e z.val, Or.inr hB⟩, unitInterval.symm_zero, H.apply_one]
      rfl
  have hwall (t : I) (z : _root_.Cube.boundary (Fin (n + 1))) :
      p (w (t, z)) = base (t, z.val) := by
    change p (W (t, ⟨e z.val, _⟩)) = p (H (unitInterval.symm t, (e z.val).2))
    have hz := (cubSFbou z.val).mpr z.property
    obtain h₀ | h₁ | hB := hz
    · rw [hside t ⟨e z.val, Or.inl h₀⟩]
    · change (e z.val).1 = 1 at h₁
      have eq : e z.val = (1, (e z.val).2) := Prod.ext h₁ rfl
      rw [show (⟨e z.val, _⟩ : cubCBou n) =
          ⟨(1, (e z.val).2), Or.inr (Or.inl rfl)⟩ from Subtype.ext eq, htop, hKproj]
    · rw [hside t ⟨e z.val, Or.inr hB⟩]
  obtain ⟨G, _, hG, hpG⟩ := cubOBLif p hp (n + 1) base (ContinuousMap.const _ x) w
    hwall₀ (fun z => by
      change p x = p (H (unitInterval.symm 0, (e z).2))
      rw [unitInterval.symm_zero, H.apply_one]
      rfl) hwall
  let F : C(I × I^Fin n, X) := G.comp ⟨fun z => (1, e.symm z),
    continuous_const.prodMk e.symm.continuous⟩
  have hF (z : cubCBou n) : F z.val = W (1, z) := by
    have hz : e.symm z.val ∈ _root_.Cube.boundary (Fin (n + 1)) :=
      (cubSFbou _).mp (by simpa [e] using z.property)
    exact (hG 1 ⟨e.symm z.val, hz⟩).trans
      (congrArg (fun q : cubCBou n => W (1, q)) (Subtype.ext (e.apply_symm_apply _)))
  refine ⟨{ toHomotopy := { toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }
            prop' := ?_ }, ?_⟩
  · intro z
    change F (0, z) = a z
    rw [hF ⟨(0, z), Or.inl rfl⟩, hside 1 ⟨(0, z), Or.inl rfl⟩, unitInterval.symm_one]
    exact H.apply_zero z
  · intro z
    change F (1, z) = x
    rw [hF ⟨(1, z), Or.inr (Or.inl rfl)⟩, htop, unitInterval.symm_one]
    exact hKboundary ⟨(0, z), Or.inl rfl⟩
  · intro t z hz
    change F (t, z) = a z
    rw [hF ⟨(t, z), Or.inr (Or.inr hz)⟩, hside 1 ⟨(t, z), Or.inr hz⟩,
      unitInterval.symm_one]
    exact H.apply_zero z
  · intro z
    change p (G (1, e.symm z)) = p x
    rw [hpG]
    change p (H (unitInterval.symm 1, (e (e.symm z)).2)) = p x
    rw [e.apply_symm_apply, unitInterval.symm_one, H.apply_zero]
    exact hpA _

private theorem cubOBCon (n : ℕ) :
    ∃ (q : I × I^Fin n) (L : C(I × (I × I^Fin n), I × I^Fin n)),
      q ∈ cubeOpenBox n ∧ (∀ z, L (0, z) = z) ∧
      (∀ z, L (1, z) = q) ∧ (∀ (t : I) (z : cubeOpenBox n), L (t, z.val) ∈ cubeOpenBox n) := by
  let clip : ℝ → I := Set.projIcc 0 1 zero_le_one
  let a (t : I) : I := clip (1 - 2 * (t : ℝ))
  let b (t : I) : I := clip (2 - 2 * (t : ℝ))
  have ha : Continuous a := continuous_projIcc.comp (continuous_const.sub
    (continuous_const.mul continuous_subtype_val))
  have hb : Continuous b := continuous_projIcc.comp (continuous_const.sub
    (continuous_const.mul continuous_subtype_val))
  have hmul : Continuous (fun z : I × I => z.1 * z.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _
  let L : C(I × (I × I^Fin n), I × I^Fin n) :=
    ⟨fun z => (a z.1 * z.2.1, fun i => b z.1 * z.2.2 i),
      (hmul.comp ((ha.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_pi fun i => hmul.comp ((hb.comp continuous_fst).prodMk
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))⟩
  have ha₀ : a 0 = 1 := by
    change clip (1 - 2 * (0 : ℝ)) = 1
    norm_num [clip, Set.projIcc_right]
  have hb₀ : b 0 = 1 := by
    change clip (2 - 2 * (0 : ℝ)) = 1
    exact Set.projIcc_of_right_le zero_le_one (by norm_num : (1 : ℝ) ≤ 2 - 2 * 0)
  have ha₁ : a 1 = 0 := by
    change clip (1 - 2 * (1 : ℝ)) = 0
    exact Set.projIcc_of_le_left zero_le_one (by norm_num : (1 : ℝ) - 2 * 1 ≤ 0)
  have hb₁ : b 1 = 0 := by
    change clip (2 - 2 * (1 : ℝ)) = 0
    exact Set.projIcc_of_le_left zero_le_one (by norm_num : (2 : ℝ) - 2 * 1 ≤ 0)
  refine ⟨(0, fun _ => 0), L, Or.inl rfl, ?_, ?_, ?_⟩
  · intro z
    exact Prod.ext (by change a 0 * z.1 = z.1; rw [ha₀, one_mul])
      (funext fun i => by change b 0 * z.2 i = z.2 i; rw [hb₀, one_mul])
  · intro z
    exact Prod.ext (by change a 1 * z.1 = 0; rw [ha₁, zero_mul])
      (funext fun i => by change b 1 * z.2 i = 0; rw [hb₁, zero_mul])
  · intro t z
    by_cases h : (t : ℝ) ≤ 1 / 2
    · have hb' : b t = 1 := by
        change clip (2 - 2 * (t : ℝ)) = 1
        exact Set.projIcc_of_right_le zero_le_one (by linarith : (1 : ℝ) ≤ 2 - 2 * (t : ℝ))
      obtain h₀ | ⟨i, hi⟩ := z.property
      · exact Or.inl (by change a t * z.val.1 = 0; rw [h₀, mul_zero])
      · exact Or.inr ⟨i, by
          change b t * z.val.2 i = 0 ∨ b t * z.val.2 i = 1
          rwa [hb', one_mul]⟩
    · have ha' : a t = 0 := by
        change clip (1 - 2 * (t : ℝ)) = 0
        exact Set.projIcc_of_le_left zero_le_one (by linarith : (1 : ℝ) - 2 * (t : ℝ) ≤ 0)
      exact Or.inl (by change a t * z.val.1 = 0; rw [ha', zero_mul])

private theorem cubCBLOWHEqu {X Y : TopCat.{u}}
    (p : X ⟶ Y) (hp : HasCOBLif p) (he : IsWeakHomotopyEquivalence p.hom)
    (n : ℕ) (f : C(I × I^Fin n, Y)) (g : C(cubCBou n, X))
    (h : ∀ z : cubCBou n, p (g z) = f z.val) :
    ∃ F : C(I × I^Fin n, X),
      (∀ z : cubCBou n, F z.val = g z) ∧ (∀ z, p (F z) = f z) := by
  obtain ⟨q, L, hq, hL₀, hL₁, hbox⟩ := cubOBCon n
  let incl : C(cubeOpenBox n, cubCBou n) :=
    ContinuousMap.inclusion (fun _ hz => hz.imp_right Or.inr)
  let x := g (incl ⟨q, hq⟩)
  let a : C(I × cubeOpenBox n, X) := g.comp (incl.comp ⟨fun z => ⟨L (z.1, z.2.val), hbox z.1 z.2⟩,
    Continuous.subtype_mk (L.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩)
  let b : C(I^Fin n, X) := g.comp ⟨fun z => ⟨(1, z), Or.inr (Or.inl rfl)⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_id) _⟩
  let w : C(I × _root_.Cube.boundary (Fin n), X) := a.comp ⟨fun z =>
    (z.1, ⟨(1, z.2.val), Or.inr z.2.property⟩),
    continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)) _)⟩
  let base : C(I × I^Fin n, Y) := f.comp (L.comp ⟨fun z => (z.1, 1, z.2),
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩)
  have ha₀ (z : cubeOpenBox n) : a (0, z) = g (incl z) := by
    apply congrArg g
    exact Subtype.ext (hL₀ z.val)
  have ha₁ (z : cubeOpenBox n) : a (1, z) = x := by
    apply congrArg g
    exact Subtype.ext (hL₁ z.val)
  have hpa (t : I) (z : cubeOpenBox n) : p (a (t, z)) = f (L (t, z.val)) := h _
  obtain ⟨G, hG₀, hGw, hGp⟩ := cubOBLif p hp n base b w
    (fun z => (ha₀ ⟨(1, z.val), Or.inr z.property⟩).symm)
    (fun z => (h ⟨(1, z), Or.inr (Or.inl rfl)⟩).trans
      (congrArg f (hL₀ (1, z)).symm))
    (fun t z => hpa t ⟨(1, z.val), Or.inr z.property⟩)
  let a₁ : GenLoop (Fin n) X x := ⟨G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩,
    fun z hz => (hGw 1 ⟨z, hz⟩).trans (ha₁ ⟨(1, z), Or.inr hz⟩)⟩
  have hpx : p x = f q := h (incl ⟨q, hq⟩)
  have hpa₁ (z : I^Fin n) : p (a₁ z) = p x :=
    (hGp (1, z)).trans ((congrArg f (hL₁ (1, z))).trans hpx.symm)
  obtain ⟨H, hHp⟩ := weaHEnIFib p hp he a₁ hpa₁
  let F₁ : C(I × I^Fin n, X) := H.symm.toHomotopy.toContinuousMap
  have hF₁p (z : I × I^Fin n) : p (F₁ z) = f q := (hHp _).trans hpx
  have hF₁box (z : cubeOpenBox n) : F₁ z.val = x := by
    obtain ⟨⟨s, z⟩, h₀ | hB⟩ := z
    · change s = 0 at h₀
      subst s
      exact H.symm.apply_zero z
    · exact H.symm.eq_fst s hB
  let e := cubSFir n
  obtain ⟨wall, hwallA, hwallB⟩ := cubBWGlu n a G (fun t z => (hGw t z).symm)
  have hw₀ (z : cubCBou n) : wall (0, z) = g z := by
    rcases z with ⟨⟨s, z⟩, h₀ | h₁ | hB⟩
    · exact (hwallA 0 ⟨(s, z), Or.inl h₀⟩).trans (ha₀ _)
    · change s = 1 at h₁
      subst s
      exact (hwallB 0 z).trans (hG₀ z)
    · exact (hwallA 0 ⟨(s, z), Or.inr hB⟩).trans (ha₀ _)
  have hw₁ (z : cubCBou n) : F₁ z.val = wall (1, z) := by
    rcases z with ⟨⟨s, z⟩, h₀ | h₁ | hB⟩
    · exact (hF₁box ⟨(s, z), Or.inl h₀⟩).trans
        ((hwallA 1 ⟨(s, z), Or.inl h₀⟩).trans (ha₁ _)).symm
    · change s = 1 at h₁
      subst s
      exact (H.symm.apply_one z).trans (hwallB 1 z).symm
    · exact (hF₁box ⟨(s, z), Or.inr hB⟩).trans
        ((hwallA 1 ⟨(s, z), Or.inr hB⟩).trans (ha₁ _)).symm
  have hwp (t : I) (z : cubCBou n) : p (wall (t, z)) = f (L (t, z.val)) := by
    rcases z with ⟨⟨s, z⟩, h₀ | h₁ | hB⟩
    · exact (congrArg p (hwallA t ⟨(s, z), Or.inl h₀⟩)).trans (hpa t _)
    · change s = 1 at h₁
      subst s
      exact (congrArg p (hwallB t z)).trans (hGp (t, z))
    · exact (congrArg p (hwallA t ⟨(s, z), Or.inr hB⟩)).trans (hpa t _)
  let revWall : C(I × _root_.Cube.boundary (Fin (n + 1)), X) := wall.comp
    ⟨fun z => (unitInterval.symm z.1, ⟨e z.2.val, (cubSFbou _).mpr z.2.property⟩),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk (Continuous.subtype_mk
        (e.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)⟩
  let revBase : C(I × I^Fin (n + 1), Y) := f.comp (L.comp
    ⟨fun z => (unitInterval.symm z.1, e z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)⟩)
  obtain ⟨J, _, hJw, hJp⟩ := cubOBLif p hp (n + 1) revBase
    (F₁.comp ⟨e, e.continuous⟩) revWall
    (fun z => by
      change F₁ (e z.val) = wall (unitInterval.symm 0, ⟨e z.val, (cubSFbou _).mpr z.property⟩)
      rw [unitInterval.symm_zero]
      exact hw₁ ⟨e z.val, (cubSFbou _).mpr z.property⟩)
    (fun z => by
      change p (F₁ (e z)) = f (L (unitInterval.symm 0, e z))
      rw [unitInterval.symm_zero, hL₁]
      exact hF₁p _)
    (fun t z => hwp (unitInterval.symm t) ⟨e z.val, (cubSFbou _).mpr z.property⟩)
  refine ⟨J.comp ⟨fun z => (1, e.symm z), continuous_const.prodMk e.symm.continuous⟩, ?_, ?_⟩
  · intro z
    have hz : e.symm z.val ∈ _root_.Cube.boundary (Fin (n + 1)) :=
      (cubSFbou _).mp (by simpa [e] using z.property)
    refine (hJw 1 ⟨e.symm z.val, hz⟩).trans ?_
    change wall (unitInterval.symm 1, ⟨e (e.symm z.val), _⟩) = g z
    rw [unitInterval.symm_one]
    exact (hw₀ _).trans (congrArg g (Subtype.ext (e.apply_symm_apply _)))
  · intro z
    refine (hJp (1, e.symm z)).trans ?_
    change f (L (unitInterval.symm 1, e (e.symm z))) = f z
    rw [unitInterval.symm_one, hL₀, e.apply_symm_apply]

private theorem weaHEcBLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : HasCOBLif p) (he : IsWeakHomotopyEquivalence p.hom) :
    HasACBLif p := by
  intro n f g h
  cases n with
  | zero =>
    let z₀ : I^Fin 0 := fun i => i.elim0
    obtain ⟨a, ha⟩ := he.1.2 (ZerothHomotopy.mk (f z₀))
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨q⟩ : Joined (p x) (f z₀) := Quotient.exact ha
    let A : C(I^Fin 0, X) := ContinuousMap.const _ x
    let B : C(I × _root_.Cube.boundary (Fin 0), X) := ContinuousMap.const _ x
    obtain ⟨G, _, _, hG⟩ := cubOBLif p hp 0 (q.toContinuousMap.comp ContinuousMap.fst)
      A B (fun _ => rfl) (fun _ => q.source.symm) (fun _ z => (z.property.elim fun i => i.elim0))
    refine ⟨ContinuousMap.const _ (G (1, z₀)), ?_, ?_⟩
    · rintro ⟨z, ⟨i, _⟩⟩
      exact i.elim0
    · intro z
      exact (hG (1, z₀)).trans (q.target.trans (congrArg f (Subsingleton.elim z₀ z)))
  | succ n =>
    let e := cubSFir n
    let g' : C(cubCBou n, X) := g.comp
      ⟨fun z => ⟨e.symm z.val, (cubSFbou _).mp (by simpa [e] using z.property)⟩,
        Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _⟩
    obtain ⟨F, hF, hFp⟩ := cubCBLOWHEqu
      p hp he n (f.comp ⟨e.symm, e.symm.continuous⟩) g' (fun z => h _)
    refine ⟨F.comp ⟨e, e.continuous⟩, ?_, ?_⟩
    · intro z
      exact (hF ⟨e z.val, (cubSFbou _).mpr z.property⟩).trans
        (congrArg g (Subtype.ext (e.symm_apply_apply _)))
    · intro z
      exact (hFp (e z)).trans (congrArg f (e.symm_apply_apply _))

private theorem cubOBWal {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] (n : ℕ)
    (a : C(T × I^Fin n, X)) (b : C(T × (I × _root_.Cube.boundary (Fin n)), X))
    (h : ∀ (t : T) (z : _root_.Cube.boundary (Fin n)), a (t, z.val) = b (t, 0, z)) :
    ∃ g : C(T × cubeOpenBox n, X),
      (∀ (t : T) (z : I^Fin n), g (t, ⟨(0, z), Or.inl rfl⟩) = a (t, z)) ∧
      (∀ (t : T) (s : I) (z : _root_.Cube.boundary (Fin n)),
        g (t, ⟨(s, z.val), Or.inr z.property⟩) = b (t, s, z)) := by
  let U : Set (T × I × I^Fin n) := {z | z.2.1 = 0}
  let V : Set (T × I × I^Fin n) := (Prod.snd ∘ Prod.snd) ⁻¹' _root_.Cube.boundary (Fin n)
  let a' : C(U, X) := a.comp ⟨fun z => (z.val.1, z.val.2.2),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩
  let b' : C(V, X) := b.comp ⟨fun z => (z.val.1, z.val.2.1, ⟨z.val.2.2, z.property⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) _))⟩
  obtain ⟨g, hg₀, hgB⟩ := glueClosed (U := U) (V := V)
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
    ((iCcBou n).preimage (continuous_snd.comp continuous_snd)) a' b'
    (fun ⟨t, s, z⟩ hs hz => by
      change s = 0 at hs
      subst s
      exact h t ⟨z, hz⟩)
  let j : C(T × cubeOpenBox n, (U ∪ V : Set _)) :=
    ⟨fun z => ⟨(z.1, z.2.val), z.2.property⟩,
      Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun z => z.2.property)⟩
  exact ⟨g.comp j, fun t z => hg₀ ⟨(t, 0, z), rfl⟩,
    fun t s z => hgB ⟨(t, s, z.val), z.property⟩⟩

private theorem extCOBox {X : Type*} [TopologicalSpace X] (n : ℕ)
    (a : C(I^Fin n, X)) (b : C(I × _root_.Cube.boundary (Fin n), X))
    (h : ∀ z : _root_.Cube.boundary (Fin n), a z.val = b (0, z)) :
    ∃ F : C(I × I^Fin n, X), (∀ z, F (0, z) = a z) ∧
      (∀ (t : I) (z : _root_.Cube.boundary (Fin n)), F (t, z.val) = b (t, z)) := by
  let a' : C(Unit × I^Fin n, X) := a.comp ContinuousMap.snd
  let b' : C(Unit × (I × _root_.Cube.boundary (Fin n)), X) := b.comp ContinuousMap.snd
  obtain ⟨g, hg₀, hgB⟩ := cubOBWal n a' b' (fun _ z => h z)
  obtain ⟨r, _, _, _, _, _, hr, _⟩ := cubOBArc n
  let j : C(cubeOpenBox n, Unit × cubeOpenBox n) := ⟨fun z => ((), z), continuous_const.prodMk continuous_id⟩
  refine ⟨g.comp (j.comp r), ?_, ?_⟩
  · intro z
    change g ((), r (0, z)) = a z
    rw [hr ⟨(0, z), Or.inl rfl⟩]
    exact hg₀ () z
  · intro t z
    change g ((), r (t, z.val)) = b (t, z)
    rw [hr ⟨(t, z.val), Or.inr z.property⟩]
    exact hgB () t z

private def CubTra {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    (q : Path x y) (a : GenLoop (Fin n) X x) (b : GenLoop (Fin n) X y) : Prop :=
  ∃ H : a.val.Homotopy b.val, ∀ (t : I) (z : _root_.Cube.boundary (Fin n)), H (t, z.val) = q t

private theorem CubTra.exists_target {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    (q : Path x y) (a : GenLoop (Fin n) X x) : ∃ b, CubTra q a b := by
  let side : C(I × _root_.Cube.boundary (Fin n), X) := q.toContinuousMap.comp ContinuousMap.fst
  obtain ⟨F, F₀, FW⟩ := extCOBox n a.val side
    (fun z => (a.property z.val z.property).trans q.source.symm)
  let b : GenLoop (Fin n) X y :=
    ⟨F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩,
      fun z hz => (FW 1 ⟨z, hz⟩).trans q.target⟩
  exact ⟨b, ⟨F, F₀, fun _ => rfl⟩, FW⟩

private theorem CubTra.reverse {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    {q : Path x y} {a : GenLoop (Fin n) X x} {b : GenLoop (Fin n) X y}
    (h : CubTra q a b) : CubTra q.symm b a := by
  obtain ⟨F, FW⟩ := h
  exact ⟨F.symm, fun t z => FW (unitInterval.symm t) z⟩

private theorem CubTra.target_homotopic {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    {q : Path x y} {a a' : GenLoop (Fin n) X x} {b b' : GenLoop (Fin n) X y}
    (h : CubTra q a b) (h' : CubTra q a' b') (ha : GenLoop.Homotopic a a') :
    GenLoop.Homotopic b b' := by
  obtain ⟨F, FW⟩ := h
  obtain ⟨G, GW⟩ := h'
  obtain ⟨R⟩ := ha
  let side : C(I × (I × _root_.Cube.boundary (Fin n)), X) := q.toContinuousMap.comp ContinuousMap.fst
  obtain ⟨L, L₀, LW⟩ := cubOBWal n F.toContinuousMap side FW
  obtain ⟨W, WL, WG⟩ := cubBWGlu (X := TopCat.of X) n L G.toContinuousMap
    (fun t z => (LW t 1 z).trans (GW t z).symm)
  let e := cubSFir n
  let w : C(I × _root_.Cube.boundary (Fin (n + 1)), X) := W.comp
    ⟨fun z => (z.1, ⟨e z.2.val, (cubSFbou _).mpr z.2.property⟩),
      continuous_fst.prodMk (Continuous.subtype_mk
        (e.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)⟩
  let r : C(I^Fin (n + 1), X) := R.toHomotopy.toContinuousMap.comp ⟨e, e.continuous⟩
  have hw₀ (z : _root_.Cube.boundary (Fin (n + 1))) : r z.val = w (0, z) := by
    have hz := (cubSFbou z.val).mpr z.property
    change R (e z.val) = W (0, ⟨e z.val, hz⟩)
    rcases hz with h₀ | h₁ | hB
    · have he : e z.val = (0, (e z.val).2) := Prod.ext h₀ rfl
      exact (congrArg (fun u => R u) he).trans ((R.apply_zero _).trans
        ((F.apply_zero _).symm.trans ((L₀ 0 _).symm.trans
          ((WL 0 ⟨(0, (e z.val).2), Or.inl rfl⟩).symm.trans
            (congrArg (fun u : cubCBou n => W (0, u)) (Subtype.ext he.symm))))))
    · have he : e z.val = (1, (e z.val).2) := Prod.ext h₁ rfl
      exact (congrArg (fun u => R u) he).trans ((R.apply_one _).trans
        ((G.apply_zero _).symm.trans ((WG 0 _).symm.trans
          (congrArg (fun u : cubCBou n => W (0, u)) (Subtype.ext he.symm)))))
    · exact (R.eq_fst _ hB).trans ((a.property _ hB).trans (q.source.symm.trans
        ((LW 0 (e z.val).1 ⟨(e z.val).2, hB⟩).symm.trans
          (WL 0 ⟨e z.val, Or.inr hB⟩).symm)))
  obtain ⟨K, _, KW⟩ := extCOBox (n + 1) r w hw₀
  let f : C(I × I^Fin n, X) := K.comp ⟨fun z => (1, e.symm z), continuous_const.prodMk e.symm.continuous⟩
  have hf (z : cubCBou n) : f z.val = W (1, z) := by
    have hz : e.symm z.val ∈ _root_.Cube.boundary (Fin (n + 1)) :=
      (cubSFbou _).mp (by simpa [e] using z.property)
    exact (KW 1 ⟨e.symm z.val, hz⟩).trans
      (congrArg (fun u : cubCBou n => W (1, u)) (Subtype.ext (e.apply_symm_apply _)))
  refine ⟨{ toHomotopy := ⟨f, ?_, ?_⟩, prop' := ?_ }⟩
  · intro z
    change f (0, z) = b z
    exact (hf ⟨(0, z), Or.inl rfl⟩).trans ((WL 1 ⟨(0, z), Or.inl rfl⟩).trans
      ((L₀ 1 z).trans (F.apply_one z)))
  · intro z
    change f (1, z) = b' z
    exact (hf ⟨(1, z), Or.inr (Or.inl rfl)⟩).trans ((WG 1 z).trans (G.apply_one z))
  · intro t z hz
    change f (t, z) = b z
    exact (hf ⟨(t, z), Or.inr (Or.inr hz)⟩).trans ((WL 1 ⟨(t, z), Or.inr hz⟩).trans
      ((LW 1 t ⟨z, hz⟩).trans (q.target.trans (b.property z hz).symm)))

private noncomputable def cubTCla {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    (q : Path x y) : HomotopyGroup.Pi n X x → HomotopyGroup.Pi n X y :=
  Quotient.lift (fun a => Quotient.mk _ (CubTra.exists_target q a).choose)
    (fun a b h => Quotient.sound (CubTra.target_homotopic
      (CubTra.exists_target q a).choose_spec (CubTra.exists_target q b).choose_spec h))

private theorem cubTCapp {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    {q : Path x y} {a : GenLoop (Fin n) X x} {b : GenLoop (Fin n) X y} (h : CubTra q a b) :
    cubTCla q (Quotient.mk _ a) = Quotient.mk _ b :=
  Quotient.sound ((CubTra.exists_target q a).choose_spec.target_homotopic h (GenLoop.Homotopic.refl _))

private theorem cubTCinv {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    (q : Path x y) : Function.LeftInverse (cubTCla (n := n) q.symm) (cubTCla q) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro a
  obtain ⟨b, h⟩ := CubTra.exists_target q a
  rw [cubTCapp h, cubTCapp h.reverse]

private theorem cubTCbij {X : Type*} [TopologicalSpace X] {n : ℕ} {x y : X}
    (q : Path x y) : Function.Bijective (cubTCla (n := n) q) :=
  ⟨(cubTCinv q).injective, by
    simpa only [Path.symm_symm] using (cubTCinv (n := n) q.symm).surjective⟩

private theorem cubTCnat {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} {x y : X}
    (q : Path x y) : (cubTCla (q.map f.hom.continuous)) ∘ homotopyGroupMap f.hom n x =
      homotopyGroupMap f.hom n y ∘ cubTCla q := by
  funext a
  refine Quotient.inductionOn a ?_
  intro a
  obtain ⟨b, h⟩ := CubTra.exists_target q a
  change cubTCla (q.map f.hom.continuous) (Quotient.mk _ (mapBCub f a)) =
    homotopyGroupMap f.hom n y (cubTCla q (Quotient.mk _ a))
  rw [cubTCapp h]
  obtain ⟨H, HW⟩ := h
  have hf : CubTra (q.map f.hom.continuous) (mapBCub f a) (mapBCub f b) :=
    ⟨⟨f.hom.comp H.toContinuousMap, fun z => congrArg f (H.apply_zero z),
      fun z => congrArg f (H.apply_one z)⟩, fun t z => congrArg f (HW t z)⟩
  exact cubTCapp hf

private theorem weaHEcpre {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : IsWeakHomotopyEquivalence (f ≫ g).hom)
    (hf : IsWeakHomotopyEquivalence f.hom) : IsWeakHomotopyEquivalence g.hom := by
  constructor
  · change Function.Bijective (patCMap g)
    have h : Function.Bijective (patCMap f) := hf.1
    apply (Function.Bijective.of_comp_iff _ h).mp
    rw [← patCMcom]
    exact hfg.1
  · intro n hn y
    obtain ⟨x, hx⟩ := hf.1.2 (ZerothHomotopy.mk y)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q⟩ : Joined (f x) y := Quotient.exact hx
    have hg : Function.Bijective (homotopyGroupMap g.hom n (f x)) := by
      apply (Function.Bijective.of_comp_iff _ (hf.2 n hn x)).mp
      rw [← homGMcom]
      exact hfg.2 n hn x
    apply (Function.Bijective.of_comp_iff _ (cubTCbij q)).mp
    rw [← cubTCnat g q]
    exact (cubTCbij _).comp hg

private theorem sinMPEbLif {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : IsWeakHomotopyEquivalence p.hom) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (TopCat.toSSet.map (mapPEva p)) := by
  apply sinRocBLif
  apply weaHEcBLif
  · exact mapPCOBLif p
  · exact weaHEcpre (mapPCon p) (mapPEva p)
      hp (mapPCwHEqu p)

private theorem RelPLif.of_absolute {M E B : SSet.{u}} {j : M ⟶ E} {p : E ⟶ B}
    [SSet.KanComplex E] [Fibration p] [Fibration (j ≫ p)]
    (hj : RelPLif j (terminal.from E)) :
    RelPLif j p := by
  intro n a f ha
  obtain ⟨g, H, hg, hH₀, hH₁, hHS, hHB⟩ := hj n a f ha
  obtain ⟨K, hK₀, hK₁, hKS, _⟩ := revFHom (i := ∂Δ[n].ι) hH₀ hH₁
    (hHS.trans (by rw [ha])) hHB
  simp only [reassoc_of% hg] at hKS
  let S := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let T := (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨L, hL₀, hLS, hLB⟩ := extAPHor (p := j ≫ p) 0
    (fst _ _ ≫ g) (fst _ _ ≫ a) (K ≫ p)
    (by rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc, hg])
    (by simp only [intSta, Category.assoc, reassoc_of% hK₀])
    (by simp only [Category.assoc, reassoc_of% hKS])
  have hSL : (S.unionProd T).ι ≫ K = (S.unionProd T).ι ≫ L ≫ j := by
    apply (SSet.Subcomplex.unionProd.isPushout S T).hom_ext
    · rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc,
        reassoc_of% hL₀, intSta, Category.assoc, hK₀]
    · rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc,
        hKS, reassoc_of% hLS]
  have : HasLiftingProperty ((S.unionProd T).unionProd ∂Δ[1]).ι p :=
    (SSet.anodyneExtensions_unionProd_ι' _ _ (SSet.anodyneExtensions_unionProd_ι _ _
      (SSet.anodyneExtensions.horn_ι 0))) p (mem_fibrations p)
  obtain ⟨P, hP₀, hP₁, hPS, hPB⟩ := filRPOLif (S := S.unionProd T) hSL
    (by rw [Category.assoc, hLB])
  refine ⟨SSet.ι₁ ≫ L, SSet.ι₁ ▷ Δ[1] ≫ P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← SSet.ι₁_comp_assoc, hLS, SSet.ι₁_fst_assoc]
  · rw [SSet.ι₀_comp_assoc, hP₀, hK₁]
  · rw [SSet.ι₁_comp_assoc, hP₁, Category.assoc]
  · let v : (S : SSet) ⟶ S.unionProd T := SSet.ι₁ ≫ SSet.Subcomplex.unionProd.ι₂ S T
    have hv : v ≫ (S.unionProd T).ι = S.ι ≫ SSet.ι₁ := by
      simp only [v, Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, SSet.ι₁_comp]
    change S.ι ▷ Δ[1] ≫ SSet.ι₁ ▷ Δ[1] ≫ P = _
    rw [← comp_whiskerRight_assoc, ← hv, comp_whiskerRight_assoc, hPS,
      whiskerRight_fst_assoc, reassoc_of% hv, hK₁, ← ha]
  · rw [Category.assoc, hPB, whiskerRight_fst_assoc, reassoc_of% hK₁]

open scoped Topology

private def mapPPri {X Y : TopCat.{u}} (f : X ⟶ Y) :
    mapPSpa f ⊗ TopCat.I ⟶ Y :=
  TopCat.ofHom ⟨fun z => z.1.val.2 z.2.down,
    continuous_eval.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
        (continuous_uliftDown.comp continuous_snd))⟩

private theorem absRPLowHEqu {X Y : TopCat.{u}}
    (p : X ⟶ Y) (hp : IsWeakHomotopyEquivalence p.hom) :
    RelPLif (TopCat.toSSet.map p) (terminal.from (TopCat.toSSet.obj Y)) := by
  intro n a f ha
  let s := a ≫ TopCat.toSSet.map (mapPCon p)
  have hse : mapPCon p ≫ mapPEva p = p := rfl
  have hs : CommSq s ∂Δ[n].ι (TopCat.toSSet.map (mapPEva p)) f := by
    constructor
    rw [Category.assoc, ← TopCat.toSSet.map_comp, hse, ha]
  have := sinMPEbLif p hp n
  let g := hs.lift
  let K := mapPPri p
  have hK₀ : TopCat.ι₀ ≫ K = mapPEva p := rfl
  have hK₁ : TopCat.ι₁ ≫ K = mapPSou p ≫ p := by
    apply ConcreteCategory.hom_ext
    exact fun x => x.prop
  have hKf : mapPCon p ▷ TopCat.I ≫ K = fst _ _ ≫ p := rfl
  refine ⟨g ≫ TopCat.toSSet.map (mapPSou p), g ▷ Δ[1] ≫ sinPri K,
    ?_, ?_, ?_, ?_, terminalIsTerminal.hom_ext _ _⟩
  · rw [← Category.assoc, hs.fac_left, Category.assoc, ← TopCat.toSSet.map_comp]
    simp [show mapPCon p ≫ mapPSou p = 𝟙 _ from rfl]
  · rw [SSet.ι₀_comp_assoc]
    simpa only [sinPri, SSet.stdSimplex.ι₀_whiskerLeft_toSSetObjI_μ_assoc,
      ← TopCat.toSSet.map_comp, hK₀] using hs.fac_right
  · rw [SSet.ι₁_comp_assoc]
    simp only [sinPri, SSet.stdSimplex.ι₁_whiskerLeft_toSSetObjI_μ_assoc,
      ← TopCat.toSSet.map_comp, hK₁]
    rw [TopCat.toSSet.map_comp, Category.assoc]
  · rw [← comp_whiskerRight_assoc, hs.fac_left]
    simp only [s, comp_whiskerRight_assoc, sinPwRig, hKf,
      sinPpro, whiskerRight_fst_assoc]

private theorem relativePathLifting_of_weakHomotopyEquivalence {X Y : TopCat.{u}}
    {B : SSet.{u}} (j : X ⟶ Y) (hj : IsWeakHomotopyEquivalence j.hom)
    (p : TopCat.toSSet.obj Y ⟶ B) [Fibration p] [Fibration (TopCat.toSSet.map j ≫ p)] :
    RelPLif (TopCat.toSSet.map j) p := by
  have := sinKCom Y
  exact RelPLif.of_absolute (absRPLowHEqu j hj)

open scoped BigOperators

private noncomputable def edgMas {m n : ℕ} (a : Fin m → Fin n)
    (x : stdSimplex ℝ (Fin m)) (h : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => (a j).val < h), x j

private theorem edgMbou {m n : ℕ} (a : Fin m → Fin n)
    (x : stdSimplex ℝ (Fin m)) (h : ℕ) :
    0 ≤ edgMas a x h ∧ edgMas a x h ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    exact fun j _ => stdSimplex.zero_le x j
  · rw [← stdSimplex.sum_eq_one x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => stdSimplex.zero_le x j)

private theorem edgMeoagr {m n : ℕ} (a : Fin m → Fin n)
    (x y : stdSimplex ℝ (Fin m)) (h : ℕ)
    (H : ¬ (∃ j, (a j).val < h) ∨ ¬ (∃ j, h ≤ (a j).val)) :
    edgMas a x h = edgMas a y h := by
  rcases H with H | H
  · have he : Finset.univ.filter (fun j => (a j).val < h) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun j _ hj => H ⟨j, hj⟩
    simp [edgMas, he]
  · have he : Finset.univ.filter (fun j => (a j).val < h) = Finset.univ := by
      apply Finset.filter_true_of_mem
      exact fun j _ => lt_of_not_ge (fun hj => H ⟨j, hj⟩)
    simp [edgMas, he]

private theorem edgMsdis {r m n : ℕ} (a : Fin r → Fin m → Fin n)
    (ha : ∀ i k, i < k → ∀ j l, a i j ≤ a k l)
    (x y : stdSimplex ℝ (Fin m)) (h : ℕ) :
    |(∑ i, edgMas (a i) x h) - ∑ i, edgMas (a i) y h| ≤ 1 := by
  classical
  let B (i : Fin r) := (∃ j, (a i j).val < h) ∧ (∃ j, h ≤ (a i j).val)
  have hbefore : ∀ i k, i < k → B i → B k → False := by
    rintro i k hik ⟨_, j, hj⟩ ⟨⟨l, hl⟩, _⟩
    exact (not_lt_of_ge (hj.trans (ha i k hik j l))) hl
  have he (i : Fin r) (hi : ¬ B i) : edgMas (a i) x h - edgMas (a i) y h = 0 := by
    apply sub_eq_zero.mpr
    exact edgMeoagr (a i) x y h (not_and_or.mp hi)
  rw [← Finset.sum_sub_distrib]
  by_cases H : ∃ i, B i
  · obtain ⟨i, hi⟩ := H
    rw [Finset.sum_eq_single i]
    · obtain ⟨hx₀, hx₁⟩ := edgMbou (a i) x h
      obtain ⟨hy₀, hy₁⟩ := edgMbou (a i) y h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro k _ hk
      apply he
      intro hB
      rcases lt_or_gt_of_ne hk with hki | hik
      · exact hbefore k i hki hB hi
      · exact hbefore i k hik hi hB
    · simp
  · rw [Finset.sum_eq_zero (fun i _ => he i (fun hi => H ⟨i, hi⟩)), abs_zero]
    norm_num

private theorem edgMssub {m n : ℕ} (a : Fin m → Fin n)
    (x : stdSimplex ℝ (Fin m)) (h : Fin n) :
    edgMas a x (h.val + 1) - edgMas a x h.val =
      ∑ j ∈ Finset.univ.filter (fun j => a j = h), x j := by
  classical
  have hd : Disjoint (Finset.univ.filter (fun j => (a j).val < h.val))
      (Finset.univ.filter (fun j => a j = h)) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    exact (Nat.ne_of_lt (Finset.mem_filter.mp hj).2) (congrArg Fin.val (Finset.mem_filter.mp hk).2)
  have he : Finset.univ.filter (fun j => (a j).val < h.val + 1) =
      Finset.univ.filter (fun j => (a j).val < h.val) ∪
        Finset.univ.filter (fun j => a j = h) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Fin.val_inj]
    omega
  unfold edgMas
  rw [he, Finset.sum_union hd, add_sub_cancel_left]

private theorem edgCsdis {r m n : ℕ} (a : Fin r → Fin m → Fin n)
    (ha : ∀ i k, i < k → ∀ j l, a i j ≤ a k l)
    (x y : stdSimplex ℝ (Fin m)) (h : Fin n) :
    |(∑ i, ∑ j ∈ Finset.univ.filter (fun j => a i j = h), x j) -
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => a i j = h), y j| ≤ 2 := by
  simp_rw [← edgMssub, Finset.sum_sub_distrib]
  have H₀ := abs_le.mp (edgMsdis a ha x y h.val)
  have H₁ := abs_le.mp (edgMsdis a ha x y (h.val + 1))
  exact abs_le.mpr ⟨by linarith [H₀.2, H₁.1], by linarith [H₀.1, H₁.2]⟩

private def edgSiz (r n : ℕ) : ℕ := (r + 1) * (n + 1) - 1

private theorem edgSsuc (r n : ℕ) : edgSiz r n + 1 = (r + 1) * (n + 1) := by
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos n)))

private def edgInd (r n : ℕ) :
    Fin (r + 1) × Fin (n + 1) ≃ Fin (edgSiz r n + 1) :=
  finProdFinEquiv.trans (finCongr (edgSsuc r n).symm)

private theorem edgIval (r n : ℕ) (p : Fin (r + 1) × Fin (n + 1)) :
    (edgInd r n p).val = p.2.val + (n + 1) * p.1.val := rfl

private theorem edgIl (r n : ℕ) (i k : Fin (r + 1)) (j l : Fin (n + 1)) :
    edgInd r n (i, j) ≤ edgInd r n (k, l) ↔ i < k ∨ i = k ∧ j ≤ l := by
  change (edgInd r n (i, j)).val ≤ (edgInd r n (k, l)).val ↔ _
  simp only [edgIval]
  by_cases h : i < k
  · refine iff_of_true ?_ (Or.inl h)
    have hmul : (n + 1) * (i.val + 1) ≤ (n + 1) * k.val :=
      Nat.mul_le_mul_left _ h
    rw [Nat.mul_add, mul_one] at hmul
    have hj := j.isLt
    omega
  by_cases h' : k < i
  · refine iff_of_false ?_ ?_
    · have hmul : (n + 1) * (k.val + 1) ≤ (n + 1) * i.val :=
        Nat.mul_le_mul_left _ h'
      rw [Nat.mul_add, mul_one] at hmul
      have hl := l.isLt
      omega
    · exact fun he => he.elim h (fun he => (ne_of_gt h') he.1)
  have he : i = k := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
  subst k
  simp

private def edgewiseMap {m n : SimplexCategory} (r : ℕ) (f : m ⟶ n) :
    ⦋edgSiz r m.len⦌ ⟶ ⦋edgSiz r n.len⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => edgInd r n.len
        ((edgInd r m.len).symm t |>.1, f.toOrderHom ((edgInd r m.len).symm t).2)
      monotone' := by
        intro s t h
        obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r m.len).surjective s
        obtain ⟨⟨k,l⟩, rfl⟩ := (edgInd r m.len).surjective t
        simp only [Equiv.symm_apply_apply]
        rw [edgIl] at h ⊢
        exact h.imp_right (fun ⟨e, hh⟩ => ⟨e, f.toOrderHom.monotone hh⟩) }

@[simp] private theorem edgewiseMap_apply {m n : SimplexCategory} (r : ℕ) (f : m ⟶ n)
    (i : Fin (r + 1)) (j : Fin (m.len + 1)) :
    (edgewiseMap r f).toOrderHom (edgInd r m.len (i,j)) =
      edgInd r n.len (i, f.toOrderHom j) := by
  change edgInd r n.len
    (((edgInd r m.len).symm (edgInd r m.len (i,j))).1,
      f.toOrderHom ((edgInd r m.len).symm (edgInd r m.len (i,j))).2) = _
  rw [Equiv.symm_apply_apply]

private abbrev edgOrd (r : ℕ) : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋edgSiz r n.len⦌
  map f := edgewiseMap r f
  map_id n := by
    ext t : 3
    obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r n.len).surjective t
    exact edgewiseMap_apply r (𝟙 n) i j
  map_comp {m n l} f g := by
    ext t : 3
    obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r m.len).surjective t
    change (edgewiseMap r (f ≫ g)).toOrderHom _ =
      (edgewiseMap r g).toOrderHom ((edgewiseMap r f).toOrderHom _)
    simp

private abbrev edgewise (r : ℕ) (X : SSet.{u}) : SSet.{u} := (edgOrd r).op ⋙ X

private def edgFir (r : ℕ) : 𝟭 SimplexCategory ⟶ edgOrd r where
  app n := SimplexCategory.Hom.mk
    { toFun := fun j => edgInd r n.len (0,j)
      monotone' := fun _ _ h => (edgIl _ _ _ _ _ _).mpr (Or.inr ⟨rfl,h⟩) }
  naturality {m n} f := by
    ext j : 3
    exact (edgewiseMap_apply r f 0 j).symm

private def edgCom (r : ℕ) (X : SSet.{u}) : edgewise r X ⟶ X where
  app n := X.map ((edgFir r).app n.unop).op
  naturality m n f := by
    change X.map ((edgOrd r).map f.unop).op ≫ X.map ((edgFir r).app n.unop).op =
      X.map ((edgFir r).app m.unop).op ≫ X.map f
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj ((edgFir r).naturality f.unop).symm)

private noncomputable def edgWei (r n : ℕ) (w : stdSimplex ℝ (Fin (r + 1)))
    (x : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (edgSiz r n + 1)) := by
  let point := fun k => w (((edgInd r n).symm k).1) * x (((edgInd r n).symm k).2)
  refine ⟨point, fun k => mul_nonneg (stdSimplex.zero_le w _) (stdSimplex.zero_le x _), ?_⟩
  rw [← Fintype.sum_equiv (edgInd r n) (fun ij => w ij.1 * x ij.2) point
    (fun ij => by simp [point])]
  simp [Fintype.sum_prod_type, ← Finset.mul_sum]

@[simp] private theorem edgewiseWeights_apply (r n : ℕ) (w : stdSimplex ℝ (Fin (r + 1)))
    (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (r + 1)) (j : Fin (n + 1)) :
    edgWei r n w x (edgInd r n (i,j)) = w i * x j := by
  change w ((edgInd r n).symm (edgInd r n (i,j))).1 *
    x ((edgInd r n).symm (edgInd r n (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem edgWcon (r n : ℕ) :
    Continuous (fun z : stdSimplex ℝ (Fin (r + 1)) × stdSimplex ℝ (Fin (n + 1)) =>
      edgWei r n z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r n).surjective k
  change Continuous (fun z : stdSimplex ℝ (Fin (r + 1)) × stdSimplex ℝ (Fin (n + 1)) =>
    edgWei r n z.1 z.2 (edgInd r n (i,j)))
  simp only [edgewiseWeights_apply]
  have hi : Continuous (fun z : stdSimplex ℝ (Fin (r + 1)) × stdSimplex ℝ (Fin (n + 1)) =>
      z.1 i) := (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hj : Continuous (fun z : stdSimplex ℝ (Fin (r + 1)) × stdSimplex ℝ (Fin (n + 1)) =>
      z.2 j) := (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  exact hi.mul hj

private noncomputable def edgUni (r : ℕ) : stdSimplex ℝ (Fin (r + 1)) :=
  ⟨fun _ => (1 : ℝ) / (r + 1), fun _ => by positivity, by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by positivity : (r : ℝ) + 1 ≠ 0)]⟩

private theorem simMcoo {a b : ℕ} (f : Fin a → Fin b)
    (s : stdSimplex ℝ (Fin a)) (k : Fin b) :
    stdSimplex.map f s k = ∑ i ∈ Finset.univ.filter (fun i => f i = k), s i :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ f s.val k

private theorem edgWnat {m n : SimplexCategory} (r : ℕ) (f : m ⟶ n)
    (w : stdSimplex ℝ (Fin (r + 1))) (x : stdSimplex ℝ (Fin (m.len + 1))) :
    stdSimplex.map (edgewiseMap r f).toOrderHom (edgWei r m.len w x) =
      edgWei r n.len w (stdSimplex.map f.toOrderHom x) := by
  classical
  apply Subtype.ext
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r n.len).surjective k
  change stdSimplex.map (edgewiseMap r f).toOrderHom (edgWei r m.len w x)
      (edgInd r n.len (i,j)) =
    edgWei r n.len w (stdSimplex.map f.toOrderHom x) (edgInd r n.len (i,j))
  rw [edgewiseWeights_apply, simMcoo, simMcoo, Finset.mul_sum]
  simp only [Finset.sum_filter]
  rw [← Fintype.sum_equiv (edgInd r m.len) (fun ij =>
    if ij.1 = i ∧ f.toOrderHom ij.2 = j then w ij.1 * x ij.2 else 0) _ (fun ij => by
      rcases ij with ⟨b,a⟩
      change (if b = i ∧ f.toOrderHom a = j then w b * x a else 0) =
        if (edgewiseMap r f).toOrderHom (edgInd r m.len (b,a)) =
          edgInd r n.len (i,j) then edgWei r m.len w x (edgInd r m.len (b,a))
          else 0
      simp [Prod.ext_iff])]
  rw [Fintype.sum_prod_type]
  simp only [ite_and]
  have hsum (b : Fin (r + 1)) :
    (∑ a, if b = i then if f.toOrderHom a = j then w b * x a else 0 else 0) =
      if b = i then ∑ a, if f.toOrderHom a = j then w i * x a else 0 else 0 := by
    by_cases hb : b = i
    · subst b
      simp
    · simp [hb]
  simp_rw [hsum]
  simp

private theorem edgWfir (r : ℕ) (m : SimplexCategory)
    (x : stdSimplex ℝ (Fin (m.len + 1))) :
    edgWei r m.len (stdSimplex.vertex 0) x =
      stdSimplex.map ((edgFir r).app m).toOrderHom x := by
  let n := m.len
  classical
  apply Subtype.ext
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r n).surjective k
  change edgWei r n (stdSimplex.vertex 0) x (edgInd r n (i,j)) =
    stdSimplex.map (fun a => edgInd r n (0,a)) x (edgInd r n (i,j))
  rw [edgewiseWeights_apply, simMcoo]
  have (a : Fin (n + 1)) :
      edgInd r n (0,a) = edgInd r n (i,j) ↔
        a = j ∧ i = 0 := by
    simp [Prod.ext_iff, eq_comm, and_comm]
  by_cases hi : i = 0
  · subst i
    simp [this, Finset.sum_filter]
  · simp [this, hi]

private theorem edgUmcoo {r m n : ℕ}
    (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌) (x : stdSimplex ℝ (Fin (m + 1))) (k : Fin (n + 1)) :
    stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x) k =
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j =>
        a.toOrderHom (edgInd r m (i,j)) = k), x j) / (r + 1) := by
  classical
  rw [simMcoo, Finset.sum_filter]
  rw [← Fintype.sum_equiv (edgInd r m) (fun ij =>
    if a.toOrderHom (edgInd r m ij) = k then x ij.2 / (r + 1) else 0) _
    (fun ⟨i,j⟩ => by
      change (if a.toOrderHom (edgInd r m (i,j)) = k then x j / (r + 1) else 0) =
        if a.toOrderHom (edgInd r m (i,j)) = k then
          edgWei r m (edgUni r) x (edgInd r m (i,j)) else 0
      rw [edgewiseWeights_apply]
      change _ = if a.toOrderHom (edgInd r m (i,j)) = k then
        (1 / (r + 1) : ℝ) * x j else 0
      rw [one_div, mul_comm, ← div_eq_mul_inv])]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_div, Finset.sum_filter]

private theorem edgUmdis {r m n : ℕ}
    (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌) (x y : stdSimplex ℝ (Fin (m + 1))) :
    dist (stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x))
      (stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) y)) ≤
      2 / (r + 1) := by
  have hr : 0 < (r : ℝ) + 1 := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity : 0 ≤ (2 : ℝ) / (r + 1))]
  intro k
  change dist (stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x) k)
    (stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) y) k) ≤ _
  simp only [Real.dist_eq, edgUmcoo, ← sub_div, abs_div, abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  exact edgCsdis (fun i j => a.toOrderHom (edgInd r m (i,j)))
    (fun i l h j k => a.toOrderHom.monotone ((edgIl _ _ _ _ _ _).mpr (Or.inl h))) x y k

private noncomputable def edgASim (r n : ℕ) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (edgSiz r n + 1))) :=
  ⟨edgWei r n (edgUni r),
    (edgWcon r n).comp (continuous_const.prodMk continuous_id)⟩

private noncomputable def edgAve {X : TopCat.{u}} (r : ℕ) :
    edgewise r (TopCat.toSSet.obj X) ⟶ TopCat.toSSet.obj X where
  app m := ↾fun x => (X.toSSetObjEquiv m).symm
    ((X.toSSetObjEquiv (op ⦋edgSiz r m.unop.len⦌) x).comp
      (edgASim r m.unop.len))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (X.toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro v
    change X.toSSetObjEquiv n ((X.toSSetObjEquiv n).symm _) v =
      X.toSSetObjEquiv n ((TopCat.toSSet.obj X).map f.unop.op
        ((X.toSSetObjEquiv m).symm _)) v
    rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map (edgewiseMap r f.unop).op x)
        (edgWei r n.unop.len (edgUni r) v) =
      X.toSSetObjEquiv _ x (edgWei r m.unop.len (edgUni r)
        (stdSimplex.map f.unop.toOrderHom v))
    rw [TopCat.toSSetObjEquiv_naturality_apply]
    exact congrArg (X.toSSetObjEquiv (op ⦋edgSiz r m.unop.len⦌) x)
      (edgWnat r f.unop (edgUni r) v)

private theorem edgAsogen {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {ι : Type*} [Finite ι] (n : ι → ℕ) (s : ∀ i, (TopCat.toSSet.obj X) _⦋n i⦌) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (m : SimplexCategory) (i : ι)
      (a : ⦋edgSiz r m.len⦌ ⟶ ⦋n i⦌),
      (edgAve r).app (op m) ((TopCat.toSSet.obj X).map a.op (s i)) ∈
        (smaSin U V).obj (op m) := by
  classical
  let := Fintype.ofFinite ι
  choose δ hδ hsmall using fun i =>
    smaSleb U V hU hV hUV (n i) (X.toSSetObjEquiv (op ⦋n i⦌) (s i))
  choose N hn using fun i => exists_nat_gt ((2 : ℝ) / δ i)
  refine ⟨Finset.univ.sup N, ?_⟩
  intro r hr m i a
  have hni : N i ≤ r := (Finset.le_sup (Finset.mem_univ i)).trans hr
  have hnr : (2 : ℝ) / δ i < (r : ℝ) + 1 := (hn i).trans_le (by exact_mod_cast Nat.le_succ_of_le hni)
  have hdiam : (2 : ℝ) / (r + 1) < δ i := by
    rw [div_lt_iff₀ (by positivity : 0 < (r : ℝ) + 1)]
    rw [div_lt_iff₀ (hδ i)] at hnr
    simpa [mul_comm] using hnr
  let g : C(stdSimplex ℝ (Fin (m.len + 1)), stdSimplex ℝ (Fin (n i + 1))) :=
    (⟨stdSimplex.map a.toOrderHom, stdSimplex.continuous_map _⟩ :
      C(stdSimplex ℝ (Fin (edgSiz r m.len + 1)), _)).comp
      (edgASim r m.len)
  have hmem := hsmall i m g (fun y z => (edgUmdis a y z).trans_lt hdiam)
  convert hmem using 1
  apply congrArg (X.toSSetObjEquiv (op m)).symm
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply a (s i) (edgASim r m.len z)

open MonoidalCategory
open scoped unitInterval

private noncomputable def edgInt (r : ℕ) (t : I) :
    stdSimplex ℝ (Fin (r + 1)) :=
  ⟨(1 - (t : ℝ)) • (stdSimplex.vertex (0 : Fin (r + 1))).val +
    (t : ℝ) • (edgUni r).val,
    convex_stdSimplex ℝ _ (stdSimplex.vertex (0 : Fin (r + 1))).property
      (edgUni r).property (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring)⟩

private theorem edgIcon (r : ℕ) :
    Continuous (edgInt r) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

private theorem edgIzer (r : ℕ) :
    edgInt r 0 = stdSimplex.vertex 0 := by
  apply Subtype.ext
  simp [edgInt]

private theorem edgIone (r : ℕ) :
    edgInt r 1 = edgUni r := by
  apply Subtype.ext
  simp [edgInt]

private noncomputable def edgTim {m : SimplexCategory} (θ : m ⟶ ⦋1⦌) :
    C(stdSimplex ℝ (Fin (m.len + 1)), I) :=
  ⟨fun x => stdSimplexHomeomorphUnitInterval (stdSimplex.map θ.toOrderHom x),
    stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map _)⟩

private theorem edgTnat {m n : SimplexCategory} (f : m ⟶ n) (θ : n ⟶ ⦋1⦌)
    (x : stdSimplex ℝ (Fin (m.len + 1))) :
    edgTim (f ≫ θ) x = edgTim θ (stdSimplex.map f.toOrderHom x) := by
  exact congrArg stdSimplexHomeomorphUnitInterval
    (stdSimplex.map_comp_apply f.toOrderHom θ.toOrderHom x).symm

private theorem edgTcon {m : SimplexCategory} (i : Fin 2)
    (x : stdSimplex ℝ (Fin (m.len + 1))) :
    edgTim (m.const ⦋1⦌ i) x = stdSimplexHomeomorphUnitInterval (stdSimplex.vertex i) := by
  apply congrArg stdSimplexHomeomorphUnitInterval
  apply Subtype.ext
  funext j
  change stdSimplex.map (fun _ : Fin (m.len + 1) => i) x j = (Pi.single i 1 : Fin 2 → ℝ) j
  rw [simMcoo]
  by_cases hj : i = j
  · subst j
    simp
  · simp [hj, eq_comm]

private noncomputable def edgPSim (r : ℕ) {m : SimplexCategory} (θ : m ⟶ ⦋1⦌) :
    C(stdSimplex ℝ (Fin (m.len + 1)), stdSimplex ℝ (Fin (edgSiz r m.len + 1))) :=
  ⟨fun x => edgWei r m.len (edgInt r (edgTim θ x)) x,
    (edgWcon r m.len).comp
      (((edgIcon r).comp (edgTim θ).continuous).prodMk continuous_id)⟩

private noncomputable def edgPri {X : TopCat.{u}} (r : ℕ) :
    edgewise r (TopCat.toSSet.obj X) ⊗ Δ[1] ⟶ TopCat.toSSet.obj X where
  app m := ↾fun z => (X.toSSetObjEquiv m).symm
    ((X.toSSetObjEquiv (op ⦋edgSiz r m.unop.len⦌) z.1).comp
      (edgPSim r (SSet.stdSimplex.objEquiv z.2)))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (X.toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro v
    change X.toSSetObjEquiv n ((X.toSSetObjEquiv n).symm _) v =
      X.toSSetObjEquiv n ((TopCat.toSSet.obj X).map f.unop.op
        ((X.toSSetObjEquiv m).symm _)) v
    rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map (edgewiseMap r f.unop).op x.1)
        (edgWei r n.unop.len
          (edgInt r (edgTim (f.unop ≫ SSet.stdSimplex.objEquiv x.2) v)) v) =
      X.toSSetObjEquiv _ x.1 (edgWei r m.unop.len
        (edgInt r (edgTim (SSet.stdSimplex.objEquiv x.2)
          (stdSimplex.map f.unop.toOrderHom v))) (stdSimplex.map f.unop.toOrderHom v))
    rw [TopCat.toSSetObjEquiv_naturality_apply]
    apply congrArg (X.toSSetObjEquiv (op ⦋edgSiz r m.unop.len⦌) x.1)
    change stdSimplex.map (edgewiseMap r f.unop).toOrderHom _ = _
    rw [edgWnat, edgTnat]

private theorem edgPzer {X : TopCat.{u}} (r : ℕ) :
    SSet.ι₀ ≫ edgPri (X := X) r = edgCom r (TopCat.toSSet.obj X) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply (X.toSSetObjEquiv m).injective
  apply ContinuousMap.ext
  intro v
  change X.toSSetObjEquiv m ((X.toSSetObjEquiv m).symm _) v =
    X.toSSetObjEquiv (op m.unop) ((TopCat.toSSet.obj X).map ((edgFir r).app m.unop).op x) v
  rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply]
  apply congrArg (X.toSSetObjEquiv (op ⦋edgSiz r m.unop.len⦌) x)
  change edgWei r m.unop.len (edgInt r
    (edgTim (m.unop.const ⦋1⦌ 0) v)) v =
      stdSimplex.map ((edgFir r).app m.unop).toOrderHom v
  rw [edgTcon, stdSimplexHomeomorphUnitInterval_zero,
    edgIzer, edgWfir]

private theorem edgPone {X : TopCat.{u}} (r : ℕ) :
    SSet.ι₁ ≫ edgPri (X := X) r = edgAve r := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply (X.toSSetObjEquiv m).injective
  apply ContinuousMap.ext
  intro v
  change X.toSSetObjEquiv m ((X.toSSetObjEquiv m).symm _) v =
    X.toSSetObjEquiv m ((X.toSSetObjEquiv m).symm _) v
  simp only [Equiv.apply_symm_apply]
  change X.toSSetObjEquiv _ x (edgWei r m.unop.len
    (edgInt r (edgTim (m.unop.const ⦋1⦌ 1) v)) v) =
      X.toSSetObjEquiv _ x (edgWei r m.unop.len (edgUni r) v)
  rw [edgTcon, stdSimplexHomeomorphUnitInterval_one, edgIone]

private theorem edgPpsma {X : TopCat.{u}} (r : ℕ)
    {U V : Set X} (m : SimplexCategoryᵒᵖ)
    (x : (edgewise r (TopCat.toSSet.obj X) ⊗ Δ[1]).obj m)
    (hx : x.1 ∈ (smaSin U V).obj (op ⦋edgSiz r m.unop.len⦌)) :
    (edgPri r).app m x ∈ (smaSin U V).obj m := by
  change x.1 ∈ (sinOSub U).obj _ ∪ (sinOSub V).obj _ at hx
  change _ ∈ (sinOSub U).obj _ ∪ (sinOSub V).obj _
  have h {W : Set X}
      (hw : x.1 ∈ (sinOSub W).obj (op ⦋edgSiz r m.unop.len⦌)) :
      (edgPri r).app m x ∈ (sinOSub W).obj m := by
    rw [sinOSmem] at hw ⊢
    intro v
    change X.toSSetObjEquiv m ((X.toSSetObjEquiv m).symm _) v ∈ W
    rw [Equiv.apply_symm_apply]
    exact hw (edgPSim r (SSet.stdSimplex.objEquiv x.2) v)
  exact hx.elim (fun hu => Or.inl (h hu)) (fun hv => Or.inr (h hv))

private theorem edgAsogen1 {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {ι : Type*} [Finite ι] (n : ι → ℕ) (s : ∀ i, (TopCat.toSSet.obj X) _⦋n i⦌) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (m : SimplexCategoryᵒᵖ)
      (x : (edgewise r (TopCat.toSSet.obj X)).obj m),
      x ∈ (⨆ i, SSet.Subcomplex.ofSimplex (s i)).obj (op ⦋edgSiz r m.unop.len⦌) →
        (edgAve r).app m x ∈ (smaSin U V).obj m := by
  obtain ⟨R, hR⟩ := edgAsogen hU hV hUV n s
  refine ⟨R, ?_⟩
  intro r hr m x hx
  rw [CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨a, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff (s i) x).mp hi
  exact hR r hr m.unop i a

private def edgTMap {r n : ℕ} {m : SimplexCategory}
    (k : ℕ) (f : ⦋edgSiz r m.len⦌ ⟶ ⦋n⦌) (t : m ⟶ ⦋1⦌) :
    ⦋edgSiz r m.len⦌ ⟶ ⦋n⦌ := by
  let B (ij : Fin (r + 1) × Fin (m.len + 1)) : Prop :=
    k < ij.1.val ∨ ij.1.val = k ∧ t.toOrderHom ij.2 = 1
  exact SimplexCategory.Hom.mk
    { toFun := fun a =>
        if B ((edgInd r m.len).symm a) then Fin.last n else f.toOrderHom a
      monotone' := by
        intro a b hab
        obtain ⟨⟨i,j⟩, rfl⟩ := (edgInd r m.len).surjective a
        obtain ⟨⟨l,p⟩, rfl⟩ := (edgInd r m.len).surjective b
        simp only [Equiv.symm_apply_apply]
        by_cases hb : B (l,p)
        · rw [if_pos hb]
          exact Fin.le_last _
        rw [if_neg hb, if_neg]
        · exact f.toOrderHom.monotone hab
        · intro ha
          apply hb
          rcases (edgIl _ _ _ _ _ _).mp hab with h | ⟨rfl, hj⟩
          · rcases ha with h₁ | ⟨h₁, _⟩
            · exact Or.inl (h₁.trans h)
            · exact Or.inl (h₁ ▸ h)
          · rcases ha with h₁ | ⟨h₁, h₂⟩
            · exact Or.inl h₁
            · refine Or.inr ⟨h₁, ?_⟩
              exact le_antisymm (Fin.le_last _) (h₂ ▸ t.toOrderHom.monotone hj) }

@[simp] private theorem edgewiseTailMap_apply {r n : ℕ} {m : SimplexCategory}
    (k : ℕ) (f : ⦋edgSiz r m.len⦌ ⟶ ⦋n⦌) (t : m ⟶ ⦋1⦌)
    (i : Fin (r + 1)) (j : Fin (m.len + 1)) :
    (edgTMap (r := r) k f t).toOrderHom (edgInd r m.len (i,j)) =
      if k < i.val ∨ i.val = k ∧ t.toOrderHom j = 1 then Fin.last n
      else f.toOrderHom (edgInd r m.len (i,j)) := by
  unfold edgTMap
  change (if _ then _ else _) = _
  rw [Equiv.symm_apply_apply]

private def edgMSSet {A B : SSet.{u}} (r : ℕ) (f : A ⟶ B) :
    edgewise r A ⟶ edgewise r B where
  app n := f.app (op ⦋edgSiz r n.unop.len⦌)
  naturality _ _ g := f.naturality ((edgewiseMap r g.unop).op)

private noncomputable def edgSPri {X : TopCat.{u}} {U V : Set X} (r : ℕ) :
    edgewise r (smaSin U V : SSet.{u}) ⊗ Δ[1] ⟶ (smaSin U V : SSet.{u}) :=
  (smaSin U V).lift
    ((edgMSSet r (smaSin U V).ι ▷ Δ[1]) ≫ edgPri r) (by
      intro m y hy
      obtain ⟨x, rfl⟩ := hy
      exact edgPpsma r m ⟨x.1.val, x.2⟩ x.1.property)

private theorem edgAfgen {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {ι : Type*} [Finite ι] (n : ι → ℕ) (s : ∀ i, (TopCat.toSSet.obj X) _⦋n i⦌) :
    let K := ⨆ i, SSet.Subcomplex.ofSimplex (s i)
    ∃ R : ℕ, ∀ r ≥ R, ∃ a : edgewise r (K : SSet.{u}) ⟶ (smaSin U V : SSet.{u}),
      a ≫ (smaSin U V).ι = edgMSSet r K.ι ≫ edgAve r := by
  dsimp only
  obtain ⟨R, hR⟩ := edgAsogen1 hU hV hUV n s
  let K := ⨆ i, SSet.Subcomplex.ofSimplex (s i)
  refine ⟨R, fun r hr => ⟨(smaSin U V).lift
    (edgMSSet r K.ι ≫ edgAve r) ?_, rfl⟩⟩
  intro m y hy
  obtain ⟨x, rfl⟩ := hy
  exact hR r hr m x.val x.property

open scoped BigOperators

private noncomputable def simPre {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ j, if j.val < k then w j else 0

private theorem simPzer {m : ℕ} (w : Fin m → ℝ) :
    simPre w 0 = 0 := by simp [simPre]

private theorem simPtot {m : ℕ} (w : Fin m → ℝ) :
    simPre w m = ∑ j, w j := by simp [simPre]

private theorem simPsuc {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    simPre w (j.val + 1) = simPre w j.val + w j := by
  classical
  unfold simPre
  have h (i : Fin m) :
      (if i.val < j.val + 1 then w i else 0) =
        (if i.val < j.val then w i else 0) + (if i = j then w i else 0) := by
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
      simp [hij, Nat.lt_succ_of_lt hij, hne]
    · have : i = j := Fin.ext hij
      subst i
      simp
    · have hne : i ≠ j := fun h => hij.ne (congrArg Fin.val h.symm)
      simp [not_lt_of_ge hij.le, Nat.not_lt.mpr hij, hne]
  simp_rw [h, Finset.sum_add_distrib]
  simp

private theorem simPmon {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) :
    Monotone (simPre w) := by
  intro i j hij
  unfold simPre
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hi hj
  · exact le_rfl
  · exact False.elim (hj (hi.trans_le hij))
  · exact hw k
  · exact le_rfl

private theorem simPinj {m : ℕ} {w z : Fin m → ℝ}
    (h : ∀ j : Fin m, simPre w (j.val + 1) = simPre z (j.val + 1)) :
    w = z := by
  funext j
  have hj : simPre w j.val = simPre z j.val := by
    cases he : j.val with
    | zero => simp [simPzer]
    | succ k =>
      have hk : k < m := by omega
      simpa using h ⟨k, hk⟩
  have hj' := h j
  rw [simPsuc, simPsuc, hj] at hj'
  exact add_left_cancel hj'

private theorem simPmap {m n : ℕ} (f : Fin m → Fin n)
    (w : stdSimplex ℝ (Fin m)) (k : ℕ) :
    simPre (stdSimplex.map f w) k = ∑ j, if (f j).val < k then w j else 0 := by
  classical
  unfold simPre
  simp only [simMcoo, Finset.sum_filter]
  have hh (i : Fin n) : (if i.val < k then ∑ j, if f j = i then w j else 0 else 0) =
      ∑ j, if i.val < k then (if f j = i then w j else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h (i : Fin n) : (if i.val < k then (if f j = i then w j else 0) else 0) =
      if i = f j then (if (f j).val < k then w j else 0) else 0 := by
    by_cases hi : i = f j
    · subst i
      simp
    · simp [hi, Ne.symm hi]
  simp_rw [h]
  simp

private noncomputable def parSim {m : ℕ} (c : Fin (m + 2) → ℝ)
    (hc : Monotone c) (h₀ : c 0 = 0) (h₁ : c (Fin.last (m + 1)) = 1) :
    stdSimplex ℝ (Fin (m + 1)) := by
  let w := fun j : Fin (m + 1) => c j.succ - c j.castSucc
  have hw (i : Fin (m + 2)) : simPre w i.val = c i := by
    induction i using Fin.induction with
    | zero => rw [Fin.val_zero, simPzer, h₀]
    | succ j hj =>
      rw [Fin.val_succ, simPsuc]
      change simPre w j.castSucc.val + (c j.succ - c j.castSucc) = c j.succ
      rw [hj]
      ring
  refine ⟨w, fun j => sub_nonneg.mpr (hc (show j.val ≤ j.val + 1 by omega)), ?_⟩
  have ht := hw (Fin.last (m + 1))
  rwa [Fin.val_last, simPtot, h₁] at ht

private theorem parSpre {m : ℕ} (c : Fin (m + 2) → ℝ)
    (hc : Monotone c) (h₀ : c 0 = 0) (h₁ : c (Fin.last (m + 1)) = 1)
    (i : Fin (m + 2)) : simPre (parSim c hc h₀ h₁) i.val = c i := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero, simPzer, h₀]
  | succ j hj =>
    rw [Fin.val_succ, simPsuc]
    change simPre (parSim c hc h₀ h₁) j.castSucc.val +
      (c j.succ - c j.castSucc) = c j.succ
    rw [hj]
    ring

private theorem parmliff {m : ℕ} {c : Fin (m + 2) → ℝ}
    (hc : StrictMono c) (j : Fin (m + 1)) (i : Fin (m + 2)) :
    (c j.castSucc + c j.succ) / 2 < c i ↔ j.val < i.val := by
  have hlt := hc (show j.castSucc < j.succ by change j.val < j.val + 1; omega)
  constructor
  · intro hi
    by_contra! hj
    have hle := hc.monotone (show i ≤ j.castSucc from hj)
    linarith
  · intro hi
    have hle := hc.monotone (show j.succ ≤ i by change j.val + 1 ≤ i.val; omega)
    linarith

private noncomputable def leastAbove {n : ℕ} (c : Fin n → ℝ) (t : ℝ)
    (ht : ∃ k, t < c k) : Fin n :=
  (Finset.univ.filter (fun k => t < c k)).min' (by obtain ⟨k, hk⟩ := ht; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)

private theorem leaAl {n : ℕ} {c : Fin n → ℝ} (hc : Monotone c)
    {t : ℝ} (ht : ∃ k, t < c k) (k : Fin n) :
    leastAbove c t ht ≤ k ↔ t < c k := by
  have hmem := Finset.min'_mem (Finset.univ.filter (fun k => t < c k)) (by obtain ⟨k, hk⟩ := ht; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
  change leastAbove c t ht ∈ _ at hmem
  refine ⟨fun h => (Finset.mem_filter.mp hmem).2.trans_le (hc h), fun h => ?_⟩
  exact Finset.min'_le (Finset.univ.filter (fun l : Fin n => t < c l)) k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem leaAmon {n : ℕ} {c : Fin n → ℝ} (hc : Monotone c)
    {s t : ℝ} (hs : ∃ k, s < c k) (ht : ∃ k, t < c k) (hst : s ≤ t) :
    leastAbove c s hs ≤ leastAbove c t ht :=
  (leaAl hc hs _).2 (hst.trans_lt ((leaAl hc ht _).1 le_rfl))

private noncomputable def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem uniCspe {t v : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    t < unitClamp v ↔ t < v := by
  simp [unitClamp, not_lt_of_ge h₀.le, h₁]

private theorem sumuCla {R : ℕ} {v : ℝ} (h₀ : 0 ≤ v) (hR : v ≤ R) :
    ∑ b : Fin R, unitClamp (v - b.val) = v := by
  induction R with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm h₀ (by simpa using hR)
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hv : v ≤ (r : ℝ)
    · rw [show (∑ b : Fin r, unitClamp (v - b.castSucc.val)) =
          ∑ b : Fin r, unitClamp (v - b.val) from rfl, ih hv]
      have hlast : v - (Fin.last r).val ≤ 0 := by simpa using sub_nonpos.mpr hv
      unfold unitClamp
      rw [min_eq_right (hlast.trans zero_le_one), max_eq_left hlast, add_zero]
    · have hl : (r : ℝ) ≤ v := le_of_not_ge hv
      have hsum : (∑ b : Fin r, unitClamp (v - b.castSucc.val)) = r := by
        calc
          _ = ∑ _ : Fin r, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro b _
            have hb : (b.val : ℝ) + 1 ≤ r := by exact_mod_cast b.isLt
            have hsub : 1 ≤ v - b.castSucc.val := by change 1 ≤ v - b.val; linarith
            unfold unitClamp
            rw [min_eq_left hsub, max_eq_right zero_le_one]
          _ = _ := by simp
      rw [hsum]
      have he : v - (Fin.last r).val ≤ 1 := by
        simpa using (show v - (r : ℝ) ≤ 1 by push_cast at hR; linarith)
      have he₀ : 0 ≤ v - (Fin.last r).val := by simpa using sub_nonneg.mpr hl
      unfold unitClamp
      rw [min_eq_right he, max_eq_right he₀, Fin.val_last]
      ring

private theorem parocut (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s) :
    ∃ (m : ℕ) (c : Fin (m + 2) → ℝ), StrictMono c ∧
      c 0 = 0 ∧ c (Fin.last (m + 1)) = 1 ∧ Set.range c = (s : Set ℝ) ∧ s.card = m + 2 := by
  classical
  have hcard : 2 ≤ s.card := by
    have h : ({0, 1} : Finset ℝ) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [h₀, h₁]
    simpa using Finset.card_le_card h
  let m := s.card - 2
  have hm : s.card = m + 2 := by omega
  let e := s.orderIsoOfFin hm
  let c : Fin (m + 2) → ℝ := fun i => (e i).val
  have hc : StrictMono c := e.strictMono
  refine ⟨m, c, hc, ?_, ?_, ?_, hm⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨0, h₀⟩
    exact le_antisymm ((hc.monotone (Fin.zero_le i)).trans (by simp [c, hi]))
      (hs _ (e 0).property).1
  · obtain ⟨i, hi⟩ := e.surjective ⟨1, h₁⟩
    exact le_antisymm (hs _ (e _).property).2
      ((show 1 ≤ c i by simp [c, hi]).trans (hc.monotone (Fin.le_last i)))
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩

private theorem edgIl1 (r n : ℕ) (i k : Fin (r + 1)) (j l : Fin (n + 1)) :
    edgInd r n (i, j) < edgInd r n (k, l) ↔ i < k ∨ i = k ∧ j < l := by
  rw [lt_iff_not_ge, edgIl]
  by_cases h : i = k
  · subst k
    simp
  · have h' : k ≠ i := Ne.symm h
    simp [h, h', not_lt, le_iff_lt_or_eq]

private theorem edgUsum {r m : ℕ} (x : stdSimplex ℝ (Fin (m + 1)))
    (P : Fin (edgSiz r m + 1) → Prop) [DecidablePred P] :
    ((r : ℝ) + 1) *
      (∑ i, if P i then edgWei r m (edgUni r) x i else 0) =
      ∑ b : Fin (r + 1), ∑ j : Fin (m + 1), if P (edgInd r m (b,j)) then x j else 0 := by
  let R : ℝ := (r : ℝ) + 1
  have hR : R ≠ 0 := by dsimp [R]; positivity
  change R * _ = _
  rw [← Fintype.sum_equiv (edgInd r m)
    (fun ij => (if P (edgInd r m ij) then x ij.2 else 0) / R) _
    (fun ⟨i,k⟩ => by
      change _ = if P (edgInd r m (i,k)) then _ else _
      rw [edgewiseWeights_apply]
      by_cases h : P (edgInd r m (i,k))
      · simp only [h, if_true]
        change x k / R = (1 / R) * x k
        rw [div_eq_mul_inv, one_div, mul_comm]
      · simp [h])]
  rw [← Finset.sum_div, mul_div_cancel₀ _ hR, Fintype.sum_prod_type]

private theorem edgUpre {r m : ℕ} (x : stdSimplex ℝ (Fin (m + 1)))
    (b : Fin (r + 1)) (j : Fin (m + 1)) :
    ((r : ℝ) + 1) * simPre (edgWei r m (edgUni r) x)
      (edgInd r m (b,j)).val = b.val + simPre x j.val := by
  classical
  unfold simPre
  rw [edgUsum]
  simp only [show ∀ i j', (edgInd r m (i,j')).val < (edgInd r m (b,j)).val ↔
    i < b ∨ i = b ∧ j' < j from fun i j' => edgIl1 r m i b j' j]
  have hh' (i : Fin (r + 1)) :
      (∑ k : Fin (m + 1), if i < b ∨ i = b ∧ k < j then x k else 0) =
        (if i < b then 1 else 0) + (if i = b then ∑ k : Fin (m + 1), if k.val < j.val then x k else 0 else 0) := by
    by_cases hi : i < b
    · simp [hi, hi.ne, stdSimplex.sum_eq_one x]
    · by_cases he : i = b
      · subst i
        simp
      · simp [hi, he]
  simp_rw [hh', Finset.sum_add_distrib]
  simp [← Finset.sum_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]

private theorem edgUqua {r m n : ℕ}
    (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌) (x : stdSimplex ℝ (Fin (m + 1)))
    (b : Fin (r + 1)) (j : Fin (m + 1)) (k : Fin (n + 1)) {t : ℝ}
    (hlo : simPre x j.val < t) (hhi : t < simPre x (j.val + 1)) :
    a.toOrderHom (edgInd r m (b,j)) ≤ k ↔
      (b.val : ℝ) + t < ((r : ℝ) + 1) *
        simPre (stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x))
          (k.val + 1) := by
  let z := edgWei r m (edgUni r) x
  let p := edgInd r m (b,j)
  let R : ℝ := (r : ℝ) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change a.toOrderHom p ≤ k ↔ (b.val : ℝ) + t < R * simPre (stdSimplex.map a.toOrderHom z) _
  have hp := edgUpre x b j
  change R * simPre z p.val = _ at hp
  have hps : R * simPre z (p.val + 1) = (b.val : ℝ) + simPre x (j.val + 1) := by
    rw [simPsuc, simPsuc, mul_add, hp]
    change _ + R * edgWei r m (edgUni r) x (edgInd r m (b,j)) = _
    rw [edgewiseWeights_apply]
    change _ + R * ((1 / R) * x j) = _
    rw [← mul_assoc, mul_one_div_cancel (by positivity : R ≠ 0), one_mul, add_assoc]
  constructor
  · intro hk
    have hh : simPre z (p.val + 1) ≤ simPre (stdSimplex.map a.toOrderHom z) (k.val + 1) := by
      rw [simPmap]
      unfold simPre
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < p.val + 1
      · have hle : i ≤ p := by omega
        have hs := (a.toOrderHom.monotone hle).trans hk
        have hs' : (a.toOrderHom i).val < k.val + 1 := by omega
        simp [hi, hs']
      · simp [hi, apply_ite, stdSimplex.zero_le]
    exact (add_lt_add_right hhi _).trans_le (hps ▸ mul_le_mul_of_nonneg_left hh hR)
  · intro hk
    by_contra! hn
    have hh : simPre (stdSimplex.map a.toOrderHom z) (k.val + 1) ≤ simPre z p.val := by
      rw [simPmap]
      unfold simPre
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (a.toOrderHom i).val < k.val + 1
      · have hle : a.toOrderHom i ≤ k := by omega
        have hs : i < p := by
          by_contra! hh'
          exact (not_le_of_gt (hn.trans_le (a.toOrderHom.monotone hh'))) hle
        simp [hi, Fin.lt_def.mp hs]
      · simp [hi, apply_ite, stdSimplex.zero_le]
    have hh' := mul_le_mul_of_nonneg_left hh hR
    rw [hp] at hh'
    linarith

private noncomputable def parMid {m : ℕ} (c : Fin (m + 2) → ℝ)
    (j : Fin (m + 1)) : ℝ := (c j.castSucc + c j.succ) / 2

private theorem parMmem {m : ℕ} {c : Fin (m + 2) → ℝ} (hc : StrictMono c)
    (h₀ : c 0 = 0) (h₁ : c (Fin.last (m + 1)) = 1) (j : Fin (m + 1)) :
    0 < parMid c j ∧ parMid c j < 1 := by
  have hle := hc.monotone (Fin.zero_le j.castSucc)
  rw [h₀] at hle
  have hle' := hc.monotone (Fin.le_last j.succ)
  rw [h₁] at hle'
  have hlt := hc (show j.castSucc < j.succ by change j.val < j.val + 1; omega)
  unfold parMid
  constructor <;> linarith

private theorem parMmon {m : ℕ} {c : Fin (m + 2) → ℝ} (hc : Monotone c) :
    Monotone (parMid c) := by
  intro i j hij
  have hi := hc (show i.castSucc ≤ j.castSucc from hij)
  have hj := hc (show i.succ ≤ j.succ by change i.val + 1 ≤ j.val + 1; omega)
  unfold parMid
  linarith

private theorem parsbel {m : ℕ} {c : Fin (m + 2) → ℝ} (hc : StrictMono c)
    (h₀ : c 0 = 0) (h₁ : c (Fin.last (m + 1)) = 1) {p : ℝ}
    (hp : p ∈ Set.range c) :
    (∑ j, if parMid c j < p then parSim c hc.monotone h₀ h₁ j else 0) = p := by
  obtain ⟨i, rfl⟩ := hp
  simp_rw [parMid, parmliff hc]
  exact parSpre c hc.monotone h₀ h₁ i

private theorem edgUsur (r n : ℕ)
    (y : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (_ : m ≤ (r + 1) * (n + 1)) (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌)
      (x : stdSimplex ℝ (Fin (m + 1))),
      stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x) = y := by
  classical
  let R : ℝ := (r : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let d := fun k : Fin (n + 1) => R * simPre y (k.val + 1)
  have hd : Monotone d := fun i j hij => mul_le_mul_of_nonneg_left
    (simPmon (stdSimplex.zero_le y) (by omega : i.val + 1 ≤ j.val + 1)) hR.le
  have hdlast : d (Fin.last n) = R := by
    simp [d, simPtot, stdSimplex.sum_eq_one]
  let cuts := Finset.univ.image (fun ij : Fin (r + 1) × Fin (n + 1) =>
    unitClamp (d ij.2 - ij.1.val))
  let S : Finset ℝ := insert 0 (insert 1 cuts)
  have hS (x : ℝ) (hx : x ∈ S) : x ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [S, Finset.mem_insert, cuts, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨⟨i,j⟩, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨m, c, hc, h₀, h₁, hcuts, hcard⟩ :=
    parocut S hS (by simp [S]) (by simp [S])
  have hm : m ≤ (r + 1) * (n + 1) := by
    have hsize : S.card ≤ cuts.card + 2 := by
      dsimp [S]
      have ha := Finset.card_insert_le 0 (insert 1 cuts)
      have hb := Finset.card_insert_le 1 cuts
      omega
    have hcsize : cuts.card ≤ (r + 1) * (n + 1) := by
      simpa [cuts, Fintype.card_prod] using
        (Finset.card_image_le (s := Finset.univ)
          (f := fun ij : Fin (r + 1) × Fin (n + 1) => unitClamp (d ij.2 - ij.1.val)))
    omega
  let x := parSim c hc.monotone h₀ h₁
  let T := fun b : Fin (r + 1) => fun j : Fin (m + 1) => (b.val : ℝ) + parMid c j
  have ht (b : Fin (r + 1)) (j : Fin (m + 1)) : ∃ k, T b j < d k := by
    refine ⟨Fin.last n, ?_⟩
    rw [hdlast]
    have hb : (b.val : ℝ) ≤ r := by exact_mod_cast (show b.val ≤ r by omega)
    have hj := (parMmem hc h₀ h₁ j).2
    change (b.val : ℝ) + parMid c j < (r : ℝ) + 1
    linarith
  let a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
    { toFun := fun i => leastAbove d (T ((edgInd r m).symm i).1
        ((edgInd r m).symm i).2) (ht _ _)
      monotone' := by
        intro i k hik
        obtain ⟨⟨b,j⟩, rfl⟩ := (edgInd r m).surjective i
        obtain ⟨⟨b',j'⟩, rfl⟩ := (edgInd r m).surjective k
        simp only [Equiv.symm_apply_apply]
        apply leaAmon hd
        rw [edgIl] at hik
        rcases hik with hb | ⟨rfl, hj⟩
        · have hb' : (b.val : ℝ) + 1 ≤ b'.val := by exact_mod_cast hb
          have hj := (parMmem hc h₀ h₁ j).2
          have hj' := (parMmem hc h₀ h₁ j').1
          change (b.val : ℝ) + parMid c j ≤ (b'.val : ℝ) + parMid c j'
          linarith
        · exact add_le_add_right (parMmon hc.monotone hj) _ }
  refine ⟨m, hm, a, x, Subtype.ext (simPinj (fun k => ?_))⟩
  change simPre (stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x))
    (k.val + 1) = simPre y (k.val + 1)
  apply (mul_right_inj' hR.ne').mp
  rw [simPmap, edgUsum]
  change (∑ b : Fin (r + 1), ∑ j : Fin (m + 1),
    if (a.toOrderHom (edgInd r m (b,j))).val < k.val + 1 then x j else 0) = d k
  have hq (b : Fin (r + 1)) (j : Fin (m + 1)) :
      (a.toOrderHom (edgInd r m (b,j))).val < k.val + 1 ↔
        parMid c j < unitClamp (d k - b.val) := by
    rw [Nat.lt_succ_iff]
    change leastAbove d _ (ht ((edgInd r m).symm (edgInd r m (b,j))).1
      ((edgInd r m).symm (edgInd r m (b,j))).2) ≤ k ↔ _
    simp only [Equiv.symm_apply_apply]
    rw [leaAl hd, uniCspe (parMmem hc h₀ h₁ j).1
      (parMmem hc h₀ h₁ j).2]
    change (b.val : ℝ) + parMid c j < d k ↔ _
    constructor <;> intro h <;> linarith
  simp_rw [hq]
  have hcut (b : Fin (r + 1)) : unitClamp (d k - b.val) ∈ Set.range c := by
    rw [hcuts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(b,k), Finset.mem_univ _, rfl⟩))
  simp_rw [show ∀ b : Fin (r + 1), (∑ j, if parMid c j < unitClamp (d k - b.val)
    then x j else 0) = unitClamp (d k - b.val) from fun b =>
      parsbel hc h₀ h₁ (hcut b)]
  apply sumuCla
  · exact mul_nonneg hR.le (Finset.sum_nonneg (fun j _ => by
      split_ifs <;> simp [stdSimplex.zero_le]))
  · rw [Nat.cast_succ]
    change d k ≤ R
    rw [← hdlast]
    exact hd (Fin.le_last _)

private theorem parMncut {m : ℕ} {c : Fin (m + 2) → ℝ} (hc : StrictMono c)
    (j : Fin (m + 1)) (i : Fin (m + 2)) : parMid c j ≠ c i := by
  by_cases h : j.val < i.val
  · exact ((parmliff hc j i).2 h).ne
  · have hle := hc.monotone (show i ≤ j.castSucc from le_of_not_gt h)
    have hlt := hc (show j.castSucc < j.succ by change j.val < j.val + 1; omega)
    unfold parMid
    linarith

private theorem simPmuni {m : ℕ} (x : stdSimplex ℝ (Fin m))
    {i : ℕ} (hi : i ≤ m) : simPre x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := simPmon (stdSimplex.zero_le x)
  refine ⟨?_, ?_⟩
  · simpa only [simPzer] using hm (Nat.zero_le i)
  · simpa only [simPtot, stdSimplex.sum_eq_one] using hm hi

private theorem parref {m n : ℕ} {c : Fin (m + 2) → ℝ} (hc : StrictMono c)
    (h₀ : c 0 = 0) (h₁ : c (Fin.last (m + 1)) = 1)
    (x : stdSimplex ℝ (Fin (n + 1)))
    (hcuts : ∀ k : Fin (n + 1), simPre x (k.val + 1) ∈ Set.range c) :
    ∃ f : ⦋m⦌ ⟶ ⦋n⦌, stdSimplex.map f.toOrderHom (parSim c hc.monotone h₀ h₁) = x ∧
      ∀ j : Fin (m + 1), simPre x (f.toOrderHom j).val < parMid c j ∧
        parMid c j < simPre x ((f.toOrderHom j).val + 1) := by
  let d := fun k : Fin (n + 1) => simPre x (k.val + 1)
  have hd : Monotone d := fun i j hij => simPmon (stdSimplex.zero_le x) (by omega)
  have ht (j : Fin (m + 1)) : ∃ k, parMid c j < d k := by
    refine ⟨Fin.last n, ?_⟩
    simpa [d, simPtot, stdSimplex.sum_eq_one] using (parMmem hc h₀ h₁ j).2
  let f : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
    { toFun := fun j => leastAbove d (parMid c j) (ht j)
      monotone' := fun i j h => leaAmon hd (ht i) (ht j)
        (parMmon hc.monotone h) }
  have hf (j : Fin (m + 1)) (k : Fin (n + 1)) :
      f.toOrderHom j ≤ k ↔ parMid c j < d k :=
    leaAl hd (ht j) k
  refine ⟨f, Subtype.ext (simPinj (fun k => ?_)), fun j => ?_⟩
  · change simPre (stdSimplex.map f.toOrderHom (parSim c hc.monotone h₀ h₁))
      (k.val + 1) = simPre x (k.val + 1)
    rw [simPmap]
    simp_rw [show ∀ j : Fin (m + 1), (f.toOrderHom j).val < k.val + 1 ↔
      parMid c j < d k from fun j => by
        rw [Nat.lt_succ_iff]
        exact hf j k]
    exact parsbel hc h₀ h₁ (hcuts k)
  · refine ⟨?_, (hf j _).mp le_rfl⟩
    by_cases h : (f.toOrderHom j).val = 0
    · rw [h, simPzer]
      exact (parMmem hc h₀ h₁ j).1
    · let k : Fin (n + 1) := ⟨(f.toOrderHom j).val - 1, by
        have ht : (f.toOrderHom j).val < n + 1 := (f.toOrderHom j).isLt
        omega⟩
      have hk : k.val + 1 = (f.toOrderHom j).val := by dsimp [k]; omega
      change simPre x (f.toOrderHom j).val < _
      rw [← hk]
      change d k < parMid c j
      have hle : d k ≤ parMid c j := le_of_not_gt (fun hj => by
        have hfk := (hf j k).mpr hj
        change (f.toOrderHom j).val ≤ k.val at hfk
        omega)
      obtain ⟨i, hi⟩ := hcuts k
      exact hle.lt_of_ne (fun hEq => parMncut hc j i (hEq.symm.trans hi.symm))

private theorem edgUcref {r m n l : ℕ}
    (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌) (b : ⦋edgSiz r l⦌ ⟶ ⦋n⦌)
    (x : stdSimplex ℝ (Fin (m + 1))) (y : stdSimplex ℝ (Fin (l + 1)))
    (h : stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) x) =
      stdSimplex.map b.toOrderHom (edgWei r l (edgUni r) y)) :
    ∃ (p : ℕ) (f : ⦋p⦌ ⟶ ⦋m⦌) (g : ⦋p⦌ ⟶ ⦋l⦌)
      (z : stdSimplex ℝ (Fin (p + 1))),
      stdSimplex.map f.toOrderHom z = x ∧ stdSimplex.map g.toOrderHom z = y ∧
        edgewiseMap r f ≫ a = edgewiseMap r g ≫ b := by
  classical
  let X := Finset.univ.image (fun i : Fin (m + 1) => simPre x (i.val + 1))
  let Y := Finset.univ.image (fun i : Fin (l + 1) => simPre y (i.val + 1))
  let S : Finset ℝ := insert 0 (insert 1 (X ∪ Y))
  have hS (t : ℝ) (ht : t ∈ S) : t ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [S, X, Y, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at ht
    rcases ht with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact simPmuni x (by omega)
    · exact simPmuni y (by omega)
  obtain ⟨p, c, hc, h₀, h₁, hcuts, _⟩ :=
    parocut S hS (by simp [S]) (by simp [S])
  have hX (i : Fin (m + 1)) : simPre x (i.val + 1) ∈ Set.range c := by
    rw [hcuts]
    simp [S, X]
  have hY (i : Fin (l + 1)) : simPre y (i.val + 1) ∈ Set.range c := by
    rw [hcuts]
    simp [S, Y]
  obtain ⟨f, hf, hft⟩ := parref hc h₀ h₁ x hX
  obtain ⟨g, hg, hgt⟩ := parref hc h₀ h₁ y hY
  refine ⟨p, f, g, parSim c hc.monotone h₀ h₁, hf, hg, ?_⟩
  ext i : 3
  obtain ⟨⟨v,j⟩, rfl⟩ := (edgInd r p).surjective i
  change a.toOrderHom ((edgewiseMap r f).toOrderHom _) =
    b.toOrderHom ((edgewiseMap r g).toOrderHom _)
  rw [edgewiseMap_apply, edgewiseMap_apply]
  have H (k : Fin (n + 1)) :
      a.toOrderHom (edgInd r m (v, f.toOrderHom j)) ≤ k ↔
        b.toOrderHom (edgInd r l (v, g.toOrderHom j)) ≤ k := by
    rw [edgUqua a x v (f.toOrderHom j) k (hft j).1 (hft j).2,
      edgUqua b y v (g.toOrderHom j) k (hgt j).1 (hgt j).2, h]
  exact le_antisymm ((H _).2 le_rfl) ((H _).1 le_rfl)

open CategoryTheory.Limits

private noncomputable def reaSim {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) : C(stdSimplex ℝ (Fin (m.len + 1)), |X|) :=
  (SSet.toTop.obj X).toSSetObjEquiv (op m) ((sSetTopAdj.unit.app X).app (op m) x)

private theorem reaSapp {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    reaSim x t =
      SSet.toTop.map (SSet.yonedaEquiv.symm x) (m.toTopHomeo.symm t) := by
  let F : SimplexCategory.toTop.obj m ⟶ SSet.toTop.obj X :=
    ((sSetTopAdj.unit.app X).app (op m) x).down
  change F (ULift.up t) = _
  dsimp only [F]
  rw [sSetTopAdj_unit_app_app_down]
  rfl

private theorem reaSnat {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (x : X.obj (op n)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    reaSim (X.map f.op x) t =
      reaSim x (stdSimplex.map f.toOrderHom t) := by
  unfold reaSim
  have hh := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) x
  change (sSetTopAdj.unit.app X).app (op m) (X.map f.op x) =
    (TopCat.toSSet.obj (SSet.toTop.obj X)).map f.op
      ((sSetTopAdj.unit.app X).app (op n) x) at hh
  rw [hh, TopCat.toSSetObjEquiv_naturality_apply]
  rfl

private theorem reaSmap {X Y : SSet.{u}} (f : X ⟶ Y)
    {m : SimplexCategory} (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    reaSim (f.app (op m) x) t = SSet.toTop.map f (reaSim x t) := by
  rw [reaSapp, reaSapp, ← SSet.yonedaEquiv_symm_comp,
    Functor.map_comp]
  rfl

private instance simICat (X : SSet.{u}) :
    Category.{0} (CostructuredArrow SSet.stdSimplex.{u} X) :=
  CategoryTheory.instCategoryCostructuredArrow (S := SSet.stdSimplex.{u}) (T := X)

private def simCoc (X : SSet.{u}) :
    Cocone (CostructuredArrow.proj SSet.stdSimplex.{u} X ⋙ SSet.stdSimplex.{u}) :=
  (Functor.LeftExtension.mk (𝟭 SSet.{u}) SSet.stdSimplex.{u}.rightUnitor.inv).coconeAt X

private noncomputable def simDen (X : SSet.{u}) : IsColimit (simCoc X) :=
  CategoryTheory.denseAtUliftYoneda X

private theorem reaSsur {X : SSet.{u}} (z : |X|) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))), reaSim x t = z := by
  have hc := isColimitOfPreserves (SSet.toTop ⋙ forget TopCat) (simDen X)
  obtain ⟨a, t, h⟩ := Types.jointly_surjective_of_isColimit hc z
  change SSet.toTop.map a.hom t = z at h
  have finish (m : SimplexCategory) :
      ∀ (p : SSet.stdSimplex.obj m ⟶ X) (t : SSet.toTop.obj (SSet.stdSimplex.obj m)),
        SSet.toTop.map p t = z →
          ∃ (n : ℕ) (x : X _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))),
            reaSim x t = z := by
    induction m using SimplexCategory.rec with
    | _ n =>
      intro p t hp
      refine ⟨n, SSet.yonedaEquiv p, ⦋n⦌.toTopHomeo t, ?_⟩
      simpa only [reaSapp, Equiv.symm_apply_apply, Homeomorph.symm_apply_apply] using hp
  exact finish a.left a.hom t h

private noncomputable def edgRea (r : ℕ) (X : SSet.{u}) :
    |edgewise r X| ⟶ |X| :=
  (sSetTopAdj.homEquiv _ _).symm
    (edgMSSet r (sSetTopAdj.unit.app X) ≫ edgAve r)

private theorem edgRapp (r : ℕ) {X : SSet.{u}} {m : SimplexCategory}
    (x : (edgewise r X).obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    edgRea r X (reaSim x t) =
      reaSim (m := ⦋edgSiz r m.len⦌) x
        (edgWei r m.len (edgUni r) t) := by
  let f := edgRea r X
  have hf := (sSetTopAdj.homEquiv (edgewise r X) (SSet.toTop.obj X)).apply_symm_apply
    (edgMSSet r (sSetTopAdj.unit.app X) ≫ edgAve r)
  rw [Adjunction.homEquiv_unit] at hf
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op m)) x
  have hw := congrArg (fun y => (SSet.toTop.obj X).toSSetObjEquiv (op m) y t) hv
  change _ = (SSet.toTop.obj X).toSSetObjEquiv (op m)
    ((SSet.toTop.obj X).toSSetObjEquiv (op m) |>.symm _) t at hw
  rw [Equiv.apply_symm_apply] at hw
  exact hw

private theorem edgRrapp (r n m : ℕ)
    (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo (edgRea r (Δ[n] : SSet.{u})
      (reaSim (m := ⦋m⦌)
        (SSet.stdSimplex.objEquiv.symm a : (edgewise r (Δ[n] : SSet.{u})) _⦋m⦌) t)) =
      stdSimplex.map a.toOrderHom (edgWei r m (edgUni r) t) := by
  rw [edgRapp, reaSapp]
  have h : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.{u}.symm a) = SSet.stdSimplex.map a := by
    rw [← SSet.yonedaEquiv_map]
    exact Equiv.symm_apply_apply _ _
  rw [h, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
  rfl

private noncomputable def edgRPoi (r n m : ℕ)
    (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    |edgewise r (Δ[n] : SSet.{u})| :=
  reaSim (m := ⦋m⦌)
    (SSet.stdSimplex.objEquiv.symm a : (edgewise r (Δ[n] : SSet.{u})) _⦋m⦌) t

private theorem edgRPsur (r n : ℕ)
    (z : |edgewise r (Δ[n] : SSet.{u})|) :
    ∃ m a t, edgRPoi.{u} r n m a t = z := by
  obtain ⟨m, x, s, hs⟩ := reaSsur z
  exact ⟨m, SSet.stdSimplex.objEquiv x, s, by
    unfold edgRPoi
    rw [Equiv.symm_apply_apply]
    exact hs⟩

private theorem edgRPnat (r n : ℕ) {m p : ℕ}
    (f : ⦋p⦌ ⟶ ⦋m⦌) (a : ⦋edgSiz r m⦌ ⟶ ⦋n⦌)
    (t : stdSimplex ℝ (Fin (p + 1))) :
    edgRPoi.{u} r n p (edgewiseMap r f ≫ a) t =
      edgRPoi.{u} r n m a (stdSimplex.map f.toOrderHom t) :=
  reaSnat (X := edgewise r (Δ[n] : SSet.{u})) f
    (SSet.stdSimplex.objEquiv.symm a) t

set_option maxHeartbeats 1000000 in
private theorem edgRrinj (r n : ℕ) :
    Function.Injective (edgRea r (Δ[n] : SSet.{u})) := by
  intro z w h
  obtain ⟨m, a, s, hs⟩ := edgRPsur r n z
  obtain ⟨l, b, t, ht⟩ := edgRPsur r n w
  subst z
  subst w
  change edgRea r (Δ[n] : SSet.{u}) (edgRPoi.{u} r n m a s) =
    edgRea r (Δ[n] : SSet.{u}) (edgRPoi.{u} r n l b t) at h
  have h₁ := edgRrapp.{u} r n m a s
  have h₂ := edgRrapp.{u} r n l b t
  change SimplexCategory.toTopHomeo.{u} ⦋n⦌
      (edgRea r (Δ[n] : SSet.{u}) (edgRPoi.{u} r n m a s)) = _ at h₁
  change SimplexCategory.toTopHomeo.{u} ⦋n⦌
      (edgRea r (Δ[n] : SSet.{u}) (edgRPoi.{u} r n l b t)) = _ at h₂
  have h' := h₁.symm.trans ((congrArg (SimplexCategory.toTopHomeo.{u} ⦋n⦌) h).trans h₂)
  obtain ⟨p, f, g, v, hf, hg, hab⟩ := edgUcref a b s t h'
  have e₁ := edgRPnat.{u} r n f a v
  have e₂ := edgRPnat.{u} r n g b v
  rw [hf, hab] at e₁
  rw [hg] at e₂
  exact e₁.symm.trans e₂

set_option maxHeartbeats 1000000 in
private theorem edgRriIso (r n : ℕ) :
    IsIso (edgRea r (Δ[n] : SSet.{u})) := by
  let X := edgewise r (Δ[n] : SSet.{u})
  let F := edgRea r (Δ[n] : SSet.{u})
  have hinj := edgRrinj.{u} r n
  let ι := Σ m : Fin ((r + 1) * (n + 1) + 1), ⦋edgSiz r m.val⦌ ⟶ ⦋n⦌
  let K : ι → Set (SSet.toTop.obj X) := fun i =>
    Set.range (reaSim (m := ⦋i.1.val⦌) (SSet.stdSimplex.objEquiv.symm i.2 :
      X.obj (op ⦋i.1.val⦌)))
  have hcover (z : |(Δ[n] : SSet.{u})|) : ∃ x ∈ ⋃ i, K i, F x = z := by
    obtain ⟨m, hm, a, t, ht⟩ := edgUsur r n (⦋n⦌.toTopHomeo z)
    let x : X.obj (op ⦋m⦌) := SSet.stdSimplex.objEquiv.symm a
    refine ⟨reaSim x t, Set.mem_iUnion.mpr ⟨⟨⟨m, by omega⟩, a⟩, ⟨t, rfl⟩⟩,
      ⦋n⦌.toTopHomeo.injective ?_⟩
    rw [edgRrapp]
    exact ht
  have : CompactSpace (SSet.toTop.obj X) := ⟨by
    have hK : (⋃ i, K i) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨y, hy, he⟩ := hcover (F x)
      exact hinj he ▸ hy
    rw [← hK]
    exact isCompact_iUnion (fun i => isCompact_range (ContinuousMap.continuous _))⟩
  have : T2Space |(Δ[n] : SSet.{u})| := T2Space.of_injective_continuous
    (SimplexCategory.toTopHomeo.{u} ⦋n⦌).injective
    (SimplexCategory.toTopHomeo.{u} ⦋n⦌).continuous
  apply (TopCat.isIso_iff_isHomeomorph _).mpr
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨F.hom.continuous,
    hinj, fun z => by obtain ⟨x, _, hx⟩ := hcover z; exact ⟨x, hx⟩⟩

private abbrev edgFun (r : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u)).obj
    (edgOrd r).op

private noncomputable def edgRNat (r : ℕ) :
    edgFun.{u} r ⋙ SSet.toTop ⟶ SSet.toTop where
  app := edgRea r
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨m, a, t, rfl⟩ := reaSsur z
    change edgRea r Y
      (SSet.toTop.map (edgMSSet r f) (reaSim a t)) =
        SSet.toTop.map f (edgRea r X (reaSim a t))
    rw [← reaSmap, edgRapp, edgRapp,
      ← reaSmap]
    rfl

private theorem edgRiIso (r : ℕ) (X : SSet.{u}) :
    IsIso (edgRea r X) := by
  let K := CostructuredArrow.proj SSet.stdSimplex X ⋙ SSet.stdSimplex
  have : IsIso (Functor.whiskerLeft K (edgRNat r)) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro j
    change IsIso (edgRea r (SSet.stdSimplex.obj j.left))
    cases j.left with
    | mk n => exact edgRriIso.{u} r n
  exact isIso_app_coconePt_of_preservesColimit K (edgRNat r)
    (simCoc X) (simDen X)

private theorem reaAapp {X : SSet.{u}} {Y : TopCat.{u}}
    (f : X ⟶ TopCat.toSSet.obj Y) {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    (sSetTopAdj.homEquiv X Y).symm f (reaSim x t) =
      Y.toSSetObjEquiv (op m) (f.app (op m) x) t := by
  have hf := (sSetTopAdj.homEquiv X Y).apply_symm_apply f
  rw [Adjunction.homEquiv_unit] at hf
  exact congrArg (fun z => Y.toSSetObjEquiv (op m) z t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op m)) x)

private noncomputable def edgISim (r : ℕ) {X : SSet.{u}}
    {m : SimplexCategory} (x : (edgewise r X).obj (op m)) :
    C(stdSimplex ℝ (Fin (m.len + 1)), C(unitInterval, |X|)) :=
  (⟨fun z => reaSim (m := ⦋edgSiz r m.len⦌) x
      (edgWei r m.len (edgInt r z.2) z.1),
    (reaSim (m := ⦋edgSiz r m.len⦌) x).continuous.comp
      ((edgWcon r m.len).comp
        (((edgIcon r).comp continuous_snd).prodMk continuous_fst))⟩ :
    C(stdSimplex ℝ (Fin (m.len + 1)) × unitInterval, |X|)).curry

private noncomputable def edgIAdj (r : ℕ) (X : SSet.{u}) :
    edgewise r X ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, |X|)) where
  app m := ↾fun x => (TopCat.of C(unitInterval, |X|)).toSSetObjEquiv m |>.symm
    (edgISim r (m := m.unop) x)
  naturality m n f := by
    let Y := TopCat.of C(unitInterval, |X|)
    apply ConcreteCategory.hom_ext
    intro x
    apply (Y.toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro v
    apply ContinuousMap.ext
    intro t
    change Y.toSSetObjEquiv n ((Y.toSSetObjEquiv n).symm
      (edgISim r ((edgewise r X).map f x))) v t =
      Y.toSSetObjEquiv n ((TopCat.toSSet.obj Y).map f.unop.op
        ((Y.toSSetObjEquiv m).symm (edgISim r x))) v t
    rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change reaSim (m := ⦋edgSiz r n.unop.len⦌)
        (X.map (edgewiseMap r f.unop).op x)
        (edgWei r n.unop.len (edgInt r t) v) =
      reaSim (m := ⦋edgSiz r m.unop.len⦌) x
        (edgWei r m.unop.len (edgInt r t)
          (stdSimplex.map f.unop.toOrderHom v))
    rw [reaSnat, edgWnat]

private noncomputable def edgInt1 (r : ℕ) (X : SSet.{u}) :
    |edgewise r X| ⟶ TopCat.of C(unitInterval, |X|) :=
  (sSetTopAdj.homEquiv _ _).symm (edgIAdj r X)

private theorem edgIapp (r : ℕ) {X : SSet.{u}} {m : SimplexCategory}
    (x : (edgewise r X).obj (op m)) (v : stdSimplex ℝ (Fin (m.len + 1)))
    (t : unitInterval) :
    edgInt1 r X (reaSim x v) t =
      reaSim (m := ⦋edgSiz r m.len⦌) x
        (edgWei r m.len (edgInt r t) v) := by
  have hh := reaAapp (edgIAdj r X) x v
  change _ = (TopCat.of C(unitInterval, |X|)).toSSetObjEquiv (op m)
    (((TopCat.of C(unitInterval, |X|)).toSSetObjEquiv (op m)).symm _) v at hh
  rw [Equiv.apply_symm_apply] at hh
  exact DFunLike.congr_fun hh t

private noncomputable def edgHom (r : ℕ) (X : SSet.{u}) :
    (SSet.toTop.map (edgCom r X)).hom.Homotopy (edgRea r X).hom where
  toFun z := edgInt1 r X z.2 z.1
  continuous_toFun := ((edgInt1 r X).hom.uncurry.continuous).comp continuous_swap
  map_zero_left z := by
    obtain ⟨m, x, v, rfl⟩ := reaSsur z
    change edgInt1 r X (reaSim x v) 0 =
      SSet.toTop.map (edgCom r X) (reaSim x v)
    rw [edgIapp, edgIzer, edgWfir,
      ← reaSmap]
    exact (reaSnat ((edgFir r).app ⦋m⦌) x v).symm
  map_one_left z := by
    obtain ⟨m, x, v, rfl⟩ := reaSsur z
    change edgInt1 r X (reaSim x v) 1 =
      edgRea r X (reaSim x v)
    rw [edgIapp, edgIone, edgRapp]

private theorem simMpiff {a b : ℕ}  (f : Fin a → Fin b)
    (t : stdSimplex ℝ (Fin a)) (j : Fin b) :
    0 < stdSimplex.map f t j ↔ ∃ i, f i = j ∧ 0 < t i := by
  classical
  rw [simMcoo, Finset.sum_pos_iff_of_nonneg (fun i _ => stdSimplex.zero_le t i)]
  simp

private theorem simMinjoinj {a b : ℕ} 
    (f : Fin a → Fin b) (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := by
  classical
  intro t v h
  apply Subtype.ext
  funext i
  have e := congrArg (fun z : stdSimplex ℝ (Fin b) => z (f i)) h
  change t i = v i
  simpa [simMcoo, Finset.sum_filter, hf.eq_iff] using e

private theorem simMposur {a b : ℕ} 
    (f : Fin a → Fin b) (hf : Function.Surjective f) (t : stdSimplex ℝ (Fin a)) (ht : ∀ i, 0 < t i) :
    ∀ j, 0 < stdSimplex.map f t j := by
  intro j
  obtain ⟨i, hi⟩ := hf j
  exact (simMpiff f t j).2 ⟨i, hi, ht i⟩

private theorem simPfac {m : SimplexCategory}
    (t : stdSimplex ℝ (Fin (m.len + 1))) :
    ∃ (p : ℕ) (a : ⦋p⦌ ⟶ m) (_ : Mono a)
      (v : stdSimplex ℝ (Fin (p + 1))),
      (∀ i, 0 < v i) ∧ stdSimplex.map a.toOrderHom v = t := by
  classical
  let s := Finset.univ.filter (fun j : Fin (m.len + 1) => 0 < t j)
  have hs : 0 < s.card := by
    have h := stdSimplex.sum_eq_one t
    have hp : 0 < ∑ j, t j := by rw [h]; positivity
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => stdSimplex.zero_le t i)).mp hp
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let e := s.orderIsoOfFin hp
  let a : ⦋p⦌ ⟶ m := SimplexCategory.Hom.mk
    ⟨fun i => (e i).val, fun i j h => e.monotone h⟩
  have ha : Function.Injective a.toOrderHom :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hw (i : Fin (p + 1)) : 0 < t (a.toOrderHom i) := (Finset.mem_filter.mp (e i).2).2
  let v : stdSimplex ℝ (Fin (p + 1)) := ⟨fun i => t (a.toOrderHom i), fun i => (hw i).le, by
    change (∑ i, t (e.toEquiv i).val) = 1
    rw [e.toEquiv.sum_comp (fun i : s => t i.val), Finset.sum_coe_sort]
    rw [← stdSimplex.sum_eq_one t]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi =>
      le_antisymm (le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        (stdSimplex.zero_le t i))⟩
  refine ⟨p, a, SimplexCategory.mono_iff_injective.mpr ha, v, hw, ?_⟩
  apply Subtype.ext
  funext j
  change stdSimplex.map a.toOrderHom v j = t j
  rw [simMcoo, Finset.sum_filter]
  by_cases hj : 0 < t j
  · obtain ⟨i, hi⟩ := e.surjective ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hji : a.toOrderHom i = j := congrArg Subtype.val hi
    rw [← hji]
    simp [ha.eq_iff]
    rfl
  · have hz : t j = 0 := le_antisymm (le_of_not_gt hj) (stdSimplex.zero_le t j)
    rw [hz]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro hi
    exact hj (hi ▸ hw i)

private theorem simFuni {m : SimplexCategory} {p q : ℕ}
    {a : ⦋p⦌ ⟶ m} {b : ⦋q⦌ ⟶ m} [Mono a] [Mono b]
    {t : stdSimplex ℝ (Fin (p + 1))} {s : stdSimplex ℝ (Fin (q + 1))}
    (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (h : stdSimplex.map a.toOrderHom t = stdSimplex.map b.toOrderHom s) :
    ∃ e : p = q, (e ▸ a = b) ∧ e ▸ t = s := by
  have hab : Set.range a.toOrderHom = Set.range b.toOrderHom := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      have hh := (simMpiff a.toOrderHom t (a.toOrderHom i)).2 ⟨i, rfl, ht i⟩
      rw [h] at hh
      obtain ⟨k, hk, _⟩ := (simMpiff b.toOrderHom s (a.toOrderHom i)).1 hh
      exact ⟨k, hk⟩
    · rintro ⟨i, rfl⟩
      have hh := (simMpiff b.toOrderHom s (b.toOrderHom i)).2 ⟨i, rfl, hs i⟩
      rw [← h] at hh
      obtain ⟨k, hk, _⟩ := (simMpiff a.toOrderHom t (b.toOrderHom i)).1 hh
      exact ⟨k, hk⟩
  have ha := SimplexCategory.mono_iff_injective.mp (show Mono a from inferInstance)
  have hb := SimplexCategory.mono_iff_injective.mp (show Mono b from inferInstance)
  let ea := Equiv.ofInjective a.toOrderHom ha
  let eb := Equiv.ofInjective b.toOrderHom hb
  have hcard := Fintype.card_congr (ea.trans ((Equiv.setCongr hab).trans eb.symm))
  have hpq : p = q := by simpa using hcard
  subst q
  have horderA : StrictMono a.toOrderHom := a.toOrderHom.monotone.strictMono_of_injective ha
  have horderB : StrictMono b.toOrderHom := b.toOrderHom.monotone.strictMono_of_injective hb
  have he : a = b := by
    apply SimplexCategory.Hom.ext
    exact DFunLike.ext _ _ (congrFun ((horderA.range_inj horderB).mp hab))
  subst b
  exact ⟨rfl, rfl, simMinjoinj a.toOrderHom ha h⟩

private abbrev SimNFor (X : SSet.{u}) :=
  Σ n : ℕ, X.nonDegenerate n × {t : stdSimplex ℝ (Fin (n + 1)) // ∀ i, 0 < t i}

private def ISNFor {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) (z : SimNFor X) : Prop :=
  ∃ (p : ℕ) (a : ⦋p⦌ ⟶ m) (_ : Mono a) (v : stdSimplex ℝ (Fin (p + 1)))
    (_ : ∀ i, 0 < v i) (b : ⦋p⦌ ⟶ ⦋z.1⦌) (_ : Epi b),
    stdSimplex.map a.toOrderHom v = t ∧
      X.map a.op x = X.map b.op z.2.1.val ∧ stdSimplex.map b.toOrderHom v = z.2.2.val

private theorem simNFeUni {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    ∃! z, ISNFor x t z := by
  obtain ⟨p, a, ha, v, hv, ht⟩ := simPfac t
  obtain ⟨q, b, hb, y, hy⟩ := X.exists_nonDegenerate (X.map a.op x)
  let z : SimNFor X := ⟨q, y, stdSimplex.map b.toOrderHom v,
    simMposur b.toOrderHom
      (SimplexCategory.epi_iff_surjective.mp hb) v hv⟩
  refine ⟨z, ⟨p, a, ha, v, hv, b, hb, ht, hy, rfl⟩, ?_⟩
  rintro ⟨k, w, u⟩ ⟨p', a', ha', v', hv', b', hb', ht', hy', hz'⟩
  obtain ⟨rfl, rfl, rfl⟩ := simFuni hv hv' (ht.trans ht'.symm)
  change X.map a.op x = X.map b'.op w.val at hy'
  have eqdim : q = k := X.unique_nonDegenerate_dim (X.map a.op x) b y hy b' w hy'
  subst k
  have eqsimplex := X.unique_nonDegenerate_simplex (X.map a.op x) b y hy b' w hy'
  have eqmap := X.unique_nonDegenerate_map (X.map a.op x) b y hy b' w hy'
  subst w
  subst b'
  change stdSimplex.map b.toOrderHom v = u.val at hz'
  have heu : u = z.2.2 := Subtype.ext hz'.symm
  subst u
  rfl

private noncomputable def simNFor {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) : SimNFor X :=
  (simNFeUni x t).choose

private theorem simNFspe {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    ISNFor x t (simNFor x t) :=
  (simNFeUni x t).choose_spec.1

private theorem simNFe {X : SSet.{u}} {m : SimplexCategory}
    {x : X.obj (op m)} {t : stdSimplex ℝ (Fin (m.len + 1))} {z : SimNFor X}
    (h : ISNFor x t z) : simNFor x t = z :=
  ((simNFeUni x t).choose_spec.2 z h).symm

private theorem simNFnat {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (x : X.obj (op n)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    simNFor (X.map f.op x) t = simNFor x (stdSimplex.map f.toOrderHom t) := by
  obtain ⟨p, a, ha, v, hv, ht⟩ := simPfac t
  suffices hf : ∀ (q : SimplexCategory) (b : ⦋p⦌ ⟶ q) (_ : Epi b)
    (c : q ⟶ n) (_ : Mono c), b ≫ c = a ≫ f →
    simNFor (X.map f.op x) t = simNFor x (stdSimplex.map f.toOrderHom t) by
    exact hf (image (a ≫ f)) (factorThruImage _) inferInstance (image.ι _) inferInstance
      (image.fac _)
  intro q
  induction q using SimplexCategory.rec with
  | _ q =>
    intro b hb c hc he
    obtain ⟨k, d, hd, y, hy⟩ := X.exists_nonDegenerate (X.map c.op x)
    let w := stdSimplex.map b.toOrderHom v
    have hw : ∀ i, 0 < w i := simMposur b.toOrderHom
      (SimplexCategory.epi_iff_surjective.mp hb) v hv
    let z : SimNFor X := ⟨k, y, stdSimplex.map d.toOrderHom w,
      simMposur d.toOrderHom (SimplexCategory.epi_iff_surjective.mp hd) w hw⟩
    have hmap {i j l : SimplexCategory} (e₁ : i ⟶ j) (e₂ : j ⟶ l)
        (v' : stdSimplex ℝ (Fin (i.len + 1))) :
        stdSimplex.map (e₁ ≫ e₂).toOrderHom v' =
          stdSimplex.map e₂.toOrderHom (stdSimplex.map e₁.toOrderHom v') :=
      (stdSimplex.map_comp_apply e₁.toOrderHom e₂.toOrderHom v').symm
    have hleft : ISNFor (X.map f.op x) t z := by
      refine ⟨p, a, ha, v, hv, b ≫ d, inferInstance, ht, ?_, hmap b d v⟩
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← he, op_comp,
        Functor.map_comp, ConcreteCategory.comp_apply, hy, op_comp, Functor.map_comp,
        ConcreteCategory.comp_apply]
    have hright : ISNFor x (stdSimplex.map f.toOrderHom t) z := by
      refine ⟨q, c, hc, w, hw, d, hd, ?_, hy, rfl⟩
      change stdSimplex.map c.toOrderHom (stdSimplex.map b.toOrderHom v) = _
      rw [← hmap, he, hmap, ht]
    exact (simNFe hleft).trans (simNFe hright).symm

private noncomputable def reaNCoc (X : SSet.{u}) :
    Cocone ((CostructuredArrow.proj SSet.stdSimplex.{u} X ⋙ SSet.stdSimplex.{u}) ⋙
      (SSet.toTop ⋙ forget TopCat)) where
  pt := SimNFor X
  ι :=
    { app a := ↾fun t => simNFor (SSet.yonedaEquiv a.hom) (a.left.toTopHomeo t)
      naturality a b f := by
        apply ConcreteCategory.hom_ext
        intro t
        change simNFor (SSet.yonedaEquiv b.hom)
            (b.left.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map f.left) t)) =
          simNFor (SSet.yonedaEquiv a.hom) (a.left.toTopHomeo t)
        let t' : SSet.toTop.obj (SSet.stdSimplex.obj a.left) := t
        have hn := SimplexCategory.toTopHomeo_naturality_apply.{u} f.left t'
        change simNFor (SSet.yonedaEquiv b.hom)
            (b.left.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map f.left) t')) =
          simNFor (SSet.yonedaEquiv a.hom) (a.left.toTopHomeo t')
        rw [hn, ← CostructuredArrow.w f,
          ← SSet.yonedaEquiv_naturality]
        exact (simNFnat f.left _ _).symm }

private noncomputable def realizationNormal {X : SSet.{u}} :
    SSet.toTop.obj X → SimNFor X :=
  (isColimitOfPreserves (SSet.toTop ⋙ forget TopCat) (simDen X)).desc
    (reaNCoc X)

private theorem reaNapp {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    realizationNormal (reaSim x t) = simNFor x t := by
  let a : CostructuredArrow SSet.stdSimplex.{u} X :=
    CostructuredArrow.mk (SSet.yonedaEquiv.symm x)
  have h := (isColimitOfPreserves (SSet.toTop ⋙ forget TopCat) (simDen X)).fac
    (reaNCoc X) a
  have hh := ConcreteCategory.congr_hom h (m.toTopHomeo.symm t)
  change realizationNormal (SSet.toTop.map (SSet.yonedaEquiv.symm x) (m.toTopHomeo.symm t)) =
    simNFor (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))
      (m.toTopHomeo (m.toTopHomeo.symm t)) at hh
  simpa only [← reaSapp, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] using hh

private noncomputable def reaONor {X : SSet.{u}} (z : SimNFor X) : |X| :=
  reaSim (m := ⦋z.1⦌) z.2.1.val z.2.2.val

private theorem reaONe {X : SSet.{u}} {m : SimplexCategory}
    {x : X.obj (op m)} {t : stdSimplex ℝ (Fin (m.len + 1))} {z : SimNFor X}
    (h : ISNFor x t z) :
    reaONor z = reaSim x t := by
  obtain ⟨p, a, ha, v, hv, b, hb, ht, hx, hz⟩ := h
  unfold reaONor
  rw [← hz, ← reaSnat b, ← hx, reaSnat a, ht]

private theorem reaONorreaNor {X : SSet.{u}} (z : |X|) :
    reaONor (realizationNormal z) = z := by
  obtain ⟨m, x, t, rfl⟩ := reaSsur z
  rw [reaNapp]
  exact reaONe (simNFspe x t)

private theorem reaiCiff {X : SSet.{u}} (S : Set |X|) :
    IsClosed S ↔ ∀ (m : SimplexCategory) (x : X.obj (op m)),
      IsClosed (reaSim x ⁻¹' S) := by
  refine ⟨fun h m x => h.preimage (reaSim x).continuous, ?_⟩
  have hc := isColimitOfPreserves SSet.toTop (simDen X)
  intro h
  apply (TopCat.isClosed_iff_of_isColimit _ hc S).2
  intro a
  change IsClosed (SSet.toTop.map a.hom ⁻¹' S)
  have hh := h a.left (SSet.yonedaEquiv a.hom)
  have hfun (t : SSet.toTop.obj (SSet.stdSimplex.obj a.left)) :
      reaSim (SSet.yonedaEquiv a.hom) (a.left.toTopHomeo t) =
        SSet.toTop.map a.hom t := by
    rw [reaSapp, Equiv.symm_apply_apply, Homeomorph.symm_apply_apply]
  have hz := hh.preimage (SimplexCategory.toTopHomeo.{u} a.left).continuous
  simpa only [← Set.preimage_comp, Function.comp_def, hfun] using hz

private theorem reaT1 (X : SSet.{u}) : T1Space |X| := by
  refine ⟨fun z => (reaiCiff {z}).2 fun m x => ?_⟩
  classical
  let Z := realizationNormal z
  let ι := Σ p : Fin (m.len + 1), (⦋p.val⦌ ⟶ m) × (⦋p.val⦌ ⟶ ⦋Z.1⦌)
  let B (i : ι) : Set (stdSimplex ℝ (Fin (m.len + 1))) :=
    if X.map i.2.1.op x = X.map i.2.2.op Z.2.1.val then
      stdSimplex.map i.2.1.toOrderHom ''
        (stdSimplex.map i.2.2.toOrderHom ⁻¹' {Z.2.2.val})
    else ∅
  have hB (i : ι) : IsClosed (B i) := by
    dsimp [B]
    split_ifs
    · exact ((isClosed_singleton.preimage (stdSimplex.continuous_map _)).isCompact.image
        (stdSimplex.continuous_map _)).isClosed
    · exact isClosed_empty
  have heq : reaSim x ⁻¹' {z} = ⋃ i, B i := by
    ext t
    constructor
    · intro ht
      change reaSim x t = z at ht
      have h := simNFspe x t
      rw [← reaNapp, ht] at h
      obtain ⟨p, a, ha, v, hv, b, hb, h₁, h₂, h₃⟩ := h
      have hpm := SimplexCategory.len_le_of_mono a
      refine Set.mem_iUnion.mpr ⟨⟨⟨p, Nat.lt_succ_of_le hpm⟩, a, b⟩, ?_⟩
      change t ∈ if X.map a.op x = X.map b.op Z.2.1.val then
        stdSimplex.map a.toOrderHom '' (stdSimplex.map b.toOrderHom ⁻¹' {Z.2.2.val}) else ∅
      rw [if_pos h₂]
      exact ⟨v, h₃, h₁⟩
    · intro ht
      obtain ⟨⟨p, a, b⟩, hi⟩ := Set.mem_iUnion.mp ht
      change t ∈ if X.map a.op x = X.map b.op Z.2.1.val then
        stdSimplex.map a.toOrderHom '' (stdSimplex.map b.toOrderHom ⁻¹' {Z.2.2.val}) else ∅ at hi
      split_ifs at hi with h
      · obtain ⟨v, hv, rfl⟩ := hi
        change stdSimplex.map b.toOrderHom v = Z.2.2.val at hv
        change reaSim x (stdSimplex.map a.toOrderHom v) = z
        rw [← reaSnat a, h, reaSnat b, hv]
        exact reaONorreaNor z
      · exact hi.elim
  rw [heq]
  exact isClosed_iUnion_of_finite hB

private abbrev SimplexCell (X : SSet.{u}) := Σ n : ℕ, X.nonDegenerate n

private noncomputable def reaCel {X : SSet.{u}} (z : |X|) : SimplexCell X :=
  ⟨(realizationNormal z).1, (realizationNormal z).2.1⟩

private noncomputable def simCO {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) : SimplexCell X :=
  let h := X.exists_nonDegenerate x
  let q := h.choose
  ⟨q, h.choose_spec.choose_spec.choose_spec.choose⟩

private theorem simCOe {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌)
    (b : ⦋n⦌ ⟶ ⦋k⦌) [Epi b] (y : X.nonDegenerate k) (hy : x = X.map b.op y.val) :
    simCO x = (⟨k, y⟩ : SimplexCell X) := by
  let h := X.exists_nonDegenerate x
  let q := h.choose
  let c := h.choose_spec.choose
  letI hc : Epi c := h.choose_spec.choose_spec.choose
  let w := h.choose_spec.choose_spec.choose_spec.choose
  have hw : x = X.map c.op w.val := h.choose_spec.choose_spec.choose_spec.choose_spec
  change (⟨q,w⟩ : SimplexCell X) = _
  have eqdim : q = k := X.unique_nonDegenerate_dim x c w hw b y hy
  subst k
  rw [X.unique_nonDegenerate_simplex x c w hw b y hy]

private theorem reaCfosim {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) :
    (Set.range (reaCel ∘ reaSim x)).Finite := by
  let ι := Σ p : Fin (m.len + 1), ⦋p.val⦌ ⟶ m
  let cells : ι → SimplexCell X := fun i => simCO (X.map i.2.op x)
  apply (Set.finite_range cells).subset
  rintro _ ⟨t, rfl⟩
  have h := simNFspe x t
  rw [← reaNapp] at h
  obtain ⟨p, a, ha, v, hv, b, hb, h₁, h₂, h₃⟩ := h
  have hp := SimplexCategory.len_le_of_mono a
  exact ⟨⟨⟨p, Nat.lt_succ_of_le hp⟩, a⟩, simCOe _ b _ h₂⟩

private theorem realizationCell_finite_of_compact {X : SSet.{u}} {K : Set |X|}
    (hK : IsCompact K) : (reaCel '' K).Finite := by
  classical
  letI := reaT1 X
  let S := reaCel '' K
  have hchoice (i : S) : ∃ z ∈ K, reaCel z = i.val := i.prop
  choose q hq hcell using hchoice
  have hqi : Function.Injective q := by
    intro i j hij
    apply Subtype.ext
    rw [← hcell i, ← hcell j, hij]
  have hclosed (A : Set |X|) (hA : A ⊆ Set.range q) : IsClosed A := by
    apply (reaiCiff A).2
    intro m x
    let B := A ∩ Set.range (reaSim x)
    have hb : B.Finite := by
      apply Set.Finite.of_finite_image (f := reaCel)
      · apply (reaCfosim x).subset
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨t, rfl⟩ := hz.2
        exact ⟨t, rfl⟩
      · rintro z hz w hw hzw
        obtain ⟨i, rfl⟩ := hA hz.1
        obtain ⟨j, rfl⟩ := hA hw.1
        have hij : i = j := Subtype.ext ((hcell i).symm.trans (hzw.trans (hcell j)))
        exact congrArg q hij
    have heq : reaSim x ⁻¹' A = reaSim x ⁻¹' B := by
      ext t
      exact ⟨fun ht => ⟨ht, ⟨t, rfl⟩⟩, fun ht => ht.1⟩
    rw [heq]
    exact hb.isClosed.preimage (reaSim x).continuous
  have hcompact : IsCompact (Set.range q) :=
    hK.of_isClosed_subset (hclosed _ Set.Subset.rfl) (by rintro _ ⟨i, rfl⟩; exact hq i)
  haveI : CompactSpace (Set.range q) := isCompact_iff_compactSpace.mp hcompact
  haveI : DiscreteTopology (Set.range q) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    apply isClosed_compl_iff.mp
    have h : IsClosed (Set.range q \ {x.val}) := hclosed _ Set.sdiff_subset
    have hh := h.preimage (continuous_subtype_val : Continuous (Subtype.val : Set.range q → |X|))
    convert hh using 1
    ext y
    simp [Subtype.ext_iff]
  letI : Finite (Set.range q) := finite_of_compact_of_discrete
  letI : Finite S := Finite.of_injective (Set.rangeFactorization q)
    (fun _ _ h => hqi (congrArg Subtype.val h))
  exact Set.toFinite S

private def simNMap {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    SimNFor X → SimNFor Y := fun z =>
  ⟨z.1, ⟨f.app (op ⦋z.1⦌) z.2.1, (SSet.nonDegenerate_iff_of_mono f _).2 z.2.1.prop⟩, z.2.2⟩

private theorem simNMinj {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective (simNMap f) := by
  rintro ⟨n,x,t⟩ ⟨k,y,s⟩ h
  have e : n = k := congrArg Sigma.fst h
  subst k
  have hh : ((simNMap f ⟨n,x,t⟩).2 : Y.nonDegenerate n × _) =
      (simNMap f ⟨n,y,s⟩).2 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hx := congrArg (fun z : Y.nonDegenerate n × _ => z.1.val) hh
  have hf : Mono (f.app (op ⦋n⦌)) := inferInstance
  have he : x = y := Subtype.ext ((CategoryTheory.mono_iff_injective _).1 hf hx)
  have ht : t = s := congrArg Prod.snd hh
  rw [he, ht]

private theorem reaNmmon {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (z : |X|) :
    realizationNormal (SSet.toTop.map f z) = simNMap f (realizationNormal z) := by
  obtain ⟨m, x, t, rfl⟩ := reaSsur z
  rw [← reaSmap, reaNapp, reaNapp]
  apply simNFe
  obtain ⟨p, a, ha, v, hv, b, hb, ht, hx, hz⟩ := simNFspe x t
  refine ⟨p, a, ha, v, hv, b, hb, ht, ?_, hz⟩
  have h₁ := ConcreteCategory.congr_hom (f.naturality a.op) x
  have h₂ := ConcreteCategory.congr_hom (f.naturality b.op) (simNFor x t).2.1.val
  change f.app (op ⦋p⦌) (X.map a.op x) = Y.map a.op (f.app (op ⦋m⦌) x) at h₁
  change f.app (op ⦋p⦌) (X.map b.op (simNFor x t).2.1.val) = _ at h₂
  have hh := congrArg (fun q => f.app (op ⦋p⦌) q) hx
  rw [h₁, h₂] at hh
  exact hh

private theorem reaMinj {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective (SSet.toTop.map f) := by
  intro z w h
  have e := congrArg realizationNormal h
  rw [reaNmmon, reaNmmon] at e
  have e' := congrArg reaONor (simNMinj f e)
  simpa only [reaONorreaNor] using e'

private theorem reaMapiCMap {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    IsClosedMap (SSet.toTop.map f) := by
  intro S hS
  apply (reaiCiff _).2
  intro m x
  classical
  let ι := Σ p : Fin (m.len + 1), ⦋p.val⦌ ⟶ m
  let lifts (i : ι) := {y : X _⦋i.1.val⦌ | f.app (op ⦋i.1.val⦌) y = Y.map i.2.op x}
  have hlu (i : ι) : (lifts i).Subsingleton := by
    have hf : Mono (f.app (op ⦋i.1.val⦌)) := inferInstance
    exact fun _ hy _ hz => (CategoryTheory.mono_iff_injective _).1 hf (hy.trans hz.symm)
  let C (i : ι) : Set (stdSimplex ℝ (Fin (m.len + 1))) :=
    ⋃ y : lifts i, stdSimplex.map i.2.toOrderHom '' (reaSim y.val ⁻¹' S)
  have hC (i : ι) : IsClosed (C i) := by
    letI : Subsingleton (lifts i) := (hlu i).coe_sort
    exact isClosed_iUnion_of_finite fun y =>
      ((hS.preimage (reaSim y.val).continuous).isCompact.image
        (stdSimplex.continuous_map _)).isClosed
  have heq : reaSim x ⁻¹' (SSet.toTop.map f '' S) = ⋃ i, C i := by
    ext t
    constructor
    · rintro ⟨z, hz, h⟩
      have hh : realizationNormal (reaSim x t) = simNMap f (realizationNormal z) := by
        rw [← h, reaNmmon]
      rw [reaNapp] at hh
      have hn := simNFspe x t
      rw [hh] at hn
      obtain ⟨p, a, ha, v, hv, b, hb, ht, hx, hv'⟩ := hn
      let q := realizationNormal z
      change ⦋p⦌ ⟶ ⦋q.1⦌ at b
      let y : X _⦋p⦌ := X.map b.op q.2.1.val
      have hy : f.app (op ⦋p⦌) y = Y.map a.op x := by
        change Y.map a.op x = Y.map b.op (f.app (op ⦋q.1⦌) q.2.1.val) at hx
        exact (ConcreteCategory.congr_hom (f.naturality b.op) q.2.1.val).trans hx.symm
      have hz' : reaSim y v = z := by
        change reaSim (X.map b.op q.2.1.val) v = z
        rw [reaSnat]
        change stdSimplex.map b.toOrderHom v = q.2.2.val at hv'
        rw [hv']
        exact reaONorreaNor z
      let i : ι := ⟨⟨p, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono a)⟩, a⟩
      have hvS : reaSim y v ∈ S := hz'.symm ▸ hz
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, v, hvS, ht⟩⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      obtain ⟨y, v, hS', rfl⟩ := Set.mem_iUnion.mp hi
      refine ⟨reaSim y.val v, hS', ?_⟩
      rw [← reaSmap, y.prop, reaSnat]
  rw [heq]
  exact isClosed_iUnion_of_finite hC

private theorem realizationMap_isClosedEmbedding {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Topology.IsClosedEmbedding (SSet.toTop.map f) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (TopCat.Hom.hom _).continuous (reaMinj f) (reaMapiCMap f)

private theorem simRef {m n : ℕ}
    (x : stdSimplex ℝ (Fin (m + 1))) (y : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (p : ℕ) (_ : p ≤ m + n + 2) (f : ⦋p⦌ ⟶ ⦋m⦌) (g : ⦋p⦌ ⟶ ⦋n⦌)
      (t : stdSimplex ℝ (Fin (p + 1))), stdSimplex.map f.toOrderHom t = x ∧
      stdSimplex.map g.toOrderHom t = y ∧ ∃ s : Fin (p + 1) → ℝ,
        ∀ j, (simPre x (f.toOrderHom j).val < s j ∧
          s j < simPre x ((f.toOrderHom j).val + 1)) ∧
        (simPre y (g.toOrderHom j).val < s j ∧
          s j < simPre y ((g.toOrderHom j).val + 1)) := by
  classical
  let X := Finset.univ.image (fun i : Fin (m + 1) => simPre x (i.val + 1))
  let Y := Finset.univ.image (fun i : Fin (n + 1) => simPre y (i.val + 1))
  let S : Finset ℝ := insert 0 (insert 1 (X ∪ Y))
  have hS (t : ℝ) (ht : t ∈ S) : t ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [S, X, Y, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at ht
    rcases ht with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact simPmuni x (by omega)
    · exact simPmuni y (by omega)
  obtain ⟨p, c, hc, h₀, h₁, hcuts, hcard⟩ := parocut S hS (by simp [S]) (by simp [S])
  have hX (i : Fin (m + 1)) : simPre x (i.val + 1) ∈ Set.range c := by
    rw [hcuts]
    simp [S, X]
  have hY (i : Fin (n + 1)) : simPre y (i.val + 1) ∈ Set.range c := by
    rw [hcuts]
    simp [S, Y]
  obtain ⟨f, hf, hft⟩ := parref hc h₀ h₁ x hX
  obtain ⟨g, hg, hgt⟩ := parref hc h₀ h₁ y hY
  have hcardX : X.card ≤ m + 1 := by
    simpa [X] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin (m + 1)))) (f := fun i => simPre x (i.val + 1)))
  have hcardY : Y.card ≤ n + 1 := by
    simpa [Y] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin (n + 1)))) (f := fun i => simPre y (i.val + 1)))
  have hcardU := Finset.card_union_le X Y
  have hcard₀ := Finset.card_insert_le (0 : ℝ) (insert 1 (X ∪ Y))
  have hcard₁ := Finset.card_insert_le (1 : ℝ) (X ∪ Y)
  change S.card ≤ _ at hcard₀
  exact ⟨p, by omega, f, g, parSim c hc.monotone h₀ h₁, hf, hg,
    parMid c, fun j => ⟨hft j, hgt j⟩⟩

private theorem simMqua {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (x : stdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 1)) (k : Fin (n + 1)) {t : ℝ}
    (hlo : simPre x j.val < t) (hhi : t < simPre x (j.val + 1)) :
    a.toOrderHom j ≤ k ↔ t < simPre (stdSimplex.map a.toOrderHom x) (k.val + 1) := by
  classical
  rw [simPmap]
  unfold simPre at *
  constructor
  · intro hk
    refine hhi.trans_le (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : i.val < j.val + 1
    · have hit := (a.toOrderHom.monotone (show i ≤ j by omega)).trans hk
      have hit' : (a.toOrderHom i).val < k.val + 1 := by omega
      simp [hi, hit']
    · simp [hi, apply_ite, stdSimplex.zero_le]
  · intro ht
    by_contra! hk
    refine (not_lt_of_ge ((Finset.sum_le_sum fun i _ => ?_).trans hlo.le)) ht
    by_cases hi : (a.toOrderHom i).val < k.val + 1
    · have hit : i.val < j.val := by
        by_contra! hj
        have he := hk.trans_le (a.toOrderHom.monotone (show j ≤ i from hj))
        omega
      simp [hi, hit]
    · simp [hi, apply_ite, stdSimplex.zero_le]

private noncomputable def reaPro {X Y : SSet.{u}} :
    |X ⊗ Y| ⟶ TopCat.of (|X| × |Y|) :=
  TopCat.ofHom ((SSet.toTop.map (fst X Y)).hom.prodMk (SSet.toTop.map (snd X Y)).hom)

private theorem reaPapp {X Y : SSet.{u}} {m : SimplexCategory}
    (x : (X ⊗ Y).obj (op m)) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    reaPro (reaSim x t) =
      (reaSim (X := X) x.1 t, reaSim (X := Y) x.2 t) := by
  apply Prod.ext
  · exact (reaSmap (fst _ _) x t).symm
  · exact (reaSmap (snd _ _) x t).symm

private theorem reaSrep {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    SimplexCategory.toTopHomeo.{u} ⦋n⦌
      (reaSim (X := Δ[n]) (SSet.stdSimplex.objEquiv.symm a) t) =
        stdSimplex.map a.toOrderHom t := by
  rw [reaSapp]
  have h : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.{u}.symm a) = SSet.stdSimplex.map a := by
    rw [← SSet.yonedaEquiv_map]
    exact Equiv.symm_apply_apply _ _
  rw [h, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
  rfl

private theorem reaPrinj (n k : ℕ) :
    Function.Injective (reaPro (X := Δ[n]) (Y := (Δ[k] : SSet.{u}))) := by
  intro z w he
  obtain ⟨m, a, t, rfl⟩ := reaSsur z
  obtain ⟨l, b, s, rfl⟩ := reaSsur w
  rw [reaPapp, reaPapp] at he
  obtain ⟨p, _, f, g, v, hf, hg, q, hq⟩ := simRef t s
  rw [← hf, ← hg, ← reaSnat, ← reaSnat]
  apply congrArg (fun x => reaSim x v)
  apply Prod.ext
  · let A : ⦋m⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv a.1
    let B : ⦋l⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv b.1
    have h := congrArg (fun z => SimplexCategory.toTopHomeo.{u} ⦋n⦌ z.1) he
    change ⦋n⦌.toTopHomeo (reaSim (X := Δ[n]) (SSet.stdSimplex.objEquiv.symm A) t) =
      ⦋n⦌.toTopHomeo (reaSim (X := Δ[n]) (SSet.stdSimplex.objEquiv.symm B) s) at h
    rw [reaSrep, reaSrep] at h
    change (Δ[n] : SSet.{u}).map f.op a.1 = (Δ[n] : SSet.{u}).map g.op b.1
    apply SSet.stdSimplex.objEquiv.injective
    change f ≫ A = g ≫ B
    ext j : 3
    change A.toOrderHom (f.toOrderHom j) = B.toOrderHom (g.toOrderHom j)
    have H (i : Fin (n + 1)) : A.toOrderHom (f.toOrderHom j) ≤ i ↔ B.toOrderHom (g.toOrderHom j) ≤ i := by
      rw [simMqua A t _ _ (hq j).1.1 (hq j).1.2,
        simMqua B s _ _ (hq j).2.1 (hq j).2.2, h]
    exact le_antisymm ((H _).2 le_rfl) ((H _).1 le_rfl)
  · let A : ⦋m⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv a.2
    let B : ⦋l⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv b.2
    have h := congrArg (fun z => SimplexCategory.toTopHomeo.{u} ⦋k⦌ z.2) he
    change ⦋k⦌.toTopHomeo (reaSim (X := Δ[k]) (SSet.stdSimplex.objEquiv.symm A) t) =
      ⦋k⦌.toTopHomeo (reaSim (X := Δ[k]) (SSet.stdSimplex.objEquiv.symm B) s) at h
    rw [reaSrep, reaSrep] at h
    change (Δ[k] : SSet.{u}).map f.op a.2 = (Δ[k] : SSet.{u}).map g.op b.2
    apply SSet.stdSimplex.objEquiv.injective
    change f ≫ A = g ≫ B
    ext j : 3
    change A.toOrderHom (f.toOrderHom j) = B.toOrderHom (g.toOrderHom j)
    have H (i : Fin (k + 1)) : A.toOrderHom (f.toOrderHom j) ≤ i ↔ B.toOrderHom (g.toOrderHom j) ≤ i := by
      rw [simMqua A t _ _ (hq j).1.1 (hq j).1.2,
        simMqua B s _ _ (hq j).2.1 (hq j).2.2, h]
    exact le_antisymm ((H _).2 le_rfl) ((H _).1 le_rfl)

private theorem reaPriIso (n k : ℕ) :
    IsIso (reaPro (X := Δ[n]) (Y := (Δ[k] : SSet.{u}))) := by
  let F := reaPro (X := Δ[n]) (Y := (Δ[k] : SSet.{u}))
  let Q := (Δ[n] : SSet.{u}) ⊗ (Δ[k] : SSet.{u})
  have hi := reaPrinj.{u} n k
  let ι := Σ p : Fin (n + k + 3), (⦋p.val⦌ ⟶ ⦋n⦌) × (⦋p.val⦌ ⟶ ⦋k⦌)
  let K : ι → Set |Q| := fun i => Set.range (reaSim (m := ⦋i.1.val⦌) (X := Q)
    (SSet.stdSimplex.objEquiv.symm i.2.1, SSet.stdSimplex.objEquiv.symm i.2.2))
  have hcover (w : TopCat.of (|(Δ[n] : SSet.{u})| × |(Δ[k] : SSet.{u})|)) :
      ∃ z ∈ ⋃ i, K i, F z = w := by
    obtain ⟨p, hp, f, g, v, hf, hg, _⟩ := simRef (m := n) (n := k)
      (SimplexCategory.toTopHomeo.{u} ⦋n⦌ w.1) (SimplexCategory.toTopHomeo.{u} ⦋k⦌ w.2)
    let x : Q _⦋p⦌ := (SSet.stdSimplex.objEquiv.symm f, SSet.stdSimplex.objEquiv.symm g)
    refine ⟨reaSim x v, Set.mem_iUnion.mpr ⟨⟨⟨p, by omega⟩, f, g⟩, v, rfl⟩, ?_⟩
    change reaPro (reaSim x v) = w
    rw [reaPapp]
    apply Prod.ext
    · apply (SimplexCategory.toTopHomeo.{u} ⦋n⦌).injective
      exact (reaSrep.{u} f v).trans hf
    · apply (SimplexCategory.toTopHomeo.{u} ⦋k⦌).injective
      exact (reaSrep.{u} g v).trans hg
  have : CompactSpace |Q| := ⟨by
    have hK : (⋃ i, K i) = Set.univ := Set.eq_univ_of_forall fun z => by
      obtain ⟨w, hw, h⟩ := hcover (F z)
      exact hi h ▸ hw
    rw [← hK]
    exact isCompact_iUnion (fun i => isCompact_range (ContinuousMap.continuous _))⟩
  letI : T2Space |(Δ[n] : SSet.{u})| := T2Space.of_injective_continuous
    (SimplexCategory.toTopHomeo.{u} ⦋n⦌).injective (SimplexCategory.toTopHomeo.{u} ⦋n⦌).continuous
  letI : T2Space |(Δ[k] : SSet.{u})| := T2Space.of_injective_continuous
    (SimplexCategory.toTopHomeo.{u} ⦋k⦌).injective (SimplexCategory.toTopHomeo.{u} ⦋k⦌).continuous
  apply (TopCat.isIso_iff_isHomeomorph _).mpr
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨F.hom.continuous,
    hi, fun w => by obtain ⟨z, _, h⟩ := hcover w; exact ⟨z, h⟩⟩

private theorem reaPwRig {X X' Y : SSet.{u}} (f : X ⟶ X')
    (z : |X ⊗ Y|) : reaPro (SSet.toTop.map (f ▷ Y) z) =
      (SSet.toTop.map f (reaPro z).1, (reaPro z).2) := by
  obtain ⟨m, x, t, rfl⟩ := reaSsur z
  rw [← reaSmap, reaPapp, reaPapp]
  exact Prod.ext (reaSmap f x.1 t) rfl

private theorem reaPriIobj (k : ℕ) (m : SimplexCategory) :
    IsIso (reaPro (X := SSet.stdSimplex.{u}.obj m) (Y := Δ[k])) := by
  cases m with
  | mk n => exact reaPriIso.{u} n k

private noncomputable def reaSPIRep (k : ℕ) (m : SimplexCategory) :
    TopCat.of (|SSet.stdSimplex.{u}.obj m| × |(Δ[k] : SSet.{u})|) ⟶
      |SSet.stdSimplex.{u}.obj m ⊗ Δ[k]| :=
  letI := reaPriIobj.{u} k m
  inv reaPro

private theorem reaSPIRapp (k : ℕ) (m : SimplexCategory)
    (z : |SSet.stdSimplex.{u}.obj m| × |(Δ[k] : SSet.{u})|) :
    reaPro (reaSPIRep k m z) = z := by
  letI := reaPriIobj.{u} k m
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (reaPro
    (X := SSet.stdSimplex.{u}.obj m) (Y := Δ[k]))) z

private theorem reaSPIRnat (k : ℕ) {m n : SimplexCategory}
    (f : m ⟶ n) (z : |SSet.stdSimplex.{u}.obj m| × |(Δ[k] : SSet.{u})|) :
    reaSPIRep k n (SSet.toTop.map (SSet.stdSimplex.map f) z.1, z.2) =
      SSet.toTop.map (SSet.stdSimplex.map f ▷ Δ[k]) (reaSPIRep k m z) := by
  letI := reaPriIobj.{u} k n
  apply (TopCat.isIso_iff_isHomeomorph _).1 (inferInstance : IsIso
    (reaPro (X := SSet.stdSimplex.{u}.obj n) (Y := Δ[k]))) |>.injective
  rw [reaSPIRapp k, reaPwRig,
    reaSPIRapp k]

private noncomputable def reaSimPISim (k : ℕ) {X : SSet.{u}}
    {m : SimplexCategory} (x : X.obj (op m)) :
    C(stdSimplex ℝ (Fin (m.len + 1)), C(|(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|)) :=
  (⟨fun z => SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Δ[k])
      (reaSPIRep k m (m.toTopHomeo.symm z.1, z.2)),
    (SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Δ[k])).hom.continuous.comp
      ((reaSPIRep k m).hom.continuous.comp
        ((m.toTopHomeo.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩ :
    C(stdSimplex ℝ (Fin (m.len + 1)) × |(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|)).curry

private noncomputable def reaSPIAdj (k : ℕ) (X : SSet.{u}) :
    X ⟶ TopCat.toSSet.obj (TopCat.of C(|(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|)) where
  app m := ↾fun x => (TopCat.of C(|(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|)).toSSetObjEquiv m |>.symm
    (reaSimPISim k x)
  naturality m n f := by
    let Y := TopCat.of C(|(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|)
    apply ConcreteCategory.hom_ext
    intro x
    apply (Y.toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro v
    apply ContinuousMap.ext
    intro t
    change Y.toSSetObjEquiv n ((Y.toSSetObjEquiv n).symm
      (reaSimPISim k (X.map f x))) v t =
      Y.toSSetObjEquiv n ((TopCat.toSSet.obj Y).map f.unop.op
        ((Y.toSSetObjEquiv m).symm (reaSimPISim k x))) v t
    rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change SSet.toTop.map (SSet.yonedaEquiv.symm (X.map f x) ▷ Δ[k])
        (reaSPIRep k n.unop (n.unop.toTopHomeo.symm v, t)) =
      SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Δ[k])
        (reaSPIRep k m.unop (m.unop.toTopHomeo.symm (stdSimplex.map f.unop.toOrderHom v), t))
    have e : m.unop.toTopHomeo.symm (stdSimplex.map f.unop.toOrderHom v) =
        SSet.toTop.map (SSet.stdSimplex.map f.unop) (n.unop.toTopHomeo.symm v) := by
      apply m.unop.toTopHomeo.injective
      rw [Homeomorph.apply_symm_apply, SimplexCategory.toTopHomeo_naturality_apply,
        Homeomorph.apply_symm_apply]
      rfl
    have he : SSet.yonedaEquiv.symm (X.map f x) = SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality f.unop, Equiv.apply_symm_apply]
      rfl
    rw [e, reaSPIRnat k f.unop (n.unop.toTopHomeo.symm v, t),
      he, comp_whiskerRight, Functor.map_comp]
    rfl

private noncomputable def reaSPCur (k : ℕ) (X : SSet.{u}) :
    |X| ⟶ TopCat.of C(|(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|) :=
  (sSetTopAdj.homEquiv _ _).symm (reaSPIAdj k X)

private noncomputable def reaSPInv (k : ℕ) (X : SSet.{u}) :
    TopCat.of (|X| × |(Δ[k] : SSet.{u})|) ⟶ |X ⊗ Δ[k]| :=
  letI : CompactSpace |(Δ[k] : SSet.{u})| :=
    (SimplexCategory.toTopHomeo.{u} ⦋k⦌).symm.compactSpace
  letI : T2Space |(Δ[k] : SSet.{u})| := T2Space.of_injective_continuous
    (SimplexCategory.toTopHomeo.{u} ⦋k⦌).injective (SimplexCategory.toTopHomeo.{u} ⦋k⦌).continuous
  TopCat.ofHom (reaSPCur k X).hom.uncurry

private theorem reaSPIapp (k : ℕ) {X : SSet.{u}} {m : SimplexCategory}
    (x : X.obj (op m)) (v : stdSimplex ℝ (Fin (m.len + 1))) (t : |(Δ[k] : SSet.{u})|) :
    reaSPInv k X (reaSim x v, t) =
      SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Δ[k])
        (reaSPIRep k m (m.toTopHomeo.symm v, t)) := by
  let Y := TopCat.of C(|(Δ[k] : SSet.{u})|, |X ⊗ Δ[k]|)
  have h := reaAapp (reaSPIAdj k X) x v
  change _ = Y.toSSetObjEquiv (op m) ((Y.toSSetObjEquiv (op m)).symm _) v at h
  rw [Equiv.apply_symm_apply] at h
  exact DFunLike.congr_fun h t

private theorem reaSPIrig (k : ℕ) (X : SSet.{u}) (z : |X| × |(Δ[k] : SSet.{u})|) :
    reaPro (reaSPInv k X z) = z := by
  obtain ⟨z, t⟩ := z
  obtain ⟨m, x, v, rfl⟩ := reaSsur z
  rw [reaSPIapp k, reaPwRig, reaSPIRapp k]
  exact Prod.ext (reaSapp x v).symm rfl

private theorem reaSPIlef (k : ℕ) (X : SSet.{u}) (z : |X ⊗ Δ[k]|) :
    reaSPInv k X (reaPro z) = z := by
  obtain ⟨m, x, v, rfl⟩ := reaSsur z
  rw [reaPapp, reaSPIapp k]
  let e : (Δ[m] : SSet.{u}) _⦋m⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)
  let w := reaSim (X := Δ[m] ⊗ Δ[k]) (e, x.2) v
  have hw : reaSPIRep k ⦋m⦌ (⦋m⦌.toTopHomeo.symm v,
      reaSim (X := Δ[k]) x.2 v) = w := by
    letI := reaPriIso.{u} m k
    apply (TopCat.isIso_iff_isHomeomorph _).1 (inferInstance : IsIso
      (reaPro (X := (Δ[m] : SSet.{u})) (Y := Δ[k]))) |>.injective
    rw [reaSPIRapp k]
    dsimp only [w]
    erw [reaPapp]
    refine Prod.ext ?_ (by rfl)
    apply ⦋m⦌.toTopHomeo.injective
    dsimp only [e]
    rw [Homeomorph.apply_symm_apply, reaSrep]
    exact (stdSimplex.map_id_apply v).symm
  rw [hw]
  dsimp only [w]
  erw [← reaSmap]
  apply congrArg (fun x => reaSim x v)
  refine Prod.ext ?_ (by rfl)
  change (SSet.yonedaEquiv.symm x.1).app (op ⦋m⦌) e = x.1
  dsimp only [e]
  rw [SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply]
  change X.map (𝟙 (op ⦋m⦌)) x.1 = x.1
  exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id X (op ⦋m⦌)) x.1

private theorem reaSPInat (k : ℕ) {X Y : SSet.{u}} (f : X ⟶ Y)
    (z : |X| × |(Δ[k] : SSet.{u})|) :
    reaSPInv k Y (SSet.toTop.map f z.1, z.2) =
      SSet.toTop.map (f ▷ Δ[k]) (reaSPInv k X z) := by
  apply Function.LeftInverse.injective (reaSPIlef k Y)
  rw [reaSPIrig k, reaPwRig, reaSPIrig k]

private noncomputable def realizationSimplexProductHomeomorph (k : ℕ) (X : SSet.{u}) :
    |X ⊗ Δ[k]| ≃ₜ (|X| × |(Δ[k] : SSet.{u})|) where
  toFun := reaPro
  invFun := reaSPInv k X
  left_inv := reaSPIlef k X
  right_inv := reaSPIrig k X
  continuous_toFun := reaPro.hom.continuous
  continuous_invFun := (reaSPInv k X).hom.continuous

private noncomputable abbrev reaPInv (X : SSet.{u}) :
    TopCat.of (|X| × |(Δ[1] : SSet.{u})|) ⟶ |X ⊗ Δ[1]| :=
  reaSPInv 1 X

private theorem reaPIrig (X : SSet.{u}) (z : |X| × |(Δ[1] : SSet.{u})|) :
    reaPro (reaPInv X z) = z :=
  reaSPIrig 1 X z

private theorem reaPIlef (X : SSet.{u}) (z : |X ⊗ Δ[1]|) :
    reaPInv X (reaPro z) = z :=
  reaSPIlef 1 X z

private theorem reaPInat {X Y : SSet.{u}} (f : X ⟶ Y)
    (z : |X| × |(Δ[1] : SSet.{u})|) :
    reaPInv Y (SSet.toTop.map f z.1, z.2) =
      SSet.toTop.map (f ▷ Δ[1]) (reaPInv X z) :=
  reaSPInat 1 f z

private noncomputable def reaInt : unitInterval ≃ₜ |(Δ[1] : SSet.{u})| :=
  stdSimplexHomeomorphUnitInterval.symm.trans (SimplexCategory.toTopHomeo.{u} ⦋1⦌).symm

private theorem reaPι {X : SSet.{u}} (z : |X|) :
    reaPro (SSet.toTop.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) z) =
      (z, reaInt 0) := by
  obtain ⟨m, x, v, rfl⟩ := reaSsur z
  rw [← reaSmap, reaPapp]
  refine Prod.ext (by rfl) ?_
  apply (reaInt.{u}).symm.injective
  rw [Homeomorph.symm_apply_apply]
  change stdSimplexHomeomorphUnitInterval (⦋1⦌.toTopHomeo
    (reaSim (X := Δ[1]) (SSet.stdSimplex.objEquiv.symm (⦋m⦌.const ⦋1⦌ 0)) v)) = 0
  rw [reaSrep]
  exact (edgTcon (m := ⦋m⦌) 0 v).trans stdSimplexHomeomorphUnitInterval_zero

private theorem reaPι1 {X : SSet.{u}} (z : |X|) :
    reaPro (SSet.toTop.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) z) =
      (z, reaInt 1) := by
  obtain ⟨m, x, v, rfl⟩ := reaSsur z
  rw [← reaSmap, reaPapp]
  refine Prod.ext (by rfl) ?_
  apply (reaInt.{u}).symm.injective
  rw [Homeomorph.symm_apply_apply]
  change stdSimplexHomeomorphUnitInterval (⦋1⦌.toTopHomeo
    (reaSim (X := Δ[1]) (SSet.stdSimplex.objEquiv.symm (⦋m⦌.const ⦋1⦌ 1)) v)) = 1
  rw [reaSrep]
  exact (edgTcon (m := ⦋m⦌) 1 v).trans stdSimplexHomeomorphUnitInterval_one

private noncomputable def reaPri {X Y : SSet.{u}} (f : X ⊗ Δ[1] ⟶ Y) :
    C(unitInterval × |X|, |Y|) :=
  (SSet.toTop.map f).hom.comp ((reaPInv X).hom.comp
    ⟨fun p => (p.2, reaInt p.1),
      continuous_snd.prodMk (reaInt.continuous.comp continuous_fst)⟩)

private theorem reaPzer {X Y : SSet.{u}} (f : X ⊗ Δ[1] ⟶ Y) (z : |X|) :
    reaPri f (0, z) = SSet.toTop.map (SSet.ι₀ ≫ f) z := by
  change SSet.toTop.map f (reaPInv X (z, reaInt 0)) = _
  rw [← reaPι z, reaPIlef, Functor.map_comp]
  rfl

private theorem reaPone {X Y : SSet.{u}} (f : X ⊗ Δ[1] ⟶ Y) (z : |X|) :
    reaPri f (1, z) = SSet.toTop.map (SSet.ι₁ ≫ f) z := by
  change SSet.toTop.map f (reaPInv X (z, reaInt 1)) = _
  rw [← reaPι1 z, reaPIlef, Functor.map_comp]
  rfl

private theorem reaPwRig1 {X Y Z : SSet.{u}} (f : X ⟶ Y)
    (g : Y ⊗ Δ[1] ⟶ Z) (t : unitInterval) (z : |X|) :
    reaPri ((f ▷ Δ[1]) ≫ g) (t, z) =
      reaPri g (t, SSet.toTop.map f z) := by
  change SSet.toTop.map ((f ▷ Δ[1]) ≫ g) (reaPInv X (z, reaInt t)) =
    SSet.toTop.map g (reaPInv Y (SSet.toTop.map f z, reaInt t))
  rw [reaPInat f (z, reaInt t), Functor.map_comp]
  rfl

private theorem reaPcom {X Y Z : SSet.{u}} (f : X ⊗ Δ[1] ⟶ Y) (g : Y ⟶ Z)
    (t : unitInterval) (z : |X|) :
    reaPri (f ≫ g) (t, z) = SSet.toTop.map g (reaPri f (t, z)) := by
  change SSet.toTop.map (f ≫ g) (reaPInv X (z, reaInt t)) = _
  rw [Functor.map_comp]
  rfl

private theorem edgInat {X Y : SSet.{u}} (f : X ⟶ Y) (r : ℕ)
    (z : |edgewise r X|) (t : unitInterval) :
    edgInt1 r Y (SSet.toTop.map (edgMSSet r f) z) t =
      SSet.toTop.map f (edgInt1 r X z t) := by
  obtain ⟨m, x, v, rfl⟩ := reaSsur z
  rw [← reaSmap, edgIapp, edgIapp,
    ← reaSmap]
  rfl

private theorem edgRinat {X Y : SSet.{u}} (r : ℕ) (f : X ⟶ Y)
    (z : |X|) :
    letI := edgRiIso r X
    letI := edgRiIso r Y
    inv (edgRea r Y) (SSet.toTop.map f z) =
      SSet.toTop.map (edgMSSet r f) (inv (edgRea r X) z) := by
  dsimp only
  letI := edgRiIso r X
  letI := edgRiIso r Y
  apply (TopCat.isIso_iff_isHomeomorph _).1 (edgRiIso r Y) |>.injective
  have h := ConcreteCategory.congr_hom ((edgRNat r).naturality f)
    (inv (edgRea r X) z)
  change edgRea r Y
    (SSet.toTop.map (edgMSSet r f) (inv (edgRea r X) z)) =
    SSet.toTop.map f (edgRea r X (inv (edgRea r X) z)) at h
  have hX (x : |X|) := ConcreteCategory.congr_hom (IsIso.inv_hom_id (edgRea r X)) x
  have hY (y : |Y|) := ConcreteCategory.congr_hom (IsIso.inv_hom_id (edgRea r Y)) y
  exact (hY (SSet.toTop.map f z)).trans (h.trans
    (congrArg (fun v => SSet.toTop.map f v) (hX z))).symm

private noncomputable def edgRPri (X : TopCat.{u}) (r : ℕ) :
    (SSet.toTop.map (edgCom r (TopCat.toSSet.obj X))).hom.Homotopy
      (SSet.toTop.map (edgAve (X := X) r)).hom where
  toContinuousMap := reaPri (edgPri r)
  map_zero_left z := (reaPzer _ z).trans (by rw [edgPzer])
  map_one_left z := (reaPone _ z).trans (by rw [edgPone])

private noncomputable def edgCom1 (X : TopCat.{u}) (r : ℕ) :
    letI := edgRiIso r (TopCat.toSSet.obj X)
    (ContinuousMap.id |TopCat.toSSet.obj X|).Homotopy
      ((inv (edgRea r (TopCat.toSSet.obj X)) ≫
        SSet.toTop.map (edgAve (X := X) r)).hom) := by
  let S := TopCat.toSSet.obj X
  letI := edgRiIso r S
  let F := (((edgHom r S).symm.trans (edgRPri X r)).compContinuousMap
    (inv (edgRea r S)).hom)
  exact ⟨F.toContinuousMap, fun z => (F.apply_zero z).trans
    (ConcreteCategory.congr_hom (IsIso.inv_hom_id (edgRea r S)) z),
    F.apply_one⟩

private theorem edgCpsma {X : TopCat.{u}} {U V : Set X}
    (r : ℕ) (t : unitInterval) (z : |(smaSin U V : SSet.{u})|) :
    edgCom1 X r (t, SSet.toTop.map (smaSin U V).ι z) ∈
      Set.range (SSet.toTop.map (smaSin U V).ι) := by
  let S := TopCat.toSSet.obj X
  let L := (smaSin U V : SSet.{u})
  let f : L ⟶ S := (smaSin U V).ι
  letI := edgRiIso r S
  letI := edgRiIso r L
  let z' := inv (edgRea r L) z
  have e : inv (edgRea r S) (SSet.toTop.map f z) =
      SSet.toTop.map (edgMSSet r f) z' := edgRinat r f z
  change (((edgHom r S).symm).trans (edgRPri X r))
    (t, inv (edgRea r S) (SSet.toTop.map f z)) ∈ _
  rw [e, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact ⟨_, edgInat f r z' _ |>.symm⟩
  · change reaPri (edgPri r)
        (_, SSet.toTop.map (edgMSSet r f) z') ∈ Set.range (SSet.toTop.map f)
    rw [← reaPwRig1]
    change reaPri (edgSPri (U := U) (V := V) r ≫ f) (_, z') ∈ _
    rw [reaPcom]
    exact ⟨_, rfl⟩

private theorem reacigen {X : SSet.{u}} {K : Set |X|}
    (hK : IsCompact K) :
    ∃ (s : Set (SimplexCell X)) (_ : s.Finite),
      K ⊆ Set.range (SSet.toTop.map
        ((⨆ i : s, SSet.Subcomplex.ofSimplex i.val.2.val) : X.Subcomplex).ι) := by
  let s := reaCel '' K
  let L : X.Subcomplex := ⨆ i : s, SSet.Subcomplex.ofSimplex i.val.2.val
  refine ⟨s, realizationCell_finite_of_compact hK, ?_⟩
  intro z hz
  let w := realizationNormal z
  let i : s := ⟨reaCel z, ⟨z, hz, rfl⟩⟩
  have hw : w.2.1.val ∈ L.obj (op ⦋w.1⦌) := by
    change i.val.2.val ∈ L.obj (op ⦋i.val.1⦌)
    rw [CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨i, (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨𝟙 _, by simp⟩⟩
  refine ⟨reaSim (X := (L : SSet.{u})) (m := ⦋w.1⦌) ⟨w.2.1.val, hw⟩ w.2.2.val, ?_⟩
  erw [← reaSmap]
  exact reaONorreaNor z

private theorem smaSccom {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {K : Set |TopCat.toSSet.obj X|} (hK : IsCompact K) :
    ∃ H : C(unitInterval × |TopCat.toSSet.obj X|, |TopCat.toSSet.obj X|),
      (∀ z, H (0, z) = z) ∧
      (∀ z ∈ K, H (1, z) ∈ Set.range (SSet.toTop.map (smaSin U V).ι)) ∧
      (∀ t z, z ∈ Set.range (SSet.toTop.map (smaSin U V).ι) →
        H (t, z) ∈ Set.range (SSet.toTop.map (smaSin U V).ι)) := by
  obtain ⟨s, hs, hKs⟩ := reacigen hK
  letI : Finite s := hs
  obtain ⟨r, hr⟩ := edgAfgen hU hV hUV
    (fun i : s => i.val.1) (fun i => i.val.2.val)
  obtain ⟨a, ha⟩ := hr r le_rfl
  let L : (TopCat.toSSet.obj X).Subcomplex := ⨆ i : s, SSet.Subcomplex.ofSimplex i.val.2.val
  letI := edgRiIso r (L : SSet.{u})
  letI := edgRiIso r (TopCat.toSSet.obj X)
  refine ⟨(edgCom1 X r).toContinuousMap, (edgCom1 X r).apply_zero, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := hKs hz
    change _ ∈ Set.range (SSet.toTop.map (smaSin U V).ι)
    rw [show (edgCom1 X r).toContinuousMap (1, SSet.toTop.map L.ι v) =
        SSet.toTop.map (edgAve r)
          (inv (edgRea r (TopCat.toSSet.obj X)) (SSet.toTop.map L.ι v)) from
      (edgCom1 X r).apply_one _]
    rw [edgRinat, ← TopCat.comp_app, ← Functor.map_comp]
    change _ ≫ _ = _ at ha
    rw [← ha, Functor.map_comp, TopCat.comp_app]
    exact ⟨_, rfl⟩
  · rintro t _ ⟨z, rfl⟩
    exact edgCpsma r t z

private noncomputable def lifTEmb {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : Topology.IsEmbedding j) {T : Type*} [TopologicalSpace T] (f : C(T, Y))
    (hf : ∀ z, f z ∈ Set.range j) : C(T, X) :=
  (⟨hj.toHomeomorph.symm, hj.toHomeomorph.symm.continuous⟩ : C(Set.range j, X)).comp
    ⟨fun z => ⟨f z, hf z⟩, f.continuous.codRestrict hf⟩

private theorem lifTEapp {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : Topology.IsEmbedding j) {T : Type*} [TopologicalSpace T] (f : C(T, Y))
    (hf : ∀ z, f z ∈ Set.range j) (z : T) :
    j (lifTEmb j hj f hf z) = f z :=
  congrArg (fun k : Set.range j => k.val) (hj.toHomeomorph.apply_symm_apply ⟨f z, hf z⟩)

private abbrev ComCom {X Y : TopCat.{u}} (j : X ⟶ Y) : Prop :=
  ∀ K : Set Y, IsCompact K →
    ∃ H : C(unitInterval × Y, Y), (∀ z, H (0, z) = z) ∧
      (∀ z ∈ K, H (1, z) ∈ Set.range j) ∧
      (∀ t z, z ∈ Set.range j → H (t, z) ∈ Set.range j)

private noncomputable def comEMap {X Y : TopCat.{u}} {j : X ⟶ Y}
    (hj : Topology.IsEmbedding j) {T : Type*} [TopologicalSpace T] (f : C(T, Y))
    (H : C(unitInterval × Y, Y)) (h : ∀ z ∈ Set.range f, H (1, z) ∈ Set.range j) : C(T, X) :=
  lifTEmb j hj
    (H.comp ⟨fun z => (1, f z), continuous_const.prodMk f.continuous⟩)
    (fun z => h (f z) ⟨z, rfl⟩)

private theorem comEMapp {X Y : TopCat.{u}} {j : X ⟶ Y}
    (hj : Topology.IsEmbedding j) {T : Type*} [TopologicalSpace T] (f : C(T, Y))
    (H : C(unitInterval × Y, Y)) (h : ∀ z ∈ Set.range f, H (1, z) ∈ Set.range j) (z : T) :
    j (comEMap hj f H h z) = H (1, f z) :=
  lifTEapp j hj _ _ z

private noncomputable def comPat {X Y : TopCat.{u}} {j : X ⟶ Y}
    (hj : Topology.IsEmbedding j) (H : C(unitInterval × Y, Y)) (h₀ : ∀ z, H (0, z) = z)
    (hs : ∀ t z, z ∈ Set.range j → H (t, z) ∈ Set.range j) (x : X) :
    Σ y, {q : Path x y // ∀ t, j (q t) = H (t, j x)} := by
  let f : C(unitInterval, Y) := H.comp ⟨fun t => (t, j x), continuous_id.prodMk continuous_const⟩
  let F := lifTEmb j hj f (fun t => hs t _ ⟨x, rfl⟩)
  have hF (t : unitInterval) : j (F t) = H (t, j x) := lifTEapp j hj f _ t
  exact ⟨F 1, ⟨⟨F, hj.injective ((hF 0).trans (h₀ _)), rfl⟩, hF⟩⟩

private theorem compCMbij {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : Topology.IsEmbedding j) (hc : ComCom j) :
    Function.Bijective (patCMap j) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    obtain ⟨p⟩ : Joined (j x) (j y) := Quotient.exact h
    obtain ⟨H, h₀, h₁, hs⟩ := hc _ (isCompact_range p.continuous)
    obtain ⟨x', q, hq⟩ := comPat hj H h₀ hs x
    obtain ⟨y', r, hr⟩ := comPat hj H h₀ hs y
    let F := comEMap hj p.toContinuousMap H h₁
    let w : Path x' y' := ⟨F, hj.injective ((comEMapp hj p.toContinuousMap H h₁ 0).trans
      ((congrArg (fun z => H (1, z)) p.source).trans
        ((hq 1).symm.trans (congrArg j q.target)))),
      hj.injective ((comEMapp hj p.toContinuousMap H h₁ 1).trans
        ((congrArg (fun z => H (1, z)) p.target).trans
          ((hr 1).symm.trans (congrArg j r.target))))⟩
    exact Quotient.sound (show Joined x y from ⟨(q.trans w).trans r.symm⟩)
  · intro a
    refine Quotient.inductionOn a ?_
    intro y
    obtain ⟨H, h₀, h₁, _⟩ := hc {y} isCompact_singleton
    obtain ⟨x, hx⟩ := h₁ y (Set.mem_singleton y)
    let p : Path y (j x) :=
      ⟨H.comp ⟨fun t => (t, y), continuous_id.prodMk continuous_const⟩, h₀ y, hx.symm⟩
    exact ⟨ZerothHomotopy.mk x, Quotient.sound (show Joined (j x) y from ⟨p.symm⟩)⟩

private theorem comhGMsur {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : Topology.IsEmbedding j) (hc : ComCom j) (n : ℕ) (x : X) :
    Function.Surjective (homotopyGroupMap j.hom n x) := by
  intro b
  refine Quotient.inductionOn b ?_
  intro b
  obtain ⟨H, h₀, h₁, hs⟩ := hc _ (isCompact_range b.val.continuous)
  obtain ⟨y, q, hq⟩ := comPat hj H h₀ hs x
  let F := comEMap hj b.val H h₁
  let a : GenLoop (Fin n) X y :=
    ⟨F, fun z hz => hj.injective ((comEMapp hj b.val H h₁ z).trans
      ((congrArg (fun w => H (1, w)) (b.property z hz)).trans
        ((hq 1).symm.trans (congrArg j q.target))))⟩
  have ht : CubTra (q.map j.hom.continuous) b (mapBCub j a) := by
    let G : C(unitInterval × I^Fin n, Y) := H.comp ⟨fun z => (z.1, b z.2), continuous_fst.prodMk
      (b.val.continuous.comp continuous_snd)⟩
    exact ⟨⟨G, fun z => h₀ (b z), fun z => (comEMapp hj b.val H h₁ z).symm⟩,
      fun t z => (congrArg (fun w => H (t, w)) (b.property z.val z.property)).trans (hq t).symm⟩
  obtain ⟨a', ha'⟩ := (cubTCbij (n := n) q).surjective (Quotient.mk _ a)
  refine ⟨a', (cubTCbij (n := n) (q.map j.hom.continuous)).injective ?_⟩
  rw [cubTCapp ht]
  have hnat := congrFun (cubTCnat (n := n) j q) a'
  exact hnat.trans (congrArg (homotopyGroupMap j.hom n y) ha')

private theorem comhGMinj {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : Topology.IsEmbedding j) (hc : ComCom j) (n : ℕ) (x : X) :
    Function.Injective (homotopyGroupMap j.hom n x) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  obtain ⟨R⟩ : GenLoop.Homotopic (mapBCub j a) (mapBCub j b) := Quotient.exact h
  let f := R.toHomotopy.toContinuousMap
  obtain ⟨H, h₀, h₁, hs⟩ := hc _ (isCompact_range f.continuous)
  obtain ⟨y, q, hq⟩ := comPat hj H h₀ hs x
  let F := comEMap hj f H h₁
  have hF (z : unitInterval × I^Fin n) : j (F z) = H (1, R z) := comEMapp hj f H h₁ z
  have hside (t : unitInterval) (z : I^Fin n) (hz : z ∈ _root_.Cube.boundary (Fin n)) :
      F (t, z) = y := hj.injective ((hF _).trans
        ((congrArg (fun w => H (1, w)) ((R.eq_fst t hz).trans (congrArg j (a.property z hz)))).trans
          ((hq 1).symm.trans (congrArg j q.target))))
  let a' : GenLoop (Fin n) X y :=
    ⟨F.comp ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩, hside 0⟩
  let b' : GenLoop (Fin n) X y :=
    ⟨F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩, hside 1⟩
  have h' : GenLoop.Homotopic a' b' := ⟨⟨⟨F, fun _ => rfl, fun _ => rfl⟩,
    fun t z hz => (hside t z hz).trans (hside 0 z hz).symm⟩⟩
  have transport (d : GenLoop (Fin n) X x) (d' : GenLoop (Fin n) X y)
      (he : ∀ z, j (d' z) = H (1, j (d z))) : CubTra q d d' := by
    let g : C(unitInterval × I^Fin n, Y) := H.comp ⟨fun z => (z.1, j (d z.2)), continuous_fst.prodMk
      (j.hom.continuous.comp (d.val.continuous.comp continuous_snd))⟩
    let G := lifTEmb j hj g (fun z => hs z.1 _ ⟨d z.2, rfl⟩)
    have hG (z : unitInterval × I^Fin n) : j (G z) = H (z.1, j (d z.2)) :=
      lifTEapp j hj g _ z
    exact ⟨⟨G, fun z => hj.injective ((hG _).trans (h₀ _)),
      fun z => hj.injective ((hG _).trans (he z).symm)⟩,
      fun t z => hj.injective ((hG _).trans
        ((congrArg (fun w => H (t, j w)) (d.property z.val z.property)).trans (hq t).symm))⟩
  have ha := transport a a' (fun z => (hF _).trans (congrArg (fun w => H (1, w)) (R.apply_zero z)))
  have hb := transport b b' (fun z => (hF _).trans (congrArg (fun w => H (1, w)) (R.apply_one z)))
  apply (cubTCbij (n := n) q).injective
  rw [cubTCapp ha, cubTCapp hb]
  exact Quotient.sound h'

private theorem weaHEocCom {X Y : TopCat.{u}} (j : X ⟶ Y)
    (hj : Topology.IsEmbedding j) (hc : ComCom j) :
    IsWeakHomotopyEquivalence j.hom :=
  ⟨compCMbij j hj hc, fun n _ x =>
    ⟨comhGMinj j hj hc n x,
      comhGMsur j hj hc n x⟩⟩

private theorem weaHEsSin {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (smaSin U V).ι).hom :=
  weaHEocCom _ (realizationMap_isClosedEmbedding _).isEmbedding
    (fun _ hK => smaSccom hU hV hUV hK)

private theorem reaPfst {X Y : SSet.{u}} (f : X ⟶ Y)
    (t : unitInterval) (z : |X|) : reaPri (fst X Δ[1] ≫ f) (t, z) = SSet.toTop.map f z := by
  rw [reaPcom]
  exact congrArg Prod.fst (reaPIrig X (z, reaInt t)) |>
    congrArg (fun y => SSet.toTop.map f y)

private theorem reawHEosSRet {X Y : SSet.{u}}
    (i : X ⟶ Y) (r : Y ⟶ X) (hri : i ≫ r = 𝟙 X) (H : Y ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 Y) (h₁ : SSet.ι₁ ≫ H = r ≫ i)
    (hfix : i ▷ Δ[1] ≫ H = fst _ _ ≫ i) :
    IsWeakHomotopyEquivalence (SSet.toTop.map i).hom := by
  refine weaHEosRet (SSet.toTop.map i) (SSet.toTop.map r)
    (fun x => ?_) ((reaPri H).comp ⟨Prod.swap, continuous_swap⟩) ?_ ?_ ?_
  · have e : SSet.toTop.map i ≫ SSet.toTop.map r = 𝟙 (SSet.toTop.obj X) := by
      rw [← CategoryTheory.Functor.map_comp, hri, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom e x
  · intro y
    change reaPri H (0, y) = y
    rw [reaPzer, h₀, CategoryTheory.Functor.map_id]
    rfl
  · intro y
    change reaPri H (1, y) = _
    rw [reaPone, h₁, CategoryTheory.Functor.map_comp]
    rfl
  · intro x t
    change reaPri H (t, SSet.toTop.map i x) = _
    rw [← reaPwRig1, hfix, reaPfst]

private theorem reawHEormon {E B : SSet.{u}}
    (q : E ⟶ B) (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    IsWeakHomotopyEquivalence (SSet.toTop.map q).hom := by
  haveI : Mono (initial.to B) := by
    let h := SSet.Subcomplex.isInitialBot (X := B)
    have e : initial.to B = (initialIsInitial.uniqueUpToIso h).hom ≫ (⊥ : B.Subcomplex).ι :=
      initialIsInitial.hom_ext _ _
    rw [e]
    infer_instance
  letI := hq (initial.to B) (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to E) (initial.to B) q (𝟙 B) := ⟨initialIsInitial.hom_ext _ _⟩
  let i := sq.lift
  have hi : i ≫ q = 𝟙 B := sq.fac_right
  let S : E.Subcomplex := SSet.Subcomplex.range i
  let j : B ⟶ (S : SSet) := Subfunctor.toRange i
  have hj : j ≫ S.ι = i := rfl
  have hS : S.ι ≫ 𝟙 E = S.ι ≫ (q ≫ i) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, hx⟩ := z.property
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hi m) x
    change q.app m (i.app m x) = x at e
    change z.val = i.app m (q.app m z.val)
    rw [← hx, e]
  letI := hq (S.unionProd ∂Δ[1]).ι (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨H, h₀, h₁, hfix, _⟩ := filRPOLif hS (by simp [hi] :
    (𝟙 E) ≫ q = (q ≫ i) ≫ q)
  have hiH : i ▷ Δ[1] ≫ H = fst _ _ ≫ i := by
    rw [← hj, comp_whiskerRight_assoc, hfix, Category.comp_id, whiskerRight_fst_assoc]
  apply weaHEcpre (SSet.toTop.map i)
  · rw [← CategoryTheory.Functor.map_comp, hi, CategoryTheory.Functor.map_id]
    exact weaHEosRet (𝟙 _) (𝟙 _) (fun _ => rfl)
      ContinuousMap.fst (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · exact reawHEosSRet i q hi H h₀ h₁ hiH

private theorem reasMwHEqu {X Y : TopCat.{u}} (p : X ⟶ Y)
    (hp : IsWeakHomotopyEquivalence p.hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (TopCat.toSSet.map p)).hom := by
  have h₀ := sinMPCret p
  obtain ⟨H, hstart, hend, hfix, hsection⟩ := h₀
  have hi := reawHEosSRet
    (TopCat.toSSet.map (mapPCon p)) (TopCat.toSSet.map (mapPSou p)) hsection
    H hstart hend hfix
  have he := reawHEormon
    (TopCat.toSSet.map (mapPEva p)) (by
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact sinMPEbLif p hp n)
  have h := weaHEcom _ _ hi he
  rwa [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp] at h

private abbrev simCub : ℕ → SSet.{u} := Nat.rec Δ[0] (fun _ X => X ⊗ Δ[1])

private noncomputable def cubRea : (n : ℕ) → |simCub.{u} n| ≃ₜ (I^Fin n) := fun n => match n with
  | 0 => by
    let e := SimplexCategory.toTopHomeo.{u} ⦋0⦌
    refine { toFun := fun _ i => Fin.elim0 i
             invFun := fun _ => e.symm (stdSimplex.vertex 0)
             left_inv := ?_, right_inv := fun _ => Subsingleton.elim _ _
             continuous_toFun := continuous_const, continuous_invFun := continuous_const }
    intro z
    apply e.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    funext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change 1 = (e z).val 0
    have h := stdSimplex.sum_eq_one (e z)
    change (∑ i : Fin 1, (e z).val i) = 1 at h
    rw [Fin.sum_univ_one] at h
    exact h.symm
  | n + 1 => (realizationSimplexProductHomeomorph 1 (simCub n)).trans
    ((Homeomorph.prodCongr (cubRea n) (reaInt.{u}).symm).trans
      ((Homeomorph.prodComm _ _).trans (cubSFir n).symm))

private theorem cubRsuc (n : ℕ) (z : |simCub.{u} (n + 1)|) :
    cubSFir n (cubRea (n + 1) z) =
      ((reaInt.{u}).symm (reaPro z).2,
        cubRea n (reaPro z).1) :=
  (cubSFir n).apply_symm_apply _

private theorem cubRι (n : ℕ) (z : |simCub.{u} n|) :
    cubSFir n (cubRea (n + 1)
      (SSet.toTop.map (SSet.ι₀ : simCub n ⟶ simCub (n + 1)) z)) =
      (0, cubRea n z) := by
  erw [cubRsuc, reaPι, Homeomorph.symm_apply_apply]

private theorem cubRι1 (n : ℕ) (z : |simCub.{u} n|) :
    cubSFir n (cubRea (n + 1)
      (SSet.toTop.map (SSet.ι₁ : simCub n ⟶ simCub (n + 1)) z)) =
      (1, cubRea n z) := by
  erw [cubRsuc, reaPι1, Homeomorph.symm_apply_apply]

private theorem cubRwRig {n m : ℕ}
    (a : simCub.{u} n ⟶ simCub m) (z : |simCub.{u} (n + 1)|) :
    cubSFir m (cubRea (m + 1) (SSet.toTop.map (a ▷ Δ[1]) z)) =
      ((reaInt.{u}).symm (reaPro z).2,
        cubRea m (SSet.toTop.map a (reaPro z).1)) := by
  erw [cubRsuc, reaPwRig]

private theorem cubbhfac (n : ℕ) (z : I^Fin (n + 1))
    (hz : z ∈ _root_.Cube.boundary (Fin (n + 1))) :
    ∃ (a : simCub.{u} n ⟶ simCub (n + 1)) (v : |simCub.{u} n|),
      z = cubRea (n + 1) (SSet.toTop.map a v) ∧
      ∀ w, cubRea (n + 1) (SSet.toTop.map a w) ∈ _root_.Cube.boundary (Fin (n + 1)) := by
  induction n with
  | zero =>
    rcases (cubSFbou z).mpr hz with h | h | ⟨i, _⟩
    · refine ⟨SSet.ι₀, (cubRea 0).symm (cubSFir 0 z).2, ?_, fun w => ?_⟩
      · apply (cubSFir 0).injective
        erw [cubRι, Homeomorph.apply_symm_apply]
        exact Prod.ext h rfl
      · exact (cubSFbou _).mp (Or.inl (congrArg Prod.fst (cubRι 0 w)))
    · refine ⟨SSet.ι₁, (cubRea 0).symm (cubSFir 0 z).2, ?_, fun w => ?_⟩
      · apply (cubSFir 0).injective
        erw [cubRι1, Homeomorph.apply_symm_apply]
        exact Prod.ext h rfl
      · exact (cubSFbou _).mp (Or.inr (Or.inl (congrArg Prod.fst (cubRι1 0 w))))
    · exact Fin.elim0 i
  | succ n ih =>
    let p := cubSFir (n + 1) z
    rcases (cubSFbou z).mpr hz with h | h | h
    · refine ⟨SSet.ι₀, (cubRea (n + 1)).symm p.2, ?_, fun w => ?_⟩
      · apply (cubSFir (n + 1)).injective
        erw [cubRι, Homeomorph.apply_symm_apply]
        exact Prod.ext h rfl
      · exact (cubSFbou _).mp (Or.inl (congrArg Prod.fst (cubRι (n + 1) w)))
    · refine ⟨SSet.ι₁, (cubRea (n + 1)).symm p.2, ?_, fun w => ?_⟩
      · apply (cubSFir (n + 1)).injective
        erw [cubRι1, Homeomorph.apply_symm_apply]
        exact Prod.ext h rfl
      · exact (cubSFbou _).mp (Or.inr (Or.inl (congrArg Prod.fst (cubRι1 (n + 1) w))))
    · obtain ⟨a, v, hv, ha⟩ := ih p.2 h
      let V := reaPInv (simCub n) (v, reaInt p.1)
      refine ⟨a ▷ Δ[1], V, ?_, fun w => ?_⟩
      · apply (cubSFir (n + 1)).injective
        erw [cubRwRig, reaPIrig,
          Homeomorph.symm_apply_apply]
        exact Prod.ext rfl hv
      · apply (cubSFbou _).mp
        erw [cubRwRig]
        exact Or.inr (Or.inr (ha _))

private noncomputable def sinRLif {A : SSet.{u}} {X : TopCat.{u}}
    (f : |A| ⟶ X) : |A| ⟶ |TopCat.toSSet.obj X| :=
  SSet.toTop.map ((sSetTopAdj.homEquiv A X) f)

private theorem sinRLpre {A B : SSet.{u}} {X : TopCat.{u}}
    (a : A ⟶ B) (f : |B| ⟶ X) :
    sinRLif (SSet.toTop.map a ≫ f) =
      SSet.toTop.map a ≫ sinRLif f := by
  rw [sinRLif, sSetTopAdj.homEquiv_naturality_left, Functor.map_comp]
  rfl

private theorem sinRLpos {A : SSet.{u}} {X Y : TopCat.{u}}
    (f : |A| ⟶ X) (g : X ⟶ Y) :
    sinRLif (f ≫ g) =
      sinRLif f ≫ SSet.toTop.map (TopCat.toSSet.map g) := by
  rw [sinRLif, sSetTopAdj.homEquiv_naturality_right, Functor.map_comp]
  rfl

private theorem sinRLcou {A : SSet.{u}} {X : TopCat.{u}}
    (f : |A| ⟶ X) : sinRLif f ≫ sSetTopAdj.counit.app X = f :=
  by
    have h := (sSetTopAdj.homEquiv A X).symm_apply_apply f
    rw [Adjunction.homEquiv_counit] at h
    exact h

private noncomputable def sinRVer {X : TopCat.{u}} (x : X) :
    |TopCat.toSSet.obj X| :=
  sinRLif (A := simCub 0)
    (TopCat.ofHom (ContinuousMap.const _ x)) ((cubRea 0).symm (fun i => Fin.elim0 i))

private theorem sinRLcon {A : SSet.{u}} {X : TopCat.{u}} (x : X) (z : |A|) :
    sinRLif (A := A) (TopCat.ofHom (ContinuousMap.const _ x)) z =
      sinRVer x := by
  let a : A ⟶ simCub 0 := SSet.stdSimplex.isTerminalObj₀.from A
  have e : (TopCat.ofHom (ContinuousMap.const (|A|) x)) =
      SSet.toTop.map a ≫ TopCat.ofHom (ContinuousMap.const (|simCub 0|) x) := rfl
  rw [e, sinRLpre]
  apply congrArg (fun w => sinRLif (A := simCub 0)
    (TopCat.ofHom (ContinuousMap.const _ x)) w)
  apply (cubRea 0).injective
  exact Subsingleton.elim _ _

private noncomputable def sinCSec {X : TopCat.{u}} {n : ℕ} (f : C(I^Fin n, X)) :
    C(I^Fin n, |TopCat.toSSet.obj X|) :=
  let e := cubRea.{u} n
  (sinRLif (A := simCub n) (TopCat.ofHom (f.comp ⟨e, e.continuous⟩))).hom.comp
    ⟨e.symm, e.symm.continuous⟩

private theorem sinCSbou {X : TopCat.{u}} {n : ℕ}
    (f : C(I^Fin n, X)) (x : X) (hf : ∀ z ∈ _root_.Cube.boundary (Fin n), f z = x)
    (z : I^Fin n) (hz : z ∈ _root_.Cube.boundary (Fin n)) :
    sinCSec f z = sinRVer x := by
  cases n with
  | zero =>
    obtain ⟨i, _⟩ := hz
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨a, w, rfl, ha⟩ := cubbhfac n z hz
    let e := cubRea.{u} (n + 1)
    let F : |simCub.{u} (n + 1)| ⟶ X := TopCat.ofHom (f.comp ⟨e, e.continuous⟩)
    change sinRLif F (e.symm (e (SSet.toTop.map a w))) = _
    rw [Homeomorph.symm_apply_apply]
    have he : SSet.toTop.map a ≫ F = TopCat.ofHom (ContinuousMap.const _ x) :=
      ConcreteCategory.hom_ext _ _ fun v => hf _ (ha v)
    exact (ConcreteCategory.congr_hom (sinRLpre a F) w).symm.trans
      ((congrArg (fun p => sinRLif p w) he).trans (sinRLcon x w))

private theorem sinCScou {X : TopCat.{u}} {n : ℕ} (f : C(I^Fin n, X))
    (z : I^Fin n) : sSetTopAdj.counit.app X (sinCSec f z) = f z := by
  let e := cubRea.{u} n
  exact (ConcreteCategory.congr_hom
    (sinRLcou (A := simCub n)
      (TopCat.ofHom (f.comp ⟨e, e.continuous⟩))) (e.symm z)).trans
    (congrArg f (e.apply_symm_apply z))

private theorem sinRVcou {X : TopCat.{u}} (x : X) :
    sSetTopAdj.counit.app X (sinRVer x) = x :=
  sinCScou (ContinuousMap.const (I^Fin 0) x) (fun i => Fin.elim0 i)

private theorem sinCSpos {X Y : TopCat.{u}} {n : ℕ}
    (f : C(I^Fin n, X)) (p : X ⟶ Y) (z : I^Fin n) :
    sinCSec (p.hom.comp f) z =
      SSet.toTop.map (TopCat.toSSet.map p) (sinCSec f z) := by
  let e := cubRea.{u} n
  exact ConcreteCategory.congr_hom
    (sinRLpos (A := simCub n)
      (TopCat.ofHom (f.comp ⟨e, e.continuous⟩)) p) (e.symm z)

private theorem sinRVnat {X Y : TopCat.{u}} (p : X ⟶ Y) (x : X) :
    SSet.toTop.map (TopCat.toSSet.map p) (sinRVer x) =
      sinRVer (p x) :=
  (sinCSpos (ContinuousMap.const (I^Fin 0) x) p
    (fun i => Fin.elim0 i)).symm

private noncomputable def sinCHom {X : TopCat.{u}} {n : ℕ}
    (H : C(unitInterval × I^Fin n, X)) : C(unitInterval × I^Fin n, |TopCat.toSSet.obj X|) :=
  (sinCSec (H.comp ⟨cubSFir n, (cubSFir n).continuous⟩)).comp
    ⟨(cubSFir n).symm, (cubSFir n).symm.continuous⟩

private theorem sinCHend {X : TopCat.{u}} {n : ℕ}
    (H : C(unitInterval × I^Fin n, X)) (t : unitInterval)
    (a : simCub.{u} n ⟶ simCub (n + 1))
    (ha : ∀ w, cubSFir n (cubRea (n + 1) (SSet.toTop.map a w)) =
      (t, cubRea n w)) (z : I^Fin n) :
    sinCHom H (t, z) =
      sinCSec (H.comp ⟨fun w => (t, w), continuous_const.prodMk continuous_id⟩) z := by
  let e := cubRea.{u} n
  let E := cubRea.{u} (n + 1)
  let s := cubSFir n
  let F : |simCub.{u} (n + 1)| ⟶ X :=
    TopCat.ofHom (H.comp ⟨fun w => s (E w), s.continuous.comp E.continuous⟩)
  have hw : E.symm (s.symm (t, z)) = SSet.toTop.map a (e.symm z) := by
    apply E.injective
    apply s.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, ha, Homeomorph.apply_symm_apply]
  change sinRLif F (E.symm (s.symm (t, z))) = _
  rw [hw]
  have he : SSet.toTop.map a ≫ F = TopCat.ofHom
      (H.comp ⟨fun w => (t, e w), continuous_const.prodMk e.continuous⟩) :=
    ConcreteCategory.hom_ext _ _ fun w => congrArg H (ha w)
  exact (ConcreteCategory.congr_hom (sinRLpre a F) (e.symm z)).symm.trans
    (congrArg (fun p => sinRLif p (e.symm z)) he)

private theorem sinCHwal {X : TopCat.{u}} {n : ℕ}
    (H : C(unitInterval × I^Fin n, X)) (x : X)
    (h : ∀ t z, z ∈ _root_.Cube.boundary (Fin n) → H (t, z) = x)
    (t : unitInterval) (z : I^Fin n) (hz : z ∈ _root_.Cube.boundary (Fin n)) :
    sinCHom H (t, z) = sinRVer x := by
  cases n with
  | zero =>
    obtain ⟨i, _⟩ := hz
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨a, v, rfl, ha⟩ := cubbhfac n z hz
    let s := cubSFir (n + 1)
    let E := cubRea.{u} (n + 2)
    let e := cubRea.{u} (n + 1)
    let f : simCub.{u} (n + 1) ⟶ simCub (n + 2) := a ▷ Δ[1]
    let V : |simCub.{u} (n + 1)| :=
      reaPInv (simCub n) (v, reaInt t)
    let F : |simCub.{u} (n + 2)| ⟶ X :=
      TopCat.ofHom (H.comp ⟨fun w => s (E w), s.continuous.comp E.continuous⟩)
    have hw : E.symm (s.symm (t, e (SSet.toTop.map a v))) = SSet.toTop.map f V := by
      apply E.injective
      apply s.injective
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      change (t, e (SSet.toTop.map a v)) = s (E (SSet.toTop.map (a ▷ Δ[1]) V))
      erw [cubRwRig]
      dsimp only [V]
      rw [reaPIrig, Homeomorph.symm_apply_apply]
    change sinRLif F (E.symm (s.symm (t, e (SSet.toTop.map a v)))) = _
    rw [hw]
    have he : SSet.toTop.map f ≫ F = TopCat.ofHom (ContinuousMap.const _ x) := by
      apply ConcreteCategory.hom_ext
      intro w
      change H (s (E (SSet.toTop.map (a ▷ Δ[1]) w))) = x
      erw [cubRwRig]
      exact h _ _ (ha _)
    exact (ConcreteCategory.congr_hom (sinRLpre f F) V).symm.trans
      ((congrArg (fun p => sinRLif p V) he).trans (sinRLcon x V))

private noncomputable def sinCShRel {X : TopCat.{u}} {n : ℕ}
    {f g : C(I^Fin n, X)} (x : X) (hf : ∀ z ∈ _root_.Cube.boundary (Fin n), f z = x)
    (H : f.HomotopyRel g (_root_.Cube.boundary (Fin n))) :
    (sinCSec f).HomotopyRel (sinCSec g) (_root_.Cube.boundary (Fin n)) := by
  let K := H.toHomotopy.toContinuousMap
  refine ⟨⟨sinCHom K, ?_, ?_⟩, ?_⟩
  · intro z
    change sinCHom K (0, z) = _
    erw [sinCHend K 0 SSet.ι₀ (cubRι n)]
    have e : K.comp ⟨fun w => (0, w), continuous_const.prodMk continuous_id⟩ = f :=
      ContinuousMap.ext H.apply_zero
    rw [e]
  · intro z
    change sinCHom K (1, z) = _
    erw [sinCHend K 1 SSet.ι₁ (cubRι1 n)]
    have e : K.comp ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩ = g :=
      ContinuousMap.ext H.apply_one
    rw [e]
  · intro t z hz
    exact (sinCHwal K x (fun t z hz => (H.eq_fst t hz).trans (hf z hz)) t z hz).trans
      (sinCSbou f x hf z hz).symm

private theorem sinRVjoi {X : TopCat.{u}} {x y : X} (p : Path x y) :
    Joined (sinRVer x) (sinRVer y) := by
  let z : I^Fin 0 := fun i => i.elim0
  let H : C(unitInterval × I^Fin 0, X) := p.toContinuousMap.comp ContinuousMap.fst
  let K := sinCHom H
  refine ⟨⟨K.comp ⟨fun t => (t, z), continuous_id.prodMk continuous_const⟩, ?_, ?_⟩⟩
  · change K (0, z) = _
    erw [sinCHend H 0 SSet.ι₀ (cubRι 0)]
    have e : H.comp ⟨fun w => (0, w), continuous_const.prodMk continuous_id⟩ =
        ContinuousMap.const _ x := ContinuousMap.ext fun _ => p.source
    rw [e]
    rfl
  · change K (1, z) = _
    erw [sinCHend H 1 SSet.ι₁ (cubRι1 0)]
    have e : H.comp ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩ =
        ContinuousMap.const _ y := ContinuousMap.ext fun _ => p.target
    rw [e]
    rfl

private theorem reasMrpCom {X Y : TopCat.{u}} (p : X ⟶ Y)
    (h : Function.Bijective (patCMap (SSet.toTop.map (TopCat.toSSet.map p)))) :
    Function.Bijective (patCMap p) := by
  let q := SSet.toTop.map (TopCat.toSSet.map p)
  let eX := sSetTopAdj.counit.app X
  let eY := sSetTopAdj.counit.app Y
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hab
    obtain ⟨P⟩ : Joined (p x) (p y) := Quotient.exact hab
    have e : ZerothHomotopy.mk (sinRVer x) =
        ZerothHomotopy.mk (sinRVer y) := h.injective (by
      change ZerothHomotopy.mk (q (sinRVer x)) =
        ZerothHomotopy.mk (q (sinRVer y))
      rw [sinRVnat, sinRVnat]
      exact Quotient.sound (sinRVjoi P))
    obtain ⟨Q⟩ : Joined (sinRVer x) (sinRVer y) :=
      Quotient.exact e
    exact ZerothHomotopy.sound ⟨eX.hom.comp Q.toContinuousMap,
      (congrArg eX Q.source).trans (sinRVcou x),
      (congrArg eX Q.target).trans (sinRVcou y)⟩
  · intro b
    refine Quotient.inductionOn b ?_
    intro y
    obtain ⟨a, ha⟩ := h.surjective (ZerothHomotopy.mk (sinRVer y))
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨P⟩ : Joined (q x) (sinRVer y) := Quotient.exact ha
    have hn : eY (q x) = p (eX x) :=
      ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality p) x
    exact ⟨ZerothHomotopy.mk (eX x), ZerothHomotopy.sound
      ⟨eY.hom.comp P.toContinuousMap,
        (congrArg eY P.source).trans hn,
        (congrArg eY P.target).trans (sinRVcou y)⟩⟩

private def homRpos {T U V : Type*} [TopologicalSpace T]
    [TopologicalSpace U] [TopologicalSpace V] {a b : C(T, U)} {S : Set T}
    (H : a.HomotopyRel b S) (e : C(U, V)) :
    (e.comp a).HomotopyRel (e.comp b) S :=
  ⟨⟨e.comp H.toHomotopy.toContinuousMap, fun z => congrArg e (H.apply_zero z),
    fun z => congrArg e (H.apply_one z)⟩, fun t _ hz => congrArg e (H.eq_fst t hz)⟩

private theorem reasMrhGro {X Y : TopCat.{u}} (p : X ⟶ Y)
    (n : ℕ) (x : X)
    (h : Function.Bijective (homotopyGroupMap (SSet.toTop.map (TopCat.toSSet.map p)).hom n
      (sinRVer x))) :
    Function.Bijective (homotopyGroupMap p.hom n x) := by
  let q := SSet.toTop.map (TopCat.toSSet.map p)
  let eX := sSetTopAdj.counit.app X
  let eY := sSetTopAdj.counit.app Y
  have hn (w : |TopCat.toSSet.obj X|) : eY (q w) = p (eX w) :=
    ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality p) w
  have hv : q (sinRVer x) = sinRVer (p x) :=
    sinRVnat p x
  let lift (a : GenLoop (Fin n) X x) : GenLoop (Fin n) |TopCat.toSSet.obj X| (sinRVer x) :=
    ⟨sinCSec a.val, fun z hz => sinCSbou a.val x a.property z hz⟩
  let lower (a : GenLoop (Fin n) |TopCat.toSSet.obj X| (sinRVer x)) :
      GenLoop (Fin n) X x :=
    ⟨eX.hom.comp a.val, fun z hz => (congrArg eX (a.property z hz)).trans
      (sinRVcou x)⟩
  constructor
  · intro A B
    refine Quotient.inductionOn₂ A B ?_
    intro a b hab
    obtain ⟨H⟩ : GenLoop.Homotopic (mapBCub p a) (mapBCub p b) := Quotient.exact hab
    have hl (c : GenLoop (Fin n) X x) :
        sinCSec (p.hom.comp c.val) = (mapBCub q (lift c)).val :=
      ContinuousMap.ext (sinCSpos c.val p)
    have H' := sinCShRel (p x) (mapBCub p a).property H
    change (sinCSec (p.hom.comp a.val)).HomotopyRel
      (sinCSec (p.hom.comp b.val)) _ at H'
    rw [hl a, hl b] at H'
    have eq : Quotient.mk _ (lift a) = Quotient.mk _ (lift b) :=
      h.injective (Quotient.sound ⟨H'⟩)
    obtain ⟨K⟩ : GenLoop.Homotopic (lift a) (lift b) := Quotient.exact eq
    have K' := homRpos K eX.hom
    have he (c : GenLoop (Fin n) X x) : eX.hom.comp (lift c).val = c.val :=
      ContinuousMap.ext (sinCScou c.val)
    rw [he a, he b] at K'
    exact Quotient.sound ⟨K'⟩
  · intro B
    refine Quotient.inductionOn B ?_
    intro b
    let b' : GenLoop (Fin n) |TopCat.toSSet.obj Y| (q (sinRVer x)) :=
      ⟨sinCSec b.val, fun z hz =>
        (sinCSbou b.val (p x) b.property z hz).trans hv.symm⟩
    obtain ⟨A, hA⟩ := h.surjective (Quotient.mk _ b')
    obtain ⟨a, rfl⟩ := Quotient.exists_rep A
    obtain ⟨K⟩ : GenLoop.Homotopic (mapBCub q a) b' := Quotient.exact hA
    have H := homRpos K eY.hom
    have h₀ : eY.hom.comp (mapBCub q a).val = (mapBCub p (lower a)).val :=
      ContinuousMap.ext fun z => hn (a z)
    have h₁ : eY.hom.comp b'.val = b.val :=
      ContinuousMap.ext (sinCScou b.val)
    rw [h₀, h₁] at H
    exact ⟨Quotient.mk _ (lower a), Quotient.sound ⟨H⟩⟩

private theorem realized_singularMap_reflects_weakHomotopyEquivalence {X Y : TopCat.{u}} (p : X ⟶ Y)
    (h : IsWeakHomotopyEquivalence (SSet.toTop.map (TopCat.toSSet.map p)).hom) :
    IsWeakHomotopyEquivalence p.hom :=
  ⟨reasMrpCom p h.1, fun n hn x =>
    reasMrhGro p n x (h.2 n hn (sinRVer x))⟩

private theorem reaMsRet {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] (hi : IsWeakHomotopyEquivalence (SSet.toTop.map i).hom) :
    let j := SSet.toTop.map i
    ∃ (r : |B| ⟶ |A|) (H : C(|B| × I, |B|)),
      (∀ x, r (j x) = x) ∧ (∀ y, H (y, 0) = y) ∧
      (∀ y, H (y, 1) = j (r y)) ∧ ∀ x t, H (j x, t) = j x := by
  let j := SSet.toTop.map i
  let p := mapPEva j
  let c := mapPCon j
  have hc : c ≫ p = j := rfl
  have hl : (MorphismProperty.monomorphisms SSet.{u}).rlp (TopCat.toSSet.map p) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact sinMPEbLif j hi n
  letI := (sSetTopAdj.hasLiftingProperty_iff i p).mpr
    (hl i (MorphismProperty.monomorphisms.infer_property _))
  let sq : CommSq c j p (𝟙 |B|) := ⟨by rw [hc, Category.comp_id]⟩
  let l := sq.lift
  let r := l ≫ mapPSou j
  let H : C(|B| × I, |B|) :=
    (mapPPri j).hom.comp ⟨fun z => (l z.1, ULift.up z.2),
      (l.hom.continuous.comp continuous_fst).prodMk (continuous_uliftUp.comp continuous_snd)⟩
  have hL (x : |A|) : l (j x) = c x := ConcreteCategory.congr_hom sq.fac_left x
  refine ⟨r, H, ?_, ?_, ?_, ?_⟩
  · intro x
    change mapPSou j (l (j x)) = x
    rw [hL]
    rfl
  · intro y
    exact ConcreteCategory.congr_hom sq.fac_right y
  · intro y
    exact (l y).property
  · intro x t
    change (l (j x)).val.2 t = j x
    rw [hL]
    rfl

private theorem weaRpOMon {A B C D : SSet.{u}}
    {i : A ⟶ B} [Mono i] {f : A ⟶ C} {g : B ⟶ D} {k : C ⟶ D}
    (sq : IsPushout i f g k) (hi : IsWeakHomotopyEquivalence (SSet.toTop.map i).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map k).hom := by
  obtain ⟨r, H, hr, H₀, H₁, Hfix⟩ := reaMsRet i hi
  let F := SSet.toTop
  let T := TopCat.of C(I, |D|)
  let hp := sq.map F
  have e : F.map i ≫ r ≫ F.map f = F.map f :=
    ConcreteCategory.hom_ext _ _ fun x => congrArg (F.map f) (hr x)
  let R := hp.desc (r ≫ F.map f) (𝟙 |C|) (e.trans (Category.comp_id _).symm)
  have hgR : F.map g ≫ R = r ≫ F.map f := hp.inl_desc _ _ _
  have hkR : F.map k ≫ R = 𝟙 _ := hp.inr_desc _ _ _
  let b : |B| ⟶ T := TopCat.ofHom ((F.map g).hom.comp H).curry
  let c : |C| ⟶ T := TopCat.ofHom (((F.map k).hom.comp
    (ContinuousMap.fst : C(|C| × I, |C|))).curry)
  have hbc : F.map i ≫ b = F.map f ≫ c := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ContinuousMap.ext
    intro t
    change F.map g (H (F.map i x, t)) = F.map k (F.map f x)
    rw [Hfix]
    exact ConcreteCategory.congr_hom hp.w x
  let L := hp.desc b c hbc
  have hgL (x : |B|) : L (F.map g x) = b x :=
    ConcreteCategory.congr_hom (hp.inl_desc b c hbc) x
  have hkL (x : |C|) : L (F.map k x) = c x :=
    ConcreteCategory.congr_hom (hp.inr_desc b c hbc) x
  let K := L.hom.uncurry
  refine weaHEosRet (F.map k) R
    (ConcreteCategory.congr_hom hkR) K ?_ ?_ ?_
  · have hK : (TopCat.ofHom (K.comp ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩) :
        |D| ⟶ |D|) = 𝟙 _ := by
      apply hp.hom_ext
      · exact ConcreteCategory.hom_ext _ _ fun x =>
          (DFunLike.congr_fun (hgL x) 0).trans (congrArg (F.map g) (H₀ x))
      · exact ConcreteCategory.hom_ext _ _ fun x => DFunLike.congr_fun (hkL x) 0
    exact ConcreteCategory.congr_hom hK
  · have hK : (TopCat.ofHom (K.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩) :
        |D| ⟶ |D|) = R ≫ F.map k := by
      apply hp.hom_ext
      · apply ConcreteCategory.hom_ext
        intro x
        change L (F.map g x) 1 = F.map k (R (F.map g x))
        rw [hgL]
        change F.map g (H (x, 1)) = F.map k (R (F.map g x))
        rw [H₁]
        exact (ConcreteCategory.congr_hom hp.w (r x)).trans
          (congrArg (F.map k) (ConcreteCategory.congr_hom hgR x).symm)
      · exact ConcreteCategory.hom_ext _ _ fun x =>
          (DFunLike.congr_fun (hkL x) 1).trans
            (congrArg (F.map k) (ConcreteCategory.congr_hom hkR x).symm)
    exact ConcreteCategory.congr_hom hK
  · intro x t
    exact DFunLike.congr_fun (hkL x) t

private theorem weaRcom {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsWeakHomotopyEquivalence (SSet.toTop.map f).hom)
    (hg : IsWeakHomotopyEquivalence (SSet.toTop.map g).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (f ≫ g)).hom := by
  rw [Functor.map_comp]
  exact weaHEcom _ _ hf hg

private theorem weaRcpre {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : IsWeakHomotopyEquivalence (SSet.toTop.map (f ≫ g)).hom)
    (hf : IsWeakHomotopyEquivalence (SSet.toTop.map f).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map g).hom := by
  rw [Functor.map_comp] at hfg
  exact weaHEcpre _ _ hfg hf

private theorem weaRcpos {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : IsWeakHomotopyEquivalence (SSet.toTop.map (f ≫ g)).hom)
    (hg : IsWeakHomotopyEquivalence (SSet.toTop.map g).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map f).hom := by
  rw [Functor.map_comp] at hfg
  exact weaHEcpos _ _ hfg hg

private theorem weaRoiso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    IsWeakHomotopyEquivalence (SSet.toTop.map f).hom := by
  let i := SSet.toTop.map f
  let r := inv i
  exact weaHEosRet i r
    (ConcreteCategory.congr_hom (IsIso.hom_inv_id i)) ContinuousMap.fst (fun _ => rfl)
    (fun x => (ConcreteCategory.congr_hom (IsIso.inv_hom_id i) x).symm) (fun _ _ => rfl)

private theorem weaRbS {X : SSet.{u}} {A B C D : X.Subcomplex}
    (sq : SSet.Subcomplex.BicartSq A B C D)
    (h : IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₁₂)).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₃₄)).hom :=
  weaRpOMon sq.isPushout h

private theorem weaRsinc {X : SSet.{u}} {P Q U V : X.Subcomplex}
    (p : P ≤ U) (q : Q ≤ V) (inter : U ⊓ Q = P ⊓ Q)
    (hp : IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE p)).hom)
    (hq : IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE q)).hom)
    (hi : IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE
      (inf_le_inf p q))).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE
      (sup_le_sup p q))).hom := by
  let W := U ⊓ V
  let s₁ : SSet.Subcomplex.BicartSq P U (P ⊔ Q) (U ⊔ Q) :=
    ⟨by rw [← sup_assoc, sup_eq_left.mpr p], by
      ext m x
      change (_ ∧ (_ ∨ _)) ↔ _
      have h := (congrArg (fun K : X.Subcomplex => K.obj m) inter : _)
      have hi : (x ∈ U.obj m ∧ x ∈ Q.obj m) ↔ (x ∈ P.obj m ∧ x ∈ Q.obj m) :=
        Iff.of_eq (congrArg (fun K : Set (X.obj m) => x ∈ K) h)
      exact ⟨fun ⟨hu, hx⟩ => hx.elim id (fun hq => (hi.mp ⟨hu, hq⟩).1),
        fun hx => ⟨p m hx, Or.inl hx⟩⟩⟩
  have h₁ := weaRbS s₁ hp
  let s₂ : SSet.Subcomplex.BicartSq (P ⊓ Q) W Q (Q ⊔ W) :=
    ⟨sup_comm _ _, by
      change W ⊓ Q = P ⊓ Q
      rw [inf_assoc, inf_eq_right.mpr q, inter]⟩
  have h₂ := weaRbS s₂ hi
  have h₃ : IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE
      (sup_le q inf_le_right : Q ⊔ W ≤ V))).hom :=
    weaRcpre _ _ hq h₂
  let s₄ : SSet.Subcomplex.BicartSq (Q ⊔ W) V (U ⊔ Q) (U ⊔ V) :=
    ⟨by rw [← sup_assoc, sup_comm V U, sup_assoc, sup_eq_left.mpr q], by
      ext m x
      change (x ∈ V.obj m ∧ (x ∈ U.obj m ∨ x ∈ Q.obj m)) ↔
        (x ∈ Q.obj m ∨ (x ∈ U.obj m ∧ x ∈ V.obj m))
      exact ⟨fun ⟨hv, h⟩ => h.elim (fun hu => Or.inr ⟨hu, hv⟩) Or.inl,
        fun h => h.elim (fun hq => ⟨q m hq, Or.inr hq⟩) (fun h => ⟨h.2, Or.inl h.1⟩)⟩⟩
  have h₄ := weaRbS s₄ h₃
  exact weaRcom _ _ h₁ h₄

private theorem weaRiSta (A : SSet.{u}) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.ι₀ : A ⟶ A ⊗ Δ[1])).hom := by
  let e := realizationSimplexProductHomeomorph 1 A
  let j := SSet.toTop.map (SSet.ι₀ : A ⟶ A ⊗ Δ[1])
  let r : |A ⊗ Δ[1]| ⟶ |A| := TopCat.ofHom ⟨fun x => (e x).1, continuous_fst.comp e.continuous⟩
  let t (z : |A ⊗ Δ[1]| × I) : I :=
    ⟨(1 - (z.2 : ℝ)) * ((reaInt.symm (e z.1).2 : I) : ℝ), by
      have hs := z.2.property
      have hx := (reaInt.symm (e z.1).2).property
      exact ⟨mul_nonneg (by linarith [hs.2]) hx.1,
        (mul_le_mul_of_nonneg_right (by linarith [hs.1] : 1 - (z.2 : ℝ) ≤ 1) hx.1).trans
          (by simpa using hx.2)⟩⟩
  have ht : Continuous t := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (reaInt.symm.continuous.comp
        (continuous_snd.comp (e.continuous.comp continuous_fst))))
  let H : C(|A ⊗ Δ[1]| × I, |A ⊗ Δ[1]|) :=
    ⟨fun z => e.symm ((e z.1).1, reaInt (t z)),
      e.symm.continuous.comp ((continuous_fst.comp (e.continuous.comp continuous_fst)).prodMk
        (reaInt.continuous.comp ht))⟩
  have hj (x : |A|) : e (j x) = (x, reaInt 0) := reaPι x
  refine weaHEosRet j r (fun x => congrArg Prod.fst (hj x))
    H ?_ ?_ ?_
  · intro x
    change e.symm ((e x).1, reaInt (t (x, 0))) = x
    have ht₀ : t (x, 0) = reaInt.symm (e x).2 := by
      apply Subtype.ext
      change (1 - 0) * _ = _
      ring
    rw [ht₀, Homeomorph.apply_symm_apply, Prod.eta, Homeomorph.symm_apply_apply]
  · intro x
    apply e.injective
    change e (e.symm ((e x).1, reaInt (t (x, 1)))) = e (j (r x))
    have ht₁ : t (x, 1) = 0 := by
      apply Subtype.ext
      change (1 - 1) * _ = 0
      ring
    rw [e.apply_symm_apply, ht₁, hj]
    rfl
  · intro x s
    apply e.injective
    change e (e.symm ((e (j x)).1, reaInt (t (j x, s)))) = e (j x)
    have htj : t (j x, s) = 0 := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * (reaInt.symm (e (j x)).2 : ℝ) = 0
      rw [hj, Homeomorph.symm_apply_apply]
      exact mul_zero _
    rw [e.apply_symm_apply, htj, hj]

private theorem moniSta (A : SSet.{u}) : Mono (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) :=
  mono_of_mono_fac (SSet.ι₀_fst A)

private noncomputable abbrev SimOSCyl {A B : SSet.{u}} (f : A ⟶ B) :=
  pushout (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) f

private noncomputable def oneSCEnd {A B : SSet.{u}} (f : A ⟶ B) :
    A ⟶ SimOSCyl f := SSet.ι₁ ≫ pushout.inl _ _

private theorem weaRoSCInc {A B : SSet.{u}} (f : A ⟶ B) :
    IsWeakHomotopyEquivalence (SSet.toTop.map
      (pushout.inr (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) f)).hom := by
  letI := moniSta A
  exact weaRpOMon (IsPushout.of_hasPushout _ _) (weaRiSta A)

private noncomputable def cylDLef {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    doubleMappingCylinder ab.hom ac.hom → Option B := by
  classical
  refine Quot.lift (Sum.elim some (Sum.elim (fun p : A × I => if p.2 = 0 then some (ab p.1) else none)
    (fun _ => none))) ?_
  intro x y h
  cases h with
  | zero a => simp
  | one a => simp [one_ne_zero]

private theorem cylIiCEmb {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    IsClosedEmbedding (cylinderInl ab ac) := by
  classical
  let q := cylDLef ab ac
  have hq (b : B) : q (cylinderInl ab ac b) = some b := rfl
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (cylinderInl ab ac).hom.continuous
    (fun b c h => Option.some.inj ((hq b).symm.trans ((congrArg q h).trans (hq c)))) ?_
  intro F hF
  apply isQuotientMap_quot_mk.isClosed_preimage.mp
  let G : Set (B ⊕ (A × I ⊕ C)) :=
    Sum.inl '' F ∪ Sum.inr '' (Sum.inl '' ((ab ⁻¹' F) ×ˢ {(0 : I)}))
  have hg : IsClosed G := IsClosed.union
    (Topology.IsClosedEmbedding.inl.isClosedMap F hF)
    (Topology.IsClosedEmbedding.inr.isClosedMap _ (Topology.IsClosedEmbedding.inl.isClosedMap _
      ((hF.preimage ab.hom.continuous).prod isClosed_singleton)))
  have hG : Quot.mk (CylinderGlue ab.hom ac.hom) ⁻¹' (cylinderInl ab ac '' F) = G := by
    ext z
    constructor
    · rintro ⟨b, hb, he⟩
      have h := (hq b).symm.trans (congrArg q he)
      rcases z with c | ⟨a, t⟩ | c
      · exact Or.inl ⟨b, hb, congrArg Sum.inl (Option.some.inj h)⟩
      · change some b = (if t = 0 then some (ab a) else none) at h
        split at h
        · rename_i ht
          have ha : ab a ∈ F := (Option.some.inj h) ▸ hb
          exact Or.inr ⟨Sum.inl (a, t), ⟨(a, t), ⟨ha, ht⟩, rfl⟩, rfl⟩
        · exact (Option.some_ne_none _ h).elim
      · exact (Option.some_ne_none _ h).elim
    · rintro (⟨b, hb, rfl⟩ | ⟨_, ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩, rfl⟩)
      · exact ⟨b, hb, rfl⟩
      · change t = 0 at ht
        subst t
        exact ⟨ab a, ha, (Quot.sound (CylinderGlue.zero a)).symm⟩
  exact hG.symm ▸ hg

private def cylLCov {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    Set (doubleMappingCylinder ab.hom ac.hom) :=
  {x | (cylHei ab ac x : ℝ) < 2 / 3}

private def cylLCInc {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    B ⟶ TopCat.of (cylLCov ab ac) :=
  TopCat.ofHom ⟨fun b => ⟨cylinderInl ab ac b, by
    change (cylHei ab ac (cylinderInl ab ac b) : ℝ) < 2 / 3
    rw [cylHinl]
    norm_num⟩, (cylinderInl ab ac).hom.continuous.subtype_mk _⟩

private theorem cylLCIsRet {A B C : TopCat.{u}} (ab : A ⟶ B)
    (ac : A ⟶ C) :
    let X := TopCat.of (cylLCov ab ac)
    let i := cylLCInc ab ac
    ∃ (r : X ⟶ B) (F : C(unitInterval × X, X)),
      (∀ b, r (i b) = b) ∧ (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = i (r x)) ∧
      ∀ b t, F (t, i b) = i b := by
  let X := TopCat.of (cylLCov ab ac)
  let i := cylLCInc ab ac
  obtain ⟨H, h₀, hf, hle, h₁⟩ := cylLCol ab ac
  let F₀ : C(unitInterval × X, doubleMappingCylinder ab.hom ac.hom) :=
    H.comp ⟨fun z => (z.2.val, z.1), (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst⟩
  let F : C(unitInterval × X, X) :=
    ⟨fun z => ⟨F₀ z, lt_of_le_of_lt (hle z.2.val z.1) z.2.property⟩, F₀.continuous.subtype_mk _⟩
  let f : C(X, doubleMappingCylinder ab.hom ac.hom) :=
    F₀.comp ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩
  let e := (cylIiCEmb ab ac).isEmbedding
  let hf₁ (z : X) : f z ∈ Set.range (cylinderInl ab ac) := h₁ z.val z.property
  let r : X ⟶ B := TopCat.ofHom (lifTEmb _ e f hf₁)
  have hr (z : X) : cylinderInl ab ac (r z) = H (z.val, 1) :=
    lifTEapp _ e f hf₁ z
  change ∃ (r : X ⟶ B) (F : C(unitInterval × X, X)),
    (∀ b, r (i b) = b) ∧ (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = i (r x)) ∧
    ∀ b t, F (t, i b) = i b
  exact ⟨r, F, fun b => e.injective ((hr (i b)).trans (hf b 1)), fun x => Subtype.ext (h₀ x.val),
    fun x => Subtype.ext (hr x).symm, fun b t => Subtype.ext (hf b t)⟩

private noncomputable def cylHTim (t : I) : I :=
  ⟨(t : ℝ) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

private theorem cylHTcon : Continuous cylHTim :=
  (continuous_subtype_val.div_const _).subtype_mk _

private noncomputable def cylHal {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    A ⊗ TopCat.I ⟶ doubleMappingCylinder ab.hom ac.hom :=
  TopCat.ofHom ⟨fun z => cylPoi ab ac z.1 (cylHTim z.2.down),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_fst.prodMk (cylHTcon.comp
        (continuous_uliftDown.comp continuous_snd)))))⟩

private noncomputable def cylinderMid {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    A ⟶ doubleMappingCylinder ab.hom ac.hom :=
  TopCat.ι₁ ≫ cylHal ab ac

private theorem cylHzer {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    TopCat.ι₀ ≫ cylHal ab ac = ab ≫ cylinderInl ab ac := by
  apply ConcreteCategory.hom_ext
  intro a
  have h : cylHTim 0 = 0 := Subtype.ext (by change (0 : ℝ) / 2 = 0; norm_num)
  change cylPoi ab ac a (cylHTim 0) = cylinderInl ab ac (ab a)
  rw [h]
  exact Quot.sound (CylinderGlue.zero a)

private noncomputable def sinCHal {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    SimOSCyl (TopCat.toSSet.map ab) ⟶
      TopCat.toSSet.obj (doubleMappingCylinder ab.hom ac.hom) :=
  pushout.desc (sinPri (cylHal ab ac)) (TopCat.toSSet.map (cylinderInl ab ac)) (by
    simp only [sinPri, SSet.stdSimplex.ι₀_whiskerLeft_toSSetObjI_μ_assoc,
      ← TopCat.toSSet.map_comp, cylHzer])

private theorem sinCHend1 {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    oneSCEnd (TopCat.toSSet.map ab) ≫ sinCHal ab ac =
      TopCat.toSSet.map (cylinderMid ab ac) := by
  simp only [oneSCEnd, Category.assoc, sinCHal, pushout.inl_desc,
    sinPri, SSet.stdSimplex.ι₁_whiskerLeft_toSSetObjI_μ_assoc, ← TopCat.toSSet.map_comp,
    cylinderMid]

private theorem sinMsapp {X Y : TopCat.{u}} (f : X ⟶ Y)
    (m : SimplexCategoryᵒᵖ) (x : (TopCat.toSSet.obj X).obj m)
    (z : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    Y.toSSetObjEquiv m ((TopCat.toSSet.map f).app m x) z = f (X.toSSetObjEquiv m x z) := rfl

private theorem sinPsapp {X Y : TopCat.{u}} (f : X ⊗ TopCat.I ⟶ Y)
    (m : SimplexCategory) (x : (TopCat.toSSet.obj X ⊗ Δ[1]).obj (op m))
    (z : stdSimplex ℝ (Fin (m.len + 1))) :
    Y.toSSetObjEquiv (op m) ((sinPri f).app (op m) x) z =
      f (X.toSSetObjEquiv (op m) x.1 z, ULift.up (edgTim (SSet.stdSimplex.objEquiv x.2) z)) := by
  unfold sinPri
  simp only [NatTrans.comp_app, comp_apply, sinMsapp]
  congr 1
  apply Prod.ext
  · let F := Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I
    let g := fst X TopCat.I
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_fst TopCat.toSSet X TopCat.I) (op m))
      (((TopCat.toSSet.obj X) ◁ SSet.stdSimplex.toSSetObjI).app (op m) x)
    change X.toSSetObjEquiv (op m) ((TopCat.toSSet.map g).app _ (F.app _ _)) z = _
    exact congrArg (fun w => X.toSSetObjEquiv (op m) w z) h
  · let F := Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I
    let g := snd X TopCat.I
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_snd TopCat.toSSet X TopCat.I) (op m))
      (((TopCat.toSSet.obj X) ◁ SSet.stdSimplex.toSSetObjI).app (op m) x)
    change TopCat.I.toSSetObjEquiv (op m) ((TopCat.toSSet.map g).app _ (F.app _ _)) z = _
    refine (congrArg (fun w => TopCat.I.toSSetObjEquiv (op m) w z) h).trans ?_
    change TopCat.I.toSSetObjEquiv (op m) (SSet.stdSimplex.toSSetObjI.app _ x.2) z = _
    rw [← reaAapp, SSet.stdSimplex.toSSetObjI, Equiv.symm_apply_apply]
    change SSet.stdSimplex.toTopObjIsoI.hom (reaSim x.2 z) = _
    obtain ⟨n⟩ := m
    change ULift.up (stdSimplexHomeomorphUnitInterval
      (SimplexCategory.toTopHomeo ⦋1⦌ (reaSim x.2 z))) = _
    obtain ⟨θ, hθ⟩ := (SSet.stdSimplex.objEquiv.symm).surjective x.2
    rw [← hθ, reaSrep]
    simp only [Equiv.apply_symm_apply]
    rfl

private theorem cylHsapp {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (m : SimplexCategory) (x : (TopCat.toSSet.obj A ⊗ Δ[1]).obj (op m))
    (z : stdSimplex ℝ (Fin (m.len + 1))) :
    (doubleMappingCylinder ab.hom ac.hom).toSSetObjEquiv (op m)
      ((sinPri (cylHal ab ac)).app (op m) x) z =
      cylPoi ab ac (A.toSSetObjEquiv (op m) x.1 z)
        (cylHTim (edgTim (SSet.stdSimplex.objEquiv x.2) z)) :=
  sinPsapp _ _ _ _

private theorem edgTver {m : SimplexCategory} (θ : m ⟶ ⦋1⦌)
    (i : Fin (m.len + 1)) :
    edgTim θ (stdSimplex.vertex i) = stdSimplexHomeomorphUnitInterval
      (stdSimplex.vertex (θ.toOrderHom i)) := by
  change stdSimplexHomeomorphUnitInterval (stdSimplex.map θ.toOrderHom (stdSimplex.vertex i)) = _
  rw [stdSimplex.map_vertex]

private theorem edgTve {m : SimplexCategory} (θ : m ⟶ ⦋1⦌)
    (i : Fin (m.len + 1)) (j : Fin 2) (h : θ.toOrderHom i = j) :
    edgTim θ (stdSimplex.vertex i) = if j = 0 then 0 else 1 := by
  rw [edgTver, h]
  fin_cases j <;> simp [stdSimplexHomeomorphUnitInterval_zero, stdSimplexHomeomorphUnitInterval_one]

private theorem edgTvinj {m : SimplexCategory} (θ φ : m ⟶ ⦋1⦌)
    (h : ∀ i, edgTim θ (stdSimplex.vertex i) = edgTim φ (stdSimplex.vertex i)) :
    θ = φ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  have hh := h i
  rw [edgTver, edgTver] at hh
  exact stdSimplex.vertex_injective (stdSimplexHomeomorphUnitInterval.injective hh)

private theorem weaHiCequ {X : TopCat.{u}} (hX : IsCGWH X)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f g : C(K, X)) : IsClosed {z | f z = g z} := by
  have hsingleton (x : X) : IsClosed ({x} : Set X) := by
    let C := CompHaus.of (ULift.{u} Unit)
    have h := hX.2 C (ContinuousMap.const C x)
    change IsClosed (Set.range (fun _ : ULift.{u} Unit => x)) at h
    rwa [Set.range_const] at h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hz' : f z ≠ g z := hz
  obtain ⟨L, hLc, hL, hLf⟩ := exists_compact_subset
    ((hsingleton (g z)).isOpen_compl.preimage f.continuous) hz' 
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  let e : C(ULift.{u} L, X) := f.comp ⟨fun x => x.down.val,
    continuous_subtype_val.comp continuous_uliftDown⟩
  have hr : Set.range e = f '' L := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.down.val, x.down.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨⟨x, hx⟩⟩, rfl⟩
  have hc : IsClosed (f '' L) := hr ▸ hX.2 (CompHaus.of (ULift.{u} L)) e
  have hzL : g z ∉ f '' L := by
    rintro ⟨x, hx, h⟩
    exact hLf hx h
  exact Filter.mem_of_superset
    (Filter.inter_mem (Filter.mem_of_superset (isOpen_interior.mem_nhds hL) interior_subset) ((hc.isOpen_compl.preimage g.continuous).mem_nhds hzL)) (by
      rintro x ⟨hx, hg⟩ he
      exact hg ⟨x, hx, he⟩)

private theorem edgTcoo {m : SimplexCategory} (θ : m ⟶ ⦋1⦌)
    (z : stdSimplex ℝ (Fin (m.len + 1))) :
    (edgTim θ z : ℝ) = ∑ j with θ.toOrderHom j = 1, z.val j := by
  change (stdSimplex.map θ.toOrderHom z).val 1 = _
  exact simMcoo θ.toOrderHom z 1

private theorem edgTpden {m : SimplexCategory} (θ : m ⟶ ⦋1⦌)
    (i : Fin (m.len + 1)) (hi : θ.toOrderHom i = 1) :
    Dense (Set.ofPred (fun z : ↑(stdSimplex ℝ (Fin (m.len + 1))) => 0 < (edgTim θ z : ℝ))) := by
  intro z
  let f (t : I) : stdSimplex ℝ (Fin (m.len + 1)) :=
    ⟨AffineMap.lineMap z.val (stdSimplex.vertex i).val (t : ℝ),
      (convex_stdSimplex ℝ _).lineMap_mem z.property (stdSimplex.vertex i).property t.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  have f0 : f 0 = z := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  have hd : (0 : I) ∈ closure (Set.ofPred (fun t : I => 0 < (t : ℝ))) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Subtype.val '' (Set.ofPred (fun t : I => 0 < (t : ℝ))) :=
      fun t ht => ⟨⟨t, ht.1.le, ht.2.le⟩, ht.1, rfl⟩
    apply closure_mono hsub
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  rw [← f0]
  apply closure_mono ?_ ((image_closure_subset_closure_image hf) (Set.mem_image_of_mem f hd))
  rintro _ ⟨t, ht, rfl⟩
  change 0 < (edgTim θ (f t) : ℝ)
  rw [edgTcoo]
  have hsum : (f t).val i ≤ ∑ j with θ.toOrderHom j = 1, (f t).val j :=
    Finset.single_le_sum (fun j _ => (f t).property.1 j) (by simp [hi])
  have ht' : 0 < (t : ℝ) := ht
  have hti : 0 ≤ (1 - (t : ℝ)) * z.val i :=
    mul_nonneg (sub_nonneg.mpr t.property.2) (z.property.1 i)
  have hx : (f t).val i = (1 - (t : ℝ)) * z.val i + (t : ℝ) := by
    change (AffineMap.lineMap z.val (stdSimplex.vertex i).val (t : ℝ)) i = _
    simp [AffineMap.lineMap_apply_module]
  linarith

private def cylRCov {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    Set (doubleMappingCylinder ab.hom ac.hom) :=
  {x | (1 / 3 : ℝ) < (cylHei ab ac x : ℝ)}

private theorem cylHTl (t : I) : (cylHTim t : ℝ) ≤ 1 / 2 := by
  change (t : ℝ) / 2 ≤ 1 / 2
  linarith [t.property.2]

private theorem cylHTinj : Function.Injective cylHTim := by
  intro s t h
  have he := congrArg Subtype.val h
  change (s : ℝ) / 2 = (t : ℝ) / 2 at he
  exact Subtype.ext (by linarith)

private theorem cylHTzer : cylHTim 0 = 0 := Subtype.ext (by
  change (0 : ℝ) / 2 = 0
  norm_num)

private theorem finTezonone (i : Fin 2) : i ≠ 1 → i = 0 := by
  fin_cases i <;> decide

private theorem endsim {X : SSet.{u}} (m : SimplexCategory)
    (x : (X ⊗ Δ[1]).obj (op m)) (ε : Fin 2)
    (h : ∀ i, (SSet.stdSimplex.objEquiv x.2).toOrderHom i = ε) :
    (if ε = 0 then (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) else SSet.ι₁).app (op m) x.1 = x := by
  obtain ⟨n⟩ := m
  fin_cases ε
  · change (SSet.ι₀ : X ⟶ X ⊗ Δ[1]).app _ x.1 = x
    refine Prod.ext (by rfl) ?_
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact (SSet.ι₀_app_snd_apply x.1 i).trans (h i).symm
  · change (SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app _ x.1 = x
    refine Prod.ext (by rfl) ?_
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact (SSet.ι₁_app_snd_apply x.1 i).trans (h i).symm

private theorem sinCHscas {A B C : TopCat.{u}} (ab : A ⟶ B)
    (ac : A ⟶ C) (m : SimplexCategoryᵒᵖ)
    (y : (TopCat.toSSet.obj (doubleMappingCylinder ab.hom ac.hom)).obj m)
    (hy : y ∈ (Subfunctor.range (sinCHal ab ac)).obj m) :
    (∃ b, (TopCat.toSSet.map (cylinderInl ab ac)).app m b = y) ∨
    (∃ x, (sinPri (cylHal ab ac)).app m x = y) := by
  obtain ⟨w, rfl⟩ := hy
  have hp := (IsPushout.of_hasPushout
    (SSet.ι₀ : TopCat.toSSet.obj A ⟶ TopCat.toSSet.obj A ⊗ Δ[1])
    (TopCat.toSSet.map ab)).map ((evaluation _ _).obj m)
  rcases Types.eq_or_eq_of_isPushout hp w with ⟨x, hx⟩ | ⟨b, hb⟩
  · right
    refine ⟨x, ?_⟩
    change _ = (sinCHal ab ac).app m w
    rw [← hx]
    have h : pushout.inl _ _ ≫ sinCHal ab ac = sinPri (cylHal ab ac) :=
      pushout.inl_desc _ _ _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x).symm
  · left
    refine ⟨b, ?_⟩
    change _ = (sinCHal ab ac).app m w
    rw [← hb]
    have h : pushout.inr _ _ ≫ sinCHal ab ac =
      TopCat.toSSet.map (cylinderInl ab ac) := pushout.inr_desc _ _ _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) b).symm

private theorem sinCHrl {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    Subfunctor.range (sinCHal ab ac) ≤ sinOSub (cylLCov ab ac) := by
  rintro ⟨m⟩ y hy
  apply (sinOSmem _ _ _).mpr
  intro z
  rcases sinCHscas ab ac (op m) y hy with ⟨b, rfl⟩ | ⟨x, rfl⟩
  · change (cylHei ab ac _ : ℝ) < 2 / 3
    rw [sinMsapp, cylHinl]
    norm_num
  · change (cylHei ab ac _ : ℝ) < 2 / 3
    rw [cylHsapp, cylHpoi]
    linarith [cylHTl (edgTim (SSet.stdSimplex.objEquiv x.2) z)]

private theorem sinCHrinf {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    Subfunctor.range (sinCHal ab ac) ⊓ sinOSub (cylRCov ab ac) =
      Subfunctor.range (TopCat.toSSet.map (cylinderMid ab ac)) := by
  ext m y
  change (_ ∧ _) ↔ _
  obtain ⟨m⟩ := m
  constructor
  · rintro ⟨hy, hv⟩
    have hh := (sinOSmem _ _ _).mp hv
    rcases sinCHscas ab ac (op m) y hy with ⟨b, rfl⟩ | ⟨x, rfl⟩
    · have hb := hh (stdSimplex.vertex 0)
      change (1 / 3 : ℝ) < (cylHei ab ac _ : ℝ) at hb
      rw [sinMsapp, cylHinl] at hb
      norm_num at hb
    · have hθ (i : Fin (m.len + 1)) : (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 1 := by
        by_contra h
        have h0 : (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 :=
          finTezonone _ h
        have hi := hh (stdSimplex.vertex i)
        change (1 / 3 : ℝ) < (cylHei ab ac _ : ℝ) at hi
        rw [cylHsapp, cylHpoi, edgTve _ _ _ h0,
          if_pos rfl, cylHTzer] at hi
        norm_num at hi
      refine ⟨x.1, ?_⟩
      have h := endsim m x 1 hθ
      change (SSet.ι₁ : TopCat.toSSet.obj A ⟶ _).app (op m) x.1 = x at h
      rw [← h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (by
          simpa only [oneSCEnd, Category.assoc, sinCHal,
            pushout.inl_desc] using (sinCHend1 ab ac).symm) (op m)) x.1
  · rintro ⟨a, rfl⟩
    refine ⟨⟨(oneSCEnd (TopCat.toSSet.map ab)).app _ a,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sinCHend1 ab ac) (op m)) a)⟩,
      (sinOSmem _ _ _).mpr (fun z => ?_)⟩
    change (1 / 3 : ℝ) < (cylHei ab ac _ : ℝ)
    rw [sinMsapp]
    change (1 / 3 : ℝ) < (cylHei ab ac (cylPoi ab ac _ (cylHTim 1)) : ℝ)
    rw [cylHpoi]
    change (1 / 3 : ℝ) < 1 / 2
    norm_num

private theorem weaRsCHal {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    IsWeakHomotopyEquivalence (SSet.toTop.map
      (Subfunctor.lift (sinCHal ab ac) (sinCHrl ab ac))).hom := by
  let U := cylLCov ab ac
  let i := cylLCInc ab ac
  obtain ⟨r, F, hr, h0, h1, hfix⟩ := cylLCIsRet ab ac
  let H : C(TopCat.of U × I, TopCat.of U) :=
    F.comp ⟨Prod.swap, continuous_swap⟩
  have hi : IsWeakHomotopyEquivalence i.hom :=
    weaHEosRet i r hr H h0 h1 hfix
  have hIso : IsIso (Subfunctor.toRange (TopCat.toSSet.map (sinSInc U))) :=
    sinSItRiIso U
  have hcomp : pushout.inr SSet.ι₀ (TopCat.toSSet.map ab) ≫
      Subfunctor.lift (sinCHal ab ac) (sinCHrl ab ac) =
      TopCat.toSSet.map i ≫ Subfunctor.toRange (TopCat.toSSet.map (sinSInc U)) := by
    apply (cancel_mono (Subfunctor.ι (sinOSub U))).mp
    have hleft : Subfunctor.lift (sinCHal ab ac) (sinCHrl ab ac) ≫
        Subfunctor.ι (sinOSub U) = sinCHal ab ac := rfl
    have hright : Subfunctor.toRange (TopCat.toSSet.map (sinSInc U)) ≫
        Subfunctor.ι (sinOSub U) = TopCat.toSSet.map (sinSInc U) := rfl
    simp only [Category.assoc, hleft, hright, ← TopCat.toSSet.map_comp]
    exact pushout.inr_desc _ _ _
  apply weaRcpre _ _ _ (weaRoSCInc _)
  rw [hcomp]
  exact weaRcom _ _ (reasMwHEqu i hi)
    (@weaRoiso _ _ _ hIso)

private theorem sinMmoinj {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Function.Injective f) : Mono (TopCat.toSSet.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  apply (mono_iff_injective _).2
  intro x y h
  apply (X.toSSetObjEquiv m).injective
  apply ContinuousMap.ext
  intro z
  apply hf
  exact (sinMsapp f m x z).symm.trans
    ((congrArg (fun p => Y.toSSetObjEquiv m p z) h).trans (sinMsapp f m y z))

private theorem sinCHmon {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (hA : IsCGWH A) : Mono (sinCHal ab ac) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨m⟩
  let T := doubleMappingCylinder ab.hom ac.hom
  let j : B ⟶ T := cylinderInl ab ac
  let l : TopCat.toSSet.obj A ⟶ TopCat.toSSet.obj A ⊗ Δ[1] := SSet.ι₀
  let f := TopCat.toSSet.map ab
  let b := sinPri (cylHal ab ac)
  let r := TopCat.toSSet.map j
  have hfacb : pushout.inl l f ≫ sinCHal ab ac = b := pushout.inl_desc _ _ _
  have hfacr : pushout.inr l f ≫ sinCHal ab ac = r := pushout.inr_desc _ _ _
  have hw : f ≫ r = l ≫ b := by
    rw [← hfacr, ← hfacb, ← Category.assoc, ← Category.assoc, pushout.condition]
  letI hr : Mono r := sinMmoinj j (cylIiCEmb ab ac).injective
  letI hrm : Mono (r.app (op m)) := (NatTrans.mono_iff_mono_app r).mp hr _
  have hp : IsPullback (f.app (op m)) (l.app (op m)) (r.app (op m)) (b.app (op m)) := by
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨NatTrans.congr_app hw _, ?_, ?_⟩
    · intro x y h
      exact congrArg Prod.fst h.2
    · intro y x he
      have hθ (i : Fin (m.len + 1)) : (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 := by
        have hh := congrArg (fun w => cylHei ab ac
          (T.toSSetObjEquiv (op m) w (stdSimplex.vertex i))) he
        change cylHei ab ac (T.toSSetObjEquiv _ ((TopCat.toSSet.map j).app _ y) _) =
          cylHei ab ac (T.toSSetObjEquiv _ ((sinPri (cylHal ab ac)).app _ x) _) at hh
        rw [sinMsapp, cylHsapp, cylHpoi] at hh
        have hh' : cylHTim (edgTim (SSet.stdSimplex.objEquiv x.2) (stdSimplex.vertex i)) = 0 :=
          hh.symm
        have hk := cylHTinj (hh'.trans cylHTzer.symm)
        rw [edgTver, ← stdSimplexHomeomorphUnitInterval_zero] at hk
        exact stdSimplex.vertex_injective (stdSimplexHomeomorphUnitInterval.injective hk)
      have hx : l.app (op m) x.1 = x := endsim m x 0 hθ
      refine ⟨x.1, (mono_iff_injective _).mp hrm ?_, hx⟩
      have hw' := ConcreteCategory.congr_hom (NatTrans.congr_app hw (op m)) x.1
      change r.app (op m) (f.app (op m) x.1) = b.app (op m) (l.app (op m) x.1) at hw'
      rw [hx] at hw'
      exact hw'.trans he.symm
  have hpo := (IsPushout.of_hasPushout l f).flip.map ((evaluation _ _).obj (op m))
  refine Types.mono_of_isPushout_of_isPullback hpo hp
    (NatTrans.congr_app hfacr _) (NatTrans.congr_app hfacb _) ?_
  intro x y hx _ he
  have htime (z : stdSimplex ℝ (Fin (m.len + 1))) :=
    congrArg (fun w => cylHei ab ac (T.toSSetObjEquiv (op m) w z)) he
  have hh (z : stdSimplex ℝ (Fin (m.len + 1))) :
      T.toSSetObjEquiv (op m) (b.app (op m) x) z =
      T.toSSetObjEquiv (op m) (b.app (op m) y) z :=
    congrArg (fun w => T.toSSetObjEquiv (op m) w z) he
  have hheight (z : stdSimplex ℝ (Fin (m.len + 1))) :
      edgTim (SSet.stdSimplex.objEquiv x.2) z = edgTim (SSet.stdSimplex.objEquiv y.2) z := by
    apply cylHTinj
    have ez := htime z
    change cylHei ab ac ((doubleMappingCylinder ab.hom ac.hom).toSSetObjEquiv _
      ((sinPri (cylHal ab ac)).app _ x) z) =
      cylHei ab ac ((doubleMappingCylinder ab.hom ac.hom).toSSetObjEquiv _
      ((sinPri (cylHal ab ac)).app _ y) z) at ez
    rwa [cylHsapp, cylHsapp,
      cylHpoi, cylHpoi] at ez
  have hθ := edgTvinj (SSet.stdSimplex.objEquiv x.2)
    (SSet.stdSimplex.objEquiv y.2) (fun i => hheight (stdSimplex.vertex i))
  have he₂ : x.2 = y.2 := SSet.stdSimplex.objEquiv.injective hθ
  refine Prod.ext ?_ he₂
  obtain ⟨i, hi⟩ : ∃ i, (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 1 := by
    by_contra! hn
    apply hx
    refine ⟨x.1, endsim m x 0 (fun i => ?_)⟩
    exact finTezonone _ (hn i)
  apply (A.toSSetObjEquiv (op m)).injective
  apply ContinuousMap.ext
  intro z
  let fx := A.toSSetObjEquiv (op m) x.1
  let fy := A.toSSetObjEquiv (op m) y.1
  change z ∈ ({w | fx w = fy w} : Set ↑(stdSimplex ℝ (Fin (m.len + 1))))
  refine closure_minimal ?_ (weaHiCequ hA fx fy)
    (edgTpden _ i hi z)
  intro w hw'
  let t := cylHTim (edgTim (SSet.stdSimplex.objEquiv x.2) w)
  have ht0 : t ≠ 0 := by
    intro e
    have ee := cylHTinj (e.trans cylHTzer.symm)
    have hwpos : 0 < (edgTim (SSet.stdSimplex.objEquiv x.2) w : ℝ) := hw'
    rw [ee] at hwpos
    exact (lt_irrefl (0 : ℝ)) hwpos
  have ht1 : t ≠ 1 := by
    intro e
    have hh := cylHTl (edgTim (SSet.stdSimplex.objEquiv x.2) w)
    change (t : ℝ) ≤ 1 / 2 at hh
    rw [e] at hh
    norm_num at hh
  have hq : cylPoi ab ac (fx w) t = cylPoi ab ac (fy w) t := by
    have ew := hh w
    change (doubleMappingCylinder ab.hom ac.hom).toSSetObjEquiv _
      ((sinPri (cylHal ab ac)).app _ x) w =
      (doubleMappingCylinder ab.hom ac.hom).toSSetObjEquiv _
      ((sinPri (cylHal ab ac)).app _ y) w at ew
    rw [cylHsapp, cylHsapp, ← hheight] at ew
    exact ew
  have hqr := congrArg (cylIDec ab ac) hq
  change cylIDec ab ac (cylPoi ab ac (fx w) t) =
    cylIDec ab ac (cylPoi ab ac (fy w) t) at hqr
  rw [cylIDpoi ab ac (fx w, t) ht0 ht1,
    cylIDpoi ab ac (fy w, t) ht0 ht1] at hqr
  exact congrArg Prod.fst (Option.some.inj hqr)

private theorem weaRhOLEe {X : SSet.{u}} {R S T : X.Subcomplex}
    (e : R = S) (hr : R ≤ T) (hs : S ≤ T)
    (h : IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE hr)).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE hs)).hom := by
  subst S
  exact h

private theorem weaRrLif {A X : SSet.{u}} (f : A ⟶ X) [Mono f]
    {U : X.Subcomplex} (h : SSet.Subcomplex.range f ≤ U)
    (hf : IsWeakHomotopyEquivalence (SSet.toTop.map (Subfunctor.lift f h)).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE h)).hom := by
  apply weaRcpre (SSet.Subcomplex.toRange f) _ _ (weaRoiso _)
  exact hf

private theorem weaRpIUni
    {A B C X : SSet.{u}} (ab : A ⟶ B) (ac : A ⟶ C) (b : B ⟶ X) (c : C ⟶ X)
    (w : ab ≫ b = ac ≫ c) [Mono b] [Mono c] [Mono (ab ≫ b)]
    {U V : X.Subcomplex}
    (hb : SSet.Subcomplex.range b ≤ U) (hc : SSet.Subcomplex.range c ≤ V)
    (hinter : SSet.Subcomplex.range (ab ≫ b) = U ⊓ SSet.Subcomplex.range c)
    (hinter' : SSet.Subcomplex.range (ab ≫ b) = SSet.Subcomplex.range b ⊓ SSet.Subcomplex.range c)
    (wb : IsWeakHomotopyEquivalence (SSet.toTop.map (Subfunctor.lift b hb)).hom)
    (wc : IsWeakHomotopyEquivalence (SSet.toTop.map (Subfunctor.lift c hc)).hom)
    (wa : IsWeakHomotopyEquivalence (SSet.toTop.map (Subfunctor.lift (ab ≫ b)
      (by rw [hinter]; exact inf_le_inf_left _ hc : SSet.Subcomplex.range (ab ≫ b) ≤ U ⊓ V))).hom)
    (wu : IsWeakHomotopyEquivalence (SSet.toTop.map (U ⊔ V : X.Subcomplex).ι).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (pushout.desc b c w)).hom := by
  let R := SSet.Subcomplex.range (ab ≫ b)
  let P := SSet.Subcomplex.range b
  let Q := SSet.Subcomplex.range c
  let sq : SSet.Subcomplex.BicartSq R P Q (P ⊔ Q) := ⟨rfl, hinter'.symm⟩
  let a' := asIso (SSet.Subcomplex.toRange (ab ≫ b))
  let b' := asIso (SSet.Subcomplex.toRange b)
  let c' := asIso (SSet.Subcomplex.toRange c)
  have h₁ : ab ≫ b'.hom = a'.hom ≫ SSet.Subcomplex.homOfLE sq.le₁₂ := rfl
  have h₂ : ac ≫ c'.hom = a'.hom ≫ SSet.Subcomplex.homOfLE sq.le₁₃ := by
    apply (cancel_mono (SSet.Subcomplex.ι Q)).mp
    exact w.symm
  have hp := sq.isPushout.of_iso' a' b' c' (Iso.refl _)
    h₁.symm h₂.symm (Category.comp_id _).symm (Category.comp_id _).symm
  have hf : pushout.desc b c w =
      hp.isoPushout.inv ≫ SSet.Subcomplex.homOfLE (sup_le_sup hb hc) ≫ (U ⊔ V : X.Subcomplex).ι := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc, ← Category.assoc, hp.inl_isoPushout_inv]
      rfl
    · rw [pushout.inr_desc, ← Category.assoc, hp.inr_isoPushout_inv]
      rfl
  rw [hf]
  refine weaRcom _ _ (weaRoiso _) (weaRcom _ _ ?_ wu)
  apply weaRsinc hb hc (hinter.symm.trans hinter')
    (weaRrLif b hb wb) (weaRrLif c hc wc)
  change IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.Subcomplex.homOfLE
    (show P ⊓ Q ≤ U ⊓ V from inf_le_inf hb hc))).hom
  exact weaRhOLEe hinter' _ _ (weaRrLif (ab ≫ b) _ wa)

private noncomputable def cylFIso {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    doubleMappingCylinder ab.hom ac.hom ≅ doubleMappingCylinder ac.hom ab.hom where
  hom := TopCat.ofHom (cylFli ab ac)
  inv := TopCat.ofHom (cylFli ac ab)
  hom_inv_id := ConcreteCategory.hom_ext _ _ (cylFfli ab ac)
  inv_hom_id := ConcreteCategory.hom_ext _ _ (cylFfli ac ab)

private theorem sincFIinv {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    TopCat.toSSet.map (cylFIso ab ac).inv =
      inv (TopCat.toSSet.map (cylFIso ab ac).hom) := by
  apply (cancel_mono (TopCat.toSSet.map (cylFIso ab ac).hom)).mp
  rw [IsIso.inv_hom_id, ← TopCat.toSSet.map_comp, Iso.inv_hom_id]
  exact TopCat.toSSet.map_id _

private theorem cylMfli {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    cylinderMid ab ac ≫ (cylFIso ab ac).hom = cylinderMid ac ab := by
  apply ConcreteCategory.hom_ext
  intro a
  change cylPoi ac ab a (unitInterval.symm (cylHTim 1)) =
    cylPoi ac ab a (cylHTim 1)
  congr 1
  apply Subtype.ext
  change 1 - 1 / 2 = (1 : ℝ) / 2
  norm_num

private theorem cylLCfli {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (x : doubleMappingCylinder ab.hom ac.hom) :
    (cylFIso ab ac).hom x ∈ cylLCov ac ab ↔ x ∈ cylRCov ab ac := by
  change (cylHei ac ab (cylFli ab ac x) : ℝ) < 2 / 3 ↔
    1 / 3 < (cylHei ab ac x : ℝ)
  rw [cylFhei]
  change 1 - (cylHei ab ac x : ℝ) < 2 / 3 ↔ 1 / 3 < (cylHei ab ac x : ℝ)
  constructor <;> intro h <;> linarith

private theorem sinOSfli {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    (sinOSub (cylLCov ac ab)).preimage (TopCat.toSSet.map (cylFIso ab ac).hom) =
      sinOSub (cylRCov ab ac) := by
  ext m x
  change _ ∈ (sinOSub (cylLCov ac ab)).obj m ↔ _
  simp only [sinOSmem, sinMsapp, cylLCfli]

private noncomputable def sinCRHal {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    SimOSCyl (TopCat.toSSet.map ac) ⟶
      TopCat.toSSet.obj (doubleMappingCylinder ab.hom ac.hom) :=
  sinCHal ac ab ≫ TopCat.toSSet.map (cylFIso ab ac).inv

private theorem sinCRHend {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    oneSCEnd (TopCat.toSSet.map ac) ≫ sinCRHal ab ac =
      TopCat.toSSet.map (cylinderMid ab ac) := by
  rw [sinCRHal, ← Category.assoc, sinCHend1, ← TopCat.toSSet.map_comp]
  exact congrArg TopCat.toSSet.map (cylMfli ac ab)

private theorem sinCRHrl {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    SSet.Subcomplex.range (sinCRHal ab ac) ≤ sinOSub (cylRCov ab ac) := by
  rw [sinCRHal, SSet.Subcomplex.range_comp]
  have hf : TopCat.toSSet.map (cylFIso ab ac).inv =
      inv (TopCat.toSSet.map (cylFIso ab ac).hom) := sincFIinv ab ac
  rw [hf, SSet.Subcomplex.image_inv, ← sinOSfli ab ac]
  exact fun m _ hx => sinCHrl ac ab m hx

private theorem sinCRHrinf {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    SSet.Subcomplex.range (sinCRHal ab ac) ⊓ sinOSub (cylLCov ab ac) =
      SSet.Subcomplex.range (TopCat.toSSet.map (cylinderMid ab ac)) := by
  let f := TopCat.toSSet.map (cylFIso ab ac).hom
  have hf : TopCat.toSSet.map (cylFIso ab ac).inv = inv f := sincFIinv ab ac
  have hh : (sinOSub (cylRCov ac ab)).preimage f =
      sinOSub (cylLCov ab ac) := by
    ext m x
    change _ ∈ (sinOSub (cylRCov ac ab)).obj m ↔ _
    rw [sinOSmem, sinOSmem]
    simp only [f, sinMsapp]
    apply forall_congr'
    intro z
    change (1 / 3 : ℝ) < (cylHei ac ab (cylFli ab ac _) : ℝ) ↔
      (cylHei ab ac _ : ℝ) < (2 / 3 : ℝ)
    rw [cylFhei]
    change (1 / 3 : ℝ) < 1 - (cylHei ab ac _ : ℝ) ↔
      (cylHei ab ac _ : ℝ) < (2 / 3 : ℝ)
    constructor <;> intro h <;> linarith
  rw [sinCRHal, SSet.Subcomplex.range_comp, hf, SSet.Subcomplex.image_inv, ← hh]
  have hi : (SSet.Subcomplex.range (sinCHal ac ab)).preimage f ⊓
      (sinOSub (cylRCov ac ab)).preimage f =
        ((SSet.Subcomplex.range (sinCHal ac ab)) ⊓
          sinOSub (cylRCov ac ab)).preimage f := rfl
  rw [hi, sinCHrinf, ← SSet.Subcomplex.image_inv, ← hf,
    ← SSet.Subcomplex.range_comp, ← TopCat.toSSet.map_comp]
  exact congrArg (fun g => SSet.Subcomplex.range (TopCat.toSSet.map g)) (cylMfli ac ab)

private theorem weaRsCRHal {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    IsWeakHomotopyEquivalence (SSet.toTop.map
      (Subfunctor.lift (sinCRHal ab ac) (sinCRHrl ab ac))).hom := by
  let f := TopCat.toSSet.map (cylFIso ab ac).hom
  let U := sinOSub (cylLCov ac ab)
  let V := sinOSub (cylRCov ab ac)
  let g : (V : SSet) ⟶ (U : SSet) :=
    SSet.Subcomplex.lift (V.ι ≫ f) (by
      rw [SSet.Subcomplex.range_comp]
      change (Subfunctor.range (Subfunctor.ι V)).image f ≤ U
      rw [Subfunctor.range_ι]
      change V.image f ≤ U
      rw [SSet.Subcomplex.image_le_iff, sinOSfli])
  let h : (U : SSet) ⟶ (V : SSet) :=
    SSet.Subcomplex.lift (U.ι ≫ inv f) (by
      rw [SSet.Subcomplex.range_comp]
      change (Subfunctor.range (Subfunctor.ι U)).image (inv f) ≤ V
      rw [Subfunctor.range_ι]
      change U.image (inv f) ≤ V
      rw [SSet.Subcomplex.image_inv, sinOSfli])
  have hgh : g ≫ h = 𝟙 _ := by
    apply (cancel_mono V.ι).mp
    simp [g, h, Category.assoc]
  have hhg : h ≫ g = 𝟙 _ := by
    apply (cancel_mono U.ι).mp
    simp [g, h, Category.assoc]
  letI : IsIso h := ⟨⟨g, hhg, hgh⟩⟩
  have he : Subfunctor.lift (sinCRHal ab ac) (sinCRHrl ab ac) =
      Subfunctor.lift (sinCHal ac ab) (sinCHrl ac ab) ≫ h := by
    apply (cancel_mono V.ι).mp
    have h₁ : h ≫ V.ι = U.ι ≫ inv f := rfl
    rw [Category.assoc, h₁, ← Category.assoc]
    change sinCRHal ab ac = sinCHal ac ab ≫ inv f
    rw [sinCRHal, sincFIinv]

  rw [he]
  exact weaRcom _ _ (weaRsCHal ac ab) (weaRoiso h)

private def cylMTim : Set I := Set.ofPred
  (fun t => (1 / 3 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 2 / 3)

private noncomputable def cylMTPoi : cylMTim :=
  ⟨cylHTim 1, by change (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 / 3; norm_num⟩

private noncomputable def cylMCHom {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    (A × cylMTim) ≃ₜ (cylLCov ab ac ∩ cylRCov ab ac : Set _) := by
  let W := cylMTim
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have h₀ : (0 : I) ∉ W := by
    change ¬ ((1 / 3 : ℝ) < (0 : ℝ) ∧ (0 : ℝ) < 2 / 3)
    norm_num
  have h₁ : (1 : I) ∉ W := by
    change ¬ ((1 / 3 : ℝ) < (1 : ℝ) ∧ (1 : ℝ) < 2 / 3)
    norm_num
  let p (z : A × W) := cylPoi ab ac z.1 z.2.val
  have hp : Set.range p = cylLCov ab ac ∩ cylRCov ab ac := by
    ext x
    refine Quot.inductionOn x ?_
    rintro (b | ⟨a, t⟩ | c)
    · constructor
      · rintro ⟨⟨a, t⟩, ht⟩
        have hh := congrArg (cylHei ab ac) ht
        change t.val = 0 at hh
        exact (h₀ (hh ▸ t.property)).elim
      · rintro ⟨_, hb⟩
        change (1 / 3 : ℝ) < 0 at hb
        norm_num at hb
    · constructor
      · rintro ⟨⟨a', t'⟩, ht⟩
        have hh := congrArg (cylHei ab ac) ht
        change t'.val = t at hh
        exact ⟨hh ▸ t'.property.2, hh ▸ t'.property.1⟩
      · rintro ⟨ht₂, ht₁⟩
        exact ⟨(a, ⟨t, ht₁, ht₂⟩), rfl⟩
    · constructor
      · rintro ⟨⟨a, t⟩, ht⟩
        have hh := congrArg (cylHei ab ac) ht
        change t.val = 1 at hh
        exact (h₁ (hh ▸ t.property)).elim
      · rintro ⟨hc, _⟩
        change (1 : ℝ) < 2 / 3 at hc
        norm_num at hc
  exact (cylIOEmb ab ac W hW h₀ h₁).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hp)

private theorem cylMCHapp {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (z : A × cylMTim) :
    (cylMCHom ab ac z).val = cylPoi ab ac z.1 z.2.val := rfl

private noncomputable def cylMCInc {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    A ⟶ TopCat.of (↥(cylLCov ab ac ∩ cylRCov ab ac)) :=
  TopCat.ofHom ⟨fun a => cylMCHom ab ac (a, cylMTPoi),
    (cylMCHom ab ac).continuous.comp (continuous_id.prodMk continuous_const)⟩

private theorem weaHEcMCInc {A B C : TopCat.{u}}
    (ab : A ⟶ B) (ac : A ⟶ C) :
    IsWeakHomotopyEquivalence (cylMCInc ab ac).hom := by
  let T := TopCat.of (↥(cylLCov ab ac ∩ cylRCov ab ac))
  let e := cylMCHom ab ac
  let i := cylMCInc ab ac
  let r : T ⟶ A := TopCat.ofHom ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  let t (p : cylMTim × I) : ℝ :=
    (1 - (p.2 : ℝ)) * (p.1.val : ℝ) + (p.2 : ℝ) * (1 / 2)
  have ht (p : cylMTim × I) : 1 / 3 < t p ∧ t p < 2 / 3 := by
    have h := p.1.property
    change (1 / 3 : ℝ) < (p.1.val : ℝ) ∧ (p.1.val : ℝ) < 2 / 3 at h
    have hs : 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 := p.2.property
    dsimp [t]
    constructor <;> nlinarith [mul_nonneg hs.1 (show 0 ≤ (p.1.val : ℝ) - 1/3 by linarith),
      mul_nonneg hs.1 (show 0 ≤ 2/3 - (p.1.val : ℝ) by linarith),
      mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ (p.1.val : ℝ) - 1/3 by linarith),
      mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 2/3 - (p.1.val : ℝ) by linarith)]
  let v (p : cylMTim × I) : cylMTim :=
    ⟨⟨t p, ⟨by linarith [(ht p).1], by linarith [(ht p).2]⟩⟩, ht p⟩
  have hv : Continuous v := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  let H : C(T × I, T) :=
    ⟨fun p => e ((e.symm p.1).1, v ((e.symm p.1).2, p.2)),
      e.continuous.comp ((continuous_fst.comp (e.symm.continuous.comp continuous_fst)).prodMk
        (hv.comp ((continuous_snd.comp (e.symm.continuous.comp continuous_fst)).prodMk continuous_snd)))⟩
  have h0 (s : cylMTim) : v (s, 0) = s := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 - 0) * (s.val : ℝ) + 0 * (1 / 2) = _
    ring
  have h1 (s : cylMTim) : v (s, 1) = cylMTPoi := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 - 1) * (s.val : ℝ) + 1 * (1 / 2) = 1 / 2
    ring
  have hfix (s : I) : v (cylMTPoi, s) = cylMTPoi := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) = 1 / 2
    ring
  refine weaHEosRet i r (fun a => ?_) H
    (fun x => ?_) (fun x => ?_) (fun a s => ?_)
  · change (e.symm (e (a, cylMTPoi))).1 = a
    rw [e.symm_apply_apply]
  · change e ((e.symm x).1, v ((e.symm x).2, 0)) = x
    rw [h0, Prod.eta, e.apply_symm_apply]
  · change e ((e.symm x).1, v ((e.symm x).2, 1)) = e ((e.symm x).1, cylMTPoi)
    rw [h1]
  · change e ((e.symm (e (a, cylMTPoi))).1, v ((e.symm (e (a, cylMTPoi))).2, s)) =
      e (a, cylMTPoi)
    rw [e.symm_apply_apply, hfix]

private theorem weaRcMCov {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C)
    (h : SSet.Subcomplex.range (TopCat.toSSet.map (cylinderMid ab ac)) ≤
      sinOSub (cylLCov ab ac) ⊓ sinOSub (cylRCov ab ac)) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (Subfunctor.lift (TopCat.toSSet.map (cylinderMid ab ac)) h)).hom := by
  let U := cylLCov ab ac ∩ cylRCov ab ac
  let i := cylMCInc ab ac
  have hIso := sinSItRiIso U
  have hw := weaRcom (TopCat.toSSet.map i) _ (reasMwHEqu i
    (weaHEcMCInc ab ac)) (@weaRoiso _ _ _ hIso)
  have he : i ≫ sinSInc U = cylinderMid ab ac := by
    apply ConcreteCategory.hom_ext
    intro a
    exact cylMCHapp ab ac (a, cylMTPoi)
  have hU := sinOSint (cylLCov ab ac) (cylRCov ab ac)
  let k := SSet.Subcomplex.homOfLE (le_of_eq hU)
  have hk : IsIso k := by
    have hIsIso {X : SSet.{u}} (R S : X.Subcomplex) (e : R = S) :
        IsIso (SSet.Subcomplex.homOfLE (le_of_eq e)) := by
      subst S
      change IsIso (𝟙 (R : SSet))
      infer_instance
    exact hIsIso _ _ hU
  have he' : TopCat.toSSet.map i ≫ Subfunctor.toRange (TopCat.toSSet.map (sinSInc U)) ≫ k =
       Subfunctor.lift (TopCat.toSSet.map (cylinderMid ab ac)) h := by
    apply (cancel_mono (Subfunctor.ι _)).mp
    change TopCat.toSSet.map i ≫ TopCat.toSSet.map (sinSInc U) =
      TopCat.toSSet.map (cylinderMid ab ac)
    rw [← TopCat.toSSet.map_comp, he]
  rw [← he']
  exact (Category.assoc (TopCat.toSSet.map i)
    (Subfunctor.toRange (TopCat.toSSet.map (sinSInc U))) k) ▸
    weaRcom _ _ hw (@weaRoiso _ _ _ hk)

private theorem cylMinj {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    Function.Injective (cylinderMid ab ac) := by
  intro a b h
  have h' := congrArg (cylIDec ab ac) h
  change cylIDec ab ac (cylPoi ab ac a (cylHTim 1)) =
    cylIDec ab ac (cylPoi ab ac b (cylHTim 1)) at h'
  have hne0 : cylHTim 1 ≠ 0 := by
    intro he
    have hn := congrArg Subtype.val he
    change (1 : ℝ) / 2 = 0 at hn
    norm_num at hn
  have hne1 : cylHTim 1 ≠ 1 := by
    intro he
    have hn := congrArg Subtype.val he
    change (1 : ℝ) / 2 = 1 at hn
    norm_num at hn
  rw [cylIDpoi ab ac (a, cylHTim 1) hne0 hne1,
    cylIDpoi ab ac (b, cylHTim 1) hne0 hne1] at h'
  exact congrArg Prod.fst (Option.some.inj h')

private noncomputable def sinCSCom {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :
    pushout (oneSCEnd (TopCat.toSSet.map ab))
      (oneSCEnd (TopCat.toSSet.map ac)) ⟶
        TopCat.toSSet.obj (doubleMappingCylinder ab.hom ac.hom) :=
  pushout.desc (sinCHal ab ac) (sinCRHal ab ac)
    ((sinCHend1 ab ac).trans (sinCRHend ab ac).symm)

private theorem weaRsCSCom {A B C : TopCat.{u}} (ab : A ⟶ B)
    (ac : A ⟶ C) (hA : IsCGWH A) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (sinCSCom ab ac)).hom := by
  let U := sinOSub (cylLCov ab ac)
  let V := sinOSub (cylRCov ab ac)
  let b := sinCHal ab ac
  let c := sinCRHal ab ac
  let p := oneSCEnd (TopCat.toSSet.map ab)
  let q := oneSCEnd (TopCat.toSSet.map ac)
  let P := SSet.Subcomplex.range b
  let Q := SSet.Subcomplex.range c
  have hb : P ≤ U := sinCHrl ab ac
  have hc : Q ≤ V := sinCRHrl ab ac
  have h₀ : P ⊓ V = SSet.Subcomplex.range (p ≫ b) := by
    rw [sinCHrinf, sinCHend1]
  have h₁ : U ⊓ Q = SSet.Subcomplex.range (p ≫ b) := by
    rw [inf_comm, sinCRHrinf, sinCHend1]
  have h₂ : P ⊓ Q = SSet.Subcomplex.range (p ≫ b) := by
    apply le_antisymm
    · exact (inf_le_inf le_rfl hc).trans (le_of_eq h₀)
    · exact le_inf ((le_of_eq h₀.symm).trans inf_le_left) ((le_of_eq h₁.symm).trans inf_le_right)
  letI : Mono b := sinCHmon ab ac hA
  letI : Mono (sinCHal ac ab) := sinCHmon ac ab hA
  letI : Mono c := by dsimp only [c, sinCRHal]; infer_instance
  letI : Mono (p ≫ b) := by
    rw [sinCHend1]
    exact sinMmoinj _ (cylMinj ab ac)
  have hw : p ≫ b = q ≫ c := (sinCHend1 ab ac).trans (sinCRHend ab ac).symm
  unfold sinCSCom
  apply weaRpIUni p q b c hw hb hc h₁.symm h₂.symm
    (weaRsCHal ab ac) (weaRsCRHal ab ac)
  · have hh : SSet.Subcomplex.range (p ≫ b) ≤ U ⊓ V :=
      (le_of_eq h₁.symm).trans (inf_le_inf_left U hc)
    rw [sinCHend1] at hh
    let j := Subfunctor.lift (TopCat.toSSet.map (cylinderMid ab ac)) hh
    have helper (h : SSet.Subcomplex.range (p ≫ b) ≤ U ⊓ V) :
        Subfunctor.lift (p ≫ b) h = j := by
      apply (cancel_mono (Subfunctor.ι (U ⊓ V))).mp
      exact sinCHend1 ab ac
    rw [helper]
    exact weaRcMCov ab ac hh
  · obtain ⟨hu, hv, huv⟩ := cylOCov ab ac
    exact weaHEsSin hu hv huv

private noncomputable def oneSCPro {A B : SSet.{u}} (f : A ⟶ B) :
    SimOSCyl f ⟶ B :=
  pushout.desc (fst _ _ ≫ f) (𝟙 B) (by simp)

private theorem oneSCPinr {A B : SSet.{u}} (f : A ⟶ B) :
    pushout.inr SSet.ι₀ f ≫ oneSCPro f = 𝟙 B :=
  pushout.inr_desc _ _ _

private theorem oneSCPend {A B : SSet.{u}} (f : A ⟶ B) :
    oneSCEnd f ≫ oneSCPro f = f := by
  unfold oneSCEnd oneSCPro
  rw [Category.assoc, pushout.inl_desc, SSet.ι₁_fst_assoc]

private theorem weaRoSCPro {A B : SSet.{u}} (f : A ⟶ B) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (oneSCPro f)).hom := by
  apply weaRcpre (pushout.inr SSet.ι₀ f) _ _
    (weaRoSCInc f)
  rw [oneSCPinr]
  exact weaRoiso _

private noncomputable abbrev SinSCyl {A B C : TopCat.{u}} (ab : A ⟶ B) (ac : A ⟶ C) :=
  pushout (oneSCEnd (TopCat.toSSet.map ab))
    (oneSCEnd (TopCat.toSSet.map ac))

private noncomputable def sinSCol {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) :
    SinSCyl (TopCat.ofHom s.ab) (TopCat.ofHom s.ac) ⟶ TopCat.toSSet.obj D :=
  sinCSCom (TopCat.ofHom s.ab) (TopCat.ofHom s.ac) ≫
    TopCat.toSSet.map (TopCat.ofHom s.fromDoubleMappingCylinder)

private theorem weaRsSCol {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hA : IsCGWH A) (hs : s.IsHomotopyPushout) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (sinSCol s)).hom :=
  weaRcom _ _ (weaRsCSCom _ _ hA)
    (reasMwHEqu _ hs)

private theorem sinSClef {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) :
    pushout.inl _ _ ≫ sinSCol s =
      oneSCPro (TopCat.toSSet.map (TopCat.ofHom s.ab)) ≫
        TopCat.toSSet.map (TopCat.ofHom s.bd) := by
  let ab : A ⟶ B := TopCat.ofHom s.ab
  let ac : A ⟶ C := TopCat.ofHom s.ac
  let bd : B ⟶ D := TopCat.ofHom s.bd
  let k : doubleMappingCylinder ab.hom ac.hom ⟶ D := TopCat.ofHom s.fromDoubleMappingCylinder
  change pushout.inl _ _ ≫ sinCSCom ab ac ≫ TopCat.toSSet.map k =
    oneSCPro (TopCat.toSSet.map ab) ≫ TopCat.toSSet.map bd
  rw [show pushout.inl _ _ ≫ sinCSCom ab ac ≫ TopCat.toSSet.map k =
    sinCHal ab ac ≫ TopCat.toSSet.map k from pushout.inl_desc_assoc _ _ _ _]
  apply pushout.hom_ext
  · simp only [sinCHal, oneSCPro, pushout.inl_desc_assoc]
    have hk : cylHal ab ac ≫ k = fst _ _ ≫ ab ≫ bd := rfl
    rw [show sinPri (cylHal ab ac) ≫ TopCat.toSSet.map k =
      sinPri (cylHal ab ac ≫ k) by simp [sinPri, Functor.map_comp]]
    rw [hk, sinPpro, Functor.map_comp, Category.assoc]
  · simp only [sinCHal, oneSCPro,
      pushout.inr_desc_assoc, Category.id_comp, ← Functor.map_comp]
    rfl

private theorem sinSCrig {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) :
    pushout.inr _ _ ≫ sinSCol s =
      oneSCPro (TopCat.toSSet.map (TopCat.ofHom s.ac)) ≫
        TopCat.toSSet.map (TopCat.ofHom s.cd) := by
  let ab : A ⟶ B := TopCat.ofHom s.ab
  let ac : A ⟶ C := TopCat.ofHom s.ac
  let cd : C ⟶ D := TopCat.ofHom s.cd
  let k : doubleMappingCylinder ab.hom ac.hom ⟶ D := TopCat.ofHom s.fromDoubleMappingCylinder
  let e := (cylFIso ab ac).inv
  change pushout.inr _ _ ≫ sinCSCom ab ac ≫ TopCat.toSSet.map k =
    oneSCPro (TopCat.toSSet.map ac) ≫ TopCat.toSSet.map cd
  rw [show pushout.inr _ _ ≫ sinCSCom ab ac ≫ TopCat.toSSet.map k =
    sinCRHal ab ac ≫ TopCat.toSSet.map k from pushout.inr_desc_assoc _ _ _ _]
  change (sinCHal ac ab ≫ TopCat.toSSet.map e) ≫ TopCat.toSSet.map k = _
  rw [Category.assoc, ← Functor.map_comp]
  apply pushout.hom_ext
  · simp only [sinCHal, oneSCPro, pushout.inl_desc_assoc]
    have hk : cylHal ac ab ≫ e ≫ k = fst _ _ ≫ ac ≫ cd := by
      apply ConcreteCategory.hom_ext
      intro z
      exact s.comm z.1
    rw [show sinPri (cylHal ac ab) ≫ TopCat.toSSet.map (e ≫ k) =
      sinPri (cylHal ac ab ≫ e ≫ k) by simp [sinPri, Functor.map_comp]]
    rw [hk, sinPpro, Functor.map_comp, Category.assoc]
  · simp only [sinCHal, oneSCPro,
      pushout.inr_desc_assoc, Category.id_comp, ← Functor.map_comp]
    rfl

private theorem cubwRsCol (c : Cube.{u}) (hc : c.HasCGWHVertices)
    (ht : c.top.IsHomotopyPushout) (hb : c.bottom.IsHomotopyPushout) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (sinSCol c.top)).hom ∧
      IsWeakHomotopyEquivalence (SSet.toTop.map (sinSCol c.bottom)).hom :=
  ⟨weaRsSCol c.top (hc _ (by simp)) ht,
    weaRsSCol c.bottom (hc _ (by simp)) hb⟩

private theorem pullPro {T X Y P Q E : SSet.{u}}
    {j : T ⟶ X} {a : T ⟶ P} {p : X ⟶ E} {b : P ⟶ E}
    (h : IsPullback j a p b) (i : Q ⟶ Y) [HasLiftingProperty i p] :
    HasLiftingProperty i a := by
  constructor
  intro s t sq
  have hst : CommSq (s ≫ j) i p (t ≫ b) := ⟨by
    rw [Category.assoc, h.w, ← Category.assoc, sq.w, Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨h.lift hst.lift t hst.fac_right, ?_, h.lift_snd _ _ _⟩
  apply h.hom_ext
  · rw [Category.assoc, h.lift_fst, hst.fac_left]
  · rw [Category.assoc, h.lift_snd, sq.w]

private theorem simSRpul {M Y P E : SSet.{u}}
    {i : M ⟶ Y} {j : P ⟶ E} {q : P ⟶ M} {p : E ⟶ Y}
    [Fibration p] (sq : IsPullback j q p i)
    (r : Y ⟶ M) (hr : i ≫ r = 𝟙 M) (H : Y ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 Y) (h₁ : SSet.ι₁ ≫ H = r ≫ i)
    (hfix : i ▷ Δ[1] ≫ H = fst _ _ ≫ i) :
    ∃ (s : E ⟶ P) (L : E ⊗ Δ[1] ⟶ E),
      j ≫ s = 𝟙 P ∧ SSet.ι₀ ≫ L = 𝟙 E ∧ SSet.ι₁ ≫ L = s ≫ j ∧
        j ▷ Δ[1] ≫ L = fst _ _ ≫ j := by
  letI : Mono i := mono_of_mono_fac hr
  letI : Mono j := sq.mono_fst_of_mono
  let K := p ▷ Δ[1] ≫ H
  have hK₀ : SSet.ι₀ ≫ K = p := by
    simp only [K, SSet.ι₀_comp_assoc, h₀, Category.comp_id]
  have hKj : j ▷ Δ[1] ≫ K = fst _ _ ≫ j ≫ p := by
    change j ▷ Δ[1] ≫ p ▷ Δ[1] ≫ H = _
    rw [← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, hfix,
      whiskerRight_fst_assoc]
  obtain ⟨L, hstart, hLfix, hLp⟩ := extAPHor (i := j) (p := p) 0
    (fst _ _) (fst _ _ ≫ j) K
    (by rw [intSta, Category.assoc, SSet.ι₀_fst_assoc]; exact whiskerRight_fst j _ )
    (by rw [intSta, Category.assoc, hK₀])
    hKj.symm
  have hL₀ : SSet.ι₀ ≫ L = 𝟙 E := by
    rw [intSta, Category.assoc] at hstart
    let v : Δ[0] ⟶ (Λ[1, (0 : Fin 2)] : SSet) := SSet.horn.ι 0 1 (by simp)
    let u : E ⟶ E ⊗ (Λ[1, (0 : Fin 2)] : SSet) :=
      lift (𝟙 E) (SSet.const (SSet.yonedaEquiv v))
    simpa [u] using congrArg (fun t => u ≫ t) hstart
  have hL₁ : (SSet.ι₁ ≫ L) ≫ p = (p ≫ r) ≫ i := by
    rw [Category.assoc, hLp]
    simp only [K, SSet.ι₁_comp_assoc, h₁, Category.assoc]
  let s := sq.lift (SSet.ι₁ ≫ L) (p ≫ r) hL₁
  have hsj : s ≫ j = SSet.ι₁ ≫ L := sq.lift_fst _ _ _
  have hsq : s ≫ q = p ≫ r := sq.lift_snd _ _ _
  refine ⟨s, L, sq.hom_ext ?_ ?_, hL₀, hsj.symm, hLfix⟩
  · rw [Category.assoc, hsj, ← SSet.ι₁_comp_assoc, hLfix, SSet.ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, hsq, ← Category.assoc, sq.w, Category.assoc, hr,
      Category.comp_id, Category.id_comp]

private theorem weakRealization_pullbackSingularWeakEquivalence {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom)
    {P E : SSet.{u}} {p : E ⟶ TopCat.toSSet.obj Y} [Fibration p]
    {g : P ⟶ E} {a : P ⟶ TopCat.toSSet.obj X}
    (sq : IsPullback g a p (TopCat.toSSet.map f)) :
    IsWeakHomotopyEquivalence (SSet.toTop.map g).hom := by
  let i := TopCat.toSSet.map (mapPCon f)
  let b := TopCat.toSSet.map (mapPEva f)
  have hib : i ≫ b = TopCat.toSSet.map f := by rw [← TopCat.toSSet.map_comp]; rfl
  let h := (IsPullback.of_hasPullback b p).flip
  let j := h.lift g (a ≫ i) (by simpa only [Category.assoc, hib] using sq.w)
  have hj : j ≫ pullback.snd b p = g := h.lift_fst _ _ _
  have hja : j ≫ pullback.fst b p = a ≫ i := h.lift_snd _ _ _
  have hjpb : IsPullback j a (pullback.fst b p) i :=
    (show IsPullback (j ≫ pullback.snd b p) a p (i ≫ b) by rwa [hj, hib]).of_right hja h
  letI : Fibration (pullback.fst b p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro _ _ k hk
    letI := (mem_fibrations p) k hk
    exact pullPro h k
  obtain ⟨H, h₀, h₁, hfix, hr⟩ := sinMPCret f
  obtain ⟨r, L, hr', hL₀, hL₁, hLfix⟩ := simSRpul hjpb
    (TopCat.toSSet.map (mapPSou f)) hr H h₀ h₁ hfix
  rw [← hj]
  apply weaRcom
  · exact reawHEosSRet j r hr' L hL₀ hL₁ hLfix
  · apply reawHEormon
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    letI := sinMPEbLif f hf n
    exact pullPro h.flip _

private def mapPMap {A B C D : TopCat.{u}} {ac : A ⟶ C} {bd : B ⟶ D}
    (ab : A ⟶ B) (cd : C ⟶ D) (h : CommSq ab ac bd cd) :
    mapPSpa ac ⟶ mapPSpa bd :=
  TopCat.ofHom ⟨fun x => ⟨(ab x.val.1, cd.hom.comp x.val.2),
    (congrArg cd x.property).trans (ConcreteCategory.congr_hom h.w x.val.1).symm⟩,
    ((ab.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_of_continuous_uncurry
        (fun f : C(I, C) => cd.hom.comp f)
        (cd.hom.continuous.comp continuous_eval)).comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

private theorem mapPMeva {A B C D : TopCat.{u}} {ac : A ⟶ C} {bd : B ⟶ D}
    (ab : A ⟶ B) (cd : C ⟶ D) (h : CommSq ab ac bd cd) :
    mapPMap ab cd h ≫ mapPEva bd = mapPEva ac ≫ cd := rfl

private theorem mapPMcon {A B C D : TopCat.{u}} {ac : A ⟶ C} {bd : B ⟶ D}
    (ab : A ⟶ B) (cd : C ⟶ D) (h : CommSq ab ac bd cd) :
    mapPCon ac ≫ mapPMap ab cd h = ab ≫ mapPCon bd := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun _ => ?_)
  exact (ConcreteCategory.congr_hom h.w x).symm

private noncomputable def mapPCom {A B C D : TopCat.{u}} {ac : A ⟶ C} {bd : B ⟶ D}
    (ab : A ⟶ B) (cd : C ⟶ D) (h : CommSq ab ac bd cd) :
    mapPSpa ac ⟶ rawPPul cd bd :=
  (rawPPuliPul cd bd).lift
    (mapPEva ac) (mapPMap ab cd h) (mapPMeva ab cd h).symm

private theorem mapPCfst {A B C D : TopCat.{u}} {ac : A ⟶ C} {bd : B ⟶ D}
    (ab : A ⟶ B) (cd : C ⟶ D) (h : CommSq ab ac bd cd) :
    mapPCom ab cd h ≫ rawPPFst cd bd = mapPEva ac :=
  IsPullback.lift_fst _ _ _ _

private theorem mapPCsnd {A B C D : TopCat.{u}} {ac : A ⟶ C} {bd : B ⟶ D}
    (ab : A ⟶ B) (cd : C ⟶ D) (h : CommSq ab ac bd cd) :
    mapPCom ab cd h ≫ rawPPSnd cd bd = mapPMap ab cd h :=
  IsPullback.lift_snd _ _ _ _

private theorem squCS {A B C D : TopCat.{u}} (s : OMA.S_mo_321968.Square A B C D) :
    CommSq (TopCat.ofHom s.ab) (TopCat.ofHom s.ac) (TopCat.ofHom s.bd) (TopCat.ofHom s.cd) :=
  ⟨ConcreteCategory.hom_ext _ _ s.comm⟩

private def squPCom {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hA : CompactlyGeneratedSpace A) :
    A ⟶ kification (rawPPul (TopCat.ofHom s.bd) (TopCat.ofHom s.cd)) :=
  @TopCat.ofHom A (pathPullback s.bd s.cd) A.str (pathPullback s.bd s.cd).str
    (s.toPathPullback hA)

private theorem squPCom1 {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hA : CompactlyGeneratedSpace A) :
    squPCom s hA ≫
      kifCou (rawPPul (TopCat.ofHom s.bd) (TopCat.ofHom s.cd)) =
      mapPCon (TopCat.ofHom s.ab) ≫
        mapPCom (TopCat.ofHom s.ac) (TopCat.ofHom s.bd) (squCS s).flip := by
  apply (rawPPuliPul _ _).hom_ext
  · rw [Category.assoc, Category.assoc, mapPCfst]
    rfl
  · rw [Category.assoc, Category.assoc, mapPCsnd, mapPMcon]
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext rfl (ContinuousMap.ext fun _ => s.comm x)

private theorem weaHEmPCom {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hs : s.IsHomotopyCartesian) :
    IsWeakHomotopyEquivalence
      (mapPCom (TopCat.ofHom s.ac) (TopCat.ofHom s.bd) (squCS s).flip).hom := by
  obtain ⟨hA, hs⟩ := hs
  apply weaHEcpre (mapPCon (TopCat.ofHom s.ab)) _ _
    (mapPCwHEqu _)
  rw [← squPCom1 s hA]
  exact weaHEcom _ _ hs (kifCwHEqu _)

private theorem homComPCom {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hA : CompactlyGeneratedSpace A)
    (hs : IsWeakHomotopyEquivalence
      (mapPCom (TopCat.ofHom s.ac) (TopCat.ofHom s.bd) (squCS s).flip).hom) :
    s.IsHomotopyCartesian := by
  refine ⟨hA, ?_⟩
  change IsWeakHomotopyEquivalence (squPCom s hA).hom
  apply weaHEcpos (squPCom s hA)
    (kifCou _) ?_ (kifCwHEqu _)
  rw [squPCom1 s hA]
  exact weaHEcom _ _ (mapPCwHEqu _) hs

private def revCPat {X : TopCat.{u}} : C(C(I, X), C(I, X)) :=
  ⟨fun p => p.comp (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)),
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_eval.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩

private def rawPPFli {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :
    rawPPul bd cd ⟶ rawPPul cd bd :=
  TopCat.ofHom ⟨fun z => ⟨(z.val.2.1, z.val.1, revCPat z.val.2.2), by
    change z.val.2.2 (unitInterval.symm 0) = _ ∧ z.val.2.2 (unitInterval.symm 1) = _
    simpa using z.property.symm⟩,
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((revCPat (X := D)).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))).subtype_mk _⟩

private theorem rawPPFinv {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :
    rawPPFli bd cd ≫ rawPPFli cd bd = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  change z.val.2.2 (unitInterval.symm (unitInterval.symm t)) = z.val.2.2 t
  rw [unitInterval.symm_symm]

private noncomputable def rawPPFIso {B C D : TopCat.{u}} (bd : B ⟶ D) (cd : C ⟶ D) :
    rawPPul bd cd ≅ rawPPul cd bd where
  hom := rawPPFli bd cd
  inv := rawPPFli cd bd
  hom_inv_id := rawPPFinv bd cd
  inv_hom_id := rawPPFinv cd bd

private def squareFlip {A B C D : TopCat.{u}} (s : OMA.S_mo_321968.Square A B C D) :
    OMA.S_mo_321968.Square A C B D :=
  ⟨s.ac, s.ab, s.cd, s.bd, fun x => (s.comm x).symm⟩

private theorem weaHEtIso {X Y : TopCat.{u}} (e : X ≅ Y) :
    IsWeakHomotopyEquivalence e.hom.hom := by
  have : IsIso (TopCat.toSSet.map e.hom) := inferInstance
  exact weaHEosBLif e.hom (fun _ => inferInstance)

private theorem squPFli {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hA : CompactlyGeneratedSpace A) :
    squPCom s hA ≫
          kifCou (rawPPul (TopCat.ofHom s.bd) (TopCat.ofHom s.cd)) ≫
          rawPPFli (TopCat.ofHom s.bd) (TopCat.ofHom s.cd) =
        squPCom (squareFlip s) hA ≫
          kifCou (rawPPul (TopCat.ofHom s.cd) (TopCat.ofHom s.bd)) := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext fun _ => ?_))
  exact s.comm x

private theorem homCsFli {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (h : s.IsHomotopyCartesian) :
    (squareFlip s).IsHomotopyCartesian := by
  obtain ⟨hA, h⟩ := h
  refine ⟨hA, ?_⟩
  change IsWeakHomotopyEquivalence (squPCom (squareFlip s) hA).hom
  apply weaHEcpos (squPCom (squareFlip s) hA)
    (kifCou _) ?_ (kifCwHEqu _)
  change IsWeakHomotopyEquivalence
    (squPCom (squareFlip s) hA ≫
      kifCou (rawPPul (TopCat.ofHom s.cd) (TopCat.ofHom s.bd))).hom
  rw [← squPFli s hA, ← Category.assoc]
  exact weaHEcom _ _
    (weaHEcom _ _ h (kifCwHEqu _))
    (weaHEtIso (rawPPFIso _ _))

private theorem weaHEvMPCom {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hs : s.IsHomotopyCartesian) :
    IsWeakHomotopyEquivalence
      (mapPCom (TopCat.ofHom s.ab) (TopCat.ofHom s.cd) (squCS s)).hom :=
  weaHEmPCom (squareFlip s) (homCsFli s hs)

private theorem homCovMPCom {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hA : CompactlyGeneratedSpace A)
    (hs : IsWeakHomotopyEquivalence
      (mapPCom (TopCat.ofHom s.ab) (TopCat.ofHom s.cd) (squCS s)).hom) :
    s.IsHomotopyCartesian :=
  homCsFli (squareFlip s)
    (homComPCom (squareFlip s) hA hs)

private noncomputable def oneSCMap {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : CommSq f a b f') :
    SimOSCyl f ⟶ SimOSCyl f' :=
  pushout.desc ((a ▷ Δ[1]) ≫ pushout.inl _ _) (b ≫ pushout.inr _ _) (by
    rw [SSet.ι₀_comp_assoc, pushout.condition, ← reassoc_of% h.w])

private theorem oneSCMend {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : CommSq f a b f') :
    oneSCEnd f ≫ oneSCMap a b h =
      a ≫ oneSCEnd f' := by
  unfold oneSCEnd oneSCMap
  rw [Category.assoc, pushout.inl_desc, SSet.ι₁_comp_assoc]

private theorem oneSCMpro {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : CommSq f a b f') :
    oneSCMap a b h ≫ oneSCPro f' =
      oneSCPro f ≫ b := by
  apply pushout.hom_ext
  · unfold oneSCMap oneSCPro
    rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      whiskerRight_fst_assoc, Category.assoc, h.w]
  · unfold oneSCMap oneSCPro
    rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
      Category.comp_id, Category.id_comp]

private theorem relPLvMPCom {A B C D : TopCat.{u}}
    (s : OMA.S_mo_321968.Square A B C D) (hs : s.IsHomotopyCartesian) :
    RelPLif (TopCat.toSSet.map
      (mapPCom (TopCat.ofHom s.ab) (TopCat.ofHom s.cd) (squCS s)))
      (TopCat.toSSet.map (rawPPFst (TopCat.ofHom s.cd) (TopCat.ofHom s.bd))) := by
  let p := TopCat.toSSet.map (rawPPFst (TopCat.ofHom s.cd) (TopCat.ofHom s.bd))
  let f := mapPCom (TopCat.ofHom s.ab) (TopCat.ofHom s.cd) (squCS s)
  letI : Fibration (TopCat.toSSet.map (mapPEva (TopCat.ofHom s.bd))) :=
    sinMPEfib _
  letI : Fibration p := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro _ _ i hi
    letI := (mem_fibrations (TopCat.toSSet.map (mapPEva (TopCat.ofHom s.bd)))) i hi
    exact pullPro
      ((rawPPuliPul (TopCat.ofHom s.cd) (TopCat.ofHom s.bd)).map TopCat.toSSet).flip i
  letI : Fibration (TopCat.toSSet.map f ≫ p) := by
    change Fibration (TopCat.toSSet.map f ≫ TopCat.toSSet.map
      (rawPPFst (TopCat.ofHom s.cd) (TopCat.ofHom s.bd)))
    rw [← TopCat.toSSet.map_comp, mapPCfst]
    exact sinMPEfib _
  exact relativePathLifting_of_weakHomotopyEquivalence f
    (weaHEvMPCom s hs) p

private def simIEnv (X : SSet.{u}) : SSet.{u} where
  obj n := ∀ m : SimplexCategoryᵒᵖ, (n ⟶ m) → Option (X.obj m)
  map f := ↾fun a m k => a m (f ≫ k)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Category.assoc]

private def simIEInc (X : SSet.{u}) :
    X ⟶ simIEnv X where
  app _ := ↾fun x m k => some (X.map k x)
  naturality n n' f := by
    apply ConcreteCategory.hom_ext
    intro x
    funext m k
    change some (X.map k (X.map f x)) = some (X.map (f ≫ k) x)
    simp [Functor.map_comp]

private theorem monsIEInc (X : SSet.{u}) :
    Mono (simIEInc X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro x y h
  change (fun m k => some (X.map k x)) = (fun m k => some (X.map k y)) at h
  have he := congrArg (fun t : (m : SimplexCategoryᵒᵖ) → (n ⟶ m) → Option (X.obj m) => t n (𝟙 n)) h
  change some (X.map (𝟙 n) x) = some (X.map (𝟙 n) y) at he
  simpa using he

private def simEEva {X : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (a : (simIEnv X).obj n) (m : SimplexCategoryᵒᵖ) (k : n ⟶ m) :
    Option (X.obj m) :=
  (show (l : SimplexCategoryᵒᵖ) → (n ⟶ l) → Option (X.obj l) from a) m k

private noncomputable def simEExt {A B X : SSet.{u}} (i : A ⟶ B) [Mono i]
    (s : A ⟶ simIEnv X) : B ⟶ simIEnv X where
  app n := ↾fun b m k => Function.extend (i.app m)
    (fun a => simEEva (s.app m a) m (𝟙 m)) (fun _ => none) (B.map k b)
  naturality n n' f := by
    apply ConcreteCategory.hom_ext
    intro b
    funext m k
    have hk : B.map k (B.map f b) = B.map (f ≫ k) b :=
      (ConcreteCategory.congr_hom (B.map_comp f k) b).symm
    exact congrArg (Function.extend (i.app m)
      (fun a => simEEva (s.app m a) m (𝟙 m)) (fun _ => none)) hk

private theorem simEEspe {A B X : SSet.{u}} (i : A ⟶ B) [Mono i]
    (s : A ⟶ simIEnv X) : i ≫ simEExt i s = s := by
  ext n a
  funext m k
  change Function.extend (i.app m) (fun a => simEEva (s.app m a) m (𝟙 m))
    (fun _ => none) (B.map k (i.app n a)) = simEEva (s.app n a) m k
  have hi : B.map k (i.app n a) = i.app m (A.map k a) :=
    (ConcreteCategory.congr_hom (i.naturality k) a).symm
  rw [hi]
  have hmi : Mono (i.app m) := (NatTrans.mono_iff_mono_app i).mp inferInstance m
  rw [(CategoryTheory.mono_iff_injective (i.app m)).mp hmi |>.extend_apply]
  have h := ConcreteCategory.congr_hom (s.naturality k) a
  have e := congrArg (fun t => simEEva t m (𝟙 m)) h
  change _ = simEEva (s.app n a) m (k ≫ 𝟙 m) at e
  rwa [Category.comp_id] at e

private theorem simEPrlp (X Y : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (fst Y (simIEnv X)) := by
  intro A B i hi
  haveI : Mono i := hi
  constructor
  intro s t sq
  let e := simEExt i (s ≫ snd _ _)
  refine CommSq.HasLift.mk' ⟨lift t e, ?_, by simp⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa using sq.w.symm
  · simpa [e] using simEEspe i (s ≫ snd _ _)

private noncomputable def pusCMap {A X Y Z : SSet.{u}}
    {x : A ⟶ X} {y : A ⟶ Y} {z : A ⟶ Z}
    (f : X ⟶ Y) (hf : x ≫ f = y) : pushout x z ⟶ pushout y z :=
  pushout.desc (f ≫ pushout.inl y z) (pushout.inr y z) (by
    rw [← Category.assoc, hf, pushout.condition])

private theorem pusCMinl {A X Y Z : SSet.{u}}
    {x : A ⟶ X} {y : A ⟶ Y} {z : A ⟶ Z} (f : X ⟶ Y) (hf : x ≫ f = y) :
    pushout.inl x z ≫ pusCMap f hf = f ≫ pushout.inl y z :=
  pushout.inl_desc _ _ _

private theorem pusCMinr {A X Y Z : SSet.{u}}
    {x : A ⟶ X} {y : A ⟶ Y} {z : A ⟶ Z} (f : X ⟶ Y) (hf : x ≫ f = y) :
    pushout.inr x z ≫ pusCMap f hf = pushout.inr y z :=
  pushout.inr_desc _ _ _

private theorem weaRpMCLef {A X Y Z : SSet.{u}}
    {x : A ⟶ X} {y : A ⟶ Y} [Mono y] (z : A ⟶ Z)
    (f : X ⟶ Y) (hf : x ≫ f = y)
    (h : IsWeakHomotopyEquivalence (SSet.toTop.map f).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map
      (pusCMap (z := z) f hf)).hom := by
  let E := Y ⊗ simIEnv X
  let m : X ⟶ E := lift f (simIEInc X)
  let q : E ⟶ Y := fst _ _
  have hmq : m ≫ q = f := by simp [m, q]
  let w := x ≫ m
  have hwq : w ≫ q = y := by simp [w, hmq, hf]
  have hq := simEPrlp X Y
  have hwq' := reawHEormon q hq
  have hwm : IsWeakHomotopyEquivalence (SSet.toTop.map m).hom := by
    apply weaRcpos m q _ hwq'
    rwa [hmq]
  letI : Mono (simIEInc X) :=
    monsIEInc X
  letI : Mono m := mono_of_mono_fac (lift_snd f (simIEInc X))
  letI : HasLiftingProperty y q := hq y (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq w y q (𝟙 Y) := ⟨hwq.trans (Category.comp_id _).symm⟩
  let s : Y ⟶ E := sq.lift
  have hs : y ≫ s = w := sq.fac_left
  have hsq : s ≫ q = 𝟙 Y := sq.fac_right
  letI : Mono s := mono_of_mono_fac hsq
  have hws : IsWeakHomotopyEquivalence (SSet.toTop.map s).hom := by
    apply weaRcpos s q _ hwq'
    rw [hsq]
    exact weaRoiso _
  let F := pusCMap (z := z) m (show x ≫ m = w from rfl)
  let S := pusCMap (z := z) s hs
  let Q := pusCMap (z := z) q hwq
  have hp {T U : SSet.{u}} (a : A ⟶ T) (b : A ⟶ U) (l : T ⟶ U)
      (hl : a ≫ l = b) :
      IsPushout l (pushout.inl a z) (pushout.inl b z)
        (pusCMap (z := z) l hl) := by
    apply IsPushout.of_left (t := IsPushout.of_hasPushout a z)
    · rw [hl, pusCMinr]
      exact IsPushout.of_hasPushout b z
    · rw [pusCMinl]
  have hF : IsPushout m (pushout.inl x z) (pushout.inl w z) F := hp x w m rfl
  have hS : IsPushout s (pushout.inl y z) (pushout.inl w z) S := hp y w s hs
  have hSQ : S ≫ Q = 𝟙 _ := by
    dsimp only [S, Q]
    apply pushout.hom_ext
    · rw [reassoc_of% (pusCMinl s hs), pusCMinl,
        reassoc_of% hsq, Category.comp_id]
    · rw [reassoc_of% (pusCMinr s hs), pusCMinr, Category.comp_id]
  have hFQ : F ≫ Q =
      pusCMap (z := z) f hf := by
    dsimp only [F, Q]
    apply pushout.hom_ext
    · rw [reassoc_of% (pusCMinl m rfl), pusCMinl,
        reassoc_of% hmq, pusCMinl]
    · rw [reassoc_of% (pusCMinr m rfl), pusCMinr, pusCMinr]
  have hQ : IsWeakHomotopyEquivalence (SSet.toTop.map Q).hom := by
    apply weaRcpre S Q _ (weaRpOMon hS hws)
    rw [hSQ]
    exact weaRoiso _
  rw [← hFQ]
  exact weaRcom _ _ (weaRpOMon hF hwm) hQ

private theorem fibopul {X Y E B : SSet.{u}}
    {j : X ⟶ E} {q : X ⟶ Y} {p : E ⟶ B} {b : Y ⟶ B} [Fibration p]
    (h : IsPullback j q p b) : Fibration q := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A Z i hi
  letI := (mem_fibrations p) i hi
  exact pullPro h i

private theorem fibocom {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Fibration f] [Fibration g] : Fibration (f ≫ g) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  letI := (mem_fibrations f) i hi
  letI := (mem_fibrations g) i hi
  infer_instance

private theorem fibomrlp {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp f) : Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  exact h i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)

private theorem RelPLif.of_monomorphism_rlp
    {X Y B : SSet.{u}} {f : X ⟶ Y} (p : Y ⟶ B)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    RelPLif f p := by
  intro n a b hab
  letI := h ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq a ∂Δ[n].ι f b := ⟨hab⟩
  exact ⟨sq.lift, fst _ _ ≫ b, sq.fac_left, by simp,
    by simp [sq.fac_right], by rw [whiskerRight_fst_assoc, hab], by simp⟩

private theorem RelPLif.of_iso_domain {X Y E B : SSet.{u}}
    (e : X ≅ Y) {f : Y ⟶ E} {p : E ⟶ B}
    (h : RelPLif (e.hom ≫ f) p) : RelPLif f p := by
  intro n a b hab
  obtain ⟨g, H, hg, h₀, h₁, hS, hB⟩ := h n (a ≫ e.inv) b (by simpa using hab)
  exact ⟨g ≫ e.hom, H, by simp [reassoc_of% hg], h₀,
    by simpa only [Category.assoc] using h₁, by simpa using hS, hB⟩

private theorem RelPLif.of_graph {X Y B : SSet.{u}} {f : X ⟶ Y} {p : Y ⟶ B}
    (h : RelPLif f p) (e : X ⟶ simIEnv X) :
    RelPLif (lift f e) (fst _ _ ≫ p) := by
  intro n a b hab
  have hab' : a ≫ f = ∂Δ[n].ι ≫ b ≫ fst _ _ := by
    simpa using congrArg (fun t => t ≫ fst _ _) hab
  obtain ⟨g, H, hg, h₀, h₁, hS, hB⟩ := h n a (b ≫ fst _ _) hab'
  have hbg : (∂Δ[n] : (Δ[n] : SSet).Subcomplex).ι ≫ (b ≫ snd _ _) =
      (∂Δ[n] : (Δ[n] : SSet).Subcomplex).ι ≫ (g ≫ e) := by
    rw [reassoc_of% hg]
    simpa using (congrArg (fun t => t ≫ snd _ _) hab).symm
  let W := simIEnv X
  have hW : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from W) := by
    intro A Z i hi
    letI : Mono i := hi
    constructor
    intro s t sq
    exact CommSq.HasLift.mk' ⟨simEExt i s,
      simEEspe i s, terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨K, hK₀, hK₁, hKS, _⟩ := filRPri
    (S := (∂Δ[n] : (Δ[n] : SSet).Subcomplex)) hW hbg (terminalIsTerminal.hom_ext _ _)
  refine ⟨g, lift H K, hg, ?_, ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> first
    | simpa only [Category.assoc, lift_fst, lift_snd] using h₀
    | simpa only [Category.assoc, lift_fst, lift_snd] using hK₀
  · apply CartesianMonoidalCategory.hom_ext <;> first
    | simpa only [Category.assoc, lift_fst, lift_snd] using h₁
    | simpa only [Category.assoc, lift_fst, lift_snd] using hK₁
  · apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst] using hS
    · simp only [Category.assoc, lift_snd, hKS]
      simpa only [Category.assoc, lift_snd] using
        congrArg (fun t => fst _ _ ≫ t ≫ snd _ _) hab.symm
  · simpa only [lift_fst_assoc, Category.assoc] using hB

private theorem strMLeg {A B M E : SSet.{u}} {b : A ⟶ B} [Mono b]
    {p : E ⟶ B} [Fibration p] {a : M ⟶ A} {f : M ⟶ E}
    (hf : f ≫ p = a ≫ b) (hm : IsMinimal a)
    (hl : RelPLif (pullback.lift f a hf) (pullback.snd p b)) :
    ∃ (N : SSet) (i : M ⟶ N) (q : N ⟶ B) (j : N ⟶ E),
      IsPullback i a q b ∧ IsMinimal q ∧ Fibration q ∧
      j ≫ p = q ∧ i ≫ j = f ∧ RelPLif j p := by
  let W := simIEnv M
  let e : M ⟶ W := simIEInc M
  letI : Mono e := monsIEInc M
  let E' := E ⊗ W
  let pr : E' ⟶ E := fst _ _
  let p' : E' ⟶ B := pr ≫ p
  let F : M ⟶ E' := lift f e
  have hF : F ≫ p' = a ≫ b := by simp [F, p', pr, hf]
  letI : Mono F := mono_of_mono_fac (lift_snd f e)
  have hpr := simEPrlp M E
  letI : Fibration pr := fibomrlp hpr
  letI : Fibration p' := fibocom pr p
  let R := SSet.Subcomplex.range b
  let Q := R.preimage p'
  let T := SSet.Subcomplex.range F
  let ib : A ⟶ R := Subfunctor.toRange b
  let iF : M ⟶ T := Subfunctor.toRange F
  have hb : ib ≫ R.ι = b := rfl
  have hFι : iF ≫ T.ι = F := rfl
  haveI : IsIso ib := isIso_of_mono_of_epi _
  haveI : IsIso iF := isIso_of_mono_of_epi _
  have hTQ : T ≤ Q := by
    intro n x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨a.app n y, (ConcreteCategory.congr_hom (NatTrans.congr_app hF n) y).symm⟩
  let t : (T : SSet) ⟶ Q := SSet.Subcomplex.homOfLE hTQ
  let w := R.fromPreimage p'
  have ht : iF ≫ t ≫ w = a ≫ ib := by
    rw [← cancel_mono R.ι]
    change iF ≫ t ≫ w ≫ R.ι = (a ≫ ib) ≫ R.ι
    rw [Category.assoc a, hb, show w ≫ R.ι = Q.ι ≫ p' from
      (preSPul R p').w.symm, SSet.Subcomplex.homOfLE_ι_assoc,
      ← Category.assoc iF, hFι, hF]
  have htm : IsMinimal (t ≫ w) := by
    intro n x y h
    have het : (asIso iF).inv ≫ a = t ≫ w ≫ (asIso ib).inv := by
      rw [← cancel_mono ib]
      simpa [reassoc_of% ht] using congrArg (fun k => (asIso iF).inv ≫ k) ht.symm
    have hxy := hm n _ _ (fibRmap (asIso iF).inv (asIso ib).inv het h)
    have hmono : Mono ((asIso iF).inv.app (op ⦋n⦌)) :=
      (NatTrans.mono_iff_mono_app _).mp inferInstance _
    exact (CategoryTheory.mono_iff_injective _).mp hmono hxy
  let k := pullback.lift f a hf
  let P := pullback p b
  let pp : P ⟶ A := pullback.snd p b
  let d : P ⊗ W ⟶ Q := (preSPul R p').lift
    (lift (fst _ _ ≫ pullback.fst p b) (snd _ _)) (fst _ _ ≫ pp ≫ ib) (by
      change lift _ _ ≫ fst _ _ ≫ p = _
      simp only [lift_fst_assoc, Category.assoc, hb, pp, pullback.condition])
  have hd₁ : d ≫ Q.ι = lift (fst _ _ ≫ pullback.fst p b) (snd _ _) :=
    (preSPul R p').lift_fst _ _ _
  have hd₂ : d ≫ w = fst _ _ ≫ pp ≫ ib :=
    (preSPul R p').lift_snd _ _ _
  have hdF : lift k e ≫ d = iF ≫ t := by
    rw [← cancel_mono Q.ι, Category.assoc, hd₁, Category.assoc, SSet.Subcomplex.homOfLE_ι, hFι]
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst, lift_fst_assoc, k, F] using pullback.lift_fst f a hf
    · simp only [Category.assoc, lift_snd, lift_snd_assoc, F]
  haveI : IsIso d := by
    let c : (Q : SSet) ⟶ P := pullback.lift (Q.ι ≫ pr) (w ≫ (asIso ib).inv) (by
      rw [Category.assoc, show pr ≫ p = p' by rfl, (preSPul R p').w,
        Category.assoc, ← hb]
      change w ≫ R.ι = w ≫ (asIso ib).inv ≫ (asIso ib).hom ≫ R.ι
      simp only [Iso.inv_hom_id_assoc])
    let s : (Q : SSet) ⟶ P ⊗ W := lift c (Q.ι ≫ snd _ _)
    have hd₁a : d ≫ Q.ι ≫ pr = fst _ _ ≫ pullback.fst p b := by
      simp only [← Category.assoc, hd₁, pr, lift_fst]
    have hd₁b : d ≫ Q.ι ≫ snd _ _ = snd _ _ := by rw [← Category.assoc, hd₁, lift_snd]
    refine ⟨⟨s, ?_, ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp]
        apply pullback.hom_ext
        · simpa only [c, pullback.lift_fst, Category.assoc] using hd₁a
        · simp only [c, pullback.lift_snd, Category.assoc, reassoc_of% hd₂]
          change fst P W ≫ pp ≫ (asIso ib).hom ≫ (asIso ib).inv = fst P W ≫ pp
          rw [Iso.hom_inv_id, Category.comp_id]
      · rw [Category.assoc, lift_snd, hd₁b, Category.id_comp]
    · rw [← cancel_mono Q.ι, Category.assoc, hd₁, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · change s ≫ lift (fst P W ≫ pullback.fst p b) (snd P W) ≫ pr = Q.ι ≫ pr
        rw [lift_fst, ← Category.assoc, show s ≫ fst P W = c from lift_fst _ _, pullback.lift_fst]
      · change s ≫ lift (fst P W ≫ pullback.fst p b) (snd P W) ≫ snd E W = Q.ι ≫ snd E W
        rw [lift_snd]
        exact lift_snd _ _
  have hlt : RelPLif t w := by
    apply RelPLif.of_iso_domain (asIso iF)
    have hgraph := hl.of_graph e
    intro n a' g hg
    have hga : a' ≫ lift k e = ∂Δ[n].ι ≫ g ≫ inv d := by
      have hg' : a' ≫ lift k e ≫ d = ∂Δ[n].ι ≫ g := by simpa [hdF] using hg
      simpa [Category.assoc] using congrArg (fun h => h ≫ inv d) hg'
    obtain ⟨l, H, h₀, h₁, h₂, h₃, h₄⟩ := hgraph n a' (g ≫ inv d) hga
    refine ⟨l, H ≫ d, h₀, ?_, ?_, ?_, ?_⟩
    · simp [reassoc_of% h₁]
    · rw [reassoc_of% h₂]
      change l ≫ lift k e ≫ d = l ≫ iF ≫ t
      rw [hdF]
    · rw [reassoc_of% h₃]
      change fst _ _ ≫ a' ≫ lift k e ≫ d = fst _ _ ≫ a' ≫ iF ≫ t
      rw [hdF]
    · change H ≫ d ≫ w = _
      rw [hd₂]
      have he : (H ≫ fst P W ≫ pp) ≫ ib = ((fst _ _ ≫ g ≫ inv d) ≫ fst P W ≫ pp) ≫ ib := by
        apply congrArg (fun z => z ≫ ib)
        simpa only [Category.assoc, pp, P, W] using h₄
      simpa only [Category.assoc, ← hd₂, IsIso.inv_hom_id_assoc] using he
  obtain ⟨N, hTN, hcart, hmin, hfib, H, r, h₀, h₁, hr, hbase, hfix⟩ :=
    strMSLeg hTQ htm hlt
  let i := iF ≫ SSet.Subcomplex.homOfLE hTN
  let q := N.ι ≫ p'
  let j := N.ι ≫ pr
  refine ⟨N, i, q, j, ?_, hmin, hfib, by simp [j, q, p'], ?_, ?_⟩
  · exact hcart.of_iso' (asIso iF) (Iso.refl _) (asIso ib) (Iso.refl _)
      (by simp [i]) ht (by simp [q]) (by simp [hb])
  · simp only [i, j, Category.assoc, SSet.Subcomplex.homOfLE_ι_assoc, ← Category.assoc iF,
      hFι, F, pr, lift_fst]
  · exact (RelPLif.of_monomorphism_rlp p hpr).comp
      (RelPLif.of_retract r H hr h₀ h₁ hbase hfix)

private theorem RelPLif.factorHomotopy {A X M E B : SSet.{u}}
    (i : A ⟶ X) [Mono i] {j : M ⟶ E} {p : E ⟶ B} [Fibration p]
    (h : RelPLif j p) (a : A ⟶ M) (f : X ⟶ E)
    (ha : i ≫ f = a ≫ j) :
    ∃ (l : X ⟶ M) (H : X ⊗ Δ[1] ⟶ E),
      i ≫ l = a ∧ SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = l ≫ j ∧
      i ▷ Δ[1] ≫ H = fst _ _ ≫ a ≫ j ∧ H ≫ p = fst _ _ ≫ f ≫ p ∧
      l ≫ j ≫ p = f ≫ p := by
  let s := lifFPat (j := j) (p := p) (fst _ _ ≫ a ≫ j) (a ≫ j ≫ p) a
    (by simp) (by simp)
  have hs : fibPHom s = fst _ _ ≫ a ≫ j := lifFPHom _ _ _ _ _
  have sq : CommSq s i (fibPSta j p) f := ⟨by
    rw [← fibPHSta, hs, SSet.ι₀_fst_assoc, ha]⟩
  letI := h.rlp i (MorphismProperty.monomorphisms.infer_property _)
  have h₁ := fibPHEnd sq.lift
  have hb : fibPHom sq.lift ≫ p = fst _ _ ≫ f ≫ p := by
    rw [fibPHBas, reassoc_of% sq.fac_right]
  refine ⟨sq.lift ≫ fibPEnd j p, fibPHom sq.lift, ?_, ?_, ?_, ?_, hb, ?_⟩
  · rw [← Category.assoc, sq.fac_left]
    exact lifFPend _ _ _ _ _
  · rw [fibPHSta, sq.fac_right]
  · simpa only [Category.assoc] using h₁
  · rw [← fibPHLef, sq.fac_left, hs]
  · rw [Category.assoc, ← reassoc_of% h₁, hb, SSet.ι₁_fst_assoc]

private theorem weakRealization_of_relativePathLifting {X E B : SSet.{u}}
    {j : X ⟶ E} {p : E ⟶ B} [Fibration p] (h : RelPLif j p) :
    IsWeakHomotopyEquivalence (SSet.toTop.map j).hom := by
  let W := simIEnv X
  let e := simIEInc X
  letI : Mono e := monsIEInc X
  let j' : X ⟶ E ⊗ W := lift j e
  let pr : E ⊗ W ⟶ E := fst _ _
  letI : Mono j' := mono_of_mono_fac (lift_snd j e)
  have hpr' := simEPrlp X E
  letI : Fibration pr := fibomrlp hpr'
  letI : Fibration (pr ≫ p) := fibocom pr p
  have hg : RelPLif j' (pr ≫ p) := h.of_graph e
  obtain ⟨H, r, h₀, h₁, hr, _, hfix⟩ := strRORlp hg.rlp
  have wj := reawHEosSRet j' r hr H h₀ h₁ hfix
  have wp := reawHEormon pr hpr'
  simpa only [j', pr, lift_fst] using weaRcom j' pr wj wp

private theorem weaRiEnd (A : SSet.{u}) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.ι₁ : A ⟶ A ⊗ Δ[1])).hom := by
  have w : IsWeakHomotopyEquivalence (SSet.toTop.map (fst A Δ[1])).hom := by
    apply weaRcpre SSet.ι₀ _ _ (weaRiSta A)
    rw [SSet.ι₀_fst]
    exact weaRoiso _
  apply weaRcpos _ _ _ w
  rw [SSet.ι₁_fst]
  exact weaRoiso _

private theorem weaRosHom {X Y : SSet.{u}}
    {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g)
    (h : IsWeakHomotopyEquivalence (SSet.toTop.map f).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map g).hom := by
  rw [← h₀] at h
  rw [← h₁]
  exact weaRcom _ _ (weaRiEnd X)
    (weaRcpre _ _ h (weaRiSta X))

private theorem weaRpMMCen
    {A B C A' B' C' : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} [Mono f] [Mono g]
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} [Mono f'] [Mono g']
    (a : A ⟶ A') [Mono a] (b : B ⟶ B') (c : C ⟶ C')
    (hb : f ≫ b = a ≫ f') (hc : g ≫ c = a ≫ g')
    (wa : IsWeakHomotopyEquivalence (SSet.toTop.map a).hom)
    (wb : IsWeakHomotopyEquivalence (SSet.toTop.map b).hom)
    (wc : IsWeakHomotopyEquivalence (SSet.toTop.map c).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (pushout.map f g f' g' b c a hb hc)).hom := by
  let vl := pushout.inl a f
  let vr := pushout.inl a g
  let lb := pushout.inr a f
  let rc := pushout.inr a g
  let P := pushout vl vr
  let L : B ⟶ P := lb ≫ pushout.inl vl vr
  let R : C ⟶ P := rc ≫ pushout.inr vl vr
  let s := vl ≫ pushout.inl vl vr
  have hs : s = vr ≫ pushout.inr vl vr := pushout.condition
  have hl : f ≫ L = a ≫ s := by
    change f ≫ pushout.inr a f ≫ _ = a ≫ pushout.inl a f ≫ _
    rw [pushout.condition_assoc]
  have hr : g ≫ R = a ≫ s := by
    rw [hs]
    change g ≫ pushout.inr a g ≫ _ = a ≫ pushout.inl a g ≫ _
    rw [pushout.condition_assoc]
  let d : pushout f g ⟶ P := pushout.desc L R (hl.trans hr.symm)
  have hdl : pushout.inl f g ≫ d = L := pushout.inl_desc _ _ _
  have hdr : pushout.inr f g ≫ d = R := pushout.inr_desc _ _ _
  have hd : IsPushout a (f ≫ pushout.inl f g) s d := by
    apply IsPushout.of_isColimit' ⟨by rw [Category.assoc, hdl, hl]⟩
    refine PushoutCocone.IsColimit.mk _ (fun z ↦ ?_) ?_ ?_ ?_
    · have hz : a ≫ z.inl = g ≫ pushout.inr f g ≫ z.inr := by
        rw [← pushout.condition_assoc]
        simpa only [Category.assoc] using z.condition
      refine pushout.desc (pushout.desc z.inl (pushout.inl f g ≫ z.inr)
        (by simpa only [Category.assoc] using z.condition))
        (pushout.desc z.inl (pushout.inr f g ≫ z.inr) hz) ?_
      simp only [vl, vr, pushout.inl_desc]
    · intro z
      simp only [s, Category.assoc, pushout.inl_desc]
      change pushout.inl a f ≫ pushout.desc _ _ _ = _
      rw [pushout.inl_desc]
    · intro z
      apply pushout.hom_ext
      · rw [← Category.assoc, hdl]
        simp only [L, Category.assoc, pushout.inl_desc]
        exact pushout.inr_desc _ _ _
      · rw [← Category.assoc, hdr]
        simp only [R, Category.assoc, pushout.inr_desc]
        exact pushout.inr_desc _ _ _
    · intro z m hs' hd'
      apply pushout.hom_ext <;> apply pushout.hom_ext
      · simp only [Category.assoc, pushout.inl_desc]
        simpa only [s, Category.assoc] using hs'
      · simp only [Category.assoc, pushout.inl_desc]
        change _ = pushout.inr a f ≫ pushout.desc _ _ _
        rw [pushout.inr_desc]
        have hh := congrArg (fun j => pushout.inl f g ≫ j) hd'
        change pushout.inl f g ≫ d ≫ m = _ at hh
        rw [reassoc_of% hdl] at hh
        simpa only [L, Category.assoc] using hh
      · simp only [Category.assoc, pushout.inr_desc]
        change _ = pushout.inl a g ≫ pushout.desc _ _ _
        rw [pushout.inl_desc]
        simpa only [hs, Category.assoc] using hs'
      · simp only [Category.assoc, pushout.inr_desc]
        have hh := congrArg (fun j => pushout.inr f g ≫ j) hd'
        change pushout.inr f g ≫ d ≫ m = _ at hh
        rw [reassoc_of% hdr] at hh
        simpa only [R, Category.assoc] using hh
  have wd := weaRpOMon hd wa
  let b' : pushout a f ⟶ B' := pushout.desc f' b hb.symm
  let c' : pushout a g ⟶ C' := pushout.desc g' c hc.symm
  have b₀ : vl ≫ b' = f' := pushout.inl_desc _ _ _
  have c₀ : vr ≫ c' = g' := pushout.inl_desc _ _ _
  have b₁ : lb ≫ b' = b := pushout.inr_desc _ _ _
  have c₁ : rc ≫ c' = c := pushout.inr_desc _ _ _
  have wB' : IsWeakHomotopyEquivalence (SSet.toTop.map b').hom := by
    apply weaRcpre lb b' (by rwa [b₁])
    exact weaRpOMon (IsPushout.of_hasPushout a f) wa
  have wC' : IsWeakHomotopyEquivalence (SSet.toTop.map c').hom := by
    apply weaRcpre rc c' (by rwa [c₁])
    exact weaRpOMon (IsPushout.of_hasPushout a g) wa
  let x := pusCMap (z := vr) b' b₀
  let y := pushout.desc (pushout.inl f' g') (c' ≫ pushout.inr f' g')
    (by rw [← Category.assoc, c₀, pushout.condition])
  have wx : IsWeakHomotopyEquivalence (SSet.toTop.map x).hom :=
    weaRpMCLef vr b' b₀ wB'
  have wy : IsWeakHomotopyEquivalence (SSet.toTop.map y).hom := by
    let e := pushoutSymmetry f' vr
    let e' := pushoutSymmetry g' f'
    have h : y = e.hom ≫ pusCMap (z := f') c' c₀ ≫ e'.hom := by
      apply pushout.hom_ext
      · rw [show pushout.inl f' vr ≫ y = pushout.inl f' g' from pushout.inl_desc _ _ _]
        rw [← Category.assoc, show pushout.inl f' vr ≫ e.hom = pushout.inr vr f' by simp [e],
          reassoc_of% (pusCMinr (z := f') c' c₀)]
        simp [e']
      · rw [show pushout.inr f' vr ≫ y = c' ≫ pushout.inr f' g' from pushout.inr_desc _ _ _]
        rw [← Category.assoc, show pushout.inr f' vr ≫ e.hom = pushout.inl vr f' by simp [e],
          reassoc_of% (pusCMinl (z := f') c' c₀)]
        simp [e']
    rw [h]
    exact weaRcom _ _ (weaRoiso e.hom)
      (weaRcom _ _ (weaRpMCLef f' c' c₀ wC')
        (weaRoiso e'.hom))
  have he : pushout.map f g f' g' b c a hb hc = d ≫ x ≫ y := by
    apply pushout.hom_ext
    · simp only [pushout.map, pushout.inl_desc, reassoc_of% hdl]
      change _ = (lb ≫ pushout.inl vl vr) ≫ x ≫ y
      rw [Category.assoc, reassoc_of% (pusCMinl (z := vr) b' b₀),
        show pushout.inl f' vr ≫ y = pushout.inl f' g' from pushout.inl_desc _ _ _,
        ← Category.assoc, b₁]
    · simp only [pushout.map, pushout.inr_desc, reassoc_of% hdr]
      change _ = (rc ≫ pushout.inr vl vr) ≫ x ≫ y
      rw [Category.assoc, reassoc_of% (pusCMinr (z := vr) b' b₀),
        show pushout.inr f' vr ≫ y = c' ≫ pushout.inr f' g' from pushout.inr_desc _ _ _,
        ← Category.assoc, c₁]
  rw [he]
  exact weaRcom _ _ wd (weaRcom _ _ wx wy)

private theorem monoSCEnd {A B : SSet.{u}} (f : A ⟶ B) :
    Mono (oneSCEnd f) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [CategoryTheory.mono_iff_injective]
  intro x y hxy
  let h := (IsPushout.of_hasPushout (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) f).map
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌))
  let chooseEndpoint : (A ⊗ Δ[1]).obj (op ⦋n⦌) ⟶ Option (A.obj (op ⦋n⦌)) :=
    ↾fun z => if z.2 (0 : Fin (n + 1)) = 1 then some z.1 else none
  let noEndpoint : B.obj (op ⦋n⦌) ⟶ Option (A.obj (op ⦋n⦌)) := ↾fun _ => none
  have hcompat : SSet.ι₀.app (op ⦋n⦌) ≫ chooseEndpoint = f.app (op ⦋n⦌) ≫ noEndpoint := by
    apply ConcreteCategory.hom_ext
    intro z
    change (if (SSet.ι₀.app (op ⦋n⦌) z).2 (0 : Fin (n + 1)) = 1
      then some (SSet.ι₀.app (op ⦋n⦌) z).1 else none) = none
    simp
  let d := h.desc chooseEndpoint noEndpoint hcompat
  have hd (z : A.obj (op ⦋n⦌)) : d ((oneSCEnd f).app (op ⦋n⦌) z) = some z := by
    change d ((pushout.inl SSet.ι₀ f).app (op ⦋n⦌) (SSet.ι₁.app (op ⦋n⦌) z)) = _
    have hh := ConcreteCategory.congr_hom (h.inl_desc chooseEndpoint noEndpoint hcompat)
      (SSet.ι₁.app (op ⦋n⦌) z)
    change d ((pushout.inl SSet.ι₀ f).app (op ⦋n⦌) (SSet.ι₁.app (op ⦋n⦌) z)) =
      chooseEndpoint (SSet.ι₁.app (op ⦋n⦌) z) at hh
    rw [hh]
    change (if (1 : Fin 2) = 1 then some z else none) = some z
    rw [if_pos rfl]
  exact Option.some.inj ((hd x).symm.trans ((congrArg d hxy).trans (hd y)))

private theorem weaRoSCMap
    {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : CommSq f a b f')
    (w : IsWeakHomotopyEquivalence (SSet.toTop.map b).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (oneSCMap a b h)).hom := by
  apply weaRcpos _ (oneSCPro f') _
    (weaRoSCPro f')
  rw [oneSCMpro]
  exact weaRcom _ _ (weaRoSCPro f) w

private theorem strCLeg {A B M E : SSet.{u}} {f : A ⟶ B}
    {p : E ⟶ B} [Fibration p] {a : M ⟶ A} {j : M ⟶ E}
    (hj : j ≫ p = a ≫ f) (hm : IsMinimal a)
    (h : RelPLif (pullback.lift j a hj) (pullback.snd p f)) :
    ∃ (N : SSet) (i : M ⟶ N) (q : N ⟶ SimOSCyl f)
      (k : N ⟶ pullback p (oneSCPro f)),
      IsPullback i a q (oneSCEnd f) ∧ IsMinimal q ∧ Fibration q ∧
      k ≫ pullback.snd _ _ = q ∧ i ≫ k ≫ pullback.fst _ _ = j ∧
      RelPLif k (pullback.snd _ _) := by
  let L := SimOSCyl f
  let b := oneSCEnd f
  let r := oneSCPro f
  have hbr : b ≫ r = f := oneSCPend f
  let P := pullback p r
  let pr : P ⟶ E := pullback.fst p r
  let v : P ⟶ L := pullback.snd p r
  have hP : IsPullback pr v p r := IsPullback.of_hasPullback p r
  letI : Fibration v := fibopul hP
  letI : Mono b := monoSCEnd f
  let F : M ⟶ P := pullback.lift j (a ≫ b) (by rw [Category.assoc, hbr, hj])
  have hF : F ≫ v = a ≫ b := pullback.lift_snd _ _ _
  have hFj : F ≫ pr = j := pullback.lift_fst _ _ _
  let Q := pullback v b
  let q : Q ⟶ A := pullback.snd v b
  let x : Q ⟶ P := pullback.fst v b
  have hQ : IsPullback x q v b := IsPullback.of_hasPullback v b
  have houter : IsPullback (x ≫ pr) q p f := hbr ▸ hQ.paste_horiz hP
  let s := houter.isoPullback.hom
  have hs₁ : s ≫ pullback.fst p f = x ≫ pr := houter.isoPullback_hom_fst
  have hs₂ : s ≫ pullback.snd p f = q := houter.isoPullback_hom_snd
  let t : M ⟶ Q := pullback.lift F a hF
  have ht₁ : t ≫ x = F := pullback.lift_fst _ _ _
  have ht₂ : t ≫ q = a := pullback.lift_snd _ _ _
  have ht : t ≫ s = pullback.lift j a hj := by
    apply pullback.hom_ext
    · rw [Category.assoc, hs₁, ← Category.assoc, ht₁, hFj, pullback.lift_fst]
    · rw [Category.assoc, hs₂, ht₂, pullback.lift_snd]
  have hpull : IsPullback s q (pullback.snd p f) (𝟙 A) := by
    letI : IsIso s := inferInstanceAs (IsIso houter.isoPullback.hom)
    exact IsPullback.of_horiz_isIso ⟨by rw [hs₂, Category.comp_id]⟩
  have hlt : RelPLif t q := by
    apply RelPLif.baseChange (b := 𝟙 A) (m := 𝟙 M)
      (j := pullback.lift j a hj) (p := pullback.snd p f) (e := s) _ hpull
      (by simpa only [Category.id_comp] using ht) h
    have he : t ≫ q = pullback.lift j a hj ≫ pullback.snd p f := ht₂.trans (pullback.lift_snd _ _ _).symm
    rw [he]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨N, i, q', k, hcart, hmin, hfib, hk, hi, hl⟩ := strMLeg hF hm hlt
  exact ⟨N, i, q', k, hcart, hmin, hfib, hk, by rw [← Category.assoc, hi, hFj], hl⟩

private def oneSIMin {m : SimplexCategory} (x y : (Δ[1] : SSet.{u}).obj (op m)) :
    (Δ[1] : SSet.{u}).obj (op m) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => min ((SSet.stdSimplex.objEquiv x).toOrderHom i)
      ((SSet.stdSimplex.objEquiv y).toOrderHom i),
      fun _ _ hij => min_le_min
        ((SSet.stdSimplex.objEquiv x).toOrderHom.monotone hij)
        ((SSet.stdSimplex.objEquiv y).toOrderHom.monotone hij)⟩)

private noncomputable def oneSCCPro (A : SSet.{u}) :
    (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ A ⊗ Δ[1] where
  app _ := ↾fun x => (x.1.1, oneSIMin x.1.2 x.2)
  naturality m n g := by
    rfl

private theorem oneSCCPsta (A : SSet.{u}) :
    SSet.ι₀ ≫ oneSCCPro A = fst A Δ[1] ≫ SSet.ι₀ := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨n⟩⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · rfl
  · apply SSet.stdSimplex.ext
    intro i
    change min (x.2 i) 0 = 0
    exact min_eq_right (Fin.zero_le _)

private theorem oneSCCPend (A : SSet.{u}) :
    SSet.ι₁ ≫ oneSCCPro A = 𝟙 (A ⊗ Δ[1]) := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨n⟩⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · rfl
  · apply SSet.stdSimplex.ext
    intro i
    change min (x.2 i) (Fin.last 1) = x.2 i
    exact min_eq_left (Fin.le_last _)

private theorem oneSCCPsid (A : SSet.{u}) :
    (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ▷ Δ[1] ≫ oneSCCPro A =
      fst A Δ[1] ≫ SSet.ι₀ := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨n⟩⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · rfl
  · apply SSet.stdSimplex.ext
    intro i
    change min 0 (x.2 i) = 0
    exact min_eq_left (Fin.zero_le _)

private theorem oneSCCon {A B : SSet.{u}} (f : A ⟶ B) :
    ∃ H : SimOSCyl f ⊗ Δ[1] ⟶ SimOSCyl f,
      SSet.ι₀ ≫ H = oneSCPro f ≫ pushout.inr SSet.ι₀ f ∧
      SSet.ι₁ ≫ H = 𝟙 _ ∧ H ≫ oneSCPro f = fst _ _ ≫ oneSCPro f ∧
      pushout.inr SSet.ι₀ f ▷ Δ[1] ≫ H = fst _ _ ≫ pushout.inr SSet.ι₀ f := by
  let L := SimOSCyl f
  let inl : A ⊗ Δ[1] ⟶ L := pushout.inl SSet.ι₀ f
  let inr : B ⟶ L := pushout.inr SSet.ι₀ f
  let p := oneSCPro f
  have hPl : inl ≫ p = fst _ _ ≫ f := pushout.inl_desc _ _ _
  have hPr : inr ≫ p = 𝟙 B := oneSCPinr f
  let K := oneSCCPro A
  have hKp : K ≫ fst A Δ[1] = fst _ _ ≫ fst _ _ := rfl
  have h := IsPushout.of_hasPushout (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) f
  have hT := h.map (tensorRight (Δ[1] : SSet.{u}))
  have hc : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ▷ Δ[1] ≫ K ≫ inl =
      f ▷ Δ[1] ≫ fst B Δ[1] ≫ inr := by
    rw [whiskerRight_fst_assoc, reassoc_of% (oneSCCPsid A)]
    exact congrArg (fun k => fst A Δ[1] ≫ k) h.w
  let H := hT.desc (K ≫ inl) (fst _ _ ≫ inr) hc
  have hl : inl ▷ Δ[1] ≫ H = K ≫ inl := hT.inl_desc _ _ _
  have hr : inr ▷ Δ[1] ≫ H = fst _ _ ≫ inr := hT.inr_desc _ _ _
  refine ⟨H, h.hom_ext ?_ ?_, h.hom_ext ?_ ?_, hT.hom_ext ?_ ?_, hr⟩
  · rw [← SSet.ι₀_comp_assoc, hl, reassoc_of% (oneSCCPsta A),
      h.w, reassoc_of% hPl]
  · rw [← SSet.ι₀_comp_assoc, hr, SSet.ι₀_fst_assoc, reassoc_of% hPr]
  · rw [← SSet.ι₁_comp_assoc, hl, reassoc_of% (oneSCCPend A),
      Category.comp_id]
  · rw [← SSet.ι₁_comp_assoc, hr, SSet.ι₁_fst_assoc, Category.comp_id]
  · change inl ▷ Δ[1] ≫ H ≫ p = inl ▷ Δ[1] ≫ fst _ _ ≫ p
    rw [whiskerRight_fst_assoc, reassoc_of% hl, hPl, reassoc_of% hKp]
  · change inr ▷ Δ[1] ≫ H ≫ p = inr ▷ Δ[1] ≫ fst _ _ ≫ p
    rw [whiskerRight_fst_assoc, reassoc_of% hr]

private theorem weaRpOSCPro
    {A B E : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B) :
    IsWeakHomotopyEquivalence
      (SSet.toTop.map (pullback.fst p (oneSCPro f))).hom := by
  let L := SimOSCyl f
  let r := oneSCPro f
  let i : B ⟶ L := pushout.inr SSet.ι₀ f
  let P := pullback p r
  let j : P ⟶ E := pullback.fst p r
  let q : P ⟶ L := pullback.snd p r
  let h := IsPullback.of_hasPullback p r
  have hrs : i ≫ r = 𝟙 B := oneSCPinr f
  let s : E ⟶ P := h.lift (𝟙 E) (p ≫ i) (by rw [Category.id_comp, Category.assoc, hrs, Category.comp_id])
  have hsj : s ≫ j = 𝟙 E := h.lift_fst _ _ _
  have hsq : s ≫ q = p ≫ i := h.lift_snd _ _ _
  obtain ⟨H, h₀, h₁, hB, hfix⟩ := oneSCCon f
  let F : P ⊗ Δ[1] ⟶ P := h.lift (fst _ _ ≫ j) (q ▷ Δ[1] ≫ H) (by
    change (fst P Δ[1] ≫ j) ≫ p = (q ▷ Δ[1] ≫ H) ≫ oneSCPro f
    rw [Category.assoc, Category.assoc, hB, whiskerRight_fst_assoc, h.w])
  have hFj : F ≫ j = fst _ _ ≫ j := h.lift_fst _ _ _
  have hFq : F ≫ q = q ▷ Δ[1] ≫ H := h.lift_snd _ _ _
  have hf₀ : SSet.ι₀ ≫ F = j ≫ s := by
    apply h.hom_ext
    · rw [Category.assoc, hFj, SSet.ι₀_fst_assoc, Category.assoc, hsj, Category.comp_id]
    · rw [Category.assoc, hFq, SSet.ι₀_comp_assoc, h₀, Category.assoc, hsq, ← reassoc_of% h.w]
  have hf₁ : SSet.ι₁ ≫ F = 𝟙 P := by
    apply h.hom_ext
    · rw [Category.assoc, hFj, SSet.ι₁_fst_assoc, Category.id_comp]
    · rw [Category.assoc, hFq, SSet.ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
  have hfS : s ▷ Δ[1] ≫ F = fst _ _ ≫ s := by
    apply h.hom_ext
    · change (s ▷ Δ[1] ≫ F) ≫ j = (fst E Δ[1] ≫ s) ≫ j
      rw [Category.assoc, Category.assoc, hFj, whiskerRight_fst_assoc]
    · change (s ▷ Δ[1] ≫ F) ≫ q = (fst E Δ[1] ≫ s) ≫ q
      rw [Category.assoc, Category.assoc, hFq, ← comp_whiskerRight_assoc, hsq,
        comp_whiskerRight_assoc, hfix, whiskerRight_fst_assoc]
  let Hrev : C(|P| × I, |P|) := (reaPri F).comp
    ⟨fun z => (unitInterval.symm z.2, z.1), (unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst⟩
  have wS : IsWeakHomotopyEquivalence (SSet.toTop.map s).hom := by
    refine weaHEosRet (SSet.toTop.map s) (SSet.toTop.map j)
      (fun x => ?_) Hrev ?_ ?_ ?_
    · have hh : SSet.toTop.map s ≫ SSet.toTop.map j = 𝟙 (SSet.toTop.obj E) := by
        rw [← CategoryTheory.Functor.map_comp, hsj, CategoryTheory.Functor.map_id]
      exact ConcreteCategory.congr_hom hh x
    · intro y
      change reaPri F (unitInterval.symm 0, y) = y
      rw [unitInterval.symm_zero, reaPone, hf₁, CategoryTheory.Functor.map_id]
      rfl
    · intro y
      change reaPri F (unitInterval.symm 1, y) = _
      rw [unitInterval.symm_one, reaPzer, hf₀, CategoryTheory.Functor.map_comp]
      rfl
    · intro x t
      change reaPri F (unitInterval.symm t, SSet.toTop.map s x) = _
      rw [← reaPwRig1, hfS, reaPfst]
  exact weaRcpre s j (by rw [hsj]; exact weaRoiso _) wS

private theorem weaRrPFac {A X M E B : SSet.{u}}
    (i : A ⟶ X) [Mono i] {j : M ⟶ E} {p : E ⟶ B} [Fibration p]
    (h : RelPLif j p) (a : A ⟶ M) (f : X ⟶ E)
    (ha : i ≫ f = a ≫ j) (wf : IsWeakHomotopyEquivalence (SSet.toTop.map f).hom) :
    ∃ (l : X ⟶ M) (H : X ⊗ Δ[1] ⟶ E),
      i ≫ l = a ∧ SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = l ≫ j ∧
      i ▷ Δ[1] ≫ H = fst _ _ ≫ a ≫ j ∧ l ≫ j ≫ p = f ≫ p ∧
      IsWeakHomotopyEquivalence (SSet.toTop.map l).hom := by
  obtain ⟨l, H, hl, h₀, h₁, hs, _, hp⟩ := h.factorHomotopy i a f ha
  exact ⟨l, H, hl, h₀, h₁, hs, hp, weaRcpos l j
    (weaRosHom H h₀ h₁ wf) (weakRealization_of_relativePathLifting h)⟩

private theorem simHpus {A B C E : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {f₀ f₁ : B ⟶ E} {g₀ g₁ : C ⟶ E} (h₀ : f ≫ f₀ = g ≫ g₀) (h₁ : f ≫ f₁ = g ≫ g₁)
    (H : B ⊗ Δ[1] ⟶ E) (K : C ⊗ Δ[1] ⟶ E)
    (hH₀ : SSet.ι₀ ≫ H = f₀) (hH₁ : SSet.ι₁ ≫ H = f₁)
    (hK₀ : SSet.ι₀ ≫ K = g₀) (hK₁ : SSet.ι₁ ≫ K = g₁)
    (hs : f ▷ Δ[1] ≫ H = g ▷ Δ[1] ≫ K) :
    ∃ (T : pushout f g ⊗ Δ[1] ⟶ E), SSet.ι₀ ≫ T = pushout.desc f₀ g₀ h₀ ∧
      SSet.ι₁ ≫ T = pushout.desc f₁ g₁ h₁ := by
  let h := (IsPushout.of_hasPushout f g).map (tensorRight (Δ[1] : SSet.{u}))
  let T := h.desc H K hs
  have hL : pushout.inl f g ▷ Δ[1] ≫ T = H := h.inl_desc _ _ _
  have hR : pushout.inr f g ▷ Δ[1] ≫ T = K := h.inr_desc _ _ _
  refine ⟨T, pushout.hom_ext ?_ ?_, pushout.hom_ext ?_ ?_⟩
  · rw [← SSet.ι₀_comp_assoc, hL, hH₀, pushout.inl_desc]
  · rw [← SSet.ι₀_comp_assoc, hR, hK₀, pushout.inr_desc]
  · rw [← SSet.ι₁_comp_assoc, hL, hH₁, pushout.inl_desc]
  · rw [← SSet.ι₁_comp_assoc, hR, hK₁, pushout.inr_desc]

private theorem weaRpRCom
    {A X Y P Q E L R B C : SSet.{u}}
    {i : A ⟶ X} [Mono i] {k : A ⟶ Y} [Mono k]
    {i' : A ⟶ P} [Mono i'] {k' : A ⟶ Q} [Mono k']
    {j : P ⟶ L} {m : Q ⟶ R} {p : L ⟶ B} [Fibration p] {q : R ⟶ C} [Fibration q]
    (hL : RelPLif j p) (hR : RelPLif m q)
    (f : X ⟶ L) (g : Y ⟶ R) (a : L ⟶ E) (b : R ⟶ E)
    (hf : i ≫ f = i' ≫ j) (hg : k ≫ g = k' ≫ m)
    (h : i' ≫ j ≫ a = k' ≫ m ≫ b)
    (wf : IsWeakHomotopyEquivalence (SSet.toTop.map f).hom)
    (wg : IsWeakHomotopyEquivalence (SSet.toTop.map g).hom)
    (w : IsWeakHomotopyEquivalence (SSet.toTop.map
      (pushout.desc (f ≫ a) (g ≫ b) (by rw [← Category.assoc, hf, Category.assoc,
        ← Category.assoc k, hg, Category.assoc, h]))).hom) :
    IsWeakHomotopyEquivalence (SSet.toTop.map (pushout.desc (j ≫ a) (m ≫ b) h)).hom := by
  obtain ⟨l, H, hl, h₀, h₁, hHi, _, wl⟩ := weaRrPFac i hL i' f hf wf
  obtain ⟨r, K, hr, k₀, k₁, hKi, _, wr⟩ := weaRrPFac k hR k' g hg wg
  have h₀' : i ≫ f ≫ a = k ≫ g ≫ b := by
    rw [← Category.assoc, hf, Category.assoc, ← Category.assoc k, hg, Category.assoc, h]
  have h₁' : i ≫ l ≫ j ≫ a = k ≫ r ≫ m ≫ b := by
    rw [← Category.assoc, hl, ← Category.assoc k, hr, h]
  have hs : i ▷ Δ[1] ≫ H ≫ a = k ▷ Δ[1] ≫ K ≫ b := by
    rw [reassoc_of% hHi, reassoc_of% hKi]
    simpa only [Category.assoc] using congrArg (fun t => fst A Δ[1] ≫ t) h
  obtain ⟨T, t₀, t₁⟩ :=
    simHpus h₀' h₁' (H ≫ a) (K ≫ b)
      (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁, Category.assoc])
      (by rw [← Category.assoc, k₀]) (by rw [← Category.assoc, k₁, Category.assoc]) hs
  let d := pushout.map i k i' k' l r (𝟙 A) (by simpa using hl) (by simpa using hr)
  have wd : IsWeakHomotopyEquivalence (SSet.toTop.map d).hom :=
    weaRpMMCen (𝟙 A) l r (by simpa using hl) (by simpa using hr)
      (weaRoiso _) wl wr
  have he : d ≫ pushout.desc (j ≫ a) (m ≫ b) h = pushout.desc (l ≫ j ≫ a) (r ≫ m ≫ b) h₁' := by
    apply pushout.hom_ext
    · dsimp only [d, pushout.map]
      simp only [pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc]
    · dsimp only [d, pushout.map]
      simp only [pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc]
  exact weaRcpre d _ (by
    rw [he]
    exact weaRosHom T t₀ t₁ w) wd

private theorem fibReocar {E E' B B' : SSet.{u}}
    {f : E' ⟶ E} {p' : E' ⟶ B'} {p : E ⟶ B} {b : B' ⟶ B} [Mono b]
    (sq : IsPullback f p' p b) (hm : IsMinimal p') {n : ℕ} {x y : E _⦋n⦌}
    (h : FibRel p n x y) {t : Δ[n] ⟶ B'}
    (ht : t ≫ b = SSet.yonedaEquiv.symm x ≫ p) : x = y := by
  have hy : SSet.yonedaEquiv.symm y ≫ p = SSet.yonedaEquiv.symm x ≫ p := by
    obtain ⟨H, _, h₁, _, hB⟩ := h
    simpa only [Category.assoc, reassoc_of% h₁, SSet.ι₁_fst_assoc] using
      congrArg (fun k => SSet.ι₁ ≫ k) hB
  let x' := sq.lift (SSet.yonedaEquiv.symm x) t ht.symm
  let y' := sq.lift (SSet.yonedaEquiv.symm y) t (hy.trans ht.symm)
  have hx' : f.app _ (SSet.yonedaEquiv x') = x := by
    have e : x' ≫ f = SSet.yonedaEquiv.symm x := sq.lift_fst _ _ _
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv e
  have hy' : f.app _ (SSet.yonedaEquiv y') = y := by
    have e : y' ≫ f = SSet.yonedaEquiv.symm y := sq.lift_fst _ _ _
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv e
  have h' : FibRel p n (f.app _ (SSet.yonedaEquiv x')) (f.app _ (SSet.yonedaEquiv y')) :=
    hx'.symm ▸ hy'.symm ▸ h
  exact hx'.symm.trans ((congrArg (f.app _) (hm _ _ _ (fibRocar sq h'))).trans hy')

private theorem minimalOfCartesianPushout {A B C D B' C' D' : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D} [Mono j] [Mono k]
    {j' : B' ⟶ D'} {k' : C' ⟶ D'} {pB : B' ⟶ B} {pC : C' ⟶ C}
    {pD : D' ⟶ D} (h : IsPushout f g j k)
    (hB : IsPullback j' pB pD j) (hC : IsPullback k' pC pD k)
    (hmB : IsMinimal pB) (hmC : IsMinimal pC) : IsMinimal pD := by
  intro n x y hxy
  rcases facSTPus h (SSet.yonedaEquiv.symm x ≫ pD) with
    ⟨t, ht⟩ | ⟨t, ht⟩
  · exact fibReocar hB hmB hxy ht
  · exact fibReocar hC hmC hxy ht

private theorem glueMinimalFibrations
    {A B C M N P : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} [Mono f] [Mono g]
    {i : M ⟶ N} {k : M ⟶ P} {a : M ⟶ A} {b : N ⟶ B} {c : P ⟶ C}
    [Fibration b] [Fibration c]
    (hb : IsPullback i a b f) (hc : IsPullback k a c g)
    (hmb : IsMinimal b) (hmc : IsMinimal c) :
    ∃ p : pushout i k ⟶ pushout f g,
      IsPullback (pushout.inl i k) b p (pushout.inl f g) ∧
      IsPullback (pushout.inr i k) c p (pushout.inr f g) ∧
      Fibration p ∧ IsMinimal p := by
  let p := pushout.map i k f g b c a hb.w hc.w
  have h := IsPushout.of_hasPushout f g
  have h' := IsPushout.of_hasPushout i k
  have sl : CommSq (pushout.inl i k) b p (pushout.inl f g) :=
    ⟨pushout.inl_desc _ _ _⟩
  have sr : CommSq (pushout.inr i k) c p (pushout.inr f g) :=
    ⟨pushout.inr_desc _ _ _⟩
  obtain ⟨hl, hr, hp⟩ := simPOCFib h h' hb hc sl sr
  letI : Mono (pushout.inl f g) := Adhesive.mono_of_isPushout_of_mono_right h
  letI : Mono (pushout.inr f g) := Adhesive.mono_of_isPushout_of_mono_left h
  exact ⟨p, hl, hr, hp, minimalOfCartesianPushout h hl hr hmb hmc⟩

private theorem weaRoSCRes
    {A B D E P : SSet.{u}} (g : A ⟶ B) (b : B ⟶ D) (p : E ⟶ D)
    {a : P ⟶ E} {q : P ⟶ SimOSCyl g}
    (h : IsPullback a q p (oneSCPro g ≫ b)) :
    IsWeakHomotopyEquivalence (SSet.toTop.map
      (pullback.lift a (q ≫ oneSCPro g)
        (by simpa only [Category.assoc] using h.w))).hom := by
  let r := oneSCPro g
  let t : P ⟶ pullback p b :=
    pullback.lift a (q ≫ r) (by simpa only [Category.assoc] using h.w)
  have h₁ : t ≫ pullback.fst p b = a := pullback.lift_fst _ _ _
  have h₂ : t ≫ pullback.snd p b = q ≫ r := pullback.lift_snd _ _ _
  have houter : IsPullback (t ≫ pullback.fst p b) q p (r ≫ b) := by rwa [h₁]
  have hs : IsPullback t q (pullback.snd p b) r :=
    houter.of_right h₂ (IsPullback.of_hasPullback p b)
  rw [show pullback.lift a (q ≫ r) _ = t from rfl, ← hs.isoPullback_hom_fst]
  exact weaRcom _ _ (weaRoiso hs.isoPullback.hom)
    (weaRpOSCPro g (pullback.snd p b))

private theorem RelPLif.restrict
    {M N E A B : SSet.{u}} {i : M ⟶ N} {a : M ⟶ A}
    {q : N ⟶ B} {f : A ⟶ B} {j : N ⟶ E} {p : E ⟶ B}
    (hs : IsPullback i a q f) (hj : j ≫ p = q) (h : RelPLif j p) :
    ∃ k : M ⟶ pullback p f,
      k ≫ pullback.fst p f = i ≫ j ∧ k ≫ pullback.snd p f = a ∧
      RelPLif k (pullback.snd p f) := by
  let k := pullback.lift (i ≫ j) a (by rw [Category.assoc, hj, hs.w])
  have k₁ : k ≫ pullback.fst p f = i ≫ j := pullback.lift_fst _ _ _
  have k₂ : k ≫ pullback.snd p f = a := pullback.lift_snd _ _ _
  refine ⟨k, k₁, k₂, ?_⟩
  apply RelPLif.baseChange _ (IsPullback.of_hasPullback p f) k₁ h
  rwa [k₂, hj]

private theorem relPLcTIso
    {X E E' B : SSet.{u}} {j : X ⟶ E} {p : E ⟶ B} {p' : E' ⟶ B}
    (e : E ≅ E') (hc : e.hom ≫ p' = p) (h : RelPLif j p) :
    RelPLif (j ≫ e.hom) p' := by
  have hv : e.inv ≫ p = p' := by rw [← hc, Iso.inv_hom_id_assoc]
  apply RelPLif.baseChange (m := 𝟙 X) (e := e.inv) (b := 𝟙 B) _ _
    (by simp) h
  · rw [Category.assoc, hc]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · exact IsPullback.of_horiz_isIso ⟨by simpa using hv⟩

private theorem relPLcVCom {A B C D : TopCat.{u}}
    (s : Square A B C D) (h : s.IsHomotopyCartesian) :
    ∃ k : TopCat.toSSet.obj (mapPSpa (TopCat.ofHom s.ac)) ⟶
      pullback (TopCat.toSSet.map (mapPEva (TopCat.ofHom s.bd)))
        (TopCat.toSSet.map (TopCat.ofHom s.cd)),
      k ≫ pullback.fst _ _ =
        TopCat.toSSet.map (mapPMap (TopCat.ofHom s.ab) (TopCat.ofHom s.cd) (squCS s)) ∧
      k ≫ pullback.snd _ _ = TopCat.toSSet.map (mapPEva (TopCat.ofHom s.ac)) ∧
      RelPLif k (pullback.snd _ _) := by
  let ab := TopCat.ofHom s.ab
  let cd := TopCat.ofHom s.cd
  let bd := TopCat.ofHom s.bd
  let j := TopCat.toSSet.map (mapPCom ab cd (squCS s))
  let pb := ((rawPPuliPul cd bd).map TopCat.toSSet).flip
  let e := pb.isoPullback
  have h₁ := pb.isoPullback_hom_fst
  have h₂ := pb.isoPullback_hom_snd
  refine ⟨j ≫ e.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁, ← TopCat.toSSet.map_comp, mapPCsnd]
  · rw [Category.assoc, h₂, ← TopCat.toSSet.map_comp, mapPCfst]
  · exact relPLcTIso e h₂ (relPLvMPCom s h)

private theorem homCocVCom {A B C D : TopCat.{u}}
    (s : Square A B C D) (hA : CompactlyGeneratedSpace A)
    (k : TopCat.toSSet.obj (mapPSpa (TopCat.ofHom s.ac)) ⟶
      pullback (TopCat.toSSet.map (mapPEva (TopCat.ofHom s.bd)))
        (TopCat.toSSet.map (TopCat.ofHom s.cd)))
    (h₁ : k ≫ pullback.fst _ _ =
      TopCat.toSSet.map (mapPMap (TopCat.ofHom s.ab) (TopCat.ofHom s.cd) (squCS s)))
    (h₂ : k ≫ pullback.snd _ _ = TopCat.toSSet.map (mapPEva (TopCat.ofHom s.ac)))
    (h : IsWeakHomotopyEquivalence (SSet.toTop.map k).hom) :
    s.IsHomotopyCartesian := by
  let ab := TopCat.ofHom s.ab
  let cd := TopCat.ofHom s.cd
  let bd := TopCat.ofHom s.bd
  let j := TopCat.toSSet.map (mapPCom ab cd (squCS s))
  let pb := ((rawPPuliPul cd bd).map TopCat.toSSet).flip
  have hcomp : j ≫ pb.isoPullback.hom = k := by
    apply pullback.hom_ext
    · rw [Category.assoc, pb.isoPullback_hom_fst, h₁, ← TopCat.toSSet.map_comp, mapPCsnd]
    · rw [Category.assoc, pb.isoPullback_hom_snd, h₂, ← TopCat.toSSet.map_comp, mapPCfst]
  apply homCovMPCom s hA
  apply realized_singularMap_reflects_weakHomotopyEquivalence
  exact weaRcpos j pb.isoPullback.hom (by rwa [hcomp])
    (weaRoiso _)

private abbrev RW {A B : SSet.{u}} (f : A ⟶ B) :=
  IsWeakHomotopyEquivalence (SSet.toTop.map f).hom

private noncomputable abbrev Split {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) :=
  pushout (oneSCEnd f) (oneSCEnd g)

private def Presents {A B C D : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C)
    (b : B ⟶ D) (c : C ⟶ D) : Prop :=
  ∃ d : Split f g ⟶ D,
    pushout.inl _ _ ≫ d = oneSCPro f ≫ b ∧
    pushout.inr _ _ ≫ d = oneSCPro g ≫ c ∧ RW d

private theorem Presents.comm {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {b : B ⟶ D} {c : C ⟶ D} (h : Presents f g b c) : f ≫ b = g ≫ c := by
  obtain ⟨d, hl, hr, _⟩ := h
  rw [← oneSCPend f, Category.assoc, ← hl, pushout.condition_assoc,
    hr, ← Category.assoc, oneSCPend]

private theorem Presents.change {A B C A' B' C' D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {f' : A' ⟶ B'} {g' : A' ⟶ C'}
    (a : A ⟶ A') [Mono a] (b : B ⟶ B') (c : C ⟶ C')
    (hb : f ≫ b = a ≫ f') (hc : g ≫ c = a ≫ g') (wa : RW a) (wb : RW b) (wc : RW c)
    (s : B' ⟶ D) (t : C' ⟶ D) (hs : f' ≫ s = g' ≫ t) :
    Presents f g (b ≫ s) (c ≫ t) ↔ Presents f' g' s t := by
  let L := oneSCMap a b (show CommSq f a b f' from ⟨hb⟩)
  let R := oneSCMap a c (show CommSq g a c g' from ⟨hc⟩)
  have hL : oneSCEnd f ≫ L = a ≫ oneSCEnd f' :=
    oneSCMend _ _ _
  have hR : oneSCEnd g ≫ R = a ≫ oneSCEnd g' :=
    oneSCMend _ _ _
  letI := monoSCEnd f
  letI := monoSCEnd g
  letI := monoSCEnd f'
  letI := monoSCEnd g'
  let z := pushout.map _ _ _ _ L R a hL hR
  have wz : RW z := weaRpMMCen a L R hL hR wa
    (weaRoSCMap _ _ _ wb) (weaRoSCMap _ _ _ wc)
  have left (d : Split f' g' ⟶ D)
      (hd : pushout.inl _ _ ≫ d = oneSCPro f' ≫ s) :
      pushout.inl _ _ ≫ z ≫ d = oneSCPro f ≫ b ≫ s := by
    dsimp only [z, pushout.map, L]
    rw [pushout.inl_desc_assoc, Category.assoc, hd, ← Category.assoc,
      oneSCMpro, Category.assoc]
  have right (d : Split f' g' ⟶ D)
      (hd : pushout.inr _ _ ≫ d = oneSCPro g' ≫ t) :
      pushout.inr _ _ ≫ z ≫ d = oneSCPro g ≫ c ≫ t := by
    dsimp only [z, pushout.map, R]
    rw [pushout.inr_desc_assoc, Category.assoc, hd, ← Category.assoc,
      oneSCMpro, Category.assoc]
  constructor
  · rintro ⟨e, he, he', we⟩
    let d : Split f' g' ⟶ D := pushout.desc (oneSCPro f' ≫ s)
      (oneSCPro g' ≫ t) (by
        rw [← Category.assoc, oneSCPend, ← Category.assoc,
          oneSCPend, hs])
    have dl : pushout.inl _ _ ≫ d = oneSCPro f' ≫ s := pushout.inl_desc _ _ _
    have dr : pushout.inr _ _ ≫ d = oneSCPro g' ≫ t := pushout.inr_desc _ _ _
    have eq : z ≫ d = e := pushout.hom_ext ((left d dl).trans he.symm) ((right d dr).trans he'.symm)
    exact ⟨d, dl, dr, weaRcpre z d (eq.symm ▸ we) wz⟩
  · rintro ⟨d, dl, dr, wd⟩
    exact ⟨z ≫ d, left d dl, right d dr, weaRcom z d wz wd⟩

private theorem Presents.restrictCenter {A B C M D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {b : B ⟶ D} {c : C ⟶ D}
    (h : Presents f g b c) (e : M ⟶ A) [Mono e] (we : RW e) :
    Presents (e ≫ f) (e ≫ g) b c := by
  simpa only [Category.id_comp] using
    (Presents.change (f := e ≫ f) (g := e ≫ g) e (𝟙 B) (𝟙 C)
      (Category.comp_id _) (Category.comp_id _) we (weaRoiso _)
      (weaRoiso _) b c h.comm).mpr h

private def OverEquiv {M B A D : SSet.{u}}
    (j : M ⟶ B) (a : M ⟶ A) (p : B ⟶ D) (f : A ⟶ D) : Prop :=
  ∃ k : M ⟶ pullback p f, k ≫ pullback.fst _ _ = j ∧ k ≫ pullback.snd _ _ = a ∧
    RelPLif k (pullback.snd _ _)

private theorem OverEquiv.comp {M N B A D : SSet.{u}} {j : M ⟶ B}
    {a : M ⟶ A} {p : B ⟶ D} [Fibration p] {f : A ⟶ D} (h : OverEquiv j a p f)
    {e : N ⟶ M} (he : RelPLif e a) :
    OverEquiv (e ≫ j) (e ≫ a) p f := by
  obtain ⟨k, hk, hk', hh⟩ := h
  letI : Fibration (pullback.snd p f) := fibopul (IsPullback.of_hasPullback p f)
  rw [← hk'] at he
  exact ⟨e ≫ k, by rw [Category.assoc, hk], by rw [Category.assoc, hk'], hh.comp he⟩

private noncomputable abbrev CP {A D B : SSet.{u}} (p : B ⟶ D) (f : A ⟶ D) :=
  pullback.fst p (oneSCPro f)

private noncomputable abbrev CQ {A D B : SSet.{u}} (p : B ⟶ D) (f : A ⟶ D) :=
  pullback.snd p (oneSCPro f)

private theorem makeWing {M A B D : SSet.{u}}
    {a : M ⟶ A} {j : M ⟶ B} {p : B ⟶ D} [Fibration p] {f : A ⟶ D}
    (hm : IsMinimal a) (h : OverEquiv j a p f) :
    ∃ (N : SSet) (i : M ⟶ N) (q : N ⟶ SimOSCyl f)
      (k : N ⟶ pullback p (oneSCPro f))
      (x : SimOSCyl j ⟶ pullback p (oneSCPro f)),
      IsPullback i a q (oneSCEnd f) ∧ IsMinimal q ∧ Fibration q ∧
      k ≫ CQ p f = q ∧ i ≫ k ≫ CP p f = j ∧ RelPLif k (CQ p f) ∧
      oneSCEnd j ≫ x = i ≫ k ∧ x ≫ CP p f = oneSCPro j ∧
      RW x := by
  obtain ⟨l, hl, hl', hh⟩ := h
  have hj : j ≫ p = a ≫ f := by
    rw [← hl, ← hl', Category.assoc, pullback.condition, Category.assoc]
  have he : pullback.lift j a hj = l := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hl]
    · rw [pullback.lift_snd, hl']
  obtain ⟨N, i, q, k, hi, hq, hq', hk, hik, hrel⟩ :=
    strCLeg hj hm (by rwa [he])
  let v := oneSCMap a p (show CommSq j a p f from ⟨hj⟩)
  let x := pullback.lift (oneSCPro j) v
    (oneSCMpro a p (show CommSq j a p f from ⟨hj⟩)).symm
  have hx : x ≫ CP p f = oneSCPro j := pullback.lift_fst _ _ _
  have hx' : x ≫ CQ p f = v := pullback.lift_snd _ _ _
  refine ⟨N, i, q, k, x, hi, hq, hq', hk, hik, hrel, ?_, hx, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hx, oneSCPend, Category.assoc, hik]
    · rw [Category.assoc, hx', Category.assoc, hk, hi.w]
      exact oneSCMend _ _ _
  · exact weaRcpos x (CP p f)
      (by rw [hx]; exact weaRoSCPro j)
      (weaRpOSCPro f p)

private def GoodSquare {B E D L : SSet.{u}} (b : B ⟶ E) (p : B ⟶ D)
    (t : E ⟶ L) (d : D ⟶ L) : Prop :=
  ∃ k : B ⟶ pullback t d, k ≫ pullback.fst _ _ = b ∧ k ≫ pullback.snd _ _ = p ∧ RW k


private theorem realizePB {P E K L : SSet.{u}} {i : P ⟶ E} {q : P ⟶ K}
    {p : E ⟶ L} {r : K ⟶ L} [Mono r] (h : IsPullback i q p r) :
    IsPullback (SSet.toTop.map i) (SSet.toTop.map q) (SSet.toTop.map p) (SSet.toTop.map r) := by
  letI : Mono i := h.mono_fst_of_mono
  have hi := (realizationMap_isClosedEmbedding i).isEmbedding
  have hw : SSet.toTop.map i ≫ SSet.toTop.map p = SSet.toTop.map q ≫ SSet.toTop.map r := by
    rw [← Functor.map_comp, h.w, Functor.map_comp]
  have hr (x : |E|) (y : |K|) (e : SSet.toTop.map p x = SSet.toTop.map r y) :
      x ∈ Set.range (SSet.toTop.map i) := by
    obtain ⟨m, z, t, rfl⟩ := reaSsur x
    rw [← reaSmap] at e
    have hh := congrArg realizationNormal e
    rw [reaNapp, reaNmmon] at hh
    have hn := simNFspe (p.app (op ⦋m⦌) z) t
    rw [hh] at hn
    obtain ⟨n, a, ha, v, hv, b, hb, ht, hz, _⟩ := hn
    let w := realizationNormal y
    change ⦋n⦌ ⟶ ⦋w.1⦌ at b
    change L.map a.op (p.app _ z) = L.map b.op (r.app _ w.2.1.val) at hz
    have hc : p.app (op ⦋n⦌) (E.map a.op z) = r.app _ (K.map b.op w.2.1.val) :=
      (ConcreteCategory.congr_hom (p.naturality a.op) z).trans
        (hz.trans (ConcreteCategory.congr_hom (r.naturality b.op) w.2.1.val).symm)
    obtain ⟨d, hd, _⟩ := Types.exists_of_isPullback
      (h.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)))
      (E.map a.op z) (K.map b.op w.2.1.val) hc
    change i.app (op ⦋n⦌) d = E.map a.op z at hd
    refine ⟨reaSim (X := P) (m := ⦋n⦌) d v, ?_⟩
    rw [← reaSmap, hd, reaSnat, ht]
  refine IsPullback.mk' hw ?_ ?_
  · intro T f g he _
    exact ConcreteCategory.hom_ext _ _ fun x => hi.injective (ConcreteCategory.congr_hom he x)
  · intro T f g he
    have hf (z : T) := hr (f z) (g z) (ConcreteCategory.congr_hom he z)
    let l := TopCat.ofHom (lifTEmb _ hi f.hom hf)
    have hl : l ≫ SSet.toTop.map i = f := by
      apply ConcreteCategory.hom_ext
      intro x
      exact lifTEapp _ hi _ hf _
    refine ⟨l, hl, ?_⟩
    have e : (l ≫ SSet.toTop.map q) ≫ SSet.toTop.map r = g ≫ SSet.toTop.map r := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl, he]
    apply ConcreteCategory.hom_ext
    intro x
    exact reaMinj r (ConcreteCategory.congr_hom e x)

private theorem minPB {P E K L : SSet.{u}} {i : P ⟶ E} {q : P ⟶ K}
    {p : E ⟶ L} {r : K ⟶ L} (h : IsPullback i q p r) (hp : IsMinimal p) : IsMinimal q := by
  intro n x y hxy
  have he := hp n _ _ (fibRmap i r h.w hxy)
  apply SSet.yonedaEquiv.symm.injective
  apply h.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, he]
  · obtain ⟨H, _, h₁, _, hB⟩ := hxy
    symm
    simpa only [Category.assoc, reassoc_of% h₁, SSet.ι₁_fst_assoc] using
      congrArg (fun k => SSet.ι₁ ≫ k) hB



private theorem intervalEnd (Y : SSet) :
    Y ◁ Λ[1, (1 : Fin 2)].ι = fst _ _ ≫ SSet.ι₁ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  change (x.1, x.2.1) = SSet.ι₁.app m x.1
  apply Prod.ext (SSet.ι₁_app_fst _).symm
  obtain ⟨⟨m⟩⟩ := m
  apply SSet.stdSimplex.ext
  intro j
  have h := (SSet.mem_horn_iff 1 x.2.1).mp x.2.2
  change x.2.1 j = (1 : Fin 2)
  by_contra hj
  apply h
  rw [Set.eq_univ_iff_forall]
  intro k
  fin_cases k
  · exact Or.inl ⟨j, by apply Fin.ext; change (x.2.1 j).val = 0; have hu : (x.2.1 j).val ≠ 1 := fun e => hj (Fin.ext e); omega⟩
  · exact Or.inr rfl

private theorem minEnds {E B : SSet.{u}} {p : E ⟶ B} [Fibration p] (hm : IsMinimal p)
    {n : ℕ} {F G : Δ[n] ⊗ Δ[1] ⟶ E} (hp : F ≫ p = G ≫ p)
    (hs : ∂Δ[n].ι ▷ Δ[1] ≫ F = ∂Δ[n].ι ▷ Δ[1] ≫ G)
    (he : SSet.ι₀ ≫ F = SSet.ι₀ ≫ G ∨ SSet.ι₁ ≫ F = SSet.ι₁ ≫ G) :
    SSet.ι₀ ≫ F = SSet.ι₀ ≫ G ∧ SSet.ι₁ ≫ F = SSet.ι₁ ≫ G := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 2, (Δ[n] : SSet.{u}) ◁ Λ[1,k].ι ≫ F =
      (Δ[n] : SSet.{u}) ◁ Λ[1,k].ι ≫ G := by
    rcases he with e | e
    · exact ⟨0, by rw [intSta, Category.assoc, Category.assoc, e]⟩
    · exact ⟨1, by rw [intervalEnd, Category.assoc, Category.assoc, e]⟩
  let S := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let T := (Λ[1,k] : (Δ[1] : SSet.{u}).Subcomplex)
  have hu : (S.unionProd T).ι ≫ F = (S.unionProd T).ι ≫ G := by
    apply (SSet.Subcomplex.unionProd.isPushout S T).hom_ext
    · rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc]
      exact hk
    · rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc]
      exact hs
  have : HasLiftingProperty ((S.unionProd T).unionProd ∂Δ[1]).ι p :=
    (SSet.anodyneExtensions_unionProd_ι' _ _ (SSet.anodyneExtensions_unionProd_ι _ _
      (SSet.anodyneExtensions.horn_ι k))) p (mem_fibrations p)
  obtain ⟨P,h₀,h₁,hS,hB⟩ := filRPOLif (S := S.unionProd T) hu hp
  have aux (j : Δ[n] ⟶ Δ[n] ⊗ Δ[1]) (v : (S : SSet) ⟶ S.unionProd T)
      (hv : v ≫ (S.unionProd T).ι = S.ι ≫ j) : j ≫ F = j ≫ G := by
    apply SSet.yonedaEquiv.injective
    apply hm n
    unfold FibRel
    simp only [Equiv.symm_apply_apply]
    refine ⟨j ▷ Δ[1] ≫ P, ?_, ?_, ?_, ?_⟩
    · rw [SSet.ι₀_comp_assoc, h₀]
    · rw [SSet.ι₁_comp_assoc, h₁]
    · change S.ι ▷ Δ[1] ≫ j ▷ Δ[1] ≫ P = _
      rw [← comp_whiskerRight_assoc, ← hv, comp_whiskerRight_assoc, hS,
        whiskerRight_fst_assoc, reassoc_of% hv]
    · rw [Category.assoc, hB, whiskerRight_fst_assoc, Category.assoc]
  exact ⟨aux _ (SSet.ι₀ ≫ SSet.Subcomplex.unionProd.ι₂ S T)
      (by rw [Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, SSet.ι₀_comp]),
    aux _ (SSet.ι₁ ≫ SSet.Subcomplex.unionProd.ι₂ S T)
      (by rw [Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, SSet.ι₁_comp])⟩

private theorem transportMono {E B A C D : SSet.{u}} {p : E ⟶ B} [Fibration p]
    (hm : IsMinimal p) {a : A ⟶ E} {u : A ⟶ D} {x : D ⟶ B} (ha : IsPullback a u p x)
    {j : A ⟶ C} {v : C ⟶ D} (hj : j ≫ v = u)
    {d : D ⊗ Δ[1] ⟶ B} {H : A ⊗ Δ[1] ⟶ E} (hp : H ≫ p = u ▷ Δ[1] ≫ d)
    (b : C ⟶ E) (he : (SSet.ι₀ ≫ H = a ∧ SSet.ι₁ ≫ H = j ≫ b) ∨
      (SSet.ι₁ ≫ H = a ∧ SSet.ι₀ ≫ H = j ≫ b)) : Mono j := by
  have aux (n : ℕ) (f g : Δ[n] ⟶ A) (h : f ≫ j = g ≫ j) : f = g := by
    induction n with
    | _ =>
      have hu : f ≫ u = g ≫ u := by rw [← hj, ← Category.assoc, h, Category.assoc]
      have hs : ∂Δ[_].ι ≫ f = ∂Δ[_].ι ≫ g := by
        first
        | exact SSet.boundary.hom_ext₀
        | rename_i m ih
          apply SSet.boundary.hom_ext
          intro i
          simp only [← Category.assoc, SSet.boundary.ι_ι]
          apply ih
          rw [Category.assoc, h, Category.assoc]
      have k := minEnds hm (F := f ▷ Δ[1] ≫ H) (G := g ▷ Δ[1] ≫ H)
        (by rw [Category.assoc, Category.assoc, hp, ← comp_whiskerRight_assoc, hu,
          comp_whiskerRight_assoc])
        (by rw [← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc])
      simp only [SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc] at k
      refine ha.hom_ext ?_ hu
      rcases he with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
      · rw [h₀, h₁, ← Category.assoc, h, Category.assoc] at k
        exact (k (.inr rfl)).1
      · rw [h₁, h₀, ← Category.assoc, h, Category.assoc] at k
        exact (k (.inl rfl)).2
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.mono_iff_injective _).2
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply aux n
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]


private theorem transport {E B A C D : SSet.{u}} {p : E ⟶ B} [Fibration p]
    (hm : IsMinimal p) {a : A ⟶ E} {u : A ⟶ D} {x : D ⟶ B} (ha : IsPullback a u p x)
    {b : C ⟶ E} {v : C ⟶ D} {y : D ⟶ B} (hb : IsPullback b v p y)
    (d : D ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ d = x) (h₁ : SSet.ι₁ ≫ d = y) :
    ∃ j : A ≅ C, j.hom ≫ v = u := by
  let i := (⊥ : A.Subcomplex).ι
  obtain ⟨H, e, -, hH⟩ := extAPHor (p := p) (i := i) 0
    (fst _ _ ≫ a) (fst _ _ ≫ i ≫ a) (u ▷ Δ[1] ≫ d)
    (by rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc])
    (by rw [intSta, Category.assoc, ha.w, Category.assoc, SSet.ι₀_comp_assoc, h₀])
    (by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro t
      exact False.elim t.1.2)
  rw [intSta, Category.assoc] at e
  let z : Δ[0] ⟶ (Λ[1, (0 : Fin 2)] : SSet) := SSet.horn.ι 0 1 (by simp)
  let t := lift (𝟙 A) (SSet.const (SSet.yonedaEquiv z))
  have he : SSet.ι₀ ≫ H = a := by simpa [t] using congrArg (fun h => t ≫ h) e
  let j := hb.lift (SSet.ι₁ ≫ H) u (by rw [Category.assoc, hH, SSet.ι₁_comp_assoc, h₁])
  have hj : j ≫ b = SSet.ι₁ ≫ H := hb.lift_fst _ _ _
  have hju : j ≫ v = u := hb.lift_snd _ _ _
  letI : Mono j := transportMono hm ha hju hH b (.inl ⟨he, hj.symm⟩)
  obtain ⟨K, f, hKj, hK⟩ := extAPHor (p := p) (i := j) 1
    (fst _ _ ≫ b) H (v ▷ Δ[1] ≫ d)
    (by rw [intervalEnd, Category.assoc, whiskerRight_fst_assoc, hj])
    (by rw [intervalEnd, Category.assoc, hb.w, Category.assoc, SSet.ι₁_comp_assoc, h₁])
    (by rw [hH, ← comp_whiskerRight_assoc, hju])
  rw [intervalEnd, Category.assoc] at f
  let w : Δ[0] ⟶ (Λ[1, (1 : Fin 2)] : SSet) := SSet.horn.ι 1 0 (by simp)
  let s := lift (𝟙 C) (SSet.const (SSet.yonedaEquiv w))
  have hf : SSet.ι₁ ≫ K = b := by simpa [s] using congrArg (fun h => s ≫ h) f
  let r := ha.lift (SSet.ι₀ ≫ K) v (by rw [Category.assoc, hK, SSet.ι₀_comp_assoc, h₀])
  have hr : r ≫ a = SSet.ι₀ ≫ K := ha.lift_fst _ _ _
  have hrv : r ≫ u = v := ha.lift_snd _ _ _
  letI : Mono r := transportMono hm hb hrv hK a (.inr ⟨hf, hr.symm⟩)
  have h : j ≫ r = 𝟙 A := by
    apply ha.hom_ext
    · rw [Category.assoc, hr, ← SSet.ι₀_comp_assoc, hKj, he, Category.id_comp]
    · rw [Category.assoc, hrv, hju, Category.id_comp]
  exact ⟨⟨j,r,h,by rw [← cancel_mono r, Category.assoc, h, Category.id_comp, Category.comp_id]⟩,hju⟩


private def conSx {n : ℕ} {m : SimplexCategory} (x : (Δ[n] : SSet.{u}).obj (op m))
    (y : (Δ[1] : SSet.{u}).obj (op m)) : (Δ[n] : SSet.{u}).obj (op m) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if (SSet.stdSimplex.objEquiv y).toOrderHom i = 0 then 0 else
        (SSet.stdSimplex.objEquiv x).toOrderHom i, by
      intro i j hij
      dsimp only
      split
      · exact Fin.zero_le _
      · rename_i h
        split
        · rename_i e
          exact False.elim (h (le_antisymm (((SSet.stdSimplex.objEquiv y).toOrderHom.monotone hij).trans
            (le_of_eq e)) (Fin.zero_le _)))
        · exact (SSet.stdSimplex.objEquiv x).toOrderHom.monotone hij⟩)

private noncomputable def shrinkSx (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app _ := ↾fun x => conSx x.1 x.2
  naturality _ _ _ := by rfl

private theorem minChart {E B : SSet.{u}} {p : E ⟶ B} [Fibration p] (hm : IsMinimal p)
    {n : ℕ} (x : Δ[n] ⟶ B) : ∃ (F : SSet.{u}) (e : F ⊗ Δ[n] ⟶ E),
      IsPullback e (snd F Δ[n]) p x := by
  let D := (Δ[n] : SSet.{u})
  let O := (Δ[0] : SSet.{u})
  let t := SSet.stdSimplex.isTerminalObj₀
  let z : O ⟶ D := SSet.const (SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin (n+1)))))
  let y := z ≫ x
  let F := pullback p y
  let a := pullback.fst p y
  let b := pullback.snd p y
  have h : IsPullback (fst F D) (snd F D) b (t.from D) := by
    refine IsPullback.mk' (t.hom_ext _ _) ?_ ?_
    · intro T f g e e'
      apply CartesianMonoidalCategory.hom_ext <;> assumption
    · intro T f g _
      exact ⟨lift f g, lift_fst _ _, lift_snd _ _⟩
  have hh := h.paste_horiz (IsPullback.of_hasPullback p y)
  have h₀ : SSet.ι₀ ≫ shrinkSx n ≫ x = t.from D ≫ y := by
    rw [← Category.assoc]
    have e : SSet.ι₀ ≫ shrinkSx.{u} n = t.from D ≫ z := by
      apply NatTrans.ext
      funext m
      obtain ⟨⟨m⟩⟩ := m
      apply ConcreteCategory.hom_ext
      intro v
      apply SSet.stdSimplex.ext
      intro i
      rfl
    rw [e, Category.assoc]
  have h₁ : SSet.ι₁ ≫ shrinkSx n ≫ x = x := by
    have e : SSet.ι₁ ≫ shrinkSx.{u} n = 𝟙 D := by
      apply NatTrans.ext
      funext m
      obtain ⟨⟨m⟩⟩ := m
      apply ConcreteCategory.hom_ext
      intro v
      apply SSet.stdSimplex.ext
      intro i
      rfl
    rw [← Category.assoc, e, Category.id_comp]
  let c := IsPullback.of_hasPullback p x
  obtain ⟨j,hj⟩ := transport hm hh c (shrinkSx n ≫ x) h₀ h₁
  refine ⟨F,j.hom ≫ pullback.fst p x, ?_⟩
  refine IsPullback.mk' (by rw [Category.assoc, pullback.condition, ← Category.assoc, hj]) ?_ ?_
  · intro T f g e e'
    rw [← cancel_mono j.hom]
    apply c.hom_ext
    · rwa [Category.assoc, Category.assoc]
    · rw [Category.assoc, Category.assoc, hj]
      exact e'
  · intro T f g e
    refine ⟨c.lift f g e ≫ j.inv, ?_, ?_⟩
    · rw [Category.assoc, j.inv_hom_id_assoc, c.lift_fst]
    · rw [← hj, Category.assoc, j.inv_hom_id_assoc, c.lift_snd]


private abbrev Ds (n : ℕ) := stdSimplex ℝ (Fin (n+1))

private def Moves {X : Type} [TopologicalSpace X] {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) (f g : X → B) (T : X → E → E) : Prop :=
  (∀ x e, p e = f x → p (T x e) = g x) ∧
  ∀ {Z : Type} [TopologicalSpace Z] (a : Z → X) (e : Z → E),
    Continuous a → Continuous e → (∀ z, p (e z) = f (a z)) → Continuous fun z => T (a z) (e z)

private def Slide {X : Type} [TopologicalSpace X] {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) (f : X → B) : Prop :=
  ∃ T : X → X → E → E, Moves p (fun x : X × X => f x.1) (fun x => f x.2)
    (fun x => T x.1 x.2) ∧ (∀ x e, p e = f x → T x x e = e) ∧
    ∀ x y e, p e = f x → T y x (T x y e) = e

private theorem geoGraph {B : SSet.{u}} {n : ℕ} (b : B _⦋n⦌) :
    IsClosed (setOf fun z : |B| × Ds n => z.1 = reaSim b z.2) := by
  let d := SSet.yonedaEquiv.symm b
  let D := (Δ[n] : SSet.{u})
  let r := lift d (𝟙 D)
  letI : Mono r := mono_of_mono_fac (lift_snd d (𝟙 D))
  let P := realizationSimplexProductHomeomorph n B
  let a : |B| × Ds n → |B ⊗ D| := fun z => P.symm (z.1, ⦋n⦌.toTopHomeo.symm z.2)
  have ca : Continuous a := P.symm.continuous.comp
    (continuous_fst.prodMk (⦋n⦌.toTopHomeo.symm.continuous.comp continuous_snd))
  have hr (t : |D|) : P (SSet.toTop.map r t) = (SSet.toTop.map d t,t) := by
    apply Prod.ext
    · change (SSet.toTop.map r ≫ SSet.toTop.map (fst B D)) t = _
      rw [← Functor.map_comp, lift_fst]
    · change (SSet.toTop.map r ≫ SSet.toTop.map (snd B D)) t = _
      rw [← Functor.map_comp, lift_snd, SSet.toTop.map_id]
      rfl
  convert (realizationMap_isClosedEmbedding r).isClosed_range.preimage ca using 1
  ext z
  change z.1 = reaSim b z.2 ↔ ∃ t, SSet.toTop.map r t = a z
  rw [reaSapp]
  constructor
  · intro h
    refine ⟨⦋n⦌.toTopHomeo.symm z.2, P.injective ?_⟩
    rw [hr, show P (a z) = _ from P.apply_symm_apply _, h]
  · rintro ⟨t,h⟩
    have e := congrArg P h
    rw [hr, show P (a z) = _ from P.apply_symm_apply _] at e
    exact (congrArg Prod.fst e).symm.trans (congrArg (SSet.toTop.map d) (congrArg Prod.snd e))

private theorem geoChart {E B : SSet.{u}} {p : E ⟶ B} [Fibration p] (hm : IsMinimal p)
    {n : ℕ} (b : B _⦋n⦌) : Slide (SSet.toTop.map p) (reaSim b) := by
  classical
  let d := SSet.yonedaEquiv.symm b
  let D := (Δ[n] : SSet.{u})
  obtain ⟨F,e,h⟩ := minChart hm d
  let r := lift d (𝟙 D)
  letI : Mono r := mono_of_mono_fac (lift_snd d (𝟙 D))
  let i := lift e (snd F D)
  have hg : IsPullback i (snd F D) (p ▷ D) r := by
    refine IsPullback.mk' ?_ ?_ ?_
    · apply CartesianMonoidalCategory.hom_ext
      · simp [i,r,h.w,D]
      · simp [i,r]
    · intro T f g a c
      apply h.hom_ext _ c
      simpa [i] using congrArg (fun k => k ≫ fst E D) a
    · intro T f g a
      have a₁ : (f ≫ fst E D) ≫ p = g ≫ d := by
        simpa [r] using congrArg (fun k => k ≫ fst B D) a
      have a₂ : f ≫ snd E D = g := by
        simpa [r] using congrArg (fun k => k ≫ snd B D) a
      refine ⟨h.lift _ _ a₁, ?_, h.lift_snd _ _ _⟩
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, h.lift_fst]
      · rw [Category.assoc, lift_snd, h.lift_snd, a₂]
  letI : Mono i := hg.mono_fst_of_mono
  let P := realizationSimplexProductHomeomorph n E
  let Q := realizationSimplexProductHomeomorph n F
  let R := realizationSimplexProductHomeomorph n B
  let m := SSet.toTop.map i
  let A := (SimplexCategory.toTopHomeo.{u} ⦋n⦌).symm
  let u (t : Ds n) (x : |E|) := P.symm (x,A t)
  have hi := (realizationMap_isClosedEmbedding i).isEmbedding
  have ex (t : Ds n) (x : |E|) (hx : SSet.toTop.map p x = reaSim b t) :
      ∃ w, m w = u t x := by
    have c := (realizePB hg).map (forget TopCat)
    have a : SSet.toTop.map (p ▷ D) (u t x) = SSet.toTop.map r (A t) := by
      apply R.injective
      have hr : R (SSet.toTop.map r (A t)) = (SSet.toTop.map d (A t),A t) := by
        apply Prod.ext
        · change (SSet.toTop.map r ≫ SSet.toTop.map (fst B D)) (A t) = _
          rw [← Functor.map_comp, lift_fst]
        · change (SSet.toTop.map r ≫ SSet.toTop.map (snd B D)) (A t) = _
          rw [← Functor.map_comp, lift_snd, SSet.toTop.map_id]
          rfl
      rw [hr]
      change reaPro _ = _
      rw [reaPwRig, show reaPro (u t x) = (x,A t) from
        P.apply_symm_apply _, hx, reaSapp]
    obtain ⟨w,hw,_⟩ := Types.exists_of_isPullback c (u t x) (A t) a
    exact ⟨w,hw⟩

  let w (t : Ds n) (x : |E|) (h : SSet.toTop.map p x = reaSim b t) := (ex t x h).choose
  have hw (t x h) : m (w t x h) = u t x := (ex t x h).choose_spec
  have he (z : |F ⊗ D|) : P (m z) = (SSet.toTop.map e z,(Q z).2) := by
    apply Prod.ext
    · change (SSet.toTop.map i ≫ SSet.toTop.map (fst E D)) z = _
      rw [← Functor.map_comp, lift_fst]
    · change (SSet.toTop.map i ≫ SSet.toTop.map (snd E D)) z = _
      rw [← Functor.map_comp, lift_snd]
      rfl
  let g (t : Ds n) (a : |F|) := SSet.toTop.map e (Q.symm (a,A t))
  have hg' (t a) : m (Q.symm (a,A t)) = u t (g t a) := by
    apply P.injective
    rw [he,Q.apply_symm_apply,show P (u t (g t a)) = _ from P.apply_symm_apply _]
  have pg (t a) : SSet.toTop.map p (g t a) = reaSim b t := by
    change (SSet.toTop.map e ≫ SSet.toTop.map p) (Q.symm (a,A t)) = _
    rw [← Functor.map_comp, h.w, Functor.map_comp, reaSapp]
    exact congrArg (SSet.toTop.map d) (congrArg Prod.snd (Q.apply_symm_apply (a,A t)))
  let T (s t : Ds n) (x : |E|) := if h : SSet.toTop.map p x = reaSim b s then
    g t (Q (w s x h)).1 else x
  have ht (s t x h) : T s t x = g t (Q (w s x h)).1 := dif_pos h
  have back (s x h) : g s (Q (w s x h)).1 = x := by
    have l := he (w s x h)
    rw [hw _ _ h,show P (u s x) = _ from P.apply_symm_apply _] at l
    unfold g
    rw [show A s = (Q (w s x h)).2 from congrArg Prod.snd l, Prod.mk.eta, Q.symm_apply_apply]
    exact (congrArg Prod.fst l).symm
  refine ⟨T, ⟨?_,?_⟩, ?_, ?_⟩
  · intro z x h
    dsimp only
    rw [ht _ _ _ h, pg]
  · intro Z _ a x ca cx hx
    have cw : Continuous (fun z => w (a z).1 (x z) (hx z)) := by
      apply hi.continuous_iff.mpr
      change Continuous fun z => m (w (a z).1 (x z) (hx z))
      simp only [hw]
      exact P.symm.continuous.comp (cx.prodMk (A.continuous.comp ca.fst))
    simp only [ht _ _ _ (hx _)]
    exact (SSet.toTop.map e).hom.continuous.comp (Q.symm.continuous.comp
      ((Q.continuous.comp cw).fst.prodMk (A.continuous.comp ca.snd)))
  · intro s x h
    exact (ht s s x h).trans (back s x h)
  · intro s t x h
    rw [ht _ _ _ h, ht _ _ _ (pg _ _)]
    have l (a : |F|) : w t (g t a) (pg _ _) = Q.symm (a,A t) :=
      hi.injective ((hw _ _ (pg t a)).trans (hg' _ _).symm)
    rw [l, Q.apply_symm_apply]
    exact back s x h


private theorem cellPos {B : SSet.{u}} {n : ℕ} (b : B.nonDegenerate n) (t : Ds n)
    (ht : ∀ i, 0 < t i) :
    realizationNormal (reaSim b.val t) = ⟨n,b,t,ht⟩ := by
  rw [reaNapp]
  apply simNFe
  exact ⟨n,𝟙 _,inferInstance,t,ht,𝟙 _,inferInstance,
    stdSimplex.map_id_apply t,rfl,stdSimplex.map_id_apply t⟩

private theorem cellDim {B : SSet.{u}} {n : ℕ} (b : B _⦋n⦌) (t : Ds n) :
    (realizationNormal (reaSim b t)).1 ≤ n := by
  rw [reaNapp]
  obtain ⟨m,a,ha,v,_,c,hc,_⟩ := simNFspe b t
  exact (SimplexCategory.len_le_of_epi c).trans (SimplexCategory.len_le_of_mono a)

private theorem cellLow {B : SSet.{u}} {n : ℕ} (b : B _⦋n⦌) (t : Ds n)
    (ht : ¬∀ i, 0 < t i) : (realizationNormal (reaSim b t)).1 < n := by
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  have hz : t i = 0 := le_antisymm hi (t.prop.1 i)
  cases n with
  | zero =>
    letI : Unique (Fin (0+1)) := ⟨⟨0⟩,fun a => Fin.ext (by change a.val = 0; omega)⟩
    have he := t.prop.2
    rw [Fintype.sum_unique] at he
    change t default = 1 at he
    rw [Subsingleton.elim i default,he] at hz
    exact absurd hz one_ne_zero
  | succ n =>
    let v := simFInv i ⟨t,hz⟩
    have he : stdSimplex.map (SimplexCategory.δ i).toOrderHom v = t := simFIspe i ⟨t,hz⟩
    rw [← he, ← reaSnat]
    exact Nat.lt_succ_of_le (cellDim _ _)

private def BoundedCells {X : Type} {B : SSet.{u}} (f : X → |B|) (d : ℕ) : Prop :=
  (Set.range (reaCel ∘ f)).Finite ∧ ∀ x, (realizationNormal (f x)).1 ≤ d

private theorem BoundedCells.comp {X Y : Type} {B : SSet.{u}} {f : X → |B|} {d : ℕ}
    (h : BoundedCells f d) (a : Y → X) : BoundedCells (f ∘ a) d :=
  ⟨h.1.subset (fun _ ⟨y,hy⟩ => ⟨a y,hy⟩),fun y => h.2 (a y)⟩

private theorem cellTest {X : Type} [TopologicalSpace X] {B : SSet.{u}} {f : X → |B|} {d : ℕ}
    (hf : Continuous f) (hd : BoundedCells f d) {S : Set X}
    (h : ∀ (n : ℕ), n ≤ d → ∀ (b : B.nonDegenerate n)
      (Z : Type) [TopologicalSpace Z] (a : Z → X) (t : Z → Ds n), Continuous a →
      Continuous t → (∀ z, f (a z) = reaSim b.val (t z)) → IsClosed (a ⁻¹' S)) :
    IsClosed S := by
  classical
  let C := Set.range (reaCel ∘ f)
  letI : Finite C := hd.1
  let A (c : C) := setOf fun z : X × Ds c.val.1 => f z.1 = reaSim c.val.2.val z.2
  have ha (c : C) : IsClosed (A c) :=
    (geoGraph c.val.2.val).preimage ((hf.comp continuous_fst).prodMk continuous_snd)
  have he : S = ⋃ c : C, Prod.fst '' (A c ∩ Prod.fst ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨⟨reaCel (f x),x,rfl⟩,
        (x,(realizationNormal (f x)).2.2.val), ⟨?_,hx⟩,rfl⟩
      exact (reaONorreaNor (f x)).symm
    · intro hx
      obtain ⟨c,⟨a,t⟩,⟨_,hs⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact hs
  rw [he]
  apply isClosed_iUnion_of_finite
  intro c
  apply isClosedMap_fst_of_compactSpace
  have hl : c.val.1 ≤ d := by
    obtain ⟨x,hx⟩ := c.prop
    rw [← hx]
    exact hd.2 x
  have hc := h _ hl c.val.2 (A c) (fun z => z.val.1) (fun z => z.val.2)
    continuous_subtype_val.fst continuous_subtype_val.snd (fun z => z.prop)
  convert (ha c).isClosedMap_subtype_val _ hc using 1
  ext z
  exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨w,hw,rfl⟩; exact ⟨w.prop,hw⟩⟩

private theorem cellCont {X : Type} [TopologicalSpace X] {B : SSet.{u}} {f : X → |B|} {d : ℕ}
    (hf : Continuous f) (hd : BoundedCells f d) {Y : Type v} [TopologicalSpace Y] {g : X → Y}
    (h : ∀ (n : ℕ), n ≤ d → ∀ (b : B.nonDegenerate n)
      (Z : Type) [TopologicalSpace Z] (a : Z → X) (t : Z → Ds n), Continuous a →
      Continuous t → (∀ z, f (a z) = reaSim b.val (t z)) → Continuous (g ∘ a)) :
    Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  exact cellTest hf hd fun n hn b Z _ a t ca ct e => hS.preimage (h n hn b Z a t ca ct e)


private theorem radius (n : ℕ) : ∃ (w : Ds n → ℝ) (r : Ds n → Ds n),
    Continuous w ∧ (∀ t, ¬ (∀ i, 0 < t i) → w t = 1 ∧ r t = t) ∧
    (∀ t, 0 < w t → ¬ ∀ i, 0 < r t i) ∧
    ∀ {Z : Type} [TopologicalSpace Z] {t : Z → Ds n}, Continuous t →
      (∀ z, 0 < w (t z)) → Continuous (r ∘ t) := by
  classical
  let m (t : Ds n) := Finset.univ.inf' Finset.univ_nonempty t.val
  have cm : Continuous m := Continuous.finset_inf'_apply _ fun i _ =>
    (continuous_apply i).comp continuous_subtype_val
  let v (t : Ds n) (i : Fin (n+1)) := t i - m t
  have hv (t : Ds n) i : 0 ≤ v t i := sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
  have cv (i : Fin (n+1)) : Continuous fun t => v t i :=
    ((continuous_apply i).comp continuous_subtype_val).sub cm
  let w (t : Ds n) := ∑ i, v t i
  have cw : Continuous w := continuous_finsetSum _ fun i _ => cv i
  let r (t : Ds n) : Ds n := if h : 0 < w t then
    ⟨fun i => v t i / w t, fun i => div_nonneg (hv _ _) h.le,
      by rw [← Finset.sum_div]; exact div_self h.ne'⟩ else t
  have hr (t : Ds n) (h : 0 < w t) i : r t i = v t i / w t := by
    dsimp only [r]
    rw [dif_pos h]
    rfl
  refine ⟨w,r,cw,?_,?_,?_⟩
  · intro t ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    have hm : m t = 0 := le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans hi)
      ((Finset.le_inf'_iff _ _).mpr fun j _ => t.prop.1 j)
    have he : w t = 1 := by simpa [w,v,hm] using t.prop.2
    refine ⟨he,Subtype.ext (funext fun j => ?_)⟩
    change r t j = t j
    rw [hr _ (by rw [he]; norm_num), he, div_one]
    simp [v,hm]
  · intro t h hp
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t.val
    have g := hp i
    rw [hr _ h] at g
    have e : m t = t i := hi
    simp [v,e] at g
  · intro Z _ t ct h
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (((cv i).comp ct).div (cw.comp ct) (fun z => (h z).ne')).congr fun z =>
      (hr _ (h z) i).symm

private noncomputable def topOp {B : SSet.{u}} {Y : Type v} {d : ℕ} (f : |B| → Y)
    (g : B.nonDegenerate d → Ds d → Y) (x : |B|) : Y :=
  (fun z : SimNFor B => if h : z.1 = d then
    (fun (n : ℕ) (b : B.nonDegenerate n) (t : Ds n) (e : n = d) =>
      g (e ▸ b) (e ▸ t)) z.1 z.2.1 z.2.2.val h else f x) (realizationNormal x)

private theorem opLow {B : SSet.{u}} {Y : Type v} {d : ℕ} (f : |B| → Y)
    (g : B.nonDegenerate d → Ds d → Y) {x : |B|} (hx : (realizationNormal x).1 < d) :
    topOp f g x = f x := dif_neg hx.ne

private theorem opHigh {B : SSet.{u}} {Y : Type v} {d : ℕ} (f : |B| → Y)
    (g : B.nonDegenerate d → Ds d → Y) (b : B.nonDegenerate d) (t : Ds d)
    (h : ¬ (∀ i, 0 < t i) → f (reaSim b.val t) = g b t) :
    topOp f g (reaSim b.val t) = g b t := by
  by_cases ht : ∀ i, 0 < t i
  · unfold topOp
    rw [cellPos b t ht]
    simp
  · exact (opLow f g (cellLow b.val t ht)).trans (h ht)


private theorem Slide.pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {f : X → B}
    (h : Slide p f) {a : Y → X} (ha : Continuous a) : Slide p (f ∘ a) := by
  obtain ⟨T,hT,h₀,h₁⟩ := h
  refine ⟨fun x y => T (a x) (a y),⟨fun z => hT.1 (a z.1,a z.2),?_⟩,
    fun x => h₀ _,fun x y => h₁ _ _⟩
  intro Z _ b e cb ce he
  exact hT.2 _ e ((ha.comp cb.fst).prodMk (ha.comp cb.snd)) ce he

private def LocalSlide {X : Type} [TopologicalSpace X] {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) (f : X → B) (x : X) : Prop :=
  ∃ U : Set X, U ∈ 𝓝 x ∧ Slide p (f ∘ (Subtype.val : U → X))

private theorem pullLocal {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {f : X → B}
    {g : Y → B} {x : X} {a : X → Y} (ca : Continuous a) (h : LocalSlide p g (a x))
    {u v : X → E → E} (hu : Moves p f (g ∘ a) u) (hv : Moves p (g ∘ a) f v)
    (he : ∀ z e, p e = f z → v z (u z e) = e)
    (he' : ∀ z e, p e = g (a z) → u z (v z e) = e) : LocalSlide p f x := by
  obtain ⟨V,hV,hT⟩ := h
  let U := a ⁻¹' V
  let j : U → V := fun z => ⟨a z,z.prop⟩
  have cj : Continuous j := (ca.comp continuous_subtype_val).subtype_mk _
  obtain ⟨T,ht,h₀,h₁⟩ := hT.pull cj
  have pt (s t : U) (e : E) (h : p e = f s) :
      p (T s t (u s e)) = g (a t) := ht.1 (s,t) _ (hu.1 _ _ h)
  refine ⟨U,ca.continuousAt.preimage_mem_nhds hV,fun s t e => v t (T s t (u s e)),
    ⟨?_,?_⟩,?_,?_⟩
  · intro z e h
    exact hv.1 _ _ (pt _ _ _ h)
  · intro Z _ b e cb ce h
    exact hv.2 _ _ (continuous_subtype_val.comp cb.snd)
      (ht.2 b _ cb (hu.2 _ _ (continuous_subtype_val.comp cb.fst) ce h)
        (fun z => hu.1 _ _ (h z))) (fun z => pt _ _ _ (h z))
  · intro s e h
    dsimp only
    rw [h₀ _ _ (hu.1 _ _ h),he _ _ h]
  · intro s t e h
    dsimp only
    rw [he' _ _ (pt s t e h),h₁ _ _ _ (hu.1 _ _ h),he _ _ h]

private theorem localInterior {X : Type} [TopologicalSpace X] {E B : SSet.{u}}
    {p : E ⟶ B} {f : X → |B|} {d : ℕ} (hf : Continuous f) (hd : BoundedCells f d)
    (hc : ∀ (n : ℕ) (b : B.nonDegenerate n), Slide (SSet.toTop.map p) (reaSim b.val))
    (x : X) (hx : (realizationNormal (f x)).1 = d) : LocalSlide (SSet.toTop.map p) f x := by
  classical
  obtain ⟨b,t,ht,he⟩ : ∃ (b : B.nonDegenerate d) (t : Ds d), (∀ i, 0 < t i) ∧
      f x = reaSim b.val t := by
    subst d
    exact ⟨_,_,(realizationNormal (f x)).2.2.prop,(reaONorreaNor _).symm⟩
  let U := setOf fun z : X => ∃ v : Ds d, (∀ i, 0 < v i) ∧ f z = reaSim b.val v
  have aux {n} (hn : n ≤ d) (c : B.nonDegenerate n) (s : Ds n)
      (v : Ds d) (hv : ∀ i, 0 < v i) (h : reaSim c.val s = reaSim b.val v) :
      ∀ i, 0 < s i := by
    by_contra h'
    have q := cellLow c.val s h'
    rw [h,cellPos b v hv] at q
    exact hn.not_gt q
  have eq {c : B.nonDegenerate d} {s v : Ds d} (hv : ∀ i, 0 < v i)
      (h : reaSim c.val s = reaSim b.val v) : c = b ∧ s = v := by
    have q := congrArg realizationNormal h
    rw [cellPos c s (aux le_rfl c s v hv h),cellPos b v hv] at q
    have l := (Sigma.mk.inj q).2
    have e := eq_of_heq l
    exact ⟨congrArg Prod.fst e,congrArg (fun z => z.2.val) e⟩
  have hu : IsOpen U := by
    apply isClosed_compl_iff.mp
    apply cellTest hf hd
    intro n hn c Z _ a s _ cs ha
    by_cases hz : ∃ z, a z ∈ U
    · obtain ⟨z,v,hv,h⟩ := hz
      have h' := (ha z).symm.trans h
      have q := congrArg (fun w => (realizationNormal w).1) h'
      simp only [cellPos c _ (aux hn c _ _ hv h'),cellPos b v hv] at q
      subst n
      obtain ⟨rfl,_⟩ := eq hv h'
      have e : a ⁻¹' U = ⋂ i, (setOf fun z => 0 < s z i) := by
        ext w
        rw [Set.mem_iInter]
        exact ⟨fun ⟨v,hv,h⟩ => aux le_rfl c _ _ hv ((ha w).symm.trans h),
          fun h => ⟨s w,h,ha w⟩⟩
      rw [Set.preimage_compl,e]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        ((continuous_apply i).comp (continuous_subtype_val.comp cs))).isClosed_compl
    · have he : a ⁻¹' Uᶜ = Set.univ := Set.eq_univ_iff_forall.mpr fun z h => hz ⟨z,h⟩
      rw [he]
      exact isClosed_univ
  have ex (z : U) := z.prop
  choose v hv ev using (show ∀ z : U, ∃ t : Ds d, (∀ i, 0 < t i) ∧
    f z = reaSim b.val t from ex)
  have cv : Continuous v := by
    apply cellCont (hf.comp continuous_subtype_val) (hd.comp (Subtype.val : U → X))
    intro n hn c Z _ a s _ cs ha
    by_cases hz : Nonempty Z
    · obtain ⟨z⟩ := hz
      have h' := (ha z).symm.trans (ev (a z))
      have q := congrArg (fun w => (realizationNormal w).1) h'
      simp only [cellPos c _ (aux hn c _ _ (hv _) h'),cellPos b _ (hv _)] at q
      subst n
      exact cs.congr fun w => (eq (hv _) ((ha w).symm.trans (ev _))).2
    · letI := not_nonempty_iff.mp hz
      exact continuous_of_const fun w => isEmptyElim w
  refine ⟨U,hu.mem_nhds ⟨t,ht,he⟩,?_⟩
  rw [show f ∘ (Subtype.val : U → X) = reaSim b.val ∘ v from funext ev]
  exact (hc _ b).pull cv


private theorem compactSlides {B E : SSet.{u}} {p : E ⟶ B}
    (hc : ∀ (n : ℕ) (b : B.nonDegenerate n), Slide (SSet.toTop.map p) (reaSim b.val))
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : X → |B|} (hf : Continuous f) (x : X) : LocalSlide (SSet.toTop.map p) f x := by
  classical
  have fin {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {g : Y → |B|} (h : Continuous g) :
      (Set.range (reaCel ∘ g)).Finite := by
    rw [Set.range_comp]
    exact realizationCell_finite_of_compact (isCompact_range h)
  obtain ⟨d,hd⟩ := ((fin hf).image Sigma.fst).bddAbove
  have bound (y : X) : (realizationNormal (f y)).1 ≤ d := hd ⟨_,⟨y,rfl⟩,rfl⟩
  clear hd
  let P := SSet.toTop.map p
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    have hb₀ : BoundedCells f d := ⟨fin hf,bound⟩
    rcases (bound x).eq_or_lt with h | h
    · exact localInterior hf hb₀ hc x h
    obtain ⟨w,r,cw,fixr,bdr,cr⟩ := radius d
    let W := topOp (B := B) (fun _ => (1:ℝ)) (fun _ : B.nonDegenerate d => w)
    let R := topOp (B := B) id (fun b : B.nonDegenerate d => fun t => reaSim b.val (r t))
    have wl {y : |B|} (hy : (realizationNormal y).1 < d) : W y = 1 := opLow _ _ hy
    have wh (b : B.nonDegenerate d) (t : Ds d) : W (reaSim b.val t) = w t :=
      opHigh _ _ b t fun e => (fixr _ e).1.symm
    have rl {y : |B|} (hy : (realizationNormal y).1 < d) : R y = y := opLow _ _ hy
    have rh (b : B.nonDegenerate d) (t : Ds d) :
        R (reaSim b.val t) = reaSim b.val (r t) :=
      opHigh _ _ b t fun e => by rw [(fixr _ e).2]; rfl
    have cW : Continuous (W ∘ f) := by
      apply cellCont hf hb₀
      intro m hm b Z _ a t ca ct et
      rcases hm.eq_or_lt with e | e
      · subst m
        exact (cw.comp ct).congr fun z => by simp only [Function.comp_apply,et,wh]
      · exact (continuous_const (y := (1:ℝ))).congr fun z => (wl (show
          (realizationNormal (f (a z))).1 < d by rw [et]; exact (cellDim _ _).trans_lt e)).symm
    obtain ⟨K,cK,hx,hK⟩ := exists_compact_subset (isOpen_lt continuous_const cW)
      (show 0 < W (f x) by rw [wl h]; exact one_pos)
    letI := isCompact_iff_compactSpace.mp cK
    let g := f ∘ (Subtype.val : K → X)
    have hwg (y : K) : 0 < W (g y) := hK y.prop
    have cg : Continuous g := hf.comp continuous_subtype_val
    have hb := hb₀.comp (Subtype.val : K → X)
    have alt (y : K) : (realizationNormal (g y)).1 < d ∨
        ∃ (b : B.nonDegenerate d) (t : Ds d), g y = reaSim b.val t := by
      rcases (hb.2 y).lt_or_eq with h | h
      · exact .inl h
      · right
        revert h
        exact fun e => (show ∀ n, (realizationNormal (g y)).1 = n →
          ∃ (b : B.nonDegenerate n) (t : Ds n), g y = reaSim b.val t from by
            rintro _ rfl
            exact ⟨_,_,(reaONorreaNor _).symm⟩) d e
    have cR : Continuous (R ∘ g) := by
      apply cellCont cg hb
      intro m hm b Z _ a t ca ct et
      rcases hm.eq_or_lt with e | e
      · subst m
        have hw (z : Z) : 0 < w (t z) := by rw [← wh b,← et]; exact hwg _
        exact ((reaSim b.val).continuous.comp (cr ct hw)).congr fun z =>
          by simp only [Function.comp_apply,et,rh]
      · exact (cg.comp ca).congr fun z => (rl (show
          (realizationNormal (g (a z))).1 < d by rw [et]; exact (cellDim _ _).trans_lt e)).symm
    have lt (y : K) : (realizationNormal (R (g y))).1 < d := by
      rcases alt y with h | ⟨b,t,e⟩
      · rwa [rl h]
      · rw [e,rh]
        apply cellLow
        apply bdr
        rw [← wh b,← e]
        exact hwg _
    choose T ht h₀ h₁ using hc d
    let u (z : |B|) (e : |E|) := topOp (B := B) (fun _ => e)
      (fun b : B.nonDegenerate d => fun t => T b t (r t) e) z
    let v (z : |B|) (e : |E|) := topOp (B := B) (fun _ => e)
      (fun b : B.nonDegenerate d => fun t => T b (r t) t e) z
    have ul {z : |B|} (e : |E|) (h : (realizationNormal z).1 < d) : u z e = e := opLow _ _ h
    have vl {z : |B|} (e : |E|) (h : (realizationNormal z).1 < d) : v z e = e := opLow _ _ h
    have uh (b : B.nonDegenerate d) (t : Ds d) (e : |E|) (h : P e = reaSim b.val t) :
        u (reaSim b.val t) e = T b t (r t) e :=
      opHigh _ _ b t fun z => by rw [(fixr _ z).2]; exact (h₀ b _ e h).symm
    have vh (b : B.nonDegenerate d) (t : Ds d) (e : |E|) (h : P e = reaSim b.val (r t)) :
        v (reaSim b.val t) e = T b (r t) t e :=
      opHigh _ _ b t fun z => by rw [(fixr _ z).2] at h ⊢; exact (h₀ b _ e h).symm
    have hu : Moves P (id ∘ g) (R ∘ g) (fun y => u (g y)) := by
      constructor
      · intro y e he
        simp only [Function.comp_apply,_root_.id_eq] at he ⊢
        rcases alt y with h | ⟨b,t,h⟩
        · simp only [rl h,ul e h] at he ⊢
          exact he
        · rw [h] at he ⊢
          rw [rh b t,uh b t e he]
          exact (ht b).1 (t,r t) e he
      · intro Z _ a e ca ce he
        apply cellCont (cg.comp ca) (hb.comp a)
        intro m hm b L _ j t cj ct et
        simp only [Function.comp_apply,_root_.id_eq] at et he ⊢
        rcases hm.eq_or_lt with h | h
        · subst m
          have hw (z : L) : 0 < w (t z) := by
            rw [← wh b, ← et z]
            exact hwg _
          have ee (z : L) := he (j z)
          simp only [et] at ee
          refine ((ht b).2 _ _ ((ct).prodMk (cr ct hw)) (ce.comp cj) ee).congr ?_
          intro z
          dsimp only [Function.comp_apply]
          rw [et,uh _ _ _ (ee z)]
        · refine (ce.comp cj).congr fun z => ?_
          dsimp only [Function.comp_apply]
          rw [ul _ (show (realizationNormal (g (a (j z)))).1 < d by
            rw [et]; exact (cellDim _ _).trans_lt h)]
    have hv : Moves P (R ∘ g) (id ∘ g) (fun y => v (g y)) := by
      constructor
      · intro y e he
        simp only [Function.comp_apply,_root_.id_eq] at he ⊢
        rcases alt y with h | ⟨b,t,h⟩
        · simp only [rl h,vl e h] at he ⊢
          exact he
        · rw [h] at he ⊢
          rw [rh b t] at he
          rw [vh b t e he]
          exact (ht b).1 (r t,t) e he
      · intro Z _ a e ca ce he
        apply cellCont (cg.comp ca) (hb.comp a)
        intro m hm b L _ j t cj ct et
        simp only [Function.comp_apply,_root_.id_eq] at et he ⊢
        rcases hm.eq_or_lt with h | h
        · subst m
          have hw (z : L) : 0 < w (t z) := by
            rw [← wh b, ← et z]
            exact hwg _
          have ee (z : L) := he (j z)
          simp only [et,rh] at ee
          refine ((ht b).2 _ _ ((cr ct hw).prodMk (ct)) (ce.comp cj) ee).congr ?_
          intro z
          dsimp only [Function.comp_apply]
          rw [et,vh _ _ _ (ee z)]
        · refine (ce.comp cj).congr fun z => ?_
          dsimp only [Function.comp_apply]
          rw [vl _ (show (realizationNormal (g (a (j z)))).1 < d by
            rw [et]; exact (cellDim _ _).trans_lt h)]

    let x' : K := ⟨x,interior_subset hx⟩
    have ih' : LocalSlide P (R ∘ g) x' := ih (d-1) (by omega) cR x' (fun y => Nat.le_sub_one_of_lt (lt y))
    have hs : LocalSlide P g x' := by
      refine pullLocal (a := id) continuous_id ih' hu hv ?_ ?_
      · intro z e h
        rcases alt z with q | ⟨b,t,q⟩
        · exact (vl _ q).trans (ul _ q)
        · change P e = g z at h
          change v (g z) (u (g z) e) = e
          rw [q] at h ⊢
          rw [uh _ _ _ h,vh _ _ _ ((ht b).1 (t,r t) e h)]
          exact h₁ b _ _ e h
      · intro z e h
        rcases alt z with q | ⟨b,t,q⟩
        · exact (ul _ q).trans (vl _ q)
        · change P e = R (g z) at h
          change u (g z) (v (g z) e) = e
          rw [q,rh] at h
          rw [q,vh _ _ _ h,uh _ _ _ ((ht b).1 (r t,t) e h)]
          exact h₁ b _ _ e h
    obtain ⟨U,hU,hT⟩ := hs
    let j : (Subtype.val '' U) → U := fun y => ⟨y.prop.choose,y.prop.choose_spec.1⟩
    have ej (y : Subtype.val '' U) : (j y).val.val = y.val := y.prop.choose_spec.2
    have cj : Continuous j := by
      apply continuous_induced_rng.mpr
      apply continuous_induced_rng.mpr
      exact continuous_subtype_val.congr fun y => (ej y).symm
    refine ⟨Subtype.val '' U, ?_,?_⟩
    · rw [nhds_subtype_eq_comap] at hU
      obtain ⟨V,hV,hVU⟩ := Filter.mem_comap.mp hU
      exact Filter.mem_of_superset (Filter.inter_mem hV (mem_interior_iff_mem_nhds.mp hx))
        fun y h => ⟨⟨y,h.2⟩,hVU h.1,rfl⟩
    · rw [show f ∘ (Subtype.val : (Subtype.val '' U) → X) = (g ∘ Subtype.val) ∘ j from
        funext fun y => congrArg f (ej y).symm]
      exact hT.pull cj


private def Reached {X : Type} [TopologicalSpace X] {E B : Type u} [TopologicalSpace E]
    (p : E → B) (f : X → B) (H : X × I → X) (e : X → E) (t : X → I) : Prop :=
  ∃ g : X → E, Continuous g ∧ (∀ x, p (g x) = f (H (x,t x))) ∧
    ∀ x, (∀ r, H (x,r) = x) → g x = e x

private theorem advance {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {f : X → B}
    {H : X × I → X} (ch : Continuous H) {e : X → E} {a b : I} (hab : a ≤ b)
    {U K L : Set X} (s : Slide p (f ∘ (Subtype.val : U → X)))
    (hk : IsClosed K) (hl : IsClosed L) (hkl : K ⊆ interior L)
    (hu : ∀ x ∈ L, ∀ r ∈ Set.Icc a b, H (x,r) ∈ U)
    {t : X → I} (ct : Continuous t) (ht : ∀ x, t x ∈ Set.Icc a b)
    (he : Reached p f H e t) : ∃ r : X → I, Continuous r ∧
      (∀ x, r x ∈ Set.Icc a b) ∧ Reached p f H e r ∧ (∀ x, t x ≤ r x) ∧ ∀ x ∈ K, r x = b := by
  classical
  obtain ⟨φ,h₀,h₁,hφ⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hk (Set.disjoint_left.mpr fun x hx h => hx (hkl h))
  let u (x : X) : I := ⟨φ x,hφ x⟩
  have cu : Continuous u := φ.continuous.subtype_mk _
  let r (x : X) := max (t x) (min b (u x))
  have cr : Continuous r := ct.max (continuous_const.min cu)
  have hr (x : X) : r x ∈ Set.Icc a b :=
    ⟨(ht x).1.trans (le_max_left _ _),max_le (ht x).2 (min_le_left _ _)⟩
  have hfix (x : X) (hx : x ∉ interior L) : r x = t x := by
    have h : u x = 0 := Subtype.ext (h₀ hx)
    exact max_eq_left ((min_le_right _ _).trans (h.le.trans (unitInterval.nonneg _)))
  refine ⟨r,cr,hr,?_,fun x => le_max_left _ _,?_⟩
  · obtain ⟨g,cg,hg,fg⟩ := he
    obtain ⟨T,hT,hid,_⟩ := s
    let v (x : L) : U := ⟨H (x,t x),hu x x.prop _ (ht x)⟩
    let w (x : L) : U := ⟨H (x,r x),hu x x.prop _ (hr x)⟩
    have cv : Continuous v := (ch.comp (continuous_subtype_val.prodMk
      (ct.comp continuous_subtype_val))).subtype_mk _
    have cw : Continuous w := (ch.comp (continuous_subtype_val.prodMk
      (cr.comp continuous_subtype_val))).subtype_mk _
    let k (x : L) := T (v x) (w x) (g x)
    have ck : Continuous k := hT.2 _ _ (cv.prodMk cw) (cg.comp continuous_subtype_val) fun x => hg x
    let l (x : X) := if h : x ∈ L then k ⟨x,h⟩ else g x
    have el (x : L) : l x = k x := dif_pos x.prop
    have eg (x : X) (hx : x ∉ interior L) : l x = g x := by
      by_cases h : x ∈ L
      · rw [show l x = _ from el ⟨x,h⟩]
        have ew : w ⟨x,h⟩ = v ⟨x,h⟩ := Subtype.ext (congrArg (fun r => H (x,r)) (hfix _ hx))
        unfold k
        rw [ew]
        exact hid _ _ (hg _)
      · exact dif_neg h
    refine ⟨l,?_,?_,?_⟩
    · have cl : ContinuousOn l L := continuousOn_iff_continuous_restrict.mpr
        (ck.congr fun x => (el x).symm)
      have cl' : ContinuousOn l (interior L)ᶜ := cg.continuousOn.congr eg
      apply continuousOn_univ.mp
      refine (cl.union_of_isClosed cl' hl isOpen_interior.isClosed_compl).mono ?_
      intro x _
      by_cases hx : x ∈ interior L
      · exact .inl (interior_subset hx)
      · exact .inr hx
    · intro x
      by_cases h : x ∈ L
      · rw [show l x = _ from el ⟨x,h⟩]
        exact hT.1 (v ⟨x,h⟩,w ⟨x,h⟩) _ (hg _)
      · have hn := mt (@interior_subset _ _ L x) h
        rw [eg x hn,hfix _ hn,hg]
    · intro x h
      by_cases hx : x ∈ L
      · rw [show l x = _ from el ⟨x,hx⟩]
        have ew : w ⟨x,hx⟩ = v ⟨x,hx⟩ := Subtype.ext ((h _).trans (h _).symm)
        unfold k
        rw [ew]
        exact (hid _ _ (hg _)).trans (fg x h)
      · exact (dif_neg hx).trans (fg x h)
  · intro x hx
    have h : u x = 1 := Subtype.ext (h₁ hx)
    exact (max_eq_right ((ht x).2.trans (le_min le_rfl ((unitInterval.le_one b).trans h.ge)))).trans
      (min_eq_left ((unitInterval.le_one b).trans h.ge))


private theorem traverse {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {f : X → B}
    (hs : ∀ x, LocalSlide p f x) {H : X × I → X} (ch : Continuous H)
    {e : X → E} (ce : Continuous e) (he : ∀ x, p (e x) = f (H (x,0))) :
    Reached p f H e (fun _ => 1) := by
  classical
  let R (t : I) := Reached p f H e (fun _ => t)
  have win (t : I) : ∃ W : Set I, IsOpen W ∧ t ∈ W ∧
      ∀ a b : I, a ≤ b → Set.Icc a b ⊆ W → R a → R b := by
    have loc (x : X) : ∃ (U K L : Set X) (J : Set I), Slide p (f ∘ (Subtype.val : U → X)) ∧
        IsClosed K ∧ IsClosed L ∧ K ⊆ interior L ∧ x ∈ interior K ∧ J ∈ 𝓝 t ∧
        ∀ y ∈ L, ∀ r ∈ J, H (y,r) ∈ U := by
      obtain ⟨U,hU,s⟩ := hs (H (x,t))
      obtain ⟨V,hV,J,hJ,h⟩ := mem_nhds_prod_iff.mp (ch.continuousAt.preimage_mem_nhds hU)
      obtain ⟨L,hL,cL,lV⟩ := exists_mem_nhds_isClosed_subset hV
      obtain ⟨K,hK,cK,kL⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hL)
      exact ⟨U,K,L,J,s,cK,cL,kL,mem_interior_iff_mem_nhds.mpr hK,hJ,
        fun y hy r hr => h ⟨lV hy,hr⟩⟩
    choose U K L J s ck cl kl hk hj hu using loc
    obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun i => interior (K i))
      (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x,hk x⟩)
    let W := ⋂ i ∈ S, J i
    have hw : W ∈ 𝓝 t := (Filter.biInter_mem S.finite_toSet).mpr fun i _ => hj i
    refine ⟨interior W,isOpen_interior,mem_interior_iff_mem_nhds.mpr hw,?_⟩
    intro a b hab hw' ha
    have aux (T : Finset X) (hT : T ⊆ S) : ∃ r : X → I, Continuous r ∧
        (∀ x, r x ∈ Set.Icc a b) ∧ Reached p f H e r ∧ ∀ i ∈ T, ∀ x ∈ K i, r x = b := by
      induction T using Finset.induction_on with
      | empty => exact ⟨_,continuous_const,fun _ => ⟨le_rfl,hab⟩,ha,by simp⟩
      | @insert i T _ ih =>
        obtain ⟨r,cr,hr,er,fixr⟩ := ih ((Finset.subset_insert _ _).trans hT)
        have hi := hT (Finset.mem_insert_self i T)
        have hh (x) (hx : x ∈ L i) (u) (h : u ∈ Set.Icc a b) : H (x,u) ∈ U i :=
          hu i x hx u (Set.mem_iInter₂.mp (show u ∈ W from interior_subset (hw' h)) i hi)
        obtain ⟨q,cq,hq,eq,leq,fixq⟩ := advance ch hab (s i) (ck i) (cl i) (kl i) hh cr hr er
        refine ⟨q,cq,hq,eq,?_⟩
        intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact fixq x hx
        · exact le_antisymm (hq x).2 ((fixr j hj x hx).symm.le.trans (leq x))
    obtain ⟨r,_,_,er,fixr⟩ := aux S le_rfl
    have h : r = fun _ => b := by
      funext x
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
      exact fixr i hi x (interior_subset hx)
    rw [h] at er
    exact er
  choose W hw ht h using win
  obtain ⟨t,t₀,mt,⟨n,hn⟩,st⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hw
    (fun x _ => Set.mem_iUnion.mpr ⟨x,ht x⟩)
  have aux (m : ℕ) : R (t m) := by
    induction m with
    | zero =>
      rw [t₀]
      exact ⟨e,ce,he,fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨i,hi⟩ := st m
      exact h i _ _ (mt (Nat.le_succ _)) hi ih
  have q := aux n
  rw [hn n le_rfl] at q
  exact q


private noncomputable abbrev SR {A B : SSet.{u}} (f : A ⟶ B) :=
  TopCat.toSSet.map (SSet.toTop.map f)

private theorem realizeMin {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (hm : IsMinimal p) :
    Fibration (SR p) := by
  unfold SR
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  constructor
  intro s t sq
  obtain ⟨g, hg⟩ := sinHMap k s
  let F := sinSMap t
  have he (a : {x : stdSimplex ℝ (Fin (n + 2)) // ∃ j : Fin (n + 2), j ≠ k ∧ x j = 0}) :
      SSet.toTop.map p (g a) = F a.val := by
    obtain ⟨j, hj, hz⟩ := a.property
    let x := simFInv j ⟨a.val, hz⟩
    have hx : stdSimplex.map j.succAbove x = a.val := simFIspe j ⟨a.val, hz⟩
    have ha : (⟨stdSimplex.map j.succAbove x, j, hj, simMsAzer j x⟩ :
        {x : stdSimplex ℝ (Fin (n + 2)) // ∃ j : Fin (n + 2), j ≠ k ∧ x j = 0}) = a :=
      Subtype.ext hx
    have hw : (SSet.horn.ι k j hj ≫ s) ≫ TopCat.toSSet.map (SSet.toTop.map p) =
        SSet.stdSimplex.δ j ≫ t := by
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι]
    rw [← ha, hg j hj, ← sinSMcom, hw, sinSMfac]
  obtain ⟨r, w, L, hw, hL₀, hL₁, hr, hwA⟩ := geoHArc k
  let X := stdSimplex ℝ (Fin (n+2))
  let H : X × I → X := fun z => L (z.1,(1 - z.2.val) * w z.1)
  have ch : Continuous H := L.continuous.comp (continuous_fst.prodMk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (w.continuous.comp continuous_fst)))
  have hs (x : X) : LocalSlide (SSet.toTop.map p) F x :=
    compactSlides (p := p) (fun _ b => geoChart hm b.val) F.continuous x
  have hstart (x : X) : SSet.toTop.map p (g (r x)) = F (H (x,0)) := by
    simpa [H,hL₁] using he (r x)
  obtain ⟨l₀,cl,pl,fl⟩ := traverse hs ch (g.continuous.comp r.continuous) hstart
  let G : C(X,|E|) := ⟨l₀,cl⟩
  have hp (x : X) : SSet.toTop.map p (G x) = F x := by
    exact (pl x).trans (congrArg F (show H (x,1) = x by simp [H,hL₀]))
  have hG (a : {x : stdSimplex ℝ (Fin (n + 2)) // ∃ j : Fin (n + 2), j ≠ k ∧ x j = 0}) :
      G a.val = g a := by
    have ha (r : I) : H (a.val,r) = a.val := by simp [H,hwA a,hL₀]
    exact (fl a.val ha).trans (congrArg g (hr a))
  let l := SSet.yonedaEquiv.symm ((SSet.toTop.obj E).toSSetObjEquiv (op ⦋n + 1⦌) |>.symm G)
  have hl : sinSMap l = G := by simp [l, sinSMap]
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · apply SSet.horn.hom_ext'
    intro j hj
    rw [← Category.assoc, SSet.horn.ι_ι]
    apply sinSMinj
    apply ContinuousMap.ext
    intro x
    rw [sinSMfac, hl, ← hg j hj x]
    exact hG ⟨stdSimplex.map j.succAbove x, j, hj, simMsAzer j x⟩
  · apply sinSMinj
    apply ContinuousMap.ext
    intro x
    rw [sinSMcom, hl]
    exact hp x



private theorem detectSame {N K E P Y T : SSet.{u}}
    {q : N ⟶ K} [Fibration q] {p : E ⟶ K} {j : N ⟶ E}
    (h : j ≫ p = q) (wj : RW j) (hq : IsMinimal q) [Fibration (SR p)]
    {i : P ⟶ N} {u : P ⟶ Y} {v : Y ⟶ K} [Mono v] (hi : IsPullback i u q v)
    {k : T ⟶ E} {a : T ⟶ Y} (hk : IsPullback k a p v)
    {z : P ⟶ T} (hz : z ≫ k = i ≫ j) (ha : z ≫ a = u) : RW z := by
  have hc : SR j ≫ SR p = SR q := by
    unfold SR
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  letI : Fibration (SR j ≫ SR p) := by rw [hc]; exact realizeMin _ hq
  have hj := relativePathLifting_of_weakHomotopyEquivalence (SSet.toTop.map j) wj (SR p)
  have he := (realizePB hk).map TopCat.toSSet
  letI : Fibration (SR a) := fibopul he
  have hu : SR z ≫ SR a = SR u := by
    unfold SR
    rw [← Functor.map_comp, ← Functor.map_comp, ha]
  have hm : IsPullback (SR i) (SR z ≫ SR a) (SR j ≫ SR p) (SR v) := by
    rw [hu, hc]
    exact (realizePB hi).map TopCat.toSSet
  have ht : SR z ≫ SR k = SR i ≫ SR j := by
    unfold SR
    rw [← Functor.map_comp, ← Functor.map_comp, hz, Functor.map_comp, Functor.map_comp]
  have hl : RelPLif (SR z) (SR a) := RelPLif.baseChange hm he ht hj
  exact realized_singularMap_reflects_weakHomotopyEquivalence (SSet.toTop.map z)
    (weakRealization_of_relativePathLifting hl)

private theorem detectMono {N K E L P Y : SSet.{u}}
    {q : N ⟶ K} [Fibration q] {p : E ⟶ L} [Fibration p] {j : N ⟶ E} {r : K ⟶ L}
    [Mono r] (h : j ≫ p = q ≫ r) (wj : RW j) (wr : RW r) (hq : IsMinimal q) (hp : IsMinimal p)
    {i : P ⟶ N} {u : P ⟶ Y} {v : Y ⟶ K} [Mono v] (hi : IsPullback i u q v) :
    GoodSquare (i ≫ j) u p (v ≫ r) := by
  let b := IsPullback.of_hasPullback p r
  let t := pullback.snd p r
  let f := pullback.fst p r
  letI : Fibration (SR p) := realizeMin _ hp
  have hb := (realizePB b).map TopCat.toSSet
  letI : Fibration (SR t) := fibopul hb
  have wf : RW f := realized_singularMap_reflects_weakHomotopyEquivalence (SSet.toTop.map f)
    (weakRealization_pullbackSingularWeakEquivalence _ wr hb)
  let x := b.lift j q h
  have hx : x ≫ f = j := b.lift_fst _ _ _
  have hx' : x ≫ t = q := b.lift_snd _ _ _
  have wx := weaRcpos x f (by rw [hx]; exact wj) wf
  let c := IsPullback.of_hasPullback t v
  let z := c.lift (i ≫ x) u (by rw [Category.assoc, hx', hi.w])
  have hz : z ≫ pullback.fst t v = i ≫ x := c.lift_fst _ _ _
  have hu : z ≫ pullback.snd t v = u := c.lift_snd _ _ _
  have wz := detectSame hx' wx hq hi c hz hu
  have d := c.paste_horiz b
  refine ⟨z ≫ d.isoPullback.hom, ?_, ?_, weaRcom _ _ wz (weaRoiso _)⟩
  · rw [Category.assoc, d.isoPullback_hom_fst, ← Category.assoc, hz, Category.assoc, hx]
  · rw [Category.assoc, d.isoPullback_hom_snd, hu]



private theorem detectMin {N K E L P Y : SSet.{u}}
    {q : N ⟶ K} [Fibration q] {p : E ⟶ L} [Fibration p] {j : N ⟶ E} {r : K ⟶ L}
    (h : j ≫ p = q ≫ r) (wj : RW j) (wr : RW r) (hq : IsMinimal q) (hp : IsMinimal p)
    {i : P ⟶ N} {u : P ⟶ Y} {v : Y ⟶ K} [Mono v] (hi : IsPullback i u q v) :
    GoodSquare (i ≫ j) u p (v ≫ r) := by
  let e := simIEInc K
  letI : Mono e := monsIEInc K
  let l := lift r e
  let d := fst L (simIEnv K)
  letI : Mono l := mono_of_mono_fac (lift_snd r e)
  have hld : l ≫ d = r := lift_fst _ _
  have hd := simEPrlp K L
  have wd := reawHEormon d hd
  have wl : RW l := weaRcpos l d (by rwa [hld]) wd
  let b := IsPullback.of_hasPullback p d
  let t := pullback.snd p d
  let f := pullback.fst p d
  letI : Fibration t := fibopul b
  have wf : RW f := by
    apply reawHEormon
    intro A B k hk
    letI := hd k hk
    exact pullPro b.flip k
  let x := b.lift j (q ≫ l) (by rw [Category.assoc, hld, h])
  have hx : x ≫ f = j := b.lift_fst _ _ _
  have hx' : x ≫ t = q ≫ l := b.lift_snd _ _ _
  have wx := weaRcpos x f (by rw [hx]; exact wj) wf
  obtain ⟨z, hz, hu, wz⟩ := detectMono hx' wx wl hq (minPB b hp) hi
  have c := (IsPullback.of_hasPullback t (v ≫ l)).paste_horiz b
  have c' : IsPullback (pullback.fst t (v ≫ l) ≫ f) (pullback.snd t (v ≫ l)) p (v ≫ r) := by
    rw [Category.assoc, hld] at c
    exact c
  refine ⟨z ≫ c'.isoPullback.hom, ?_, ?_, weaRcom _ _ wz (weaRoiso _)⟩
  · rw [Category.assoc, c'.isoPullback_hom_fst, ← Category.assoc, hz, Category.assoc, hx]
  · rw [Category.assoc, c'.isoPullback_hom_snd, hu]

private theorem fiberDetection {N K E L P Y : SSet.{u}}
    {q : N ⟶ K} [Fibration q] {p : E ⟶ L} [Fibration p] {j : N ⟶ E} {r : K ⟶ L}
    (h : j ≫ p = q ≫ r) (wj : RW j) (wr : RW r) (hq : IsMinimal q)
    {i : P ⟶ N} {u : P ⟶ Y} {v : Y ⟶ K} [Mono v] (hi : IsPullback i u q v) :
    GoodSquare (i ≫ j) u p (v ≫ r) := by
  obtain ⟨S, hm, hS, H, a, h₀, h₁, ha, hB, hf⟩ := minimalRetract p
  have hh : RelPLif S.ι p := RelPLif.of_retract a H ha h₀ h₁ hB hf
  have hs : a ≫ S.ι ≫ p = p := by
    simpa only [Category.assoc, reassoc_of% h₁, SSet.ι₁_fst_assoc] using
      congrArg (fun t => SSet.ι₁ ≫ t) hB
  have wa : RW a := weaRcpre S.ι a
    (by rw [ha]; exact weaRoiso _) (weakRealization_of_relativePathLifting hh)
  have t : (j ≫ a) ≫ S.ι ≫ p = q ≫ r := by rw [Category.assoc, hs, h]
  obtain ⟨z, hz, hu, wz⟩ := detectMin t (weaRcom _ _ wj wa) wr hq hm hi
  let b := IsPullback.of_hasPullback (S.ι ≫ p) (v ≫ r)
  obtain ⟨k, hk, hk', hl⟩ := hh.restrict b rfl
  letI : Fibration (pullback.snd p (v ≫ r)) := fibopul (IsPullback.of_hasPullback _ _)
  have wk := weakRealization_of_relativePathLifting hl
  let y := pullback.lift (i ≫ j) u (show (i ≫ j) ≫ p = u ≫ (v ≫ r) by
    rw [Category.assoc, h, ← Category.assoc, hi.w, Category.assoc])
  let T := pullback p (v ≫ r)
  have hHT : (i ≫ j) ▷ Δ[1] ≫ H ≫ p = (fst P Δ[1] ≫ u) ≫ v ≫ r := by
    rw [hB, whiskerRight_fst_assoc, Category.assoc, h, ← Category.assoc i, hi.w,
      Category.assoc, Category.assoc]
  let G : P ⊗ Δ[1] ⟶ T := pullback.lift ((i ≫ j) ▷ Δ[1] ≫ H) (fst _ _ ≫ u)
    (by rw [Category.assoc]; exact hHT)
  have hG₀ : SSet.ι₀ ≫ G = y := by
    apply pullback.hom_ext
    · dsimp only [G, y]
      rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, h₀, Category.comp_id, pullback.lift_fst]
    · dsimp only [G, y]
      rw [Category.assoc, pullback.lift_snd, SSet.ι₀_fst_assoc, pullback.lift_snd]
  have hG₁ : SSet.ι₁ ≫ G = z ≫ k := by
    apply pullback.hom_ext
    · dsimp only [G]
      rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, h₁, Category.assoc, Category.assoc z,
        hk, ← Category.assoc z, hz, Category.assoc, Category.assoc]
    · dsimp only [G]
      rw [Category.assoc, pullback.lift_snd, SSet.ι₁_fst_assoc, Category.assoc, hk', hu]
  have wG := weaRcpre SSet.ι₁ G
    (by rw [hG₁]; exact weaRcom _ _ wz wk) (weaRiEnd P)
  refine ⟨y, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  rw [← hG₀]
  exact weaRcom _ _ (weaRiSta P) wG


private theorem detectWing {N K E L P B D A : SSet.{u}}
    {t : E ⟶ L} [Fibration t] {j : N ⟶ E} {r : K ⟶ L}
    {b : B ⟶ E} {d : D ⟶ L} {p : B ⟶ D} {f : A ⟶ D}
    {i : P ⟶ N} {u : P ⟶ SimOSCyl f}
    {v : SimOSCyl f ⟶ K} {m : P ⟶ B}
    (h : GoodSquare (i ≫ j) u t (v ≫ r)) (hv : v ≫ r = oneSCPro f ≫ d)
    (hm : m ≫ p = u ≫ oneSCPro f) (hm' : i ≫ j = m ≫ b)
    (hb : b ≫ t = p ≫ d) (wm : RW m) : GoodSquare b p t d := by
  let z := pullback.lift b p hb
  rw [hv] at h
  obtain ⟨k, hk, hk', wk⟩ := h
  have pb := IsPullback.of_hasPullback t (oneSCPro f ≫ d)
  let x : pullback t (oneSCPro f ≫ d) ⟶ pullback t d :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ oneSCPro f)
      (by simpa only [Category.assoc] using pb.w)
  have wx : RW x := weaRoSCRes f d t pb
  have eq : m ≫ z = k ≫ x := by
    apply pullback.hom_ext
    · dsimp only [x, z]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        hk, hm']
    · dsimp only [x, z]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← Category.assoc, hk', hm]
  exact ⟨z, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    weaRcpre m z (by rw [eq]; exact weaRcom k x wk wx) wm⟩

private theorem wingComm {M A B E D L : SSet.{u}}
    {f : A ⟶ D} {p : B ⟶ D} {q : M ⟶ SimOSCyl f}
    {k : M ⟶ pullback p (oneSCPro f)}
    {b : B ⟶ E} {t : E ⟶ L} {d : D ⟶ L}
    (hk : k ≫ CQ p f = q) (hb : b ≫ t = p ≫ d)
    {K : SSet.{u}} {v : SimOSCyl f ⟶ K} {r : K ⟶ L}
    (hv : v ≫ r = oneSCPro f ≫ d) :
    (k ≫ CP p f ≫ b) ≫ t = (q ≫ v) ≫ r := by
  simp only [Category.assoc, hb, hv, CP, pullback.condition_assoc, ← hk, CQ]

private theorem wingWeak {M B A D : SSet.{u}} {f : A ⟶ D}
    {p : B ⟶ D} [Fibration p] {k : M ⟶ pullback p (oneSCPro f)}
    (h : RelPLif k (CQ p f)) : RW (k ≫ CP p f) := by
  letI : Fibration (CQ p f) := fibopul (IsPullback.of_hasPullback _ _)
  exact weaRcom _ _ (weakRealization_of_relativePathLifting h)
    (weaRpOSCPro f p)

set_option maxHeartbeats 1000000 in
private theorem minimalDescent {M B C E A D F L : SSet.{u}}
    {a : M ⟶ A} {p : B ⟶ D} [Fibration p] {o : C ⟶ F} [Fibration o]
    {t : E ⟶ L} [Fibration t] {f : A ⟶ D} {g : A ⟶ F} {d : D ⟶ L} {e : F ⟶ L}
    {j : M ⟶ B} {l : M ⟶ C} {b : B ⟶ E} {c : C ⟶ E}
    (hm : IsMinimal a) (hB : OverEquiv j a p f) (hC : OverEquiv l a o g)
    (hb : b ≫ t = p ≫ d) (hc : c ≫ t = o ≫ e)
    (h₁ : Presents j l b c) (h₂ : Presents f g d e) :
    GoodSquare b p t d ∧ GoodSquare c o t e := by
  obtain ⟨P, i, u, k, x, hi, hu, hfu, hk, hik, hrel, hx, hx', wx⟩ := makeWing hm hB
  obtain ⟨Q, m, v, z, y, hM, hv, hfv, hz, hmz, hrel', hy, hy', wy⟩ := makeWing hm hC
  letI := monoSCEnd f
  letI := monoSCEnd g
  letI := monoSCEnd j
  letI := monoSCEnd l
  letI : Mono i := hi.mono_fst_of_mono
  letI : Mono m := hM.mono_fst_of_mono
  letI : Fibration (CQ p f) := fibopul (IsPullback.of_hasPullback _ _)
  letI : Fibration (CQ o g) := fibopul (IsPullback.of_hasPullback _ _)
  obtain ⟨q, hP, hQ, hq, hminimal⟩ := glueMinimalFibrations hi hM hu hv
  have comm := h₁.comm
  obtain ⟨w, hw, hw', ww⟩ := h₁
  obtain ⟨r, hr, hr', wr⟩ := h₂
  have he : i ≫ k ≫ CP p f ≫ b = m ≫ z ≫ CP o g ≫ c := by
    rw [reassoc_of% hik, reassoc_of% hmz, comm]
  let J : pushout i m ⟶ E := pushout.desc (k ≫ CP p f ≫ b) (z ≫ CP o g ≫ c) he
  have JL : pushout.inl i m ≫ J = k ≫ CP p f ≫ b := pushout.inl_desc _ _ _
  have JR : pushout.inr i m ≫ J = z ≫ CP o g ≫ c := pushout.inr_desc _ _ _
  have wJ : RW J := by
    apply weaRpRCom hrel hrel' x y
      (CP p f ≫ b) (CP o g ≫ c) hx hy he wx wy
    have eq (h : oneSCEnd j ≫ x ≫ CP p f ≫ b =
        oneSCEnd l ≫ y ≫ CP o g ≫ c) :
        pushout.desc (x ≫ CP p f ≫ b) (y ≫ CP o g ≫ c) h = w := by
      apply pushout.hom_ext
      · rw [pushout.inl_desc, ← Category.assoc, hx', hw]
      · rw [pushout.inr_desc, ← Category.assoc, hy', hw']
    rw [eq]
    exact ww
  have hj : J ≫ t = q ≫ r := by
    apply pushout.hom_ext
    · rw [← Category.assoc, JL, ← Category.assoc (pushout.inl i m) q r, hP.w]
      exact wingComm hk hb hr
    · rw [← Category.assoc, JR, ← Category.assoc (pushout.inr i m) q r, hQ.w]
      exact wingComm hz hc hr'
  have hp : (k ≫ CP p f) ≫ p = u ≫ oneSCPro f := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hk]
  have ho : (z ≫ CP o g) ≫ o = v ≫ oneSCPro g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz]
  let s := IsPushout.of_hasPushout (oneSCEnd f) (oneSCEnd g)
  letI := Adhesive.mono_of_isPushout_of_mono_right s
  letI := Adhesive.mono_of_isPushout_of_mono_left s
  exact ⟨detectWing (fiberDetection hj wJ wr hminimal hP) hr hp
      (by rw [JL, Category.assoc]) hb (wingWeak hrel),
    detectWing (fiberDetection hj wJ wr hminimal hQ) hr' ho
      (by rw [JR, Category.assoc]) hc (wingWeak hrel')⟩

private theorem descent {M B C E A D F L : SSet.{u}}
    {a : M ⟶ A} [Fibration a] {p : B ⟶ D} [Fibration p] {o : C ⟶ F} [Fibration o]
    {t : E ⟶ L} [Fibration t] {f : A ⟶ D} {g : A ⟶ F} {d : D ⟶ L} {e : F ⟶ L}
    {j : M ⟶ B} {l : M ⟶ C} {b : B ⟶ E} {c : C ⟶ E}
    (hB : OverEquiv j a p f) (hC : OverEquiv l a o g)
    (hb : b ≫ t = p ≫ d) (hc : c ≫ t = o ≫ e)
    (h₁ : Presents j l b c) (h₂ : Presents f g d e) :
    GoodSquare b p t d ∧ GoodSquare c o t e := by
  obtain ⟨S, hm, _, H, r, h₀, h₁', hr, hB', hf⟩ := minimalRetract a
  have h : RelPLif S.ι a := RelPLif.of_retract r H hr h₀ h₁' hB' hf
  exact minimalDescent hm (hB.comp h) (hC.comp h) hb hc
    (h₁.restrictCenter S.ι (weakRealization_of_relativePathLifting h)) h₂

private noncomputable abbrev sing {X Y : TopCat.{u}} (f : C(X, Y)) :=
  TopCat.toSSet.map (TopCat.ofHom f)

private noncomputable abbrev ev {X Y : TopCat.{u}} (f : C(X, Y)) :=
  TopCat.toSSet.map (mapPEva (TopCat.ofHom f))

private noncomputable abbrev incl {X Y : TopCat.{u}} (f : C(X, Y)) :=
  TopCat.toSSet.map (mapPCon (TopCat.ofHom f))

private noncomputable abbrev horizontal {A B C D : TopCat.{u}} (s : Square A B C D) :=
  TopCat.toSSet.map (mapPMap _ _ (squCS s))

private theorem inclWeak {X Y : TopCat.{u}} (f : C(X, Y)) : RW (incl f) :=
  reasMwHEqu _ (mapPCwHEqu _)

private theorem inclComm {A B C D : TopCat.{u}} (s : Square A B C D) :
    sing s.ab ≫ incl s.bd = incl s.ac ≫ horizontal s := by
  unfold sing incl horizontal
  rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, mapPMcon]

private theorem evComm {A B C D : TopCat.{u}} (s : Square A B C D) :
    horizontal s ≫ ev s.bd = ev s.ac ≫ sing s.cd := by
  unfold sing ev horizontal
  rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, mapPMeva]

private theorem horCom (c : Cube.{u}) :
    horizontal c.rear ≫ horizontal c.right = horizontal c.left ≫ horizontal c.front := by
  dsimp only [horizontal, Cube.rear, Cube.left, Cube.right, Cube.front]
  erw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
  congr 1
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact Prod.ext (c.top.comm x.val.1) (ContinuousMap.ext fun t => c.bottom.comm (x.val.2 t))

private theorem topPresents (c : Cube.{u}) (hw : RW (sinSCol c.top)) :
    Presents (horizontal c.rear) (horizontal c.left) (horizontal c.right) (horizontal c.front) := by
  letI : Mono (incl c.downA) :=
    mono_of_mono_fac (sinMPCret (TopCat.ofHom c.downA)).choose_spec.2.2.2
  apply (Presents.change (incl c.downA) (incl c.downB) (incl c.downC)
    (inclComm c.rear) (inclComm c.left) (inclWeak _) (inclWeak _) (inclWeak _)
    _ _ (horCom c)).mp
  refine ⟨sinSCol c.top ≫ incl c.downD, ?_, ?_,
    weaRcom _ _ hw (inclWeak _)⟩
  · refine ((reassoc_of% (sinSClef c.top)) (incl c.downD)).trans ?_
    exact congrArg (fun x => oneSCPro (sing c.top.ab) ≫ x) (inclComm c.right)
  · refine ((reassoc_of% (sinSCrig c.top)) (incl c.downD)).trans ?_
    exact congrArg (fun x => oneSCPro (sing c.top.ac) ≫ x) (inclComm c.front)

private theorem outgoing {A B C D : TopCat.{u}} (s : Square A B C D)
    (hA : CompactlyGeneratedSpace A) (hs : GoodSquare (horizontal s) (ev s.ac) (ev s.bd) (sing s.cd)) :
    s.IsHomotopyCartesian := by
  obtain ⟨k, hk, hk', wk⟩ := hs
  exact homCocVCom s hA k hk hk' wk

theorem OMA.solution : type_of% @OMA.S_mo_321968.main := by
  intro c hc hl hr hb ht
  obtain ⟨wt, wb⟩ := cubwRsCol c hc ht hb
  have fibA : Fibration (ev c.downA) := sinMPEfib _
  have fibB : Fibration (ev c.downB) := sinMPEfib _
  have fibC : Fibration (ev c.downC) := sinMPEfib _
  have fibD : Fibration (ev c.downD) := sinMPEfib _
  have hB : OverEquiv (horizontal c.rear) (ev c.downA) (ev c.downB) (sing c.bottom.ab) :=
    relPLcVCom c.rear hr
  have hC : OverEquiv (horizontal c.left) (ev c.downA) (ev c.downC) (sing c.bottom.ac) :=
    relPLcVCom c.left hl
  have hp : Presents (sing c.bottom.ab) (sing c.bottom.ac) (sing c.bottom.bd) (sing c.bottom.cd) :=
    ⟨sinSCol c.bottom, sinSClef c.bottom,
      sinSCrig c.bottom, wb⟩
  have hR' : horizontal c.right ≫ ev c.downD = ev c.downB ≫ sing c.bottom.bd := evComm c.right
  have hF' : horizontal c.front ≫ ev c.downD = ev c.downC ≫ sing c.bottom.cd := evComm c.front
  obtain ⟨hR, hF⟩ := @descent _ _ _ _ _ _ _ _
    _ fibA _ fibB _ fibC _ fibD _ _ _ _ _ _ _ _ hB hC hR' hF' (topPresents c wt) hp
  exact ⟨outgoing c.front (hc c.upperC (by simp)).1 hF,
    outgoing c.right (hc c.upperB (by simp)).1 hR⟩
