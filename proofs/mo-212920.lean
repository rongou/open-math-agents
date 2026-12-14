import OMAStatements.S_mo_212920

/-
Crux. For every B, A', B' : TopCat.{u}, every f : B ⟶ B' and g : A' ⟶ B',
if f is a Dold fibration, there is a continuous R : I × M → M, where
M = MappingPathPullback f g, such that
  ∀ z : M, R (0, z) = z,
  ∀ (t : I) (z : M), (R (t, z)).1.2.1 = z.1.2.1,
  ∀ (z : M) (s : I), (R (1, z)).1.2.2 s = g z.1.2.1,
  ∀ z : M, (∀ s : I, z.1.2.2 s = g z.1.2.1) →
    ∀ (t s : I), (R (t, z)).1.2.2 s = g z.1.2.1.
The first stage corrects the initial lift in the fiber, and the second
stage uses the lift while shortening the path by s ↦ max t s.
-/

open CategoryTheory ContinuousMap
open OMA.S_mo_212920
open scoped unitInterval

universe u

private theorem deformPaths {B A' B' : TopCat.{u}} {f : B ⟶ B'} {g : A' ⟶ B'}
    (hf : IsDoldFibration f) :
    ∃ R : C(I × MappingPathPullback f g, MappingPathPullback f g),
      (∀ z, R (0, z) = z) ∧
      (∀ t z, (R (t, z)).1.2.1 = z.1.2.1) ∧
      (∀ z s, (R (1, z)).1.2.2 s = g z.1.2.1) ∧
      (∀ z, (∀ s : I, z.1.2.2 s = g z.1.2.1) →
        ∀ t s, (R (t, z)).1.2.2 s = g z.1.2.1) := by
  let M := MappingPathPullback f g
  let b : C(M, B) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let a : C(M, A') :=
    ⟨fun z => z.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩
  let p : C(M, C(I, B')) :=
    ⟨fun z => z.1.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩
  let H : C(I × M, B') :=
    ⟨fun z => p z.2 z.1, continuous_eval.comp
      ((p.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  obtain ⟨L, hL, K, hK₀, hK₁, hK⟩ := hf (TopCat.of M) b H (fun z => z.2.1)
  let tail : C(I × M, C(I, B')) :=
    (⟨fun z : (I × M) × I => p z.1.2 (max z.1.1 z.2),
      continuous_eval.comp
        ((p.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_fst).max continuous_snd))⟩ :
      C((I × M) × I, B')).curry
  have tail_apply (t : I) (z : M) (s : I) : tail (t, z) s = p z (max t s) := rfl
  let U : C(I × M, M) :=
    ⟨fun z => ⟨(K z, a z.2, p z.2), z.2.2.1.trans (hK z.1 z.2).symm, z.2.2.2⟩,
      (K.continuous.prodMk ((a.continuous.comp continuous_snd).prodMk
        (p.continuous.comp continuous_snd))).subtype_mk _⟩
  let V : C(I × M, M) :=
    ⟨fun z => ⟨(L z, a z.2, tail z), by
        rcases z with ⟨t, z⟩
        rw [tail_apply, max_eq_left unitInterval.nonneg']
        exact (hL t z).symm, by
        rcases z with ⟨t, z⟩
        rw [tail_apply, max_eq_right unitInterval.le_one']
        exact z.2.2⟩,
      (L.continuous.prodMk ((a.continuous.comp continuous_snd).prodMk
        tail.continuous)).subtype_mk _⟩
  let mid : C(M, M) := V.comp ((ContinuousMap.const M (0 : I)).prodMk (ContinuousMap.id M))
  let finish : C(M, M) := V.comp ((ContinuousMap.const M (1 : I)).prodMk (ContinuousMap.id M))
  let F : Homotopy (ContinuousMap.id M) mid :=
    ⟨U, fun z => by
      apply Subtype.ext
      exact Prod.ext (hK₀ z) rfl, fun z => by
      apply Subtype.ext
      refine Prod.ext (hK₁ z) (Prod.ext rfl ?_)
      apply ContinuousMap.ext
      intro s
      change p z s = tail (0, z) s
      rw [tail_apply, max_eq_right unitInterval.nonneg']⟩
  let G : Homotopy mid finish := ⟨V, fun _ => rfl, fun _ => rfl⟩
  refine ⟨(F.trans G).toContinuousMap, (F.trans G).map_zero_left, ?_, ?_, ?_⟩
  · intro t z
    change ((F.trans G) (t, z)).1.2.1 = z.1.2.1
    rw [Homotopy.trans_apply]
    split_ifs <;> rfl
  · intro z s
    change ((F.trans G) (1, z)).1.2.2 s = g z.1.2.1
    have hend : (F.trans G) (1, z) = finish z := (F.trans G).map_one_left z
    rw [hend]
    change tail (1, z) s = g z.1.2.1
    rw [tail_apply, max_eq_left unitInterval.le_one']
    exact z.2.2
  · intro z hz t s
    change ((F.trans G) (t, z)).1.2.2 s = g z.1.2.1
    rw [Homotopy.trans_apply]
    split_ifs
    · exact hz s
    · exact (tail_apply _ z s).trans (hz _)

private noncomputable def liftMap {A B A' B' : TopCat.{u}}
    {i : A ⟶ B} {j : A ⟶ A'} {f : B ⟶ B'} {g : A' ⟶ B'}
    (h : IsPullback i j f g) {X : Type u} [TopologicalSpace X]
    (b : C(X, B)) (a : C(X, A')) (w : ∀ x, f (b x) = g (a x)) : C(X, A) :=
  (h.lift (TopCat.ofHom b) (TopCat.ofHom a) (TopCat.ext w)).hom

private theorem liftMap_fst {A B A' B' : TopCat.{u}}
    {i : A ⟶ B} {j : A ⟶ A'} {f : B ⟶ B'} {g : A' ⟶ B'}
    (h : IsPullback i j f g) {X : Type u} [TopologicalSpace X]
    (b : C(X, B)) (a : C(X, A')) (w : ∀ x, f (b x) = g (a x)) (x : X) :
    i (liftMap h b a w x) = b x :=
  congrArg (fun k : TopCat.of X ⟶ B => k x)
    (h.lift_fst (TopCat.ofHom b) (TopCat.ofHom a) (TopCat.ext w))

private theorem liftMap_snd {A B A' B' : TopCat.{u}}
    {i : A ⟶ B} {j : A ⟶ A'} {f : B ⟶ B'} {g : A' ⟶ B'}
    (h : IsPullback i j f g) {X : Type u} [TopologicalSpace X]
    (b : C(X, B)) (a : C(X, A')) (w : ∀ x, f (b x) = g (a x)) (x : X) :
    j (liftMap h b a w x) = a x :=
  congrArg (fun k : TopCat.of X ⟶ A' => k x)
    (h.lift_snd (TopCat.ofHom b) (TopCat.ofHom a) (TopCat.ext w))

private theorem pullbackPointExt {A B A' B' : TopCat.{u}}
    {i : A ⟶ B} {j : A ⟶ A'} {f : B ⟶ B'} {g : A' ⟶ B'}
    (h : IsPullback i j f g) {x y : A} (hi : i x = i y) (hj : j x = j y) : x = y := by
  let cx : A ⟶ A := TopCat.ofHom (ContinuousMap.const A x)
  let cy : A ⟶ A := TopCat.ofHom (ContinuousMap.const A y)
  have he : cx = cy := h.hom_ext (TopCat.ext fun _ => hi) (TopCat.ext fun _ => hj)
  exact congrArg (fun k : A ⟶ A => k x) he

theorem OMA.solution : type_of% @OMA.S_mo_212920.main := by
  intro A B A' B' i j f g h hf
  let M := MappingPathPullback f g
  let c : C(A, M) := comparison h
  obtain ⟨R, hR₀, hRa, hR₁, hRc⟩ := deformPaths hf (g := g)
  let b : C(M, B) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let a : C(M, A') :=
    ⟨fun z => z.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩
  let E : C(M, M) := R.comp ((ContinuousMap.const M (1 : I)).prodMk (ContinuousMap.id M))
  have hE (z : M) : f (b (E z)) = g (a (E z)) :=
    (E z).2.1.symm.trans ((hR₁ z 0).trans (congrArg g (hRa 1 z).symm))
  let r := liftMap h (b.comp E) (a.comp E) hE
  have hrB (z : M) : i (r z) = b (E z) := liftMap_fst h _ _ _ z
  have hrA (z : M) : j (r z) = a (E z) := liftMap_snd h _ _ _ z
  have hEc (z : M) : E z = c (r z) := by
    apply Subtype.ext
    refine Prod.ext (hrB z).symm (Prod.ext (hrA z).symm ?_)
    apply ContinuousMap.ext
    intro s
    change (E z).1.2.2 s = f (i (r z))
    rw [hrB]
    exact (hR₁ z s).trans ((hR₁ z 0).symm.trans (E z).2.1)
  have hcc (x : A) (s : I) : (c x).1.2.2 s = g (c x).1.2.1 :=
    congrArg (fun k : A ⟶ B' => k x) h.w
  let T : C(I × A, M) := R.comp ((ContinuousMap.id I).prodMap c)
  have hT (z : I × A) : f (b (T z)) = g (a (T z)) :=
    (T z).2.1.symm.trans
      ((hRc (c z.2) (hcc z.2) z.1 0).trans (congrArg g (hRa z.1 (c z.2)).symm))
  let S := liftMap h (b.comp T) (a.comp T) hT
  have hSB (z : I × A) : i (S z) = b (T z) := liftMap_fst h _ _ _ z
  have hSA (z : I × A) : j (S z) = a (T z) := liftMap_snd h _ _ _ z
  refine ⟨⟨c, r, ?_, ?_⟩, rfl⟩
  · let P : Homotopy (ContinuousMap.id A) (r.comp c) :=
      ⟨S, fun x => by
        apply pullbackPointExt h
        · change i (S (0, x)) = i x
          rw [hSB]
          change b (R (0, c x)) = i x
          rw [hR₀]
          rfl
        · change j (S (0, x)) = j x
          rw [hSA]
          change a (R (0, c x)) = j x
          rw [hR₀]
          rfl, fun x => by
        apply pullbackPointExt h
        · exact (hSB (1, x)).trans (hrB (c x)).symm
        · exact (hSA (1, x)).trans (hrA (c x)).symm⟩
    exact ⟨P.symm⟩
  · let Q : Homotopy (ContinuousMap.id M) (c.comp r) := ⟨R, hR₀, hEc⟩
    exact ⟨Q.symm⟩
