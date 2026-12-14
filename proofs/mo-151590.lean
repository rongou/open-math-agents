import OMAStatements.S_mo_151590

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OMA.S_mo_151590

universe u

abbrev moZ := ULift.{u} ℤ
abbrev moA := CommRingCat.of moZ.{u}
abbrev moB := CommRingCat.of (moZ.{u} × moZ.{u})

def moF : moA.{u} ⟶ moB.{u} := CommRingCat.ofHom ((RingHom.id moZ).prod (RingHom.id moZ))
def moP : moB.{u} ⟶ moA.{u} := CommRingCat.ofHom (RingHom.fst moZ moZ)
def moQ : moB.{u} ⟶ moA.{u} := CommRingCat.ofHom (RingHom.snd moZ moZ)

lemma mo_ne : moP.{u} ≠ moQ.{u} := by
  intro h
  have hh := congrArg (fun f : moB.{u} ⟶ moA.{u} => f (1, 0)) h
  change (1 : moZ.{u}) = 0 at hh
  exact one_ne_zero hh

lemma mo_p : moF.{u} ≫ moP.{u} = 𝟙 _ := by ext; rfl
lemma mo_q : moF.{u} ≫ moQ.{u} = 𝟙 _ := by ext; rfl

lemma mo_cart : IsCocartesian ((Functor.const SimplexCategory).map moF.{u}) := by
  intro n m a
  change IsPushout moF (𝟙 moA) (𝟙 moB) moF
  exact IsPushout.of_vert_isIso ⟨by simp⟩

lemma mo_cov (J : GrothendieckTopology Scheme.{u}) : CoversInDegreeZero J
    (specMap ((Functor.const SimplexCategory).map moF.{u})) := by
  change Sieve.generate (Presieve.singleton (Scheme.Spec.map moF.op)) ∈ J _
  have : IsSplitEpi (Scheme.Spec.map moF.{u}.op) := ⟨⟨⟨Scheme.Spec.map moP.{u}.op, by
    rw [← Functor.map_comp]
    change Scheme.Spec.map (moF.{u} ≫ moP.{u}).op = _
    rw [mo_p, op_id, Scheme.Spec.map_id]⟩⟩⟩
  rw [Sieve.generate_of_singleton_isSplitEpi]
  exact J.top_mem _

abbrev moI (n : ℕ) : SimplexCategoryᵒᵖ := op (SimplexCategory.mk n)
abbrev moJ : (SimplexCategory.Truncated 0)ᵒᵖ := op ⟨SimplexCategory.mk 0, le_rfl⟩

lemma mo_obj (j : (SimplexCategory.Truncated 0)ᵒᵖ) : j = moJ := by
  obtain ⟨⟨⟨n⟩, hn⟩⟩ := j
  change n ≤ 0 at hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  rfl

lemma mo_hom (f : moJ ⟶ moJ) : f = 𝟙 moJ := by
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Truncated.Hom.ext
  apply DFunLike.ext
  intro x
  exact @Subsingleton.elim (Fin 1) _ _ _

def mo_truncMap (D E : SSet.Truncated.{u} 0) (a : D.obj moJ ⟶ E.obj moJ) : D ⟶ E where
  app j := (mo_obj j).symm ▸ a
  naturality := by
    intro j k f
    have hj := mo_obj j
    have hk := mo_obj k
    subst j
    subst k
    rw [mo_hom f, D.map_id, E.map_id, Category.id_comp, Category.comp_id]

abbrev moD : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk 1)
abbrev moL := SSet.truncation.{u} 0
noncomputable abbrev moK := SSet.Truncated.cosk.{u} 0
noncomputable abbrev moAdj := SSet.coskAdj.{u} 0

lemma mo_lift {X Y : SSet.{u}} {g : Y ⟶ X}
    (h : IsPullback ((moAdj.unit.app Y).app (moI 1)) (g.app (moI 1))
      (((SSet.cosk 0).map g).app (moI 1)) ((moAdj.unit.app X).app (moI 1)))
    (a : moL.obj moD ⟶ moL.obj Y) (b : moD ⟶ X)
    (hab : a ≫ moL.map g = moL.map b) :
    ∃ e : moD ⟶ Y, moL.map e = a := by
  let z := moAdj.homEquiv moD (moL.obj Y) a
  have hz : z ≫ (SSet.cosk 0).map g = b ≫ moAdj.unit.app X := by
    change z ≫ moK.map (moL.map g) = _
    rw [← moAdj.homEquiv_naturality_right, hab]
    rw [← moAdj.homEquiv_id X, ← moAdj.homEquiv_naturality_left, Category.comp_id]
  have hxy : (((SSet.cosk 0).map g).app (moI 1)) (SSet.yonedaEquiv z) =
      ((moAdj.unit.app X).app (moI 1)) (SSet.yonedaEquiv b) := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hz]
  obtain ⟨x, hx, _⟩ := Types.exists_of_isPullback h _ _ hxy
  let e : moD ⟶ Y := SSet.yonedaEquiv.symm x
  have he : e ≫ moAdj.unit.app Y = z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change ((moAdj.unit.app Y).app (moI 1)) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = _
    rw [Equiv.apply_symm_apply]
    exact hx
  refine ⟨e, (moAdj.homEquiv moD _).injective ?_⟩
  rw [← Category.comp_id (moL.map e), moAdj.homEquiv_naturality_left, moAdj.homEquiv_id]
  exact he

def moV (k : Fin 2) : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.mkHom (OrderHom.const _ k)

lemma mo_noPullback {X Y : SSet.{u}} {g : Y ⟶ X}
    (p q : Y.obj (moI 0)) (hpq : p ≠ q)
    (hgpq : (g.app (moI 0)) p = (g.app (moI 0)) q)
    (hfaces : Y.map (moV 0).op = Y.map (moV 1).op) :
    ¬ IsPullback ((moAdj.unit.app Y).app (moI 1)) (g.app (moI 1))
      (((SSet.cosk 0).map g).app (moI 1)) ((moAdj.unit.app X).app (moI 1)) := by
  classical
  intro h
  let t (k : Fin 2) : moD.obj (moI 0) := SSet.stdSimplex.objEquiv.symm (moV k)
  have ht : t 1 ≠ t 0 := by
    intro ht'
    have ht'' := SSet.stdSimplex.objEquiv.symm.injective ht'
    have hv := congrArg (fun f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 => f.toOrderHom 0) ht''
    change (1 : Fin 2) = 0 at hv
    exact (by decide : (1 : Fin 2) ≠ 0) hv
  let v : moD.obj (moI 0) → Y.obj (moI 0) := fun s => if s = t 0 then p else q
  let a : moL.obj moD ⟶ moL.obj Y := mo_truncMap _ _ (TypeCat.ofHom v)
  let b : moD ⟶ X := SSet.const ((g.app (moI 0)) p)
  have hab : a ≫ moL.map g = moL.map b := by
    apply SSet.Truncated.hom_ext
    intro j
    rw [mo_obj j]
    apply ConcreteCategory.hom_ext
    intro s
    change (g.app (moI 0)) (v s) = (b.app (moI 0)) s
    have hb : (b.app (moI 0)) s = (g.app (moI 0)) p := by
      dsimp [b, SSet.const]
      have hf : (SimplexCategory.mk 0).const (SimplexCategory.mk 0) 0 = 𝟙 _ := Subsingleton.elim _ _
      rw [hf, op_id, X.map_id]
      rfl
    rw [hb]
    dsimp [v]
    split_ifs
    · rfl
    · exact hgpq.symm
  obtain ⟨e, he⟩ := mo_lift h a b hab
  let x : Y.obj (moI 1) := SSet.yonedaEquiv e
  have he' : e = SSet.yonedaEquiv.symm x := (Equiv.symm_apply_apply _ _).symm
  have hv (k : Fin 2) : (Y.map (moV k).op) x = v (t k) := by
    have h' := congrArg (fun f : moL.obj moD ⟶ moL.obj Y => (f.app moJ) (t k)) he
    change (e.app (moI 0)) (t k) = v (t k) at h'
    rw [he', SSet.yonedaEquiv_symm_app_objEquiv_symm] at h'
    exact h'
  have h0 : (Y.map (moV 0).op) x = p := by simpa [v] using hv 0
  have h1 : (Y.map (moV 1).op) x = q := by simpa [v, ht] using hv 1
  exact hpq (h0.symm.trans ((congrArg (fun f => f x) hfaces).trans h1))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151590.main) := by
  intro h
  have hh := (h ⊥ _ mo_cart (mo_cov ⊥)).2 0 (Scheme.Spec.obj (op moA))
  dsimp only at hh
  refine mo_noPullback (Scheme.Spec.map moP.op) (Scheme.Spec.map moQ.op) ?_ ?_ ?_ hh
  · intro e
    exact mo_ne (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective e))
  · change Scheme.Spec.map moP.op ≫ Scheme.Spec.map moF.op =
      Scheme.Spec.map moQ.op ≫ Scheme.Spec.map moF.op
    rw [← Scheme.Spec.map_comp, ← Scheme.Spec.map_comp]
    change Scheme.Spec.map (moF ≫ moP).op = Scheme.Spec.map (moF ≫ moQ).op
    rw [mo_p, mo_q]
  · rfl
