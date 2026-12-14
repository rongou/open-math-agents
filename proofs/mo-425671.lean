import OMAStatements.S_mo_425671

namespace OMA.P_mo_425671

open OMA.S_mo_425671

/-!
# Proof of MO 425671: Index-Coclosure for Monoidal Categories

We prove all four parts of `OMA.S_mo_425671.main` constructively (zero `Classical.choice`,
zero extra imports beyond the statement module):
1. Exact equivalence `IndexCoclosure C T ≃ ParametricLeftAdjoint C T` and extension of any
   index-coclosure to a full left adjoint `PolyLeftAdjoint C T Y` on `Poly_C^op`.
2. Uniqueness of index-coclosures up to canonical natural isomorphism in `Poly_C`.
3. Preservation of all pullbacks and equalizers (connected limits) by `Y ⊗ -`.
4. Explicit index-coclosures for arbitrary Cartesian categories, `(Set, +)`, `(Poly_Set, ⊗_D)`,
   and `(Poly_Set, ◁)`.
-/

/-! ## Section 0: Elementary Helpers on `Poly_C` -/

private def yonHomEquiv {C : Cat} (P : PolyObj C) (Z : C.Obj) :
    PolyHom (yonObj C Z) P ≃ Σ i : P.idx, C.Hom (P.dir i) Z where
  toFun φ := φ Unit.unit
  invFun s := fun _ => s
  left_inv φ := funext fun u => by cases u; rfl
  right_inv _ := rfl

private lemma sigma_pair_ext {α : Type 0} {β : α → Type 0} {γ : ∀ a, β a → Type 0}
    {a : α} {s₁ s₂ : Σ b : β a, γ a b} (h : s₁ = s₂) :
    (⟨⟨a, s₁.1⟩, s₁.2⟩ : Σ ab : Σ a, β a, γ ab.1 ab.2) = ⟨⟨a, s₂.1⟩, s₂.2⟩ := by
  cases h; rfl

private lemma sigma_fiber_ext {X Y A : Type 0} {i₁ i₂ : X → Sum Y Unit}
    {h₁ : { x : X // i₁ x = Sum.inr Unit.unit } → A}
    {h₂ : { x : X // i₂ x = Sum.inr Unit.unit } → A}
    (hi : i₁ = i₂)
    (hh : ∀ (x : X) (hx₁ : i₁ x = Sum.inr Unit.unit) (hx₂ : i₂ x = Sum.inr Unit.unit),
      h₁ ⟨x, hx₁⟩ = h₂ ⟨x, hx₂⟩) :
    (⟨i₁, h₁⟩ : Σ i : X → Sum Y Unit, { x : X // i x = Sum.inr Unit.unit } → A) =
      ⟨i₂, h₂⟩ := by
  cases hi
  congr 1
  funext ⟨x, hx⟩
  exact hh x hx hx

/-! ## Section 1: Canonical Characterizations (Part 1) -/

private def indexToParametric {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T) :
    ParametricLeftAdjoint C T where
  Lobj := E.obj
  Lmap := E.map
  Lmap_id := E.map_id
  Lmap_comp := E.map_comp
  adjEquiv X Y Z := (yonHomEquiv (E.obj X Y) Z).trans (E.equiv X Y Z).symm
  adjNat f g h φ := by
    apply (E.equiv _ _ _).injective
    rw [E.nat]
    dsimp only [Equiv.trans_apply, yonHomEquiv]
    rw [(E.equiv _ _ _).apply_symm_apply, (E.equiv _ _ _).apply_symm_apply]
    exact Sigma.ext rfl (heq_of_eq (C.comp_assoc _ _ _))

private def parametricToIndex {C : Cat} {T : Bifunctor C} (P : ParametricLeftAdjoint C T) :
    IndexCoclosure C T where
  obj := P.Lobj
  map := P.Lmap
  map_id := P.Lmap_id
  map_comp := P.Lmap_comp
  equiv X Y Z := (P.adjEquiv X Y Z).symm.trans (yonHomEquiv (P.Lobj X Y) Z)
  nat f g h k := by
    let φ : PolyHom (yonObj C _) (P.Lobj _ _) := (P.adjEquiv _ _ _).symm k
    have hNat := P.adjNat f g h φ
    have hk : P.adjEquiv _ _ _ φ = k := (P.adjEquiv _ _ _).apply_symm_apply k
    rw [hk] at hNat
    have hSymm : (P.adjEquiv _ _ _).symm (C.comp f (C.comp k (T.map g h))) =
        polyComp (yonMap h) (polyComp φ (P.Lmap f g)) := by
      rw [← hNat]
      exact (P.adjEquiv _ _ _).symm_apply_apply _
    change ((P.adjEquiv _ _ _).symm (C.comp f (C.comp k (T.map g h)))) Unit.unit =
      ⟨(P.Lmap f g (φ Unit.unit).1).1, C.comp (P.Lmap f g (φ Unit.unit).1).2 (C.comp (φ Unit.unit).2 h)⟩
    rw [hSymm]
    exact Sigma.ext rfl (heq_of_eq (C.comp_assoc _ _ _))

private def part1a_equiv (C : Cat) (T : Bifunctor C) :
    IndexCoclosure C T ≃ ParametricLeftAdjoint C T where
  toFun := indexToParametric
  invFun := parametricToIndex
  left_inv E := by
    cases E with
    | mk obj map map_id map_comp equiv nat =>
      simp only [parametricToIndex, indexToParametric]
      congr 1
  right_inv P := by
    cases P with
    | mk Lobj Lmap Lmap_id Lmap_comp adjEquiv adjNat =>
      simp only [indexToParametric, parametricToIndex]
      congr 1

private def part1b_polyLeftAdjoint (C : Cat) (T : Bifunctor C)
    (E : IndexCoclosure C T) (Y : C.Obj) : PolyLeftAdjoint C T Y where
  Lobj P := ⟨Σ i : P.idx, (E.obj (P.dir i) Y).idx, fun ik => (E.obj (P.dir ik.1) Y).dir ik.2⟩
  Lmap α := fun ik =>
    ⟨⟨(α ik.1).1, (E.map (α ik.1).2 (C.id Y) ik.2).1⟩, (E.map (α ik.1).2 (C.id Y) ik.2).2⟩
  Lmap_id P := funext fun ⟨i, k⟩ => by
    have hid : E.map (C.id (P.dir i)) (C.id Y) k = ⟨k, C.id _⟩ :=
      congrFun (E.map_id (P.dir i) Y) k
    exact sigma_pair_ext (γ := fun i' k' => C.Hom ((E.obj (P.dir i') Y).dir k') _) hid
  Lmap_comp := fun {_ _ P₃} φ ψ => funext fun ⟨i, k⟩ => by
    have hcomp : E.map (C.comp (ψ (φ i).1).2 (φ i).2) (C.id Y) k =
        polyComp (E.map (φ i).2 (C.id Y)) (E.map (ψ (φ i).1).2 (C.id Y)) k := by
      have hc := E.map_comp (φ i).2 (ψ (φ i).1).2 (C.id Y) (C.id Y)
      rw [C.id_comp] at hc
      exact congrFun hc k
    exact sigma_pair_ext (γ := fun i' k' => C.Hom ((E.obj (P₃.dir i') Y).dir k') _) hcomp
  adjEquiv P Q :=
    { toFun := fun φ j =>
        ⟨(φ j).1.1, (E.equiv (P.dir (φ j).1.1) Y (Q.dir j)).symm ⟨(φ j).1.2, (φ j).2⟩⟩
      invFun := fun ψ j =>
        ⟨⟨(ψ j).1, (E.equiv (P.dir (ψ j).1) Y (Q.dir j) (ψ j).2).1⟩,
          (E.equiv (P.dir (ψ j).1) Y (Q.dir j) (ψ j).2).2⟩
      left_inv := fun φ => funext fun j =>
        sigma_pair_ext (γ := fun i' k' => C.Hom ((E.obj (P.dir i') Y).dir k') (Q.dir j))
          ((E.equiv (P.dir (φ j).1.1) Y (Q.dir j)).apply_symm_apply ⟨(φ j).1.2, (φ j).2⟩)
      right_inv := fun ψ => funext fun j =>
        Sigma.ext rfl (heq_of_eq ((E.equiv (P.dir (ψ j).1) Y (Q.dir j)).symm_apply_apply
          (ψ j).2)) }
  adjNat := fun {P P' Q Q'} α β φ => funext fun j' => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    let j := (β j').1
    let f := (β j').2
    let i := (φ j).1.1
    let k := (φ j).1.2
    let m := (φ j).2
    let a := (α i).2
    change (E.equiv (P'.dir (α i).1) Y (Q'.dir j')).symm
        ⟨(E.map a (C.id Y) k).1, C.comp (C.comp (E.map a (C.id Y) k).2 m) f⟩ =
      C.comp (C.comp a ((E.equiv (P.dir i) Y (Q.dir j)).symm ⟨k, m⟩)) (T.map (C.id Y) f)
    apply (E.equiv (P'.dir (α i).1) Y (Q'.dir j')).injective
    rw [(E.equiv (P'.dir (α i).1) Y (Q'.dir j')).apply_symm_apply, C.comp_assoc a, E.nat,
      (E.equiv (P.dir i) Y (Q.dir j)).apply_symm_apply]
    exact Sigma.ext rfl (heq_of_eq (C.comp_assoc _ _ _))

/-! ## Section 2: Uniqueness up to Canonical Natural Isomorphism (Part 2) -/

private def coclosureTrans {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) (X Y : C.Obj) :
    PolyHom (E₁.obj X Y) (E₂.obj X Y) :=
  fun i => E₂.equiv X Y ((E₁.obj X Y).dir i)
    ((E₁.equiv X Y ((E₁.obj X Y).dir i)).symm ⟨i, C.id _⟩)

private lemma equiv_eq_comp_coclosureTrans {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) {X Y Z : C.Obj} (k : C.Hom X (T.obj Y Z)) :
    E₂.equiv X Y Z k =
      ⟨(coclosureTrans E₁ E₂ X Y (E₁.equiv X Y Z k).1).1,
        C.comp (coclosureTrans E₁ E₂ X Y (E₁.equiv X Y Z k).1).2 (E₁.equiv X Y Z k).2⟩ := by
  let i := (E₁.equiv X Y Z k).1
  let h := (E₁.equiv X Y Z k).2
  let u := (E₁.equiv X Y ((E₁.obj X Y).dir i)).symm ⟨i, C.id _⟩
  have hk : C.comp (C.id X) (C.comp u (T.map (C.id Y) h)) = k := by
    apply (E₁.equiv X Y Z).injective
    rw [E₁.nat]
    have hu : E₁.equiv X Y ((E₁.obj X Y).dir i) u = ⟨i, C.id _⟩ :=
      (E₁.equiv X Y ((E₁.obj X Y).dir i)).apply_symm_apply ⟨i, C.id _⟩
    rw [hu]
    have hid : E₁.map (C.id X) (C.id Y) i = ⟨i, C.id _⟩ :=
      congrFun (E₁.map_id X Y) i
    cases hm : E₁.map (C.id X) (C.id Y) i with
    | mk i' m =>
      rw [hm] at hid
      cases hid
      dsimp only
      rw [C.id_comp, C.id_comp]
  have hEq := congrArg (E₂.equiv X Y Z) hk.symm
  rw [hEq, E₂.nat]
  have hid2 : E₂.map (C.id X) (C.id Y) (E₂.equiv X Y ((E₁.obj X Y).dir i) u).1 =
      ⟨(E₂.equiv X Y ((E₁.obj X Y).dir i) u).1, C.id _⟩ :=
    congrFun (E₂.map_id X Y) _
  cases hm2 : E₂.map (C.id X) (C.id Y) (E₂.equiv X Y ((E₁.obj X Y).dir i) u).1 with
  | mk j' m =>
    rw [hm2] at hid2
    cases hid2
    dsimp only
    rw [C.id_comp]
    rfl

private def part2_iso {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) (X Y : C.Obj) :
    PolyIso (E₁.obj X Y) (E₂.obj X Y) where
  toHom := coclosureTrans E₁ E₂ X Y
  invHom := coclosureTrans E₂ E₁ X Y
  left_inv := funext fun i => by
    let u := (E₁.equiv X Y ((E₁.obj X Y).dir i)).symm ⟨i, C.id _⟩
    have h1 := equiv_eq_comp_coclosureTrans E₂ E₁ u
    have hu : E₁.equiv X Y ((E₁.obj X Y).dir i) u = ⟨i, C.id _⟩ :=
      (E₁.equiv X Y ((E₁.obj X Y).dir i)).apply_symm_apply ⟨i, C.id _⟩
    rw [hu] at h1
    exact h1.symm
  right_inv := funext fun j => by
    let v := (E₂.equiv X Y ((E₂.obj X Y).dir j)).symm ⟨j, C.id _⟩
    have h2 := equiv_eq_comp_coclosureTrans E₁ E₂ v
    have hv : E₂.equiv X Y ((E₂.obj X Y).dir j) v = ⟨j, C.id _⟩ :=
      (E₂.equiv X Y ((E₂.obj X Y).dir j)).apply_symm_apply ⟨j, C.id _⟩
    rw [hv] at h2
    exact h2.symm

private lemma part2_nat {C : Cat} {T : Bifunctor C}
    (E₁ E₂ : IndexCoclosure C T) {X X' Y Y' : C.Obj}
    (f : C.Hom X' X) (g : C.Hom Y Y') :
    polyComp (E₁.map f g) (part2_iso E₁ E₂ X' Y').toHom =
      polyComp (part2_iso E₁ E₂ X Y).toHom (E₂.map f g) := by
  funext i
  let Z := (E₁.obj X Y).dir i
  let u := (E₁.equiv X Y Z).symm ⟨i, C.id Z⟩
  let k := C.comp f (C.comp u (T.map g (C.id Z)))
  have hL := equiv_eq_comp_coclosureTrans E₁ E₂ k
  have h1k : E₁.equiv X' Y' Z k = E₁.map f g i := by
    rw [show k = C.comp f (C.comp u (T.map g (C.id Z))) from rfl, E₁.nat]
    have hu : E₁.equiv X Y Z u = ⟨i, C.id Z⟩ := (E₁.equiv X Y Z).apply_symm_apply ⟨i, C.id Z⟩
    rw [hu]
    exact Sigma.ext rfl (heq_of_eq (by rw [C.id_comp, C.comp_id]))
  have h2k : E₂.equiv X' Y' Z k = polyComp (coclosureTrans E₁ E₂ X Y) (E₂.map f g) i := by
    rw [show k = C.comp f (C.comp u (T.map g (C.id Z))) from rfl, E₂.nat]
    dsimp only [polyComp, coclosureTrans]
    exact Sigma.ext rfl (heq_of_eq (by rw [C.comp_id]))
  rw [h1k] at hL
  change polyComp (E₁.map f g) (coclosureTrans E₁ E₂ X' Y') i =
    polyComp (coclosureTrans E₁ E₂ X Y) (E₂.map f g) i
  exact hL.symm.trans h2k

/-! ## Section 3: Connected Limit Preservation (Part 3) -/

private lemma equiv_comp_map_id {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    {W Y Z Z' : C.Obj} (h : C.Hom Z Z') (k : C.Hom W (T.obj Y Z)) :
    E.equiv W Y Z' (C.comp k (T.map (C.id Y) h)) =
      ⟨(E.equiv W Y Z k).1, C.comp (E.equiv W Y Z k).2 h⟩ := by
  have hnat := E.nat (C.id W) (C.id Y) h k
  rw [C.id_comp] at hnat
  rw [hnat]
  have hid : E.map (C.id W) (C.id Y) (E.equiv W Y Z k).1 =
      ⟨(E.equiv W Y Z k).1, C.id _⟩ :=
    congrFun (E.map_id W Y) _
  cases hm : E.map (C.id W) (C.id Y) (E.equiv W Y Z k).1 with
  | mk i' m =>
    rw [hm] at hid
    cases hid
    dsimp only
    rw [C.id_comp]

private lemma part3_preserves_pullback {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    (Y : C.Obj) {P A B D : C.Obj}
    (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A D) (g : C.Hom B D)
    (hpb : IsPullback C p₁ p₂ f g) :
    IsPullback C (T.map (C.id Y) p₁) (T.map (C.id Y) p₂)
      (T.map (C.id Y) f) (T.map (C.id Y) g) := by
  refine ⟨?_, ?_⟩
  · rw [← T.map_comp, ← T.map_comp, C.id_comp, hpb.1]
  · intro W u v huv
    have hu : E.equiv W Y D (C.comp u (T.map (C.id Y) f)) =
        ⟨(E.equiv W Y A u).1, C.comp (E.equiv W Y A u).2 f⟩ :=
      equiv_comp_map_id E f u
    have hv : E.equiv W Y D (C.comp v (T.map (C.id Y) g)) =
        ⟨(E.equiv W Y B v).1, C.comp (E.equiv W Y B v).2 g⟩ :=
      equiv_comp_map_id E g v
    have hEq : (⟨(E.equiv W Y A u).1, C.comp (E.equiv W Y A u).2 f⟩ :
        Σ i : (E.obj W Y).idx, C.Hom ((E.obj W Y).dir i) D) =
        ⟨(E.equiv W Y B v).1, C.comp (E.equiv W Y B v).2 g⟩ := by
      rw [← hu, ← hv, huv]
    cases hA : E.equiv W Y A u with
    | mk i₁ u' =>
      cases hB : E.equiv W Y B v with
      | mk i₂ v' =>
        rw [hA, hB] at hEq
        dsimp only at hEq
        have hi : i₁ = i₂ := congrArg Sigma.fst hEq
        subst hi
        have hcomm : C.comp u' f = C.comp v' g := eq_of_heq (Sigma.mk.inj hEq).2
        rcases hpb.2 u' v' hcomm with ⟨h', ⟨hp1', hp2'⟩, huniq'⟩
        refine ⟨(E.equiv W Y P).symm ⟨i₁, h'⟩, ⟨?_, ?_⟩, ?_⟩
        · apply (E.equiv W Y A).injective
          rw [equiv_comp_map_id, (E.equiv W Y P).apply_symm_apply, hA, hp1']
        · apply (E.equiv W Y B).injective
          rw [equiv_comp_map_id, (E.equiv W Y P).apply_symm_apply, hB, hp2']
        · intro h₂ ⟨h2p1, h2p2⟩
          apply (E.equiv W Y P).injective
          rw [(E.equiv W Y P).apply_symm_apply]
          have h2a := congrArg (E.equiv W Y A) h2p1
          rw [equiv_comp_map_id, hA] at h2a
          have h2b := congrArg (E.equiv W Y B) h2p2
          rw [equiv_comp_map_id, hB] at h2b
          cases hP2 : E.equiv W Y P h₂ with
          | mk i₂' h₂' =>
            rw [hP2] at h2a h2b
            dsimp only at h2a h2b
            have hi2 : i₂' = i₁ := congrArg Sigma.fst h2a
            subst hi2
            have hp1₂ : C.comp h₂' p₁ = u' := eq_of_heq (Sigma.mk.inj h2a).2
            have hp2₂ : C.comp h₂' p₂ = v' := eq_of_heq (Sigma.mk.inj h2b).2
            rw [huniq' h₂' ⟨hp1₂, hp2₂⟩]

private lemma part3_preserves_equalizer {C : Cat} {T : Bifunctor C} (E : IndexCoclosure C T)
    (Y : C.Obj) {EqObj A B : C.Obj}
    (e : C.Hom EqObj A) (f g : C.Hom A B)
    (heq : IsEqualizer C e f g) :
    IsEqualizer C (T.map (C.id Y) e) (T.map (C.id Y) f) (T.map (C.id Y) g) := by
  refine ⟨?_, ?_⟩
  · rw [← T.map_comp, ← T.map_comp, C.id_comp, heq.1]
  · intro W u hu
    have hf : E.equiv W Y B (C.comp u (T.map (C.id Y) f)) =
        ⟨(E.equiv W Y A u).1, C.comp (E.equiv W Y A u).2 f⟩ :=
      equiv_comp_map_id E f u
    have hg : E.equiv W Y B (C.comp u (T.map (C.id Y) g)) =
        ⟨(E.equiv W Y A u).1, C.comp (E.equiv W Y A u).2 g⟩ :=
      equiv_comp_map_id E g u
    have hEq : (⟨(E.equiv W Y A u).1, C.comp (E.equiv W Y A u).2 f⟩ :
        Σ i : (E.obj W Y).idx, C.Hom ((E.obj W Y).dir i) B) =
        ⟨(E.equiv W Y A u).1, C.comp (E.equiv W Y A u).2 g⟩ := by
      rw [← hf, ← hg, hu]
    cases hA : E.equiv W Y A u with
    | mk i u' =>
      rw [hA] at hEq
      dsimp only at hEq
      have hcomm : C.comp u' f = C.comp u' g := eq_of_heq (Sigma.mk.inj hEq).2
      rcases heq.2 u' hcomm with ⟨h', he', huniq'⟩
      refine ⟨(E.equiv W Y EqObj).symm ⟨i, h'⟩, ?_, ?_⟩
      · apply (E.equiv W Y A).injective
        rw [equiv_comp_map_id, (E.equiv W Y EqObj).apply_symm_apply, hA, he']
      · intro h₂ h2e
        apply (E.equiv W Y EqObj).injective
        rw [(E.equiv W Y EqObj).apply_symm_apply]
        have h2a := congrArg (E.equiv W Y A) h2e
        rw [equiv_comp_map_id, hA] at h2a
        cases hE2 : E.equiv W Y EqObj h₂ with
        | mk i₂ h₂' =>
          rw [hE2] at h2a
          dsimp only at h2a
          have hi2 : i₂ = i := congrArg Sigma.fst h2a
          subst hi2
          have he₂ : C.comp h₂' e = u' := eq_of_heq (Sigma.mk.inj h2a).2
          rw [huniq' h₂' he₂]

/-! ## Section 4: Four Explicit Families of Index-Coclosures (Part 4) -/

/-- Part 4a: Every Cartesian category `(C, ×)` is index-coclosed via `I(X, Y) = C(X, Y)` and
`c_i = X`. -/
private def part4a_cartesian (C : Cat) (P : HasBinaryProducts C) :
    IndexCoclosure C (prodBifunctor P) where
  obj X Y := ⟨C.Hom X Y, fun _ => X⟩
  map f g := fun i => ⟨C.comp f (C.comp i g), f⟩
  map_id X Y := funext fun i => by
    change (⟨C.comp (C.id X) (C.comp i (C.id Y)), C.id X⟩ : Σ _ : C.Hom X Y, C.Hom X X) =
      ⟨i, C.id X⟩
    rw [C.comp_id, C.id_comp]
  map_comp f₁ f₂ g₁ g₂ := funext fun i => by
    change (⟨C.comp (C.comp f₂ f₁) (C.comp i (C.comp g₁ g₂)), C.comp f₂ f₁⟩ :
        Σ _ : C.Hom _ _, C.Hom _ _) =
      ⟨C.comp f₂ (C.comp (C.comp f₁ (C.comp i g₁)) g₂), C.comp f₂ f₁⟩
    congr 1
    calc C.comp (C.comp f₂ f₁) (C.comp i (C.comp g₁ g₂))
        = C.comp f₂ (C.comp f₁ (C.comp i (C.comp g₁ g₂))) := C.comp_assoc _ _ _
      _ = C.comp f₂ (C.comp f₁ (C.comp (C.comp i g₁) g₂)) := by rw [C.comp_assoc]
      _ = C.comp f₂ (C.comp (C.comp f₁ (C.comp i g₁)) g₂) := by rw [← C.comp_assoc f₁]
  equiv X Y Z :=
    { toFun := fun k => ⟨C.comp k (P.fst Y Z), C.comp k (P.snd Y Z)⟩
      invFun := fun ih => P.pair ih.1 ih.2
      left_inv := fun k => P.pair_uniq k
      right_inv := fun ⟨i, h⟩ => Sigma.ext (P.pair_fst i h) (heq_of_eq (P.pair_snd i h)) }
  nat f g h k := by
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp only [prodBifunctor]
      calc C.comp (C.comp f (C.comp k (P.pair (C.comp (P.fst _ _) g) (C.comp (P.snd _ _) h))))
            (P.fst _ _)
          = C.comp f (C.comp (C.comp k (P.pair (C.comp (P.fst _ _) g) (C.comp (P.snd _ _) h)))
              (P.fst _ _)) := C.comp_assoc _ _ _
        _ = C.comp f (C.comp k (C.comp (P.pair (C.comp (P.fst _ _) g) (C.comp (P.snd _ _) h))
              (P.fst _ _))) := by rw [C.comp_assoc]
        _ = C.comp f (C.comp k (C.comp (P.fst _ _) g)) := by rw [P.pair_fst]
        _ = C.comp f (C.comp (C.comp k (P.fst _ _)) g) := congrArg (C.comp f) (C.comp_assoc k (P.fst _ _) g).symm
    · dsimp only [prodBifunctor]
      calc C.comp (C.comp f (C.comp k (P.pair (C.comp (P.fst _ _) g) (C.comp (P.snd _ _) h))))
            (P.snd _ _)
          = C.comp f (C.comp (C.comp k (P.pair (C.comp (P.fst _ _) g) (C.comp (P.snd _ _) h)))
              (P.snd _ _)) := C.comp_assoc _ _ _
        _ = C.comp f (C.comp k (C.comp (P.pair (C.comp (P.fst _ _) g) (C.comp (P.snd _ _) h))
              (P.snd _ _))) := by rw [C.comp_assoc]
        _ = C.comp f (C.comp k (C.comp (P.snd _ _) h)) := by rw [P.pair_snd]
        _ = C.comp f (C.comp (C.comp k (P.snd _ _)) h) := congrArg (C.comp f) (C.comp_assoc k (P.snd _ _) h).symm

/-- Part 4b: The extensive coproduct `(Set, +)` is index-coclosed via `I(X, Y) = (X → Y + 1)`
and `c_i = i⁻¹(1)`. -/
private def part4b_extensiveSet : IndexCoclosure SetCat setSumBifunctor where
  obj X Y := ⟨X → Sum Y Unit, fun i => { x : X // i x = Sum.inr Unit.unit }⟩
  map f g := fun i =>
    ⟨fun x' => Sum.map g (fun u => u) (i (f x')),
      fun ⟨x', hx'⟩ => ⟨f x', by
        dsimp only at hx'
        cases hi : i (f x') with
        | inl y => rw [hi] at hx'; cases hx'
        | inr u => cases u; rfl⟩⟩
  map_id X Y := funext fun i => by
    have hidx : (fun x => Sum.map (fun y => y) (fun u => u) (i x)) = i :=
      funext fun x => by cases i x <;> rfl
    exact sigma_fiber_ext hidx (fun _ _ _ => rfl)
  map_comp f₁ f₂ g₁ g₂ := funext fun i => by
    have hidx : (fun x => Sum.map (fun y => g₂ (g₁ y)) (fun u => u) (i (f₁ (f₂ x)))) =
        (fun x => Sum.map g₂ (fun u => u) (Sum.map g₁ (fun u => u) (i (f₁ (f₂ x))))) :=
      funext fun x => by cases i (f₁ (f₂ x)) <;> rfl
    exact sigma_fiber_ext hidx (fun _ _ _ => rfl)
  equiv X Y Z :=
    { toFun := fun k =>
        ⟨fun x => Sum.map (fun y => y) (fun _ => Unit.unit) (k x),
          fun ⟨x, hx⟩ =>
            match hk : k x with
            | Sum.inl _ => False.elim (by dsimp only at hx; rw [hk] at hx; cases hx)
            | Sum.inr z => z⟩
      invFun := fun ⟨i, h⟩ x =>
        match hi : i x with
        | Sum.inl y => Sum.inl y
        | Sum.inr Unit.unit => Sum.inr (h ⟨x, hi⟩)
      left_inv := fun k => funext fun x => by
        dsimp only
        split <;> rename_i hi
        · cases hk : k x with
          | inl y' => rw [hk] at hi; cases hi; rfl
          | inr z => rw [hk] at hi; cases hi
        · split <;> rename_i hk
          · rw [hk] at hi; cases hi
          · exact hk.symm
      right_inv := fun ⟨i, h⟩ => by
        have hidx : (fun x => Sum.map (fun y => y) (fun _ => Unit.unit)
            (match hi : i x with
              | Sum.inl y => Sum.inl y
              | Sum.inr Unit.unit => Sum.inr (h ⟨x, hi⟩))) = i :=
          funext fun x => by
            split <;> rename_i hi
            · exact hi.symm
            · exact hi.symm
        refine sigma_fiber_ext hidx (fun x hx₁ hx₂ => ?_)
        dsimp only
        split <;> rename_i h'
        · exfalso
          split at h' <;> rename_i hi
          · rw [hi] at hx₂; cases hx₂
          · cases h'
        · split at h' <;> rename_i hi
          · cases h'
          · cases h'; rfl }
  nat f g h k := by
    have hidx : (fun x' => Sum.map (fun y' => y') (fun _ => Unit.unit)
        (Sum.map g h (k (f x')))) =
        (fun x' => Sum.map g (fun u => u)
          (Sum.map (fun y => y) (fun _ => Unit.unit) (k (f x')))) :=
      funext fun x' => by cases k (f x') <;> rfl
    refine sigma_fiber_ext hidx (fun x' hx₁ hx₂ => ?_)
    dsimp only [SetCat, setSumBifunctor]
    split <;> rename_i h1
    · exfalso
      dsimp only [SetCat, setSumBifunctor] at hx₁
      rw [h1] at hx₁
      cases hx₁
    · change _ = h (match h2 : k (f x') with
        | Sum.inl _ => _
        | Sum.inr z => z)
      split <;> rename_i h2
      · rw [h2] at h1; cases h1
      · rw [h2] at h1; cases h1; rfl

/-- Part 4c: The Dirichlet tensor product `⊗_D` on `Poly_Set` is index-coclosed via
`I((A, p), (B, q)) = (A → B)` and `c_f = (A, a ↦ (q_(f a) → p_a))`. -/
private def part4c_polyDirichlet :
    IndexCoclosure (PolyCat SetCat) polyDirichletBifunctor where
  obj A B := ⟨A.idx → B.idx, fun f => ⟨A.idx, fun a => B.dir (f a) → A.dir a⟩⟩
  map φ ψ := fun f =>
    ⟨fun a' => (ψ (f (φ a').1)).1,
      fun a' => ⟨(φ a').1, fun k d' => (φ a').2 (k ((ψ (f (φ a').1)).2 d'))⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  equiv _ _ _ :=
    { toFun := fun k =>
        ⟨fun a => (k a).1.1,
          fun a => ⟨(k a).1.2, fun dC dB => (k a).2 (dB, dC)⟩⟩
      invFun := fun fh a =>
        ⟨(fh.1 a, (fh.2 a).1), fun pq => (fh.2 a).2 pq.2 pq.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat _ _ _ _ := rfl

/-- Part 4d: The substitution (composition) product `◁` on `Poly_Set` is index-coclosed via
`I((A, p), (B, q)) = (A → B)` and `c_f = (Σ a : A, q_(f a), (a, d) ↦ p_a)`. -/
private def part4d_polySubst :
    IndexCoclosure (PolyCat SetCat) polySubstBifunctor where
  obj A B := ⟨A.idx → B.idx, fun f => ⟨Σ a : A.idx, B.dir (f a), fun ad => A.dir ad.1⟩⟩
  map φ ψ := fun f =>
    ⟨fun a' => (ψ (f (φ a').1)).1,
      fun ad' => ⟨⟨(φ ad'.1).1, (ψ (f (φ ad'.1).1)).2 ad'.2⟩, (φ ad'.1).2⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  equiv _ _ _ :=
    { toFun := fun k =>
        ⟨fun a => (k a).1.1,
          fun ad => ⟨(k ad.1).1.2 ad.2, fun r => (k ad.1).2 ⟨ad.2, r⟩⟩⟩
      invFun := fun fh a =>
        ⟨⟨fh.1 a, fun d => (fh.2 ⟨a, d⟩).1⟩, fun dr => (fh.2 ⟨a, dr.1⟩).2 dr.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat _ _ _ _ := rfl

end OMA.P_mo_425671

theorem OMA.solution : type_of% @OMA.S_mo_425671.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C T
    exact ⟨⟨OMA.P_mo_425671.part1a_equiv C T⟩,
      fun E Y => ⟨OMA.P_mo_425671.part1b_polyLeftAdjoint C T E Y⟩⟩
  · intro C T E₁ E₂
    exact ⟨OMA.P_mo_425671.part2_iso E₁ E₂, fun f g => OMA.P_mo_425671.part2_nat E₁ E₂ f g⟩
  · intro C T E Y
    exact ⟨fun p₁ p₂ f g hpb => OMA.P_mo_425671.part3_preserves_pullback E Y p₁ p₂ f g hpb,
      fun e f g heq => OMA.P_mo_425671.part3_preserves_equalizer E Y e f g heq⟩
  · exact ⟨fun C P => ⟨OMA.P_mo_425671.part4a_cartesian C P⟩,
      ⟨OMA.P_mo_425671.part4b_extensiveSet⟩,
      ⟨OMA.P_mo_425671.part4c_polyDirichlet⟩,
      ⟨OMA.P_mo_425671.part4d_polySubst⟩⟩
