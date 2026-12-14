import OMAStatements.S_mo_339013

-- Credit: @bigdegenenergy

open scoped TensorProduct InnerProductSpace
open CategoryTheory OMA.S_mo_339013

namespace OMA.R_mo_339013_R1

noncomputable section

/-- The top component can be recovered inside any energy-invariant subspace. -/
def H1 : Prop :=
  ∀ (X : HighestWeightModule) (W : Submodule ℂ X.V),
    (∀ x ∈ W, X.L 0 x ∈ W) →
    (∃ x ∈ W, ⟪X.topVector, x⟫_ℂ ≠ 0) → X.topVector ∈ W

/-- The cyclic Cartan summand, with its inherited unitary structure. -/
def H2 : Prop :=
  ∀ X Y : HighestWeightModule, ∃ Z : HighestWeightModule,
    ∃ i : Z.V →ₗ[ℂ] (X.V ⊗[ℂ] Y.V), IsCyclicTensor X Y Z i

/-- The normalized intertwining isomorphism is available at equal weights. -/
def H3 : Prop :=
  ∀ X Y : HighestWeightModule, X.c = Y.c → X.h = Y.h →
    ∃ e : X ≅ Y, e.hom.linear X.topVector = Y.topVector

section

private lemma descend_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (v : V) (w : List ℕ) :
    descendant L v w ∈ cyclic L v :=
  Submodule.subset_span ⟨w, rfl⟩

private lemma mem_generated (X : HighestWeightModule) (x : X.V) : x ∈ cyclic X.L X.topVector := by
  rw [X.generated]; trivial

private lemma inner_detect (X : HighestWeightModule) (x : X.V)
    (h : ∀ w, ⟪descendant X.L X.topVector w, x⟫_ℂ = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine Submodule.span_induction (p := fun y _ => ⟪y, x⟫_ℂ = 0) ?_ ?_ ?_ ?_ (mem_generated X x)
  · rintro _ ⟨w, rfl⟩; exact h w
  · simp
  · intro a b ha hb ea eb; simp [inner_add_left, ea, eb]
  · intro a b hb e; simp [inner_smul_left, e]

private lemma simple (h1 : H1) (X : HighestWeightModule) : Irreducible X := by
  intro W inv
  by_cases ht : X.topVector ∈ W
  · right
    apply top_unique
    rw [← X.generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    induction w with
    | nil => exact ht
    | cons n w ih => exact inv _ _ ih
  · left
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    have hz : ∀ y ∈ W, ⟪X.topVector, y⟫_ℂ = 0 := fun y hy =>
      not_ne_iff.mp (fun hne => ht (h1 X W (inv 0) ⟨y, hy, hne⟩))
    apply inner_detect X
    intro w
    induction w generalizing x with
    | nil => exact hz x hx
    | cons n w ih =>
      rw [descendant, X.adjoint]
      exact ih (inv _ _ hx)

private lemma singular (X : HighestWeightModule) (x : X.V)
    (hx : ∀ n : ℤ, 0 < n → X.L n x = 0) : ∃ a : ℂ, x = a • X.topVector := by
  let a := ⟪X.topVector, x⟫_ℂ / ⟪X.topVector, X.topVector⟫_ℂ
  have ht : ⟪X.topVector, X.topVector⟫_ℂ ≠ 0 := fun h => X.top_ne_zero (inner_self_eq_zero.mp h)
  refine ⟨a, sub_eq_zero.mp (inner_detect X _ ?_)⟩
  intro w
  cases w with
  | nil =>
    change ⟪X.topVector, x - a • X.topVector⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ ht, sub_self]
  | cons n w =>
    rw [descendant, X.adjoint, map_sub, map_smul, hx _ (by omega), X.positive_kills _ (by omega)]
    simp

private lemma top_image {X Y : HighestWeightModule} (f : X ⟶ Y) :
    ∃ a : ℂ, f.linear X.topVector = a • Y.topVector := by
  apply singular
  intro n hn
  rw [← f.modes, X.positive_kills n hn, map_zero]

private lemma map_desc {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (L : ℤ → Module.End ℂ V) (K : ℤ → Module.End ℂ U)
    (f : V →ₗ[ℂ] U) (hf : ∀ n x, f (L n x) = K n (f x)) (v : V) (w : List ℕ) :
    f (descendant L v w) = descendant K (f v) w := by
  induction w with
  | nil => rfl
  | cons n w ih => rw [descendant, descendant, hf, ih]

private lemma desc_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (a : ℂ) (v : V) (w : List ℕ) :
    descendant L (a • v) w = a • descendant L v w := by
  induction w with
  | nil => rfl
  | cons n w ih => rw [descendant, descendant, ih, map_smul]

private lemma hom_ext {X Y : HighestWeightModule} {f g : X ⟶ Y}
    (ht : f.linear X.topVector = g.linear X.topVector) : f = g := by
  change Intertwiner X Y at f g
  suffices e : f.linear = g.linear by cases f; cases g; cases e; rfl
  ext x
  refine Submodule.span_induction (p := fun y _ => f.linear y = g.linear y) ?_ ?_ ?_ ?_ (mem_generated X x)
  · rintro _ ⟨w,rfl⟩
    rw [map_desc X.L Y.L _ f.modes, map_desc X.L Y.L _ g.modes, ht]
  · simp
  · intro a b ha hb ea eb; simp [ea, eb]
  · intro a b hb e; simp [e]

private lemma id_apply (X : HighestWeightModule) (x : X.V) : (𝟙 X : Intertwiner X X).linear x = x := rfl
private lemma comp_apply {X Y Z : HighestWeightModule} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.V) :
    (f ≫ g).linear x = g.linear (f.linear x) := rfl

private lemma tensor_apply (X Y : HighestWeightModule) (n : ℤ) (x : X.V) (y : Y.V) :
    tensorModes X Y n (x ⊗ₜ[ℂ] y) = X.L n x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] Y.L n y := rfl

private lemma tensor_commutes {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y')
    (n : ℤ) (x : X.V ⊗[ℂ] Y.V) :
    TensorProduct.map f.linear g.linear (tensorModes X Y n x) =
      tensorModes X' Y' n (TensorProduct.map f.linear g.linear x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tensor_apply, f.modes, g.modes]
  | add x y hx hy => simp [hx, hy]

private lemma tensor_restrict {X X' Y Y' Z Z' : HighestWeightModule}
    {i : Z.V →ₗ[ℂ] (X.V ⊗[ℂ] Y.V)} {j : Z'.V →ₗ[ℂ] (X'.V ⊗[ℂ] Y'.V)}
    (hi : IsCyclicTensor X Y Z i) (hj : IsCyclicTensor X' Y' Z' j)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ F : Z ⟶ Z', ∀ z, j (F.linear z) = TensorProduct.map f.linear g.linear (i z) := by
  obtain ⟨a,ha⟩ := top_image f
  obtain ⟨b,hb⟩ := top_image g
  let m := TensorProduct.map f.linear g.linear
  have ht : m (i Z.topVector) = (a*b) • j Z'.topVector := by
    simp [m, hi.2.1, hj.2.1, ha, hb, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  have hc : ∀ z, m (i z) ∈ LinearMap.range j := by
    intro z
    refine Submodule.span_induction (p := fun y _ => m (i y) ∈ LinearMap.range j) ?_ ?_ ?_ ?_
      (mem_generated Z z)
    · rintro _ ⟨w,rfl⟩
      rw [map_desc Z.L (tensorModes X Y) i hi.2.2.1,
        map_desc (tensorModes X Y) (tensorModes X' Y') m (tensor_commutes f g), ht, desc_smul]
      rw [hj.2.2.2.1, hj.2.1]
      exact Submodule.smul_mem _ _ (descend_mem _ _ _)
    · simp
    · intro x y hx hy ex ey; simpa only [map_add] using Submodule.add_mem (LinearMap.range j) ex ey
    · intro r x hx ex; simpa only [map_smul] using Submodule.smul_mem (LinearMap.range j) r ex
  let l := (LinearEquiv.ofInjective j hj.1).symm.toLinearMap.comp ((m.comp i).codRestrict _ hc)
  have hl (z : Z.V) : j (l z) = m (i z) := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective j hj.1).apply_symm_apply ⟨m (i z), hc z⟩)
  refine ⟨⟨l, ?_, ?_⟩, hl⟩
  · intro n z
    apply hj.1
    rw [hl, hi.2.2.1, tensor_commutes f g, hj.2.2.1, hl]
  · intro z
    have cm (q : X.V ⊗[ℂ] Y.V) :
        m (((X.c + Y.c : ℝ) : ℂ) • q) = ((X'.c + Y'.c : ℝ) : ℂ) • m q := by
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp only [Complex.ofReal_add, add_smul, map_add]
        congr 1
        · rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, f.center,
            ← TensorProduct.smul_tmul', TensorProduct.map_tmul]
        · rw [← TensorProduct.tmul_smul, TensorProduct.map_tmul, g.center,
            TensorProduct.tmul_smul, TensorProduct.map_tmul]
      | add x y hx hy => simpa only [smul_add, map_add] using congrArg₂ (· + ·) hx hy
    apply hj.1
    rw [hl, map_smul i, map_smul j, hl, hi.2.2.2.2.1, hj.2.2.2.2.1]
    exact cm _

private lemma trivial_object : ∃ U : HighestWeightModule, U.c = 0 ∧ U.h = 0 ∧ ∀ n, U.L n = 0 := by
  let U : HighestWeightModule :=
    { V := ℂ
      L := fun _ => 0
      c := 0
      relations := by intros; simp
      adjoint := by intros; simp
      h := 0
      topVector := 1
      top_ne_zero := one_ne_zero
      positive_kills := by intros; rfl
      energy_top := by simp
      generated := by
        apply top_unique
        intro x _
        have hx := Submodule.smul_mem (cyclic (fun _ => 0) (1 : ℂ)) x (descend_mem _ _ [])
        simpa [descendant] using hx }
  exact ⟨U, rfl, rfl, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_339013.main := by
  intro h1 h2 h3
  refine ⟨simple h1, ?_⟩
  classical
  choose T i hi using h2
  obtain ⟨U, hUc, hUh, hUL⟩ := trivial_object
  have hh (X Y : HighestWeightModule) := (hi X Y).2.2.2.2.2
  have hc (X Y : HighestWeightModule) := (hi X Y).2.2.2.2.1
  have mkT {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :=
    tensor_restrict (hi X Y) (hi X' Y') f g
  let F {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') := (mkT f g).choose
  have F_eq {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') (z : (T X Y).V) :
      i X' Y' ((F f g).linear z) = TensorProduct.map f.linear g.linear (i X Y z) :=
    (mkT f g).choose_spec z
  have F_top {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') {a b : ℂ}
      (hf : f.linear X.topVector = a • X'.topVector)
      (hg : g.linear Y.topVector = b • Y'.topVector) :
      (F f g).linear (T X Y).topVector = (a*b) • (T X' Y').topVector := by
    apply (hi X' Y').1
    rw [F_eq, map_smul, (hi X Y).2.1, (hi X' Y').2.1, TensorProduct.map_tmul, hf, hg]
    simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  have Aex (X Y Z) : ∃ e : T (T X Y) Z ≅ T X (T Y Z),
      e.hom.linear (T (T X Y) Z).topVector = (T X (T Y Z)).topVector :=
    h3 _ _ (by simp only [hc, add_assoc]) (by simp only [hh, add_assoc])
  have Lex (X) : ∃ e : T U X ≅ X, e.hom.linear (T U X).topVector = X.topVector :=
    h3 _ _ (by simp [hc, hUc]) (by simp [hh, hUh])
  have Rex (X) : ∃ e : T X U ≅ X, e.hom.linear (T X U).topVector = X.topVector :=
    h3 _ _ (by simp [hc, hUc]) (by simp [hh, hUh])
  choose A hA using Aex
  choose L hL using Lex
  choose R hR using Rex
  have I (X : HighestWeightModule) : (𝟙 X : Intertwiner X X).linear X.topVector = (1 : ℂ) • X.topVector := by simp [id_apply]
  have Ft {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y')
      (hf : f.linear X.topVector = X'.topVector) (hg : g.linear Y.topVector = Y'.topVector) :
      (F f g).linear (T X Y).topVector = (T X' Y').topVector := by
    simpa using F_top f g (a := 1) (b := 1) (by simpa) (by simpa)
  letI S : MonoidalCategoryStruct HighestWeightModule :=
    { tensorObj := T
      tensorHom := F
      whiskerLeft := fun X {_ _} f => F (𝟙 X) f
      whiskerRight := fun {_ _} f Y => F f (𝟙 Y)
      tensorUnit := U
      associator := A
      leftUnitor := L
      rightUnitor := R }
  let M : MonoidalCategory HighestWeightModule := MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      intro X Y
      apply hom_ext
      change (F (𝟙 X) (𝟙 Y)).linear (T X Y).topVector = (T X Y).topVector
      exact Ft (𝟙 X) (𝟙 Y) rfl rfl)
    (tensorHom_comp_tensorHom := by
      intro X Y Z W V U' f g f' g'
      apply hom_ext
      obtain ⟨a,ha⟩ := top_image f
      obtain ⟨b,hb⟩ := top_image g
      obtain ⟨c,hc'⟩ := top_image f'
      obtain ⟨d,hd⟩ := top_image g'
      have e₁ : (f ≫ f').linear X.topVector = (a*c) • Z.topVector := by
        rw [comp_apply, ha, map_smul, hc', smul_smul]
      have e₂ : (g ≫ g').linear W.topVector = (b*d) • U'.topVector := by
        rw [comp_apply, hb, map_smul, hd, smul_smul]
      change ((F f g) ≫ (F f' g')).linear (T X W).topVector =
        (F (f ≫ f') (g ≫ g')).linear (T X W).topVector
      rw [comp_apply, F_top f g ha hb, map_smul, F_top f' g' hc' hd, F_top _ _ e₁ e₂, smul_smul]
      ring_nf)
    (associator_naturality := by
      intro X Y Z X' Y' Z' f g k
      apply hom_ext
      obtain ⟨a,ha⟩ := top_image f
      obtain ⟨b,hb⟩ := top_image g
      obtain ⟨c,hk⟩ := top_image k
      change (F (F f g) k ≫ (A X' Y' Z').hom).linear (T (T X Y) Z).topVector =
        ((A X Y Z).hom ≫ F f (F g k)).linear (T (T X Y) Z).topVector
      rw [comp_apply, comp_apply, F_top _ _ (F_top _ _ ha hb) hk, map_smul, hA, hA,
        F_top _ _ ha (F_top _ _ hb hk), mul_assoc])
    (leftUnitor_naturality := by
      intro X Y f
      apply hom_ext
      obtain ⟨a,ha⟩ := top_image f
      change (F (𝟙 U) f ≫ (L Y).hom).linear (T U X).topVector = ((L X).hom ≫ f).linear (T U X).topVector
      rw [comp_apply, comp_apply, F_top _ _ (I U) ha, map_smul, hL, hL, ha, one_mul])
    (rightUnitor_naturality := by
      intro X Y f
      apply hom_ext
      obtain ⟨a,ha⟩ := top_image f
      change (F f (𝟙 U) ≫ (R Y).hom).linear (T X U).topVector = ((R X).hom ≫ f).linear (T X U).topVector
      rw [comp_apply, comp_apply, F_top _ _ ha (I U), map_smul, hR, hR, ha, mul_one])
    (pentagon := by
      intro W X Y Z
      apply hom_ext
      change (F (A W X Y).hom (𝟙 Z) ≫ (A W (T X Y) Z).hom ≫ F (𝟙 W) (A X Y Z).hom).linear
        (T (T (T W X) Y) Z).topVector =
        ((A (T W X) Y Z).hom ≫ (A W X (T Y Z)).hom).linear (T (T (T W X) Y) Z).topVector
      rw [comp_apply, comp_apply, comp_apply, Ft _ _ (hA W X Y) rfl, hA,
        Ft _ _ rfl (hA X Y Z), hA, hA])
    (triangle := by
      intro X Y
      apply hom_ext
      change ((A X U Y).hom ≫ F (𝟙 X) (L Y).hom).linear (T (T X U) Y).topVector =
        (F (R X).hom (𝟙 Y)).linear (T (T X U) Y).topVector
      rw [comp_apply, hA, Ft _ _ rfl (hL Y), Ft _ _ (hR X) rfl])
  exact ⟨M, i, hi, fun f g z => F_eq f g z, hUc, hUh, hUL⟩

end
end
end OMA.R_mo_339013_R1
