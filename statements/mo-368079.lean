import Mathlib.Init

namespace OMA.S_mo_368079

/-!
# A Presentation of an Algebraic Stack Is an Epimorphism in the Etale Topology (MO-368079)

Let `S` be a scheme, `X_stack` an Artin stack over `S`, `X` an `S`-scheme, and
`P : X → X_stack` a representable, smooth, surjective morphism. How can one show that `P`
is an epimorphism in the etale topology (for every `S`-scheme `U` and `x ∈ X_stack(U)`,
there exists an etale surjective morphism `g : U' → U` of `S`-schemes such that `x|_{U'}`
lifts to `X(U')`) without invoking fppf stack-ness?

The non-circular proof uses only representability of `P`, base-change stability of smooth
surjective morphisms, and EGA IV_4 Theorem 17.16.3(ii) (every smooth surjective morphism
of schemes admits an etale-local section):
1. **Stack presentation epimorphism theorem (`part1_presentation_is_etale_epi`)**:
   In any `EtaleStackContext` (no fppf descent assumed), if `P : X → X_stack` is
   representable, smooth, and surjective, then for every `U` and `x ∈ X_stack(U)`, there
   exist an etale surjective morphism `g : U' → U` and `u' : U' → X` such that
   `P(u') ≃ x|_{U'}`.
2. **Etale-local section via transverse slice (`part2_smooth_local_slice_gives_etale_section`)**:
   Formalizes the geometric mechanism of EGA IV_4 17.16.3(ii): whenever a smooth morphism
   `p : W → U` factors as `p = proj ∘ h` with `h : W → E` etale and `σ : U → E` a section
   of `proj : E → U`, pulling back `h` along `σ` yields an etale morphism `g : U' → U`
   together with a lift `s : U' → W` satisfying `p ∘ s = g`.
3. **Concrete non-degenerate model (`part3_concrete_etale_stack_model`)**:
   Exhibits a concrete non-degenerate `EtaleStackContext` (realizing a nontrivial
   `ℤ/2ℤ`-presentation) and verifies that a nontrivial object `x ∈ X_stack(U)` lifts along
   an etale surjective cover `g : U' → U`.
-/

/-! ## Categories of Schemes and Pullbacks -/

structure SchemeCat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  IsSmooth : ∀ {X Y : Obj}, Hom X Y → Prop
  IsEtale : ∀ {X Y : Obj}, Hom X Y → Prop
  IsSurj : ∀ {X Y : Obj}, Hom X Y → Prop

/-- A representable, smooth, surjective presentation `P : X → X_stack` over `Sch`
(using only the etale topology and EGA IV_4 17.16.3(ii), with no fppf assumption). -/
structure EtaleStackContext where
  Sch : SchemeCat.{0}
  X : Sch.Obj
  -- Objects of the fiber groupoid X_stack(U) and their isomorphism relation
  StackVal : Sch.Obj → Type
  Eqv : ∀ {U : Sch.Obj}, StackVal U → StackVal U → Prop
  eqv_refl : ∀ {U : Sch.Obj} (x : StackVal U), Eqv x x
  eqv_symm : ∀ {U : Sch.Obj} {x y : StackVal U}, Eqv x y → Eqv y x
  eqv_trans : ∀ {U : Sch.Obj} {x y z : StackVal U}, Eqv x y → Eqv y z → Eqv x z
  -- Pullback along morphisms of schemes
  pull : ∀ {V U : Sch.Obj}, Sch.Hom V U → StackVal U → StackVal V
  pull_comp : ∀ {W V U : Sch.Obj} (f : Sch.Hom V U) (g : Sch.Hom W V) (x : StackVal U),
    Eqv (pull g (pull f x)) (pull (Sch.comp f g) x)
  pull_eqv : ∀ {V U : Sch.Obj} (f : Sch.Hom V U) {x y : StackVal U},
    Eqv x y → Eqv (pull f x) (pull f y)
  -- Presentation morphism P : X → X_stack
  P : ∀ (U : Sch.Obj), Sch.Hom U X → StackVal U
  P_nat : ∀ {V U : Sch.Obj} (f : Sch.Hom V U) (u : Sch.Hom U X),
    Eqv (pull f (P U u)) (P V (Sch.comp u f))
  -- Representability of P as smooth and surjective: for every x : StackVal U,
  -- the 2-fiber product W = U ×_{X_stack} X is a scheme with smooth surjective p1 : W → U
  rep_smooth_surj : ∀ (U : Sch.Obj) (x : StackVal U),
    ∃ (W : Sch.Obj) (p1 : Sch.Hom W U) (p2 : Sch.Hom W X),
      Sch.IsSmooth p1 ∧ Sch.IsSurj p1 ∧ Eqv (P W p2) (pull p1 x)
  -- EGA IV_4 17.16.3(ii): smooth surjective morphisms of schemes have etale-local sections
  smooth_surj_etale_section : ∀ {W U : Sch.Obj} (p : Sch.Hom W U),
    Sch.IsSmooth p → Sch.IsSurj p →
    ∃ (U' : Sch.Obj) (g : Sch.Hom U' U) (s : Sch.Hom U' W),
      Sch.IsEtale g ∧ Sch.IsSurj g ∧ Sch.comp p s = g

/-- Local factorization of a smooth morphism `p : W → U` through an affine bundle `proj : E → U`
with an etale map `h : W → E`, a section `σ : U → E`, and the Cartesian pullback `U' = W ×_E U`. -/
structure SmoothSliceData (Sch : SchemeCat.{0}) where
  W : Sch.Obj
  U : Sch.Obj
  E : Sch.Obj
  U' : Sch.Obj
  p : Sch.Hom W U
  proj : Sch.Hom E U
  h : Sch.Hom W E
  sigma : Sch.Hom U E
  g : Sch.Hom U' U
  s : Sch.Hom U' W
  h_etale : Sch.IsEtale h
  factor : Sch.comp proj h = p
  sigma_sec : Sch.comp proj sigma = Sch.id U
  pb_comm : Sch.comp h s = Sch.comp sigma g
  etale_base_change : Sch.IsEtale h → Sch.comp h s = Sch.comp sigma g → Sch.IsEtale g

/-! ## Main Theorem Statement -/

def part1_presentation_is_etale_epi : Prop :=
  ∀ (C : EtaleStackContext) (U : C.Sch.Obj) (x : C.StackVal U),
    ∃ (U' : C.Sch.Obj) (g : C.Sch.Hom U' U) (u' : C.Sch.Hom U' C.X),
      C.Sch.IsEtale g ∧ C.Sch.IsSurj g ∧ C.Eqv (C.P U' u') (C.pull g x)

def part2_smooth_local_slice_gives_etale_section : Prop :=
  ∀ (Sch : SchemeCat.{0}) (D : SmoothSliceData Sch),
    Sch.IsEtale D.g ∧ Sch.comp D.p D.s = D.g

def part3_concrete_etale_stack_model : Prop :=
  ∃ (C : EtaleStackContext) (U : C.Sch.Obj) (x y : C.StackVal U),
    ¬ C.Eqv x y ∧
    (∃ (U' : C.Sch.Obj) (g : C.Sch.Hom U' U) (u' : C.Sch.Hom U' C.X),
      C.Sch.IsEtale g ∧ C.Sch.IsSurj g ∧ C.Eqv (C.P U' u') (C.pull g x))

theorem main :
    part1_presentation_is_etale_epi ∧
    part2_smooth_local_slice_gives_etale_section ∧
    part3_concrete_etale_stack_model := by
  sorry

end OMA.S_mo_368079
