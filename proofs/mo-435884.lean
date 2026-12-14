import OMAStatements.S_mo_435884

namespace OMA.P_mo_435884

open OMA.S_mo_435884

universe u

/-! ### Section 1: General Categorical Lemmas -/

section CatHelpers

variable (C : Cat.{u})

private lemma coequalizer_isEpi {X Y Q W : C.Obj} {u v : C.Hom X Y} {q : C.Hom Y Q}
    (hq : IsCoequalizer C u v q) {t₁ t₂ : C.Hom Q W} (h : C.comp q t₁ = C.comp q t₂) :
    t₁ = t₂ := by
  have heq : C.comp u (C.comp q t₁) = C.comp v (C.comp q t₁) := by
    rw [← C.comp_assoc, ← C.comp_assoc, hq.1]
  exact (hq.2 (C.comp q t₁) heq).2 t₁ t₂ rfl h.symm

private lemma kernel_iso {Z K₁ K₂ X Y : C.Obj} {f : C.Hom X Y}
    {k₁ : C.Hom K₁ X} {k₂ : C.Hom K₂ X}
    (hk₁ : IsKernel C Z f k₁) (hk₂ : IsKernel C Z f k₂) :
    ∃ u : C.Hom K₁ K₂, IsIso C u ∧ C.comp u k₂ = k₁ := by
  obtain ⟨u, hu⟩ := (hk₂.2 k₁ hk₁.1).1
  obtain ⟨v, hv⟩ := (hk₁.2 k₂ hk₂.1).1
  have huv : C.comp u v = C.id K₁ := by
    apply (hk₁.2 k₁ hk₁.1).2 (C.comp u v) (C.id K₁)
    · rw [C.comp_assoc, hv, hu]
    · exact C.id_comp k₁
  have hvu : C.comp v u = C.id K₂ := by
    apply (hk₂.2 k₂ hk₂.1).2 (C.comp v u) (C.id K₂)
    · rw [C.comp_assoc, hu, hv]
    · exact C.id_comp k₂
  exact ⟨u, ⟨v, huv, hvu⟩, hu⟩

private lemma pullback_iso {X Y W P₁ P₂ : C.Obj}
    {f : C.Hom X W} {g : C.Hom Y W}
    {p₁ : C.Hom P₁ X} {p₂ : C.Hom P₁ Y}
    {q₁ : C.Hom P₂ X} {q₂ : C.Hom P₂ Y}
    (hp : IsPullback C f g p₁ p₂) (hq : IsPullback C f g q₁ q₂) :
    ∃ u : C.Hom P₁ P₂, IsIso C u ∧ C.comp u q₁ = p₁ ∧ C.comp u q₂ = p₂ := by
  obtain ⟨u, hu1, hu2⟩ := (hq.2 p₁ p₂ hp.1).1
  obtain ⟨v, hv1, hv2⟩ := (hp.2 q₁ q₂ hq.1).1
  have huv : C.comp u v = C.id P₁ := by
    apply (hp.2 p₁ p₂ hp.1).2 (C.comp u v) (C.id P₁)
    · rw [C.comp_assoc, hv1, hu1]
    · rw [C.comp_assoc, hv2, hu2]
    · exact C.id_comp p₁
    · exact C.id_comp p₂
  have hvu : C.comp v u = C.id P₂ := by
    apply (hq.2 q₁ q₂ hq.1).2 (C.comp v u) (C.id P₂)
    · rw [C.comp_assoc, hu1, hv1]
    · rw [C.comp_assoc, hu2, hv2]
    · exact C.id_comp q₁
    · exact C.id_comp q₂
  exact ⟨u, ⟨v, huv, hvu⟩, hu1, hu2⟩

private lemma regularEpi_of_iso_comp {X Y Z : C.Obj} {u : C.Hom X Y} {e : C.Hom Y Z}
    (hu : IsIso C u) (he : IsRegularEpi C e) : IsRegularEpi C (C.comp u e) := by
  rcases hu with ⟨uinv, huv, hvu⟩
  rcases he with ⟨P, p₁, p₂, hpb, hcoeq⟩
  refine ⟨P, C.comp p₁ uinv, C.comp p₂ uinv, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc uinv, hvu, C.id_comp,
        C.comp_assoc, ← C.comp_assoc uinv, hvu, C.id_comp, hpb.1]
    · intro T a b hab
      have hab' : C.comp (C.comp a u) e = C.comp (C.comp b u) e := by
        rw [C.comp_assoc, C.comp_assoc, hab]
      obtain ⟨⟨w, hw1, hw2⟩, hwuniq⟩ := hpb.2 (C.comp a u) (C.comp b u) hab'
      refine ⟨⟨w, ?_, ?_⟩, ?_⟩
      · rw [← C.comp_assoc, hw1, C.comp_assoc, huv, C.comp_id]
      · rw [← C.comp_assoc, hw2, C.comp_assoc, huv, C.comp_id]
      · intro w₁ w₂ h1a h1b h2a h2b
        apply hwuniq w₁ w₂
        · rw [← h1a, C.comp_assoc, C.comp_assoc, hvu, C.comp_id]
        · rw [← h1b, C.comp_assoc, C.comp_assoc, hvu, C.comp_id]
        · rw [← h2a, C.comp_assoc, C.comp_assoc, hvu, C.comp_id]
        · rw [← h2b, C.comp_assoc, C.comp_assoc, hvu, C.comp_id]
  · refine ⟨?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc uinv, hvu, C.id_comp,
        C.comp_assoc, ← C.comp_assoc uinv, hvu, C.id_comp, hcoeq.1]
    · intro W h hh
      have hh' : C.comp p₁ (C.comp uinv h) = C.comp p₂ (C.comp uinv h) := by
        rw [← C.comp_assoc, ← C.comp_assoc, hh]
      obtain ⟨⟨t, ht⟩, htuniq⟩ := hcoeq.2 (C.comp uinv h) hh'
      refine ⟨⟨t, ?_⟩, ?_⟩
      · rw [C.comp_assoc, ht, ← C.comp_assoc, huv, C.id_comp]
      · intro t₁ t₂ h1 h2
        apply htuniq t₁ t₂
        · rw [← h1, ← C.comp_assoc, ← C.comp_assoc, hvu, C.id_comp]
        · rw [← h2, ← C.comp_assoc, ← C.comp_assoc, hvu, C.id_comp]

private lemma regularEpi_factor_iso {X I Y : C.Obj}
    {e : C.Hom X Y} {e' : C.Hom X I} {m : C.Hom I Y}
    (he : IsRegularEpi C e) (hm : IsMono C m) (hfac : C.comp e' m = e) :
    IsIso C m := by
  rcases he with ⟨P, p₁, p₂, hpb, hcoeq⟩
  have hp : C.comp p₁ e' = C.comp p₂ e' := by
    apply hm
    rw [C.comp_assoc, C.comp_assoc, hfac, hpb.1]
  obtain ⟨t, ht⟩ := (hcoeq.2 e' hp).1
  have htm : C.comp t m = C.id Y := by
    apply coequalizer_isEpi C hcoeq
    rw [← C.comp_assoc, ht, hfac, C.comp_id]
  have hmt : C.comp m t = C.id I := by
    apply hm
    rw [C.comp_assoc, htm, C.comp_id, C.id_comp]
  exact ⟨t, hmt, htm⟩

private lemma isZeroMorph_iff_of_isZero {Z₁ Z₂ A B : C.Obj}
    (hZ₁ : IsZero C Z₁) (hZ₂ : IsZero C Z₂) (h : C.Hom A B) :
    IsZeroMorph C Z₁ h ↔ IsZeroMorph C Z₂ h := by
  constructor
  · rintro ⟨a, b, rfl⟩
    obtain ⟨⟨z1⟩, _⟩ := hZ₂.2 Z₁
    obtain ⟨⟨z2⟩, _⟩ := hZ₂.1 Z₁
    have hz : C.comp z1 z2 = C.id Z₁ := (hZ₁.1 Z₁).2 _ _
    refine ⟨C.comp a z1, C.comp z2 b, ?_⟩
    rw [C.comp_assoc, ← C.comp_assoc z1, hz, C.id_comp]
  · rintro ⟨a, b, rfl⟩
    obtain ⟨⟨z1⟩, _⟩ := hZ₁.2 Z₂
    obtain ⟨⟨z2⟩, _⟩ := hZ₁.1 Z₂
    have hz : C.comp z1 z2 = C.id Z₂ := (hZ₂.1 Z₂).2 _ _
    refine ⟨C.comp a z1, C.comp z2 b, ?_⟩
    rw [C.comp_assoc, ← C.comp_assoc z1, hz, C.id_comp]

end CatHelpers

/-! ### Section 2: Algebraic Helpers & Quotients -/

section AlgHelpers

private def mkMonoidHom {G H : Type u} [Group G] [Group H]
    (toFun : G → H) (map_one' : toFun 1 = 1)
    (map_mul' : ∀ x y, toFun (x * y) = toFun x * toFun y) : G →* H :=
  { toFun := toFun, map_one' := map_one', map_mul' := map_mul' }

private def mkAddMonoidHom {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (toFun : M → N) (map_zero' : toFun 0 = 0)
    (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y) : M →+ N :=
  { toFun := toFun, map_zero' := map_zero', map_add' := map_add' }

private lemma act_zero (X : GrpModObj.{u}) (g : X.G) : X.act g 0 = 0 := by
  have h : X.act g 0 + X.act g 0 = X.act g 0 + 0 := by
    rw [← X.act_add, add_zero, add_zero]
  exact add_left_cancel h

private lemma act_neg (X : GrpModObj.{u}) (g : X.G) (m : X.M) :
    X.act g (-m) = -X.act g m := by
  apply eq_neg_of_add_eq_zero_left
  rw [← X.act_add, neg_add_cancel, act_zero]

private lemma act_sub (X : GrpModObj.{u}) (g : X.G) (m n : X.M) :
    X.act g (m - n) = X.act g m - X.act g n := by
  rw [sub_eq_add_neg, X.act_add, act_neg, ← sub_eq_add_neg]

private lemma grpModHom_ext {X Y : GrpModObj.{u}} {α β : GrpModHom X Y}
    (hφ : ∀ g, α.φ g = β.φ g) (hf : ∀ m, α.f m = β.f m) : α = β := by
  cases α; cases β
  congr 1
  · exact MonoidHom.ext hφ
  · exact AddMonoidHom.ext hf

private lemma grpModStarHom_ext {X Y : GrpModObj.{u}} {α β : GrpModStarHom X Y}
    (hφ : ∀ g, α.φ g = β.φ g) (hf : ∀ n, α.f n = β.f n) : α = β := by
  cases α; cases β
  congr 1
  · exact MonoidHom.ext hφ
  · exact AddMonoidHom.ext hf

private abbrev punitGroup : Group PUnit.{u + 1} where
  mul _ _ := PUnit.unit
  one := PUnit.unit
  inv _ := PUnit.unit
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel _ := rfl

private abbrev punitAddCommGroup : AddCommGroup PUnit.{u + 1} where
  add _ _ := PUnit.unit
  zero := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul _ _ := PUnit.unit
  zsmul _ _ := PUnit.unit
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

private def zeroObj : GrpModObj.{u} where
  G := PUnit
  grp := punitGroup
  M := PUnit
  mod := punitAddCommGroup
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

private abbrev prodGroup (G H : Type u) [Group G] [Group H] : Group (G × H) where
  mul p q := (p.1 * q.1, p.2 * q.2)
  one := (1, 1)
  inv p := (p.1⁻¹, p.2⁻¹)
  mul_assoc _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := Prod.ext (one_mul _) (one_mul _)
  mul_one _ := Prod.ext (mul_one _) (mul_one _)
  inv_mul_cancel _ := Prod.ext (inv_mul_cancel _) (inv_mul_cancel _)

private abbrev prodAddCommGroup (M N : Type u) [AddCommGroup M] [AddCommGroup N] :
    AddCommGroup (M × N) where
  add p q := (p.1 + q.1, p.2 + q.2)
  zero := (0, 0)
  neg p := (-p.1, -p.2)
  sub p q := (p.1 - q.1, p.2 - q.2)
  sub_eq_add_neg _ _ := Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)
  add_zero _ := Prod.ext (add_zero _) (add_zero _)
  nsmul n p := (n • p.1, n • p.2)
  nsmul_zero _ := Prod.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Prod.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z p := (z • p.1, z • p.2)
  zsmul_zero' _ := Prod.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Prod.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Prod.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)

private def prodObj (X Y : GrpModObj.{u}) : GrpModObj.{u} where
  G := X.G × Y.G
  grp := prodGroup X.G Y.G
  M := X.M × Y.M
  mod := prodAddCommGroup X.M Y.M
  act p q := (X.act p.1 q.1, Y.act p.2 q.2)
  act_one q := Prod.ext (X.act_one q.1) (Y.act_one q.2)
  act_mul p₁ p₂ q := Prod.ext (X.act_mul p₁.1 p₂.1 q.1) (Y.act_mul p₁.2 p₂.2 q.2)
  act_add p q₁ q₂ := Prod.ext (X.act_add p.1 q₁.1 q₂.1) (Y.act_add p.2 q₁.2 q₂.2)

private abbrev subGroupInst {G : Type u} [Group G] (P : G → Prop)
    (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) :
    Group { g : G // P g } where
  mul a b := ⟨a.1 * b.1, hmul _ _ a.2 b.2⟩
  one := ⟨1, h1⟩
  inv a := ⟨a.1⁻¹, hinv _ a.2⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

private abbrev subAddCommGroupInst {M : Type u} [AddCommGroup M] (P : M → Prop)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hneg : ∀ a, P a → P (-a)) :
    AddCommGroup { m : M // P m } :=
  letI : Zero { m : M // P m } := ⟨⟨0, h0⟩⟩
  letI : Add { m : M // P m } := ⟨fun a b => ⟨a.1 + b.1, hadd _ _ a.2 b.2⟩⟩
  letI : Neg { m : M // P m } := ⟨fun a => ⟨-a.1, hneg _ a.2⟩⟩
  { add := (· + ·)
    zero := 0
    neg := (- ·)
    add_assoc := fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1)
    zero_add := fun a => Subtype.ext (zero_add a.1)
    add_zero := fun a => Subtype.ext (add_zero a.1)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => Subtype.ext (neg_add_cancel a.1)
    add_comm := fun a b => Subtype.ext (add_comm a.1 b.1) }

private lemma neg_add_eq {A : Type u} [AddCommGroup A] (a b : A) : -(a + b) = -a + -b := by
  rw [neg_add_rev, add_comm]

private lemma my_neg_zero {M : Type u} [AddCommGroup M] : -(0 : M) = 0 := by
  rw [← zero_add (-(0 : M)), add_neg_cancel]

private lemma my_sub_zero {M : Type u} [AddCommGroup M] (x : M) : x - 0 = x := by
  rw [sub_eq_add_neg, my_neg_zero, add_zero]

private lemma my_eq_of_sub_eq_zero {M : Type u} [AddCommGroup M] {x y : M} (h : x - y = 0) : x = y := by
  calc x = (x - y) + y := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

private lemma my_add_sub_cancel {M : Type u} [AddCommGroup M] (a b : M) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]

private lemma my_inv_one {G : Type u} [Group G] : (1 : G)⁻¹ = 1 := by
  rw [← one_mul (1 : G)⁻¹, mul_inv_cancel]

private lemma my_sub_add_cancel {M : Type u} [AddCommGroup M] (a b : M) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private lemma my_neg_sub {A : Type u} [AddCommGroup A] (a b : A) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_eq, neg_neg, add_comm, ← sub_eq_add_neg]

private lemma my_sub_add_sub_cancel {A : Type u} [AddCommGroup A] (a b c : A) :
    (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b),
    neg_add_cancel, zero_add]

/-- Subgroup predicate for forming an abelian group quotient `A / S`. -/
private structure AddSubPred (A : Type u) [AddCommGroup A] where
  pred : A → Prop
  zero_mem : pred 0
  add_mem : ∀ {a b}, pred a → pred b → pred (a + b)
  neg_mem : ∀ {a}, pred a → pred (-a)

private abbrev AddSubPred.setoid {A : Type u} [AddCommGroup A] (S : AddSubPred A) : Setoid A where
  r a b := S.pred (a - b)
  iseqv :=
    { refl := fun a => by rw [sub_self]; exact S.zero_mem
      symm := fun {a b} h => by
        have h' : b - a = -(a - b) := (my_neg_sub a b).symm
        rw [h']; exact S.neg_mem h
      trans := fun {a b c} h1 h2 => by
        have h' : a - c = (a - b) + (b - c) := (my_sub_add_sub_cancel a b c).symm
        rw [h']; exact S.add_mem h1 h2 }

private def AddQuot {A : Type u} [AddCommGroup A] (S : AddSubPred A) : Type u :=
  Quotient S.setoid

private def AddQuot.mk {A : Type u} [AddCommGroup A] (S : AddSubPred A) (a : A) : AddQuot S :=
  Quotient.mk S.setoid a

private lemma AddQuot.eq_iff {A : Type u} [AddCommGroup A] {S : AddSubPred A} {a b : A} :
    AddQuot.mk S a = AddQuot.mk S b ↔ S.pred (a - b) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private abbrev AddQuot.addCommGroup {A : Type u} [AddCommGroup A] (S : AddSubPred A) :
    AddCommGroup (AddQuot S) :=
  letI : Zero (AddQuot S) := ⟨AddQuot.mk S 0⟩
  letI : Add (AddQuot S) := ⟨Quotient.lift₂ (fun a b => AddQuot.mk S (a + b)) (fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    show S.pred ((a₁ + b₁) - (a₂ + b₂))
    have h : (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by
      rw [sub_eq_add_neg, neg_add_eq, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc b₁, add_comm b₁ (-a₂), add_assoc (-a₂), ← add_assoc]
    rw [h]; exact S.add_mem ha hb)⟩
  letI : Neg (AddQuot S) := ⟨Quotient.lift (fun a => AddQuot.mk S (-a)) (fun a₁ a₂ ha => by
    apply Quotient.sound
    show S.pred (-a₁ - -a₂)
    have h : -a₁ - -a₂ = -(a₁ - a₂) := by
      rw [my_neg_sub, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [h]; exact S.neg_mem ha)⟩
  { add := (· + ·)
    zero := 0
    neg := (- ·)
    add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c =>
      congrArg (AddQuot.mk S) (add_assoc a b c))
    zero_add := fun x => Quotient.inductionOn x (fun a =>
      congrArg (AddQuot.mk S) (zero_add a))
    add_zero := fun x => Quotient.inductionOn x (fun a =>
      congrArg (AddQuot.mk S) (add_zero a))
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun x => Quotient.inductionOn x (fun a =>
      congrArg (AddQuot.mk S) (neg_add_cancel a))
    add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b =>
      congrArg (AddQuot.mk S) (add_comm a b)) }

private def AddQuot.mkHom {A : Type u} [AddCommGroup A] (S : AddSubPred A) :
    letI := AddQuot.addCommGroup S
    A →+ AddQuot S :=
  letI := AddQuot.addCommGroup S
  { toFun := AddQuot.mk S
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

private def AddQuot.liftHom {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (S : AddSubPred A) (f : A →+ B) (hf : ∀ a, S.pred a → f a = 0) :
    letI := AddQuot.addCommGroup S
    AddQuot S →+ B :=
  letI := AddQuot.addCommGroup S
  { toFun := Quotient.lift f (fun a b h => by
      have hsub : f (a - b) = 0 := hf _ h
      rw [map_sub] at hsub
      exact my_eq_of_sub_eq_zero hsub)
    map_zero' := f.map_zero
    map_add' := fun x y => Quotient.inductionOn₂ x y (fun a b => f.map_add a b) }

private noncomputable def invMonoidHom {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ) :
    H →* G :=
  let g : H → G := fun y => Classical.choose (hsurj y)
  have hg : ∀ y, φ (g y) = y := fun y => Classical.choose_spec (hsurj y)
  { toFun := g
    map_one' := hinj (by rw [hg, map_one])
    map_mul' := fun y₁ y₂ => hinj (by rw [hg, map_mul, hg, hg]) }

private noncomputable def invAddMonoidHom {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hinj : Function.Injective f) (hsurj : Function.Surjective f) :
    N →+ M :=
  let g : N → M := fun y => Classical.choose (hsurj y)
  have hg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  { toFun := g
    map_zero' := hinj (by rw [hg, map_zero])
    map_add' := fun y₁ y₂ => hinj (by rw [hg, map_add, hg, hg]) }

end AlgHelpers

/-! ### Section 3: Homological Structure of `GrpMod` -/

section GrpModHomological

private lemma grpMod_isZero : IsZero grpModCat.{u} zeroObj := by
  refine ⟨fun (X : GrpModObj.{u}) => ?_, fun (X : GrpModObj.{u}) => ?_⟩
  · let z : GrpModHom zeroObj X :=
      { φ := mkMonoidHom (fun _ => 1) (rfl) (fun _ _ => (mul_one 1).symm)
        f := mkAddMonoidHom (fun _ => 0) (rfl) (fun _ _ => (add_zero 0).symm)
        map_act := fun _ _ => (act_zero X 1).symm }
    exact ⟨⟨z⟩, fun (α β : GrpModHom zeroObj X) => grpModHom_ext
      (fun g => by cases g; exact α.φ.map_one.trans β.φ.map_one.symm)
      (fun m => by cases m; exact α.f.map_zero.trans β.f.map_zero.symm)⟩
  · let z : GrpModHom X zeroObj :=
      { φ := mkMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
        f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
        map_act := fun _ _ => rfl }
    exact ⟨⟨z⟩, fun α β => grpModHom_ext (fun _ => rfl) (fun _ => rfl)⟩

private lemma grpMod_isZeroMorph_iff {X Y : GrpModObj.{u}} (α : GrpModHom X Y) :
    IsZeroMorph grpModCat.{u} zeroObj α ↔ (∀ g, α.φ g = 1) ∧ (∀ m, α.f m = 0) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun _ => b.φ.map_one, fun _ => b.f.map_zero⟩
  · rintro ⟨hφ, hf⟩
    refine ⟨{ φ := mkMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
              f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
              map_act := fun _ _ => rfl },
            { φ := mkMonoidHom (fun _ => 1) (rfl) (fun _ _ => (mul_one 1).symm)
              f := mkAddMonoidHom (fun _ => 0) (rfl) (fun _ _ => (add_zero 0).symm)
              map_act := fun _ _ => (act_zero Y 1).symm },
            grpModHom_ext hφ hf⟩

private def grpMod_fst (X Y : GrpModObj.{u}) : GrpModHom (prodObj X Y) X where
  φ := mkMonoidHom (Prod.fst) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (Prod.fst) (rfl) (fun _ _ => rfl)
  map_act _ _ := rfl

private def grpMod_snd (X Y : GrpModObj.{u}) : GrpModHom (prodObj X Y) Y where
  φ := mkMonoidHom (Prod.snd) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (Prod.snd) (rfl) (fun _ _ => rfl)
  map_act _ _ := rfl

private lemma grpMod_isProduct (X Y : GrpModObj.{u}) :
    IsProduct grpModCat.{u} X Y (prodObj X Y) (grpMod_fst X Y) (grpMod_snd X Y) := by
  intro (W : GrpModObj.{u}) a b
  refine ⟨⟨{ φ := mkMonoidHom (fun g => (a.φ g, b.φ g)) (Prod.ext a.φ.map_one b.φ.map_one) (fun g₁ g₂ => Prod.ext (a.φ.map_mul g₁ g₂) (b.φ.map_mul g₁ g₂))
             f := mkAddMonoidHom (fun m => (a.f m, b.f m)) (Prod.ext a.f.map_zero b.f.map_zero) (fun m₁ m₂ => Prod.ext (a.f.map_add m₁ m₂) (b.f.map_add m₁ m₂))
             map_act := fun g m => Prod.ext (a.map_act g m) (b.map_act g m) },
           grpModHom_ext (fun _ => rfl) (fun _ => rfl),
           grpModHom_ext (fun _ => rfl) (fun _ => rfl)⟩, ?_⟩
  intro u₁ u₂ h1a h1b h2a h2b
  apply grpModHom_ext
  · intro g
    have e1 := congrArg (fun h : GrpModHom W X => h.φ g) (h1a.trans h2a.symm)
    have e2 := congrArg (fun h : GrpModHom W Y => h.φ g) (h1b.trans h2b.symm)
    exact Prod.ext e1 e2
  · intro m
    have e1 := congrArg (fun h : GrpModHom W X => h.f m) (h1a.trans h2a.symm)
    have e2 := congrArg (fun h : GrpModHom W Y => h.f m) (h1b.trans h2b.symm)
    exact Prod.ext e1 e2

private def grpMod_pbObj {X Y W : GrpModObj.{u}}
    (f : GrpModHom X W) (g : GrpModHom Y W) : GrpModObj.{u} where
  G := { p : X.G × Y.G // f.φ p.1 = g.φ p.2 }
  grp :=
    letI := prodGroup X.G Y.G
    subGroupInst (fun p : X.G × Y.G => f.φ p.1 = g.φ p.2)
      (by show f.φ 1 = g.φ 1; rw [map_one, map_one])
      (fun a b ha hb => by show f.φ (a.1 * b.1) = g.φ (a.2 * b.2); rw [map_mul, map_mul, ha, hb])
      (fun a ha => by show f.φ a.1⁻¹ = g.φ a.2⁻¹; rw [map_inv, map_inv, ha])
  M := { p : X.M × Y.M // f.f p.1 = g.f p.2 }
  mod :=
    letI := prodAddCommGroup X.M Y.M
    subAddCommGroupInst (fun p : X.M × Y.M => f.f p.1 = g.f p.2)
      (by show f.f 0 = g.f 0; rw [map_zero, map_zero])
      (fun a b ha hb => by show f.f (a.1 + b.1) = g.f (a.2 + b.2); rw [map_add, map_add, ha, hb])
      (fun a ha => by show f.f (-a.1) = g.f (-a.2); rw [map_neg, map_neg, ha])
  act p q := ⟨(X.act p.1.1 q.1.1, Y.act p.1.2 q.1.2), by
    dsimp only; rw [f.map_act, g.map_act, p.2, q.2]⟩
  act_one q := Subtype.ext (Prod.ext (X.act_one q.1.1) (Y.act_one q.1.2))
  act_mul p₁ p₂ q := Subtype.ext (Prod.ext (X.act_mul p₁.1.1 p₂.1.1 q.1.1)
    (Y.act_mul p₁.1.2 p₂.1.2 q.1.2))
  act_add p q₁ q₂ := Subtype.ext (Prod.ext (X.act_add p.1.1 q₁.1.1 q₂.1.1)
    (Y.act_add p.1.2 q₁.1.2 q₂.1.2))

private def grpMod_pb1 {X Y W : GrpModObj.{u}}
    (f : GrpModHom X W) (g : GrpModHom Y W) : GrpModHom (grpMod_pbObj f g) X where
  φ := mkMonoidHom (fun p => p.1.1) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (fun q => q.1.1) (rfl) (fun _ _ => rfl)
  map_act _ _ := rfl

private def grpMod_pb2 {X Y W : GrpModObj.{u}}
    (f : GrpModHom X W) (g : GrpModHom Y W) : GrpModHom (grpMod_pbObj f g) Y where
  φ := mkMonoidHom (fun p => p.1.2) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (fun q => q.1.2) (rfl) (fun _ _ => rfl)
  map_act _ _ := rfl

private lemma grpMod_isPullback {X Y W : GrpModObj.{u}}
    (f : GrpModHom X W) (g : GrpModHom Y W) :
    IsPullback grpModCat.{u} f g (grpMod_pb1 f g) (grpMod_pb2 f g) := by
  refine ⟨grpModHom_ext (fun p => p.2) (fun q => q.2), ?_⟩
  intro (T : GrpModObj.{u}) a b hab
  refine ⟨⟨{ φ := mkMonoidHom (fun t => ⟨(a.φ t, b.φ t), congrArg (fun h : GrpModHom T W => h.φ t) hab⟩) (Subtype.ext (Prod.ext a.φ.map_one b.φ.map_one)) (fun t₁ t₂ => Subtype.ext (Prod.ext (a.φ.map_mul t₁ t₂) (b.φ.map_mul t₁ t₂)))
             f := mkAddMonoidHom (fun m => ⟨(a.f m, b.f m), congrArg (fun h : GrpModHom T W => h.f m) hab⟩) (Subtype.ext (Prod.ext a.f.map_zero b.f.map_zero)) (fun m₁ m₂ => Subtype.ext (Prod.ext (a.f.map_add m₁ m₂) (b.f.map_add m₁ m₂)))
             map_act := fun t m => Subtype.ext (Prod.ext (a.map_act t m) (b.map_act t m)) },
           grpModHom_ext (fun _ => rfl) (fun _ => rfl),
           grpModHom_ext (fun _ => rfl) (fun _ => rfl)⟩, ?_⟩
  intro u₁ u₂ h1a h1b h2a h2b
  apply grpModHom_ext
  · intro t
    apply Subtype.ext; apply Prod.ext
    · exact congrArg (fun h : GrpModHom T X => h.φ t) (h1a.trans h2a.symm)
    · exact congrArg (fun h : GrpModHom T Y => h.φ t) (h1b.trans h2b.symm)
  · intro m
    apply Subtype.ext; apply Prod.ext
    · exact congrArg (fun h : GrpModHom T X => h.f m) (h1a.trans h2a.symm)
    · exact congrArg (fun h : GrpModHom T Y => h.f m) (h1b.trans h2b.symm)

private def grpMod_kerObj {E B : GrpModObj.{u}} (p : GrpModHom E B) : GrpModObj.{u} where
  G := { e : E.G // p.φ e = 1 }
  grp := subGroupInst (fun e => p.φ e = 1) (map_one _)
    (fun a b ha hb => by rw [map_mul, ha, hb, mul_one])
    (fun a ha => by rw [map_inv, ha, my_inv_one])
  M := { m : E.M // p.f m = 0 }
  mod := subAddCommGroupInst (fun m => p.f m = 0) (map_zero _)
    (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a ha => by rw [map_neg, ha, my_neg_zero])
  act e m := ⟨E.act e.1 m.1, by rw [p.map_act, e.2, m.2, act_zero]⟩
  act_one m := Subtype.ext (E.act_one m.1)
  act_mul e₁ e₂ m := Subtype.ext (E.act_mul e₁.1 e₂.1 m.1)
  act_add e m₁ m₂ := Subtype.ext (E.act_add e.1 m₁.1 m₂.1)

private def grpMod_kerHom {E B : GrpModObj.{u}} (p : GrpModHom E B) :
    GrpModHom (grpMod_kerObj p) E where
  φ := mkMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  map_act _ _ := rfl

private lemma grpMod_isKernel {E B : GrpModObj.{u}} (p : GrpModHom E B) :
    IsKernel grpModCat.{u} zeroObj p (grpMod_kerHom p) := by
  refine ⟨(grpMod_isZeroMorph_iff _).mpr ⟨fun e => e.2, fun m => m.2⟩, ?_⟩
  intro (W : GrpModObj.{u}) h hh
  obtain ⟨hφ, hf⟩ := (grpMod_isZeroMorph_iff _).mp hh
  refine ⟨⟨{ φ := mkMonoidHom (fun w => ⟨h.φ w, hφ w⟩) (Subtype.ext h.φ.map_one) (fun w₁ w₂ => Subtype.ext (h.φ.map_mul w₁ w₂))
             f := mkAddMonoidHom (fun m => ⟨h.f m, hf m⟩) (Subtype.ext h.f.map_zero) (fun m₁ m₂ => Subtype.ext (h.f.map_add m₁ m₂))
             map_act := fun w m => Subtype.ext (h.map_act w m) },
           grpModHom_ext (fun _ => rfl) (fun _ => rfl)⟩, ?_⟩
  intro u₁ u₂ h1 h2
  apply grpModHom_ext
  · intro w; exact Subtype.ext (congrArg (fun a : GrpModHom W E => a.φ w) (h1.trans h2.symm))
  · intro m; exact Subtype.ext (congrArg (fun a : GrpModHom W E => a.f m) (h1.trans h2.symm))

private lemma grpMod_isIso_iff {X Y : GrpModObj.{u}} (α : GrpModHom X Y) :
    IsIso grpModCat.{u} α ↔ Function.Bijective α.φ ∧ Function.Bijective α.f := by
  constructor
  · rintro ⟨β, hαβ, hβα⟩
    refine ⟨⟨fun x₁ x₂ h => ?_, fun y => ⟨β.φ y, ?_⟩⟩,
            ⟨fun m₁ m₂ h => ?_, fun n => ⟨β.f n, ?_⟩⟩⟩
    · have e1 := congrArg (fun a : GrpModHom X X => a.φ x₁) hαβ
      have e2 := congrArg (fun a : GrpModHom X X => a.φ x₂) hαβ
      change β.φ (α.φ x₁) = x₁ at e1
      change β.φ (α.φ x₂) = x₂ at e2
      rw [← e1, ← e2, h]
    · exact congrArg (fun a : GrpModHom Y Y => a.φ y) hβα
    · have e1 := congrArg (fun a : GrpModHom X X => a.f m₁) hαβ
      have e2 := congrArg (fun a : GrpModHom X X => a.f m₂) hαβ
      change β.f (α.f m₁) = m₁ at e1
      change β.f (α.f m₂) = m₂ at e2
      rw [← e1, ← e2, h]
    · exact congrArg (fun a : GrpModHom Y Y => a.f n) hβα
  · rintro ⟨⟨hφi, hφs⟩, ⟨hfi, hfs⟩⟩
    let φinv := invMonoidHom α.φ hφi hφs
    let finv := invAddMonoidHom α.f hfi hfs
    have hφr : ∀ y, α.φ (φinv y) = y := fun y => Classical.choose_spec (hφs y)
    have hφl : ∀ x, φinv (α.φ x) = x := fun x => hφi (hφr (α.φ x))
    have hfr : ∀ n, α.f (finv n) = n := fun n => Classical.choose_spec (hfs n)
    have hfl : ∀ m, finv (α.f m) = m := fun m => hfi (hfr (α.f m))
    refine ⟨{ φ := φinv
              f := finv
              map_act := fun g n => hfi (by rw [hfr, α.map_act, hφr, hfr]) },
            grpModHom_ext hφl hfl, grpModHom_ext hφr hfr⟩

private lemma grpMod_ss5l : SatisfiesSplitShortFiveLemma grpModCat.{u} zeroObj := by
  intro (K : GrpModObj.{u}) (E : GrpModObj.{u}) (B : GrpModObj.{u}) (K' : GrpModObj.{u}) (E' : GrpModObj.{u}) (B' : GrpModObj.{u}) (k : GrpModHom K E) (p : GrpModHom E B) (s : GrpModHom B E) (k' : GrpModHom K' E') (p' : GrpModHom E' B') (s' : GrpModHom B' E') (α : GrpModHom K K') (β : GrpModHom E E') (γ : GrpModHom B B') hk hsp hk' hsp' h1 h2 h3 hα hγ
  obtain ⟨u, hu, huk⟩ := kernel_iso grpModCat.{u} hk (grpMod_isKernel p)
  obtain ⟨u', hu', huk'⟩ := kernel_iso grpModCat.{u} hk' (grpMod_isKernel p')
  rcases hu with ⟨uinv, hu1, hu2⟩
  let α₀ : GrpModHom (grpMod_kerObj p) (grpMod_kerObj p') :=
    grpModCat.comp uinv (grpModCat.comp α u')
  have hα₀ : IsIso grpModCat.{u} α₀ := by
    rcases hα with ⟨αinv, hα1, hα2⟩
    rcases hu' with ⟨u'inv, hu'1, hu'2⟩
    refine ⟨grpModCat.comp u'inv (grpModCat.comp αinv u), ?_, ?_⟩
    · apply grpModHom_ext
      · intro x
        change u.φ (αinv.φ (u'inv.φ (u'.φ (α.φ (uinv.φ x))))) = x
        have e1 : ∀ z, u'inv.φ (u'.φ z) = z := fun z => congrArg (fun a : GrpModHom K' K' => a.φ z) hu'1
        have e2 : ∀ z, αinv.φ (α.φ z) = z := fun z => congrArg (fun a : GrpModHom K K => a.φ z) hα1
        have e3 : ∀ z, u.φ (uinv.φ z) = z := fun z => congrArg (fun a : GrpModHom (grpMod_kerObj p) (grpMod_kerObj p) => a.φ z) hu2
        rw [e1, e2, e3]
      · intro m
        change u.f (αinv.f (u'inv.f (u'.f (α.f (uinv.f m))))) = m
        have e1 : ∀ z, u'inv.f (u'.f z) = z := fun z => congrArg (fun a : GrpModHom K' K' => a.f z) hu'1
        have e2 : ∀ z, αinv.f (α.f z) = z := fun z => congrArg (fun a : GrpModHom K K => a.f z) hα1
        have e3 : ∀ z, u.f (uinv.f z) = z := fun z => congrArg (fun a : GrpModHom (grpMod_kerObj p) (grpMod_kerObj p) => a.f z) hu2
        rw [e1, e2, e3]
    · apply grpModHom_ext
      · intro x
        change u'.φ (α.φ (uinv.φ (u.φ (αinv.φ (u'inv.φ x))))) = x
        have e1 : ∀ z, uinv.φ (u.φ z) = z := fun z => congrArg (fun a : GrpModHom K K => a.φ z) hu1
        have e2 : ∀ z, α.φ (αinv.φ z) = z := fun z => congrArg (fun a : GrpModHom K' K' => a.φ z) hα2
        have e3 : ∀ z, u'.φ (u'inv.φ z) = z := fun z => congrArg (fun a : GrpModHom (grpMod_kerObj p') (grpMod_kerObj p') => a.φ z) hu'2
        rw [e1, e2, e3]
      · intro m
        change u'.f (α.f (uinv.f (u.f (αinv.f (u'inv.f m))))) = m
        have e1 : ∀ z, uinv.f (u.f z) = z := fun z => congrArg (fun a : GrpModHom K K => a.f z) hu1
        have e2 : ∀ z, α.f (αinv.f z) = z := fun z => congrArg (fun a : GrpModHom K' K' => a.f z) hα2
        have e3 : ∀ z, u'.f (u'inv.f z) = z := fun z => congrArg (fun a : GrpModHom (grpMod_kerObj p') (grpMod_kerObj p') => a.f z) hu'2
        rw [e1, e2, e3]
  have h1₀ : grpModCat.comp (grpMod_kerHom p) β = grpModCat.comp α₀ (grpMod_kerHom p') := by
    apply grpModHom_ext
    · intro x
      have eu : (grpMod_kerHom p).φ (u.φ (uinv.φ x)) = k.φ (uinv.φ x) :=
        congrArg (fun a : GrpModHom K E => a.φ (uinv.φ x)) huk
      have eu2 : u.φ (uinv.φ x) = x :=
        congrArg (fun a : GrpModHom (grpMod_kerObj p) (grpMod_kerObj p) => a.φ x) hu2
      have eh1 : β.φ (k.φ (uinv.φ x)) = k'.φ (α.φ (uinv.φ x)) :=
        congrArg (fun a : GrpModHom K E' => a.φ (uinv.φ x)) h1
      have eu' : (grpMod_kerHom p').φ (u'.φ (α.φ (uinv.φ x))) = k'.φ (α.φ (uinv.φ x)) :=
        congrArg (fun a : GrpModHom K' E' => a.φ (α.φ (uinv.φ x))) huk'
      show β.φ ((grpMod_kerHom p).φ x) = (grpMod_kerHom p').φ (u'.φ (α.φ (uinv.φ x)))
      calc β.φ ((grpMod_kerHom p).φ x)
          = β.φ ((grpMod_kerHom p).φ (u.φ (uinv.φ x))) := by rw [eu2]
        _ = β.φ (k.φ (uinv.φ x)) := by rw [eu]
        _ = k'.φ (α.φ (uinv.φ x)) := eh1
        _ = (grpMod_kerHom p').φ (u'.φ (α.φ (uinv.φ x))) := eu'.symm
    · intro m
      have eu : (grpMod_kerHom p).f (u.f (uinv.f m)) = k.f (uinv.f m) :=
        congrArg (fun a : GrpModHom K E => a.f (uinv.f m)) huk
      have eu2 : u.f (uinv.f m) = m :=
        congrArg (fun a : GrpModHom (grpMod_kerObj p) (grpMod_kerObj p) => a.f m) hu2
      have eh1 : β.f (k.f (uinv.f m)) = k'.f (α.f (uinv.f m)) :=
        congrArg (fun a : GrpModHom K E' => a.f (uinv.f m)) h1
      have eu' : (grpMod_kerHom p').f (u'.f (α.f (uinv.f m))) = k'.f (α.f (uinv.f m)) :=
        congrArg (fun a : GrpModHom K' E' => a.f (α.f (uinv.f m))) huk'
      show β.f ((grpMod_kerHom p).f m) = (grpMod_kerHom p').f (u'.f (α.f (uinv.f m)))
      calc β.f ((grpMod_kerHom p).f m)
          = β.f ((grpMod_kerHom p).f (u.f (uinv.f m))) := by rw [eu2]
        _ = β.f (k.f (uinv.f m)) := by rw [eu]
        _ = k'.f (α.f (uinv.f m)) := eh1
        _ = (grpMod_kerHom p').f (u'.f (α.f (uinv.f m))) := eu'.symm
  obtain ⟨⟨hαφi, hαφs⟩, ⟨hαfi, hαfs⟩⟩ := (grpMod_isIso_iff α₀).mp hα₀
  obtain ⟨⟨hγφi, hγφs⟩, ⟨hγfi, hγfs⟩⟩ := (grpMod_isIso_iff γ).mp hγ
  have hsp_φ : ∀ b, p.φ (s.φ b) = b := fun b => congrArg (fun a : GrpModHom B B => a.φ b) hsp
  have hsp_f : ∀ n, p.f (s.f n) = n := fun n => congrArg (fun a : GrpModHom B B => a.f n) hsp
  have hsp'_φ : ∀ b', p'.φ (s'.φ b') = b' :=
    fun b' => congrArg (fun a : GrpModHom B' B' => a.φ b') hsp'
  have hsp'_f : ∀ n', p'.f (s'.f n') = n' :=
    fun n' => congrArg (fun a : GrpModHom B' B' => a.f n') hsp'
  have h1_φ : ∀ x : (grpMod_kerObj p).G, β.φ x.1 = (α₀.φ x).1 :=
    fun x => congrArg (fun a : GrpModHom _ E' => a.φ x) h1₀
  have h1_f : ∀ x : (grpMod_kerObj p).M, β.f x.1 = (α₀.f x).1 :=
    fun x => congrArg (fun a : GrpModHom _ E' => a.f x) h1₀
  have h2_φ : ∀ e, p'.φ (β.φ e) = γ.φ (p.φ e) :=
    fun e => congrArg (fun a : GrpModHom E B' => a.φ e) h2
  have h2_f : ∀ m, p'.f (β.f m) = γ.f (p.f m) :=
    fun m => congrArg (fun a : GrpModHom E B' => a.f m) h2
  have h3_φ : ∀ b, β.φ (s.φ b) = s'.φ (γ.φ b) :=
    fun b => congrArg (fun a : GrpModHom B E' => a.φ b) h3
  have h3_f : ∀ n, β.f (s.f n) = s'.f (γ.f n) :=
    fun n => congrArg (fun a : GrpModHom B E' => a.f n) h3
  apply (grpMod_isIso_iff β).mpr
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e₁ e₂ heq
    have hpe : p.φ e₁ = p.φ e₂ := hγφi (by rw [← h2_φ, ← h2_φ, heq])
    have hkmem : p.φ (e₁ * e₂⁻¹) = 1 := by rw [map_mul, map_inv, hpe, mul_inv_cancel]
    have hβk : (α₀.φ ⟨e₁ * e₂⁻¹, hkmem⟩).1 = 1 :=
      (h1_φ ⟨e₁ * e₂⁻¹, hkmem⟩).symm.trans (by rw [map_mul, map_inv, heq, mul_inv_cancel])
    have hkeq : (⟨e₁ * e₂⁻¹, hkmem⟩ : (grpMod_kerObj p).G) = ⟨1, map_one _⟩ := by
      apply hαφi
      apply Subtype.ext
      have h1' : (α₀.φ ⟨1, map_one _⟩).1 = 1 := congrArg Subtype.val (map_one α₀.φ)
      exact hβk.trans h1'.symm
    have hmul1 : e₁ * e₂⁻¹ = 1 := congrArg Subtype.val hkeq
    calc e₁ = (e₁ * e₂⁻¹) * e₂ := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = 1 * e₂ := by rw [hmul1]
      _ = e₂ := one_mul e₂
  · intro e'
    obtain ⟨b, hb⟩ := hγφs (p'.φ e')
    have hk'mem : p'.φ (e' * (s'.φ (p'.φ e'))⁻¹) = 1 := by
      rw [map_mul, map_inv, hsp'_φ, mul_inv_cancel]
    obtain ⟨x, hx⟩ := hαφs ⟨e' * (s'.φ (p'.φ e'))⁻¹, hk'mem⟩
    refine ⟨x.1 * s.φ b, ?_⟩
    rw [map_mul, h1_φ, hx, h3_φ, hb, inv_mul_cancel_right]
  · intro m₁ m₂ heq
    have hpm : p.f m₁ = p.f m₂ := hγfi (by rw [← h2_f, ← h2_f, heq])
    have hkmem : p.f (m₁ - m₂) = 0 := by rw [map_sub, hpm, sub_self]
    have hβk : (α₀.f ⟨m₁ - m₂, hkmem⟩).1 = 0 :=
      (h1_f ⟨m₁ - m₂, hkmem⟩).symm.trans (by rw [map_sub, heq, sub_self])
    have hkeq : (⟨m₁ - m₂, hkmem⟩ : (grpMod_kerObj p).M) = ⟨0, map_zero _⟩ := by
      apply hαfi
      apply Subtype.ext
      have h0' : (α₀.f ⟨0, map_zero _⟩).1 = 0 := congrArg Subtype.val (map_zero α₀.f)
      exact hβk.trans h0'.symm
    exact my_eq_of_sub_eq_zero (congrArg Subtype.val hkeq)
  · intro m'
    obtain ⟨n, hn⟩ := hγfs (p'.f m')
    have hk'mem : p'.f (m' - s'.f (p'.f m')) = 0 := by
      rw [map_sub, hsp'_f, sub_self]
    obtain ⟨x, hx⟩ := hαfs ⟨m' - s'.f (p'.f m'), hk'mem⟩
    refine ⟨x.1 + s.f n, ?_⟩
    rw [map_add, h1_f, hx, h3_f, hn, my_sub_add_cancel]

private lemma grpMod_isRegularEpi_of_surj {X Y : GrpModObj.{u}} (e : GrpModHom X Y)
    (hφs : Function.Surjective e.φ) (hfs : Function.Surjective e.f) :
    IsRegularEpi grpModCat.{u} e := by
  refine ⟨grpMod_pbObj e e, grpMod_pb1 e e, grpMod_pb2 e e, grpMod_isPullback e e, ?_⟩
  refine ⟨grpModHom_ext (fun p => p.2) (fun q => q.2), ?_⟩
  intro (W : GrpModObj.{u}) h hh
  have hφ_wd : ∀ g₁ g₂, e.φ g₁ = e.φ g₂ → h.φ g₁ = h.φ g₂ := fun g₁ g₂ heq =>
    congrArg (fun a : GrpModHom (grpMod_pbObj e e) W => a.φ ⟨(g₁, g₂), heq⟩) hh
  have hf_wd : ∀ m₁ m₂, e.f m₁ = e.f m₂ → h.f m₁ = h.f m₂ := fun m₁ m₂ heq =>
    congrArg (fun a : GrpModHom (grpMod_pbObj e e) W => a.f ⟨(m₁, m₂), heq⟩) hh
  let tφ : Y.G →* W.G :=
    { toFun := fun y => h.φ (Classical.choose (hφs y))
      map_one' := by
        rw [hφ_wd _ 1 (by rw [Classical.choose_spec (hφs 1), map_one]), map_one]
      map_mul' := fun y₁ y₂ => by
        have hspec : e.φ (Classical.choose (hφs (y₁ * y₂))) =
            e.φ (Classical.choose (hφs y₁) * Classical.choose (hφs y₂)) := by
          rw [Classical.choose_spec (hφs (y₁ * y₂)), map_mul,
            Classical.choose_spec (hφs y₁), Classical.choose_spec (hφs y₂)]
        rw [hφ_wd _ _ hspec, map_mul] }
  let tf : Y.M →+ W.M :=
    { toFun := fun n => h.f (Classical.choose (hfs n))
      map_zero' := by
        rw [hf_wd _ 0 (by rw [Classical.choose_spec (hfs 0), map_zero]), map_zero]
      map_add' := fun n₁ n₂ => by
        have hspec : e.f (Classical.choose (hfs (n₁ + n₂))) =
            e.f (Classical.choose (hfs n₁) + Classical.choose (hfs n₂)) := by
          rw [Classical.choose_spec (hfs (n₁ + n₂)), map_add,
            Classical.choose_spec (hfs n₁), Classical.choose_spec (hfs n₂)]
        rw [hf_wd _ _ hspec, map_add] }
  have htφ_e : ∀ g, tφ (e.φ g) = h.φ g :=
    fun g => hφ_wd _ g (Classical.choose_spec (hφs (e.φ g)))
  have htf_e : ∀ m, tf (e.f m) = h.f m :=
    fun m => hf_wd _ m (Classical.choose_spec (hfs (e.f m)))
  refine ⟨⟨{ φ := tφ
             f := tf
             map_act := fun y n => by
               obtain ⟨g, rfl⟩ := hφs y
               obtain ⟨m, rfl⟩ := hfs n
               rw [← e.map_act, htf_e, h.map_act, htφ_e, htf_e] },
           grpModHom_ext htφ_e htf_e⟩, ?_⟩
  intro t₁ t₂ h1 h2
  apply grpModHom_ext
  · intro y; obtain ⟨g, rfl⟩ := hφs y
    exact congrArg (fun a : GrpModHom X W => a.φ g) (h1.trans h2.symm)
  · intro n; obtain ⟨m, rfl⟩ := hfs n
    exact congrArg (fun a : GrpModHom X W => a.f m) (h1.trans h2.symm)

private def grpMod_imObj {X Y : GrpModObj.{u}} (f : GrpModHom X Y) : GrpModObj.{u} where
  G := { y : Y.G // ∃ x : X.G, f.φ x = y }
  grp := subGroupInst (fun y => ∃ x, f.φ x = y) ⟨1, map_one _⟩
    (fun _ _ ⟨x₁, h1⟩ ⟨x₂, h2⟩ => ⟨x₁ * x₂, by rw [map_mul, h1, h2]⟩)
    (fun _ ⟨x, hx⟩ => ⟨x⁻¹, by rw [map_inv, hx]⟩)
  M := { n : Y.M // ∃ m : X.M, f.f m = n }
  mod := subAddCommGroupInst (fun n => ∃ m, f.f m = n) ⟨0, map_zero _⟩
    (fun _ _ ⟨m₁, h1⟩ ⟨m₂, h2⟩ => ⟨m₁ + m₂, by rw [map_add, h1, h2]⟩)
    (fun _ ⟨m, hm⟩ => ⟨-m, by rw [map_neg, hm]⟩)
  act y n := ⟨Y.act y.1 n.1, by
    rcases y.2 with ⟨x, hx⟩; rcases n.2 with ⟨m, hm⟩
    exact ⟨X.act x m, by rw [f.map_act, hx, hm]⟩⟩
  act_one n := Subtype.ext (Y.act_one n.1)
  act_mul y₁ y₂ n := Subtype.ext (Y.act_mul y₁.1 y₂.1 n.1)
  act_add y n₁ n₂ := Subtype.ext (Y.act_add y.1 n₁.1 n₂.1)

private def grpMod_imEpi {X Y : GrpModObj.{u}} (f : GrpModHom X Y) :
    GrpModHom X (grpMod_imObj f) where
  φ := mkMonoidHom (fun x => ⟨f.φ x, ⟨x, rfl⟩⟩) (Subtype.ext f.φ.map_one) (fun x₁ x₂ => Subtype.ext (f.φ.map_mul x₁ x₂))
  f := mkAddMonoidHom (fun m => ⟨f.f m, ⟨m, rfl⟩⟩) (Subtype.ext f.f.map_zero) (fun m₁ m₂ => Subtype.ext (f.f.map_add m₁ m₂))
  map_act x m := Subtype.ext (f.map_act x m)

private def grpMod_imMono {X Y : GrpModObj.{u}} (f : GrpModHom X Y) :
    GrpModHom (grpMod_imObj f) Y where
  φ := mkMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  map_act _ _ := rfl

private lemma grpMod_imMono_isMono {X Y : GrpModObj.{u}} (f : GrpModHom X Y) :
    IsMono grpModCat.{u} (grpMod_imMono f) := by
  intro (W : GrpModObj.{u}) a b hab
  apply grpModHom_ext
  · intro w; exact Subtype.ext (congrArg (fun h : GrpModHom W Y => h.φ w) hab)
  · intro m; exact Subtype.ext (congrArg (fun h : GrpModHom W Y => h.f m) hab)

private lemma grpMod_imEpi_isRegularEpi {X Y : GrpModObj.{u}} (f : GrpModHom X Y) :
    IsRegularEpi grpModCat.{u} (grpMod_imEpi f) :=
  grpMod_isRegularEpi_of_surj (grpMod_imEpi f)
    (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    (fun ⟨_, m, hm⟩ => ⟨m, Subtype.ext hm⟩)

private lemma grpMod_surj_of_isRegularEpi {X Y : GrpModObj.{u}} {e : GrpModHom X Y}
    (he : IsRegularEpi grpModCat.{u} e) :
    Function.Surjective e.φ ∧ Function.Surjective e.f := by
  have hiso : IsIso grpModCat.{u} (grpMod_imMono e) :=
    regularEpi_factor_iso grpModCat.{u} (e' := grpMod_imEpi e) he (grpMod_imMono_isMono e)
      (grpModHom_ext (fun _ => rfl) (fun _ => rfl))
  obtain ⟨⟨_, hφs⟩, ⟨_, hfs⟩⟩ := (grpMod_isIso_iff (grpMod_imMono e)).mp hiso
  refine ⟨fun y => ?_, fun n => ?_⟩
  · obtain ⟨⟨_, x, hx⟩, hy⟩ := hφs y
    exact ⟨x, hx.trans hy⟩
  · obtain ⟨⟨_, m, hm⟩, hn⟩ := hfs n
    exact ⟨m, hm.trans hn⟩

private theorem grpMod_isHomological : IsHomological grpModCat.{u} := by
  refine ⟨zeroObj, grpMod_isZero,
    fun X Y => ⟨prodObj X Y, grpMod_fst X Y, grpMod_snd X Y, grpMod_isProduct X Y⟩,
    fun f g => ⟨grpMod_pbObj f g, grpMod_pb1 f g, grpMod_pb2 f g, grpMod_isPullback f g⟩,
    grpMod_ss5l,
    fun f => ⟨grpMod_imObj f, grpMod_imEpi f, grpMod_imMono f,
      grpMod_imEpi_isRegularEpi f, grpMod_imMono_isMono f,
      grpModHom_ext (fun _ => rfl) (fun _ => rfl)⟩,
    ?_⟩
  intro (X : GrpModObj.{u}) (Y : GrpModObj.{u}) (W : GrpModObj.{u}) (P : GrpModObj.{u}) e g p₁ p₂ he hpb
  obtain ⟨hφs, hfs⟩ := grpMod_surj_of_isRegularEpi he
  obtain ⟨u, hu, _, hu2⟩ := pullback_iso grpModCat.{u} hpb (grpMod_isPullback e g)
  rw [← hu2]
  apply regularEpi_of_iso_comp grpModCat.{u} hu
  apply grpMod_isRegularEpi_of_surj
  · intro y
    obtain ⟨x, hx⟩ := hφs (g.φ y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  · intro n
    obtain ⟨m, hm⟩ := hfs (g.f n)
    exact ⟨⟨(m, n), hm⟩, rfl⟩

end GrpModHomological

/-! ### Section 4: Homological Structure of `GrpMod*` -/

section GrpModStarHomological

private lemma grpModStar_isZero : IsZero grpModStarCat.{u} zeroObj := by
  refine ⟨fun (X : GrpModObj.{u}) => ?_, fun (X : GrpModObj.{u}) => ?_⟩
  · let z : GrpModStarHom zeroObj X :=
      { φ := mkMonoidHom (fun _ => 1) (rfl) (fun _ _ => (mul_one 1).symm)
        f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
        map_act := fun _ _ => rfl }
    exact ⟨⟨z⟩, fun (α β : GrpModStarHom zeroObj X) => grpModStarHom_ext
      (fun g => by cases g; exact α.φ.map_one.trans β.φ.map_one.symm)
      (fun _ => rfl)⟩
  · let z : GrpModStarHom X zeroObj :=
      { φ := mkMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
        f := mkAddMonoidHom (fun _ => 0) (rfl) (fun _ _ => (add_zero 0).symm)
        map_act := fun _ _ => (act_zero X _).symm }
    exact ⟨⟨z⟩, fun (α β : GrpModStarHom X zeroObj) => grpModStarHom_ext
      (fun _ => rfl)
      (fun n => by cases n; exact α.f.map_zero.trans β.f.map_zero.symm)⟩

private lemma grpModStar_isZeroMorph_iff {X Y : GrpModObj.{u}} (α : GrpModStarHom X Y) :
    IsZeroMorph grpModStarCat.{u} zeroObj α ↔ (∀ g, α.φ g = 1) ∧ (∀ n, α.f n = 0) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun _ => b.φ.map_one, fun _ => a.f.map_zero⟩
  · rintro ⟨hφ, hf⟩
    refine ⟨{ φ := mkMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
              f := mkAddMonoidHom (fun _ => 0) (rfl) (fun _ _ => (add_zero 0).symm)
              map_act := fun _ _ => (act_zero X _).symm },
            { φ := mkMonoidHom (fun _ => 1) (rfl) (fun _ _ => (mul_one 1).symm)
              f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
              map_act := fun _ _ => rfl },
            grpModStarHom_ext hφ hf⟩

private def grpModStar_fst (X Y : GrpModObj.{u}) : GrpModStarHom (prodObj X Y) X where
  φ := mkMonoidHom (Prod.fst) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (fun m => (m, 0)) (rfl) (fun _ _ => Prod.ext rfl (add_zero 0).symm)
  map_act g _ := Prod.ext rfl (act_zero Y g.2).symm

private def grpModStar_snd (X Y : GrpModObj.{u}) : GrpModStarHom (prodObj X Y) Y where
  φ := mkMonoidHom (Prod.snd) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (fun n => (0, n)) (rfl) (fun _ _ => Prod.ext (add_zero 0).symm rfl)
  map_act g _ := Prod.ext (act_zero X g.1).symm rfl

private lemma grpModStar_isProduct (X Y : GrpModObj.{u}) :
    IsProduct grpModStarCat.{u} X Y (prodObj X Y) (grpModStar_fst X Y) (grpModStar_snd X Y) := by
  intro (W : GrpModObj.{u}) (a : GrpModStarHom W X) (b : GrpModStarHom W Y)
  refine ⟨⟨{ φ := mkMonoidHom (fun w => (a.φ w, b.φ w)) (Prod.ext a.φ.map_one b.φ.map_one) (fun w₁ w₂ => Prod.ext (a.φ.map_mul w₁ w₂) (b.φ.map_mul w₁ w₂))
             f := mkAddMonoidHom (fun p => a.f p.1 + b.f p.2) (by show a.f 0 + b.f 0 = 0; rw [map_zero, map_zero, add_zero]) (fun p₁ p₂ => by
                     show a.f (p₁.1 + p₂.1) + b.f (p₁.2 + p₂.2) =
                       (a.f p₁.1 + b.f p₁.2) + (a.f p₂.1 + b.f p₂.2)
                     rw [map_add, map_add, add_assoc, ← add_assoc (a.f p₂.1), add_comm (a.f p₂.1) (b.f p₁.2), add_assoc (b.f p₁.2), ← add_assoc])
             map_act := fun w p => by
               show a.f (X.act (a.φ w) p.1) + b.f (Y.act (b.φ w) p.2) =
                 W.act w (a.f p.1 + b.f p.2)
               rw [a.map_act, b.map_act, W.act_add] },
           grpModStarHom_ext (fun _ => rfl) (fun m => by
             change a.f m + b.f 0 = a.f m; rw [map_zero, add_zero]),
           grpModStarHom_ext (fun _ => rfl) (fun n => by
             change a.f 0 + b.f n = b.f n; rw [map_zero, zero_add])⟩, ?_⟩
  intro (u₁ : GrpModStarHom W (prodObj X Y)) (u₂ : GrpModStarHom W (prodObj X Y)) h1a h1b h2a h2b
  apply grpModStarHom_ext
  · intro w
    have e1 := congrArg (fun h : GrpModStarHom W X => h.φ w) (h1a.trans h2a.symm)
    have e2 := congrArg (fun h : GrpModStarHom W Y => h.φ w) (h1b.trans h2b.symm)
    exact Prod.ext e1 e2
  · intro p
    have hp : p = (grpModStar_fst X Y).f p.1 + (grpModStar_snd X Y).f p.2 :=
      Prod.ext (add_zero p.1).symm (zero_add p.2).symm
    have e1 : u₁.f ((grpModStar_fst X Y).f p.1) = u₂.f ((grpModStar_fst X Y).f p.1) :=
      congrArg (fun h : GrpModStarHom W X => h.f p.1) (h1a.trans h2a.symm)
    have e2 : u₁.f ((grpModStar_snd X Y).f p.2) = u₂.f ((grpModStar_snd X Y).f p.2) :=
      congrArg (fun h : GrpModStarHom W Y => h.f p.2) (h1b.trans h2b.symm)
    rw [hp, u₁.f.map_add, u₂.f.map_add, e1, e2]

private def grpModStar_pbSubPred {X Y W : GrpModObj.{u}}
    (f : GrpModStarHom X W) (g : GrpModStarHom Y W) :
    letI := prodAddCommGroup X.M Y.M
    AddSubPred (X.M × Y.M) :=
  letI := prodAddCommGroup X.M Y.M
  { pred := fun p => ∃ w : W.M, p.1 = f.f w ∧ p.2 = -g.f w
    zero_mem := ⟨0, by show (0 : X.M) = f.f 0; rw [map_zero], by show (0 : Y.M) = -g.f 0; rw [map_zero, my_neg_zero]⟩
    add_mem := fun ⟨w₁, h1a, h1b⟩ ⟨w₂, h2a, h2b⟩ =>
      ⟨w₁ + w₂, by show _ + _ = _; rw [map_add, h1a, h2a],
        by show _ + _ = _; rw [map_add, neg_add_eq, h1b, h2b]⟩
    neg_mem := fun ⟨w, ha, hb⟩ =>
      ⟨-w, by show -_ = _; rw [map_neg, ha],
        by show -_ = _; rw [map_neg, hb]⟩ }

private def grpModStar_pbObj {X Y W : GrpModObj.{u}}
    (f : GrpModStarHom X W) (g : GrpModStarHom Y W) : GrpModObj.{u} :=
  letI := prodAddCommGroup X.M Y.M
  let S := grpModStar_pbSubPred f g
  { G := { p : X.G × Y.G // f.φ p.1 = g.φ p.2 }
    grp :=
      letI := prodGroup X.G Y.G
      subGroupInst (fun p : X.G × Y.G => f.φ p.1 = g.φ p.2)
        (by show f.φ 1 = g.φ 1; rw [map_one, map_one])
        (fun a b ha hb => by
          show f.φ (a.1 * b.1) = g.φ (a.2 * b.2); rw [map_mul, map_mul, ha, hb])
        (fun a ha => by show f.φ a.1⁻¹ = g.φ a.2⁻¹; rw [map_inv, map_inv, ha])
    M := AddQuot S
    mod := AddQuot.addCommGroup S
    act := fun p => Quotient.lift (fun q => AddQuot.mk S (X.act p.1.1 q.1, Y.act p.1.2 q.2))
      (fun q₁ q₂ ⟨w, hw1, hw2⟩ => by
        apply Quotient.sound
        refine ⟨W.act (f.φ p.1.1) w, ?_, ?_⟩
        · change q₁.1 - q₂.1 = f.f w at hw1
          show X.act p.1.1 q₁.1 - X.act p.1.1 q₂.1 = f.f (W.act (f.φ p.1.1) w)
          rw [← act_sub, hw1, f.map_act]
        · change q₁.2 - q₂.2 = -g.f w at hw2
          show Y.act p.1.2 q₁.2 - Y.act p.1.2 q₂.2 = -g.f (W.act (f.φ p.1.1) w)
          rw [← act_sub, hw2, act_neg, p.2, g.map_act])
    act_one := fun x => Quotient.inductionOn x (fun q =>
      congrArg (AddQuot.mk S) (Prod.ext (X.act_one q.1) (Y.act_one q.2)))
    act_mul := fun p₁ p₂ x => Quotient.inductionOn x (fun q =>
      congrArg (AddQuot.mk S) (Prod.ext (X.act_mul p₁.1.1 p₂.1.1 q.1)
        (Y.act_mul p₁.1.2 p₂.1.2 q.2)))
    act_add := fun p x₁ x₂ => Quotient.inductionOn₂ x₁ x₂ (fun q₁ q₂ =>
      congrArg (AddQuot.mk S) (Prod.ext (X.act_add p.1.1 q₁.1 q₂.1)
        (Y.act_add p.1.2 q₁.2 q₂.2))) }

private def grpModStar_pb1 {X Y W : GrpModObj.{u}}
    (f : GrpModStarHom X W) (g : GrpModStarHom Y W) :
    GrpModStarHom (grpModStar_pbObj f g) X :=
  letI := prodAddCommGroup X.M Y.M
  let S := grpModStar_pbSubPred f g
  { φ := mkMonoidHom (fun p => p.1.1) (rfl) (fun _ _ => rfl)
    f :=
      letI := AddQuot.addCommGroup S
      { toFun := fun m => AddQuot.mk S (m, 0)
        map_zero' := rfl
        map_add' := fun _ _ => congrArg (AddQuot.mk S) (Prod.ext rfl (add_zero 0).symm) }
    map_act := fun p _ => congrArg (AddQuot.mk S) (Prod.ext rfl (act_zero Y p.1.2).symm) }

private def grpModStar_pb2 {X Y W : GrpModObj.{u}}
    (f : GrpModStarHom X W) (g : GrpModStarHom Y W) :
    GrpModStarHom (grpModStar_pbObj f g) Y :=
  letI := prodAddCommGroup X.M Y.M
  let S := grpModStar_pbSubPred f g
  { φ := mkMonoidHom (fun p => p.1.2) (rfl) (fun _ _ => rfl)
    f :=
      letI := AddQuot.addCommGroup S
      { toFun := fun n => AddQuot.mk S (0, n)
        map_zero' := rfl
        map_add' := fun _ _ => congrArg (AddQuot.mk S) (Prod.ext (add_zero 0).symm rfl) }
    map_act := fun p _ => congrArg (AddQuot.mk S) (Prod.ext (act_zero X p.1.1).symm rfl) }

private lemma grpModStar_isPullback {X Y W : GrpModObj.{u}}
    (f : GrpModStarHom X W) (g : GrpModStarHom Y W) :
    IsPullback grpModStarCat.{u} f g (grpModStar_pb1 f g) (grpModStar_pb2 f g) := by
  let _ : AddCommGroup (X.M × Y.M) := prodAddCommGroup X.M Y.M
  let S := grpModStar_pbSubPred f g
  refine ⟨grpModStarHom_ext (fun p => p.2) (fun w => by
    apply Quotient.sound
    exact ⟨w, by show f.f w - 0 = f.f w; rw [my_sub_zero],
      by show 0 - g.f w = -g.f w; rw [sub_eq_add_neg, zero_add]⟩), ?_⟩
  intro (T : GrpModObj.{u}) a b hab
  have hφ : ∀ t, f.φ (a.φ t) = g.φ (b.φ t) :=
    fun t => congrArg (fun h : GrpModStarHom T W => h.φ t) hab
  have hf : ∀ w, a.f (f.f w) = b.f (g.f w) :=
    fun w => congrArg (fun h : GrpModStarHom T W => h.f w) hab
  let sumHom : X.M × Y.M →+ T.M :=
    { toFun := fun q => a.f q.1 + b.f q.2
      map_zero' := by show a.f 0 + b.f 0 = 0; rw [map_zero, map_zero, add_zero]
      map_add' := fun q₁ q₂ => by
        show a.f (q₁.1 + q₂.1) + b.f (q₁.2 + q₂.2) =
          (a.f q₁.1 + b.f q₁.2) + (a.f q₂.1 + b.f q₂.2)
        rw [map_add, map_add, add_assoc, ← add_assoc (a.f q₂.1), add_comm (a.f q₂.1) (b.f q₁.2), add_assoc (b.f q₁.2), ← add_assoc] }
  have hsum_vanish : ∀ q, S.pred q → sumHom q = 0 := by
    rintro q ⟨w, hw1, hw2⟩
    show a.f q.1 + b.f q.2 = 0
    rw [hw1, hw2, map_neg, hf w, add_neg_cancel]
  let uf := AddQuot.liftHom S sumHom hsum_vanish
  refine ⟨⟨{ φ := mkMonoidHom (fun t => ⟨(a.φ t, b.φ t), hφ t⟩) (Subtype.ext (Prod.ext a.φ.map_one b.φ.map_one)) (fun t₁ t₂ => Subtype.ext (Prod.ext (a.φ.map_mul t₁ t₂) (b.φ.map_mul t₁ t₂)))
             f := uf
             map_act := fun t x => Quotient.inductionOn x (fun q => by
               show a.f (X.act (a.φ t) q.1) + b.f (Y.act (b.φ t) q.2) =
                 T.act t (a.f q.1 + b.f q.2)
               rw [a.map_act, b.map_act, T.act_add]) },
           grpModStarHom_ext (fun _ => rfl) (fun m => by
             show a.f m + b.f 0 = a.f m; rw [map_zero, add_zero]),
           grpModStarHom_ext (fun _ => rfl) (fun n => by
             show a.f 0 + b.f n = b.f n; rw [map_zero, zero_add])⟩, ?_⟩
  intro (u₁ : GrpModStarHom T (grpModStar_pbObj f g)) (u₂ : GrpModStarHom T (grpModStar_pbObj f g)) h1a h1b h2a h2b
  apply grpModStarHom_ext
  · intro t
    apply Subtype.ext; apply Prod.ext
    · exact congrArg (fun h : GrpModStarHom T X => h.φ t) (h1a.trans h2a.symm)
    · exact congrArg (fun h : GrpModStarHom T Y => h.φ t) (h1b.trans h2b.symm)
  · intro x
    refine Quotient.inductionOn x (fun q => ?_)
    have hq : (AddQuot.mk S q : (grpModStar_pbObj f g).M) =
        (grpModStar_pb1 f g).f q.1 + (grpModStar_pb2 f g).f q.2 :=
      congrArg (AddQuot.mk S) (Prod.ext (add_zero q.1).symm (zero_add q.2).symm)
    have e1 : u₁.f ((grpModStar_pb1 f g).f q.1) = u₂.f ((grpModStar_pb1 f g).f q.1) :=
      congrArg (fun h : GrpModStarHom T X => h.f q.1) (h1a.trans h2a.symm)
    have e2 : u₁.f ((grpModStar_pb2 f g).f q.2) = u₂.f ((grpModStar_pb2 f g).f q.2) :=
      congrArg (fun h : GrpModStarHom T Y => h.f q.2) (h1b.trans h2b.symm)
    show u₁.f (AddQuot.mk S q) = u₂.f (AddQuot.mk S q)
    rw [hq, u₁.f.map_add, u₂.f.map_add, e1, e2]

private def grpModStar_kerSubPred {E B : GrpModObj.{u}} (p : GrpModStarHom E B) :
    AddSubPred E.M where
  pred m := ∃ n : B.M, p.f n = m
  zero_mem := ⟨0, map_zero _⟩
  add_mem := fun ⟨n₁, h1⟩ ⟨n₂, h2⟩ => ⟨n₁ + n₂, by rw [map_add, h1, h2]⟩
  neg_mem := fun ⟨n, h⟩ => ⟨-n, by rw [map_neg, h]⟩

private def grpModStar_kerObj {E B : GrpModObj.{u}} (p : GrpModStarHom E B) : GrpModObj.{u} :=
  let S := grpModStar_kerSubPred p
  { G := { e : E.G // p.φ e = 1 }
    grp := subGroupInst (fun e => p.φ e = 1) (map_one _)
      (fun a b ha hb => by rw [map_mul, ha, hb, mul_one])
      (fun a ha => by rw [map_inv, ha, my_inv_one])
    M := AddQuot S
    mod := AddQuot.addCommGroup S
    act := fun e => Quotient.lift (fun m => AddQuot.mk S (E.act e.1 m)) (fun m₁ m₂ ⟨n, hn⟩ => by
      apply Quotient.sound
      refine ⟨n, ?_⟩
      show p.f n = E.act e.1 m₁ - E.act e.1 m₂
      rw [← act_sub, ← hn, ← p.map_act, e.2, B.act_one])
    act_one := fun x => Quotient.inductionOn x (fun m => congrArg (AddQuot.mk S) (E.act_one m))
    act_mul := fun e₁ e₂ x => Quotient.inductionOn x (fun m =>
      congrArg (AddQuot.mk S) (E.act_mul e₁.1 e₂.1 m))
    act_add := fun e x₁ x₂ => Quotient.inductionOn₂ x₁ x₂ (fun m₁ m₂ =>
      congrArg (AddQuot.mk S) (E.act_add e.1 m₁ m₂)) }

private def grpModStar_kerHom {E B : GrpModObj.{u}} (p : GrpModStarHom E B) :
    GrpModStarHom (grpModStar_kerObj p) E where
  φ := mkMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  f := AddQuot.mkHom (grpModStar_kerSubPred p)
  map_act _ _ := rfl

private lemma grpModStar_isKernel {E B : GrpModObj.{u}} (p : GrpModStarHom E B) :
    IsKernel grpModStarCat.{u} zeroObj p (grpModStar_kerHom p) := by
  let S := grpModStar_kerSubPred p
  refine ⟨(grpModStar_isZeroMorph_iff _).mpr ⟨fun e => e.2, fun n =>
    Quotient.sound ⟨n, by show p.f n = p.f n - 0; rw [my_sub_zero]⟩⟩, ?_⟩
  intro (W : GrpModObj.{u}) h hh
  obtain ⟨hφ, hf⟩ := (grpModStar_isZeroMorph_iff _).mp hh
  let uf := AddQuot.liftHom S h.f (fun m ⟨n, hn⟩ => by rw [← hn]; exact hf n)
  refine ⟨⟨{ φ := mkMonoidHom (fun w => ⟨h.φ w, hφ w⟩) (Subtype.ext h.φ.map_one) (fun w₁ w₂ => Subtype.ext (h.φ.map_mul w₁ w₂))
             f := uf
             map_act := fun w x => Quotient.inductionOn x (fun m => h.map_act w m) },
           grpModStarHom_ext (fun _ => rfl) (fun _ => rfl)⟩, ?_⟩
  intro u₁ u₂ h1 h2
  apply grpModStarHom_ext
  · intro w; exact Subtype.ext (congrArg (fun a : GrpModStarHom W E => a.φ w) (h1.trans h2.symm))
  · intro x
    refine Quotient.inductionOn x (fun m =>
      congrArg (fun a : GrpModStarHom W E => a.f m) (h1.trans h2.symm))

private lemma grpModStar_isIso_iff {X Y : GrpModObj.{u}} (α : GrpModStarHom X Y) :
    IsIso grpModStarCat.{u} α ↔ Function.Bijective α.φ ∧ Function.Bijective α.f := by
  constructor
  · rintro ⟨β, hαβ, hβα⟩
    refine ⟨⟨fun x₁ x₂ h => ?_, fun y => ⟨β.φ y, ?_⟩⟩,
            ⟨fun n₁ n₂ h => ?_, fun m => ⟨β.f m, ?_⟩⟩⟩
    · have e1 := congrArg (fun a : GrpModStarHom X X => a.φ x₁) hαβ
      have e2 := congrArg (fun a : GrpModStarHom X X => a.φ x₂) hαβ
      change β.φ (α.φ x₁) = x₁ at e1
      change β.φ (α.φ x₂) = x₂ at e2
      rw [← e1, ← e2, h]
    · exact congrArg (fun a : GrpModStarHom Y Y => a.φ y) hβα
    · have e1 := congrArg (fun a : GrpModStarHom Y Y => a.f n₁) hβα
      have e2 := congrArg (fun a : GrpModStarHom Y Y => a.f n₂) hβα
      change β.f (α.f n₁) = n₁ at e1
      change β.f (α.f n₂) = n₂ at e2
      rw [← e1, ← e2, h]
    · exact congrArg (fun a : GrpModStarHom X X => a.f m) hαβ
  · rintro ⟨⟨hφi, hφs⟩, ⟨hfi, hfs⟩⟩
    let φinv := invMonoidHom α.φ hφi hφs
    let finv := invAddMonoidHom α.f hfi hfs
    have hφr : ∀ y, α.φ (φinv y) = y := fun y => Classical.choose_spec (hφs y)
    have hφl : ∀ x, φinv (α.φ x) = x := fun x => hφi (hφr (α.φ x))
    have hfr : ∀ m, α.f (finv m) = m := fun m => Classical.choose_spec (hfs m)
    have hfl : ∀ n, finv (α.f n) = n := fun n => hfi (hfr (α.f n))
    refine ⟨{ φ := φinv
              f := finv
              map_act := fun g m => hfi (by rw [hfr, ← hφr g, α.map_act, hfr, hφl]) },
            grpModStarHom_ext hφl hfr, grpModStarHom_ext hφr hfl⟩

private lemma grpModStar_ss5l : SatisfiesSplitShortFiveLemma grpModStarCat.{u} zeroObj := by
  intro (K : GrpModObj.{u}) (E : GrpModObj.{u}) (B : GrpModObj.{u}) (K' : GrpModObj.{u}) (E' : GrpModObj.{u}) (B' : GrpModObj.{u}) (k : GrpModStarHom K E) (p : GrpModStarHom E B) (s : GrpModStarHom B E) (k' : GrpModStarHom K' E') (p' : GrpModStarHom E' B') (s' : GrpModStarHom B' E') (α : GrpModStarHom K K') (β : GrpModStarHom E E') (γ : GrpModStarHom B B') hk hsp hk' hsp' h1 h2 h3 hα hγ
  obtain ⟨u, hu, huk⟩ := kernel_iso grpModStarCat.{u} hk (grpModStar_isKernel p)
  obtain ⟨u', hu', huk'⟩ := kernel_iso grpModStarCat.{u} hk' (grpModStar_isKernel p')
  rcases hu with ⟨uinv, hu1, hu2⟩
  let α₀ : GrpModStarHom (grpModStar_kerObj p) (grpModStar_kerObj p') :=
    grpModStarCat.comp uinv (grpModStarCat.comp α u')
  have hα₀ : IsIso grpModStarCat.{u} α₀ := by
    rcases hα with ⟨αinv, hα1, hα2⟩
    rcases hu' with ⟨u'inv, hu'1, hu'2⟩
    refine ⟨grpModStarCat.comp u'inv (grpModStarCat.comp αinv u), ?_, ?_⟩
    · apply grpModStarHom_ext
      · intro x
        change u.φ (αinv.φ (u'inv.φ (u'.φ (α.φ (uinv.φ x))))) = x
        have e1 : ∀ z, u'inv.φ (u'.φ z) = z := fun z => congrArg (fun a : GrpModStarHom K' K' => a.φ z) hu'1
        have e2 : ∀ z, αinv.φ (α.φ z) = z := fun z => congrArg (fun a : GrpModStarHom K K => a.φ z) hα1
        have e3 : ∀ z, u.φ (uinv.φ z) = z := fun z => congrArg (fun a : GrpModStarHom (grpModStar_kerObj p) (grpModStar_kerObj p) => a.φ z) hu2
        rw [e1, e2, e3]
      · intro m
        change uinv.f (α.f (u'.f (u'inv.f (αinv.f (u.f m))))) = m
        have e1 : ∀ z, u'.f (u'inv.f z) = z := fun z => congrArg (fun a : GrpModStarHom K' K' => a.f z) hu'1
        have e2 : ∀ z, α.f (αinv.f z) = z := fun z => congrArg (fun a : GrpModStarHom K K => a.f z) hα1
        have e3 : ∀ z, uinv.f (u.f z) = z := fun z => congrArg (fun a : GrpModStarHom (grpModStar_kerObj p) (grpModStar_kerObj p) => a.f z) hu2
        rw [e1, e2, e3]
    · apply grpModStarHom_ext
      · intro x
        change u'.φ (α.φ (uinv.φ (u.φ (αinv.φ (u'inv.φ x))))) = x
        have e1 : ∀ z, uinv.φ (u.φ z) = z := fun z => congrArg (fun a : GrpModStarHom K K => a.φ z) hu1
        have e2 : ∀ z, α.φ (αinv.φ z) = z := fun z => congrArg (fun a : GrpModStarHom K' K' => a.φ z) hα2
        have e3 : ∀ z, u'.φ (u'inv.φ z) = z := fun z => congrArg (fun a : GrpModStarHom (grpModStar_kerObj p') (grpModStar_kerObj p') => a.φ z) hu'2
        rw [e1, e2, e3]
      · intro m
        change u'inv.f (αinv.f (u.f (uinv.f (α.f (u'.f m))))) = m
        have e1 : ∀ z, u.f (uinv.f z) = z := fun z => congrArg (fun a : GrpModStarHom K K => a.f z) hu1
        have e2 : ∀ z, αinv.f (α.f z) = z := fun z => congrArg (fun a : GrpModStarHom K' K' => a.f z) hα2
        have e3 : ∀ z, u'inv.f (u'.f z) = z := fun z => congrArg (fun a : GrpModStarHom (grpModStar_kerObj p') (grpModStar_kerObj p') => a.f z) hu'2
        rw [e1, e2, e3]
  have h1₀ : grpModStarCat.comp (grpModStar_kerHom p) β =
      grpModStarCat.comp α₀ (grpModStar_kerHom p') := by
    apply grpModStarHom_ext
    · intro x
      have eu : (grpModStar_kerHom p).φ (u.φ (uinv.φ x)) = k.φ (uinv.φ x) :=
        congrArg (fun a : GrpModStarHom K E => a.φ (uinv.φ x)) huk
      have eu2 : u.φ (uinv.φ x) = x :=
        congrArg (fun a : GrpModStarHom (grpModStar_kerObj p) (grpModStar_kerObj p) => a.φ x) hu2
      have eh1 : β.φ (k.φ (uinv.φ x)) = k'.φ (α.φ (uinv.φ x)) :=
        congrArg (fun a : GrpModStarHom K E' => a.φ (uinv.φ x)) h1
      have eu' : (grpModStar_kerHom p').φ (u'.φ (α.φ (uinv.φ x))) = k'.φ (α.φ (uinv.φ x)) :=
        congrArg (fun a : GrpModStarHom K' E' => a.φ (α.φ (uinv.φ x))) huk'
      show β.φ ((grpModStar_kerHom p).φ x) = (grpModStar_kerHom p').φ (u'.φ (α.φ (uinv.φ x)))
      calc β.φ ((grpModStar_kerHom p).φ x)
          = β.φ ((grpModStar_kerHom p).φ (u.φ (uinv.φ x))) := by rw [eu2]
        _ = β.φ (k.φ (uinv.φ x)) := by rw [eu]
        _ = k'.φ (α.φ (uinv.φ x)) := eh1
        _ = (grpModStar_kerHom p').φ (u'.φ (α.φ (uinv.φ x))) := eu'.symm
    · intro m'
      have eu' : u'.f ((grpModStar_kerHom p').f m') = k'.f m' :=
        congrArg (fun a : GrpModStarHom K' E' => a.f m') huk'
      have eh1 : k.f (β.f m') = α.f (k'.f m') :=
        congrArg (fun a : GrpModStarHom K E' => a.f m') h1
      have eu : u.f ((grpModStar_kerHom p).f (β.f m')) = k.f (β.f m') :=
        congrArg (fun a : GrpModStarHom K E => a.f (β.f m')) huk
      have eu2 : uinv.f (u.f ((grpModStar_kerHom p).f (β.f m'))) = (grpModStar_kerHom p).f (β.f m') :=
        congrArg (fun a : GrpModStarHom (grpModStar_kerObj p) (grpModStar_kerObj p) => a.f ((grpModStar_kerHom p).f (β.f m'))) hu2
      change (grpModStar_kerHom p).f (β.f m') = uinv.f (α.f (u'.f ((grpModStar_kerHom p').f m')))
      rw [eu', ← eh1, ← eu, eu2]
  obtain ⟨⟨hαφi, hαφs⟩, ⟨hαfi, hαfs⟩⟩ := (grpModStar_isIso_iff α₀).mp hα₀
  obtain ⟨⟨hγφi, hγφs⟩, ⟨hγfi, hγfs⟩⟩ := (grpModStar_isIso_iff γ).mp hγ
  have hsp_φ : ∀ b, p.φ (s.φ b) = b := fun b => congrArg (fun a : GrpModStarHom B B => a.φ b) hsp
  have hsp'_φ : ∀ b', p'.φ (s'.φ b') = b' :=
    fun b' => congrArg (fun a : GrpModStarHom B' B' => a.φ b') hsp'
  have hsp'_f : ∀ n', s'.f (p'.f n') = n' :=
    fun n' => congrArg (fun a : GrpModStarHom B' B' => a.f n') hsp'
  have h1_φ : ∀ x : (grpModStar_kerObj p).G, β.φ x.1 = (α₀.φ x).1 :=
    fun x => congrArg (fun a : GrpModStarHom _ E' => a.φ x) h1₀
  have h1_f : ∀ m' : E'.M, (grpModStar_kerHom p).f (β.f m') = α₀.f ((grpModStar_kerHom p').f m') :=
    fun m' => congrArg (fun a : GrpModStarHom _ E' => a.f m') h1₀
  have h2_φ : ∀ e, p'.φ (β.φ e) = γ.φ (p.φ e) :=
    fun e => congrArg (fun a : GrpModStarHom E B' => a.φ e) h2
  have h2_f : ∀ n', β.f (p'.f n') = p.f (γ.f n') :=
    fun n' => congrArg (fun a : GrpModStarHom E B' => a.f n') h2
  have h3_φ : ∀ b, β.φ (s.φ b) = s'.φ (γ.φ b) :=
    fun b => congrArg (fun a : GrpModStarHom B E' => a.φ b) h3
  have h3_f : ∀ m', s.f (β.f m') = γ.f (s'.f m') :=
    fun m' => congrArg (fun a : GrpModStarHom B E' => a.f m') h3
  apply (grpModStar_isIso_iff β).mpr
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e₁ e₂ heq
    have hpe : p.φ e₁ = p.φ e₂ := hγφi (by rw [← h2_φ, ← h2_φ, heq])
    have hkmem : p.φ (e₁ * e₂⁻¹) = 1 := by rw [map_mul, map_inv, hpe, mul_inv_cancel]
    have hβk : (α₀.φ ⟨e₁ * e₂⁻¹, hkmem⟩).1 = 1 :=
      (h1_φ ⟨e₁ * e₂⁻¹, hkmem⟩).symm.trans (by rw [map_mul, map_inv, heq, mul_inv_cancel])
    have hkeq : (⟨e₁ * e₂⁻¹, hkmem⟩ : (grpModStar_kerObj p).G) = ⟨1, map_one _⟩ := by
      apply hαφi
      apply Subtype.ext
      have h1' : (α₀.φ ⟨1, map_one _⟩).1 = 1 := congrArg Subtype.val (map_one α₀.φ)
      exact hβk.trans h1'.symm
    have hmul1 : e₁ * e₂⁻¹ = 1 := congrArg Subtype.val hkeq
    calc e₁ = (e₁ * e₂⁻¹) * e₂ := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = 1 * e₂ := by rw [hmul1]
      _ = e₂ := one_mul e₂
  · intro e'
    obtain ⟨b, hb⟩ := hγφs (p'.φ e')
    have hk'mem : p'.φ (e' * (s'.φ (p'.φ e'))⁻¹) = 1 := by
      rw [map_mul, map_inv, hsp'_φ, mul_inv_cancel]
    obtain ⟨x, hx⟩ := hαφs ⟨e' * (s'.φ (p'.φ e'))⁻¹, hk'mem⟩
    refine ⟨x.1 * s.φ b, ?_⟩
    rw [map_mul, h1_φ, hx, h3_φ, hb, inv_mul_cancel_right]
  · intro m₁' m₂' heq
    have hdiff : β.f (m₁' - m₂') = 0 := by rw [map_sub, heq, sub_self]
    have hs0 : s'.f (m₁' - m₂') = 0 := hγfi (by rw [← h3_f, hdiff, map_zero, map_zero])
    have hk0 : (grpModStar_kerHom p').f (m₁' - m₂') = 0 := hαfi (by
      rw [← h1_f, hdiff, map_zero, map_zero])
    have hmem : (grpModStar_kerSubPred p').pred ((m₁' - m₂') - 0) :=
      AddQuot.eq_iff.mp hk0
    rw [my_sub_zero] at hmem
    rcases hmem with ⟨n', hn'⟩
    have hn'0 : n' = 0 := by rw [← hsp'_f n', hn', hs0]
    rw [hn'0, map_zero] at hn'
    exact my_eq_of_sub_eq_zero hn'.symm
  · intro m
    obtain ⟨x', hx'⟩ := hαfs ((grpModStar_kerHom p).f m)
    obtain ⟨m₁', rfl⟩ := Quotient.exists_rep x'
    have hk0 : (grpModStar_kerHom p).f (m - β.f m₁') = 0 := by
      rw [map_sub, h1_f]
      change (grpModStar_kerHom p).f m - α₀.f (Quotient.mk _ m₁') = 0
      rw [hx', sub_self]
    have hmem : (grpModStar_kerSubPred p).pred ((m - β.f m₁') - 0) :=
      AddQuot.eq_iff.mp hk0
    rw [my_sub_zero] at hmem
    rcases hmem with ⟨n, hn⟩
    obtain ⟨n', hn'⟩ := hγfs n
    refine ⟨m₁' + p'.f n', ?_⟩
    rw [map_add, h2_f, hn', hn, my_add_sub_cancel]

private lemma grpModStar_isRegularEpi_of_surj_inj {X Y : GrpModObj.{u}}
    (e : GrpModStarHom X Y) (hφs : Function.Surjective e.φ) (hfi : Function.Injective e.f) :
    IsRegularEpi grpModStarCat.{u} e := by
  let _ : AddCommGroup (X.M × X.M) := prodAddCommGroup X.M X.M
  let S := grpModStar_pbSubPred e e
  refine ⟨grpModStar_pbObj e e, grpModStar_pb1 e e, grpModStar_pb2 e e,
    grpModStar_isPullback e e, ?_⟩
  refine ⟨(grpModStar_isPullback e e).1, ?_⟩
  intro (W : GrpModObj.{u}) h hh
  have hφ_wd : ∀ g₁ g₂, e.φ g₁ = e.φ g₂ → h.φ g₁ = h.φ g₂ := fun g₁ g₂ heq =>
    congrArg (fun a : GrpModStarHom (grpModStar_pbObj e e) W => a.φ ⟨(g₁, g₂), heq⟩) hh
  have hf_im : ∀ w : W.M, ∃ y : Y.M, e.f y = h.f w := by
    intro w
    have heq := congrArg (fun a : GrpModStarHom (grpModStar_pbObj e e) W => a.f w) hh
    change AddQuot.mk S (h.f w, 0) = AddQuot.mk S (0, h.f w) at heq
    have hmem : S.pred ((h.f w, 0) - (0, h.f w)) := AddQuot.eq_iff.mp heq
    rcases hmem with ⟨y, hy1, _⟩
    change h.f w - 0 = e.f y at hy1
    rw [my_sub_zero] at hy1
    exact ⟨y, hy1.symm⟩
  let tφ : Y.G →* W.G :=
    { toFun := fun y => h.φ (Classical.choose (hφs y))
      map_one' := by
        rw [hφ_wd _ 1 (by rw [Classical.choose_spec (hφs 1), map_one]), map_one]
      map_mul' := fun y₁ y₂ => by
        have hspec : e.φ (Classical.choose (hφs (y₁ * y₂))) =
            e.φ (Classical.choose (hφs y₁) * Classical.choose (hφs y₂)) := by
          rw [Classical.choose_spec (hφs (y₁ * y₂)), map_mul,
            Classical.choose_spec (hφs y₁), Classical.choose_spec (hφs y₂)]
        rw [hφ_wd _ _ hspec, map_mul] }
  let tf : W.M →+ Y.M :=
    { toFun := fun w => Classical.choose (hf_im w)
      map_zero' := hfi (by rw [Classical.choose_spec (hf_im 0), map_zero, map_zero])
      map_add' := fun w₁ w₂ => hfi (by
        have h12 := Classical.choose_spec (hf_im (w₁ + w₂))
        have h1 := Classical.choose_spec (hf_im w₁)
        have h2 := Classical.choose_spec (hf_im w₂)
        rw [h12, map_add, map_add, h1, h2]) }
  have htφ_e : ∀ g, tφ (e.φ g) = h.φ g :=
    fun g => hφ_wd _ g (Classical.choose_spec (hφs (e.φ g)))
  have htf_e : ∀ w, e.f (tf w) = h.f w :=
    fun w => Classical.choose_spec (hf_im w)
  refine ⟨⟨{ φ := tφ
             f := tf
             map_act := fun y w => by
               obtain ⟨g, rfl⟩ := hφs y
               apply hfi
               rw [htf_e, htφ_e, h.map_act, e.map_act, htf_e] },
           grpModStarHom_ext htφ_e htf_e⟩, ?_⟩
  intro t₁ t₂ h1 h2
  apply grpModStarHom_ext
  · intro y; obtain ⟨g, rfl⟩ := hφs y
    exact congrArg (fun a : GrpModStarHom X W => a.φ g) (h1.trans h2.symm)
  · intro w
    exact hfi (congrArg (fun a : GrpModStarHom X W => a.f w) (h1.trans h2.symm))

private noncomputable def grpModStar_imObj {X Y : GrpModObj.{u}}
    (f : GrpModStarHom X Y) : GrpModObj.{u} where
  G := { y : Y.G // ∃ x : X.G, f.φ x = y }
  grp := subGroupInst (fun y => ∃ x, f.φ x = y) ⟨1, map_one _⟩
    (fun _ _ ⟨x₁, h1⟩ ⟨x₂, h2⟩ => ⟨x₁ * x₂, by rw [map_mul, h1, h2]⟩)
    (fun _ ⟨x, hx⟩ => ⟨x⁻¹, by rw [map_inv, hx]⟩)
  M := { m : X.M // ∃ n : Y.M, f.f n = m }
  mod := subAddCommGroupInst (fun m => ∃ n, f.f n = m) ⟨0, map_zero _⟩
    (fun _ _ ⟨n₁, h1⟩ ⟨n₂, h2⟩ => ⟨n₁ + n₂, by rw [map_add, h1, h2]⟩)
    (fun _ ⟨n, hn⟩ => ⟨-n, by rw [map_neg, hn]⟩)
  act y m := ⟨X.act (Classical.choose y.2) m.1, by
    rcases m.2 with ⟨n, hn⟩
    refine ⟨Y.act y.1 n, ?_⟩
    have hy : f.φ (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
    rw [← hn, ← f.map_act, hy]⟩
  act_one m := Subtype.ext (by
    rcases m.2 with ⟨n, hn⟩
    have h1 : f.φ (Classical.choose (⟨1, map_one _⟩ : ∃ x : X.G, f.φ x = 1)) = 1 :=
      Classical.choose_spec (⟨1, map_one _⟩ : ∃ x : X.G, f.φ x = 1)
    show X.act (Classical.choose (⟨1, map_one _⟩ : ∃ x : X.G, f.φ x = 1)) m.1 = m.1
    rw [← hn, ← f.map_act, h1, Y.act_one])
  act_mul y₁ y₂ m := Subtype.ext (by
    rcases m.2 with ⟨n, hn⟩
    have hy₁ : f.φ (Classical.choose y₁.2) = y₁.1 := Classical.choose_spec y₁.2
    have hy₂ : f.φ (Classical.choose y₂.2) = y₂.1 := Classical.choose_spec y₂.2
    have hmul : ∃ x : X.G, f.φ x = y₁.1 * y₂.1 := by
      rcases y₁.2 with ⟨x₁, h1⟩; rcases y₂.2 with ⟨x₂, h2⟩
      exact ⟨x₁ * x₂, by rw [map_mul, h1, h2]⟩
    have hy₁₂ : f.φ (Classical.choose hmul) = y₁.1 * y₂.1 := Classical.choose_spec hmul
    show X.act (Classical.choose hmul) m.1 =
      X.act (Classical.choose y₁.2) (X.act (Classical.choose y₂.2) m.1)
    rw [← hn, ← f.map_act, ← f.map_act, ← f.map_act, hy₁₂, hy₁, hy₂, Y.act_mul])
  act_add y m₁ m₂ := Subtype.ext (X.act_add (Classical.choose y.2) m₁.1 m₂.1)

private noncomputable def grpModStar_imEpi {X Y : GrpModObj.{u}} (f : GrpModStarHom X Y) :
    GrpModStarHom X (grpModStar_imObj f) where
  φ := mkMonoidHom (fun x => ⟨f.φ x, ⟨x, rfl⟩⟩) (Subtype.ext f.φ.map_one) (fun x₁ x₂ => Subtype.ext (f.φ.map_mul x₁ x₂))
  f := mkAddMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  map_act x m := by
    rcases m.2 with ⟨n, hn⟩
    have hx : f.φ (Classical.choose (⟨x, rfl⟩ : ∃ x', f.φ x' = f.φ x)) = f.φ x :=
      Classical.choose_spec (⟨x, rfl⟩ : ∃ x', f.φ x' = f.φ x)
    show X.act (Classical.choose (⟨x, rfl⟩ : ∃ x', f.φ x' = f.φ x)) m.1 = X.act x m.1
    rw [← hn, ← f.map_act, ← f.map_act, hx]

private noncomputable def grpModStar_imMono {X Y : GrpModObj.{u}} (f : GrpModStarHom X Y) :
    GrpModStarHom (grpModStar_imObj f) Y where
  φ := mkMonoidHom (Subtype.val) (rfl) (fun _ _ => rfl)
  f := mkAddMonoidHom (fun n => ⟨f.f n, ⟨n, rfl⟩⟩) (Subtype.ext f.f.map_zero) (fun n₁ n₂ => Subtype.ext (f.f.map_add n₁ n₂))
  map_act y n := Subtype.ext (by
    have hy : f.φ (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
    show f.f (Y.act y.1 n) = X.act (Classical.choose y.2) (f.f n)
    rw [← f.map_act, hy])

private lemma grpModStar_imMono_isMono {X Y : GrpModObj.{u}} (f : GrpModStarHom X Y) :
    IsMono grpModStarCat.{u} (grpModStar_imMono f) := by
  intro (W : GrpModObj.{u}) a b hab
  apply grpModStarHom_ext
  · intro w; exact Subtype.ext (congrArg (fun h : GrpModStarHom W Y => h.φ w) hab)
  · intro m
    rcases m.2 with ⟨n, hn⟩
    have h1 : a.f ⟨f.f n, ⟨n, rfl⟩⟩ = b.f ⟨f.f n, ⟨n, rfl⟩⟩ :=
      congrArg (fun h : GrpModStarHom W Y => h.f n) hab
    have hm : (⟨f.f n, ⟨n, rfl⟩⟩ : (grpModStar_imObj f).M) = m := Subtype.ext hn
    rwa [hm] at h1

private lemma grpModStar_imEpi_isRegularEpi {X Y : GrpModObj.{u}} (f : GrpModStarHom X Y) :
    IsRegularEpi grpModStarCat.{u} (grpModStar_imEpi f) :=
  grpModStar_isRegularEpi_of_surj_inj (grpModStar_imEpi f)
    (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    (fun _ _ h => Subtype.ext h)

private lemma grpModStar_surj_inj_of_isRegularEpi {X Y : GrpModObj.{u}}
    {e : GrpModStarHom X Y} (he : IsRegularEpi grpModStarCat.{u} e) :
    Function.Surjective e.φ ∧ Function.Injective e.f := by
  have hiso : IsIso grpModStarCat.{u} (grpModStar_imMono e) :=
    regularEpi_factor_iso grpModStarCat.{u} (e' := grpModStar_imEpi e) he (grpModStar_imMono_isMono e)
      (grpModStarHom_ext (fun _ => rfl) (fun _ => rfl))
  obtain ⟨⟨_, hφs⟩, ⟨hfi, _⟩⟩ := (grpModStar_isIso_iff (grpModStar_imMono e)).mp hiso
  refine ⟨fun y => ?_, fun n₁ n₂ hn => ?_⟩
  · obtain ⟨⟨_, x, hx⟩, hy⟩ := hφs y
    exact ⟨x, hx.trans hy⟩
  · exact hfi (Subtype.ext hn)

private theorem grpModStar_isHomological : IsHomological grpModStarCat.{u} := by
  refine ⟨zeroObj, grpModStar_isZero,
    fun X Y => ⟨prodObj X Y, grpModStar_fst X Y, grpModStar_snd X Y, grpModStar_isProduct X Y⟩,
    fun f g => ⟨grpModStar_pbObj f g, grpModStar_pb1 f g, grpModStar_pb2 f g,
      grpModStar_isPullback f g⟩,
    grpModStar_ss5l,
    fun f => ⟨grpModStar_imObj f, grpModStar_imEpi f, grpModStar_imMono f,
      grpModStar_imEpi_isRegularEpi f, grpModStar_imMono_isMono f,
      grpModStarHom_ext (fun _ => rfl) (fun _ => rfl)⟩,
    ?_⟩
  intro (X : GrpModObj.{u}) (Y : GrpModObj.{u}) (W : GrpModObj.{u}) (P : GrpModObj.{u}) e g p₁ p₂ he hpb
  obtain ⟨hφs, hfi⟩ := grpModStar_surj_inj_of_isRegularEpi he
  obtain ⟨u, hu, _, hu2⟩ := pullback_iso grpModStarCat.{u} hpb (grpModStar_isPullback e g)
  rw [← hu2]
  apply regularEpi_of_iso_comp grpModStarCat.{u} hu
  apply grpModStar_isRegularEpi_of_surj_inj
  · intro y
    obtain ⟨x, hx⟩ := hφs (g.φ y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  · intro n₁ n₂ hn
    let _ : AddCommGroup (X.M × Y.M) := prodAddCommGroup X.M Y.M
    have hmem : (grpModStar_pbSubPred e g).pred ((0, n₁) - (0, n₂)) := AddQuot.eq_iff.mp hn
    rcases hmem with ⟨w, hw1, hw2⟩
    change (0 : X.M) - 0 = e.f w at hw1
    rw [sub_self] at hw1
    have hw0 : w = 0 := hfi (by rw [← hw1, map_zero])
    change n₁ - n₂ = -g.f w at hw2
    have hgw : g.f w = 0 := by rw [hw0, map_zero]
    rw [hgw, my_neg_zero] at hw2
    exact my_eq_of_sub_eq_zero hw2

end GrpModStarHomological

/-! ### Section 5: Failure of Preadditive Structure & Non-Normal Monomorphisms -/

section NonAbelianCounterexamples

private inductive Z3 : Type
  | z0 | z1 | z2
  deriving DecidableEq

private def z3Add : Z3 → Z3 → Z3
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def z3Neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def d3Mul (a b : Bool × Z3) : Bool × Z3 :=
  (xor a.1 b.1, if a.1 then z3Add a.2 (z3Neg b.2) else z3Add a.2 b.2)

private def d3One : Bool × Z3 := (false, Z3.z0)

private def d3Inv (a : Bool × Z3) : Bool × Z3 :=
  (a.1, if a.1 then a.2 else z3Neg a.2)

private lemma d3_assoc : ∀ a b c : Bool × Z3, d3Mul (d3Mul a b) c = d3Mul a (d3Mul b c) := by
  rintro ⟨ba, ka⟩ ⟨bb, kb⟩ ⟨bc, kc⟩
  cases ba <;> cases bb <;> cases bc <;> cases ka <;> cases kb <;> cases kc <;> rfl

private lemma d3_one_mul : ∀ a : Bool × Z3, d3Mul d3One a = a := by
  rintro ⟨ba, ka⟩; cases ba <;> cases ka <;> rfl

private lemma d3_mul_one : ∀ a : Bool × Z3, d3Mul a d3One = a := by
  rintro ⟨ba, ka⟩; cases ba <;> cases ka <;> rfl

private lemma d3_inv_mul : ∀ a : Bool × Z3, d3Mul (d3Inv a) a = d3One := by
  rintro ⟨ba, ka⟩; cases ba <;> cases ka <;> rfl

private def D3 : Type u := ULift.{u} (Bool × Z3)

private abbrev d3Group : Group D3.{u} where
  mul a b := ULift.up (d3Mul a.down b.down)
  one := ULift.up d3One
  inv a := ULift.up (d3Inv a.down)
  mul_assoc a b c := congrArg ULift.up (d3_assoc a.down b.down c.down)
  one_mul a := congrArg ULift.up (d3_one_mul a.down)
  mul_one a := congrArg ULift.up (d3_mul_one a.down)
  inv_mul_cancel a := congrArg ULift.up (d3_inv_mul a.down)

private def d3Obj : GrpModObj.{u} where
  G := D3.{u}
  grp := d3Group
  M := PUnit
  mod := punitAddCommGroup
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

private def H2 : Type u := ULift.{u} Bool

private abbrev h2Group : Group H2.{u} where
  mul a b := ULift.up (xor a.down b.down)
  one := ULift.up false
  inv a := a
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg ULift.up (by cases a <;> cases b <;> cases c <;> rfl)
  one_mul := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  mul_one := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  inv_mul_cancel := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)

private def h2Obj : GrpModObj.{u} where
  G := H2.{u}
  grp := h2Group
  M := PUnit
  mod := punitAddCommGroup
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

private lemma ulift_ext {α : Type} {x y : ULift.{u} α} (h : x.down = y.down) : x = y := by
  cases x; cases y; exact congrArg ULift.up h

private def h2InclPhi : h2Obj.{u}.G →* d3Obj.{u}.G where
  toFun b := ULift.up (b.down, Z3.z0)
  map_one' := rfl
  map_mul' := fun ⟨a⟩ ⟨b⟩ => congrArg ULift.up (by cases a <;> cases b <;> decide)

private def h2ConjPhi : h2Obj.{u}.G →* d3Obj.{u}.G where
  toFun b := ULift.up (b.down, if b.down then Z3.z2 else Z3.z0)
  map_one' := rfl
  map_mul' := fun ⟨a⟩ ⟨b⟩ => congrArg ULift.up (by cases a <;> cases b <;> decide)

private lemma not_preadditive_grpMod : ¬ HasPreadditiveStruct grpModCat.{u} := by
  rintro ⟨add, zero, hunit, hcomp⟩
  let X := d3Obj.{u}
  let P := prodObj X X
  let π₁ : grpModCat.{u}.Hom P X := grpMod_fst X X
  let π₂ : grpModCat.{u}.Hom P X := grpMod_snd X X
  let μ : grpModCat.{u}.Hom P X := add π₁ π₂
  obtain ⟨ι₁, hι1_1, hι1_2⟩ := (grpMod_isProduct X X (grpModCat.id X) (zero X X)).1
  obtain ⟨ι₂, hι2_1, hι2_2⟩ := (grpMod_isProduct X X (zero X X) (grpModCat.id X)).1
  have hμ1 : grpModCat.comp ι₁ μ = grpModCat.id X := by
    calc grpModCat.comp ι₁ μ = add (grpModCat.comp ι₁ π₁) (grpModCat.comp ι₁ π₂) :=
          (hcomp ι₁ π₁ π₂).1
      _ = add (grpModCat.id X) (zero X X) := by rw [hι1_1, hι1_2]
      _ = grpModCat.id X := (hunit (grpModCat.id X)).1
  have hμ2 : grpModCat.comp ι₂ μ = grpModCat.id X := by
    calc grpModCat.comp ι₂ μ = add (grpModCat.comp ι₂ π₁) (grpModCat.comp ι₂ π₂) :=
          (hcomp ι₂ π₁ π₂).1
      _ = add (zero X X) (grpModCat.id X) := by rw [hι2_1, hι2_2]
      _ = grpModCat.id X := (hunit (grpModCat.id X)).2
  have hzero_phi : ∀ g : X.G, (zero X X).φ g = 1 := by
    intro g
    obtain ⟨⟨a0⟩, _⟩ := grpMod_isZero.2 X
    obtain ⟨⟨b0⟩, _⟩ := grpMod_isZero.1 X
    have hb : grpModCat.comp a0 (zero zeroObj X) = zero X X := (hcomp a0 b0 b0).2
    have h0 : zero zeroObj X = b0 := (grpMod_isZero.1 X).2 _ _
    rw [← hb, h0]
    exact b0.φ.map_one
  have hι1_eq : ∀ g : X.G, ι₁.φ g = (g, 1) := fun g =>
    Prod.ext (congrArg (fun a : GrpModHom X X => a.φ g) hι1_1)
      ((congrArg (fun a : GrpModHom X X => a.φ g) hι1_2).trans (hzero_phi g))
  have hι2_eq : ∀ g : X.G, ι₂.φ g = (1, g) := fun g =>
    Prod.ext ((congrArg (fun a : GrpModHom X X => a.φ g) hι2_1).trans (hzero_phi g))
      (congrArg (fun a : GrpModHom X X => a.φ g) hι2_2)
  have hcomm : ∀ a b : X.G, a * b = b * a := by
    intro a b
    let pa : P.G := (a, 1)
    let pb : P.G := (1, b)
    have ha : μ.φ pa = a := by
      have hpa : ι₁.φ a = pa := hι1_eq a
      rw [← hpa]; exact congrArg (fun h : GrpModHom X X => h.φ a) hμ1
    have hb : μ.φ pb = b := by
      have hpb : ι₂.φ b = pb := hι2_eq b
      rw [← hpb]; exact congrArg (fun h : GrpModHom X X => h.φ b) hμ2
    have hp1 : pa * pb = (a, b) := Prod.ext (mul_one a) (one_mul b)
    have hp2 : pb * pa = (a, b) := Prod.ext (one_mul a) (mul_one b)
    calc a * b = μ.φ pa * μ.φ pb := by rw [ha, hb]
      _ = μ.φ (pa * pb) := (μ.φ.map_mul pa pb).symm
      _ = μ.φ (pb * pa) := by rw [hp1, hp2]
      _ = μ.φ pb * μ.φ pa := μ.φ.map_mul pb pa
      _ = b * a := by rw [ha, hb]
  have hcontra := hcomm (ULift.up (true, Z3.z0)) (ULift.up (false, Z3.z1))
  have hval := congrArg ULift.down hcontra
  exact absurd hval (by decide)

private lemma not_preadditive_grpModStar : ¬ HasPreadditiveStruct grpModStarCat.{u} := by
  rintro ⟨add, zero, hunit, hcomp⟩
  let X := d3Obj.{u}
  let P := prodObj X X
  let π₁ : grpModStarCat.{u}.Hom P X := grpModStar_fst X X
  let π₂ : grpModStarCat.{u}.Hom P X := grpModStar_snd X X
  let μ : grpModStarCat.{u}.Hom P X := add π₁ π₂
  obtain ⟨ι₁, hι1_1, hι1_2⟩ := (grpModStar_isProduct X X (grpModStarCat.id X) (zero X X)).1
  obtain ⟨ι₂, hι2_1, hι2_2⟩ := (grpModStar_isProduct X X (zero X X) (grpModStarCat.id X)).1
  have hμ1 : grpModStarCat.comp ι₁ μ = grpModStarCat.id X := by
    calc grpModStarCat.comp ι₁ μ = add (grpModStarCat.comp ι₁ π₁) (grpModStarCat.comp ι₁ π₂) :=
          (hcomp ι₁ π₁ π₂).1
      _ = add (grpModStarCat.id X) (zero X X) := by rw [hι1_1, hι1_2]
      _ = grpModStarCat.id X := (hunit (grpModStarCat.id X)).1
  have hμ2 : grpModStarCat.comp ι₂ μ = grpModStarCat.id X := by
    calc grpModStarCat.comp ι₂ μ = add (grpModStarCat.comp ι₂ π₁) (grpModStarCat.comp ι₂ π₂) :=
          (hcomp ι₂ π₁ π₂).1
      _ = add (zero X X) (grpModStarCat.id X) := by rw [hι2_1, hι2_2]
      _ = grpModStarCat.id X := (hunit (grpModStarCat.id X)).2
  have hzero_phi : ∀ g : X.G, (zero X X).φ g = 1 := by
    intro g
    obtain ⟨⟨a0⟩, _⟩ := grpModStar_isZero.2 X
    obtain ⟨⟨b0⟩, _⟩ := grpModStar_isZero.1 X
    have hb : grpModStarCat.comp a0 (zero zeroObj X) = zero X X := (hcomp a0 b0 b0).2
    have h0 : zero zeroObj X = b0 := (grpModStar_isZero.1 X).2 _ _
    rw [← hb, h0]
    exact b0.φ.map_one
  have hι1_eq : ∀ g : X.G, ι₁.φ g = (g, 1) := fun g =>
    Prod.ext (congrArg (fun a : GrpModStarHom X X => a.φ g) hι1_1)
      ((congrArg (fun a : GrpModStarHom X X => a.φ g) hι1_2).trans (hzero_phi g))
  have hι2_eq : ∀ g : X.G, ι₂.φ g = (1, g) := fun g =>
    Prod.ext ((congrArg (fun a : GrpModStarHom X X => a.φ g) hι2_1).trans (hzero_phi g))
      (congrArg (fun a : GrpModStarHom X X => a.φ g) hι2_2)
  have hcomm : ∀ a b : X.G, a * b = b * a := by
    intro a b
    let pa : P.G := (a, 1)
    let pb : P.G := (1, b)
    have ha : μ.φ pa = a := by
      have hpa : ι₁.φ a = pa := hι1_eq a
      rw [← hpa]; exact congrArg (fun h : GrpModStarHom X X => h.φ a) hμ1
    have hb : μ.φ pb = b := by
      have hpb : ι₂.φ b = pb := hι2_eq b
      rw [← hpb]; exact congrArg (fun h : GrpModStarHom X X => h.φ b) hμ2
    have hp1 : pa * pb = (a, b) := Prod.ext (mul_one a) (one_mul b)
    have hp2 : pb * pa = (a, b) := Prod.ext (one_mul a) (mul_one b)
    calc a * b = μ.φ pa * μ.φ pb := by rw [ha, hb]
      _ = μ.φ (pa * pb) := (μ.φ.map_mul pa pb).symm
      _ = μ.φ (pb * pa) := by rw [hp1, hp2]
      _ = μ.φ pb * μ.φ pa := μ.φ.map_mul pb pa
      _ = b * a := by rw [ha, hb]
  have hcontra := hcomm (ULift.up (true, Z3.z0)) (ULift.up (false, Z3.z1))
  have hval := congrArg ULift.down hcontra
  exact absurd hval (by decide)

private lemma grpMod_nonNormalMono :
    ∃ (X Y : GrpModObj.{u}) (m : grpModCat.{u}.Hom X Y),
      IsMono grpModCat.{u} m ∧
      ∀ Z : GrpModObj.{u}, IsZero grpModCat.{u} Z →
        ∀ (W : GrpModObj.{u}) (f : grpModCat.{u}.Hom Y W),
          ¬ IsKernel grpModCat.{u} Z f m := by
  let m : GrpModHom h2Obj.{u} d3Obj.{u} :=
    { φ := h2InclPhi
      f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
      map_act := fun _ _ => rfl }
  refine ⟨h2Obj, d3Obj, m, ?_, ?_⟩
  · intro (W : GrpModObj.{u}) a b hab
    apply grpModHom_ext
    · intro w
      have h := congrArg (fun h : GrpModHom W d3Obj => (h.φ w).down.1) hab
      exact ulift_ext h
    · intro _; rfl
  · intro Z hZ W f hker
    have hmf : (∀ b, f.φ (h2InclPhi b) = 1) :=
      ((grpMod_isZeroMorph_iff _).mp
        ((isZeroMorph_iff_of_isZero grpModCat.{u} hZ grpMod_isZero _).mp hker.1)).1
    let c : grpModCat.{u}.Hom h2Obj.{u} d3Obj.{u} :=
      { φ := h2ConjPhi
        f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
        map_act := fun _ _ => rfl }
    have hcf : IsZeroMorph grpModCat.{u} Z (grpModCat.comp c f) := by
      apply (isZeroMorph_iff_of_isZero grpModCat.{u} hZ grpMod_isZero _).mpr
      apply (grpMod_isZeroMorph_iff _).mpr
      refine ⟨fun b => ?_, fun _ => map_zero _⟩
      cases hb : b.down
      · have hb1 : h2ConjPhi b = 1 := by
          apply ulift_ext; show (b.down, if b.down then Z3.z2 else Z3.z0) = d3One; rw [hb]; rfl
        change f.φ (h2ConjPhi b) = 1
        rw [hb1, map_one]
      · let r : d3Obj.{u}.G := ULift.up (false, Z3.z1)
        have hconj : h2ConjPhi b = r * h2InclPhi (ULift.up true) * r⁻¹ := by
          apply ulift_ext
          show (b.down, if b.down then Z3.z2 else Z3.z0) =
            d3Mul (d3Mul (false, Z3.z1) (true, Z3.z0)) (d3Inv (false, Z3.z1))
          rw [hb]; decide
        change f.φ (h2ConjPhi b) = 1
        rw [hconj, map_mul, map_mul, map_inv, hmf (ULift.up true), mul_one, mul_inv_cancel]
    obtain ⟨u, hu⟩ := (hker.2 c hcf).1
    have hval := congrArg (fun h : GrpModHom h2Obj d3Obj => (h.φ (ULift.up true)).down.2) hu
    change Z3.z0 = Z3.z2 at hval
    exact absurd hval (by decide)

private lemma grpModStar_nonNormalMono :
    ∃ (X Y : GrpModObj.{u}) (m : grpModStarCat.{u}.Hom X Y),
      IsMono grpModStarCat.{u} m ∧
      ∀ Z : GrpModObj.{u}, IsZero grpModStarCat.{u} Z →
        ∀ (W : GrpModObj.{u}) (f : grpModStarCat.{u}.Hom Y W),
          ¬ IsKernel grpModStarCat.{u} Z f m := by
  let m : GrpModStarHom h2Obj.{u} d3Obj.{u} :=
    { φ := h2InclPhi
      f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
      map_act := fun _ _ => rfl }
  refine ⟨h2Obj, d3Obj, m, ?_, ?_⟩
  · intro (W : GrpModObj.{u}) a b hab
    apply grpModStarHom_ext
    · intro w
      have h := congrArg (fun h : GrpModStarHom W d3Obj => (h.φ w).down.1) hab
      exact ulift_ext h
    · intro n; cases n; show a.f (0 : h2Obj.M) = b.f (0 : h2Obj.M); rw [a.f.map_zero, b.f.map_zero]
  · intro Z hZ W f hker
    have hmf : (∀ b, f.φ (h2InclPhi b) = 1) :=
      ((grpModStar_isZeroMorph_iff _).mp
        ((isZeroMorph_iff_of_isZero grpModStarCat.{u} hZ grpModStar_isZero _).mp hker.1)).1
    let c : grpModStarCat.{u}.Hom h2Obj.{u} d3Obj.{u} :=
      { φ := h2ConjPhi
        f := mkAddMonoidHom (fun _ => PUnit.unit) (rfl) (fun _ _ => rfl)
        map_act := fun _ _ => rfl }
    have hcf : IsZeroMorph grpModStarCat.{u} Z (grpModStarCat.comp c f) := by
      apply (isZeroMorph_iff_of_isZero grpModStarCat.{u} hZ grpModStar_isZero _).mpr
      apply (grpModStar_isZeroMorph_iff _).mpr
      refine ⟨fun b => ?_, fun _ => rfl⟩
      cases hb : b.down
      · have hb1 : h2ConjPhi b = 1 := by
          apply ulift_ext; show (b.down, if b.down then Z3.z2 else Z3.z0) = d3One; rw [hb]; rfl
        change f.φ (h2ConjPhi b) = 1
        rw [hb1, map_one]
      · let r : d3Obj.{u}.G := ULift.up (false, Z3.z1)
        have hconj : h2ConjPhi b = r * h2InclPhi (ULift.up true) * r⁻¹ := by
          apply ulift_ext
          show (b.down, if b.down then Z3.z2 else Z3.z0) =
            d3Mul (d3Mul (false, Z3.z1) (true, Z3.z0)) (d3Inv (false, Z3.z1))
          rw [hb]; decide
        change f.φ (h2ConjPhi b) = 1
        rw [hconj, map_mul, map_mul, map_inv, hmf (ULift.up true), mul_one, mul_inv_cancel]
    obtain ⟨u, hu⟩ := (hker.2 c hcf).1
    have hval := congrArg (fun h : GrpModStarHom h2Obj d3Obj => (h.φ (ULift.up true)).down.2) hu
    change Z3.z0 = Z3.z2 at hval
    exact absurd hval (by decide)

end NonAbelianCounterexamples

end OMA.P_mo_435884

theorem OMA.solution : type_of% @OMA.S_mo_435884.main :=
  ⟨OMA.P_mo_435884.grpMod_isHomological,
   OMA.P_mo_435884.grpModStar_isHomological,
   OMA.P_mo_435884.not_preadditive_grpMod,
   OMA.P_mo_435884.not_preadditive_grpModStar,
   OMA.P_mo_435884.grpMod_nonNormalMono,
   OMA.P_mo_435884.grpModStar_nonNormalMono,
   ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
