import OMAStatements.S_mo_150272

/-
Crux. For every finite type I with decidable equality, every table
N : I → I → I → ℕ, every abelian monoidal preadditive category C with finite
biproducts, every family X : I → C of pairwise nonisomorphic simple objects,
and every family of isomorphisms X a ⊗ X b ≅ ⨁ (fun t : L a b => X t.1)
for all a b : I, the following obstruction holds. Here
L a b = Σ k : I, Fin (N a b k) and P a b c = Σ s : L a b, L s.1 c.

For all a b c d e x y v w : I and all
tx : Fin (N a b x), ty : Fin (N x c y), tl : Fin (N y d e),
tv : Fin (N c d v), tw : Fin (N b v w), tr : Fin (N a w e),
and tm : Fin (N x v e), the following four conditions together imply False.
  ∀ z : I, 0 < N b c z → N a z y = 0 ∨ N z d w = 0
  ∀ t : L x v, t.1 = e → t = ⟨e, tm⟩
  ∀ t : P x c d, t.2.1 = e → t = ⟨⟨y, ty⟩, ⟨e, tl⟩⟩
  ∀ t : P a b v, t.2.1 = e → t = ⟨⟨x, tx⟩, ⟨e, tm⟩⟩

The first condition makes the three-edge composite in the pentagon vanish
between the specified summands. The remaining conditions make the two-edge
composite a product of two nonzero endomorphisms of X e.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped BigOperators MonoidalCategory

namespace FusionPentagon

variable {I C : Type} [Fintype I] [DecidableEq I] [Category C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  (N : I → I → I → ℕ) (X : I → C)

abbrev Labels (a b : I) := Σ c : I, Fin (N a b c)

variable [HasFiniteBiproducts C]

structure Decomposition where
  iso : ∀ a b, X a ⊗ X b ≅ biproduct (fun t : Labels N a b => X t.1)
  simple : ∀ a, Simple (X a)
  distinct : ∀ a b, Nonempty (X a ≅ X b) → a = b

namespace Decomposition

variable {N X} (D : Decomposition N X)

private theorem tensor_naturality_left {A A' B C' Z : C} (f : A ⟶ A') (g : A' ⊗ (B ⊗ C') ⟶ Z) :
    ((f ⊗ₘ 𝟙 B) ⊗ₘ 𝟙 C') ≫ (α_ A' B C').hom ≫ g =
      (α_ A B C').hom ≫ (f ⊗ₘ 𝟙 (B ⊗ C')) ≫ g := by
  simpa only [tensorHom_id] using associator_naturality_left_assoc f B C' g

private theorem tensor_naturality_middle {A B B' C' Z : C} (f : B ⟶ B') (g : A ⊗ (B' ⊗ C') ⟶ Z) :
    ((𝟙 A ⊗ₘ f) ⊗ₘ 𝟙 C') ≫ (α_ A B' C').hom ≫ g =
      (α_ A B C').hom ≫ (𝟙 A ⊗ₘ (f ⊗ₘ 𝟙 C')) ≫ g := by
  simpa only [tensorHom_id, id_tensorHom] using associator_naturality_middle_assoc A f C' g

private theorem tensor_naturality_right {A B C' C'' Z : C} (f : C' ⟶ C'') (g : A ⊗ (B ⊗ C'') ⟶ Z) :
    (𝟙 (A ⊗ B) ⊗ₘ f) ≫ (α_ A B C'').hom ≫ g =
      (α_ A B C').hom ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ f)) ≫ g := by
  simpa only [id_tensorHom] using associator_naturality_right_assoc A B f g

noncomputable def inc (a b : I) (t : Labels N a b) : X t.1 ⟶ X a ⊗ X b :=
  biproduct.ι (fun s : Labels N a b => X s.1) t ≫ (D.iso a b).inv

noncomputable def prj (a b : I) (t : Labels N a b) : X a ⊗ X b ⟶ X t.1 :=
  (D.iso a b).hom ≫ biproduct.π (fun s : Labels N a b => X s.1) t

theorem inc_prj_self (a b : I) (t : Labels N a b) : D.inc a b t ≫ D.prj a b t = 𝟙 _ := by
  simp [inc, prj]

theorem total (a b : I) : ∑ t : Labels N a b, D.prj a b t ≫ D.inc a b t = 𝟙 _ := by
  simp only [inc, prj, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp_rw [← Category.assoc]
  rw [← Preadditive.sum_comp, biproduct.total]
  simp

include D in
theorem hom_simple_zero {a b : I} (hne : a ≠ b) (f : X a ⟶ X b) : f = 0 := by
  by_contra h
  letI := D.simple a
  letI := D.simple b
  letI := isIso_of_hom_simple h
  exact hne (D.distinct a b ⟨asIso f⟩)

include D in
theorem to_pair_zero {a b y : I} (h : N a b y = 0) (f : X y ⟶ X a ⊗ X b) : f = 0 := by
  rw [← Category.comp_id f, ← D.total a b, Preadditive.comp_sum, Finset.sum_eq_zero]
  intro t _
  have hne : y ≠ t.1 := by
    intro he
    obtain ⟨z,k⟩ := t
    dsimp at he
    subst z
    exact (Nat.not_lt_zero k.val) (h ▸ k.isLt)
  rw [← Category.assoc, D.hom_simple_zero hne (f ≫ D.prj a b t), zero_comp]

include D in
theorem from_pair_zero {a b y : I} (h : N a b y = 0) (f : X a ⊗ X b ⟶ X y) : f = 0 := by
  nth_rw 1 [← Category.id_comp f, ← D.total a b, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro t _
  have hne : t.1 ≠ y := by
    intro he
    obtain ⟨z,k⟩ := t
    dsimp at he
    subst z
    exact (Nat.not_lt_zero k.val) (h ▸ k.isLt)
  rw [Category.assoc, D.hom_simple_zero hne (D.inc a b t ≫ f), comp_zero]

include D in
theorem middle_zero {a b c d y w : I}
    (h : ∀ z : I, 0 < N b c z → N a z y = 0 ∨ N z d w = 0)
    (f : X y ⟶ X a ⊗ (X b ⊗ X c))
    (g : (X b ⊗ X c) ⊗ X d ⟶ X w) :
    (f ⊗ₘ 𝟙 (X d)) ≫ (α_ (X a) (X b ⊗ X c) (X d)).hom ≫ (𝟙 (X a) ⊗ₘ g) = 0 := by
  have hterm (t : Labels N b c) :
      (f ⊗ₘ 𝟙 (X d)) ≫
      ((𝟙 (X a) ⊗ₘ (D.prj b c t ≫ D.inc b c t)) ⊗ₘ 𝟙 (X d)) ≫
      (α_ (X a) (X b ⊗ X c) (X d)).hom ≫ (𝟙 (X a) ⊗ₘ g) = 0 := by
    rw [id_tensor_comp, comp_tensor_id]
    simp only [Category.assoc]
    rw [tensor_naturality_middle, ← comp_tensor_id_assoc, ← id_tensor_comp]
    rcases h t.1 (Nat.zero_lt_of_lt t.2.isLt) with hy | hw
    · rw [D.to_pair_zero hy (f ≫ (𝟙 (X a) ⊗ₘ D.prj b c t)), tensorHom_id,
        MonoidalPreadditive.zero_whiskerRight, zero_comp]
    · simp only [D.from_pair_zero hw ((D.inc b c t ⊗ₘ 𝟙 (X d)) ≫ g), id_tensorHom,
        MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  have heq :=
    congrArg (fun k : X b ⊗ X c ⟶ X b ⊗ X c =>
      (f ⊗ₘ 𝟙 (X d)) ≫ ((𝟙 (X a) ⊗ₘ k) ⊗ₘ 𝟙 (X d)) ≫
      (α_ (X a) (X b ⊗ X c) (X d)).hom ≫ (𝟙 (X a) ⊗ₘ g)) (D.total b c)
  change (_ ≫ ((𝟙 (X a) ⊗ₘ (∑ t : Labels N b c, D.prj b c t ≫ D.inc b c t)) ⊗ₘ 𝟙 (X d)) ≫ _ ≫ _) =
    (_ ≫ ((𝟙 (X a) ⊗ₘ 𝟙 (X b ⊗ X c)) ⊗ₘ 𝟙 (X d)) ≫ _ ≫ _) at heq
  rw [tensor_sum, sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum] at heq
  simp only [hterm, Finset.sum_const_zero, id_tensorHom_id, Category.id_comp] at heq
  exact heq.symm

abbrev LeftLabels (a b c : I) := Σ t : Labels N a b, Labels N t.1 c
abbrev RightLabels (a b c : I) := Σ t : Labels N b c, Labels N a t.1

noncomputable def leftInc {a b c : I} (l : LeftLabels (N := N) a b c) :
    X l.2.1 ⟶ (X a ⊗ X b) ⊗ X c :=
  D.inc l.1.1 c l.2 ≫ (D.inc a b l.1 ⊗ₘ 𝟙 (X c))

noncomputable def leftPrj {a b c : I} (l : LeftLabels (N := N) a b c) :
    (X a ⊗ X b) ⊗ X c ⟶ X l.2.1 :=
  (D.prj a b l.1 ⊗ₘ 𝟙 (X c)) ≫ D.prj l.1.1 c l.2

noncomputable def rightInc {a b c : I} (r : RightLabels (N := N) a b c) :
    X r.2.1 ⟶ X a ⊗ (X b ⊗ X c) :=
  D.inc a r.1.1 r.2 ≫ (𝟙 (X a) ⊗ₘ D.inc b c r.1)

noncomputable def rightPrj {a b c : I} (r : RightLabels (N := N) a b c) :
    X a ⊗ (X b ⊗ X c) ⟶ X r.2.1 :=
  (𝟙 (X a) ⊗ₘ D.prj b c r.1) ≫ D.prj a r.1.1 r.2

theorem right_split {a b c : I} (r : RightLabels (N := N) a b c) :
    D.rightInc r ≫ D.rightPrj r = 𝟙 _ := by
  simp only [rightInc, rightPrj, Category.assoc]
  rw [← id_tensor_comp_assoc, inc_prj_self, id_tensorHom_id, Category.id_comp, inc_prj_self]

theorem left_total (a b c : I) :
    ∑ l : LeftLabels (N := N) a b c, D.leftPrj l ≫ D.leftInc l = 𝟙 _ := by
  rw [Fintype.sum_sigma]
  have h (t : Labels N a b) :
      (∑ s : Labels N t.1 c, D.leftPrj ⟨t,s⟩ ≫ D.leftInc ⟨t,s⟩) =
      (D.prj a b t ≫ D.inc a b t) ⊗ₘ 𝟙 (X c) := by
    simp only [leftPrj, leftInc, Category.assoc]
    simp_rw [← Category.assoc (D.prj t.1 c _) (D.inc t.1 c _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, D.total, Category.id_comp, ← comp_tensor_id]
  simp_rw [h]
  rw [← sum_tensor, D.total, id_tensorHom_id]

theorem pair_factor {a b : I} (s : Labels N a b)
    (unique : ∀ t : Labels N a b, t.1 = s.1 → t = s)
    (f : X s.1 ⟶ X a ⊗ X b) :
    f = (f ≫ D.prj a b s) ≫ D.inc a b s := by
  calc
    f = f ≫ ∑ t : Labels N a b, D.prj a b t ≫ D.inc a b t := by rw [D.total, Category.comp_id]
    _ = ∑ t : Labels N a b, f ≫ D.prj a b t ≫ D.inc a b t := Preadditive.comp_sum _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single s]
      · rw [Category.assoc]
      · intro t _ ne
        rw [← Category.assoc, D.hom_simple_zero (Ne.symm (mt (unique t) ne)) (f ≫ D.prj a b t), zero_comp]
      · simp

theorem left_factor {a b c : I} (s : LeftLabels (N := N) a b c)
    (unique : ∀ t : LeftLabels (N := N) a b c, t.2.1 = s.2.1 → t = s)
    (f : X s.2.1 ⟶ (X a ⊗ X b) ⊗ X c) :
    f = (f ≫ D.leftPrj s) ≫ D.leftInc s := by
  calc
    f = f ≫ ∑ t : LeftLabels (N := N) a b c, D.leftPrj t ≫ D.leftInc t := by
      rw [D.left_total, Category.comp_id]
    _ = ∑ t : LeftLabels (N := N) a b c, f ≫ D.leftPrj t ≫ D.leftInc t := Preadditive.comp_sum _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single s]
      · rw [Category.assoc]
      · intro t _ ne
        rw [← Category.assoc, D.hom_simple_zero (Ne.symm (mt (unique t) ne)) (f ≫ D.leftPrj t), zero_comp]
      · simp

theorem entry_ne_zero {a b c : I} (l : LeftLabels (N := N) a b c)
    (r : RightLabels (N := N) a b c) (same : r.2.1 = l.2.1)
    (unique : ∀ t : LeftLabels (N := N) a b c, t.2.1 = l.2.1 → t = l) :
    D.leftInc l ≫ (α_ (X a) (X b) (X c)).hom ≫ D.rightPrj r ≠ 0 := by
  intro hz
  have h := D.left_factor l unique
    (eqToHom (congrArg X same.symm) ≫ D.rightInc r ≫ (α_ (X a) (X b) (X c)).inv)
  have h' := congrArg (fun f => f ≫ (α_ (X a) (X b) (X c)).hom ≫ D.rightPrj r) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, D.right_split, Category.comp_id, hz, comp_zero] at h'
  have hz' := congrArg (fun f => eqToHom (congrArg X same) ≫ f) h'
  simp only [comp_zero, eqToHom_trans] at hz'
  letI := D.simple r.2.1
  exact id_nonzero _ (by simpa using hz')

include D in
theorem obstruction (a b c d e x y v w : I)
    (tx : Fin (N a b x)) (ty : Fin (N x c y)) (tl : Fin (N y d e))
    (tv : Fin (N c d v)) (tw : Fin (N b v w)) (tr : Fin (N a w e))
    (tm : Fin (N x v e))
    (zero : ∀ z : I, 0 < N b c z → N a z y = 0 ∨ N z d w = 0)
    (uniqueM : ∀ t : Labels N x v, t.1 = e → t = ⟨e,tm⟩)
    (uniqueL : ∀ t : LeftLabels (N := N) x c d, t.2.1 = e → t = ⟨⟨y,ty⟩,⟨e,tl⟩⟩)
    (uniqueR : ∀ t : LeftLabels (N := N) a b v, t.2.1 = e → t = ⟨⟨x,tx⟩,⟨e,tm⟩⟩) :
    False := by
  let il := D.inc y d ⟨e,tl⟩ ≫ (D.leftInc (a := a) (b := b) (c := c) ⟨⟨x,tx⟩,⟨y,ty⟩⟩ ⊗ₘ 𝟙 (X d))
  let pr := (𝟙 (X a) ⊗ₘ D.rightPrj (a := b) (b := c) (c := d) ⟨⟨v,tv⟩,⟨w,tw⟩⟩) ≫ D.prj a w ⟨e,tr⟩
  let f := D.leftInc (a := x) (b := c) (c := d) ⟨⟨y,ty⟩,⟨e,tl⟩⟩ ≫
    (α_ (X x) (X c) (X d)).hom ≫ (𝟙 (X x) ⊗ₘ D.prj c d ⟨v,tv⟩)
  let g := (D.inc a b ⟨x,tx⟩ ⊗ₘ 𝟙 (X v)) ≫ (α_ (X a) (X b) (X v)).hom ≫
    D.rightPrj (a := a) (b := b) (c := v) ⟨⟨w,tw⟩,⟨e,tr⟩⟩
  have hg : (D.inc x v ⟨e,tm⟩ ≫ g) ≠ 0 := by
    simpa only [g, leftInc, Category.assoc] using
      D.entry_ne_zero ⟨⟨x,tx⟩,⟨e,tm⟩⟩ ⟨⟨w,tw⟩,⟨e,tr⟩⟩ rfl uniqueR
  have hf : (f ≫ D.prj x v ⟨e,tm⟩) ≠ 0 := by
    simpa only [f, rightPrj, Category.assoc] using
      D.entry_ne_zero ⟨⟨y,ty⟩,⟨e,tl⟩⟩ ⟨⟨v,tv⟩,⟨e,tm⟩⟩ rfl uniqueL
  have hShort : il ≫ (α_ (X a ⊗ X b) (X c) (X d)).hom ≫
      (α_ (X a) (X b) (X c ⊗ X d)).hom ≫ pr = f ≫ g := by
    simp only [il, pr, f, g, leftInc, rightPrj, comp_tensor_id, id_tensor_comp, Category.assoc]
    rw [tensor_naturality_left, ← tensor_naturality_right,
      id_tensor_comp_tensor_id_assoc, tensor_id_comp_id_tensor_assoc]
  have hLong : il ≫ ((α_ (X a) (X b) (X c)).hom ⊗ₘ 𝟙 (X d)) ≫
      (α_ (X a) (X b ⊗ X c) (X d)).hom ≫
      (𝟙 (X a) ⊗ₘ (α_ (X b) (X c) (X d)).hom) ≫ pr = 0 := by
    have hz := D.middle_zero zero
      (D.leftInc (a := a) (b := b) (c := c) ⟨⟨x,tx⟩,⟨y,ty⟩⟩ ≫ (α_ (X a) (X b) (X c)).hom)
      ((α_ (X b) (X c) (X d)).hom ≫ D.rightPrj (a := b) (b := c) (c := d) ⟨⟨v,tv⟩,⟨w,tw⟩⟩)
    simpa only [il, pr, Category.assoc, comp_tensor_id, id_tensor_comp, zero_comp, comp_zero] using
      congrArg (fun k => D.inc y d ⟨e,tl⟩ ≫ k ≫ D.prj a w ⟨e,tr⟩) hz
  have hp := congrArg (fun k => il ≫ k ≫ pr) (pentagon (X a) (X b) (X c) (X d))
  have hfg : f ≫ g = 0 := by
    rw [← hShort, ← hLong]
    simpa only [Category.assoc, ← tensorHom_id, ← id_tensorHom] using hp.symm
  have hprod : (f ≫ D.prj x v ⟨e,tm⟩) ≫ (D.inc x v ⟨e,tm⟩ ≫ g) = 0 := by
    rw [← Category.assoc, ← D.pair_factor ⟨e,tm⟩ uniqueM f, hfg]
  letI := D.simple e
  letI := isIso_of_hom_simple hf
  apply hg
  apply (cancel_epi (f ≫ D.prj x v ⟨e,tm⟩)).1
  simpa only [comp_zero] using hprod

end Decomposition
end FusionPentagon

open OMA.S_mo_150272

namespace Ring660

def mult (i j k : Fin 8) : ℕ :=
  match i.val with
  | 0 => ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]] j k
  | 1 => ![![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 0, 1, 1, 1, 1],
    ![0, 0, 1, 1, 0, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 1, 0, 1, 1, 1, 1, 1],
    ![0, 1, 0, 1, 1, 1, 1, 1]] j k
  | 2 => ![![0, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 1, 1, 1],
    ![0, 1, 0, 1, 0, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1, 1, 1]] j k
  | 3 => ![![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 1, 1, 1],
    ![0, 1, 0, 0, 1, 1, 1, 1],
    ![1, 0, 0, 2, 2, 1, 2, 2],
    ![0, 1, 1, 2, 0, 2, 2, 2],
    ![0, 1, 1, 1, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 2]] j k
  | 4 => ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 1, 1, 1],
    ![0, 1, 0, 1, 0, 1, 1, 1],
    ![0, 1, 1, 2, 0, 2, 2, 2],
    ![1, 0, 0, 0, 4, 1, 2, 2],
    ![0, 1, 1, 2, 1, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 2]] j k
  | 5 => ![![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, 2, 2, 2, 2],
    ![0, 1, 1, 2, 1, 2, 2, 2],
    ![1, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 3, 2],
    ![0, 1, 1, 2, 2, 2, 2, 3]] j k
  | 6 => ![![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 3, 2],
    ![1, 1, 1, 2, 2, 3, 0, 5],
    ![0, 1, 1, 2, 2, 2, 5, 1]] j k
  | 7 => ![![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 2],
    ![0, 1, 1, 2, 2, 2, 2, 3],
    ![0, 1, 1, 2, 2, 2, 5, 1],
    ![1, 1, 1, 2, 2, 3, 1, 4]] j k
  | _ => 0

def dual (i : Fin 8) : Fin 8 := ![0, 2, 1, 3, 4, 5, 6, 7] i

def dim (i : Fin 8) : ℕ := ![1, 5, 5, 10, 10, 11, 12, 12] i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem assoc : ∀ i j k l : Fin 8,
    (∑ s, mult i j s * mult s k l) = ∑ s, mult j k s * mult i s l := by
  intro i j k l
  fin_cases i <;> revert j k l <;> decide

def rules : FusionRules (Fin 8) where
  unit := 0
  dual := dual
  mult := mult
  dual_involutive := by change ∀ i : Fin 8, dual (dual i) = i; decide
  unit_mul := by decide
  mul_unit := by decide
  mul_assoc := assoc
  dual_mul := by decide
  unit_coeff := by decide

theorem integral : Integral rules := by
  use dim
  decide

theorem simple : IsSimple rules := by
  intro S h0 hd hc
  change (0 : Fin 8) ∈ S at h0
  have cl (a b k : Fin 8) (ha : a ∈ S) (hb : b ∈ S) (h : 0 < mult a b k) : k ∈ S :=
    hc a ha b hb k h
  by_cases h : ∃ i ∈ S, i ≠ 0
  · right
    obtain ⟨i, hi, hi0⟩ := h
    have h1 : (1 : Fin 8) ∈ S := by
      fin_cases i
      · exact (hi0 rfl).elim
      · exact hi
      · exact hd _ hi
      · exact cl 3 4 1 hi (cl 3 3 4 hi hi (by decide)) (by decide)
      · exact cl 4 5 1 hi (cl 4 4 5 hi hi (by decide)) (by decide)
      · exact cl 5 5 1 hi hi (by decide)
      · exact cl 6 6 1 hi hi (by decide)
      · exact cl 7 7 1 hi hi (by decide)
    have h2 : (2 : Fin 8) ∈ S := hd _ h1
    have h3 := cl 1 1 3 h1 h1 (by decide)
    apply Set.eq_univ_of_forall
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact cl 1 1 4 h1 h1 (by decide)
    · exact cl 1 3 5 h1 h3 (by decide)
    · exact cl 1 2 6 h1 h2 (by decide)
    · exact cl 1 2 7 h1 h2 (by decide)
  · left
    ext i
    exact ⟨fun hi => by simpa [rules] using (not_not.mp fun hn => h ⟨i,hi,hn⟩),
      fun hi => (Set.mem_singleton_iff.mp hi).symm ▸ h0⟩

end Ring660

private theorem ring660_not_categorifiable : ¬ Categorifiable Ring660.rules := by
  rintro ⟨C, cat, ab, mon, lin, add, _, _, _, X, simple, distinct, _, _, tensor⟩
  letI : Category.{0} C := cat
  letI : Abelian C := ab
  letI : MonoidalCategory C := mon
  letI : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  letI : MonoidalPreadditive C := add
  let D : FusionPentagon.Decomposition Ring660.rules.mult X :=
    ⟨fun a b => Classical.choice (tensor a b), simple, distinct⟩
  exact D.obstruction 1 1 1 1 2 4 3 3 4
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    (by decide) (by decide) (by decide) (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150272.main) := by
  intro h
  exact ring660_not_categorifiable (h (Fin 8) Ring660.rules Ring660.integral Ring660.simple)
