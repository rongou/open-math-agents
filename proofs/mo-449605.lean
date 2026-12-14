import OMAStatements.S_mo_449605
import Mathlib

-- Problem: mo-449605
-- Upstream: https://mathoverflow.net/questions/449605
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449605

open CategoryTheory MonoidalCategory BraidedCategory OMA.S_mo_449605

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A M : C) [MonObj A] [IsCommMonObj A] [ModObj A M]

abbrev mu : A ⊗ A ⟶ A := MonObj.mul
abbrev act : A ⊗ M ⟶ M := ModObj.smul (M := A) (X := M)
abbrev rt : M ⊗ A ⟶ M := (β_ M A).hom ≫ act A M
abbrev eta : 𝟙_ C ⟶ A := MonObj.one

theorem assocMAA :
    (rt A M ▷ A) ≫ rt A M = (α_ M A A).hom ≫ M ◁ mu A ≫ rt A M := by
  change (((β_ M A).hom ≫ act A M) ▷ A) ≫ (β_ M A).hom ≫ act A M =
    (α_ M A A).hom ≫ M ◁ mu A ≫ (β_ M A).hom ≫ act A M
  simp only [comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc,
    braiding_naturality_right_assoc, braiding_tensor_right_hom_assoc, braiding_tensor_left_hom_assoc]
  rw [← ModObj.mul_smul_self A M]
  simp only [Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]


theorem assocAMA :
    (act A M ▷ A) ≫ rt A M = (α_ A M A).hom ≫ A ◁ rt A M ≫ act A M := by
  change (act A M ▷ A) ≫ (β_ M A).hom ≫ act A M =
    (α_ A M A).hom ≫ A ◁ ((β_ M A).hom ≫ act A M) ≫ act A M
  simp only [braiding_naturality_left_assoc, braiding_tensor_left_hom_assoc,
    whiskerLeft_comp, Category.assoc]
  rw [← ModObj.mul_smul_self A M]
  simp only [← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]
  rw [ModObj.mul_smul_self A M]
  simp only [Iso.inv_hom_id_assoc]


def bin (a b c : Bool) (h : a.toNat + b.toNat = c.toNat) :
    colorObject A M a ⊗ colorObject A M b ⟶ colorObject A M c := by
  cases a <;> cases b <;> cases c <;>
    first | exact mu A | exact act A M | exact rt A M | contradiction

theorem binComm (loc : (β_ A M).hom ≫ (β_ M A).hom ≫ act A M = act A M)
    (a b c : Bool) (h : a.toNat + b.toNat = c.toNat) :
    (β_ (colorObject A M a) (colorObject A M b)).hom ≫
        bin A M b a c (by omega) = bin A M a b c h := by
  cases a <;> cases b <;> cases c <;> first | contradiction | rfl | exact IsCommMonObj.mul_comm A | exact loc

theorem binAssoc (a b c d e f : Bool)
    (hd : a.toNat + b.toNat = d.toNat) (he : b.toNat + c.toNat = e.toNat)
    (hf : d.toNat + c.toNat = f.toNat) (hg : a.toNat + e.toNat = f.toNat) :
    (bin A M a b d hd ▷ colorObject A M c) ≫ bin A M d c f hf =
      (α_ (colorObject A M a) (colorObject A M b) (colorObject A M c)).hom ≫
        colorObject A M a ◁ bin A M b c e he ≫ bin A M a e f hg := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | contradiction | exact MonObj.mul_assoc A | exact ModObj.mul_smul_self A M |
      exact assocAMA A M | exact assocMAA A M

omit [IsCommMonObj A] in
theorem binLeftUnit (a : Bool) :
    eta A ▷ colorObject A M a ≫ bin A M false a a (by cases a <;> decide) =
      (λ_ (colorObject A M a)).hom := by
  cases a
  · exact MonObj.one_mul A
  · exact ModObj.one_smul_self A M

omit [IsCommMonObj A] in
theorem binRightUnit (a : Bool) :
    colorObject A M a ◁ eta A ≫ bin A M a false a (by cases a <;> decide) =
      (ρ_ (colorObject A M a)).hom := by
  cases a
  · exact MonObj.mul_one A
  · change M ◁ eta A ≫ (β_ M A).hom ≫ act A M = (ρ_ M).hom
    rw [braiding_naturality_right_assoc, ModObj.one_smul_self, braiding_tensorUnit_right]
    simp


def col (n : ℕ) : Bool := decide (n = 1)

theorem toNatBound (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide

theorem colSpec (n : ℕ) (h : n ≤ 1) : (col n).toNat = n := by
  interval_cases n <;> decide

theorem boolEq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem leftSpec (s t : TensorTree) (c : Bool)
    (h : (TensorTree.node s t).markedInputs = c.toNat) :
    s.markedInputs = (col s.markedInputs).toNat := by
  have hb := toNatBound c
  change s.markedInputs + t.markedInputs = c.toNat at h
  exact (colSpec _ (by omega)).symm

theorem rightSpec (s t : TensorTree) (c : Bool)
    (h : (TensorTree.node s t).markedInputs = c.toNat) :
    t.markedInputs = (col t.markedInputs).toNat := by
  have hb := toNatBound c
  change s.markedInputs + t.markedInputs = c.toNat at h
  exact (colSpec _ (by omega)).symm

def op : (t : TensorTree) → (c : Bool) → t.markedInputs = c.toNat →
    (t.eval A M ⟶ colorObject A M c)
  | .unit, c, h => by
      cases c
      · exact eta A
      · contradiction
  | .leaf a, c, h => by
      have e : a = c := boolEq h
      subst c
      exact 𝟙 _
  | .node s t, c, h =>
      (op s (col s.markedInputs) (leftSpec s t c h) ⊗ₘ
        op t (col t.markedInputs) (rightSpec s t c h)) ≫
      bin A M (col s.markedInputs) (col t.markedInputs) c (by
        rw [← leftSpec s t c h, ← rightSpec s t c h]
        exact h)

omit [IsCommMonObj A] in
theorem opNode (s t : TensorTree) (a b c : Bool)
    (hs : s.markedInputs = a.toNat) (ht : t.markedInputs = b.toNat)
    (h : a.toNat + b.toNat = c.toNat) :
    op A M (.node s t) c (by change s.markedInputs + t.markedInputs = _; omega) =
      (op A M s a hs ⊗ₘ op A M t b ht) ≫ bin A M a b c h := by
  have ha : col s.markedInputs = a := by rw [hs]; cases a <;> decide
  have hb : col t.markedInputs = b := by rw [ht]; cases b <;> decide
  subst a
  subst b
  rfl

omit [IsCommMonObj A] in
theorem opLeaf (c : Bool) : op A M (.leaf c) c rfl = 𝟙 _ := by
  cases c <;> rfl


theorem opAssocGen (s t r : TensorTree) (a b c d e f : Bool)
    (hs : s.markedInputs = a.toNat) (ht : t.markedInputs = b.toNat)
    (hr : r.markedInputs = c.toNat)
    (hd : a.toNat + b.toNat = d.toNat) (he : b.toNat + c.toNat = e.toNat)
    (hf : d.toNat + c.toNat = f.toNat) (hg : a.toNat + e.toNat = f.toNat) :
    (α_ (s.eval A M) (t.eval A M) (r.eval A M)).hom ≫
      op A M (.node s (.node t r)) f (by simp only [TensorTree.markedInputs]; omega) =
      op A M (.node (.node s t) r) f (by simp only [TensorTree.markedInputs]; omega) := by
  rw [opNode A M s (.node t r) a e f hs (by change t.markedInputs + r.markedInputs = _; omega) hg,
    opNode A M (.node s t) r d c f (by change s.markedInputs + t.markedInputs = _; omega) hr hf,
    opNode A M s t a b d hs ht hd, opNode A M t r b c e ht hr he]
  let F := op A M s a hs
  let G := op A M t b ht
  let H := op A M r c hr
  change (α_ (s.eval A M) (t.eval A M) (r.eval A M)).hom ≫
    (F ⊗ₘ ((G ⊗ₘ H) ≫ bin A M b c e he)) ≫ bin A M a e f hg =
    (((F ⊗ₘ G) ≫ bin A M a b d hd) ⊗ₘ H) ≫ bin A M d c f hf
  rw [← tensorHom_comp_whiskerLeft_assoc, ← tensorHom_comp_whiskerRight_assoc,
    ← associator_naturality_assoc, binAssoc A M a b c d e f hd he hf hg]

theorem opAssoc (s t r : TensorTree) (f : Bool)
    (h : (TensorTree.node (.node s t) r).markedInputs = f.toNat) :
    (α_ (s.eval A M) (t.eval A M) (r.eval A M)).hom ≫
      op A M (.node s (.node t r)) f (by simp only [TensorTree.markedInputs] at *; omega) =
      op A M (.node (.node s t) r) f h := by
  simp only [TensorTree.markedInputs] at h
  have hb := toNatBound f
  have hs : s.markedInputs = (col s.markedInputs).toNat := (colSpec _ (by omega)).symm
  have ht : t.markedInputs = (col t.markedInputs).toNat := (colSpec _ (by omega)).symm
  have hr : r.markedInputs = (col r.markedInputs).toNat := (colSpec _ (by omega)).symm
  have hd : s.markedInputs + t.markedInputs = (col (s.markedInputs + t.markedInputs)).toNat :=
    (colSpec _ (by omega)).symm
  have he : t.markedInputs + r.markedInputs = (col (t.markedInputs + r.markedInputs)).toNat :=
    (colSpec _ (by omega)).symm
  exact opAssocGen A M s t r (col s.markedInputs) (col t.markedInputs) (col r.markedInputs)
    (col (s.markedInputs + t.markedInputs)) (col (t.markedInputs + r.markedInputs)) f hs ht hr (by omega) (by omega) (by omega) (by omega)

theorem opCross (loc : (β_ A M).hom ≫ (β_ M A).hom ≫ act A M = act A M)
    (s t : TensorTree) (c : Bool) (h : (TensorTree.node s t).markedInputs = c.toNat) :
    (β_ (s.eval A M) (t.eval A M)).hom ≫
      op A M (.node t s) c (by simp only [TensorTree.markedInputs] at *; omega) =
      op A M (.node s t) c h := by
  have hs := leftSpec s t c h
  have ht := rightSpec s t c h
  change s.markedInputs + t.markedInputs = c.toNat at h
  have hh : (col s.markedInputs).toNat + (col t.markedInputs).toNat = c.toNat := by omega
  rw [opNode A M s t _ _ c hs ht hh, opNode A M t s _ _ c ht hs (by omega)]
  rw [← braiding_naturality_assoc, binComm A M loc]

omit [IsCommMonObj A] in
theorem opLeftUnit (s : TensorTree) (c : Bool) (h : s.markedInputs = c.toNat) :
    (λ_ (s.eval A M)).hom ≫ op A M s c h =
      op A M (.node .unit s) c (by simp [TensorTree.markedInputs, h]) := by
  rw [opNode A M .unit s false c c rfl h (by cases c <;> decide)]
  change _ = (eta A ⊗ₘ op A M s c h) ≫ _
  erw [tensorHom_def'_assoc, binLeftUnit, leftUnitor_naturality]

omit [IsCommMonObj A] in
theorem opRightUnit (s : TensorTree) (c : Bool) (h : s.markedInputs = c.toNat) :
    (ρ_ (s.eval A M)).hom ≫ op A M s c h =
      op A M (.node s .unit) c (by simp [TensorTree.markedInputs, h]) := by
  rw [opNode A M s .unit c false c h rfl (by cases c <;> decide)]
  change _ = (op A M s c h ⊗ₘ eta A) ≫ _
  erw [tensorHom_def_assoc, binRightUnit, rightUnitor_naturality]


omit [MonObj A] [IsCommMonObj A] [ModObj A M] in
theorem moveMark {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (move : BraidMove A M s t f) : s.markedInputs = t.markedInputs := by
  induction move <;> simp only [TensorTree.markedInputs] at * <;> omega

theorem opEquiv (loc : (β_ A M).hom ≫ (β_ M A).hom ≫ act A M = act A M)
    {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (move : BraidMove A M s t f) :
    ∀ (c : Bool) (hs : s.markedInputs = c.toNat) (ht : t.markedInputs = c.toNat),
      f ≫ op A M t c ht = op A M s c hs := by
  induction move with
  | reassociate s t r =>
    intro c hs ht
    exact opAssoc A M s t r c hs
  | cross s t =>
    intro c hs ht
    exact opCross A M loc s t c hs
  | removeLeftUnit s =>
    intro c hs ht
    exact opLeftUnit A M s c ht
  | removeRightUnit s =>
    intro c hs ht
    exact opRightUnit A M s c ht
  | @tensorLeft s t f r move ih =>
    intro c hs ht
    have hl := leftSpec r s c hs
    have hm := rightSpec r s c hs
    have hn : t.markedInputs = (col s.markedInputs).toNat := (moveMark A M move).symm.trans hm
    change r.markedInputs + s.markedInputs = c.toNat at hs
    have hh : (col r.markedInputs).toNat + (col s.markedInputs).toNat = c.toNat := by omega
    rw [opNode A M r s _ _ c hl hm hh, opNode A M r t _ _ c hl hn hh]
    erw [whiskerLeft_comp_tensorHom_assoc, ih _ hm hn]
  | @tensorRight s t f r move ih =>
    intro c hs ht
    have hl := rightSpec s r c hs
    have hm := leftSpec s r c hs
    have hn : t.markedInputs = (col s.markedInputs).toNat := (moveMark A M move).symm.trans hm
    change s.markedInputs + r.markedInputs = c.toNat at hs
    have hh : (col s.markedInputs).toNat + (col r.markedInputs).toNat = c.toNat := by omega
    rw [opNode A M s r _ _ c hm hl hh, opNode A M t r _ _ c hn hl hh]
    erw [whiskerRight_comp_tensorHom_assoc, ih _ hm hn]

def structureOfLocal (loc : (β_ A M).hom ≫ (β_ M A).hom ≫ act A M = act A M) :
    E2ModuleStructure A M (act A M) where
  operation := op A M
  identity := opLeaf A M
  unit := rfl
  multiplication := by
    rw [opNode A M (.leaf false) (.leaf false) false false false rfl rfl rfl,
      opLeaf A M]
    change (𝟙 A ⊗ₘ 𝟙 A) ≫ mu A = mu A
    simp
  leftAction := by
    rw [opNode A M (.leaf false) (.leaf true) false true true rfl rfl rfl,
      opLeaf A M, opLeaf A M]
    change (𝟙 A ⊗ₘ 𝟙 M) ≫ act A M = act A M
    simp
  substitution := by
    intro s t a b c hs ht h
    rw [opNode A M s t a b c hs ht h,
      opNode A M (.leaf a) (.leaf b) a b c rfl rfl h, opLeaf A M, opLeaf A M]
    change (op A M s a hs ⊗ₘ op A M t b ht) ≫ bin A M a b c h =
      (op A M s a hs ⊗ₘ op A M t b ht) ≫
        (𝟙 (colorObject A M a) ⊗ₘ 𝟙 (colorObject A M b)) ≫ bin A M a b c h
    simp
  equivariance := opEquiv A M loc

end OMA.Aux_mo_449605

open CategoryTheory MonoidalCategory OMA.S_mo_449605 OMA.Aux_mo_449605 in
theorem OMA.solution : type_of% @OMA.S_mo_449605.main := by
  intro C _ _ _ A _ _ M _
  constructor
  · intro h
    exact ⟨structureOfLocal A M h⟩
  · rintro ⟨E⟩
    have h₁ := E.equivariance (BraidMove.cross (.leaf false) (.leaf true)) true rfl rfl
    have h₂ := E.equivariance (BraidMove.cross (.leaf true) (.leaf false)) true rfl rfl
    change (β_ A M).hom ≫ E.operation (.node (.leaf true) (.leaf false)) true rfl =
      E.operation (.node (.leaf false) (.leaf true)) true rfl at h₁
    change (β_ M A).hom ≫ E.operation (.node (.leaf false) (.leaf true)) true rfl =
      E.operation (.node (.leaf true) (.leaf false)) true rfl at h₂
    erw [← E.leftAction, h₂, h₁]
