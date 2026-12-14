import OMAStatements.S_mo_463136

/-!
# Proof for MathOverflow 463136: The homotopy inverse on Quillen's `S⁻¹S` construction

Purely constructive proof (zero extra imports, zero `Classical.choice`) of all
four parts of `OMA.S_mo_463136.main`.
-/

open OMA.S_mo_463136

/-! ### 1. Kelly coherence lemmas for any `SymMonGroupoid` -/

private theorem inv_comp_cancel_left (S : SymMonGroupoid) {a b c : S.Obj}
    (f : S.Hom b c) {g₁ g₂ : S.Hom a b} (h : S.comp f g₁ = S.comp f g₂) : g₁ = g₂ := by
  have h1 := congrArg (S.comp (S.inv f)) h
  rw [S.comp_assoc, S.comp_assoc, S.inv_comp, S.id_comp, S.id_comp] at h1
  exact h1

private theorem inv_comp_cancel_right (S : SymMonGroupoid) {a b c : S.Obj}
    (f : S.Hom a b) {g₁ g₂ : S.Hom b c} (h : S.comp g₁ f = S.comp g₂ f) : g₁ = g₂ := by
  have h1 := congrArg (fun k => S.comp k (S.inv f)) h
  rw [← S.comp_assoc, ← S.comp_assoc, S.comp_inv, S.comp_id, S.comp_id] at h1
  exact h1

private theorem tensor_id_unit_left_cancel (S : SymMonGroupoid) {a b : S.Obj}
    {f g : S.Hom a b} (h : S.tensorHom (S.id S.unit) f = S.tensorHom (S.id S.unit) g) :
    f = g := by
  have h1 := congrArg (S.comp (S.lunit b)) h
  rw [S.lunit_nat, S.lunit_nat] at h1
  exact inv_comp_cancel_right S (S.lunit a) h1

private theorem tensor_id_unit_right_cancel (S : SymMonGroupoid) {a b : S.Obj}
    {f g : S.Hom a b} (h : S.tensorHom f (S.id S.unit) = S.tensorHom g (S.id S.unit)) :
    f = g := by
  have h1 := congrArg (S.comp (S.runit b)) h
  rw [S.runit_nat, S.runit_nat] at h1
  exact inv_comp_cancel_right S (S.runit a) h1

private theorem assoc_inv_nat (S : SymMonGroupoid) {a a' b b' c c' : S.Obj}
    (f : S.Hom a a') (g : S.Hom b b') (h : S.Hom c c') :
    S.comp (S.inv (S.assoc a' b' c')) (S.tensorHom f (S.tensorHom g h)) =
    S.comp (S.tensorHom (S.tensorHom f g) h) (S.inv (S.assoc a b c)) := by
  have h1 := S.assoc_nat f g h
  have h2 := congrArg (S.comp (S.inv (S.assoc a' b' c'))) h1
  rw [S.comp_assoc, S.inv_comp, S.id_comp] at h2
  have h3 := congrArg (fun k => S.comp k (S.inv (S.assoc a b c))) h2
  rw [← S.comp_assoc, ← S.comp_assoc, S.comp_inv, S.comp_id] at h3
  exact h3.symm

/-- Kelly's lemma: `lunit (a ⊕ b) ∘ assoc 0 a b = lunit a ⊕ id_b`. -/
private theorem lunit_tensor (S : SymMonGroupoid) (a b : S.Obj) :
    S.comp (S.lunit (S.tensorObj a b)) (S.assoc S.unit a b) =
    S.tensorHom (S.lunit a) (S.id b) := by
  apply tensor_id_unit_left_cancel S
  have hp := S.pentagon S.unit S.unit a b
  have h1 := congrArg (S.comp (S.tensorHom (S.id S.unit) (S.lunit (S.tensorObj a b)))) hp
  rw [S.comp_assoc, S.comp_assoc, ← S.tensorHom_comp, S.id_comp] at h1
  rw [S.comp_assoc, S.triangle S.unit (S.tensorObj a b)] at h1
  have h2 : S.comp (S.tensorHom (S.runit S.unit) (S.id (S.tensorObj a b)))
      (S.assoc (S.tensorObj S.unit S.unit) a b) =
      S.comp (S.assoc S.unit a b) (S.tensorHom (S.tensorHom (S.runit S.unit) (S.id a)) (S.id b)) := by
    rw [← S.tensorHom_id a b, S.assoc_nat (S.runit S.unit) (S.id a) (S.id b)]
  rw [h2] at h1
  rw [← S.triangle S.unit a] at h1
  have h3 : S.tensorHom (S.comp (S.tensorHom (S.id S.unit) (S.lunit a)) (S.assoc S.unit S.unit a)) (S.id b) =
      S.comp (S.tensorHom (S.tensorHom (S.id S.unit) (S.lunit a)) (S.id b))
        (S.tensorHom (S.assoc S.unit S.unit a) (S.id b)) := by
    rw [← S.tensorHom_comp, S.id_comp]
  rw [h3, S.comp_assoc, S.assoc_nat (S.id S.unit) (S.lunit a) (S.id b)] at h1
  have h4 := inv_comp_cancel_right S (S.tensorHom (S.assoc S.unit S.unit a) (S.id b)) h1
  exact inv_comp_cancel_right S (S.assoc S.unit (S.tensorObj S.unit a) b) h4

/-- Kelly's lemma: `(id_a ⊕ runit b) ∘ assoc a b 0 = runit (a ⊕ b)`. -/
private theorem runit_tensor (S : SymMonGroupoid) (a b : S.Obj) :
    S.comp (S.tensorHom (S.id a) (S.runit b)) (S.assoc a b S.unit) =
    S.runit (S.tensorObj a b) := by
  apply tensor_id_unit_right_cancel S
  have hp := S.pentagon a b S.unit S.unit
  have h1 := congrArg (S.comp (S.tensorHom (S.id a) (S.tensorHom (S.id b) (S.lunit S.unit)))) hp
  have hstepL : S.comp (S.tensorHom (S.id a) (S.tensorHom (S.id b) (S.lunit S.unit)))
      (S.tensorHom (S.id a) (S.assoc b S.unit S.unit)) =
      S.tensorHom (S.id a) (S.tensorHom (S.runit b) (S.id S.unit)) := by
    rw [← S.tensorHom_comp, S.id_comp, S.triangle b S.unit]
  rw [S.comp_assoc, S.comp_assoc, hstepL] at h1
  have hstepL2 : S.comp (S.tensorHom (S.id a) (S.tensorHom (S.runit b) (S.id S.unit)))
      (S.assoc a (S.tensorObj b S.unit) S.unit) =
      S.comp (S.assoc a b S.unit) (S.tensorHom (S.tensorHom (S.id a) (S.runit b)) (S.id S.unit)) := by
    rw [← S.assoc_nat (S.id a) (S.runit b) (S.id S.unit)]
  rw [hstepL2, ← S.comp_assoc, ← S.tensorHom_comp, S.id_comp] at h1
  have hstepR : S.comp (S.tensorHom (S.id a) (S.tensorHom (S.id b) (S.lunit S.unit)))
      (S.assoc a b (S.tensorObj S.unit S.unit)) =
      S.comp (S.assoc a b S.unit) (S.tensorHom (S.tensorHom (S.id a) (S.id b)) (S.lunit S.unit)) := by
    rw [← S.assoc_nat (S.id a) (S.id b) (S.lunit S.unit)]
  rw [S.comp_assoc, hstepR, ← S.comp_assoc, S.tensorHom_id a b, S.triangle (S.tensorObj a b) S.unit] at h1
  exact inv_comp_cancel_left S (S.assoc a b S.unit) h1

/-- Kelly's lemma: `lunit 0 = runit 0`. -/
private theorem lunit_zero_eq_runit_zero (S : SymMonGroupoid) :
    S.lunit S.unit = S.runit S.unit := by
  have h1 : S.lunit (S.tensorObj S.unit S.unit) = S.tensorHom (S.id S.unit) (S.lunit S.unit) := by
    apply inv_comp_cancel_left S (S.lunit S.unit)
    exact (S.lunit_nat (S.lunit S.unit)).symm
  have h2 := lunit_tensor S S.unit S.unit
  rw [h1, S.triangle S.unit S.unit] at h2
  exact (tensor_id_unit_right_cancel S h2).symm

/-- Kelly's lemma: `lunit a ∘ braid a 0 = runit a`. -/
private theorem lunit_braid (S : SymMonGroupoid) (a : S.Obj) :
    S.comp (S.lunit a) (S.braid a S.unit) = S.runit a := by
  have hhex := S.hexagon a S.unit S.unit
  have h1 := congrArg (S.comp (S.comp (S.lunit a) (S.lunit (S.tensorObj S.unit a)))) hhex
  have hL : S.comp (S.comp (S.lunit a) (S.lunit (S.tensorObj S.unit a)))
      (S.comp (S.assoc S.unit S.unit a) (S.comp (S.braid a (S.tensorObj S.unit S.unit)) (S.assoc a S.unit S.unit))) =
      S.comp (S.comp (S.lunit a) (S.braid a S.unit)) (S.tensorHom (S.runit a) (S.id S.unit)) := by
    rw [S.comp_assoc, S.comp_assoc, ← S.comp_assoc (S.lunit a), lunit_tensor S S.unit a]
    rw [← S.comp_assoc (S.lunit a), ← S.braid_nat (S.id a) (S.lunit S.unit)]
    rw [S.comp_assoc (S.lunit a), ← S.comp_assoc (S.comp (S.lunit a) (S.braid a S.unit))]
    rw [S.triangle a S.unit]
  have hR : S.comp (S.comp (S.lunit a) (S.lunit (S.tensorObj S.unit a)))
      (S.comp (S.tensorHom (S.id S.unit) (S.braid a S.unit))
        (S.comp (S.assoc S.unit a S.unit) (S.tensorHom (S.braid a S.unit) (S.id S.unit)))) =
      S.comp (S.comp (S.lunit a) (S.braid a S.unit))
        (S.tensorHom (S.comp (S.lunit a) (S.braid a S.unit)) (S.id S.unit)) := by
    rw [S.comp_assoc, S.comp_assoc, ← S.comp_assoc (S.lunit a), S.lunit_nat (S.braid a S.unit)]
    rw [S.comp_assoc (S.lunit a), ← S.comp_assoc (S.comp (S.lunit a) (S.braid a S.unit))]
    rw [lunit_tensor S a S.unit, ← S.comp_assoc (S.comp (S.lunit a) (S.braid a S.unit))]
    rw [← S.tensorHom_comp, S.id_comp]
  rw [hL, hR] at h1
  have h2 := inv_comp_cancel_left S (S.comp (S.lunit a) (S.braid a S.unit)) h1
  exact (tensor_id_unit_right_cancel S h2).symm

/-- Mirror of `lunit_braid`: `runit a ∘ braid 0 a = lunit a`. -/
private theorem runit_braid (S : SymMonGroupoid) (a : S.Obj) :
    S.comp (S.runit a) (S.braid S.unit a) = S.lunit a := by
  rw [← lunit_braid S a, ← S.comp_assoc, S.braid_symm S.unit a, S.comp_id]

/-! ### 2. Part 1: Category laws for `S⁻¹S` and strict monoidal `ι` -/

private theorem invHomRel_symm (S : SymMonGroupoid) {X Y : S.Obj × S.Obj}
    {r₁ r₂ : InvHomRep S X Y} (h : InvHomRel S r₁ r₂) : InvHomRel S r₂ r₁ := by
  rcases h with ⟨u, hu1, hu2⟩
  refine ⟨S.inv u, ?_, ?_⟩
  · rw [← hu1, ← S.comp_assoc, ← S.tensorHom_comp, S.comp_inv, S.id_comp, S.tensorHom_id, S.comp_id]
  · rw [← hu2, ← S.comp_assoc, ← S.tensorHom_comp, S.comp_inv, S.id_comp, S.tensorHom_id, S.comp_id]

private theorem part1_invCat (S : SymMonGroupoid) :
    (∀ {X Y : S.Obj × S.Obj} (φ : InvHom S X Y), invComp S (invId S Y) φ = φ) ∧
    (∀ {X Y : S.Obj × S.Obj} (φ : InvHom S X Y), invComp S φ (invId S X) = φ) ∧
    (∀ {W X Y Z : S.Obj × S.Obj}
      (χ : InvHom S Y Z) (ψ : InvHom S X Y) (φ : InvHom S W X),
      invComp S χ (invComp S ψ φ) = invComp S (invComp S χ ψ) φ) ∧
    (∀ (X : S.Obj × S.Obj), invSwap S (invId S X) = invId S (invSwapObj S X)) ∧
    (∀ {X Y Z : S.Obj × S.Obj} (ψ : InvHom S Y Z) (φ : InvHom S X Y),
      invSwap S (invComp S ψ φ) = invComp S (invSwap S ψ) (invSwap S φ)) ∧
    (∀ {X Y : S.Obj × S.Obj} (φ : InvHom S X Y),
      invSwap S (invSwap S φ) = φ) ∧
    (∀ {X₁ Y₁ X₂ Y₂ : S.Obj × S.Obj} (φ₁ : InvHom S X₁ Y₁) (φ₂ : InvHom S X₂ Y₂),
      invSwap S (invTensor S φ₁ φ₂) = invTensor S (invSwap S φ₁) (invSwap S φ₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y φ
    induction φ using Quot.ind with
    | _ r =>
      apply Quot.sound
      refine ⟨S.lunit r.shift, ?_, ?_⟩
      · dsimp [invCompRep]
        rw [S.comp_assoc, S.lunit_nat r.fstHom, ← S.comp_assoc, lunit_tensor S r.shift X.1]
      · dsimp [invCompRep]
        rw [S.comp_assoc, S.lunit_nat r.sndHom, ← S.comp_assoc, lunit_tensor S r.shift X.2]
  · intro X Y φ
    induction φ using Quot.ind with
    | _ r =>
      apply Quot.sound
      refine ⟨S.runit r.shift, ?_, ?_⟩
      · dsimp [invCompRep]
        rw [S.triangle r.shift X.1]
      · dsimp [invCompRep]
        rw [S.triangle r.shift X.2]
  · intro W X Y Z χ ψ φ
    induction χ using Quot.ind with
    | _ r₃ =>
      induction ψ using Quot.ind with
      | _ r₂ =>
        induction φ using Quot.ind with
        | _ r₁ =>
          apply Quot.sound
          apply invHomRel_symm S
          refine ⟨S.assoc r₃.shift r₂.shift r₁.shift, ?_, ?_⟩
          · dsimp [invCompRep]
            have hcomp3 : ∀ {s₃ s₂ s₁ w x y z : S.Obj}
                (f₃ : S.Hom (S.tensorObj s₃ y) z)
                (f₂ : S.Hom (S.tensorObj s₂ x) y)
                (f₁ : S.Hom (S.tensorObj s₁ w) x),
                S.comp (S.comp f₃ (S.comp (S.tensorHom (S.id s₃)
                  (S.comp f₂ (S.comp (S.tensorHom (S.id s₂) f₁) (S.assoc s₂ s₁ w))))
                  (S.assoc s₃ (S.tensorObj s₂ s₁) w)))
                  (S.tensorHom (S.assoc s₃ s₂ s₁) (S.id w)) =
                S.comp (S.comp f₃ (S.comp (S.tensorHom (S.id s₃) f₂) (S.assoc s₃ s₂ x)))
                  (S.comp (S.tensorHom (S.id (S.tensorObj s₃ s₂)) f₁) (S.assoc (S.tensorObj s₃ s₂) s₁ w)) := by
              intro s₃ s₂ s₁ w x y z f₃ f₂ f₁
              have hsplit : S.tensorHom (S.id s₃) (S.comp f₂ (S.comp (S.tensorHom (S.id s₂) f₁) (S.assoc s₂ s₁ w))) =
                  S.comp (S.tensorHom (S.id s₃) f₂)
                    (S.comp (S.tensorHom (S.id s₃) (S.tensorHom (S.id s₂) f₁))
                      (S.tensorHom (S.id s₃) (S.assoc s₂ s₁ w))) := by
                rw [← S.tensorHom_comp, ← S.tensorHom_comp, S.id_comp, S.id_comp]
              rw [hsplit]
              simp only [← S.comp_assoc]
              rw [S.pentagon s₃ s₂ s₁ w]
              rw [S.comp_assoc (S.tensorHom (S.id s₃) (S.tensorHom (S.id s₂) f₁))]
              rw [← S.assoc_nat (S.id s₃) (S.id s₂) f₁, S.tensorHom_id s₃ s₂]
              simp only [← S.comp_assoc]
            exact hcomp3 r₃.fstHom r₂.fstHom r₁.fstHom
          · dsimp [invCompRep]
            have hcomp3 : ∀ {s₃ s₂ s₁ w x y z : S.Obj}
                (f₃ : S.Hom (S.tensorObj s₃ y) z)
                (f₂ : S.Hom (S.tensorObj s₂ x) y)
                (f₁ : S.Hom (S.tensorObj s₁ w) x),
                S.comp (S.comp f₃ (S.comp (S.tensorHom (S.id s₃)
                  (S.comp f₂ (S.comp (S.tensorHom (S.id s₂) f₁) (S.assoc s₂ s₁ w))))
                  (S.assoc s₃ (S.tensorObj s₂ s₁) w)))
                  (S.tensorHom (S.assoc s₃ s₂ s₁) (S.id w)) =
                S.comp (S.comp f₃ (S.comp (S.tensorHom (S.id s₃) f₂) (S.assoc s₃ s₂ x)))
                  (S.comp (S.tensorHom (S.id (S.tensorObj s₃ s₂)) f₁) (S.assoc (S.tensorObj s₃ s₂) s₁ w)) := by
              intro s₃ s₂ s₁ w x y z f₃ f₂ f₁
              have hsplit : S.tensorHom (S.id s₃) (S.comp f₂ (S.comp (S.tensorHom (S.id s₂) f₁) (S.assoc s₂ s₁ w))) =
                  S.comp (S.tensorHom (S.id s₃) f₂)
                    (S.comp (S.tensorHom (S.id s₃) (S.tensorHom (S.id s₂) f₁))
                      (S.tensorHom (S.id s₃) (S.assoc s₂ s₁ w))) := by
                rw [← S.tensorHom_comp, ← S.tensorHom_comp, S.id_comp, S.id_comp]
              rw [hsplit]
              simp only [← S.comp_assoc]
              rw [S.pentagon s₃ s₂ s₁ w]
              rw [S.comp_assoc (S.tensorHom (S.id s₃) (S.tensorHom (S.id s₂) f₁))]
              rw [← S.assoc_nat (S.id s₃) (S.id s₂) f₁, S.tensorHom_id s₃ s₂]
              simp only [← S.comp_assoc]
            exact hcomp3 r₃.sndHom r₂.sndHom r₁.sndHom
  · intro X; rfl
  · intro X Y Z ψ φ
    induction ψ using Quot.ind with
    | _ r₂ =>
      induction φ using Quot.ind with
      | _ r₁ => rfl
  · intro X Y φ
    induction φ using Quot.ind with
    | _ r => rfl
  · intro X₁ Y₁ X₂ Y₂ φ₁ φ₂
    induction φ₁ using Quot.ind with
    | _ r₁ =>
      induction φ₂ using Quot.ind with
      | _ r₂ => rfl

/-! ### 3. Part 2: Thomason's obstruction on `finPermGroupoid` (`FinSet^≃`) -/

/-- Canonical permutation `g ∘ f⁻¹ : Fin m ≃ Fin m` of a morphism `(0, 0) → (m, m)`. -/
private def permOf {m : finPermGroupoid.Obj}
    (φ : InvHom finPermGroupoid (finPermGroupoid.unit, finPermGroupoid.unit) (m, m)) :
    finPermGroupoid.Hom m m :=
  Quot.liftOn φ
    (fun r => finPermGroupoid.comp r.sndHom (finPermGroupoid.inv r.fstHom))
    (fun r₁ r₂ h => by
      rcases h with ⟨u, hu1, hu2⟩
      dsimp at hu1 hu2
      have hinv : finPermGroupoid.inv r₁.fstHom =
          finPermGroupoid.comp (finPermGroupoid.inv (finPermGroupoid.tensorHom u (finPermGroupoid.id finPermGroupoid.unit)))
            (finPermGroupoid.inv r₂.fstHom) := by
        rw [← hu1]
        apply inv_comp_cancel_left finPermGroupoid
          (finPermGroupoid.comp r₂.fstHom (finPermGroupoid.tensorHom u (finPermGroupoid.id finPermGroupoid.unit)))
        rw [finPermGroupoid.comp_inv]
        rw [← finPermGroupoid.comp_assoc,
            finPermGroupoid.comp_assoc (finPermGroupoid.tensorHom u (finPermGroupoid.id finPermGroupoid.unit))]
        rw [finPermGroupoid.comp_inv, finPermGroupoid.id_comp, finPermGroupoid.comp_inv]
      rw [← hu2, hinv, ← finPermGroupoid.comp_assoc,
          finPermGroupoid.comp_assoc (finPermGroupoid.tensorHom u (finPermGroupoid.id finPermGroupoid.unit))]
      rw [finPermGroupoid.comp_inv, finPermGroupoid.id_comp])

private abbrev o1 : finPermGroupoid.Obj := (1 : Nat)
private abbrev o2 : finPermGroupoid.Obj := finPermGroupoid.tensorObj o1 o1

private def swap01 : finPermGroupoid.Hom o2 o2 :=
  ({ toFun := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
     invFun := fun j => if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
     left_inv := fun i => by
       apply Fin.ext
       have hi := i.isLt
       by_cases h : i.val = 0
       · simp only [if_pos h]; dsimp; omega
       · simp only [if_neg h]; dsimp; omega
     right_inv := fun j => by
       apply Fin.ext
       have hj := j.isLt
       by_cases h : j.val = 0
       · simp only [if_pos h]; dsimp; omega
       · simp only [if_neg h]; dsimp; omega } : FinBij 2 2)

private theorem finBij_ext_val {m n : Nat} {f g : FinBij m n}
    (h : ∀ i : Fin m, (f.toFun i).val = (g.toFun i).val) : f = g := by
  have hf : ∀ i, f.toFun i = g.toFun i := fun i => Fin.ext (h i)
  have h1 : f.toFun = g.toFun := funext hf
  have h2 : f.invFun = g.invFun := by
    funext j
    have hfj := hf (f.invFun j)
    rw [f.right_inv] at hfj
    have := congrArg g.invFun hfj
    rw [g.left_inv] at this
    exact this.symm
  cases f; cases g
  dsimp at h1 h2
  subst h1; subst h2; rfl

private theorem invComp_tensor_swap_mk (S : SymMonGroupoid) {X Y Z : S.Obj × S.Obj}
    (r₁ : InvHomRep S X Y)
    (r₂ : InvHomRep S Z (invTensorObj S X (invSwapObj S X))) :
    invComp S (invTensor S (Quot.mk _ r₁) (invSwap S (Quot.mk _ r₁))) (Quot.mk _ r₂) =
    Quot.mk _ (invCompRep S
      (invTensorRep S r₁ { shift := r₁.shift, fstHom := r₁.sndHom, sndHom := r₁.fstHom }) r₂) := rfl

private def fpNat (a : finPermGroupoid.Obj) : Nat := a

private def fpApply {a b : finPermGroupoid.Obj} (f : finPermGroupoid.Hom a b)
    (i : Fin (fpNat a)) : Fin (fpNat b) := f.toFun i

private def fpApplyInv {a b : finPermGroupoid.Obj} (f : finPermGroupoid.Hom a b)
    (j : Fin (fpNat b)) : Fin (fpNat a) := f.invFun j

private abbrev o21 : finPermGroupoid.Obj × finPermGroupoid.Obj := (o2, o1)
private abbrev o10 : finPermGroupoid.Obj × finPermGroupoid.Obj := (o1, finPermGroupoid.unit)

private def permOf21Val
    (φ : InvHom finPermGroupoid (finPermGroupoid.unit, finPermGroupoid.unit)
      (invTensorObj finPermGroupoid o21 (invSwapObj finPermGroupoid o21)))
    (k : Fin (fpNat (finPermGroupoid.tensorObj o2 o1))) : Nat :=
  ((permOf (m := (3 : Nat)) φ).toFun k).val

private theorem permOf21Val_mk
    (r : InvHomRep finPermGroupoid (finPermGroupoid.unit, finPermGroupoid.unit)
      (invTensorObj finPermGroupoid o21 (invSwapObj finPermGroupoid o21)))
    (k : Fin (fpNat (finPermGroupoid.tensorObj o2 o1))) :
    permOf21Val (Quot.mk _ r) k =
      (fpApply (finPermGroupoid.comp r.sndHom (finPermGroupoid.inv r.fstHom)) k).val := rfl

private theorem fpApply_id_val (n : finPermGroupoid.Obj) (i : Fin (fpNat n)) :
    (fpApply (finPermGroupoid.id n) i).val = i.val := rfl

private theorem fpApplyInv_id_val (n : finPermGroupoid.Obj) (i : Fin (fpNat n)) :
    (fpApplyInv (finPermGroupoid.id n) i).val = i.val := rfl

private theorem fpApply_comp {a b c : finPermGroupoid.Obj}
    (g : finPermGroupoid.Hom b c) (f : finPermGroupoid.Hom a b) (i : Fin (fpNat a)) :
    fpApply (finPermGroupoid.comp g f) i = fpApply g (fpApply f i) := rfl

private theorem fpApplyInv_comp {a b c : finPermGroupoid.Obj}
    (g : finPermGroupoid.Hom b c) (f : finPermGroupoid.Hom a b) (k : Fin (fpNat c)) :
    fpApplyInv (finPermGroupoid.comp g f) k = fpApplyInv f (fpApplyInv g k) := rfl

private theorem fpApply_inv {a b : finPermGroupoid.Obj}
    (f : finPermGroupoid.Hom a b) (j : Fin (fpNat b)) :
    fpApply (finPermGroupoid.inv f) j = fpApplyInv f j := rfl

private theorem fpApply_assoc_val (a b c : finPermGroupoid.Obj)
    (i : Fin (fpNat (finPermGroupoid.tensorObj (finPermGroupoid.tensorObj a b) c))) :
    (fpApply (finPermGroupoid.assoc a b c) i).val = i.val := rfl

private theorem fpApplyInv_assoc_val (a b c : finPermGroupoid.Obj)
    (i : Fin (fpNat (finPermGroupoid.tensorObj a (finPermGroupoid.tensorObj b c)))) :
    (fpApplyInv (finPermGroupoid.assoc a b c) i).val = i.val := rfl

private theorem fpApply_lunit_val (a : finPermGroupoid.Obj)
    (i : Fin (fpNat (finPermGroupoid.tensorObj finPermGroupoid.unit a))) :
    (fpApply (finPermGroupoid.lunit a) i).val = i.val := rfl

private theorem fpApplyInv_lunit_val (a : finPermGroupoid.Obj) (i : Fin (fpNat a)) :
    (fpApplyInv (finPermGroupoid.lunit a) i).val = i.val := rfl

private theorem fpApply_runit_val (a : finPermGroupoid.Obj)
    (i : Fin (fpNat (finPermGroupoid.tensorObj a finPermGroupoid.unit))) :
    (fpApply (finPermGroupoid.runit a) i).val = i.val := rfl

private theorem fpApplyInv_runit_val (a : finPermGroupoid.Obj) (i : Fin (fpNat a)) :
    (fpApplyInv (finPermGroupoid.runit a) i).val = i.val := rfl

private theorem fpApply_braid_val (a b : finPermGroupoid.Obj)
    (i : Fin (fpNat (finPermGroupoid.tensorObj a b))) :
    (fpApply (finPermGroupoid.braid a b) i).val =
      if i.val < fpNat a then fpNat b + i.val else i.val - fpNat a := by
  change (if h : i.val < fpNat a then (⟨fpNat b + i.val, _⟩ : Fin (fpNat b + fpNat a))
    else ⟨i.val - fpNat a, _⟩).val = _
  split <;> rfl

private theorem fpApply_swap01_val (i : Fin (fpNat o2)) :
    (fpApply swap01 i).val = if i.val = 0 then 1 else 0 := by
  change (if i.val = 0 then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩).val = _
  split <;> rfl

private theorem fpApply_tensor_val {a b c d : finPermGroupoid.Obj}
    (f : finPermGroupoid.Hom a b) (g : finPermGroupoid.Hom c d)
    (i : Fin (fpNat (finPermGroupoid.tensorObj a c))) :
    (fpApply (finPermGroupoid.tensorHom f g) i).val =
      if h : i.val < fpNat a then (fpApply f ⟨i.val, h⟩).val
      else fpNat b + (fpApply g ⟨i.val - fpNat a, by have hlt : i.val < fpNat a + fpNat c := i.isLt; omega⟩).val := by
  change ((FinBij.tensor f g).toFun i).val = _
  dsimp [FinBij.tensor]
  by_cases h : i.val < fpNat a
  · have h' : i.val < a := h
    simp only [dif_pos h, dif_pos h']; rfl
  · have h' : ¬ (i.val < a) := h
    simp only [dif_neg h, dif_neg h']; rfl

private theorem fpApplyInv_tensor_val {a b c d : finPermGroupoid.Obj}
    (f : finPermGroupoid.Hom a b) (g : finPermGroupoid.Hom c d)
    (j : Fin (fpNat (finPermGroupoid.tensorObj b d))) :
    (fpApplyInv (finPermGroupoid.tensorHom f g) j).val =
      if h : j.val < fpNat b then (fpApplyInv f ⟨j.val, h⟩).val
      else fpNat a + (fpApplyInv g ⟨j.val - fpNat b, by have hlt : j.val < fpNat b + fpNat d := j.isLt; omega⟩).val := by
  change ((FinBij.tensor f g).invFun j).val = _
  dsimp [FinBij.tensor]
  by_cases h : j.val < fpNat b
  · have h' : j.val < b := h
    simp only [dif_pos h, dif_pos h']; rfl
  · have h' : ¬ (j.val < b) := h
    simp only [dif_neg h, dif_neg h']; rfl

private theorem fpApply_mid4_val (a b c d : finPermGroupoid.Obj)
    (i : Fin (fpNat (finPermGroupoid.tensorObj (finPermGroupoid.tensorObj a b) (finPermGroupoid.tensorObj c d)))) :
    (fpApply (mid4 finPermGroupoid a b c d) i).val =
      if i.val < fpNat a then i.val
      else if i.val < fpNat a + fpNat b then fpNat c + i.val
      else if i.val < fpNat a + fpNat b + fpNat c then i.val - fpNat b
      else i.val := by
  dsimp only [mid4]
  rw [fpApply_comp, fpApply_comp, fpApply_comp, fpApply_comp]
  rw [fpApply_inv, fpApplyInv_assoc_val]
  rw [fpApply_tensor_val]
  by_cases h1 : i.val < fpNat a
  · have hstep0 : (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
        (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
        (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i)).val = i.val := by
      rw [fpApply_tensor_val, dif_pos (by rw [fpApply_assoc_val]; exact h1),
          fpApply_id_val, fpApply_assoc_val]
    have hstep1 : (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
        (finPermGroupoid.tensorHom (finPermGroupoid.braid b c) (finPermGroupoid.id d)))
        (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
          (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
          (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i))).val = i.val := by
      rw [fpApply_tensor_val, dif_pos (by rw [hstep0]; exact h1), fpApply_id_val, hstep0]
    rw [dif_pos (by omega), fpApply_id_val]
    simp only [if_pos h1]
    exact hstep1
  · have hstep1 : (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
        (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
        (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i)).val = i.val := by
      have ha := fpApply_assoc_val a b (finPermGroupoid.tensorObj c d) i
      rw [fpApply_tensor_val, dif_neg (by omega), fpApply_inv, fpApplyInv_assoc_val]
      dsimp; omega
    have hstep2 : (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
        (finPermGroupoid.tensorHom (finPermGroupoid.braid b c) (finPermGroupoid.id d)))
        (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
          (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
          (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i))).val =
        if i.val < fpNat a + fpNat b then fpNat c + i.val
        else if i.val < fpNat a + fpNat b + fpNat c then i.val - fpNat b
        else i.val := by
      rw [fpApply_tensor_val, dif_neg (by omega), fpApply_tensor_val]
      have hbc : fpNat (finPermGroupoid.tensorObj b c) = fpNat b + fpNat c := rfl
      have hcb : fpNat (finPermGroupoid.tensorObj c b) = fpNat c + fpNat b := rfl
      simp only
      by_cases h2 : i.val < fpNat a + fpNat b
      · rw [dif_pos (by omega), fpApply_braid_val]
        simp only [if_pos h2]
        have h3 : (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
            (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
            (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i)).val - fpNat a < fpNat b := by omega
        simp only [if_pos h3]; omega
      · by_cases h3 : i.val < fpNat a + fpNat b + fpNat c
        · rw [dif_pos (by omega), fpApply_braid_val]
          simp only [if_neg h2, if_pos h3]
          have h4 : ¬ ((fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
              (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
              (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i)).val - fpNat a < fpNat b) := by omega
          simp only [if_neg h4]; omega
        · rw [dif_neg (by omega), fpApply_id_val]
          simp only [if_neg h2, if_neg h3]; omega
    have hstep2_ge : ¬ ((fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
        (finPermGroupoid.tensorHom (finPermGroupoid.braid b c) (finPermGroupoid.id d)))
        (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id a)
          (finPermGroupoid.inv (finPermGroupoid.assoc b c d)))
          (fpApply (finPermGroupoid.assoc a b (finPermGroupoid.tensorObj c d)) i))).val < fpNat a) := by
      rw [hstep2]
      by_cases h2 : i.val < fpNat a + fpNat b
      · simp only [if_pos h2]; omega
      · by_cases h3 : i.val < fpNat a + fpNat b + fpNat c
        · simp only [if_neg h2, if_pos h3]; omega
        · simp only [if_neg h2, if_neg h3]; omega
    rw [dif_neg hstep2_ge, fpApply_assoc_val]
    simp only [if_neg h1]
    by_cases h2 : i.val < fpNat a + fpNat b
    · simp only [if_pos h2] at hstep2 ⊢; omega
    · by_cases h3 : i.val < fpNat a + fpNat b + fpNat c
      · simp only [if_neg h2, if_pos h3] at hstep2 ⊢; omega
      · simp only [if_neg h2, if_neg h3] at hstep2 ⊢; omega

private theorem fpApplyInv_mid4_val (a b c d : finPermGroupoid.Obj)
    (j : Fin (fpNat (finPermGroupoid.tensorObj (finPermGroupoid.tensorObj a c) (finPermGroupoid.tensorObj b d)))) :
    (fpApplyInv (mid4 finPermGroupoid a b c d) j).val =
      if j.val < fpNat a then j.val
      else if j.val < fpNat a + fpNat c then fpNat b + j.val
      else if j.val < fpNat a + fpNat c + fpNat b then j.val - fpNat c
      else j.val := by
  have hret := congrArg Fin.val ((mid4 finPermGroupoid a b c d).right_inv j)
  change (fpApply (mid4 finPermGroupoid a b c d) (fpApplyInv (mid4 finPermGroupoid a b c d) j)).val = j.val at hret
  rw [fpApply_mid4_val] at hret
  have hlt := (fpApplyInv (mid4 finPermGroupoid a b c d) j).isLt
  generalize hx : (fpApplyInv (mid4 finPermGroupoid a b c d) j).val = x at hret hlt ⊢
  by_cases hx1 : x < fpNat a
  · simp only [if_pos hx1] at hret
    have hj1 : j.val < fpNat a := by omega
    simp only [if_pos hj1]; omega
  · by_cases hx2 : x < fpNat a + fpNat b
    · simp only [if_neg hx1, if_pos hx2] at hret
      have hj1 : ¬ (j.val < fpNat a) := by omega
      have hj2 : ¬ (j.val < fpNat a + fpNat c) := by omega
      have hj3 : j.val < fpNat a + fpNat c + fpNat b := by omega
      simp only [if_neg hj1, if_neg hj2, if_pos hj3]; omega
    · by_cases hx3 : x < fpNat a + fpNat b + fpNat c
      · simp only [if_neg hx1, if_neg hx2, if_pos hx3] at hret
        have hj1 : ¬ (j.val < fpNat a) := by omega
        have hj2 : j.val < fpNat a + fpNat c := by omega
        simp only [if_neg hj1, if_pos hj2]; omega
      · simp only [if_neg hx1, if_neg hx2, if_neg hx3] at hret
        have hj1 : ¬ (j.val < fpNat a) := by omega
        have hj2 : ¬ (j.val < fpNat a + fpNat c) := by omega
        have hj3 : ¬ (j.val < fpNat a + fpNat c + fpNat b) := by omega
        simp only [if_neg hj1, if_neg hj2, if_neg hj3]; omega

private theorem part2_thomason_obstruction :
    ¬ ∃ η : (X : finPermGroupoid.Obj × finPermGroupoid.Obj) →
        InvHom finPermGroupoid (finPermGroupoid.unit, finPermGroupoid.unit)
          (invTensorObj finPermGroupoid X (invSwapObj finPermGroupoid X)),
      ∀ (X Y : finPermGroupoid.Obj × finPermGroupoid.Obj) (φ : InvHom finPermGroupoid X Y),
        invComp finPermGroupoid (invTensor finPermGroupoid φ (invSwap finPermGroupoid φ)) (η X) = η Y := by
  rintro ⟨η, hnat⟩
  have ho0 : fpNat finPermGroupoid.unit = 0 := rfl
  have ho1 : fpNat o1 = 1 := rfl
  have ho2 : fpNat o2 = 2 := rfl
  have ho11 : fpNat (finPermGroupoid.tensorObj o1 o1) = 2 := rfl
  have ho01 : fpNat (finPermGroupoid.tensorObj finPermGroupoid.unit o1) = 1 := rfl
  have ho02 : fpNat (finPermGroupoid.tensorObj finPermGroupoid.unit o2) = 2 := rfl
  have h21_fst : fpNat (finPermGroupoid.tensorObj o2 o1) = 3 := rfl
  let idx2 : Fin (fpNat (finPermGroupoid.tensorObj o2 o1)) := ⟨2, by omega⟩
  have hidx2 : idx2.val = 2 := rfl
  -- Step 1: Naturality along formal addition `1+ : (1, 0) → (2, 1)` forces `permOf (η (2, 1)) 2 = 1`.
  let r_add : InvHomRep finPermGroupoid o10 o21 :=
    { shift := o1, fstHom := finPermGroupoid.id o2, sndHom := finPermGroupoid.runit o1 }
  let φ_add : InvHom finPermGroupoid o10 o21 := Quot.mk _ r_add
  have h1 := hnat o10 o21 φ_add
  have hval1 : permOf21Val (η o21) idx2 = 1 := by
    rw [← h1]
    generalize hη10 : η o10 = α
    induction α using Quot.ind with
    | _ r =>
      rcases r with ⟨s, f, g⟩
      change Nat at s
      change FinBij (s + 0) 1 at f
      change FinBij (s + 0) 1 at g
      have hs : s = 1 := by
        have hle1 : s ≤ 1 := by
          by_cases hgt : 1 < s
          · have h0 := (f.toFun ⟨0, by omega⟩).isLt
            have h1' := (f.toFun ⟨1, by omega⟩).isLt
            have heq : f.toFun ⟨0, by omega⟩ = f.toFun ⟨1, by omega⟩ := by
              apply Fin.ext; omega
            have := congrArg f.invFun heq
            rw [f.left_inv, f.left_inv] at this
            have := congrArg Fin.val this
            dsimp at this; omega
          · omega
        have hge1 : 1 ≤ s := by
          by_cases h0 : s = 0
          · have hlt := (f.invFun ⟨0, by omega⟩).isLt
            omega
          · omega
        omega
      subst hs
      have hf : f = finPermGroupoid.id o1 := finBij_ext_val (fun i => by
        have hi := (f.toFun i).isLt; have hi2 := i.isLt; dsimp [finPermGroupoid]; omega)
      have hg : g = finPermGroupoid.id o1 := finBij_ext_val (fun i => by
        have hi := (g.toFun i).isLt; have hi2 := i.isLt; dsimp [finPermGroupoid]; omega)
      subst hf; subst hg
      let r10 : InvHomRep finPermGroupoid (finPermGroupoid.unit, finPermGroupoid.unit)
          (invTensorObj finPermGroupoid o10 (invSwapObj finPermGroupoid o10)) :=
        { shift := o1, fstHom := finPermGroupoid.id (finPermGroupoid.tensorObj o1 finPermGroupoid.unit),
          sndHom := finPermGroupoid.braid o1 finPermGroupoid.unit }
      have hr10_eq : (Quot.mk (InvHomRel finPermGroupoid)
          { shift := o1, fstHom := finPermGroupoid.id o1, sndHom := finPermGroupoid.id o1 } :
          InvHom finPermGroupoid (finPermGroupoid.unit, finPermGroupoid.unit)
            (invTensorObj finPermGroupoid o10 (invSwapObj finPermGroupoid o10))) =
          Quot.mk _ r10 := by
        apply Quot.sound
        change ∃ u : finPermGroupoid.Hom o1 o1, _
        refine ⟨finPermGroupoid.id o1, ?_, ?_⟩
        · apply finBij_ext_val; intro i
          dsimp
          have h1 : ((finPermGroupoid.id o1).toFun i).val < 1 := ((finPermGroupoid.id o1).toFun i).isLt
          have h2 : ((finPermGroupoid.comp r10.fstHom (finPermGroupoid.tensorHom (finPermGroupoid.id o1) (finPermGroupoid.id finPermGroupoid.unit))).toFun i).val < 1 :=
            ((finPermGroupoid.comp r10.fstHom (finPermGroupoid.tensorHom (finPermGroupoid.id o1) (finPermGroupoid.id finPermGroupoid.unit))).toFun i).isLt
          omega
        · apply finBij_ext_val; intro i
          dsimp
          have h1 : ((finPermGroupoid.id o1).toFun i).val < 1 := ((finPermGroupoid.id o1).toFun i).isLt
          have h2 : ((finPermGroupoid.comp r10.sndHom (finPermGroupoid.tensorHom (finPermGroupoid.id o1) (finPermGroupoid.id finPermGroupoid.unit))).toFun i).val < 1 :=
            ((finPermGroupoid.comp r10.sndHom (finPermGroupoid.tensorHom (finPermGroupoid.id o1) (finPermGroupoid.id finPermGroupoid.unit))).toFun i).isLt
          omega
      rw [hr10_eq]
      dsimp only [φ_add]
      rw [invComp_tensor_swap_mk, permOf21Val_mk]
      dsimp only [invCompRep, invTensorRep, r_add, r10, invSwapObj, invTensorObj]
      rw [fpApply_comp, fpApply_inv, fpApply_comp, fpApply_comp, fpApply_comp,
          fpApplyInv_comp, fpApplyInv_comp, fpApplyInv_comp]
      have h_f1 : (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2).val = 2 := by
        rw [fpApplyInv_tensor_val, dif_neg (by omega), fpApplyInv_runit_val]; dsimp; omega
      have h_f2 : (fpApplyInv (mid4 finPermGroupoid o1 o1 o1 finPermGroupoid.unit)
          (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2)).val = 1 := by
        rw [fpApplyInv_mid4_val, h_f1, ho1]; dsimp
      have h_f3 : (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
          (finPermGroupoid.id (finPermGroupoid.tensorObj o1 finPermGroupoid.unit)))
          (fpApplyInv (mid4 finPermGroupoid o1 o1 o1 finPermGroupoid.unit)
            (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2))).val = 1 := by
        rw [fpApplyInv_tensor_val, dif_pos (by omega), fpApplyInv_id_val]
        exact h_f2
      have h_f4 : (fpApplyInv (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
          (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
            (finPermGroupoid.id (finPermGroupoid.tensorObj o1 finPermGroupoid.unit)))
            (fpApplyInv (mid4 finPermGroupoid o1 o1 o1 finPermGroupoid.unit)
              (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2)))).val = 1 := by
        rw [fpApplyInv_assoc_val]; exact h_f3
      have h_s1 : (fpApply (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
          (fpApplyInv (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
            (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
              (finPermGroupoid.id (finPermGroupoid.tensorObj o1 finPermGroupoid.unit)))
              (fpApplyInv (mid4 finPermGroupoid o1 o1 o1 finPermGroupoid.unit)
                (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2))))).val = 1 := by
        rw [fpApply_assoc_val]; exact h_f4
      have h_s2 : (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
          (finPermGroupoid.braid o1 finPermGroupoid.unit))
          (fpApply (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
            (fpApplyInv (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
              (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
                (finPermGroupoid.id (finPermGroupoid.tensorObj o1 finPermGroupoid.unit)))
                (fpApplyInv (mid4 finPermGroupoid o1 o1 o1 finPermGroupoid.unit)
                  (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2)))))).val = 1 := by
        rw [fpApply_tensor_val, dif_pos (by omega), fpApply_id_val]
        exact h_s1
      have h_s3 : (fpApply (mid4 finPermGroupoid o1 o1 finPermGroupoid.unit o1)
          (fpApply (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
            (finPermGroupoid.braid o1 finPermGroupoid.unit))
            (fpApply (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
              (fpApplyInv (finPermGroupoid.assoc (finPermGroupoid.tensorObj o1 o1) o1 finPermGroupoid.unit)
                (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id (finPermGroupoid.tensorObj o1 o1))
                  (finPermGroupoid.id (finPermGroupoid.tensorObj o1 finPermGroupoid.unit)))
                  (fpApplyInv (mid4 finPermGroupoid o1 o1 o1 finPermGroupoid.unit)
                    (fpApplyInv (finPermGroupoid.tensorHom (finPermGroupoid.id o2) (finPermGroupoid.runit o1)) idx2))))))).val = 1 := by
        rw [fpApply_mid4_val, h_s2, ho0, ho1]; dsimp
      have ho10 : fpNat (finPermGroupoid.tensorObj o1 finPermGroupoid.unit) = 1 := rfl
      rw [fpApply_tensor_val, dif_neg (by omega), fpApply_id_val]
      dsimp; omega
  -- Step 2: Naturality along `(swap01, id_1) : (2, 1) → (2, 1)` forces `permOf (η (2, 1)) 2 = 2`.
  let r_swap : InvHomRep finPermGroupoid o21 o21 :=
    { shift := finPermGroupoid.unit
      fstHom := finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)
      sndHom := finPermGroupoid.lunit o1 }
  let φ_swap : InvHom finPermGroupoid o21 o21 := Quot.mk _ r_swap
  have h2 := hnat o21 o21 φ_swap
  have hval2 : permOf21Val (η o21) idx2 = 2 := by
    have hperm := congrArg (fun x => permOf21Val x idx2) h2
    have hstep : permOf21Val (invComp finPermGroupoid
        (invTensor finPermGroupoid φ_swap (invSwap finPermGroupoid φ_swap)) (η o21)) idx2 = 2 := by
      generalize hη21 : η o21 = β at hval1 ⊢
      induction β using Quot.ind with
      | _ r =>
        dsimp only [φ_swap]
        rw [invComp_tensor_swap_mk, permOf21Val_mk]
        rw [permOf21Val_mk] at hval1
        let r_swap_sw : InvHomRep finPermGroupoid (invSwapObj finPermGroupoid o21) (invSwapObj finPermGroupoid o21) :=
          { shift := r_swap.shift, fstHom := r_swap.sndHom, sndHom := r_swap.fstHom }
        let P := invTensorRep finPermGroupoid r_swap r_swap_sw
        have hT2 : finPermGroupoid.comp (invCompRep finPermGroupoid P r).sndHom
            (finPermGroupoid.inv (invCompRep finPermGroupoid P r).fstHom) =
            finPermGroupoid.comp P.sndHom
              (finPermGroupoid.comp
                (finPermGroupoid.tensorHom (finPermGroupoid.id P.shift)
                  (finPermGroupoid.comp r.sndHom (finPermGroupoid.inv r.fstHom)))
                (finPermGroupoid.inv P.fstHom)) := by
          dsimp only [invCompRep]
          have hinv2 : finPermGroupoid.inv
              (finPermGroupoid.comp P.fstHom
                (finPermGroupoid.comp (finPermGroupoid.tensorHom (finPermGroupoid.id P.shift) r.fstHom)
                  (finPermGroupoid.assoc P.shift r.shift finPermGroupoid.unit))) =
              finPermGroupoid.comp (finPermGroupoid.inv (finPermGroupoid.assoc P.shift r.shift finPermGroupoid.unit))
                (finPermGroupoid.comp (finPermGroupoid.tensorHom (finPermGroupoid.id P.shift) (finPermGroupoid.inv r.fstHom))
                  (finPermGroupoid.inv P.fstHom)) := by
            apply inv_comp_cancel_left finPermGroupoid
              (finPermGroupoid.comp P.fstHom
                (finPermGroupoid.comp (finPermGroupoid.tensorHom (finPermGroupoid.id P.shift) r.fstHom)
                  (finPermGroupoid.assoc P.shift r.shift finPermGroupoid.unit)))
            rw [finPermGroupoid.comp_inv]
            simp only [← finPermGroupoid.comp_assoc]
            rw [finPermGroupoid.comp_assoc (finPermGroupoid.assoc P.shift r.shift finPermGroupoid.unit),
                finPermGroupoid.comp_inv, finPermGroupoid.id_comp]
            rw [finPermGroupoid.comp_assoc (finPermGroupoid.tensorHom (finPermGroupoid.id P.shift) r.fstHom),
                ← finPermGroupoid.tensorHom_comp, finPermGroupoid.comp_id, finPermGroupoid.comp_inv,
                finPermGroupoid.tensorHom_id, finPermGroupoid.id_comp, finPermGroupoid.comp_inv]
          rw [hinv2]
          simp only [← finPermGroupoid.comp_assoc]
          rw [finPermGroupoid.comp_assoc (finPermGroupoid.assoc P.shift r.shift finPermGroupoid.unit),
              finPermGroupoid.comp_inv, finPermGroupoid.id_comp]
          rw [finPermGroupoid.comp_assoc (finPermGroupoid.tensorHom (finPermGroupoid.id P.shift) r.sndHom),
              ← finPermGroupoid.tensorHom_comp, finPermGroupoid.comp_id]
        let rc : finPermGroupoid.Hom (finPermGroupoid.tensorObj o2 o1) (finPermGroupoid.tensorObj o1 o2) :=
          finPermGroupoid.comp r.sndHom (finPermGroupoid.inv r.fstHom)
        have hrc_val : (fpApply rc idx2).val = 1 := hval1
        have hstep_eval : (fpApply (finPermGroupoid.comp
            (finPermGroupoid.comp (finPermGroupoid.tensorHom (finPermGroupoid.lunit o1)
              (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)))
              (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o1 o2))
            (finPermGroupoid.comp
              (finPermGroupoid.tensorHom
                (finPermGroupoid.id (finPermGroupoid.tensorObj finPermGroupoid.unit finPermGroupoid.unit)) rc)
              (finPermGroupoid.inv (finPermGroupoid.comp
                (finPermGroupoid.tensorHom (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2))
                  (finPermGroupoid.lunit o1))
                (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o2 o1))))) idx2).val = 2 := by
          rw [fpApply_comp, fpApply_comp, fpApply_comp, fpApply_inv, fpApplyInv_comp]
          have hPfst1 : (fpApplyInv (finPermGroupoid.tensorHom
              (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)) (finPermGroupoid.lunit o1)) idx2).val = 2 := by
            rw [fpApplyInv_tensor_val, dif_neg (by omega), fpApplyInv_lunit_val]; dsimp; omega
          have hPfst : (fpApplyInv (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o2 o1)
              (fpApplyInv (finPermGroupoid.tensorHom
                (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)) (finPermGroupoid.lunit o1)) idx2)).val = 2 := by
            rw [fpApplyInv_mid4_val, hPfst1, ho0, ho2]; dsimp
          have hsh : fpNat (finPermGroupoid.tensorObj finPermGroupoid.unit finPermGroupoid.unit) = 0 := rfl
          have hmid_val : (fpApply (finPermGroupoid.tensorHom
              (finPermGroupoid.id (finPermGroupoid.tensorObj finPermGroupoid.unit finPermGroupoid.unit)) rc)
              (fpApplyInv (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o2 o1)
                (fpApplyInv (finPermGroupoid.tensorHom
                  (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)) (finPermGroupoid.lunit o1)) idx2))).val = 1 := by
            rw [fpApply_tensor_val, dif_neg (by omega)]
            have harg : (⟨(fpApplyInv (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o2 o1)
                (fpApplyInv (finPermGroupoid.tensorHom
                  (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)) (finPermGroupoid.lunit o1)) idx2)).val -
                fpNat (finPermGroupoid.tensorObj finPermGroupoid.unit finPermGroupoid.unit), by omega⟩ :
                Fin (fpNat (finPermGroupoid.tensorObj o2 o1))) = idx2 := by
              apply Fin.ext; dsimp; rw [hPfst, hsh, hidx2]
            rw [harg, hsh, hrc_val]
          have hmid4_val : (fpApply (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o1 o2)
              (fpApply (finPermGroupoid.tensorHom
                (finPermGroupoid.id (finPermGroupoid.tensorObj finPermGroupoid.unit finPermGroupoid.unit)) rc)
                (fpApplyInv (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o2 o1)
                  (fpApplyInv (finPermGroupoid.tensorHom
                    (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)) (finPermGroupoid.lunit o1)) idx2)))).val = 1 := by
            rw [fpApply_mid4_val, hmid_val, ho0, ho1]; dsimp
          rw [fpApply_tensor_val, dif_neg (by omega), fpApply_comp, fpApply_swap01_val, fpApply_lunit_val]
          dsimp
          have hzero : (fpApply (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o1 o2)
              (fpApply (finPermGroupoid.tensorHom
                (finPermGroupoid.id (finPermGroupoid.tensorObj finPermGroupoid.unit finPermGroupoid.unit)) rc)
                (fpApplyInv (mid4 finPermGroupoid finPermGroupoid.unit finPermGroupoid.unit o2 o1)
                  (fpApplyInv (finPermGroupoid.tensorHom
                    (finPermGroupoid.comp swap01 (finPermGroupoid.lunit o2)) (finPermGroupoid.lunit o1)) idx2)))).val -
              fpNat (finPermGroupoid.tensorObj finPermGroupoid.unit o1) = 0 := by omega
          rw [if_pos hzero, ho1]
        rw [hT2]
        dsimp only [P, invTensorRep, r_swap, r_swap_sw, invSwapObj, invTensorObj]
        exact hstep_eval
    rw [← hperm]
    exact hstep
  omega

private theorem incl1_coherence_fst (S : SymMonGroupoid) (m : S.Obj) :
    S.comp (S.tensorHom (S.lunit m) (S.lunit S.unit))
      (S.comp (mid4 S S.unit S.unit m S.unit)
        (S.assoc (S.tensorObj S.unit S.unit) m S.unit)) =
    S.tensorHom (S.comp (S.lunit m) (S.tensorHom (S.lunit S.unit) (S.id m))) (S.id S.unit) := by
  dsimp only [mid4]
  have h1 : S.comp (S.tensorHom (S.lunit m) (S.lunit S.unit))
      (S.inv (S.assoc S.unit m (S.tensorObj S.unit S.unit))) =
      S.comp (S.lunit (S.tensorObj m S.unit))
        (S.tensorHom (S.id S.unit) (S.tensorHom (S.id m) (S.lunit S.unit))) := by
    have hsplit : S.tensorHom (S.lunit m) (S.lunit S.unit) =
        S.comp (S.tensorHom (S.lunit m) (S.id S.unit))
          (S.tensorHom (S.id (S.tensorObj S.unit m)) (S.lunit S.unit)) := by
      rw [← S.tensorHom_comp, S.comp_id, S.id_comp]
    have hl : S.comp (S.tensorHom (S.lunit m) (S.id S.unit)) (S.inv (S.assoc S.unit m S.unit)) =
        S.lunit (S.tensorObj m S.unit) := by
      apply inv_comp_cancel_right S (S.assoc S.unit m S.unit)
      rw [← S.comp_assoc, S.inv_comp, S.comp_id, lunit_tensor]
    rw [hsplit, ← S.comp_assoc, ← S.tensorHom_id S.unit m,
        ← assoc_inv_nat S (S.id S.unit) (S.id m) (S.lunit S.unit), S.comp_assoc, hl]
  have h2 : S.comp (S.tensorHom (S.id S.unit) (S.tensorHom (S.id m) (S.lunit S.unit)))
      (S.tensorHom (S.id S.unit) (S.assoc m S.unit S.unit)) =
      S.tensorHom (S.id S.unit) (S.tensorHom (S.runit m) (S.id S.unit)) := by
    rw [← S.tensorHom_comp, S.id_comp, S.triangle m S.unit]
  have h3 : S.comp (S.tensorHom (S.id S.unit) (S.tensorHom (S.runit m) (S.id S.unit)))
      (S.tensorHom (S.id S.unit) (S.tensorHom (S.braid S.unit m) (S.id S.unit))) =
      S.tensorHom (S.id S.unit) (S.tensorHom (S.lunit m) (S.id S.unit)) := by
    rw [← S.tensorHom_comp, S.id_comp, ← S.tensorHom_comp, S.id_comp, runit_braid]
  have h4 : S.comp (S.tensorHom (S.id S.unit) (S.tensorHom (S.lunit m) (S.id S.unit)))
      (S.tensorHom (S.id S.unit) (S.inv (S.assoc S.unit m S.unit))) =
      S.tensorHom (S.id S.unit) (S.lunit (S.tensorObj m S.unit)) := by
    rw [← S.tensorHom_comp, S.id_comp]
    have hl : S.comp (S.tensorHom (S.lunit m) (S.id S.unit)) (S.inv (S.assoc S.unit m S.unit)) =
        S.lunit (S.tensorObj m S.unit) := by
      apply inv_comp_cancel_right S (S.assoc S.unit m S.unit)
      rw [← S.comp_assoc, S.inv_comp, S.comp_id, lunit_tensor]
    rw [hl]
  simp only [S.comp_assoc]
  rw [h1]
  simp only [← S.comp_assoc]
  rw [S.comp_assoc (S.tensorHom (S.id S.unit) (S.tensorHom (S.id m) (S.lunit S.unit))), h2]
  rw [S.comp_assoc (S.tensorHom (S.id S.unit) (S.tensorHom (S.runit m) (S.id S.unit))), h3]
  rw [S.comp_assoc (S.tensorHom (S.id S.unit) (S.tensorHom (S.lunit m) (S.id S.unit))), h4]
  rw [S.comp_assoc (S.lunit (S.tensorObj m S.unit)), S.lunit_nat (S.lunit (S.tensorObj m S.unit))]
  rw [← S.comp_assoc (S.lunit (S.tensorObj m S.unit)),
      S.comp_assoc (S.lunit (S.tensorObj S.unit (S.tensorObj m S.unit))),
      lunit_tensor S S.unit (S.tensorObj m S.unit)]
  rw [← S.tensorHom_id m S.unit,
      ← S.assoc_nat (S.lunit S.unit) (S.id m) (S.id S.unit)]
  rw [S.comp_assoc (S.lunit (S.tensorObj m S.unit)), lunit_tensor S m S.unit]
  rw [← S.tensorHom_comp, S.id_comp]

private theorem incl1_coherence_snd (S : SymMonGroupoid) (m : S.Obj) :
    S.comp (S.tensorHom (S.lunit S.unit) (S.lunit m))
      (S.comp (mid4 S S.unit S.unit S.unit m)
        (S.comp (S.tensorHom (S.id (S.tensorObj S.unit S.unit)) (S.braid m S.unit))
          (S.assoc (S.tensorObj S.unit S.unit) m S.unit))) =
    S.comp (S.braid m S.unit)
      (S.tensorHom (S.comp (S.lunit m) (S.tensorHom (S.lunit S.unit) (S.id m))) (S.id S.unit)) := by
  have hbraid00 : S.braid S.unit S.unit = S.id (S.tensorObj S.unit S.unit) := by
    apply inv_comp_cancel_left S (S.lunit S.unit)
    rw [lunit_braid, S.comp_id, lunit_zero_eq_runit_zero]
  have hmid : mid4 S S.unit S.unit S.unit m =
      S.id (S.tensorObj (S.tensorObj S.unit S.unit) (S.tensorObj S.unit m)) := by
    dsimp only [mid4]
    rw [hbraid00, S.tensorHom_id, S.tensorHom_id, S.id_comp]
    rw [S.comp_assoc (S.tensorHom (S.id S.unit) (S.assoc S.unit S.unit m)),
        ← S.tensorHom_comp, S.id_comp, S.comp_inv, S.tensorHom_id, S.id_comp, S.inv_comp]
  rw [hmid, S.id_comp]
  apply inv_comp_cancel_left S (S.lunit m)
  rw [S.comp_assoc (S.lunit m) (S.braid m S.unit), lunit_braid]
  have hstep1 : S.comp (S.tensorHom (S.lunit S.unit) (S.lunit m))
      (S.tensorHom (S.id (S.tensorObj S.unit S.unit)) (S.braid m S.unit)) =
      S.comp (S.tensorHom (S.id S.unit) (S.runit m))
        (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj m S.unit))) := by
    rw [← S.tensorHom_comp, S.comp_id, lunit_braid, ← S.tensorHom_comp, S.id_comp, S.comp_id]
  rw [S.comp_assoc (S.tensorHom (S.lunit S.unit) (S.lunit m)), hstep1]
  rw [S.comp_assoc (S.lunit m), S.comp_assoc (S.lunit m), S.lunit_nat (S.runit m)]
  rw [← S.comp_assoc (S.runit m), ← S.comp_assoc (S.runit m)]
  rw [← S.comp_assoc (S.lunit (S.tensorObj m S.unit))]
  rw [← S.tensorHom_id m S.unit, ← S.assoc_nat (S.lunit S.unit) (S.id m) (S.id S.unit)]
  rw [S.comp_assoc (S.lunit (S.tensorObj m S.unit)), lunit_tensor S m S.unit]
  rw [← S.tensorHom_comp, S.id_comp]

private theorem part3_null_homotopies (S : SymMonGroupoid) :
    (∃ ε : (m : S.Obj) →
        InvHom S (S.unit, S.unit) (invTensorObj S (m, S.unit) (invSwapObj S (m, S.unit))),
      ∀ (m m' : S.Obj) (f : S.Hom m m'),
        invComp S (invTensor S (incl1Hom S f) (invSwap S (incl1Hom S f))) (ε m) = ε m') ∧
    (∃ δ : (X : S.Obj × S.Obj) → InvHom S (S.unit, S.unit) (invDiagObj S X),
      ∀ (X Y : S.Obj × S.Obj) (φ : InvHom S X Y),
        invComp S (invDiagHom S φ) (δ X) = δ Y) := by
  constructor
  · refine ⟨fun m => Quot.mk _
      { shift := m
        fstHom := S.id (S.tensorObj m S.unit)
        sndHom := S.braid m S.unit }, ?_⟩
    intro m m' f
    apply Quot.sound
    refine ⟨S.comp f (S.comp (S.lunit m) (S.tensorHom (S.lunit S.unit) (S.id m))), ?_, ?_⟩
    · dsimp [invCompRep, invTensorRep, invTensorObj, invSwapObj]
      rw [S.id_comp, S.tensorHom_id, S.id_comp]
      have hfsplit : S.tensorHom (S.comp f (S.lunit m)) (S.lunit S.unit) =
          S.comp (S.tensorHom f (S.id S.unit)) (S.tensorHom (S.lunit m) (S.lunit S.unit)) := by
        rw [← S.tensorHom_comp, S.id_comp]
      rw [hfsplit, ← S.comp_assoc, ← S.comp_assoc, incl1_coherence_fst S m]
      rw [← S.tensorHom_comp, S.id_comp]
    · dsimp [invCompRep, invTensorRep, invTensorObj, invSwapObj]
      have hfsplit : S.tensorHom (S.lunit S.unit) (S.comp f (S.lunit m)) =
          S.comp (S.tensorHom (S.id S.unit) f) (S.tensorHom (S.lunit S.unit) (S.lunit m)) := by
        rw [← S.tensorHom_comp, S.id_comp]
      rw [hfsplit, ← S.comp_assoc, ← S.comp_assoc]
      rw [incl1_coherence_snd S m]
      rw [S.comp_assoc (S.tensorHom (S.id S.unit) f), ← S.braid_nat f (S.id S.unit), ← S.comp_assoc, ← S.tensorHom_comp, S.id_comp]
  · refine ⟨fun X => Quot.mk _
      { shift := S.tensorObj X.1 X.2
        fstHom := S.runit (S.tensorObj X.1 X.2)
        sndHom := S.runit (S.tensorObj X.1 X.2) }, ?_⟩
    intro X Y φ
    induction φ using Quot.ind with
    | _ r =>
      apply Quot.sound
      refine ⟨S.comp (S.tensorHom r.fstHom r.sndHom) (mid4 S r.shift r.shift X.1 X.2), ?_, ?_⟩
      · dsimp [invCompRep, invDiagObj]
        rw [S.runit_nat, ← S.comp_assoc, runit_tensor S (S.tensorObj r.shift r.shift) (S.tensorObj X.1 X.2),
            S.comp_assoc]
      · dsimp [invCompRep, invDiagObj]
        rw [S.runit_nat, ← S.comp_assoc, runit_tensor S (S.tensorObj r.shift r.shift) (S.tensorObj X.1 X.2),
            S.comp_assoc]

/-! ### 5. Part 4: Pointwise inverse morphism on `π₀(S⁻¹S)` and group-completion uniqueness -/

private theorem part4_pointwise_and_uniqueness :
    (∀ (S : SymMonGroupoid) (X : S.Obj × S.Obj),
      Nonempty (InvHom S (S.unit, S.unit) (invTensorObj S X (invSwapObj S X)))) ∧
    (∀ {M G : Type} (gMul : G → G → G) (gOne : G) (gInv : G → G),
      (∀ x y z : G, gMul (gMul x y) z = gMul x (gMul y z)) →
      (∀ x y : G, gMul x y = gMul y x) →
      (∀ x : G, gMul gOne x = x) →
      (∀ x : G, gMul x (gInv x) = gOne) →
      ∀ (i : M → G) (ι : G → G),
      (∀ x : G, ∃ a b : M, x = gMul (i a) (gInv (i b))) →
      (∀ x y : G, ι (gMul x y) = gMul (ι x) (ι y)) →
      ι gOne = gOne →
      (∀ a : M, gMul (i a) (ι (i a)) = gOne) →
      ∀ x : G, gMul x (ι x) = gOne ∧ ι x = gInv x) := by
  constructor
  · intro S X
    exact ⟨Quot.mk _
      { shift := S.tensorObj X.1 X.2
        fstHom := S.runit (S.tensorObj X.1 X.2)
        sndHom := S.comp (S.braid X.1 X.2) (S.runit (S.tensorObj X.1 X.2)) }⟩
  · intro M G gMul gOne gInv hassoc hcomm hone hinv i ι hgen hι_mul hι_one hι_i x
    have hone_r : ∀ y : G, gMul y gOne = y := fun y => by rw [hcomm, hone]
    have hinv_l : ∀ y : G, gMul (gInv y) y = gOne := fun y => by rw [hcomm, hinv]
    have huniq_inv : ∀ y z : G, gMul y z = gOne → z = gInv y := by
      intro y z hyz
      calc z = gMul gOne z := (hone z).symm
        _ = gMul (gMul (gInv y) y) z := by rw [hinv_l]
        _ = gMul (gInv y) (gMul y z) := hassoc _ _ _
        _ = gMul (gInv y) gOne := by rw [hyz]
        _ = gInv y := hone_r _
    have hinv_inv : ∀ y : G, gInv (gInv y) = y := by
      intro y
      exact (huniq_inv (gInv y) y (hinv_l y)).symm
    have hι_inv : ∀ y : G, ι (gInv y) = gInv (ι y) := by
      intro y
      apply huniq_inv (ι y) (ι (gInv y))
      rw [← hι_mul, hinv, hι_one]
    rcases hgen x with ⟨a, b, rfl⟩
    have hιa : ι (i a) = gInv (i a) := huniq_inv (i a) (ι (i a)) (hι_i a)
    have hιb : ι (i b) = gInv (i b) := huniq_inv (i b) (ι (i b)) (hι_i b)
    have hmul : gMul (gMul (i a) (gInv (i b))) (ι (gMul (i a) (gInv (i b)))) = gOne := by
      rw [hι_mul, hι_inv, hιa, hιb, hinv_inv]
      calc gMul (gMul (i a) (gInv (i b))) (gMul (gInv (i a)) (i b))
          = gMul (i a) (gMul (gInv (i b)) (gMul (gInv (i a)) (i b))) := hassoc _ _ _
        _ = gMul (i a) (gMul (gInv (i b)) (gMul (i b) (gInv (i a)))) := by rw [hcomm (gInv (i a)) (i b)]
        _ = gMul (i a) (gMul (gMul (gInv (i b)) (i b)) (gInv (i a))) := by rw [hassoc (gInv (i b)) (i b) (gInv (i a))]
        _ = gMul (i a) (gMul gOne (gInv (i a))) := by rw [hinv_l]
        _ = gMul (i a) (gInv (i a)) := by rw [hone]
        _ = gOne := hinv _
    exact ⟨hmul, huniq_inv _ _ hmul⟩

/-! ### 6. Final solution theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_463136.main :=
  ⟨part1_invCat, part2_thomason_obstruction, part3_null_homotopies, part4_pointwise_and_uniqueness⟩
