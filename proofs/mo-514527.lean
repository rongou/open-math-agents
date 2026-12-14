import OMAStatements.S_mo_514527

/-!
# Proof of mo-514527: Products, Coproducts, and Biproducts in `Int(C)`
-/

namespace OMA.P_mo_514527

open OMA.S_mo_514527

/-! ### Section 1: `castHom` algebra and derived `StrictTracedSMC` laws -/

section CastHom

variable {Obj : Type} {Hom : Obj → Obj → Type}

theorem castHom_rfl {A B : Obj} (f : Hom A B) :
    castHom (rfl : A = A) (rfl : B = B) f = f := rfl

theorem castHom_trans {A₁ A₂ A₃ B₁ B₂ B₃ : Obj}
    (hA₁ : A₁ = A₂) (hA₂ : A₂ = A₃) (hB₁ : B₁ = B₂) (hB₂ : B₂ = B₃) (f : Hom A₁ B₁) :
    castHom hA₂ hB₂ (castHom hA₁ hB₁ f) = castHom (hA₁.trans hA₂) (hB₁.trans hB₂) f := by
  cases hA₁; cases hA₂; cases hB₁; cases hB₂; rfl

theorem castHom_inj {A A' B B' : Obj} (hA : A = A') (hB : B = B') {f g : Hom A B}
    (h : castHom hA hB f = castHom hA hB g) : f = g := by
  cases hA; cases hB; exact h

theorem castHom_eq_iff {A A' B B' : Obj} (hA : A = A') (hB : B = B')
    (f : Hom A B) (g : Hom A' B') :
    castHom hA hB f = g ↔ f = castHom hA.symm hB.symm g := by
  cases hA; cases hB; rfl

theorem castHom_id (C : Cat) {A A' : C.Obj} (h : A = A') :
    castHom h h (C.id A) = C.id A' := by
  cases h; rfl

theorem castHom_comp (C : Cat) {A A' B B' D D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (g : C.Hom B D) (f : C.Hom A B) :
    C.comp (castHom hB hD g) (castHom hA hB f) = castHom hA hD (C.comp g f) := by
  cases hA; cases hB; cases hD; rfl

theorem castHom_comp_left (C : Cat) {A B B' D D' : C.Obj}
    (hB : B = B') (hD : D = D') (g : C.Hom B D) (f : C.Hom A B') :
    C.comp (castHom hB hD g) f = castHom rfl hD (C.comp g (castHom rfl hB.symm f)) := by
  cases hB; cases hD; rfl

theorem castHom_comp_right (C : Cat) {A A' B B' D : C.Obj}
    (hA : A = A') (hB : B = B') (g : C.Hom B' D) (f : C.Hom A B) :
    C.comp g (castHom hA hB f) = castHom hA rfl (C.comp (castHom hB.symm rfl g) f) := by
  cases hA; cases hB; rfl

theorem castHom_tensor (C : StrictTracedSMC) {A A' B B' D D' E E' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D') (hE : E = E')
    (f : C.Hom A B) (g : C.Hom D E) :
    C.tensorHom (castHom hA hB f) (castHom hD hE g) =
      castHom (congrArg₂ C.tensorObj hA hD) (congrArg₂ C.tensorObj hB hE) (C.tensorHom f g) := by
  cases hA; cases hB; cases hD; cases hE; rfl

theorem castHom_tensor_left (C : StrictTracedSMC) {A A' B B' D E : C.Obj}
    (hA : A = A') (hB : B = B') (f : C.Hom A B) (g : C.Hom D E) :
    C.tensorHom (castHom hA hB f) g =
      castHom (congrArg (fun t => C.tensorObj t D) hA)
        (congrArg (fun t => C.tensorObj t E) hB) (C.tensorHom f g) := by
  cases hA; cases hB; rfl

theorem castHom_tensor_right (C : StrictTracedSMC) {A B D D' E E' : C.Obj}
    (hD : D = D') (hE : E = E') (f : C.Hom A B) (g : C.Hom D E) :
    C.tensorHom f (castHom hD hE g) =
      castHom (congrArg (C.tensorObj A) hD)
        (congrArg (C.tensorObj B) hE) (C.tensorHom f g) := by
  cases hD; cases hE; rfl

theorem tensorHom_comp_id_right (C : StrictTracedSMC) {A B D U : C.Obj}
    (g : C.Hom B D) (f : C.Hom A B) :
    C.tensorHom (C.comp g f) (C.id U) =
      C.comp (C.tensorHom g (C.id U)) (C.tensorHom f (C.id U)) := by
  rw [C.tensor_comp, C.id_comp]

theorem castHom_trace (C : StrictTracedSMC) {A A' B B' U U' : C.Obj}
    (hA : A = A') (hB : B = B') (hU : U = U')
    (f : C.Hom (C.tensorObj A U) (C.tensorObj B U)) :
    C.trace (castHom (congrArg₂ C.tensorObj hA hU) (congrArg₂ C.tensorObj hB hU) f) =
      castHom hA hB (C.trace f) := by
  cases hA; cases hB; cases hU; rfl

end CastHom

section SMCLaws

variable (C : StrictTracedSMC)

/-- Helper: `(id A ⊗ σ_{B, D})` on `(A ⊗ B) ⊗ D → (A ⊗ D) ⊗ B`. -/
def symm23 (A B D : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj A B) D) (C.tensorObj (C.tensorObj A D) B) :=
  castHom (C.tensor_assoc A B D).symm (C.tensor_assoc A D B).symm
    (C.tensorHom (C.id A) (C.symm B D))

theorem symm23_symm23 (A B D : C.Obj) :
    C.comp (symm23 C A D B) (symm23 C A B D) = C.id (C.tensorObj (C.tensorObj A B) D) := by
  unfold symm23
  rw [castHom_comp, C.tensor_comp, C.id_comp, C.symm_symm, C.tensor_id, castHom_id]

theorem symm23_nat {A A' B B' D D' : C.Obj}
    (f : C.Hom A A') (g : C.Hom B B') (h : C.Hom D D') :
    C.comp (symm23 C A' B' D') (C.tensorHom (C.tensorHom f g) h) =
      C.comp (C.tensorHom (C.tensorHom f h) g) (symm23 C A B D) := by
  unfold symm23
  have h1 : C.tensorHom (C.tensorHom f g) h =
      castHom (C.tensor_assoc A B D).symm (C.tensor_assoc A' B' D').symm
        (C.tensorHom f (C.tensorHom g h)) := by
    rw [← C.tensorHom_assoc, castHom_trans]; rfl
  have h2 : C.tensorHom (C.tensorHom f h) g =
      castHom (C.tensor_assoc A D B).symm (C.tensor_assoc A' D' B').symm
        (C.tensorHom f (C.tensorHom h g)) := by
    rw [← C.tensorHom_assoc, castHom_trans]; rfl
  rw [h1, h2, castHom_comp, castHom_comp, C.tensor_comp, C.tensor_comp,
    C.id_comp, C.comp_id, C.symm_nat]

theorem symm_tensor_left (A B D : C.Obj) :
    C.comp (C.tensorHom (C.symm A D) (C.id B)) (symm23 C A B D) =
      castHom rfl (C.tensor_assoc D A B).symm (C.symm (C.tensorObj A B) D) := by
  have hR := C.symm_tensor_right D A B
  have h1 : C.comp (C.comp (symm23 C A D B) (C.tensorHom (C.symm D A) (C.id B)))
      (C.comp (C.tensorHom (C.symm A D) (C.id B)) (symm23 C A B D)) =
      C.id (C.tensorObj (C.tensorObj A B) D) := by
    rw [C.assoc, ← C.assoc (C.tensorHom (C.symm D A) (C.id B)),
      C.tensor_comp, C.symm_symm, C.id_comp, C.tensor_id, C.id_comp, symm23_symm23]
  have h3 : C.comp (castHom (C.tensor_assoc D A B).symm rfl (C.symm D (C.tensorObj A B)))
      (C.comp (C.tensorHom (C.symm A D) (C.id B)) (symm23 C A B D)) =
      C.id (C.tensorObj (C.tensorObj A B) D) := by
    rw [← hR]; exact h1
  have h4 := congrArg (C.comp (castHom rfl (C.tensor_assoc D A B).symm (C.symm (C.tensorObj A B) D))) h3
  rw [← C.assoc, castHom_comp, C.symm_symm, castHom_id, C.id_comp, C.comp_id] at h4
  exact h4

theorem symm_unit_right (A : C.Obj) :
    castHom (C.tensor_unit A) (C.unit_tensor A) (C.symm A C.unit) = C.id A := by
  have h := C.symm_unit_left A
  have h1 : C.comp (castHom (C.tensor_unit A) (C.unit_tensor A) (C.symm A C.unit))
      (castHom (C.unit_tensor A) (C.tensor_unit A) (C.symm C.unit A)) = C.id A := by
    rw [castHom_comp, C.symm_symm, castHom_id]
  rw [h, C.comp_id] at h1
  exact h1

/-- Yang-Baxter / Reidemeister III on `(A ⊗ B) ⊗ D → (D ⊗ B) ⊗ A`. -/
theorem symm_yang_baxter (A B D : C.Obj) :
    C.comp (C.tensorHom (C.symm B D) (C.id A))
      (C.comp (symm23 C B A D) (C.tensorHom (C.symm A B) (C.id D))) =
    C.comp (symm23 C D A B)
      (C.comp (C.tensorHom (C.symm A D) (C.id B)) (symm23 C A B D)) := by
  rw [← C.assoc, symm_tensor_left C B A D, symm_tensor_left C A B D]
  unfold symm23
  rw [castHom_comp, castHom_comp_left, castHom_rfl, C.symm_nat (C.symm A B) (C.id D)]

/-- Right superposition of trace: `(Tr^U f) ⊗ id D`. -/
theorem trace_superpose_right {A B D U : C.Obj}
    (f : C.Hom (C.tensorObj A U) (C.tensorObj B U)) :
    C.tensorHom (C.trace f) (C.id D) =
      C.trace (C.comp (symm23 C B U D) (C.comp (C.tensorHom f (C.id D)) (symm23 C A D U))) := by
  have hnat : C.tensorHom (C.trace f) (C.id D) =
      C.comp (C.symm D B) (C.comp (C.tensorHom (C.id D) (C.trace f)) (C.symm A D)) := by
    rw [← C.symm_nat (C.trace f) (C.id D), ← C.assoc, C.symm_symm, C.id_comp]
  rw [hnat, C.trace_superpose, ← C.trace_tight_right, ← C.trace_tight_left]
  congr 1
  have hL : C.tensorHom (C.symm D B) (C.id U) =
      C.comp (symm23 C B U D) (castHom (C.tensor_assoc D B U).symm rfl (C.symm D (C.tensorObj B U))) := by
    have hR : C.comp (symm23 C B D U) (C.tensorHom (C.symm D B) (C.id U)) =
        castHom (C.tensor_assoc D B U).symm rfl (C.symm D (C.tensorObj B U)) :=
      C.symm_tensor_right D B U
    have h1 := congrArg (C.comp (symm23 C B U D)) hR
    rw [← C.assoc, symm23_symm23, C.id_comp] at h1
    exact h1
  have hR : C.tensorHom (C.symm A D) (C.id U) =
      C.comp (castHom rfl (C.tensor_assoc D A U).symm (C.symm (C.tensorObj A U) D)) (symm23 C A D U) := by
    have hS := symm_tensor_left C A U D
    have h1 := congrArg (fun x => C.comp x (symm23 C A D U)) hS
    rw [C.assoc, symm23_symm23, C.comp_id] at h1
    exact h1
  rw [hL, hR, C.assoc]
  congr 1
  rw [← C.assoc (castHom (C.tensor_assoc D B U).symm rfl _),
    ← C.assoc (C.comp (castHom (C.tensor_assoc D B U).symm rfl _) _)]
  congr 1
  rw [C.assoc, castHom_comp, castHom_comp, castHom_rfl]
  have hsn := C.symm_nat f (C.id D)
  have hsn2 := congrArg (C.comp (C.symm D (C.tensorObj B U))) hsn
  rw [← C.assoc, C.symm_symm, C.id_comp] at hsn2
  exact hsn2.symm

/-- Swap the 2nd and 3rd wires in `((A ⊗ P) ⊗ Q) ⊗ R`. -/
def swap23 (A P Q R : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj (C.tensorObj A P) Q) R)
          (C.tensorObj (C.tensorObj (C.tensorObj A Q) P) R) :=
  C.tensorHom (symm23 C A P Q) (C.id R)

/-- Swap the 3rd and 4th wires in `((A ⊗ P) ⊗ Q) ⊗ R`. -/
def swap34 (A P Q R : C.Obj) :
    C.Hom (C.tensorObj (C.tensorObj (C.tensorObj A P) Q) R)
          (C.tensorObj (C.tensorObj (C.tensorObj A P) R) Q) :=
  symm23 C (C.tensorObj A P) Q R

theorem swap23_swap23 (A P Q R : C.Obj) :
    C.comp (swap23 C A Q P R) (swap23 C A P Q R) =
      C.id (C.tensorObj (C.tensorObj (C.tensorObj A P) Q) R) := by
  unfold swap23
  rw [C.tensor_comp, symm23_symm23, C.id_comp, C.tensor_id]

theorem swap34_swap34 (A P Q R : C.Obj) :
    C.comp (swap34 C A P R Q) (swap34 C A P Q R) =
      C.id (C.tensorObj (C.tensorObj (C.tensorObj A P) Q) R) :=
  symm23_symm23 C (C.tensorObj A P) Q R

theorem swap34_nat {A A' P P' Q R : C.Obj}
    (f : C.Hom (C.tensorObj A P) (C.tensorObj A' P')) :
    C.comp (swap34 C A' P' Q R) (C.tensorHom (C.tensorHom f (C.id Q)) (C.id R)) =
      C.comp (C.tensorHom (C.tensorHom f (C.id R)) (C.id Q)) (swap34 C A P Q R) :=
  symm23_nat C f (C.id Q) (C.id R)

private theorem assoc4 (A X Y Z : C.Obj) :
    C.tensorObj (C.tensorObj (C.tensorObj A X) Y) Z =
      C.tensorObj A (C.tensorObj (C.tensorObj X Y) Z) := by
  rw [C.tensor_assoc, C.tensor_assoc, C.tensor_assoc]

private theorem swap23_as_tensorL (A X Y Z : C.Obj) :
    swap23 C A X Y Z =
      castHom (assoc4 C A X Y Z).symm (assoc4 C A Y X Z).symm
        (C.tensorHom (C.id A) (C.tensorHom (C.symm X Y) (C.id Z))) := by
  unfold swap23 symm23
  have h1 : C.tensorHom (C.id A) (C.tensorHom (C.symm X Y) (C.id Z)) =
      castHom (C.tensor_assoc A (C.tensorObj X Y) Z) (C.tensor_assoc A (C.tensorObj Y X) Z)
        (C.tensorHom (C.tensorHom (C.id A) (C.symm X Y)) (C.id Z)) :=
    (C.tensorHom_assoc (C.id A) (C.symm X Y) (C.id Z)).symm
  rw [h1, castHom_trans, castHom_tensor_left]

private theorem swap34_as_tensorL (A X Y Z : C.Obj) :
    swap34 C A X Y Z =
      castHom (assoc4 C A X Y Z).symm (assoc4 C A X Z Y).symm
        (C.tensorHom (C.id A) (symm23 C X Y Z)) := by
  unfold swap34 symm23
  have h1 : C.tensorHom (C.id A) (C.tensorHom (C.id X) (C.symm Y Z)) =
      castHom (C.tensor_assoc A X (C.tensorObj Y Z)) (C.tensor_assoc A X (C.tensorObj Z Y))
        (C.tensorHom (C.tensorHom (C.id A) (C.id X)) (C.symm Y Z)) :=
    (C.tensorHom_assoc (C.id A) (C.id X) (C.symm Y Z)).symm
  rw [castHom_tensor_right, castHom_trans, h1, C.tensor_id, castHom_trans]

/-- Yang-Baxter on wires (2, 3, 4) of `((A ⊗ P) ⊗ Q) ⊗ R → ((A ⊗ R) ⊗ Q) ⊗ P`. -/
theorem swap234_yang_baxter (A P Q R : C.Obj) :
    C.comp (swap23 C A Q R P) (C.comp (swap34 C A Q P R) (swap23 C A P Q R)) =
    C.comp (swap34 C A R P Q) (C.comp (swap23 C A P R Q) (swap34 C A P Q R)) := by
  rw [swap23_as_tensorL, swap34_as_tensorL, swap23_as_tensorL,
    swap34_as_tensorL, swap23_as_tensorL, swap34_as_tensorL]
  rw [castHom_comp, castHom_comp, castHom_comp, castHom_comp]
  rw [C.tensor_comp, C.tensor_comp, C.tensor_comp, C.tensor_comp]
  simp only [C.id_comp]
  rw [symm_yang_baxter]

/-- Swapping the two trace variables in a double trace `Tr^V (Tr^U f)`. -/
theorem trace_swap {A B U V : C.Obj}
    (f : C.Hom (C.tensorObj (C.tensorObj A V) U) (C.tensorObj (C.tensorObj B V) U)) :
    C.trace (C.trace f) =
      C.trace (C.trace (C.comp (symm23 C B V U) (C.comp f (symm23 C A U V)))) := by
  have h1 : C.trace (C.trace f) =
      C.trace (castHom (C.tensor_assoc A V U) (C.tensor_assoc B V U) f) := by
    rw [C.trace_vanish_tensor, castHom_trans]; rfl
  have h2 : C.trace (castHom (C.tensor_assoc A V U) (C.tensor_assoc B V U) f) =
      C.trace (C.comp (C.tensorHom (C.id B) (C.symm V U))
        (C.comp (castHom (C.tensor_assoc A V U) (C.tensor_assoc B V U) f)
          (C.tensorHom (C.id A) (C.symm U V)))) := by
    rw [← C.trace_slide, C.assoc, C.tensor_comp, C.id_comp, C.symm_symm, C.tensor_id, C.comp_id]
  rw [h1, h2, C.trace_vanish_tensor]
  congr 1; congr 1
  unfold symm23
  have hcast : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : C.Obj}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) (hW : W₁ = W₂)
      (a : C.Hom Z₂ W₂) (b : C.Hom Y₁ Z₁) (c : C.Hom X₂ Y₂),
      castHom hX.symm hW.symm (C.comp a (C.comp (castHom hY hZ b) c)) =
        C.comp (castHom hZ.symm hW.symm a) (C.comp b (castHom hX.symm hY.symm c)) := by
    intro _ _ _ _ _ _ _ _ hX hY hZ hW a b c
    cases hX; cases hY; cases hZ; cases hW; rfl
  exact hcast (C.tensor_assoc A U V) (C.tensor_assoc A V U)
    (C.tensor_assoc B V U) (C.tensor_assoc B U V) _ f _

end SMCLaws

/-! ### Section 2: The Joyal-Street-Verity category `IntCat C` -/

section IntCatSection

variable (C : StrictTracedSMC)

theorem intComp_id_left {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    intComp C (intId C Y) f = f := by
  dsimp [IntHom] at f
  unfold intComp intId
  change C.trace (C.comp (symm23 C Y.1 Y.2 X.2)
    (C.comp (C.tensorHom (C.id (C.tensorObj Y.1 Y.2)) (C.id X.2))
      (C.comp (symm23 C Y.1 X.2 Y.2)
        (C.comp (C.tensorHom f (C.id Y.2)) (symm23 C X.1 Y.2 Y.2))))) = f
  rw [C.tensor_id, C.id_comp, ← C.assoc (symm23 C Y.1 Y.2 X.2), symm23_symm23, C.id_comp,
    C.trace_tight_left]
  unfold symm23
  rw [← C.trace_superpose, C.trace_yank, C.tensor_id, C.comp_id]

theorem intComp_id_right {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    intComp C f (intId C X) = f := by
  dsimp [IntHom] at f
  unfold intComp intId
  change C.trace (C.comp (symm23 C Y.1 X.2 X.2)
    (C.comp (C.tensorHom f (C.id X.2))
      (C.comp (symm23 C X.1 X.2 Y.2)
        (C.comp (C.tensorHom (C.id (C.tensorObj X.1 X.2)) (C.id Y.2))
          (symm23 C X.1 Y.2 X.2))))) = f
  rw [C.tensor_id, C.id_comp, symm23_symm23, C.comp_id, C.trace_tight_right]
  unfold symm23
  rw [← C.trace_superpose, C.trace_yank, C.tensor_id, C.id_comp]

theorem intComp_assoc {X Y Z W : C.Obj × C.Obj}
    (h : IntHom C Z W) (g : IntHom C Y Z) (f : IntHom C X Y) :
    intComp C (intComp C h g) f = intComp C h (intComp C g f) := by
  dsimp [IntHom] at h g f
  -- Express both sides as double traces `Tr^{Y.2} (Tr^{Z.2} ...)`
  have hLHS : intComp C (intComp C h g) f =
      C.trace (C.trace
        (C.comp (swap23 C W.1 Y.2 X.2 Z.2)
          (C.comp (swap34 C W.1 Y.2 Z.2 X.2)
            (C.comp (swap23 C W.1 Z.2 Y.2 X.2)
              (C.comp (C.tensorHom (C.tensorHom h (C.id Y.2)) (C.id X.2))
                (C.comp (swap23 C Z.1 Y.2 W.2 X.2)
                  (C.comp (C.tensorHom (C.tensorHom g (C.id W.2)) (C.id X.2))
                    (C.comp (swap23 C Y.1 W.2 Z.2 X.2)
                      (C.comp (swap34 C Y.1 W.2 X.2 Z.2)
                        (C.comp (swap23 C Y.1 X.2 W.2 Z.2)
                          (C.comp (C.tensorHom (C.tensorHom f (C.id W.2)) (C.id Z.2))
                            (swap23 C X.1 W.2 Y.2 Z.2)))))))))))) := by
    unfold intComp
    change C.trace (C.comp (symm23 C W.1 Y.2 X.2)
      (C.comp (C.tensorHom (C.trace (C.comp (symm23 C W.1 Z.2 Y.2)
        (C.comp (C.tensorHom h (C.id Y.2))
          (C.comp (symm23 C Z.1 Y.2 W.2)
            (C.comp (C.tensorHom g (C.id W.2)) (symm23 C Y.1 W.2 Z.2)))))) (C.id X.2))
        (C.comp (symm23 C Y.1 X.2 W.2)
          (C.comp (C.tensorHom f (C.id W.2)) (symm23 C X.1 W.2 Y.2))))) = _
    rw [trace_superpose_right]
    rw [← C.trace_tight_right, ← C.trace_tight_left]
    congr 1; congr 1
    simp only [tensorHom_comp_id_right, C.assoc]
    rfl
  have hRHS : intComp C h (intComp C g f) =
      C.trace (C.trace
        (C.comp (swap23 C W.1 Z.2 X.2 Y.2)
          (C.comp (C.tensorHom (C.tensorHom h (C.id X.2)) (C.id Y.2))
            (C.comp (swap23 C Z.1 X.2 W.2 Y.2)
              (C.comp (swap34 C Z.1 X.2 Y.2 W.2)
                (C.comp (swap23 C Z.1 Y.2 X.2 W.2)
                  (C.comp (C.tensorHom (C.tensorHom g (C.id X.2)) (C.id W.2))
                    (C.comp (swap23 C Y.1 X.2 Z.2 W.2)
                      (C.comp (C.tensorHom (C.tensorHom f (C.id Z.2)) (C.id W.2))
                        (C.comp (swap23 C X.1 Z.2 Y.2 W.2)
                          (C.comp (swap34 C X.1 Z.2 W.2 Y.2)
                            (swap23 C X.1 W.2 Z.2 Y.2)))))))))))) := by
    unfold intComp
    change C.trace (C.comp (symm23 C W.1 Z.2 X.2)
      (C.comp (C.tensorHom h (C.id X.2))
        (C.comp (symm23 C Z.1 X.2 W.2)
          (C.comp (C.tensorHom (C.trace (C.comp (symm23 C Z.1 Y.2 X.2)
            (C.comp (C.tensorHom g (C.id X.2))
              (C.comp (symm23 C Y.1 X.2 Z.2)
                (C.comp (C.tensorHom f (C.id Z.2)) (symm23 C X.1 Z.2 Y.2)))))) (C.id W.2))
            (symm23 C X.1 W.2 Z.2))))) = _
    rw [trace_superpose_right]
    rw [← C.trace_tight_right, ← C.trace_tight_left, ← C.trace_tight_left, ← C.trace_tight_left]
    congr 1; congr 1
    simp only [tensorHom_comp_id_right, C.assoc]
    rfl
  rw [hLHS, hRHS]
  refine Eq.trans ?_ (trace_swap C _).symm
  congr 1; congr 1
  -- Step 1: top 3 swaps (above `h`)
  have stepTop :
      C.comp (swap34 C W.1 X.2 Z.2 Y.2)
        (C.comp (swap23 C W.1 Z.2 X.2 Y.2) (swap34 C W.1 Z.2 Y.2 X.2)) =
      C.comp (swap23 C W.1 Y.2 X.2 Z.2)
        (C.comp (swap34 C W.1 Y.2 Z.2 X.2) (swap23 C W.1 Z.2 Y.2 X.2)) :=
    (swap234_yang_baxter C W.1 Z.2 Y.2 X.2).symm
  -- Step 2: between `g` and `h`
  have stepGH :
      C.comp (swap23 C Z.1 X.2 W.2 Y.2)
        (C.comp (swap34 C Z.1 X.2 Y.2 W.2)
          (C.comp (swap23 C Z.1 Y.2 X.2 W.2) (swap34 C Z.1 Y.2 W.2 X.2))) =
      C.comp (swap34 C Z.1 W.2 Y.2 X.2) (swap23 C Z.1 Y.2 W.2 X.2) := by
    have h0 := congrArg (fun x => C.comp x (swap34 C Z.1 Y.2 W.2 X.2))
      (swap234_yang_baxter C Z.1 Y.2 X.2 W.2)
    simp only [C.assoc, swap34_swap34, C.comp_id] at h0
    exact h0
  -- Step 3: between `f` and `g`
  have stepFG :
      C.comp (swap34 C Y.1 Z.2 X.2 W.2)
        (C.comp (swap23 C Y.1 X.2 Z.2 W.2) (swap34 C Y.1 X.2 W.2 Z.2)) =
      C.comp (swap23 C Y.1 W.2 Z.2 X.2)
        (C.comp (swap34 C Y.1 W.2 X.2 Z.2) (swap23 C Y.1 X.2 W.2 Z.2)) :=
    (swap234_yang_baxter C Y.1 X.2 W.2 Z.2).symm
  -- Step 4: bottom 4 swaps (below `f`)
  have stepBot :
      C.comp (swap23 C X.1 Z.2 Y.2 W.2)
        (C.comp (swap34 C X.1 Z.2 W.2 Y.2)
          (C.comp (swap23 C X.1 W.2 Z.2 Y.2) (swap34 C X.1 W.2 Y.2 Z.2))) =
      C.comp (swap34 C X.1 Y.2 W.2 Z.2) (swap23 C X.1 W.2 Y.2 Z.2) := by
    rw [← swap234_yang_baxter C X.1 W.2 Y.2 Z.2, ← C.assoc (swap23 C X.1 Z.2 Y.2 W.2),
      swap23_swap23, C.id_comp]
  -- Chain the 4 steps with `swap34_nat` across `h`, `g`, `f`!
  change _ = C.comp (swap34 C W.1 X.2 Z.2 Y.2) (C.comp _ (swap34 C X.1 W.2 Y.2 Z.2))
  simp only [C.assoc]
  -- Pull bottom `swap34` through `stepBot` and `f`:
  have hBot : C.comp (C.tensorHom (C.tensorHom f (C.id Z.2)) (C.id W.2))
      (C.comp (swap23 C X.1 Z.2 Y.2 W.2)
        (C.comp (swap34 C X.1 Z.2 W.2 Y.2)
          (C.comp (swap23 C X.1 W.2 Z.2 Y.2) (swap34 C X.1 W.2 Y.2 Z.2)))) =
      C.comp (swap34 C Y.1 X.2 W.2 Z.2)
        (C.comp (C.tensorHom (C.tensorHom f (C.id W.2)) (C.id Z.2))
          (swap23 C X.1 W.2 Y.2 Z.2)) := by
    rw [stepBot, ← C.assoc, ← swap34_nat, C.assoc]
  -- Pull `swap34` across `g`:
  have hG : C.tensorHom (C.tensorHom g (C.id X.2)) (C.id W.2) =
      C.comp (swap34 C Z.1 Y.2 W.2 X.2)
        (C.comp (C.tensorHom (C.tensorHom g (C.id W.2)) (C.id X.2))
          (swap34 C Y.1 Z.2 X.2 W.2)) := by
    rw [← C.assoc, swap34_nat C g, C.assoc, swap34_swap34, C.comp_id]
  -- Pull `swap34` across `h`:
  have hH : C.comp (C.tensorHom (C.tensorHom h (C.id X.2)) (C.id Y.2))
      (swap34 C Z.1 W.2 Y.2 X.2) =
      C.comp (swap34 C W.1 Z.2 Y.2 X.2)
        (C.tensorHom (C.tensorHom h (C.id Y.2)) (C.id X.2)) :=
    (swap34_nat C h).symm
  rw [hBot]
  rw [hG]
  simp only [C.assoc]
  have h1 := congrArg (fun x => C.comp x
    (C.comp (C.tensorHom (C.tensorHom f (C.id W.2)) (C.id Z.2)) (swap23 C X.1 W.2 Y.2 Z.2))) stepFG
  simp only [C.assoc] at h1
  rw [h1]
  have h2 := congrArg (fun x => C.comp x
    (C.comp (C.tensorHom (C.tensorHom g (C.id W.2)) (C.id X.2))
      (C.comp (swap23 C Y.1 W.2 Z.2 X.2)
        (C.comp (swap34 C Y.1 W.2 X.2 Z.2)
          (C.comp (swap23 C Y.1 X.2 W.2 Z.2)
            (C.comp (C.tensorHom (C.tensorHom f (C.id W.2)) (C.id Z.2))
              (swap23 C X.1 W.2 Y.2 Z.2))))))) stepGH
  simp only [C.assoc] at h2
  rw [h2]
  rw [← C.assoc (C.tensorHom (C.tensorHom h (C.id X.2)) (C.id Y.2)), hH]
  simp only [C.assoc]
  have h3 := congrArg (fun x => C.comp x
    (C.comp (C.tensorHom (C.tensorHom h (C.id Y.2)) (C.id X.2))
      (C.comp (swap23 C Z.1 Y.2 W.2 X.2)
        (C.comp (C.tensorHom (C.tensorHom g (C.id W.2)) (C.id X.2))
          (C.comp (swap23 C Y.1 W.2 Z.2 X.2)
            (C.comp (swap34 C Y.1 W.2 X.2 Z.2)
              (C.comp (swap23 C Y.1 X.2 W.2 Z.2)
                (C.comp (C.tensorHom (C.tensorHom f (C.id W.2)) (C.id Z.2))
                  (swap23 C X.1 W.2 Y.2 Z.2))))))))) stepTop
  simp only [C.assoc] at h3
  exact h3.symm

/-- The Joyal-Street-Verity category `Int(C)`. -/
abbrev IntCat (C : StrictTracedSMC) : Cat where
  Obj := C.Obj × C.Obj
  Hom := IntHom C
  id := intId C
  comp := intComp C
  assoc := intComp_assoc C
  id_comp := intComp_id_left C
  comp_id := intComp_id_right C

theorem isIntCat_intCat : IsIntCat C (IntCat C) :=
  ⟨rfl, fun _ _ f => f, fun _ _ f => f, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ => rfl, fun _ _ _ _ _ => rfl⟩


/-! ### Section 2b: Compact closed structure on `IntCat C` -/

/-- Dual object `(A+, A-)^* = (A-, A+)` in `IntCat C`. -/
abbrev intDual (X : C.Obj × C.Obj) : C.Obj × C.Obj := (X.2, X.1)

/-- Dual morphism `f^* : Y^* → X^*` in `IntCat C`. -/
def intDualHom {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    IntHom C (intDual C Y) (intDual C X) :=
  C.comp (C.symm Y.1 X.2) (C.comp f (C.symm Y.2 X.1))

theorem intDualHom_invol {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    intDualHom C (intDualHom C f) = f := by
  dsimp [IntHom] at f
  change C.comp (C.symm X.2 Y.1)
    (C.comp (C.comp (C.symm Y.1 X.2) (C.comp f (C.symm Y.2 X.1))) (C.symm X.1 Y.2)) = f
  rw [C.assoc, ← C.assoc (C.symm X.2 Y.1), C.symm_symm, C.id_comp, C.assoc, C.symm_symm, C.comp_id]

theorem intDualHom_id (X : C.Obj × C.Obj) :
    intDualHom C (intId C X) = intId C (intDual C X) := by
  unfold intDualHom intId intDual
  dsimp only
  rw [C.id_comp, C.symm_symm]

/-- Helper: tracing `U` on `(U ⊗ D) ⊗ U` with the two `U`'s swapped yields `id (U ⊗ D)`. -/
private theorem trace_yank_right (U D : C.Obj) :
    C.trace (C.comp (symm23 C U U D)
      (C.comp (C.tensorHom (C.symm U U) (C.id D)) (symm23 C U D U))) =
      C.id (C.tensorObj U D) := by
  rw [← trace_superpose_right, C.trace_yank, C.tensor_id]

/-- Helper: 3-wire equality `(id Z ⊗ σ_{U, X}) ∘ σ_{U⊗X, Z} = (σ_{X, Z} ⊗ id U) ∘ σ_{U, X⊗Z}`. -/
private theorem symm_3wire_flip (U X Z : C.Obj) :
    C.comp (symm23 C Z U X) (castHom rfl (C.tensor_assoc Z U X).symm (C.symm (C.tensorObj U X) Z)) =
    C.comp (C.tensorHom (C.symm X Z) (C.id U))
      (castHom (C.tensor_assoc U X Z).symm rfl (C.symm U (C.tensorObj X Z))) := by
  rw [← symm_tensor_left C U X Z, ← C.symm_tensor_right U X Z]
  exact (symm_yang_baxter C U X Z).symm

/-- Helper: trace-yank through two spectator wires `X, Z`. -/
private theorem trace_yank_double (U X Z : C.Obj) :
    C.trace (C.comp (swap34 C U Z U X)
      (C.comp (castHom (C.tensor_assoc (C.tensorObj U X) U Z).symm
        (C.tensor_assoc (C.tensorObj U Z) U X).symm
        (C.symm (C.tensorObj U X) (C.tensorObj U Z)))
        (swap34 C U X Z U))) = symm23 C U X Z := by
  have hy := trace_yank_right C U (C.tensorObj X Z)
  have hy' : C.trace (castHom (congrArg (fun t => C.tensorObj t U) (C.tensor_assoc U X Z).symm)
      (congrArg (fun t => C.tensorObj t U) (C.tensor_assoc U X Z).symm)
      (C.comp (symm23 C U U (C.tensorObj X Z))
        (C.comp (C.tensorHom (C.symm U U) (C.id (C.tensorObj X Z)))
          (symm23 C U (C.tensorObj X Z) U)))) = C.id (C.tensorObj (C.tensorObj U X) Z) := by
    rw [castHom_trace (C := C) (C.tensor_assoc U X Z).symm (C.tensor_assoc U X Z).symm rfl, hy,
      castHom_id]
  rw [← C.comp_id (symm23 C U X Z), ← hy', ← C.trace_tight_left]
  congr 1
  have hcod : C.tensorObj U (C.tensorObj Z (C.tensorObj U X)) =
      C.tensorObj (C.tensorObj (C.tensorObj U Z) U) X :=
    (C.tensor_assoc U Z (C.tensorObj U X)).symm.trans (C.tensor_assoc (C.tensorObj U Z) U X).symm
  have hmid : C.tensorObj (C.tensorObj U (C.tensorObj U X)) Z =
      C.tensorObj (C.tensorObj U U) (C.tensorObj X Z) := by
    rw [C.tensor_assoc, C.tensor_assoc, C.tensor_assoc]
  have h1 : castHom (C.tensor_assoc (C.tensorObj U X) U Z).symm
      (C.tensor_assoc (C.tensorObj U Z) U X).symm
      (C.symm (C.tensorObj U X) (C.tensorObj U Z)) =
      C.comp (castHom ((C.tensor_assoc U (C.tensorObj U X) Z).symm.trans hmid) hcod
        (C.tensorHom (C.id U) (C.symm (C.tensorObj U X) Z)))
        (castHom rfl hmid
          (C.tensorHom (C.symm (C.tensorObj U X) U) (C.id Z))) := by
    have hR := congrArg (castHom rfl (C.tensor_assoc (C.tensorObj U Z) U X).symm)
      (C.symm_tensor_right (C.tensorObj U X) U Z)
    rw [castHom_trans] at hR
    rw [← hR]
    have hcc : ∀ {P Q₁ Q₂ R₁ R₂ : C.Obj} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
        (a : C.Hom Q₁ R₁) (b : C.Hom P Q₁),
        castHom rfl hR (C.comp a b) = C.comp (castHom hQ hR a) (castHom rfl hQ b) := by
      intro _ _ _ _ _ hQ hR a b; cases hQ; cases hR; rfl
    rw [hcc hmid (C.tensor_assoc (C.tensorObj U Z) U X).symm, castHom_trans]
  have hTop : C.comp (swap34 C U Z U X)
      (castHom ((C.tensor_assoc U (C.tensorObj U X) Z).symm.trans hmid) hcod
        (C.tensorHom (C.id U) (C.symm (C.tensorObj U X) Z))) =
      C.comp (C.tensorHom (symm23 C U X Z) (C.id U))
        (castHom rfl
          (congrArg (fun t => C.tensorObj t U) (C.tensor_assoc U X Z).symm)
          (symm23 C U U (C.tensorObj X Z))) := by
    have hL : C.comp (swap34 C U Z U X)
        (castHom ((C.tensor_assoc U (C.tensorObj U X) Z).symm.trans hmid) hcod
          (C.tensorHom (C.id U) (C.symm (C.tensorObj U X) Z))) =
        castHom ((C.tensor_assoc U (C.tensorObj U X) Z).symm.trans hmid) (assoc4 C U Z X U).symm
          (C.tensorHom (C.id U)
            (C.comp (symm23 C Z U X)
              (castHom rfl (C.tensor_assoc Z U X).symm (C.symm (C.tensorObj U X) Z)))) := by
      rw [swap34_as_tensorL]
      have hsub : C.tensorHom (C.id U) (C.comp (symm23 C Z U X)
            (castHom rfl (C.tensor_assoc Z U X).symm (C.symm (C.tensorObj U X) Z))) =
          C.comp (C.tensorHom (C.id U) (symm23 C Z U X))
            (C.tensorHom (C.id U) (castHom rfl (C.tensor_assoc Z U X).symm (C.symm (C.tensorObj U X) Z))) := by
        rw [C.tensor_comp, C.id_comp]
      rw [hsub, castHom_tensor_right]
      have hcc4 : ∀ {A₁ A₂ B₁ B₂ B₃ D₁ D₂ : C.Obj}
          (hA : A₁ = A₂) (hB₁ : B₁ = B₂) (hB₂ : B₂ = B₃) (hD : D₁ = D₂)
          (a : C.Hom B₂ D₁) (b : C.Hom A₁ B₁),
          C.comp (castHom hB₂ hD a) (castHom hA (hB₁.trans hB₂) b) =
            castHom hA hD (C.comp a (castHom rfl hB₁ b)) := by
        intro _ _ _ _ _ _ _ hA hB₁ hB₂ hD a b; cases hA; cases hB₁; cases hB₂; cases hD; rfl
      exact hcc4 _ _ _ _ _ _
    have hR : C.comp (C.tensorHom (symm23 C U X Z) (C.id U))
        (castHom rfl
          (congrArg (fun t => C.tensorObj t U) (C.tensor_assoc U X Z).symm)
          (symm23 C U U (C.tensorObj X Z))) =
        castHom ((C.tensor_assoc U (C.tensorObj U X) Z).symm.trans hmid) (assoc4 C U Z X U).symm
          (C.tensorHom (C.id U)
            (C.comp (C.tensorHom (C.symm X Z) (C.id U))
              (castHom (C.tensor_assoc U X Z).symm rfl (C.symm U (C.tensorObj X Z))))) := by
      have hA : C.tensorHom (symm23 C U X Z) (C.id U) = swap23 C U X Z U := rfl
      rw [hA, swap23_as_tensorL]
      unfold symm23
      have hsub : C.tensorHom (C.id U) (C.comp (C.tensorHom (C.symm X Z) (C.id U))
            (castHom (C.tensor_assoc U X Z).symm rfl (C.symm U (C.tensorObj X Z)))) =
          C.comp (C.tensorHom (C.id U) (C.tensorHom (C.symm X Z) (C.id U)))
            (C.tensorHom (C.id U) (castHom (C.tensor_assoc U X Z).symm rfl (C.symm U (C.tensorObj X Z)))) := by
        rw [C.tensor_comp, C.id_comp]
      rw [hsub, castHom_tensor_right, castHom_trans]
      have hcc5 : ∀ {A₁ A₂ A₃ B₁ B₂ D₁ D₂ : C.Obj}
          (hA₁ : A₁ = A₂) (hA₂ : A₂ = A₃) (hB : B₁ = B₂) (hD : D₁ = D₂)
          (a : C.Hom B₁ D₁) (b : C.Hom A₁ B₁),
          C.comp (castHom hB hD a) (castHom (hA₁.trans hA₂) hB b) =
            castHom hA₂ hD (C.comp a (castHom hA₁ rfl b)) := by
        intro _ _ _ _ _ _ _ hA₁ hA₂ hB hD a b; cases hA₁; cases hA₂; cases hB; cases hD; rfl
      exact hcc5 _ _ _ _ _ _
    rw [hL, hR, symm_3wire_flip]
  have hBot : C.comp (castHom rfl hmid
        (C.tensorHom (C.symm (C.tensorObj U X) U) (C.id Z)))
      (swap34 C U X Z U) =
      castHom (congrArg (fun t => C.tensorObj t U) (C.tensor_assoc U X Z).symm)
        rfl
        (C.comp (C.tensorHom (C.symm U U) (C.id (C.tensorObj X Z)))
          (symm23 C U (C.tensorObj X Z) U)) := by
    have h2 : C.comp (C.tensorHom (C.symm U U) (C.id (C.tensorObj X Z)))
        (symm23 C U (C.tensorObj X Z) U) =
        castHom rfl (C.tensor_assoc U U (C.tensorObj X Z)).symm
          (C.symm (C.tensorObj U (C.tensorObj X Z)) U) :=
      symm_tensor_left C U (C.tensorObj X Z) U
    rw [h2, castHom_trans]
    have h3 := congrArg (castHom rfl hmid)
      (symm_tensor_left C (C.tensorObj U X) Z U)
    rw [castHom_trans] at h3
    have hcc : ∀ {P Q R R' : C.Obj} (hR : R = R') (a : C.Hom Q R) (b : C.Hom P Q),
        castHom rfl hR (C.comp a b) = C.comp (castHom rfl hR a) b := by
      intro _ _ _ _ hR a b; cases hR; rfl
    rw [hcc] at h3
    unfold swap34
    rw [h3]
    have hsym : ∀ {P Q : C.Obj} (h : P = Q),
        castHom (congrArg (fun t => C.tensorObj t U) h) (congrArg (C.tensorObj U) h) (C.symm P U) =
          C.symm Q U := by
      intro _ _ h; cases h; rfl
    rw [← hsym (C.tensor_assoc U X Z).symm, castHom_trans]
  rw [h1, ← C.assoc (swap34 C U Z U X), ← C.assoc (swap34 C U Z U X), hTop, C.assoc, C.assoc, hBot]
  have hcc2 : ∀ {P₁ P₂ Q₁ Q₂ R₁ R₂ : C.Obj} (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
      (a : C.Hom Q₁ R₁) (b : C.Hom P₁ Q₁),
      C.comp (castHom hQ hR a) (castHom hP hQ b) = castHom hP hR (C.comp a b) := by
    intro _ _ _ _ _ _ hP hQ hR a b; cases hP; cases hQ; cases hR; rfl
  rw [hcc2]

/-- Symmetric double-trace body for `intDualHom_comp`. -/
private def dualCompBody {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) :
    C.Hom (C.tensorObj (C.tensorObj (C.tensorObj X.1 Z.2) Y.2) Y.1)
          (C.tensorObj (C.tensorObj (C.tensorObj Z.1 X.2) Y.2) Y.1) :=
  let pin : C.Hom (C.tensorObj (C.tensorObj (C.tensorObj X.1 Z.2) Y.2) Y.1)
                  (C.tensorObj (C.tensorObj X.1 Y.2) (C.tensorObj Y.1 Z.2)) :=
    castHom rfl (C.tensor_assoc (C.tensorObj X.1 Y.2) Y.1 Z.2)
      (C.comp (swap34 C X.1 Y.2 Z.2 Y.1) (swap23 C X.1 Z.2 Y.2 Y.1))
  let pout : C.Hom (C.tensorObj (C.tensorObj Y.1 X.2) (C.tensorObj Z.1 Y.2))
                   (C.tensorObj (C.tensorObj (C.tensorObj Z.1 X.2) Y.2) Y.1) :=
    C.comp (swap23 C Z.1 Y.2 X.2 Y.1)
      (C.comp (swap34 C Z.1 Y.2 Y.1 X.2)
        (castHom rfl (C.tensor_assoc (C.tensorObj Z.1 Y.2) Y.1 X.2).symm
          (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Z.1 Y.2))))
  C.comp pout (C.comp (C.tensorHom f g) pin)

private theorem trace_dualCompBody {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) :
    C.trace (C.trace (dualCompBody C g f)) = intComp C g f := by
  dsimp [IntHom] at f g
  congr 1
  unfold dualCompBody
  have hfg : C.tensorHom f g =
      C.comp (C.tensorHom (C.id (C.tensorObj Y.1 X.2)) g)
        (C.tensorHom f (C.id (C.tensorObj Y.1 Z.2))) := by
    rw [C.tensor_comp, C.id_comp, C.comp_id]
  have hIn : C.comp (C.tensorHom f (C.id (C.tensorObj Y.1 Z.2)))
      (castHom rfl (C.tensor_assoc (C.tensorObj X.1 Y.2) Y.1 Z.2)
        (C.comp (swap34 C X.1 Y.2 Z.2 Y.1) (swap23 C X.1 Z.2 Y.2 Y.1))) =
      C.comp (castHom rfl (C.tensor_assoc (C.tensorObj Y.1 X.2) Y.1 Z.2)
        (swap34 C Y.1 X.2 Z.2 Y.1))
        (C.tensorHom (C.comp (C.tensorHom f (C.id Z.2)) (symm23 C X.1 Z.2 Y.2)) (C.id Y.1)) := by
    rw [castHom_comp_right]
    have h1 : C.comp (castHom (C.tensor_assoc (C.tensorObj X.1 Y.2) Y.1 Z.2).symm rfl
        (C.tensorHom f (C.id (C.tensorObj Y.1 Z.2)))) (swap34 C X.1 Y.2 Z.2 Y.1) =
        C.comp (castHom rfl (C.tensor_assoc (C.tensorObj Y.1 X.2) Y.1 Z.2)
          (swap34 C Y.1 X.2 Z.2 Y.1))
          (C.tensorHom (C.tensorHom f (C.id Z.2)) (C.id Y.1)) := by
      have h2 : castHom (C.tensor_assoc (C.tensorObj X.1 Y.2) Y.1 Z.2).symm
          (C.tensor_assoc (C.tensorObj Y.1 X.2) Y.1 Z.2).symm
          (C.tensorHom f (C.id (C.tensorObj Y.1 Z.2))) =
          C.tensorHom (C.tensorHom f (C.id Y.1)) (C.id Z.2) := by
        rw [← C.tensor_id Y.1 Z.2, ← C.tensorHom_assoc, castHom_trans]; rfl
      have hnat := congrArg (castHom rfl (C.tensor_assoc (C.tensorObj Y.1 X.2) Y.1 Z.2))
        (swap34_nat C (Q := Z.2) (R := Y.1) f)
      have hcc : ∀ {P Q R R' : C.Obj} (hR : R = R') (a : C.Hom Q R) (b : C.Hom P Q),
          castHom rfl hR (C.comp a b) = C.comp (castHom rfl hR a) b := by
        intro _ _ _ _ hR a b; cases hR; rfl
      rw [hcc, hcc, ← h2, castHom_trans] at hnat
      exact hnat.symm
    rw [← C.assoc, h1, C.assoc, tensorHom_comp_id_right]
    rfl
  have hOut : C.comp (C.comp (swap23 C Z.1 Y.2 X.2 Y.1)
        (C.comp (swap34 C Z.1 Y.2 Y.1 X.2)
          (castHom rfl (C.tensor_assoc (C.tensorObj Z.1 Y.2) Y.1 X.2).symm
            (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Z.1 Y.2)))))
      (C.tensorHom (C.id (C.tensorObj Y.1 X.2)) g) =
      C.comp (C.tensorHom (C.comp (symm23 C Z.1 Y.2 X.2) (C.tensorHom g (C.id X.2))) (C.id Y.1))
        (C.comp (swap34 C Y.1 Z.2 Y.1 X.2)
          (castHom rfl (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2).symm
            (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Y.1 Z.2)))) := by
    rw [C.assoc, C.assoc, castHom_comp_left, castHom_rfl, C.symm_nat]
    have h1 : C.comp (swap34 C Z.1 Y.2 Y.1 X.2)
        (castHom rfl (C.tensor_assoc (C.tensorObj Z.1 Y.2) Y.1 X.2).symm
          (C.tensorHom g (C.id (C.tensorObj Y.1 X.2)))) =
        C.comp (C.tensorHom (C.tensorHom g (C.id X.2)) (C.id Y.1))
          (castHom (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2) rfl
            (swap34 C Y.1 Z.2 Y.1 X.2)) := by
      have h2 : C.tensorHom (C.tensorHom g (C.id Y.1)) (C.id X.2) =
          castHom (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2).symm
            (C.tensor_assoc (C.tensorObj Z.1 Y.2) Y.1 X.2).symm
            (C.tensorHom g (C.id (C.tensorObj Y.1 X.2))) := by
        rw [← C.tensor_id Y.1 X.2, ← C.tensorHom_assoc, castHom_trans]; rfl
      have hnat := swap34_nat C (Q := Y.1) (R := X.2) g
      rw [h2] at hnat
      have hnat' := congrArg (fun x => castHom (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2) rfl x) hnat
      have hcc : ∀ {P₁ P₂ Q R : C.Obj} (hP : P₁ = P₂) (a : C.Hom Q R) (b : C.Hom P₁ Q),
          castHom hP rfl (C.comp a b) = C.comp a (castHom hP rfl b) := by
        intro _ _ _ _ hP a b; cases hP; rfl
      rw [hcc, hcc, castHom_trans] at hnat'
      exact hnat'
    have hcc : ∀ {P Q R R' : C.Obj} (hR : R = R') (a : C.Hom Q R) (b : C.Hom P Q),
        castHom rfl hR (C.comp a b) = C.comp (castHom rfl hR a) b := by
      intro _ _ _ _ hR a b; cases hR; rfl
    have hcc3 : ∀ {P Q₁ Q₂ R : C.Obj} (hQ : Q₁ = Q₂) (a : C.Hom Q₂ R) (b : C.Hom P Q₁),
        C.comp a (castHom rfl hQ b) = C.comp (castHom hQ.symm rfl a) b := by
      intro _ _ _ _ hQ a b; cases hQ; rfl
    rw [hcc, ← C.assoc (swap34 C Z.1 Y.2 Y.1 X.2), h1, C.assoc,
      ← C.assoc (swap23 C Z.1 Y.2 X.2 Y.1)]
    rw [show C.comp (swap23 C Z.1 Y.2 X.2 Y.1) (C.tensorHom (C.tensorHom g (C.id X.2)) (C.id Y.1)) =
      C.tensorHom (C.comp (symm23 C Z.1 Y.2 X.2) (C.tensorHom g (C.id X.2))) (C.id Y.1) from
      (tensorHom_comp_id_right C _ _).symm]
    congr 1
    exact (hcc3 (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2).symm _ _).symm
  dsimp only
  rw [hfg, C.assoc (C.tensorHom (C.id _) g), hIn,
    ← C.assoc (C.comp (swap23 C Z.1 Y.2 X.2 Y.1) _), hOut,
    C.assoc, C.trace_tight_left, ← C.assoc, C.trace_tight_right]
  have hmid : C.comp (swap34 C Y.1 Z.2 Y.1 X.2)
      (C.comp (castHom rfl (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2).symm
        (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Y.1 Z.2)))
        (castHom rfl (C.tensor_assoc (C.tensorObj Y.1 X.2) Y.1 Z.2)
          (swap34 C Y.1 X.2 Z.2 Y.1))) =
      C.comp (swap34 C Y.1 Z.2 Y.1 X.2)
        (C.comp (castHom (C.tensor_assoc (C.tensorObj Y.1 X.2) Y.1 Z.2).symm
          (C.tensor_assoc (C.tensorObj Y.1 Z.2) Y.1 X.2).symm
          (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Y.1 Z.2)))
          (swap34 C Y.1 X.2 Z.2 Y.1)) := by
    congr 1
    rw [castHom_comp_right]
    rfl
  rw [C.assoc (swap34 C Y.1 Z.2 Y.1 X.2), hmid, trace_yank_double, C.assoc]
  rfl


/-- Pure 4-wire permutation identity for `pin` in `intDualHom_comp`. -/
private theorem pin_dual_eq (A B D E : C.Obj) :
    castHom rfl (C.tensor_assoc (C.tensorObj A D) E B)
      (C.comp (swap34 C A D B E) (swap23 C A B D E)) =
    C.comp (C.symm (C.tensorObj E B) (C.tensorObj A D))
      (C.comp (C.tensorHom (C.symm B E) (C.symm D A))
        (C.comp (castHom rfl (C.tensor_assoc (C.tensorObj B E) D A)
          (C.comp (swap34 C B E A D) (swap23 C B A E D)))
          (C.comp (C.tensorHom (C.tensorHom (C.symm A B) (C.id E)) (C.id D))
            (swap34 C A B D E)))) := by
  have h1 : C.comp (C.tensorHom (C.symm B E) (C.symm D A))
      (castHom rfl (C.tensor_assoc (C.tensorObj B E) D A) (swap34 C B E A D)) =
      castHom rfl (C.tensor_assoc (C.tensorObj E B) A D)
        (C.tensorHom (C.tensorHom (C.symm B E) (C.id A)) (C.id D)) := by
    unfold swap34 symm23
    rw [castHom_trans, castHom_comp_right, castHom_rfl]
    have h2 : C.comp (C.tensorHom (C.symm B E) (C.symm D A))
        (C.tensorHom (C.id (C.tensorObj B E)) (C.symm A D)) =
        C.tensorHom (C.symm B E) (C.id (C.tensorObj A D)) := by
      rw [C.tensor_comp, C.comp_id, C.symm_symm]
    rw [h2, ← C.tensor_id A D, ← C.tensorHom_assoc, castHom_trans]
  have h2 : C.comp (swap23 C B A E D)
      (C.tensorHom (C.tensorHom (C.symm A B) (C.id E)) (C.id D)) =
      C.tensorHom (castHom (C.tensor_assoc A B E).symm rfl (C.symm A (C.tensorObj B E))) (C.id D) := by
    unfold swap23
    rw [← tensorHom_comp_id_right]
    congr 1
    exact C.symm_tensor_right A B E
  have h3 : C.comp (C.tensorHom (C.tensorHom (C.symm B E) (C.id A)) (C.id D))
      (C.tensorHom (castHom (C.tensor_assoc A B E).symm rfl (C.symm A (C.tensorObj B E))) (C.id D)) =
      C.comp (C.tensorHom (castHom (C.tensor_assoc A E B).symm rfl (C.symm A (C.tensorObj E B))) (C.id D))
        (swap23 C A B E D) := by
    unfold swap23
    rw [← tensorHom_comp_id_right, ← tensorHom_comp_id_right]
    congr 1
    unfold symm23
    have hsn := C.symm_nat (C.id A) (C.symm B E)
    have hsn' := congrArg (castHom (C.tensor_assoc A B E).symm rfl) hsn
    have hccL : ∀ {P₁ P₂ Q R : C.Obj} (hP : P₁ = P₂) (a : C.Hom Q R) (b : C.Hom P₁ Q),
        castHom hP rfl (C.comp a b) = C.comp a (castHom hP rfl b) := by
      intro _ _ _ _ hP a b; cases hP; rfl
    have hccR : ∀ {P₁ P₂ Q₁ Q₂ R : C.Obj} (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
        (a : C.Hom Q₁ R) (b : C.Hom P₁ Q₁),
        castHom hP rfl (C.comp a b) = C.comp (castHom hQ rfl a) (castHom hP hQ b) := by
      intro _ _ _ _ _ hP hQ a b; cases hP; cases hQ; rfl
    rw [hccR (C.tensor_assoc A B E).symm (C.tensor_assoc A E B).symm, hccL] at hsn'
    exact hsn'.symm
  have h4 : C.comp (C.symm (C.tensorObj E B) (C.tensorObj A D))
      (castHom rfl (C.tensor_assoc (C.tensorObj E B) A D)
        (C.tensorHom (castHom (C.tensor_assoc A E B).symm rfl (C.symm A (C.tensorObj E B))) (C.id D))) =
      castHom (assoc4 C A E B D).symm (C.tensor_assoc A D (C.tensorObj E B)).symm
        (C.tensorHom (C.id A) (C.symm (C.tensorObj E B) D)) := by
    have hR : C.symm (C.tensorObj E B) (C.tensorObj A D) =
        castHom (C.tensor_assoc (C.tensorObj E B) A D) rfl
          (C.comp (symm23 C A (C.tensorObj E B) D)
            (C.tensorHom (C.symm (C.tensorObj E B) A) (C.id D))) := by
      rw [← castHom_eq_iff]; exact (C.symm_tensor_right (C.tensorObj E B) A D).symm
    have hcc : ∀ {P₁ P₂ Q R : C.Obj} (hP : P₁ = P₂) (a : C.Hom Q R) (b : C.Hom P₁ Q),
        C.comp a (castHom hP rfl b) = castHom hP rfl (C.comp a b) := by
      intro _ _ _ _ hP a b; cases hP; rfl
    rw [hR, castHom_comp, C.assoc, castHom_tensor_left, castHom_comp_right,
      castHom_comp_left, hcc, hcc, hcc, C.tensor_comp, C.symm_symm, C.id_comp, C.tensor_id,
      castHom_comp_right, C.comp_id]
    unfold symm23
    repeat rw [castHom_trans]
  have h5 : C.comp (castHom (assoc4 C A E B D).symm (C.tensor_assoc A D (C.tensorObj E B)).symm
        (C.tensorHom (C.id A) (C.symm (C.tensorObj E B) D)))
      (C.comp (swap23 C A B E D) (swap34 C A B D E)) =
      castHom rfl (C.tensor_assoc (C.tensorObj A D) E B)
        (C.comp (swap34 C A D B E) (swap23 C A B D E)) := by
    have hInner :
        C.comp (C.symm (C.tensorObj E B) D)
          (C.comp (C.tensorHom (C.symm B E) (C.id D)) (symm23 C B D E)) =
        castHom rfl (C.tensor_assoc D E B)
          (C.comp (symm23 C D B E) (C.tensorHom (C.symm B D) (C.id E))) := by
      rw [← C.assoc, C.symm_nat (C.symm B E) (C.id D), C.assoc]
      have hcancel : C.comp (C.symm (C.tensorObj B E) D) (symm23 C B D E) =
          castHom rfl (C.tensor_assoc D B E) (C.tensorHom (C.symm B D) (C.id E)) := by
        have h1 := congrArg (fun x => C.comp x (symm23 C B D E)) (symm_tensor_left C B E D)
        rw [C.assoc, symm23_symm23, C.comp_id, castHom_comp_left, castHom_rfl] at h1
        rw [← castHom_eq_iff]; exact h1.symm
      rw [hcancel]
      unfold symm23
      rw [castHom_comp_right, castHom_rfl]
      have hcc : ∀ {P Q₁ Q₂ R₁ R₂ : C.Obj} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
          (a : C.Hom Q₂ R₂) (b : C.Hom P Q₁),
          C.comp (castHom hQ.symm rfl a) b = castHom rfl hR (C.comp (castHom hQ.symm hR.symm a) b) := by
        intro _ _ _ _ _ hQ hR a b; cases hQ; cases hR; rfl
      exact hcc (C.tensor_assoc D B E) (C.tensor_assoc D E B) _ _
    have hLift := congrArg (fun x =>
      castHom (assoc4 C A B D E).symm (C.tensor_assoc A D (C.tensorObj E B)).symm
        (C.tensorHom (C.id A) x)) hInner
    rw [swap23_as_tensorL, swap34_as_tensorL, swap34_as_tensorL, swap23_as_tensorL]
    rw [castHom_comp, castHom_comp, castHom_comp, castHom_trans,
      C.tensor_comp, C.tensor_comp, C.tensor_comp, C.id_comp, C.id_comp]
    rw [castHom_tensor_right (C := C) rfl (C.tensor_assoc D E B), castHom_trans] at hLift
    exact hLift
  have hcc : ∀ {P Q R R' : C.Obj} (hR : R = R') (a : C.Hom Q R) (b : C.Hom P Q),
      castHom rfl hR (C.comp a b) = C.comp (castHom rfl hR a) b := by
    intro _ _ _ _ hR a b; cases hR; rfl
  have h1' : C.comp (C.tensorHom (C.symm B E) (C.symm D A))
      (castHom rfl (C.tensor_assoc (C.tensorObj B E) D A)
        (C.comp (swap34 C B E A D) (swap23 C B A E D))) =
      C.comp (castHom rfl (C.tensor_assoc (C.tensorObj E B) A D)
        (C.tensorHom (C.tensorHom (C.symm B E) (C.id A)) (C.id D)))
        (swap23 C B A E D) := by
    rw [hcc (C.tensor_assoc (C.tensorObj B E) D A), ← C.assoc, h1]
  rw [← C.assoc (C.tensorHom (C.symm B E) (C.symm D A)), h1']
  rw [C.assoc, ← C.assoc (swap23 C B A E D), h2]
  rw [← C.assoc (castHom rfl (C.tensor_assoc (C.tensorObj E B) A D) _)]
  rw [← hcc (C.tensor_assoc (C.tensorObj E B) A D), h3, hcc (C.tensor_assoc (C.tensorObj E B) A D)]
  simp only [C.assoc]
  rw [← C.assoc (C.symm (C.tensorObj E B) (C.tensorObj A D)), h4, h5]

/-- Pure 4-wire permutation identity for `pout` in `intDualHom_comp` (inverse of `pin_dual_eq`). -/
private theorem pout_dual_eq (A B D E : C.Obj) :
    C.comp (swap23 C D E B A)
      (C.comp (swap34 C D E A B)
        (castHom rfl (C.tensor_assoc (C.tensorObj D E) A B).symm
          (C.symm (C.tensorObj A B) (C.tensorObj D E)))) =
    C.comp (swap34 C D B A E)
      (C.comp (C.tensorHom (C.tensorHom (C.symm B D) (C.id A)) (C.id E))
        (C.comp (swap23 C B A D E)
          (C.comp (swap34 C B A E D)
            (C.comp (castHom rfl (C.tensor_assoc (C.tensorObj B A) E D).symm
              (C.symm (C.tensorObj E D) (C.tensorObj B A)))
              (C.comp (C.tensorHom (C.symm D E) (C.symm A B))
                (C.symm (C.tensorObj A B) (C.tensorObj D E))))))) := by
  have hp := pin_dual_eq C D B E A
  have hidCast : ∀ {P Q R : C.Obj} (h : P = Q) (f : C.Hom R P),
      C.comp (castHom rfl h.symm (C.id Q)) (castHom rfl h f) = f := by
    intro _ _ _ h f; cases h; exact C.id_comp f
  have hR : C.comp (C.comp (swap34 C D B A E)
        (C.comp (C.tensorHom (C.tensorHom (C.symm B D) (C.id A)) (C.id E))
          (C.comp (swap23 C B A D E)
            (C.comp (swap34 C B A E D)
              (C.comp (castHom rfl (C.tensor_assoc (C.tensorObj B A) E D).symm
                (C.symm (C.tensorObj E D) (C.tensorObj B A)))
                (C.comp (C.tensorHom (C.symm D E) (C.symm A B))
                  (C.symm (C.tensorObj A B) (C.tensorObj D E))))))))
      (C.comp (C.symm (C.tensorObj D E) (C.tensorObj A B))
        (C.comp (C.symm (C.tensorObj A B) (C.tensorObj D E))
          (C.comp (C.tensorHom (C.symm B A) (C.symm E D))
            (C.comp (castHom rfl (C.tensor_assoc (C.tensorObj B A) E D)
              (C.comp (swap34 C B A D E) (swap23 C B D A E)))
              (C.comp (C.tensorHom (C.tensorHom (C.symm D B) (C.id A)) (C.id E))
                (swap34 C D B E A)))))) =
      C.id (C.tensorObj (C.tensorObj (C.tensorObj D B) E) A) := by
    have h2 : C.comp (C.tensorHom (C.symm D E) (C.symm A B))
        (C.comp (C.symm (C.tensorObj A B) (C.tensorObj D E))
          (C.comp (C.symm (C.tensorObj D E) (C.tensorObj A B))
            (C.comp (C.symm (C.tensorObj A B) (C.tensorObj D E))
              (C.tensorHom (C.symm B A) (C.symm E D))))) =
        C.symm (C.tensorObj B A) (C.tensorObj E D) := by
      rw [← C.assoc (C.symm (C.tensorObj A B) _), C.symm_symm, C.id_comp]
      rw [← C.assoc (C.tensorHom (C.symm D E) _), ← C.symm_nat (C.symm A B) (C.symm D E),
        C.assoc, C.tensor_comp, C.symm_symm, C.symm_symm, C.tensor_id, C.comp_id]
    simp only [C.assoc]
    have h2' := congrArg (fun x => C.comp x
      (C.comp (castHom rfl (C.tensor_assoc (C.tensorObj B A) E D)
          (C.comp (swap34 C B A D E) (swap23 C B D A E)))
        (C.comp (C.tensorHom (C.tensorHom (C.symm D B) (C.id A)) (C.id E))
          (swap34 C D B E A)))) h2
    simp only [C.assoc] at h2'
    rw [h2']
    rw [← C.assoc (castHom rfl _ (C.symm (C.tensorObj E D) (C.tensorObj B A))),
      castHom_comp_left, castHom_rfl, C.symm_symm,
      ← C.assoc (castHom rfl _ (C.id _)), hidCast]
    simp only [C.assoc]
    rw [← C.assoc (swap34 C B A E D), swap34_swap34, C.id_comp,
      ← C.assoc (swap23 C B A D E), swap23_swap23, C.id_comp,
      ← C.assoc (C.tensorHom (C.tensorHom (C.symm B D) (C.id A)) (C.id E)),
      ← tensorHom_comp_id_right, ← tensorHom_comp_id_right, C.symm_symm,
      C.tensor_id, C.tensor_id, C.id_comp, swap34_swap34]
  have hXL : C.comp (C.comp (C.symm (C.tensorObj D E) (C.tensorObj A B))
        (castHom rfl (C.tensor_assoc (C.tensorObj D E) A B)
          (C.comp (swap34 C D E B A) (swap23 C D B E A))))
      (C.comp (swap23 C D E B A)
        (C.comp (swap34 C D E A B)
          (castHom rfl (C.tensor_assoc (C.tensorObj D E) A B).symm
            (C.symm (C.tensorObj A B) (C.tensorObj D E))))) =
      C.id (C.tensorObj (C.tensorObj A B) (C.tensorObj D E)) := by
    rw [C.assoc, ← C.assoc (castHom rfl _ _), castHom_comp_left, castHom_rfl,
      C.assoc (swap34 C D E B A), swap23_swap23, C.comp_id,
      ← C.assoc (castHom rfl _ (swap34 C D E B A)), castHom_comp_left, castHom_rfl,
      swap34_swap34, hidCast, C.symm_symm]
  rw [← hp] at hR
  calc _ = C.comp (C.id _) _ := (C.id_comp _).symm
    _ = C.comp (C.comp _ (C.comp (C.symm (C.tensorObj D E) (C.tensorObj A B))
          (castHom rfl (C.tensor_assoc (C.tensorObj D E) A B)
            (C.comp (swap34 C D E B A) (swap23 C D B E A))))) _ := by rw [hR]
    _ = C.comp _ (C.comp (C.comp (C.symm (C.tensorObj D E) (C.tensorObj A B))
          (castHom rfl (C.tensor_assoc (C.tensorObj D E) A B)
            (C.comp (swap34 C D E B A) (swap23 C D B E A)))) _) := C.assoc _ _ _
    _ = _ := by rw [hXL, C.comp_id]

/-- `intDualHom` is contravariant on `intComp`. -/
theorem intDualHom_comp {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) :
    intDualHom C (intComp C g f) = intComp C (intDualHom C f) (intDualHom C g) := by
  suffices h : intComp C g f = intDualHom C (intComp C (intDualHom C f) (intDualHom C g)) by
    rw [h, intDualHom_invol]
  dsimp [IntHom] at f g
  rw [← trace_dualCompBody C g f, ← trace_dualCompBody C (intDualHom C f) (intDualHom C g)]
  unfold intDualHom
  dsimp only
  rw [← C.trace_tight_right, ← C.trace_tight_left, ← C.trace_tight_right, ← C.trace_tight_left]
  refine Eq.trans ?_ (trace_swap C _).symm
  congr 1; congr 1
  unfold dualCompBody
  dsimp only
  have hmid : C.tensorHom (C.comp (C.symm Z.1 Y.2) (C.comp g (C.symm Z.2 Y.1)))
      (C.comp (C.symm Y.1 X.2) (C.comp f (C.symm Y.2 X.1))) =
      C.comp (C.tensorHom (C.symm Z.1 Y.2) (C.symm Y.1 X.2))
        (C.comp (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Z.1 Y.2))
          (C.comp (C.tensorHom f g)
            (C.comp (C.symm (C.tensorObj Y.1 Z.2) (C.tensorObj X.1 Y.2))
              (C.tensorHom (C.symm Z.2 Y.1) (C.symm Y.2 X.1))))) := by
    rw [← C.tensor_comp, ← C.tensor_comp]
    congr 1
    have hsn := C.symm_nat g f
    have hsn' := congrArg (C.comp (C.symm (C.tensorObj Y.1 X.2) (C.tensorObj Z.1 Y.2))) hsn
    rw [← C.assoc, C.symm_symm, C.id_comp] at hsn'
    rw [hsn', C.assoc, C.assoc]
  rw [hmid]
  have hPin := pin_dual_eq C X.1 Z.2 Y.2 Y.1
  have hPout := pout_dual_eq C Y.1 X.2 Z.1 Y.2
  have hPin' := congrArg (C.comp (C.tensorHom f g)) hPin
  have hPout' := congrArg (fun x => C.comp x (C.comp (C.tensorHom f g)
    (castHom rfl (C.tensor_assoc (C.tensorObj X.1 Y.2) Y.1 Z.2)
      (C.comp (swap34 C X.1 Y.2 Z.2 Y.1) (swap23 C X.1 Z.2 Y.2 Y.1))))) hPout
  have hFinal := hPout'.trans (congrArg (C.comp _) hPin')
  simp only [C.assoc] at hFinal ⊢
  exact hFinal

/-! ### Left positive/negative tensor functors and compact closed adjunction -/

abbrev posTensorObj (P : C.Obj) (X : C.Obj × C.Obj) : C.Obj × C.Obj :=
  (C.tensorObj P X.1, X.2)

abbrev negTensorObj (Q : C.Obj) (X : C.Obj × C.Obj) : C.Obj × C.Obj :=
  (X.1, C.tensorObj Q X.2)

def posTensorL (P : C.Obj) {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    IntHom C (posTensorObj C P X) (posTensorObj C P Y) :=
  castHom (Hom := C.Hom) (C.tensor_assoc P X.1 Y.2).symm (C.tensor_assoc P Y.1 X.2).symm
    (C.tensorHom (C.id P) f)

theorem posTensorL_id (P : C.Obj) (X : C.Obj × C.Obj) :
    posTensorL C P (intId C X) = intId C (posTensorObj C P X) := by
  unfold posTensorL intId
  rw [C.tensor_id, castHom_id]

theorem posTensorL_comp (P : C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) :
    intComp C (posTensorL C P g) (posTensorL C P f) = posTensorL C P (intComp C g f) := by
  dsimp [IntHom] at f g
  unfold posTensorL intComp
  dsimp only
  rw [C.trace_superpose]
  rw [← castHom_trace (C := C) (C.tensor_assoc P X.1 Z.2).symm (C.tensor_assoc P Z.1 X.2).symm rfl]
  congr 1
  have hS : ∀ A B D : C.Obj,
      castHom (C.tensor_assoc (C.tensorObj P A) B D).symm (C.tensor_assoc (C.tensorObj P A) D B).symm
        (C.tensorHom (C.id (C.tensorObj P A)) (C.symm B D)) =
      castHom (assoc4 C P A B D).symm (assoc4 C P A D B).symm
        (C.tensorHom (C.id P) (symm23 C A B D)) :=
    swap34_as_tensorL C P
  have hT : ∀ {A₁ A₂ B₁ B₂ U : C.Obj} (h : C.Hom (C.tensorObj A₁ B₁) (C.tensorObj A₂ B₂)),
      C.tensorHom (castHom (C.tensor_assoc P A₁ B₁).symm (C.tensor_assoc P A₂ B₂).symm
        (C.tensorHom (C.id P) h)) (C.id U) =
      castHom (assoc4 C P A₁ B₁ U).symm (assoc4 C P A₂ B₂ U).symm
        (C.tensorHom (C.id P) (C.tensorHom h (C.id U))) := by
    intro A₁ A₂ B₁ B₂ U h
    rw [castHom_tensor_left, ← C.tensorHom_assoc (C.id P) h (C.id U), castHom_trans]
  rw [hS, hT, hS, hT, hS]
  rw [castHom_comp, castHom_comp, castHom_comp, castHom_comp,
    C.tensor_comp, C.tensor_comp, C.tensor_comp, C.tensor_comp,
    C.id_comp, C.id_comp, C.id_comp, C.id_comp, castHom_trans]
  rfl

def negTensorL (Q : C.Obj) {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    IntHom C (negTensorObj C Q X) (negTensorObj C Q Y) :=
  intDualHom C (posTensorL C Q (intDualHom C f))

theorem negTensorL_id (Q : C.Obj) (X : C.Obj × C.Obj) :
    negTensorL C Q (intId C X) = intId C (negTensorObj C Q X) := by
  unfold negTensorL
  rw [intDualHom_id, posTensorL_id, intDualHom_id]

theorem negTensorL_comp (Q : C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) :
    intComp C (negTensorL C Q g) (negTensorL C Q f) = negTensorL C Q (intComp C g f) := by
  unfold negTensorL
  rw [← intDualHom_comp, posTensorL_comp, intDualHom_comp]

/-- Left tensor `A ⊗ X = (A+ ⊗ X+, A- ⊗ X-)` in `IntCat C`. -/
abbrev intTensorObj (A X : C.Obj × C.Obj) : C.Obj × C.Obj :=
  posTensorObj C A.1 (negTensorObj C A.2 X)

def intTensorL (A : C.Obj × C.Obj) {X Y : C.Obj × C.Obj} (f : IntHom C X Y) :
    IntHom C (intTensorObj C A X) (intTensorObj C A Y) :=
  posTensorL C A.1 (negTensorL C A.2 f)

theorem intTensorL_id (A X : C.Obj × C.Obj) :
    intTensorL C A (intId C X) = intId C (intTensorObj C A X) := by
  unfold intTensorL
  rw [negTensorL_id, posTensorL_id]

theorem intTensorL_comp (A : C.Obj × C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) :
    intComp C (intTensorL C A g) (intTensorL C A f) = intTensorL C A (intComp C g f) := by
  unfold intTensorL
  rw [posTensorL_comp, negTensorL_comp]

/-- Adjunction `posTensorL P ⊣ negTensorL P`. -/
def posAdjL (P : C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (posTensorObj C P X) Y) : IntHom C X (negTensorObj C P Y) :=
  C.comp k (castHom (C.tensor_assoc X.1 P Y.2) rfl (C.tensorHom (C.symm X.1 P) (C.id Y.2)))

def posAdjLInv (P : C.Obj) {X Y : C.Obj × C.Obj}
    (m : IntHom C X (negTensorObj C P Y)) : IntHom C (posTensorObj C P X) Y :=
  C.comp m (castHom rfl (C.tensor_assoc X.1 P Y.2) (C.tensorHom (C.symm P X.1) (C.id Y.2)))

theorem posAdjL_inv (P : C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (posTensorObj C P X) Y) :
    posAdjLInv C P (posAdjL C P k) = k := by
  dsimp [IntHom] at k
  unfold posAdjLInv posAdjL
  rw [C.assoc, castHom_comp, C.tensor_comp, C.symm_symm, C.id_comp, C.tensor_id, castHom_rfl,
    C.comp_id]

theorem posAdjLInv_adj (P : C.Obj) {X Y : C.Obj × C.Obj}
    (m : IntHom C X (negTensorObj C P Y)) :
    posAdjL C P (posAdjLInv C P m) = m := by
  dsimp [IntHom] at m
  unfold posAdjL posAdjLInv
  rw [C.assoc, castHom_comp, C.tensor_comp, C.symm_symm, C.id_comp, C.tensor_id, castHom_id,
    C.comp_id]

theorem posAdjL_dual (P : C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (posTensorObj C P X) Y) :
    intDualHom C (posAdjL C P k) =
      posAdjLInv C P (X := intDual C Y) (Y := intDual C X) (intDualHom C k) := by
  dsimp [IntHom] at k
  unfold intDualHom posAdjL posAdjLInv
  dsimp only
  have h1 : C.comp (castHom (C.tensor_assoc X.1 P Y.2) rfl (C.tensorHom (C.symm X.1 P) (C.id Y.2)))
      (C.symm (C.tensorObj P Y.2) X.1) =
      C.comp (C.symm Y.2 (C.tensorObj P X.1))
        (castHom rfl (C.tensor_assoc Y.2 P X.1) (C.tensorHom (C.symm P Y.2) (C.id X.1))) := by
    have hL := C.symm_tensor_right X.1 P Y.2
    have hR := C.symm_tensor_right Y.2 P X.1
    have hL' : C.comp (castHom (C.tensor_assoc X.1 P Y.2) rfl (C.tensorHom (C.symm X.1 P) (C.id Y.2)))
        (C.symm (C.tensorObj P Y.2) X.1) = symm23 C P Y.2 X.1 := by
      have h0 := congrArg (fun x => C.comp (symm23 C P Y.2 X.1)
        (C.comp x (castHom rfl (C.tensor_assoc X.1 P Y.2).symm (C.symm (C.tensorObj P Y.2) X.1)))) hL
      rw [← C.assoc (symm23 C P Y.2 X.1), ← C.assoc (symm23 C P Y.2 X.1)] at h0
      have hss : C.comp (symm23 C P Y.2 X.1)
          (castHom (C.tensor_assoc P X.1 Y.2).symm (C.tensor_assoc P Y.2 X.1).symm
            (C.tensorHom (C.id P) (C.symm X.1 Y.2))) = C.id _ := symm23_symm23 C P X.1 Y.2
      rw [hss, C.id_comp, castHom_comp_right, castHom_rfl] at h0
      rw [castHom_comp, C.symm_symm, castHom_id, C.comp_id] at h0
      exact h0
    have hR' : C.comp (C.symm Y.2 (C.tensorObj P X.1))
        (castHom rfl (C.tensor_assoc Y.2 P X.1) (C.tensorHom (C.symm P Y.2) (C.id X.1))) =
        symm23 C P Y.2 X.1 := by
      have h0 := congrArg (fun x => C.comp x (C.tensorHom (C.symm P Y.2) (C.id X.1))) hR
      rw [C.assoc, C.tensor_comp, C.symm_symm, C.id_comp, C.tensor_id, C.comp_id] at h0
      rw [castHom_comp_left, castHom_rfl] at h0
      exact h0.symm
    rw [hL', hR']
  rw [C.assoc, C.assoc, h1, ← C.assoc k]


/-- Left naturality of `posAdjL P`. -/
theorem posAdjL_nat_left (P : C.Obj) {X Y Z : C.Obj × C.Obj}
    (k : IntHom C (posTensorObj C P Y) Z) (f : IntHom C X Y) :
    posAdjL C P (intComp C k (posTensorL C P f)) = intComp C (posAdjL C P k) f := by
  dsimp [IntHom] at k f
  unfold posAdjL intComp posTensorL
  dsimp only
  rw [← C.trace_tight_right]
  congr 1
  simp only [C.assoc]
  congr 1
  rw [tensorHom_comp_id_right, C.assoc (C.tensorHom k (C.id X.2))]
  congr 1
  have hMid :
      C.comp (C.tensorHom (castHom (C.tensor_assoc P X.1 Y.2).symm (C.tensor_assoc P Y.1 X.2).symm
          (C.tensorHom (C.id P) f)) (C.id Z.2))
        (C.tensorHom (castHom rfl (C.tensor_assoc P X.1 Y.2).symm
          (C.symm (C.tensorObj X.1 Y.2) P)) (C.id Z.2)) =
      C.comp (C.tensorHom (castHom rfl (C.tensor_assoc P Y.1 X.2).symm
          (C.symm (C.tensorObj Y.1 X.2) P)) (C.id Z.2))
        (castHom (C.tensor_assoc (C.tensorObj X.1 Y.2) P Z.2).symm
          (C.tensor_assoc (C.tensorObj Y.1 X.2) P Z.2).symm
          (C.tensorHom f (C.id (C.tensorObj P Z.2)))) := by
    have hcc : ∀ {A B D D' : C.Obj} (hD : D = D') (a : C.Hom B D) (b : C.Hom A B),
        castHom rfl hD (C.comp a b) = C.comp (castHom rfl hD a) b := by
      intro _ _ _ _ hD a b; cases hD; rfl
    rw [← tensorHom_comp_id_right, castHom_comp, ← C.symm_nat f (C.id P),
      hcc, tensorHom_comp_id_right]
    congr 1
    rw [← C.tensor_id P Z.2, ← C.tensorHom_assoc f (C.id P) (C.id Z.2), castHom_trans, castHom_rfl]
  have hPre :
      C.comp (castHom (C.tensor_assoc (C.tensorObj P X.1) Z.2 Y.2).symm
          (C.tensor_assoc (C.tensorObj P X.1) Y.2 Z.2).symm
          (C.tensorHom (C.id (C.tensorObj P X.1)) (C.symm Z.2 Y.2)))
        (C.tensorHom (castHom (C.tensor_assoc X.1 P Z.2) rfl
          (C.tensorHom (C.symm X.1 P) (C.id Z.2))) (C.id Y.2)) =
      C.comp (C.tensorHom (castHom rfl (C.tensor_assoc P X.1 Y.2).symm
          (C.symm (C.tensorObj X.1 Y.2) P)) (C.id Z.2))
        (castHom rfl (C.tensor_assoc (C.tensorObj X.1 Y.2) P Z.2).symm
          (castHom (C.tensor_assoc X.1 (C.tensorObj P Z.2) Y.2).symm
            (C.tensor_assoc X.1 Y.2 (C.tensorObj P Z.2)).symm
            (C.tensorHom (C.id X.1) (C.symm (C.tensorObj P Z.2) Y.2)))) := by
    have hL1 : C.symm (C.tensorObj X.1 Y.2) P =
        castHom rfl (C.tensor_assoc P X.1 Y.2)
          (C.comp (C.tensorHom (C.symm X.1 P) (C.id Y.2)) (symm23 C X.1 Y.2 P)) := by
      have h := symm_tensor_left C X.1 Y.2 P
      rw [← castHom_eq_iff] at h; exact h.symm
    have hL2 : C.symm (C.tensorObj P Z.2) Y.2 =
        castHom rfl (C.tensor_assoc Y.2 P Z.2)
          (C.comp (C.tensorHom (C.symm P Y.2) (C.id Z.2)) (symm23 C P Z.2 Y.2)) := by
      have h := symm_tensor_left C P Z.2 Y.2
      rw [← castHom_eq_iff] at h; exact h.symm
    rw [hL1, hL2, castHom_trans, castHom_rfl, tensorHom_comp_id_right]
    rw [castHom_tensor_right, castHom_trans, castHom_trans]
    rw [← C.id_comp (C.id X.1), ← C.tensor_comp]
    have hSplit :
        castHom (C.tensor_assoc X.1 (C.tensorObj P Z.2) Y.2).symm
          (assoc4 C X.1 Y.2 P Z.2).symm
          (C.comp (C.tensorHom (C.id X.1) (C.tensorHom (C.symm P Y.2) (C.id Z.2)))
            (C.tensorHom (C.id X.1) (symm23 C P Z.2 Y.2))) =
        C.comp (castHom (assoc4 C X.1 P Y.2 Z.2).symm (assoc4 C X.1 Y.2 P Z.2).symm
            (C.tensorHom (C.id X.1) (C.tensorHom (C.symm P Y.2) (C.id Z.2))))
          (castHom (C.tensor_assoc X.1 (C.tensorObj P Z.2) Y.2).symm
            (assoc4 C X.1 P Y.2 Z.2).symm
            (C.tensorHom (C.id X.1) (symm23 C P Z.2 Y.2))) := by
      rw [castHom_comp]
    rw [hSplit, C.assoc, ← C.assoc (C.tensorHom (symm23 C X.1 Y.2 P) (C.id Z.2))]
    have hCancel :
        C.comp (C.tensorHom (symm23 C X.1 Y.2 P) (C.id Z.2))
          (castHom (assoc4 C X.1 P Y.2 Z.2).symm (assoc4 C X.1 Y.2 P Z.2).symm
            (C.tensorHom (C.id X.1) (C.tensorHom (C.symm P Y.2) (C.id Z.2)))) =
        C.id _ := by
      unfold symm23
      rw [castHom_tensor_left, ← C.tensorHom_assoc (C.id X.1) (C.symm P Y.2) (C.id Z.2),
        castHom_trans, castHom_comp, C.tensor_comp, C.tensor_comp, C.id_comp,
        C.symm_symm, C.tensor_id, C.id_comp, C.tensor_id, castHom_id]
    rw [hCancel, C.id_comp]
    have hSw : castHom (C.tensor_assoc X.1 (C.tensorObj P Z.2) Y.2).symm
          (assoc4 C X.1 P Y.2 Z.2).symm
          (C.tensorHom (C.id X.1) (symm23 C P Z.2 Y.2)) =
        castHom (congrArg (fun x => C.tensorObj x Y.2) (C.tensor_assoc X.1 P Z.2)) rfl
          (swap34 C X.1 P Z.2 Y.2) := by
      rw [swap34_as_tensorL, castHom_trans]
    rw [hSw]; unfold swap34 symm23
    have hA1 : C.tensorHom (C.tensorHom (C.symm X.1 P) (C.id Z.2)) (C.id Y.2) =
        castHom (C.tensor_assoc (C.tensorObj X.1 P) Z.2 Y.2).symm
          (C.tensor_assoc (C.tensorObj P X.1) Z.2 Y.2).symm
          (C.tensorHom (C.symm X.1 P) (C.id (C.tensorObj Z.2 Y.2))) := by
      rw [← C.tensor_id Z.2 Y.2, ← C.tensorHom_assoc, castHom_trans, castHom_rfl]
    have hA2 : C.tensorHom (C.tensorHom (C.symm X.1 P) (C.id Y.2)) (C.id Z.2) =
        castHom (C.tensor_assoc (C.tensorObj X.1 P) Y.2 Z.2).symm
          (C.tensor_assoc (C.tensorObj P X.1) Y.2 Z.2).symm
          (C.tensorHom (C.symm X.1 P) (C.id (C.tensorObj Y.2 Z.2))) := by
      rw [← C.tensor_id Y.2 Z.2, ← C.tensorHom_assoc, castHom_trans, castHom_rfl]
    rw [castHom_tensor_left, hA1, hA2, castHom_trans, castHom_trans, castHom_comp, castHom_comp,
      C.tensor_comp, C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  have hPost :
      C.comp (castHom (C.tensor_assoc (C.tensorObj P Y.1) X.2 Z.2).symm
          (C.tensor_assoc (C.tensorObj P Y.1) Z.2 X.2).symm
          (C.tensorHom (C.id (C.tensorObj P Y.1)) (C.symm X.2 Z.2)))
        (C.tensorHom (castHom rfl (C.tensor_assoc P Y.1 X.2).symm
          (C.symm (C.tensorObj Y.1 X.2) P)) (C.id Z.2)) =
      C.comp (C.tensorHom (castHom (C.tensor_assoc Y.1 P Z.2) rfl
          (C.tensorHom (C.symm Y.1 P) (C.id Z.2))) (C.id X.2))
        (castHom (C.tensor_assoc (C.tensorObj Y.1 X.2) P Z.2).symm rfl
          (castHom (C.tensor_assoc Y.1 X.2 (C.tensorObj P Z.2)).symm
            (C.tensor_assoc Y.1 (C.tensorObj P Z.2) X.2).symm
            (C.tensorHom (C.id Y.1) (C.symm X.2 (C.tensorObj P Z.2))))) := by
    have hL1 : C.symm (C.tensorObj Y.1 X.2) P =
        castHom rfl (C.tensor_assoc P Y.1 X.2)
          (C.comp (C.tensorHom (C.symm Y.1 P) (C.id X.2)) (symm23 C Y.1 X.2 P)) := by
      have h := symm_tensor_left C Y.1 X.2 P
      rw [← castHom_eq_iff] at h; exact h.symm
    have hR1 : C.symm X.2 (C.tensorObj P Z.2) =
        castHom (C.tensor_assoc X.2 P Z.2) rfl
          (C.comp (symm23 C P X.2 Z.2) (C.tensorHom (C.symm X.2 P) (C.id Z.2))) := by
      have h := C.symm_tensor_right X.2 P Z.2
      rw [← castHom_eq_iff] at h; exact h.symm
    rw [hL1, hR1, castHom_trans, castHom_rfl, tensorHom_comp_id_right]
    rw [castHom_tensor_right, castHom_trans, castHom_trans]
    rw [← C.id_comp (C.id Y.1), ← C.tensor_comp]
    have hSplit :
        castHom (assoc4 C Y.1 X.2 P Z.2).symm
          (C.tensor_assoc Y.1 (C.tensorObj P Z.2) X.2).symm
          (C.comp (C.tensorHom (C.id Y.1) (symm23 C P X.2 Z.2))
            (C.tensorHom (C.id Y.1) (C.tensorHom (C.symm X.2 P) (C.id Z.2)))) =
        C.comp (castHom (assoc4 C Y.1 P X.2 Z.2).symm
            (C.tensor_assoc Y.1 (C.tensorObj P Z.2) X.2).symm
            (C.tensorHom (C.id Y.1) (symm23 C P X.2 Z.2)))
          (castHom (assoc4 C Y.1 X.2 P Z.2).symm
            (assoc4 C Y.1 P X.2 Z.2).symm
            (C.tensorHom (C.id Y.1) (C.tensorHom (C.symm X.2 P) (C.id Z.2)))) := by
      rw [castHom_comp]
    rw [hSplit, ← C.assoc (C.tensorHom (castHom _ _ _) (C.id X.2))]
    have hComm :
        C.comp (castHom (C.tensor_assoc (C.tensorObj P Y.1) X.2 Z.2).symm
            (C.tensor_assoc (C.tensorObj P Y.1) Z.2 X.2).symm
            (C.tensorHom (C.id (C.tensorObj P Y.1)) (C.symm X.2 Z.2)))
          (C.tensorHom (C.tensorHom (C.symm Y.1 P) (C.id X.2)) (C.id Z.2)) =
        C.comp (C.tensorHom (castHom (C.tensor_assoc Y.1 P Z.2) rfl
            (C.tensorHom (C.symm Y.1 P) (C.id Z.2))) (C.id X.2))
          (castHom (assoc4 C Y.1 P X.2 Z.2).symm
            (C.tensor_assoc Y.1 (C.tensorObj P Z.2) X.2).symm
            (C.tensorHom (C.id Y.1) (symm23 C P X.2 Z.2))) := by
      have hSw :
          castHom (assoc4 C Y.1 P X.2 Z.2).symm
            (C.tensor_assoc Y.1 (C.tensorObj P Z.2) X.2).symm
            (C.tensorHom (C.id Y.1) (symm23 C P X.2 Z.2)) =
          castHom rfl (congrArg (fun x => C.tensorObj x X.2) (C.tensor_assoc Y.1 P Z.2))
            (swap34 C Y.1 P X.2 Z.2) := by
        rw [swap34_as_tensorL, castHom_trans]
      rw [hSw]; unfold swap34 symm23
      have hA1 : C.tensorHom (C.tensorHom (C.symm Y.1 P) (C.id X.2)) (C.id Z.2) =
          castHom (C.tensor_assoc (C.tensorObj Y.1 P) X.2 Z.2).symm
            (C.tensor_assoc (C.tensorObj P Y.1) X.2 Z.2).symm
            (C.tensorHom (C.symm Y.1 P) (C.id (C.tensorObj X.2 Z.2))) := by
        rw [← C.tensor_id X.2 Z.2, ← C.tensorHom_assoc, castHom_trans, castHom_rfl]
      have hA2 : C.tensorHom (C.tensorHom (C.symm Y.1 P) (C.id Z.2)) (C.id X.2) =
          castHom (C.tensor_assoc (C.tensorObj Y.1 P) Z.2 X.2).symm
            (C.tensor_assoc (C.tensorObj P Y.1) Z.2 X.2).symm
            (C.tensorHom (C.symm Y.1 P) (C.id (C.tensorObj Z.2 X.2))) := by
        rw [← C.tensor_id Z.2 X.2, ← C.tensorHom_assoc, castHom_trans, castHom_rfl]
      rw [castHom_tensor_left, hA1, hA2, castHom_trans, castHom_trans, castHom_comp, castHom_comp,
        C.tensor_comp, C.tensor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
    rw [← C.assoc (castHom _ _ _), hComm, C.assoc, C.assoc]
    have hTail : C.tensorHom (symm23 C Y.1 X.2 P) (C.id Z.2) =
        castHom (assoc4 C Y.1 X.2 P Z.2).symm (assoc4 C Y.1 P X.2 Z.2).symm
          (C.tensorHom (C.id Y.1) (C.tensorHom (C.symm X.2 P) (C.id Z.2))) := by
      unfold symm23
      rw [castHom_tensor_left, ← C.tensorHom_assoc (C.id Y.1) (C.symm X.2 P) (C.id Z.2),
        castHom_trans]
    rw [hTail]
  rw [hPre, ← C.assoc (C.tensorHom _ (C.id Z.2)), hMid,
    ← C.assoc (castHom (C.tensor_assoc (C.tensorObj P Y.1) X.2 Z.2).symm _ _),
    ← C.assoc (castHom (C.tensor_assoc (C.tensorObj P Y.1) X.2 Z.2).symm _ _), hPost]
  simp only [C.assoc]
  congr 1
  rw [castHom_comp, castHom_comp, castHom_rfl]

/-- Right naturality of `posAdjL P` (corollary of `posAdjL_nat_left` + `posAdjL_dual`). -/
theorem posAdjL_nat_right (P : C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (k : IntHom C (posTensorObj C P X) Y) :
    posAdjL C P (intComp C g k) = intComp C (negTensorL C P g) (posAdjL C P k) := by
  have h : intDualHom C (posAdjL C P (intComp C g k)) =
      intDualHom C (intComp C (negTensorL C P g) (posAdjL C P k)) := by
    rw [posAdjL_dual, intDualHom_comp, intDualHom_comp]
    unfold negTensorL
    rw [intDualHom_invol, posAdjL_dual]
    have hL : posAdjL C P (posAdjLInv C P (X := intDual C Z) (Y := intDual C X)
          (intComp C (intDualHom C k) (intDualHom C g))) =
        posAdjL C P (intComp C (posAdjLInv C P (X := intDual C Y) (Y := intDual C X) (intDualHom C k))
          (posTensorL C P (intDualHom C g))) := by
      rw [posAdjLInv_adj, posAdjL_nat_left, posAdjLInv_adj]
    have hL' := congrArg (posAdjLInv C P (X := intDual C Z) (Y := intDual C X)) hL
    rwa [posAdjL_inv, posAdjL_inv] at hL'
  have h' := congrArg (intDualHom C) h
  rwa [intDualHom_invol, intDualHom_invol] at h'


private theorem castHom_op {C : StrictTracedSMC} {A A' B B' : C.Obj}
    (hA : A = A') (hB : B = B') (f : C.Hom B A) :
    castHom (Hom := fun X Y => C.Hom Y X) hA hB f = castHom (Hom := C.Hom) hB hA f := by
  cases hA; cases hB; rfl

/-- The opposite strict traced symmetric monoidal category `C^op`. -/
def opSMC (C : StrictTracedSMC) : StrictTracedSMC where
  Obj := C.Obj
  Hom A B := C.Hom B A
  id A := C.id A
  comp g f := C.comp f g
  assoc h g f := (C.assoc f g h).symm
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  unit := C.unit
  tensorObj := C.tensorObj
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  tensorHom f g := C.tensorHom f g
  tensor_id := C.tensor_id
  tensor_comp g₁ f₁ g₂ f₂ := C.tensor_comp f₁ g₁ f₂ g₂
  tensorHom_assoc f g h := by rw [castHom_op]; exact C.tensorHom_assoc f g h
  tensorHom_unit_left f := by rw [castHom_op]; exact C.tensorHom_unit_left f
  tensorHom_unit_right f := by rw [castHom_op]; exact C.tensorHom_unit_right f
  symm A B := C.symm B A
  symm_symm A B := C.symm_symm A B
  symm_nat f g := (C.symm_nat g f).symm
  symm_unit_left A := by
    rw [castHom_op]
    exact symm_unit_right C A
  symm_tensor_right A B D := by
    rw [castHom_op, castHom_op]
    exact symm_tensor_left C B D A
  trace f := C.trace f
  trace_tight_left g f := C.trace_tight_right f g
  trace_tight_right f h := C.trace_tight_left h f
  trace_slide f k := (C.trace_slide f k).symm
  trace_vanish_unit f := by rw [castHom_op]; exact C.trace_vanish_unit f
  trace_vanish_tensor f := by rw [castHom_op]; exact C.trace_vanish_tensor f
  trace_superpose f := by rw [castHom_op]; exact C.trace_superpose f
  trace_yank U := C.trace_yank U

theorem intComp_op (C : StrictTracedSMC) {X Y Z : C.Obj × C.Obj}
    (g : IntHom (opSMC C) Y Z) (f : IntHom (opSMC C) X Y) :
    intComp (opSMC C) g f = intComp C (X := Z) (Y := Y) (Z := X) f g := by
  unfold intComp opSMC
  dsimp only
  simp only [C.assoc, castHom_op]
  rfl

theorem posTensorL_op (C : StrictTracedSMC) (P : C.Obj) {X Y : C.Obj × C.Obj}
    (f : IntHom (opSMC C) X Y) :
    posTensorL (opSMC C) P f = posTensorL C P (X := Y) (Y := X) f := by
  unfold posTensorL opSMC; dsimp only; exact castHom_op _ _ _

theorem negTensorL_op (C : StrictTracedSMC) (Q : C.Obj) {X Y : C.Obj × C.Obj}
    (f : IntHom (opSMC C) X Y) :
    negTensorL (opSMC C) Q f = negTensorL C Q (X := Y) (Y := X) f := by
  dsimp [IntHom, opSMC] at f
  unfold negTensorL intDualHom posTensorL opSMC
  dsimp only
  rw [castHom_op, C.assoc, C.assoc]

/-- Adjunction `negTensorL Q ⊣ posTensorL Q` obtained for free via `opSMC C`! -/
def negAdjL (Q : C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (negTensorObj C Q X) Y) : IntHom C X (posTensorObj C Q Y) :=
  posAdjLInv (opSMC C) Q (X := Y) (Y := X) k

def negAdjLInv (Q : C.Obj) {X Y : C.Obj × C.Obj}
    (m : IntHom C X (posTensorObj C Q Y)) : IntHom C (negTensorObj C Q X) Y :=
  posAdjL (opSMC C) Q (X := Y) (Y := X) m

theorem negAdjL_inv (Q : C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (negTensorObj C Q X) Y) :
    negAdjLInv C Q (negAdjL C Q k) = k :=
  posAdjLInv_adj (opSMC C) Q k

theorem negAdjLInv_adj (Q : C.Obj) {X Y : C.Obj × C.Obj}
    (m : IntHom C X (posTensorObj C Q Y)) :
    negAdjL C Q (negAdjLInv C Q m) = m :=
  posAdjL_inv (opSMC C) Q m

theorem negAdjLInv_nat_left (Q : C.Obj) {X Y Z : C.Obj × C.Obj}
    (m : IntHom C Y (posTensorObj C Q Z)) (f : IntHom C X Y) :
    negAdjLInv C Q (intComp C m f) = intComp C (negAdjLInv C Q m) (negTensorL C Q f) := by
  unfold negAdjLInv
  have h := posAdjL_nat_right (opSMC C) Q (X := Z) (Y := Y) (Z := X) f m
  have h1 := intComp_op C (X := posTensorObj C Q Z) (Y := Y) (Z := X) f m
  have h2 := intComp_op C (X := Z) (Y := negTensorObj C Q Y) (Z := negTensorObj C Q X)
    (negTensorL (opSMC C) Q f) (posAdjL (opSMC C) Q m)
  have h3 := negTensorL_op C Q (X := Y) (Y := X) f
  exact (congrArg (posAdjL (opSMC C) Q) h1).symm.trans (h.trans (h2.trans (congrArg (intComp C _) h3)))

theorem negAdjLInv_nat_right (Q : C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (m : IntHom C X (posTensorObj C Q Y)) :
    negAdjLInv C Q (intComp C (posTensorL C Q g) m) = intComp C g (negAdjLInv C Q m) := by
  unfold negAdjLInv
  have h := posAdjL_nat_left (opSMC C) Q (X := Z) (Y := Y) (Z := X) m g
  have h1 := intComp_op C (X := posTensorObj C Q Z) (Y := posTensorObj C Q Y) (Z := X)
    m (posTensorL (opSMC C) Q g)
  have h2 := intComp_op C (X := Z) (Y := Y) (Z := negTensorObj C Q X) (posAdjL (opSMC C) Q m) g
  have h3 := posTensorL_op C Q (X := Z) (Y := Y) g
  exact (congrArg (posAdjL (opSMC C) Q) (h1.trans (congrArg (fun x => intComp C x m) h3))).symm.trans (h.trans h2)

theorem negAdjL_nat_left (Q : C.Obj) {X Y Z : C.Obj × C.Obj}
    (k : IntHom C (negTensorObj C Q Y) Z) (f : IntHom C X Y) :
    negAdjL C Q (intComp C k (negTensorL C Q f)) = intComp C (negAdjL C Q k) f := by
  have h := congrArg (negAdjL C Q) (negAdjLInv_nat_left C Q (negAdjL C Q k) f)
  rw [negAdjL_inv, negAdjLInv_adj] at h
  exact h.symm

theorem negAdjL_nat_right (Q : C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (k : IntHom C (negTensorObj C Q X) Y) :
    negAdjL C Q (intComp C g k) = intComp C (posTensorL C Q g) (negAdjL C Q k) := by
  have h := congrArg (negAdjL C Q) (negAdjLInv_nat_right C Q g (negAdjL C Q k))
  rw [negAdjL_inv, negAdjLInv_adj] at h
  exact h.symm

/-- Full compact closed adjunction `intTensorL A ⊣ intTensorL (intDual C A)`. -/
def intAdjL (A : C.Obj × C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (intTensorObj C A X) Y) : IntHom C X (intTensorObj C (intDual C A) Y) :=
  negAdjL C A.2 (posAdjL C A.1 k)

def intAdjLInv (A : C.Obj × C.Obj) {X Y : C.Obj × C.Obj}
    (m : IntHom C X (intTensorObj C (intDual C A) Y)) : IntHom C (intTensorObj C A X) Y :=
  posAdjLInv C A.1 (negAdjLInv C A.2 m)

theorem intAdjL_inv (A : C.Obj × C.Obj) {X Y : C.Obj × C.Obj}
    (k : IntHom C (intTensorObj C A X) Y) :
    intAdjLInv C A (intAdjL C A k) = k := by
  unfold intAdjLInv intAdjL
  rw [negAdjL_inv, posAdjL_inv]

theorem intAdjLInv_adj (A : C.Obj × C.Obj) {X Y : C.Obj × C.Obj}
    (m : IntHom C X (intTensorObj C (intDual C A) Y)) :
    intAdjL C A (intAdjLInv C A m) = m := by
  unfold intAdjL intAdjLInv
  rw [posAdjLInv_adj, negAdjLInv_adj]

theorem intAdjL_nat_left (A : C.Obj × C.Obj) {X Y Z : C.Obj × C.Obj}
    (k : IntHom C (intTensorObj C A Y) Z) (f : IntHom C X Y) :
    intAdjL C A (intComp C k (intTensorL C A f)) = intComp C (intAdjL C A k) f := by
  unfold intAdjL intTensorL
  rw [posAdjL_nat_left, negAdjL_nat_left]

theorem intAdjL_nat_right (A : C.Obj × C.Obj) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (k : IntHom C (intTensorObj C A X) Y) :
    intAdjL C A (intComp C g k) = intComp C (intTensorL C (intDual C A) g) (intAdjL C A k) := by
  unfold intAdjL intTensorL
  rw [posAdjL_nat_right, negAdjL_nat_right]

/-- Monoidal unit `I = (unit, unit)` in `IntCat C` and right unit isomorphism `A ⊗ I ≅ A`. -/
abbrev intUnit (C : StrictTracedSMC) : C.Obj × C.Obj := (C.unit, C.unit)

theorem intTensorObj_unit_right (A : C.Obj × C.Obj) :
    intTensorObj C A (intUnit C) = A := by
  cases A with
  | mk a1 a2 =>
    dsimp [intTensorObj, posTensorObj, negTensorObj, intUnit]
    rw [C.tensor_unit, C.tensor_unit]

end IntCatSection


/-!
## Section 3: Houston (2008) & Garner-Schäppi (2016) Theorem for `IntCat C`

1. Generic theorem: any category with finite biproducts is semi-additive.
2. For every strict traced SMC `C`, `IntCat C` satisfies:
   - `HasFiniteProducts (IntCat C) ↔ HasFiniteCoproducts (IntCat C)`
   - `HasFiniteCoproducts (IntCat C) ↔ HasFiniteBiproducts (IntCat C)`
   - `HasFiniteBiproducts (IntCat C) → IsSemiAdditive (IntCat C)`
-/

section SemiAdditiveFromBiproducts

/-- Helper: given a zero object `Z` in `K`, the unique zero morphism `A → B` factoring through `Z`. -/
noncomputable def zeroHomOfZero (K : Cat) {Z : K.Obj} (hZ : IsZeroObj K Z) (A B : K.Obj) :
    K.Hom A B :=
  K.comp (hZ.1 B).choose (hZ.2 A).choose

theorem zeroHomOfZero_eq (K : Cat) {Z : K.Obj} (hZ : IsZeroObj K Z) {A B : K.Obj}
    (z1 : K.Hom A Z) (z2 : K.Hom Z B) :
    K.comp z2 z1 = zeroHomOfZero K hZ A B := by
  unfold zeroHomOfZero
  rw [(hZ.1 B).choose_spec z2, (hZ.2 A).choose_spec z1]

theorem comp_zeroHomOfZero (K : Cat) {Z : K.Obj} (hZ : IsZeroObj K Z) {A B D : K.Obj}
    (f : K.Hom B D) :
    K.comp f (zeroHomOfZero K hZ A B) = zeroHomOfZero K hZ A D := by
  unfold zeroHomOfZero
  rw [← K.assoc, (hZ.1 D).choose_spec (K.comp f (hZ.1 B).choose)]

theorem zeroHomOfZero_comp (K : Cat) {Z : K.Obj} (hZ : IsZeroObj K Z) {A B D : K.Obj}
    (f : K.Hom A B) :
    K.comp (zeroHomOfZero K hZ B D) f = zeroHomOfZero K hZ A D := by
  unfold zeroHomOfZero
  rw [K.assoc, (hZ.2 A).choose_spec (K.comp (hZ.2 B).choose f)]

/-- Every category with finite biproducts is semi-additive. -/
theorem hasFiniteBiproducts_imp_isSemiAdditive (K : Cat) (h : HasFiniteBiproducts K) :
    IsSemiAdditive K := by
  rcases h with ⟨Z, hZ, hbp⟩
  let z : ∀ {A B : K.Obj}, K.Hom A B := fun {A B} => zeroHomOfZero K hZ A B
  have hcz : ∀ {A B D : K.Obj} (f : K.Hom B D), K.comp f (z (A := A) (B := B)) = z :=
    fun f => comp_zeroHomOfZero K hZ f
  have hzc : ∀ {A B D : K.Obj} (f : K.Hom A B), K.comp (z (A := B) (B := D)) f = z :=
    fun f => zeroHomOfZero_comp K hZ f
  let bp : ∀ A : K.Obj, BinaryBiproduct K Z A A := fun A => Classical.choice (hbp A A)
  -- For a biproduct `B = bp A`, the mixed composites `π₁ ∘ ι₂` and `π₂ ∘ ι₁` are `z`.
  have hπ₁ι₂ : ∀ A, K.comp (bp A).prod.π₁ ((bp A).same_obj.symm ▸ (bp A).coprod.ι₂) = z := by
    intro A
    rcases (bp A).π₁_ι₂ with ⟨z1, z2, heq⟩
    rw [heq]; exact zeroHomOfZero_eq K hZ z1 z2
  have hπ₂ι₁ : ∀ A, K.comp (bp A).prod.π₂ ((bp A).same_obj.symm ▸ (bp A).coprod.ι₁) = z := by
    intro A
    rcases (bp A).π₂_ι₁ with ⟨z1, z2, heq⟩
    rw [heq]; exact zeroHomOfZero_eq K hZ z1 z2
  -- Helper transport of `coprod.ι₁`, `coprod.ι₂`, `coprod.desc` along `same_obj`:
  let ι₁' : ∀ A, K.Hom A (bp A).prod.obj := fun A => (bp A).same_obj.symm ▸ (bp A).coprod.ι₁
  let ι₂' : ∀ A, K.Hom A (bp A).prod.obj := fun A => (bp A).same_obj.symm ▸ (bp A).coprod.ι₂
  let desc' : ∀ {A X : K.Obj}, K.Hom A X → K.Hom A X → K.Hom (bp A).prod.obj X :=
    fun {A X} f g => (bp A).same_obj.symm ▸ (bp A).coprod.desc f g
  have hEqRecComp : ∀ {P Q R S : K.Obj} (h : Q = P) (a : K.Hom P S) (b : K.Hom R P),
      K.comp (h.symm ▸ a : K.Hom Q S) (h.symm ▸ b : K.Hom R Q) = K.comp a b := by
    intro _ _ _ _ h a b; cases h; rfl
  have hdesc'_ι₁ : ∀ {A X : K.Obj} (f g : K.Hom A X), K.comp (desc' f g) (ι₁' A) = f := by
    intro A X f g
    dsimp [desc', ι₁']
    rw [hEqRecComp (bp A).same_obj]
    exact (bp A).coprod.desc_ι₁ f g
  have hdesc'_ι₂ : ∀ {A X : K.Obj} (f g : K.Hom A X), K.comp (desc' f g) (ι₂' A) = g := by
    intro A X f g
    dsimp [desc', ι₂']
    rw [hEqRecComp (bp A).same_obj]
    exact (bp A).coprod.desc_ι₂ f g
  have hdesc'_uniq : ∀ {A X : K.Obj} (f g : K.Hom A X) (m : K.Hom (bp A).prod.obj X),
      K.comp m (ι₁' A) = f → K.comp m (ι₂' A) = g → m = desc' f g := by
    intro A X f g m h1 h2
    dsimp [desc', ι₁', ι₂'] at h1 h2 ⊢
    have hHelp : ∀ {P Q : K.Obj} (h : Q = P) (m : K.Hom Q X) (d : K.Hom P X),
        (h ▸ m : K.Hom P X) = d → m = (h.symm ▸ d : K.Hom Q X) := by
      intro _ _ h m d heq; cases h; exact heq
    apply hHelp (bp A).same_obj
    apply (bp A).coprod.uniq f g
    · have hHelp2 : ∀ {P Q : K.Obj} (h : Q = P) (m : K.Hom Q X) (i : K.Hom A P),
          K.comp (h ▸ m : K.Hom P X) i = K.comp m (h.symm ▸ i : K.Hom A Q) := by
        intro _ _ h m i; cases h; rfl
      rw [hHelp2]; exact h1
    · have hHelp2 : ∀ {P Q : K.Obj} (h : Q = P) (m : K.Hom Q X) (i : K.Hom A P),
          K.comp (h ▸ m : K.Hom P X) i = K.comp m (h.symm ▸ i : K.Hom A Q) := by
        intro _ _ h m i; cases h; rfl
      rw [hHelp2]; exact h2
  -- Diagonal `Δ_A` and codiagonal `codiag B`:
  let Δ : ∀ A : K.Obj, K.Hom A (bp A).prod.obj := fun A => (bp A).prod.lift (K.id A) (K.id A)
  let codiag : ∀ B : K.Obj, K.Hom (bp B).prod.obj B := fun B => desc' (K.id B) (K.id B)
  -- Addition: `add f g := desc' f g ∘ Δ_A`
  let add : ∀ {A B : K.Obj}, K.Hom A B → K.Hom A B → K.Hom A B :=
    fun {A _} f g => K.comp (desc' f g) (Δ A)
  have hdesc_f_0 : ∀ {A B : K.Obj} (f : K.Hom A B), desc' f z = K.comp f (bp A).prod.π₁ := by
    intro A B f
    symm
    apply hdesc'_uniq
    · rw [K.assoc, (bp A).π₁_ι₁, K.comp_id]
    · rw [K.assoc, hπ₁ι₂, hcz]
  have hdesc_0_g : ∀ {A B : K.Obj} (g : K.Hom A B), desc' z g = K.comp g (bp A).prod.π₂ := by
    intro A B g
    symm
    apply hdesc'_uniq
    · rw [K.assoc, hπ₂ι₁, hcz]
    · rw [K.assoc, (bp A).π₂_ι₂, K.comp_id]
  have hlift_f_0 : ∀ {A B : K.Obj} (f : K.Hom A B), (bp B).prod.lift f z = K.comp (ι₁' B) f := by
    intro A B f
    symm
    apply (bp B).prod.uniq
    · rw [← K.assoc, (bp B).π₁_ι₁, K.id_comp]
    · rw [← K.assoc, hπ₂ι₁, hzc]
  have hlift_0_g : ∀ {A B : K.Obj} (g : K.Hom A B), (bp B).prod.lift z g = K.comp (ι₂' B) g := by
    intro A B g
    symm
    apply (bp B).prod.uniq
    · rw [← K.assoc, hπ₁ι₂, hzc]
    · rw [← K.assoc, (bp B).π₂_ι₂, K.id_comp]
  -- Equivalence of the two addition definitions: `desc' f g ∘ Δ_A = codiag_B ∘ lift f g`:
  have hadd_eq : ∀ {A B : K.Obj} (f g : K.Hom A B),
      add f g = K.comp (codiag B) ((bp B).prod.lift f g) := by
    intro A B f g
    let M : K.Hom (bp A).prod.obj (bp B).prod.obj :=
      (bp B).prod.lift (desc' f z) (desc' z g)
    have hM1 : K.comp (codiag B) M = desc' f g := by
      apply hdesc'_uniq
      · rw [K.assoc]
        have hMι₁ : K.comp M (ι₁' A) = (bp B).prod.lift f z := by
          apply (bp B).prod.uniq
          · rw [← K.assoc, (bp B).prod.π₁_lift, hdesc'_ι₁]
          · rw [← K.assoc, (bp B).prod.π₂_lift, hdesc'_ι₁]
        rw [hMι₁, hlift_f_0, ← K.assoc, hdesc'_ι₁, K.id_comp]
      · rw [K.assoc]
        have hMι₂ : K.comp M (ι₂' A) = (bp B).prod.lift z g := by
          apply (bp B).prod.uniq
          · rw [← K.assoc, (bp B).prod.π₁_lift, hdesc'_ι₂]
          · rw [← K.assoc, (bp B).prod.π₂_lift, hdesc'_ι₂]
        rw [hMι₂, hlift_0_g, ← K.assoc, hdesc'_ι₂, K.id_comp]
    have hM2 : K.comp M (Δ A) = (bp B).prod.lift f g := by
      apply (bp B).prod.uniq
      · rw [← K.assoc, (bp B).prod.π₁_lift, hdesc_f_0, K.assoc, (bp A).prod.π₁_lift, K.comp_id]
      · rw [← K.assoc, (bp B).prod.π₂_lift, hdesc_0_g, K.assoc, (bp A).prod.π₂_lift, K.comp_id]
    calc add f g = K.comp (K.comp (codiag B) M) (Δ A) := by rw [hM1]
      _ = K.comp (codiag B) (K.comp M (Δ A)) := K.assoc _ _ _
      _ = K.comp (codiag B) ((bp B).prod.lift f g) := by rw [hM2]
  have hcomp_add : ∀ {A B D : K.Obj} (h : K.Hom B D) (f g : K.Hom A B),
      K.comp h (add f g) = add (K.comp h f) (K.comp h g) := by
    intro A B D h f g
    dsimp [add]
    rw [← K.assoc]
    congr 1
    apply hdesc'_uniq
    · rw [K.assoc, hdesc'_ι₁]
    · rw [K.assoc, hdesc'_ι₂]
  have hadd_comp : ∀ {A B D : K.Obj} (f g : K.Hom B D) (h : K.Hom A B),
      K.comp (add f g) h = add (K.comp f h) (K.comp g h) := by
    intro A B D f g h
    rw [hadd_eq, hadd_eq, K.assoc]
    congr 1
    apply (bp D).prod.uniq
    · rw [← K.assoc, (bp D).prod.π₁_lift]
    · rw [← K.assoc, (bp D).prod.π₂_lift]
  have hzero_add : ∀ {A B : K.Obj} (f : K.Hom A B), add z f = f := by
    intro A B f
    dsimp [add, Δ]
    rw [hdesc_0_g, K.assoc, (bp A).prod.π₂_lift, K.comp_id]
  have hadd_zero : ∀ {A B : K.Obj} (f : K.Hom A B), add f z = f := by
    intro A B f
    dsimp [add, Δ]
    rw [hdesc_f_0, K.assoc, (bp A).prod.π₁_lift, K.comp_id]
  -- Medial law: `add (add f₁ f₂) (add g₁ g₂) = add (add f₁ g₁) (add f₂ g₂)`:
  have hmedial : ∀ {A B : K.Obj} (f₁ f₂ g₁ g₂ : K.Hom A B),
      add (add f₁ f₂) (add g₁ g₂) = add (add f₁ g₁) (add f₂ g₂) := by
    intro A B f₁ f₂ g₁ g₂
    have hd : desc' (add f₁ f₂) (add g₁ g₂) = add (desc' f₁ g₁) (desc' f₂ g₂) := by
      symm
      apply hdesc'_uniq
      · rw [hadd_comp, hdesc'_ι₁, hdesc'_ι₁]
      · rw [hadd_comp, hdesc'_ι₂, hdesc'_ι₂]
    calc add (add f₁ f₂) (add g₁ g₂)
        = K.comp (desc' (add f₁ f₂) (add g₁ g₂)) (Δ A) := rfl
      _ = K.comp (add (desc' f₁ g₁) (desc' f₂ g₂)) (Δ A) := by rw [hd]
      _ = add (add f₁ g₁) (add f₂ g₂) := hadd_comp _ _ _
  refine ⟨{
    zero := fun {A B} => z (A := A) (B := B)
    add := fun {A B} => add (A := A) (B := B)
    add_assoc := fun f g k => by
      have hm := hmedial f g z k
      rw [hzero_add, hadd_zero] at hm
      exact hm
    add_comm := fun f g => by
      have hm := hmedial z f g z
      rw [hzero_add, hadd_zero, hzero_add, hadd_zero] at hm
      exact hm
    zero_add := hzero_add
    comp_zero := hcz
    zero_comp := hzc
    comp_add := hcomp_add
    add_comp := hadd_comp
  }⟩

end SemiAdditiveFromBiproducts

section HoustonGarnerSchappi

variable (C : StrictTracedSMC)

private theorem intCat_desc_ι₁ {A B X : C.Obj × C.Obj} (P : BinaryCoproduct (IntCat C) A B)
    (f : IntHom C A X) (g : IntHom C B X) : intComp C (P.desc f g) P.ι₁ = f := P.desc_ι₁ f g

private theorem intCat_desc_ι₂ {A B X : C.Obj × C.Obj} (P : BinaryCoproduct (IntCat C) A B)
    (f : IntHom C A X) (g : IntHom C B X) : intComp C (P.desc f g) P.ι₂ = g := P.desc_ι₂ f g

private theorem intCat_π₁_lift {A B X : C.Obj × C.Obj} (P : BinaryProduct (IntCat C) A B)
    (f : IntHom C X A) (g : IntHom C X B) : intComp C P.π₁ (P.lift f g) = f := P.π₁_lift f g

private theorem intCat_π₂_lift {A B X : C.Obj × C.Obj} (P : BinaryProduct (IntCat C) A B)
    (f : IntHom C X A) (g : IntHom C X B) : intComp C P.π₂ (P.lift f g) = g := P.π₂_lift f g

private theorem intComp_cast_unit_right {X Y : C.Obj × C.Obj}
    (f : IntHom C X (intTensorObj C Y (intUnit C))) :
    intComp C (castHom (Hom := IntHom C) (intTensorObj_unit_right C Y).symm rfl (intId C Y)) f =
    castHom (Hom := IntHom C) rfl (intTensorObj_unit_right C Y) f := by
  have h : ∀ {U V : C.Obj × C.Obj} (hUV : U = V) (g : IntHom C X U),
      intComp C (castHom (Hom := IntHom C) hUV.symm rfl (intId C V)) g =
      castHom (Hom := IntHom C) rfl hUV g := by
    intro _ _ hUV g; cases hUV; exact intComp_id_left C g
  exact h (intTensorObj_unit_right C Y) f

private theorem intComp_cast_unit_cancel (Y : C.Obj × C.Obj) :
    intComp C (castHom (Hom := IntHom C) (intTensorObj_unit_right C Y).symm rfl (intId C Y))
      (castHom (Hom := IntHom C) rfl (intTensorObj_unit_right C Y).symm (intId C Y)) = intId C Y := by
  have h : ∀ {U V : C.Obj × C.Obj} (hUV : U = V),
      intComp C (castHom (Hom := IntHom C) hUV.symm rfl (intId C V))
        (castHom (Hom := IntHom C) rfl hUV.symm (intId C V)) = intId C V := by
    intro _ _ hUV; cases hUV; exact intComp_id_left C (intId C _)
  exact h (intTensorObj_unit_right C Y)

/-- `intDual` maps an initial object in `IntCat C` to a terminal object. -/
theorem intDual_isInitial_to_isTerminal {Z : C.Obj × C.Obj} (hZ : IsInitial (IntCat C) Z) :
    IsTerminal (IntCat C) (intDual C Z) := by
  intro A
  rcases hZ (intDual C A) with ⟨f, hf⟩
  refine ⟨intDualHom C f, fun g => ?_⟩
  have hg := hf (intDualHom C g)
  have hg' := congrArg (intDualHom C) hg
  rw [intDualHom_invol C g] at hg'
  exact hg'

/-- `intDual` maps a terminal object in `IntCat C` to an initial object. -/
theorem intDual_isTerminal_to_isInitial {T : C.Obj × C.Obj} (hT : IsTerminal (IntCat C) T) :
    IsInitial (IntCat C) (intDual C T) := by
  intro A
  rcases hT (intDual C A) with ⟨f, hf⟩
  refine ⟨intDualHom C f, fun g => ?_⟩
  have hg := hf (intDualHom C g)
  have hg' := congrArg (intDualHom C) hg
  rw [intDualHom_invol C g] at hg'
  exact hg'

/-- `intDual` converts a binary coproduct of `A^*` and `B^*` into a binary product of `A` and `B`. -/
abbrev intDual_coprod_to_prod {A B : C.Obj × C.Obj}
    (P : BinaryCoproduct (IntCat C) (intDual C A) (intDual C B)) :
    BinaryProduct (IntCat C) A B where
  obj := intDual C P.obj
  π₁ := intDualHom C P.ι₁
  π₂ := intDualHom C P.ι₂
  lift f g := intDualHom C (P.desc (intDualHom C f) (intDualHom C g))
  π₁_lift f g := by
    change intComp C (intDualHom C P.ι₁) (intDualHom C (P.desc (intDualHom C f) (intDualHom C g))) = f
    rw [← intDualHom_comp, intCat_desc_ι₁ C P, intDualHom_invol]
  π₂_lift f g := by
    change intComp C (intDualHom C P.ι₂) (intDualHom C (P.desc (intDualHom C f) (intDualHom C g))) = g
    rw [← intDualHom_comp, intCat_desc_ι₂ C P, intDualHom_invol]
  uniq f g h h1 h2 := by
    have h1' : intComp C (intDualHom C h) P.ι₁ = intDualHom C f := by
      have := congrArg (intDualHom C) h1
      rwa [intDualHom_comp, intDualHom_invol] at this
    have h2' : intComp C (intDualHom C h) P.ι₂ = intDualHom C g := by
      have := congrArg (intDualHom C) h2
      rwa [intDualHom_comp, intDualHom_invol] at this
    have hu := P.uniq (intDualHom C f) (intDualHom C g) (intDualHom C h) h1' h2'
    have hu' := congrArg (intDualHom C) hu
    rwa [intDualHom_invol] at hu'

/-- `intDual` converts a binary product of `A^*` and `B^*` into a binary coproduct of `A` and `B`. -/
abbrev intDual_prod_to_coprod {A B : C.Obj × C.Obj}
    (P : BinaryProduct (IntCat C) (intDual C A) (intDual C B)) :
    BinaryCoproduct (IntCat C) A B where
  obj := intDual C P.obj
  ι₁ := intDualHom C P.π₁
  ι₂ := intDualHom C P.π₂
  desc f g := intDualHom C (P.lift (intDualHom C f) (intDualHom C g))
  desc_ι₁ f g := by
    change intComp C (intDualHom C (P.lift (intDualHom C f) (intDualHom C g))) (intDualHom C P.π₁) = f
    rw [← intDualHom_comp, intCat_π₁_lift C P, intDualHom_invol]
  desc_ι₂ f g := by
    change intComp C (intDualHom C (P.lift (intDualHom C f) (intDualHom C g))) (intDualHom C P.π₂) = g
    rw [← intDualHom_comp, intCat_π₂_lift C P, intDualHom_invol]
  uniq f g h h1 h2 := by
    have h1' : intComp C P.π₁ (intDualHom C h) = intDualHom C f := by
      have := congrArg (intDualHom C) h1
      rwa [intDualHom_comp, intDualHom_invol] at this
    have h2' : intComp C P.π₂ (intDualHom C h) = intDualHom C g := by
      have := congrArg (intDualHom C) h2
      rwa [intDualHom_comp, intDualHom_invol] at this
    have hu := P.uniq (intDualHom C f) (intDualHom C g) (intDualHom C h) h1' h2'
    have hu' := congrArg (intDualHom C) hu
    rwa [intDualHom_invol] at hu'

/-- `HasFiniteProducts (IntCat C) ↔ HasFiniteCoproducts (IntCat C)` via self-duality. -/
theorem intCat_prod_iff_coprod :
    HasFiniteProducts (IntCat C) ↔ HasFiniteCoproducts (IntCat C) := by
  constructor
  · rintro ⟨⟨T, hT⟩, hP⟩
    refine ⟨⟨intDual C T, intDual_isTerminal_to_isInitial C hT⟩, fun A B => ?_⟩
    rcases hP (intDual C A) (intDual C B) with ⟨P⟩
    exact ⟨intDual_prod_to_coprod C P⟩
  · rintro ⟨⟨Z, hZ⟩, hC⟩
    refine ⟨⟨intDual C Z, intDual_isInitial_to_isTerminal C hZ⟩, fun A B => ?_⟩
    rcases hC (intDual C A) (intDual C B) with ⟨P⟩
    exact ⟨intDual_coprod_to_prod C P⟩

/-- `intTensorL A` preserves initial objects (since it is a left adjoint). -/
theorem intTensorL_preserves_initial (A : C.Obj × C.Obj) {Z : C.Obj × C.Obj}
    (hZ : IsInitial (IntCat C) Z) :
    IsInitial (IntCat C) (intTensorObj C A Z) := by
  intro Y
  rcases hZ (intTensorObj C (intDual C A) Y) with ⟨f, hf⟩
  refine ⟨intAdjLInv C A f, fun g => ?_⟩
  have hg := hf (intAdjL C A g)
  have hg' := congrArg (intAdjLInv C A) hg
  rwa [intAdjL_inv] at hg'

/-- `intTensorL A` preserves binary coproducts (since it is a left adjoint). -/
abbrev intTensorL_preserves_coprod (A : C.Obj × C.Obj) {X Y : C.Obj × C.Obj}
    (P : BinaryCoproduct (IntCat C) X Y) :
    BinaryCoproduct (IntCat C) (intTensorObj C A X) (intTensorObj C A Y) where
  obj := intTensorObj C A P.obj
  ι₁ := intTensorL C A P.ι₁
  ι₂ := intTensorL C A P.ι₂
  desc f g := intAdjLInv C A (P.desc (intAdjL C A f) (intAdjL C A g))
  desc_ι₁ f g := by
    change intComp C (intAdjLInv C A (P.desc (intAdjL C A f) (intAdjL C A g))) (intTensorL C A P.ι₁) = f
    have h := congrArg (intAdjLInv C A)
      (by rw [intAdjL_nat_left, intAdjLInv_adj, intCat_desc_ι₁ C P] :
        intAdjL C A (intComp C (intAdjLInv C A (P.desc (intAdjL C A f) (intAdjL C A g)))
          (intTensorL C A P.ι₁)) = intAdjL C A f)
    rwa [intAdjL_inv, intAdjL_inv] at h
  desc_ι₂ f g := by
    change intComp C (intAdjLInv C A (P.desc (intAdjL C A f) (intAdjL C A g))) (intTensorL C A P.ι₂) = g
    have h := congrArg (intAdjLInv C A)
      (by rw [intAdjL_nat_left, intAdjLInv_adj, intCat_desc_ι₂ C P] :
        intAdjL C A (intComp C (intAdjLInv C A (P.desc (intAdjL C A f) (intAdjL C A g)))
          (intTensorL C A P.ι₂)) = intAdjL C A g)
    rwa [intAdjL_inv, intAdjL_inv] at h
  uniq f g h h1 h2 := by
    have h1' : intComp C (intAdjL C A h) P.ι₁ = intAdjL C A f := by
      rw [← intAdjL_nat_left]; exact congrArg (intAdjL C A) h1
    have h2' : intComp C (intAdjL C A h) P.ι₂ = intAdjL C A g := by
      rw [← intAdjL_nat_left]; exact congrArg (intAdjL C A) h2
    have hu := P.uniq (intAdjL C A f) (intAdjL C A g) (intAdjL C A h) h1' h2'
    have hu' := congrArg (intAdjLInv C A) hu
    rwa [intAdjL_inv] at hu'

/-- Every initial object in `IntCat C` is also terminal (Houston 2008, Prop 3.1). -/
theorem intCat_isInitial_imp_isTerminal {Z : C.Obj × C.Obj} (hZ : IsInitial (IntCat C) Z) :
    IsTerminal (IntCat C) Z := by
  have hT : IsTerminal (IntCat C) (intDual C Z) := intDual_isInitial_to_isTerminal C hZ
  have hInitZZ : IsInitial (IntCat C) (intTensorObj C (intDual C Z) Z) :=
    intTensorL_preserves_initial C (intDual C Z) hZ
  rcases hInitZZ (intTensorObj C Z Z) with ⟨v, _⟩
  let η : IntHom C (intUnit C) (intTensorObj C (intDual C Z) Z) :=
    intAdjL C Z (castHom (Hom := IntHom C) (intTensorObj_unit_right C Z).symm rfl (intId C Z))
  let w : IntHom C (intDual C Z) Z :=
    castHom (Hom := IntHom C) (intTensorObj_unit_right C (intDual C Z)) rfl
      (intAdjLInv C (intDual C Z) (intComp C v η))
  intro A
  rcases hT A with ⟨tA, htA⟩
  refine ⟨intComp C w tA, fun f => ?_⟩
  rcases hT Z with ⟨tZ, htZ⟩
  rcases hZ Z with ⟨iZ, hiZ⟩
  have hwtZ : intComp C w tZ = intId C Z := by
    rw [hiZ (intComp C w tZ), hiZ (intId C Z)]
  calc f = intComp C (intId C Z) f := (intComp_id_left C f).symm
    _ = intComp C (intComp C w tZ) f := by rw [hwtZ]
    _ = intComp C w (intComp C tZ f) := intComp_assoc C w tZ f
    _ = intComp C w tA := by rw [htA (intComp C tZ f)]

/-- Helper: `intAdjL P (cast g) : I → P^* ⊗ I` equals `cast (intDualHom g)` for `g : P → I`. -/
theorem intAdjL_unit_eq_intDualHom {P : C.Obj × C.Obj} (g : IntHom C P (intUnit C)) :
    castHom (Hom := IntHom C) rfl (intTensorObj_unit_right C (intDual C P))
      (intAdjL C P (castHom (Hom := IntHom C) (intTensorObj_unit_right C P).symm rfl g)) =
    intDualHom C g := by
  have hCastInt : ∀ {A₁ A₂ B₁ B₂ : C.Obj × C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (f : IntHom C A₁ B₁),
      castHom (Hom := IntHom C) hA hB f =
      castHom (Hom := C.Hom)
        (congrArg₂ C.tensorObj (congrArg Prod.fst hA) (congrArg Prod.snd hB))
        (congrArg₂ C.tensorObj (congrArg Prod.fst hB) (congrArg Prod.snd hA)) f := by
    intro _ _ _ _ hA hB f; cases hA; cases hB; rfl
  rw [hCastInt, hCastInt]
  dsimp [IntHom] at g
  unfold intAdjL negAdjL posAdjL posAdjLInv intDualHom opSMC
  dsimp only [intUnit, intDual, intTensorObj, posTensorObj, negTensorObj]
  rw [castHom_op]
  have hu1 : C.tensorHom (C.symm C.unit P.1) (C.id C.unit) =
      castHom (C.tensor_unit _).symm (C.tensor_unit _).symm (C.symm C.unit P.1) := by
    rw [← castHom_eq_iff]; exact C.tensorHom_unit_right (C.symm C.unit P.1)
  have hu2 : C.tensorHom (C.symm C.unit P.2) (C.id C.unit) =
      castHom (C.tensor_unit _).symm (C.tensor_unit _).symm (C.symm C.unit P.2) := by
    rw [← castHom_eq_iff]; exact C.tensorHom_unit_right (C.symm C.unit P.2)
  rw [hu1, hu2, castHom_trans, castHom_trans]
  have hcc1 : ∀ {A₁ A₂ B₁ B₂ D₁ D₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂) (hD : D₁ = D₂)
      (a : C.Hom B₁ D₁) (b : C.Hom A₁ B₁),
      C.comp (castHom hB hD a) (castHom hA hB b) = castHom hA hD (C.comp a b) := by
    intro _ _ _ _ _ _ hA hB hD a b; cases hA; cases hB; cases hD; rfl
  change castHom (Hom := C.Hom) _ _ (C.comp (castHom _ _ (C.symm C.unit P.2))
      (C.comp (castHom _ _ g) (castHom _ _ (C.symm C.unit P.1)))) =
    C.comp (C.symm C.unit P.2) (C.comp g (C.symm C.unit P.1))
  rw [hcc1 _ _ _ g (C.symm C.unit P.1), hcc1 _ _ _ (C.symm C.unit P.2), castHom_trans, castHom_rfl]

/-- Garner-Schäppi (2016) Theorem 3 / Prop 5 & 6 for `IntCat C`:
finite coproducts in `IntCat C` are automatically finite biproducts. -/
theorem intCat_hasFiniteCoproducts_imp_hasFiniteBiproducts
    (hC : HasFiniteCoproducts (IntCat C)) :
    HasFiniteBiproducts (IntCat C) := by
  rcases hC with ⟨⟨Z, hZ⟩, hCop⟩
  have hZTerm : IsTerminal (IntCat C) Z := intCat_isInitial_imp_isTerminal C hZ
  have hZero : IsZeroObj (IntCat C) Z := ⟨hZ, hZTerm⟩
  let z : ∀ {A B : C.Obj × C.Obj}, IntHom C A B := fun {A B} => zeroHomOfZero (IntCat C) hZero A B
  have hcz : ∀ {A B D : C.Obj × C.Obj} (f : IntHom C B D), intComp C f (z (A := A) (B := B)) = z :=
    fun f => comp_zeroHomOfZero (IntCat C) hZero f
  have hzc : ∀ {A B D : C.Obj × C.Obj} (f : IntHom C A B), intComp C (z (A := B) (B := D)) f = z :=
    fun f => zeroHomOfZero_comp (IntCat C) hZero f
  -- Step 1: Construct `δ_I : I → I + I` with `π₁ ∘ δ_I = id_I` and `π₂ ∘ δ_I = id_I`.
  let I := intUnit C
  let PI : BinaryCoproduct (IntCat C) I I := Classical.choice (hCop I I)
  let πI₁ : IntHom C PI.obj I := PI.desc (intId C I) z
  let πI₂ : IntHom C PI.obj I := PI.desc z (intId C I)
  let D := intDual C PI.obj
  let p₁ : IntHom C D I := intDualHom C PI.ι₁
  let p₂ : IntHom C D I := intDualHom C PI.ι₂
  let DP := intTensorL_preserves_coprod C D PI
  let castD : IntHom C (intTensorObj C D I) D :=
    castHom (Hom := IntHom C) (intTensorObj_unit_right C D).symm rfl (intId C D)
  let castDInv : IntHom C D (intTensorObj C D I) :=
    castHom (Hom := IntHom C) rfl (intTensorObj_unit_right C D).symm (intId C D)
  have hCastD : ∀ {X : C.Obj × C.Obj} (f : IntHom C X (intTensorObj C D I)),
      intComp C castD f = castHom (Hom := IntHom C) rfl (intTensorObj_unit_right C D) f :=
    fun f => intComp_cast_unit_right C f
  let ηP : IntHom C I (intTensorObj C D PI.obj) :=
    intAdjL C PI.obj (castHom (Hom := IntHom C) (intTensorObj_unit_right C PI.obj).symm rfl (intId C PI.obj))
  let δI : IntHom C I PI.obj :=
    intComp C (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD)) (intComp C PI.ι₂ (intComp C p₂ castD))) ηP
  have hπI₁_δI : intComp C πI₁ δI = intId C I := by
    dsimp [δI]
    refine (intComp_assoc C πI₁ (DP.desc _ _) ηP).symm.trans ?_
    have hEq : intComp C πI₁ (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD))
          (intComp C PI.ι₂ (intComp C p₂ castD))) =
        intComp C p₁ (intComp C castD (intTensorL C D πI₁)) := by
      have h1 : intComp C (intComp C πI₁ (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD))
            (intComp C PI.ι₂ (intComp C p₂ castD)))) DP.ι₁ = intComp C p₁ castD := by
        rw [intComp_assoc, intCat_desc_ι₁ C DP, ← intComp_assoc, intCat_desc_ι₁ C PI, intComp_id_left]
      have h2 : intComp C (intComp C πI₁ (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD))
            (intComp C PI.ι₂ (intComp C p₂ castD)))) DP.ι₂ = z := by
        rw [intComp_assoc, intCat_desc_ι₂ C DP, ← intComp_assoc, intCat_desc_ι₂ C PI, hzc]
      have h3 : intComp C (intComp C p₁ (intComp C castD (intTensorL C D πI₁))) DP.ι₁ =
          intComp C p₁ castD := by
        change intComp C (intComp C p₁ (intComp C castD (intTensorL C D πI₁))) (intTensorL C D PI.ι₁) = _
        rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₁ C PI, intTensorL_id, intComp_id_right]
      have h4 : intComp C (intComp C p₁ (intComp C castD (intTensorL C D πI₁))) DP.ι₂ = z := by
        change intComp C (intComp C p₁ (intComp C castD (intTensorL C D πI₁))) (intTensorL C D PI.ι₂) = _
        rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₂ C PI]
        have htz : intTensorL C D (z (A := I) (B := I)) = z := by
          -- `intTensorL D` preserves zero morphisms since `D ⊗ Z` is initial (and hence zero)!
          have hInitDZ : IsInitial (IntCat C) (intTensorObj C D Z) :=
            intTensorL_preserves_initial C D hZ
          have hZeroDZ : IsZeroObj (IntCat C) (intTensorObj C D Z) :=
            ⟨hInitDZ, intCat_isInitial_imp_isTerminal C hInitDZ⟩
          change intTensorL C D (intComp C (hZero.1 I).choose (hZero.2 I).choose) = _
          rw [← intTensorL_comp]
          -- Any morphism factoring through `D ⊗ Z` equals `z` (factors through `Z`)!
          have hz1 : intComp C (intTensorL C D (hZero.1 I).choose) (intTensorL C D (hZero.2 I).choose) =
              intComp C (intComp C (intTensorL C D (hZero.1 I).choose) (hZero.1 (intTensorObj C D Z)).choose)
                (intComp C (hZero.2 (intTensorObj C D Z)).choose (intTensorL C D (hZero.2 I).choose)) := by
            rw [intComp_assoc, ← intComp_assoc C (hZero.1 (intTensorObj C D Z)).choose]
            have hid : intComp C (hZero.1 (intTensorObj C D Z)).choose (hZero.2 (intTensorObj C D Z)).choose =
                intId C (intTensorObj C D Z) := by
              rcases hInitDZ (intTensorObj C D Z) with ⟨u, hu⟩
              exact (hu _).trans (hu (intId C _)).symm
            rw [hid, intComp_id_left]
          rw [hz1]
          exact zeroHomOfZero_eq (IntCat C) hZero _ _
        rw [htz, hcz, hcz]
      rw [DP.uniq _ _ _ h1 h2, DP.uniq _ _ _ h3 h4]
    rw [hEq]; dsimp only [DP]; rw [intComp_assoc, intComp_assoc]
    -- `intComp C (intTensorL C D πI₁) ηP = intAdjL C PI.obj (castHom ... πI₁)`:
    have hAdj : intComp C (intTensorL C D πI₁) ηP =
        intAdjL C PI.obj (castHom (Hom := IntHom C) (intTensorObj_unit_right C PI.obj).symm rfl πI₁) := by
      dsimp [ηP, D]
      rw [← intAdjL_nat_right]
      congr 1
      have hHelp : ∀ {U V : C.Obj × C.Obj} (hUV : U = V) (f : IntHom C V I),
          intComp C f (castHom (Hom := IntHom C) hUV.symm rfl (intId C V)) =
          castHom (Hom := IntHom C) hUV.symm rfl f := by
        intro _ _ hUV f; cases hUV; exact intComp_id_right C f
      exact hHelp (intTensorObj_unit_right C PI.obj) πI₁
    rw [hAdj, hCastD, intAdjL_unit_eq_intDualHom C πI₁]
    dsimp [p₁]
    rw [← intDualHom_comp, intCat_desc_ι₁ C PI, intDualHom_id]
  have hπI₂_δI : intComp C πI₂ δI = intId C I := by
    dsimp [δI]
    refine (intComp_assoc C πI₂ (DP.desc _ _) ηP).symm.trans ?_
    have hEq : intComp C πI₂ (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD))
          (intComp C PI.ι₂ (intComp C p₂ castD))) =
        intComp C p₂ (intComp C castD (intTensorL C D πI₂)) := by
      have h1 : intComp C (intComp C πI₂ (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD))
            (intComp C PI.ι₂ (intComp C p₂ castD)))) DP.ι₁ = z := by
        rw [intComp_assoc, intCat_desc_ι₁ C DP, ← intComp_assoc, intCat_desc_ι₁ C PI, hzc]
      have h2 : intComp C (intComp C πI₂ (DP.desc (intComp C PI.ι₁ (intComp C p₁ castD))
            (intComp C PI.ι₂ (intComp C p₂ castD)))) DP.ι₂ = intComp C p₂ castD := by
        rw [intComp_assoc, intCat_desc_ι₂ C DP, ← intComp_assoc, intCat_desc_ι₂ C PI, intComp_id_left]
      have h3 : intComp C (intComp C p₂ (intComp C castD (intTensorL C D πI₂))) DP.ι₁ = z := by
        change intComp C (intComp C p₂ (intComp C castD (intTensorL C D πI₂))) (intTensorL C D PI.ι₁) = _
        rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₁ C PI]
        have hInitDZ : IsInitial (IntCat C) (intTensorObj C D Z) :=
          intTensorL_preserves_initial C D hZ
        have htz : intTensorL C D (z (A := I) (B := I)) = z := by
          change intTensorL C D (intComp C (hZero.1 I).choose (hZero.2 I).choose) = _
          rw [← intTensorL_comp]
          have hid : intComp C (hZero.1 (intTensorObj C D Z)).choose (hZero.2 (intTensorObj C D Z)).choose =
              intId C (intTensorObj C D Z) := by
            rcases hInitDZ (intTensorObj C D Z) with ⟨u, hu⟩
            exact (hu _).trans (hu (intId C _)).symm
          have hz1 : intComp C (intTensorL C D (hZero.1 I).choose) (intTensorL C D (hZero.2 I).choose) =
              intComp C (intComp C (intTensorL C D (hZero.1 I).choose) (hZero.1 (intTensorObj C D Z)).choose)
                (intComp C (hZero.2 (intTensorObj C D Z)).choose (intTensorL C D (hZero.2 I).choose)) := by
            rw [intComp_assoc, ← intComp_assoc C (hZero.1 (intTensorObj C D Z)).choose, hid, intComp_id_left]
          rw [hz1]
          exact zeroHomOfZero_eq (IntCat C) hZero _ _
        rw [htz, hcz, hcz]
      have h4 : intComp C (intComp C p₂ (intComp C castD (intTensorL C D πI₂))) DP.ι₂ =
          intComp C p₂ castD := by
        change intComp C (intComp C p₂ (intComp C castD (intTensorL C D πI₂))) (intTensorL C D PI.ι₂) = _
        rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₂ C PI, intTensorL_id, intComp_id_right]
      rw [DP.uniq _ _ _ h1 h2, DP.uniq _ _ _ h3 h4]
    rw [hEq]; dsimp only [DP]; rw [intComp_assoc, intComp_assoc]
    have hAdj : intComp C (intTensorL C D πI₂) ηP =
        intAdjL C PI.obj (castHom (Hom := IntHom C) (intTensorObj_unit_right C PI.obj).symm rfl πI₂) := by
      dsimp [ηP, D]
      rw [← intAdjL_nat_right]
      congr 1
      have hHelp : ∀ {U V : C.Obj × C.Obj} (hUV : U = V) (f : IntHom C V I),
          intComp C f (castHom (Hom := IntHom C) hUV.symm rfl (intId C V)) =
          castHom (Hom := IntHom C) hUV.symm rfl f := by
        intro _ _ hUV f; cases hUV; exact intComp_id_right C f
      exact hHelp (intTensorObj_unit_right C PI.obj) πI₂
    rw [hAdj, hCastD, intAdjL_unit_eq_intDualHom C πI₂]
    dsimp [p₂]
    rw [← intDualHom_comp, intCat_desc_ι₂ C PI, intDualHom_id]
  -- Helper: `intTensorL X` preserves zero morphisms `z`:
  have hTensorZero : ∀ (X A B : C.Obj × C.Obj),
      intTensorL C X (z (A := A) (B := B)) = z := by
    intro X A B
    have hInitXZ : IsInitial (IntCat C) (intTensorObj C X Z) :=
      intTensorL_preserves_initial C X hZ
    change intTensorL C X (intComp C (hZero.1 B).choose (hZero.2 A).choose) = _
    rw [← intTensorL_comp]
    have hid : intComp C (hZero.1 (intTensorObj C X Z)).choose (hZero.2 (intTensorObj C X Z)).choose =
        intId C (intTensorObj C X Z) := by
      rcases hInitXZ (intTensorObj C X Z) with ⟨u, hu⟩
      exact (hu _).trans (hu (intId C _)).symm
    have hz1 : intComp C (intTensorL C X (hZero.1 B).choose) (intTensorL C X (hZero.2 A).choose) =
        intComp C (intComp C (intTensorL C X (hZero.1 B).choose) (hZero.1 (intTensorObj C X Z)).choose)
          (intComp C (hZero.2 (intTensorObj C X Z)).choose (intTensorL C X (hZero.2 A).choose)) := by
      rw [intComp_assoc, ← intComp_assoc C (hZero.1 (intTensorObj C X Z)).choose, hid, intComp_id_left]
    rw [hz1]
    exact zeroHomOfZero_eq (IntCat C) hZero _ _
  -- Step 2: For any `A, B`, the canonical comparison morphism `κ : A + B → A × B` has a right inverse `r`!
  have hRightInv : ∀ (A B : C.Obj × C.Obj)
      (S : BinaryCoproduct (IntCat C) A B) (P : BinaryProduct (IntCat C) A B),
      let κ : IntHom C S.obj P.obj :=
        P.lift (S.desc (intId C A) z) (S.desc z (intId C B))
      ∃ r : IntHom C P.obj S.obj, intComp C κ r = intId C P.obj := by
    intro A B S P κ
    let X := P.obj
    let XP := intTensorL_preserves_coprod C X PI
    let castX : IntHom C (intTensorObj C X I) X :=
      castHom (Hom := IntHom C) (intTensorObj_unit_right C X).symm rfl (intId C X)
    let castXInv : IntHom C X (intTensorObj C X I) :=
      castHom (Hom := IntHom C) rfl (intTensorObj_unit_right C X).symm (intId C X)
    have hCastXX : intComp C castX castXInv = intId C X :=
      intComp_cast_unit_cancel C X
    let δX : IntHom C X (intTensorObj C X PI.obj) :=
      intComp C (intTensorL C X δI) castXInv
    let r : IntHom C X S.obj :=
      intComp C (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
        (intComp C S.ι₂ (intComp C P.π₂ castX))) δX
    refine ⟨r, ?_⟩
    have hU := P.uniq P.π₁ P.π₂ (intComp C κ r)
    have hId := P.uniq P.π₁ P.π₂ (intId C P.obj) (intComp_id_right C P.π₁) (intComp_id_right C P.π₂)
    rw [hId]; apply hU
    · change intComp C P.π₁ (intComp C κ r) = P.π₁
      rw [← intComp_assoc C P.π₁ κ r]
      have hκ1 : intComp C P.π₁ κ = S.desc (intId C A) z := intCat_π₁_lift C P _ _
      rw [hκ1]
      dsimp [r, δX]
      refine (intComp_assoc C (S.desc _ _) (XP.desc _ _) _).symm.trans ?_
      have hEq : intComp C (S.desc (intId C A) z)
            (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
              (intComp C S.ι₂ (intComp C P.π₂ castX))) =
          intComp C P.π₁ (intComp C castX (intTensorL C X πI₁)) := by
        have h1 : intComp C (intComp C (S.desc (intId C A) z)
              (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
                (intComp C S.ι₂ (intComp C P.π₂ castX)))) XP.ι₁ = intComp C P.π₁ castX := by
          rw [intComp_assoc, intCat_desc_ι₁ C XP, ← intComp_assoc, intCat_desc_ι₁ C S, intComp_id_left]
        have h2 : intComp C (intComp C (S.desc (intId C A) z)
              (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
                (intComp C S.ι₂ (intComp C P.π₂ castX)))) XP.ι₂ = z := by
          rw [intComp_assoc, intCat_desc_ι₂ C XP, ← intComp_assoc, intCat_desc_ι₂ C S, hzc]
        have h3 : intComp C (intComp C P.π₁ (intComp C castX (intTensorL C X πI₁))) XP.ι₁ =
            intComp C P.π₁ castX := by
          change intComp C (intComp C P.π₁ (intComp C castX (intTensorL C X πI₁))) (intTensorL C X PI.ι₁) = _
          rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₁ C PI, intTensorL_id, intComp_id_right]
        have h4 : intComp C (intComp C P.π₁ (intComp C castX (intTensorL C X πI₁))) XP.ι₂ = z := by
          change intComp C (intComp C P.π₁ (intComp C castX (intTensorL C X πI₁))) (intTensorL C X PI.ι₂) = _
          rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₂ C PI, hTensorZero, hcz, hcz]
        rw [XP.uniq _ _ _ h1 h2, XP.uniq _ _ _ h3 h4]
      rw [hEq]; dsimp only [XP]; rw [intComp_assoc, intComp_assoc, ← intComp_assoc C (intTensorL C X πI₁),
        intTensorL_comp, hπI₁_δI, intTensorL_id, intComp_id_left, hCastXX, intComp_id_right]
    · change intComp C P.π₂ (intComp C κ r) = P.π₂
      rw [← intComp_assoc C P.π₂ κ r]
      have hκ2 : intComp C P.π₂ κ = S.desc z (intId C B) := intCat_π₂_lift C P _ _
      rw [hκ2]
      dsimp [r, δX]
      refine (intComp_assoc C (S.desc _ _) (XP.desc _ _) _).symm.trans ?_
      have hEq : intComp C (S.desc z (intId C B))
            (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
              (intComp C S.ι₂ (intComp C P.π₂ castX))) =
          intComp C P.π₂ (intComp C castX (intTensorL C X πI₂)) := by
        have h1 : intComp C (intComp C (S.desc z (intId C B))
              (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
                (intComp C S.ι₂ (intComp C P.π₂ castX)))) XP.ι₁ = z := by
          rw [intComp_assoc, intCat_desc_ι₁ C XP, ← intComp_assoc, intCat_desc_ι₁ C S, hzc]
        have h2 : intComp C (intComp C (S.desc z (intId C B))
              (XP.desc (intComp C S.ι₁ (intComp C P.π₁ castX))
                (intComp C S.ι₂ (intComp C P.π₂ castX)))) XP.ι₂ = intComp C P.π₂ castX := by
          rw [intComp_assoc, intCat_desc_ι₂ C XP, ← intComp_assoc, intCat_desc_ι₂ C S, intComp_id_left]
        have h3 : intComp C (intComp C P.π₂ (intComp C castX (intTensorL C X πI₂))) XP.ι₁ = z := by
          change intComp C (intComp C P.π₂ (intComp C castX (intTensorL C X πI₂))) (intTensorL C X PI.ι₁) = _
          rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₁ C PI, hTensorZero, hcz, hcz]
        have h4 : intComp C (intComp C P.π₂ (intComp C castX (intTensorL C X πI₂))) XP.ι₂ =
            intComp C P.π₂ castX := by
          change intComp C (intComp C P.π₂ (intComp C castX (intTensorL C X πI₂))) (intTensorL C X PI.ι₂) = _
          rw [intComp_assoc, intComp_assoc, intTensorL_comp, intCat_desc_ι₂ C PI, intTensorL_id, intComp_id_right]
        rw [XP.uniq _ _ _ h1 h2, XP.uniq _ _ _ h3 h4]
      rw [hEq]; dsimp only [XP]; rw [intComp_assoc, intComp_assoc, ← intComp_assoc C (intTensorL C X πI₂),
        intTensorL_comp, hπI₂_δI, intTensorL_id, intComp_id_left, hCastXX, intComp_id_right]
  -- Step 3: For every `A, B`, construct `BinaryBiproduct (IntCat C) Z A B`!
  refine ⟨Z, hZero, fun A B => ?_⟩
  let S : BinaryCoproduct (IntCat C) A B := Classical.choice (hCop A B)
  let SDual : BinaryCoproduct (IntCat C) (intDual C A) (intDual C B) :=
    Classical.choice (hCop (intDual C A) (intDual C B))
  let P : BinaryProduct (IntCat C) A B := intDual_coprod_to_prod C SDual
  let PDual : BinaryProduct (IntCat C) (intDual C A) (intDual C B) :=
    intDual_coprod_to_prod C S
  let κ : IntHom C S.obj P.obj := P.lift (S.desc (intId C A) z) (S.desc z (intId C B))
  let κDual : IntHom C SDual.obj PDual.obj :=
    PDual.lift (SDual.desc (intId C (intDual C A)) z) (SDual.desc z (intId C (intDual C B)))
  -- Key observation: `intDualHom C κDual = κ`!
  have hκDual : intDualHom C κDual = κ := by
    -- Both are `S.obj → P.obj`; check via `P.uniq` and `S.uniq`:
    have hDualZ : ∀ {U V : C.Obj × C.Obj}, intDualHom C (z (A := U) (B := V)) = z := by
      intro U V
      change intDualHom C (intComp C (hZero.1 V).choose (hZero.2 U).choose) = _
      rw [intDualHom_comp]
      -- Factors through `intDual C Z`, which is also zero!
      have hDZ : IsZeroObj (IntCat C) (intDual C Z) :=
        ⟨intDual_isTerminal_to_isInitial C hZTerm, intDual_isInitial_to_isTerminal C hZ⟩
      have hid : intComp C (hZero.1 (intDual C Z)).choose (hZero.2 (intDual C Z)).choose =
          intId C (intDual C Z) := by
        rcases hDZ.1 (intDual C Z) with ⟨u, hu⟩
        exact (hu _).trans (hu (intId C _)).symm
      have hz1 : intComp C (intDualHom C (hZero.2 U).choose) (intDualHom C (hZero.1 V).choose) =
          intComp C (intComp C (intDualHom C (hZero.2 U).choose) (hZero.1 (intDual C Z)).choose)
            (intComp C (hZero.2 (intDual C Z)).choose (intDualHom C (hZero.1 V).choose)) := by
        rw [intComp_assoc, ← intComp_assoc C (hZero.1 (intDual C Z)).choose, hid, intComp_id_left]
      rw [hz1]
      exact zeroHomOfZero_eq (IntCat C) hZero _ _
    have hSI₁ : intDualHom C PDual.π₁ = S.ι₁ := intDualHom_invol C S.ι₁
    have hSI₂ : intDualHom C PDual.π₂ = S.ι₂ := intDualHom_invol C S.ι₂
    apply P.uniq (S.desc (intId C A) z) (S.desc z (intId C B)) (intDualHom C κDual)
    · apply S.uniq (intId C A) z (intComp C P.π₁ (intDualHom C κDual))
      · change intComp C (intComp C (intDualHom C SDual.ι₁) (intDualHom C κDual)) S.ι₁ = intId C A
        rw [← intDualHom_comp, ← hSI₁, ← intDualHom_comp, ← intComp_assoc C PDual.π₁ κDual SDual.ι₁,
          intCat_π₁_lift C PDual, intCat_desc_ι₁ C SDual, intDualHom_id]
      · change intComp C (intComp C (intDualHom C SDual.ι₁) (intDualHom C κDual)) S.ι₂ = z
        rw [← intDualHom_comp, ← hSI₂, ← intDualHom_comp, ← intComp_assoc C PDual.π₂ κDual SDual.ι₁,
          intCat_π₂_lift C PDual, intCat_desc_ι₁ C SDual, hDualZ]
    · apply S.uniq z (intId C B) (intComp C P.π₂ (intDualHom C κDual))
      · change intComp C (intComp C (intDualHom C SDual.ι₂) (intDualHom C κDual)) S.ι₁ = z
        rw [← intDualHom_comp, ← hSI₁, ← intDualHom_comp, ← intComp_assoc C PDual.π₁ κDual SDual.ι₂,
          intCat_π₁_lift C PDual, intCat_desc_ι₂ C SDual, hDualZ]
      · change intComp C (intComp C (intDualHom C SDual.ι₂) (intDualHom C κDual)) S.ι₂ = intId C B
        rw [← intDualHom_comp, ← hSI₂, ← intDualHom_comp, ← intComp_assoc C PDual.π₂ κDual SDual.ι₂,
          intCat_π₂_lift C PDual, intCat_desc_ι₂ C SDual, intDualHom_id]
  rcases hRightInv A B S P with ⟨r, hr⟩
  rcases hRightInv (intDual C A) (intDual C B) SDual PDual with ⟨rDual, hrDual⟩
  have hl : intComp C (intDualHom C rDual) κ = intId C S.obj := by
    rw [← hκDual, ← intDualHom_comp, hrDual, intDualHom_id]
  have hlr : intDualHom C rDual = r := by
    calc intDualHom C rDual = intComp C (intDualHom C rDual) (intId C P.obj) := (intComp_id_right C _).symm
      _ = intComp C (intDualHom C rDual) (intComp C κ r) := by rw [hr]
      _ = intComp C (intComp C (intDualHom C rDual) κ) r := (intComp_assoc C _ _ _).symm
      _ = intComp C (intId C S.obj) r := by rw [hl]
      _ = r := intComp_id_left C r
  have hrl : intComp C r κ = intId C S.obj := by rw [← hlr]; exact hl
  -- Now transport `P` along the isomorphism `κ : S.obj ≃ P.obj` to make `S.obj` a `BinaryProduct`!
  let PS : BinaryProduct (IntCat C) A B := {
    obj := S.obj
    π₁ := intComp C P.π₁ κ
    π₂ := intComp C P.π₂ κ
    lift := fun f g => intComp C r (P.lift f g)
    π₁_lift := fun f g => by
      change intComp C (intComp C P.π₁ κ) (intComp C r (P.lift f g)) = f
      rw [intComp_assoc, ← intComp_assoc C κ, hr, intComp_id_left, intCat_π₁_lift C P]
    π₂_lift := fun f g => by
      change intComp C (intComp C P.π₂ κ) (intComp C r (P.lift f g)) = g
      rw [intComp_assoc, ← intComp_assoc C κ, hr, intComp_id_left, intCat_π₂_lift C P]
    uniq := fun f g h h1 h2 => by
      have hk : intComp C κ h = P.lift f g := by
        apply P.uniq
        · change intComp C P.π₁ (intComp C κ h) = f; rw [← intComp_assoc]; exact h1
        · change intComp C P.π₂ (intComp C κ h) = g; rw [← intComp_assoc]; exact h2
      calc h = intComp C (intId C S.obj) h := (intComp_id_left C h).symm
        _ = intComp C (intComp C r κ) h := by rw [hrl]
        _ = intComp C r (intComp C κ h) := intComp_assoc C r κ h
        _ = intComp C r (P.lift f g) := by rw [hk]
  }
  refine ⟨{
    prod := PS
    coprod := S
    same_obj := rfl
    π₁_ι₁ := by
      change intComp C (intComp C P.π₁ κ) S.ι₁ = intId C A
      dsimp only [κ]; rw [intCat_π₁_lift C P, intCat_desc_ι₁ C S]
    π₂_ι₂ := by
      change intComp C (intComp C P.π₂ κ) S.ι₂ = intId C B
      dsimp only [κ]; rw [intCat_π₂_lift C P, intCat_desc_ι₂ C S]
    π₁_ι₂ := ⟨(hZero.2 B).choose, (hZero.1 A).choose, by
      change intComp C (intComp C P.π₁ κ) S.ι₂ = _
      dsimp only [κ]; rw [intCat_π₁_lift C P, intCat_desc_ι₂ C S]
      rfl⟩
    π₂_ι₁ := ⟨(hZero.2 A).choose, (hZero.1 B).choose, by
      change intComp C (intComp C P.π₂ κ) S.ι₁ = _
      dsimp only [κ]; rw [intCat_π₂_lift C P, intCat_desc_ι₁ C S]
      rfl⟩
  }⟩

theorem intCat_coprod_iff_biprod :
    HasFiniteCoproducts (IntCat C) ↔ HasFiniteBiproducts (IntCat C) := by
  constructor
  · exact intCat_hasFiniteCoproducts_imp_hasFiniteBiproducts C
  · rintro ⟨Z, ⟨hZ, _⟩, hbp⟩
    exact ⟨⟨Z, hZ⟩, fun A B => let ⟨bp⟩ := hbp A B; ⟨bp.coprod⟩⟩

end HoustonGarnerSchappi


/-!
## Section 4: Positive Witness — `MatBoolMul` (Boolean Matrices under Kronecker Product)

`MatBoolMul` is a non-thin strict traced symmetric monoidal category whose `Int(MatBoolMul)`
is non-thin and has all finite biproducts.
-/

section PositiveWitness

/-- Existential quantifier over `Fin n` returning `Bool`. -/
def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ || anyFin n (fun i => p ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem anyFin_eq_true : ∀ (n : Nat) (p : Fin n → Bool),
    anyFin n p = true ↔ ∃ i : Fin n, p i = true
  | 0, p => by
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, p => by
    simp only [anyFin, Bool.or_eq_true, anyFin_eq_true n]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h⟩
      · exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hi⟩
    · rintro ⟨⟨k, hk⟩, h⟩
      cases k with
      | zero => exact Or.inl h
      | succ k' => exact Or.inr ⟨⟨k', Nat.lt_of_succ_lt_succ hk⟩, h⟩

/-- Product index pairing `Fin m × Fin n → Fin (m * n)`. -/
def finMul {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.1 * n + j.1, by
    have h1 : (i.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.2
    have h2 : i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 (i.1 * n)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le h2 h1⟩

/-- First projection `Fin (m * n) → Fin m`. -/
def finMulFst {m n : Nat} (k : Fin (m * n)) : Fin m :=
  ⟨k.1 / n, by
    have hn : 0 < n := by
      cases n with
      | zero => simp at k; exact Fin.elim0 k
      | succ n' => exact Nat.zero_lt_succ n'
    exact (Nat.div_lt_iff_lt_mul hn).mpr k.2⟩

/-- Second projection `Fin (m * n) → Fin n`. -/
def finMulSnd {m n : Nat} (k : Fin (m * n)) : Fin n :=
  ⟨k.1 % n, by
    have hn : 0 < n := by
      cases n with
      | zero => simp at k; exact Fin.elim0 k
      | succ n' => exact Nat.zero_lt_succ n'
    exact Nat.mod_lt k.1 hn⟩

theorem finMulFst_finMul {m n : Nat} (i : Fin m) (j : Fin n) :
    finMulFst (finMul i j) = i := by
  apply Fin.ext
  dsimp [finMulFst, finMul]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  rw [Nat.mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, Nat.add_zero]

theorem finMulSnd_finMul {m n : Nat} (i : Fin m) (j : Fin n) :
    finMulSnd (finMul i j) = j := by
  apply Fin.ext
  dsimp [finMulSnd, finMul]
  rw [Nat.mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

theorem finMul_eta {m n : Nat} (k : Fin (m * n)) :
    finMul (finMulFst k) (finMulSnd k) = k := by
  apply Fin.ext
  dsimp [finMul, finMulFst, finMulSnd]
  rw [Nat.mul_comm (k.1 / n) n]
  exact Nat.div_add_mod k.1 n

theorem finMul_inj {m n : Nat} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : finMul i₁ j₁ = finMul i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · have := congrArg finMulFst h; rwa [finMulFst_finMul, finMulFst_finMul] at this
  · have := congrArg finMulSnd h; rwa [finMulSnd_finMul, finMulSnd_finMul] at this

/-- Cayley-encoded natural numbers so `tensor_assoc`, `unit_tensor`, `tensor_unit` are `rfl`. -/
abbrev MulObj : Type := { f : Nat → Nat // ∀ x, f x = f 1 * x }

def mulObjOf (n : Nat) : MulObj :=
  ⟨fun x => n * x, fun x => by dsimp only; rw [Nat.mul_one]⟩

abbrev mulDim (A : MulObj) : Nat := A.1 1

abbrev mulUnit : MulObj := ⟨fun x => x, fun x => (Nat.one_mul x).symm⟩

def mulTensorObj (A B : MulObj) : MulObj :=
  ⟨fun x => A.1 (B.1 x), fun x => by
    dsimp only; rw [A.2 (B.1 x), B.2 x, A.2 (B.1 1), Nat.mul_assoc]⟩

theorem mulDim_unit : mulDim mulUnit = 1 := rfl

theorem mulDim_of (n : Nat) : mulDim (mulObjOf n) = n := Nat.mul_one n

theorem mulDim_tensor (A B : MulObj) : mulDim (mulTensorObj A B) = mulDim A * mulDim B := by
  dsimp [mulDim, mulTensorObj]
  rw [A.2 (B.1 1)]

/-- Cast a `Fin` index along an equality of sizes. -/
def finCast {m n : Nat} (h : m = n) (i : Fin m) : Fin n :=
  ⟨i.1, h ▸ i.2⟩

theorem finCast_val {m n : Nat} (h : m = n) (i : Fin m) : (finCast h i).1 = i.1 := rfl

theorem finCast_finCast {m n p : Nat} (h1 : m = n) (h2 : n = p) (i : Fin m) :
    finCast h2 (finCast h1 i) = finCast (h1.trans h2) i := rfl

theorem finCast_eq_iff {m n : Nat} (h : m = n) (i : Fin m) (j : Fin n) :
    finCast h i = j ↔ i = finCast h.symm j := by
  cases h; rfl

theorem finCast_inj {m n : Nat} (h : m = n) {i j : Fin m} (heq : finCast h i = finCast h j) :
    i = j := by
  cases h; exact heq

theorem finCast_symm {m n : Nat} (h : m = n) (x : Fin n) :
    finCast h (finCast h.symm x) = x := by
  cases h; rfl

/-- Finite Boolean matrices under Kronecker product as a `StrictTracedSMC`. -/
abbrev MatBoolMul : StrictTracedSMC where
  Obj := MulObj
  Hom A B := Fin (mulDim A) → Fin (mulDim B) → Bool
  id A := fun i j => decide (i = j)
  comp {A B C} g f := fun i k => anyFin (mulDim B) (fun j => f i j && g j k)
  assoc {A B C D} h g f := by
    funext i l
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨j, h1, k, h2, h3⟩; exact ⟨k, ⟨j, h1, h2⟩, h3⟩
    · rintro ⟨k, ⟨j, h1, h2⟩, h3⟩; exact ⟨j, h1, k, h2, h3⟩
  id_comp {A B} f := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro h; exact ⟨j, h, rfl⟩
  comp_id {A B} f := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨k, rfl, hk⟩; exact hk
    · intro h; exact ⟨i, rfl, h⟩
  unit := mulUnit
  tensorObj := mulTensorObj
  tensor_assoc _ _ _ := rfl
  unit_tensor _ := rfl
  tensor_unit _ := rfl
  tensorHom {A B C D} f g := fun i j =>
    let i' := finCast (mulDim_tensor A C) i
    let j' := finCast (mulDim_tensor B D) j
    f (finMulFst i') (finMulFst j') && g (finMulSnd i') (finMulSnd j')
  tensor_id A B := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      apply Fin.ext
      have := congrArg (fun x : Fin _ => x.1) (by rw [← finMul_eta (finCast (mulDim_tensor A B) i),
        ← finMul_eta (finCast (mulDim_tensor A B) j), h1, h2] :
        finCast (mulDim_tensor A B) i = finCast (mulDim_tensor A B) j)
      exact this
    · rintro rfl; exact ⟨rfl, rfl⟩
  tensor_comp {A B C D E F} g₁ f₁ g₂ f₂ := by
    funext i k
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨finMulFst (finCast (mulDim_tensor B E) j), h1, h3⟩,
        ⟨finMulSnd (finCast (mulDim_tensor B E) j), h2, h4⟩⟩
    · rintro ⟨⟨j1, h1, h3⟩, ⟨j2, h2, h4⟩⟩
      refine ⟨finCast (mulDim_tensor B E).symm (finMul j1 j2), ?_⟩
      have hcf : finCast (mulDim_tensor B E) (finCast (mulDim_tensor B E).symm (finMul j1 j2)) =
          finMul j1 j2 := rfl
      rw [hcf, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  tensorHom_assoc {A B C A' B' C'} f g h := by
    funext i j
    dsimp [castHom]
    have hEq : ∀ (X Y Z : MulObj) (k : Fin (mulDim (mulTensorObj (mulTensorObj X Y) Z))),
        finMulFst (finCast (mulDim_tensor X Y) (finMulFst (finCast (mulDim_tensor (mulTensorObj X Y) Z) k))) =
          finMulFst (finCast (mulDim_tensor X (mulTensorObj Y Z)) k) ∧
        finMulSnd (finCast (mulDim_tensor X Y) (finMulFst (finCast (mulDim_tensor (mulTensorObj X Y) Z) k))) =
          finMulFst (finCast (mulDim_tensor Y Z) (finMulSnd (finCast (mulDim_tensor X (mulTensorObj Y Z)) k))) ∧
        finMulSnd (finCast (mulDim_tensor (mulTensorObj X Y) Z) k) =
          finMulSnd (finCast (mulDim_tensor Y Z) (finMulSnd (finCast (mulDim_tensor X (mulTensorObj Y Z)) k))) := by
      intro X Y Z k
      let a := finMulFst (finCast (mulDim_tensor X Y) (finMulFst (finCast (mulDim_tensor (mulTensorObj X Y) Z) k)))
      let b := finMulSnd (finCast (mulDim_tensor X Y) (finMulFst (finCast (mulDim_tensor (mulTensorObj X Y) Z) k)))
      let c := finMulSnd (finCast (mulDim_tensor (mulTensorObj X Y) Z) k)
      have hkVal : k.1 = a.1 * (mulDim Y * mulDim Z) + (b.1 * mulDim Z + c.1) := by
        have h1 := congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor (mulTensorObj X Y) Z) k))
        have h2 := congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor X Y) (finMulFst (finCast (mulDim_tensor (mulTensorObj X Y) Z) k))))
        dsimp [finMul, finCast] at h1 h2
        rw [← h1, ← h2, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]; rfl
      have hkEq : finCast (mulDim_tensor X (mulTensorObj Y Z)) k =
          finMul a (finCast (mulDim_tensor Y Z).symm (finMul b c)) := by
        apply Fin.ext
        dsimp [finCast, finMul]
        rw [mulDim_tensor Y Z]
        exact hkVal
      rw [hkEq, finMulFst_finMul, finMulSnd_finMul]
      have hcf : finCast (mulDim_tensor Y Z) (finCast (mulDim_tensor Y Z).symm (finMul b c)) = finMul b c := rfl
      rw [hcf, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨rfl, rfl, rfl⟩
    rcases hEq A B C i with ⟨hi1, hi2, hi3⟩
    rcases hEq A' B' C' j with ⟨hj1, hj2, hj3⟩
    rw [hi1, hi2, hi3, hj1, hj2, hj3, Bool.and_assoc]
  tensorHom_unit_left {A B} f := by
    funext i j
    dsimp [castHom]
    have h1 : ∀ (X : MulObj) (k : Fin (mulDim X)),
        finMulFst (finCast (mulDim_tensor mulUnit X) k) = ⟨0, Nat.zero_lt_one⟩ ∧
        finMulSnd (finCast (mulDim_tensor mulUnit X) k) = k := by
      intro X k
      have hk : finCast (mulDim_tensor mulUnit X) k = finMul ⟨0, Nat.zero_lt_one⟩ k := by
        apply Fin.ext; dsimp [finCast, finMul]; rw [Nat.zero_mul, Nat.zero_add]
      rw [hk, finMulFst_finMul, finMulSnd_finMul]; exact ⟨rfl, rfl⟩
    rcases h1 A i with ⟨hi1, hi2⟩
    rcases h1 B j with ⟨hj1, hj2⟩
    rw [hi1, hi2, hj1, hj2]; simp
  tensorHom_unit_right {A B} f := by
    funext i j
    dsimp [castHom]
    have h1 : ∀ (X : MulObj) (k : Fin (mulDim X)),
        finMulFst (finCast (mulDim_tensor X mulUnit) k) = k ∧
        finMulSnd (finCast (mulDim_tensor X mulUnit) k) = ⟨0, Nat.zero_lt_one⟩ := by
      intro X k
      have hk : finCast (mulDim_tensor X mulUnit) k = finMul k ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext; dsimp [finCast, finMul]; omega
      rw [hk, finMulFst_finMul, finMulSnd_finMul]; exact ⟨rfl, rfl⟩
    rcases h1 A i with ⟨hi1, hi2⟩
    rcases h1 B j with ⟨hj1, hj2⟩
    rw [hi1, hi2, hj1, hj2]; simp
  symm A B := fun i j =>
    let i' := finCast (mulDim_tensor A B) i
    let j' := finCast (mulDim_tensor B A) j
    decide (finMulFst i' = finMulSnd j' ∧ finMulSnd i' = finMulFst j')
  symm_symm A B := by
    funext i k
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      apply finCast_inj (mulDim_tensor A B)
      rw [← finMul_eta (finCast (mulDim_tensor A B) i),
        ← finMul_eta (finCast (mulDim_tensor A B) k), h1, h2, h3, h4]
    · rintro rfl
      refine ⟨finCast (mulDim_tensor B A).symm
        (finMul (finMulSnd (finCast (mulDim_tensor A B) i)) (finMulFst (finCast (mulDim_tensor A B) i))), ?_⟩
      have hcf : finCast (mulDim_tensor B A) (finCast (mulDim_tensor B A).symm
        (finMul (finMulSnd (finCast (mulDim_tensor A B) i)) (finMulFst (finCast (mulDim_tensor A B) i)))) =
        finMul (finMulSnd (finCast (mulDim_tensor A B) i)) (finMulFst (finCast (mulDim_tensor A B) i)) := rfl
      rw [hcf, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  symm_nat {A B C D} f g := by
    funext i k
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨finCast (mulDim_tensor C A).symm
        (finMul (finMulSnd (finCast (mulDim_tensor A C) i)) (finMulFst (finCast (mulDim_tensor A C) i))), ?_⟩
      have hcf : finCast (mulDim_tensor C A) (finCast (mulDim_tensor C A).symm
        (finMul (finMulSnd (finCast (mulDim_tensor A C) i)) (finMulFst (finCast (mulDim_tensor A C) i)))) =
        finMul (finMulSnd (finCast (mulDim_tensor A C) i)) (finMulFst (finCast (mulDim_tensor A C) i)) := rfl
      rw [hcf, finMulFst_finMul, finMulSnd_finMul, ← h3, ← h4]
      exact ⟨⟨rfl, rfl⟩, ⟨h2, h1⟩⟩
    · rintro ⟨j, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨finCast (mulDim_tensor B D).symm
        (finMul (finMulSnd (finCast (mulDim_tensor D B) k)) (finMulFst (finCast (mulDim_tensor D B) k))), ?_⟩
      have hcf : finCast (mulDim_tensor B D) (finCast (mulDim_tensor B D).symm
        (finMul (finMulSnd (finCast (mulDim_tensor D B) k)) (finMulFst (finCast (mulDim_tensor D B) k)))) =
        finMul (finMulSnd (finCast (mulDim_tensor D B) k)) (finMulFst (finCast (mulDim_tensor D B) k)) := rfl
      rw [hcf, finMulFst_finMul, finMulSnd_finMul, h1, h2]
      exact ⟨⟨h4, h3⟩, ⟨rfl, rfl⟩⟩
  symm_unit_left A := by
    funext i j
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hL : finCast (mulDim_tensor mulUnit A) i = finMul ⟨0, Nat.zero_lt_one⟩ i := by
      apply Fin.ext; dsimp [finCast, finMul]; rw [Nat.zero_mul, Nat.zero_add]
    have hR : finCast (mulDim_tensor A mulUnit) j = finMul j ⟨0, Nat.zero_lt_one⟩ := by
      apply Fin.ext; dsimp [finCast, finMul]; omega
    rw [hL, hR, finMulFst_finMul, finMulSnd_finMul, finMulFst_finMul, finMulSnd_finMul]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
  symm_tensor_right A B C := by
    funext i k
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have hAssoc : ∀ (P Q R : MulObj) (x : Fin (mulDim (mulTensorObj (mulTensorObj P Q) R))),
        let p := finMulFst (finCast (mulDim_tensor P Q) (finMulFst (finCast (mulDim_tensor (mulTensorObj P Q) R) x)))
        let q := finMulSnd (finCast (mulDim_tensor P Q) (finMulFst (finCast (mulDim_tensor (mulTensorObj P Q) R) x)))
        let r := finMulSnd (finCast (mulDim_tensor (mulTensorObj P Q) R) x)
        finMulFst (finCast (mulDim_tensor P (mulTensorObj Q R)) x) = p ∧
        finMulFst (finCast (mulDim_tensor Q R) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj Q R)) x))) = q ∧
        finMulSnd (finCast (mulDim_tensor Q R) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj Q R)) x))) = r := by
      intro P Q R x
      let p := finMulFst (finCast (mulDim_tensor P Q) (finMulFst (finCast (mulDim_tensor (mulTensorObj P Q) R) x)))
      let q := finMulSnd (finCast (mulDim_tensor P Q) (finMulFst (finCast (mulDim_tensor (mulTensorObj P Q) R) x)))
      let r := finMulSnd (finCast (mulDim_tensor (mulTensorObj P Q) R) x)
      have hx : finCast (mulDim_tensor P (mulTensorObj Q R)) x =
          finMul p (finCast (mulDim_tensor Q R).symm (finMul q r)) := by
        apply Fin.ext; dsimp [finCast, finMul]
        have h1 := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor (mulTensorObj P Q) R) x))
        have h2 := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor P Q) (finMulFst (finCast (mulDim_tensor (mulTensorObj P Q) R) x))))
        dsimp [finCast, finMul] at h1 h2
        rw [mulDim_tensor Q R]
        calc x.1
            = (finMulFst (finCast (mulDim_tensor (mulTensorObj P Q) R) x)).1 * mulDim R + r.1 := h1.symm
          _ = (p.1 * mulDim Q + q.1) * mulDim R + r.1 := congrArg (fun a => a * mulDim R + r.1) h2.symm
          _ = p.1 * (mulDim Q * mulDim R) + (q.1 * mulDim R + r.1) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have hfst : finMulFst (finCast (mulDim_tensor P (mulTensorObj Q R)) x) = p := by
        rw [hx, finMulFst_finMul]
      have hsnd : finMulSnd (finCast (mulDim_tensor P (mulTensorObj Q R)) x) =
          finCast (mulDim_tensor Q R).symm (finMul q r) := by
        rw [hx, finMulSnd_finMul]
      refine ⟨hfst, ?_, ?_⟩
      · exact (congrArg (fun z => finMulFst (finCast (mulDim_tensor Q R) z)) hsnd).trans (finMulFst_finMul q r)
      · exact (congrArg (fun z => finMulSnd (finCast (mulDim_tensor Q R) z)) hsnd).trans (finMulSnd_finMul q r)
    rcases hAssoc A B C i with ⟨hi1, hi2, hi3⟩
    rcases hAssoc B C A k with ⟨hk1, hk2, hk3⟩
    constructor
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5, h6⟩⟩
      rcases hAssoc B A C j with ⟨hj1, hj2, hj3⟩
      rw [hj1] at h4; rw [hj2] at h5; rw [hj3] at h6
      have hba : finMulFst (finCast (mulDim_tensor A (mulTensorObj B C)) i) = finMulSnd (finCast (mulDim_tensor (mulTensorObj B C) A) k) := by
        rw [hi1, h1, h5, hk3]
      have hbc : finMulSnd (finCast (mulDim_tensor A (mulTensorObj B C)) i) = finMulFst (finCast (mulDim_tensor (mulTensorObj B C) A) k) := by
        apply Fin.ext
        have hL := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor B C) (finMulSnd (finCast (mulDim_tensor A (mulTensorObj B C)) i))))
        have hR := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor B C) (finMulFst (finCast (mulDim_tensor (mulTensorObj B C) A) k))))
        change (finCast (mulDim_tensor B C) (finMulSnd (finCast (mulDim_tensor A (mulTensorObj B C)) i))).1 =
               (finCast (mulDim_tensor B C) (finMulFst (finCast (mulDim_tensor (mulTensorObj B C) A) k))).1
        rw [← hL, ← hR]
        dsimp only [finMul]
        rw [hi2, hi3, h2, h3, h4, h6, ← hk1, ← hk2]
      exact ⟨hba, hbc⟩
    · rintro ⟨h1, h2⟩
      let a := finMulFst (finCast (mulDim_tensor A B) (finMulFst (finCast (mulDim_tensor (mulTensorObj A B) C) i)))
      let b := finMulSnd (finCast (mulDim_tensor A B) (finMulFst (finCast (mulDim_tensor (mulTensorObj A B) C) i)))
      let c := finMulSnd (finCast (mulDim_tensor (mulTensorObj A B) C) i)
      let j : Fin (mulDim (mulTensorObj (mulTensorObj B A) C)) :=
        finCast (mulDim_tensor (mulTensorObj B A) C).symm (finMul (finCast (mulDim_tensor B A).symm (finMul b a)) c)
      refine ⟨j, ?_, ?_⟩
      · simp only [j, finCast_symm, finMulFst_finMul, finMulSnd_finMul]
        exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rcases hAssoc B A C j with ⟨hj1, hj2, hj3⟩
        simp only [j, finCast_symm, finMulFst_finMul, finMulSnd_finMul] at hj1 hj2 hj3
        rw [hj1, hj2, hj3]
        have h2' := congrArg (finCast (mulDim_tensor B C)) h2
        have hb' : b = finMulFst (finCast (mulDim_tensor B C) (finMulFst (finCast (mulDim_tensor (mulTensorObj B C) A) k))) := by
          dsimp only [b]; rw [← hi2, congrArg finMulFst h2']
        have hc' : c = finMulSnd (finCast (mulDim_tensor B C) (finMulFst (finCast (mulDim_tensor (mulTensorObj B C) A) k))) := by
          dsimp only [c]; rw [← hi3, congrArg finMulSnd h2']
        have ha' : a = finMulSnd (finCast (mulDim_tensor (mulTensorObj B C) A) k) := by
          dsimp only [a]; rw [← hi1, h1]
        exact ⟨hb'.trans hk1.symm, ha'.trans hk3.symm, hc'.trans hk2.symm⟩
  trace f := fun i j => anyFin (mulDim _) (fun u =>
    f (finCast (mulDim_tensor _ _).symm (finMul i u))
      (finCast (mulDim_tensor _ _).symm (finMul j u)))
  trace_tight_left {A B C U} g f := by
    funext a c
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, bu, h1, h2, h3⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h2 h3
      refine ⟨finMulFst (finCast (mulDim_tensor B U) bu), ⟨u, ?_⟩, h2⟩
      have hbu : bu = finCast (mulDim_tensor B U).symm (finMul (finMulFst (finCast (mulDim_tensor B U) bu)) u) := by
        apply Fin.ext
        have h := (congrArg Fin.val (finMul_eta (finCast (mulDim_tensor B U) bu))).symm
        rw [h3] at h
        exact h
      rwa [← hbu]
    · rintro ⟨b, ⟨u, h1⟩, h2⟩
      refine ⟨u, finCast (mulDim_tensor B U).symm (finMul b u), h1, ?_⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨h2, trivial⟩
  trace_tight_right {A B C U} f h := by
    funext a c
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, bu, ⟨h1, h2⟩, h3⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h1 h2
      refine ⟨finMulFst (finCast (mulDim_tensor B U) bu), h1, ⟨u, ?_⟩⟩
      have hbu : bu = finCast (mulDim_tensor B U).symm (finMul (finMulFst (finCast (mulDim_tensor B U) bu)) u) := by
        apply Fin.ext
        have h := (congrArg Fin.val (finMul_eta (finCast (mulDim_tensor B U) bu))).symm
        rw [← h2] at h
        exact h
      rwa [← hbu]
    · rintro ⟨b, h1, ⟨u, h2⟩⟩
      refine ⟨u, finCast (mulDim_tensor B U).symm (finMul b u), ?_, h2⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨h1, trivial⟩
  trace_slide {A B U V} f k := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, av, ⟨h1, h2⟩, h3⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h1 h2
      let v := finMulSnd (finCast (mulDim_tensor A V) av)
      have hav : av = finCast (mulDim_tensor A V).symm (finMul a v) := by
        apply Fin.ext
        have h := (congrArg Fin.val (finMul_eta (finCast (mulDim_tensor A V) av))).symm
        rw [← h1] at h
        exact h
      rw [hav] at h3
      refine ⟨v, finCast (mulDim_tensor B U).symm (finMul b u), h3, ?_⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨trivial, h2⟩
    · rintro ⟨v, bu, h1, h2, h3⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h2 h3
      let u := finMulSnd (finCast (mulDim_tensor B U) bu)
      have hbu : bu = finCast (mulDim_tensor B U).symm (finMul b u) := by
        apply Fin.ext
        have h := (congrArg Fin.val (finMul_eta (finCast (mulDim_tensor B U) bu))).symm
        rw [h2] at h
        exact h
      rw [hbu] at h1
      refine ⟨u, finCast (mulDim_tensor A V).symm (finMul a v), ?_, h1⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨trivial, h3⟩
  trace_vanish_unit {A B} f := by
    funext i j
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true]
    have hEq : ∀ (X : MulObj) (x : Fin (mulDim X)),
        finCast (mulDim_tensor X mulUnit).symm (finMul x ⟨0, Nat.zero_lt_one⟩) = x := by
      intro X x; apply Fin.ext; dsimp [finCast, finMul]; rw [mulDim_unit]; omega
    constructor
    · rintro ⟨u, hu⟩
      have hu0 : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp u.2)
      subst hu0; rwa [hEq A i, hEq B j] at hu
    · intro hf
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      rwa [hEq A i, hEq B j]
  trace_vanish_tensor {A B U V} f := by
    funext i j
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true]
    constructor
    · rintro ⟨uv, huv⟩
      refine ⟨finMulFst (finCast (mulDim_tensor U V) uv),
              finMulSnd (finCast (mulDim_tensor U V) uv), ?_⟩
      have hEq : ∀ (X : MulObj) (x : Fin (mulDim X)),
          finCast (mulDim_tensor (mulTensorObj X U) V).symm
            (finMul (finCast (mulDim_tensor X U).symm (finMul x (finMulFst (finCast (mulDim_tensor U V) uv))))
              (finMulSnd (finCast (mulDim_tensor U V) uv))) =
          finCast (mulDim_tensor X (mulTensorObj U V)).symm (finMul x uv) := by
        intro X x; apply Fin.ext; dsimp [finCast, finMul]
        have h1 := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor U V) uv))
        dsimp [finCast, finMul] at h1
        have hUV : mulDim (mulTensorObj U V) = mulDim U * mulDim V := mulDim_tensor U V
        calc (x.1 * mulDim U + (finMulFst (finCast (mulDim_tensor U V) uv)).1) * mulDim V +
              (finMulSnd (finCast (mulDim_tensor U V) uv)).1
            = x.1 * (mulDim U * mulDim V) +
              ((finMulFst (finCast (mulDim_tensor U V) uv)).1 * mulDim V +
                (finMulSnd (finCast (mulDim_tensor U V) uv)).1) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          _ = x.1 * (mulDim U * mulDim V) + uv.1 :=
              congrArg (x.1 * (mulDim U * mulDim V) + ·) h1
          _ = x.1 * mulDim (mulTensorObj U V) + uv.1 :=
              congrArg (fun a => x.1 * a + uv.1) hUV.symm
      rw [hEq A i, hEq B j]
      exact huv
    · rintro ⟨u, v, huv⟩
      refine ⟨finCast (mulDim_tensor U V).symm (finMul u v), ?_⟩
      have hEq : ∀ (X : MulObj) (x : Fin (mulDim X)),
          finCast (mulDim_tensor X (mulTensorObj U V)).symm
            (finMul x (finCast (mulDim_tensor U V).symm (finMul u v))) =
          finCast (mulDim_tensor (mulTensorObj X U) V).symm
            (finMul (finCast (mulDim_tensor X U).symm (finMul x u)) v) := by
        intro X x; apply Fin.ext; dsimp [finCast, finMul]
        rw [mulDim_tensor U V, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      rw [hEq A i, hEq B j]
      exact huv
  trace_superpose {A B C U} f := by
    funext i j
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have hEq : ∀ (X : MulObj) (k : Fin (mulDim (mulTensorObj C X))) (u : Fin (mulDim U)),
        finCast (mulDim_tensor C (mulTensorObj X U))
          (finCast (mulDim_tensor (mulTensorObj C X) U).symm (finMul k u)) =
        finMul (finMulFst (finCast (mulDim_tensor C X) k))
          (finCast (mulDim_tensor X U).symm (finMul (finMulSnd (finCast (mulDim_tensor C X) k)) u)) := by
      intro X k u; apply Fin.ext; dsimp [finCast, finMul]
      have hk := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor C X) k))
      dsimp [finCast, finMul] at hk
      have hXU : mulDim (mulTensorObj X U) = mulDim X * mulDim U := mulDim_tensor X U
      calc k.1 * mulDim U + u.1
          = ((finMulFst (finCast (mulDim_tensor C X) k)).1 * mulDim X +
              (finMulSnd (finCast (mulDim_tensor C X) k)).1) * mulDim U + u.1 :=
            congrArg (fun a => a * mulDim U + u.1) hk.symm
        _ = (finMulFst (finCast (mulDim_tensor C X) k)).1 * (mulDim X * mulDim U) +
              ((finMulSnd (finCast (mulDim_tensor C X) k)).1 * mulDim U + u.1) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        _ = (finMulFst (finCast (mulDim_tensor C X) k)).1 * mulDim (mulTensorObj X U) +
              ((finMulSnd (finCast (mulDim_tensor C X) k)).1 * mulDim U + u.1) :=
            congrArg (fun a => (finMulFst (finCast (mulDim_tensor C X) k)).1 * a +
              ((finMulSnd (finCast (mulDim_tensor C X) k)).1 * mulDim U + u.1)) hXU.symm
    constructor
    · rintro ⟨hc, u, hu⟩
      refine ⟨u, ?_⟩
      have hA := hEq A i u
      have hB := hEq B j u
      change finMulFst (finCast (mulDim_tensor C (mulTensorObj A U)) (finCast (mulDim_tensor (mulTensorObj C A) U).symm (finMul i u))) =
          finMulFst (finCast (mulDim_tensor C (mulTensorObj B U)) (finCast (mulDim_tensor (mulTensorObj C B) U).symm (finMul j u))) ∧
        f (finMulSnd (finCast (mulDim_tensor C (mulTensorObj A U)) (finCast (mulDim_tensor (mulTensorObj C A) U).symm (finMul i u))))
          (finMulSnd (finCast (mulDim_tensor C (mulTensorObj B U)) (finCast (mulDim_tensor (mulTensorObj C B) U).symm (finMul j u)))) = true
      rw [hA, hB, finMulFst_finMul, finMulSnd_finMul, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨hc, hu⟩
    · rintro ⟨u, hc, hu⟩
      have hA := hEq A i u
      have hB := hEq B j u
      change finMulFst (finCast (mulDim_tensor C (mulTensorObj A U)) (finCast (mulDim_tensor (mulTensorObj C A) U).symm (finMul i u))) =
          finMulFst (finCast (mulDim_tensor C (mulTensorObj B U)) (finCast (mulDim_tensor (mulTensorObj C B) U).symm (finMul j u))) at hc
      change f (finMulSnd (finCast (mulDim_tensor C (mulTensorObj A U)) (finCast (mulDim_tensor (mulTensorObj C A) U).symm (finMul i u))))
          (finMulSnd (finCast (mulDim_tensor C (mulTensorObj B U)) (finCast (mulDim_tensor (mulTensorObj C B) U).symm (finMul j u)))) = true at hu
      rw [hA, hB, finMulFst_finMul, finMulFst_finMul] at hc
      rw [hA, hB, finMulSnd_finMul, finMulSnd_finMul] at hu
      exact ⟨hc, u, hu⟩
  trace_yank U := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, h1, h2⟩
      simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h1 h2
      exact h1.trans h2
    · rintro rfl
      refine ⟨i, ?_⟩
      have hcf1 : finCast (mulDim_tensor U U) (finCast (mulDim_tensor U U).symm (finMul i i)) = finMul i i := rfl
      rw [hcf1, finMulFst_finMul, finMulSnd_finMul]
      exact ⟨rfl, rfl⟩

/-- `MatBoolMul` is non-thin: on `mulUnit`, `false ≠ true`. -/
theorem matBoolMul_isNonThin : IsNonThin MatBoolMul.toCat := by
  refine ⟨mulUnit, mulUnit, fun _ _ => false, fun _ _ => true, ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩)

/-- `Int(MatBoolMul)` is non-thin: on `(mulUnit, mulUnit)`, `false ≠ true`. -/
theorem intCat_matBoolMul_isNonThin : IsNonThin (IntCat MatBoolMul) := by
  refine ⟨(mulUnit, mulUnit), (mulUnit, mulUnit), fun _ _ => false, fun _ _ => true, ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩)

/-- `Int(MatBoolMul)` has all finite coproducts: initial object `(0, 1)` and binary coproduct
    `((|X⁺|·|X⁻| + |Y⁺|·|Y⁻|), 1)`. -/
theorem intCat_matBoolMul_hasFiniteCoproducts : HasFiniteCoproducts (IntCat MatBoolMul) := by
  refine ⟨⟨(mulObjOf 0, mulUnit), fun X => ?_⟩, fun X Y => ?_⟩
  · have h0 : mulDim (mulTensorObj (mulObjOf 0) X.2) = 0 := by
      rw [mulDim_tensor, mulDim_of, Nat.zero_mul]
    refine ⟨fun i _ => Fin.elim0 (finCast h0 i), fun g => ?_⟩
    funext i _; exact Fin.elim0 (finCast h0 i)
  · let dx : Nat := mulDim X.1 * mulDim X.2
    let dy : Nat := mulDim Y.1 * mulDim Y.2
    let S : (IntCat MatBoolMul).Obj := (mulObjOf (dx + dy), mulUnit)
    have hS1 : mulDim S.1 = dx + dy := mulDim_of (dx + dy)
    let ι₁ : IntHom MatBoolMul X S := fun i j =>
      let x1 := finMulFst (finCast (mulDim_tensor X.1 S.2) i)
      let j' := finCast (mulDim_tensor S.1 X.2) j
      let s := finCast hS1 (finMulFst j')
      let x2 := finMulSnd j'
      decide (s.1 = (finMul x1 x2).1)
    let ι₂ : IntHom MatBoolMul Y S := fun i j =>
      let y1 := finMulFst (finCast (mulDim_tensor Y.1 S.2) i)
      let j' := finCast (mulDim_tensor S.1 Y.2) j
      let s := finCast hS1 (finMulFst j')
      let y2 := finMulSnd j'
      decide (s.1 = dx + (finMul y1 y2).1)
    let desc : ∀ {W : (IntCat MatBoolMul).Obj},
        IntHom MatBoolMul X W → IntHom MatBoolMul Y W → IntHom MatBoolMul S W :=
      fun {W} f g i j =>
        let i' := finCast (mulDim_tensor S.1 W.2) i
        let s := finCast hS1 (finMulFst i')
        let w2 := finMulSnd i'
        let w1 := finMulFst (finCast (mulDim_tensor W.1 S.2) j)
        if hs : s.1 < dx then
          let x12 : Fin (mulDim X.1 * mulDim X.2) := ⟨s.1, hs⟩
          f (finCast (mulDim_tensor X.1 W.2).symm (finMul (finMulFst x12) w2))
            (finCast (mulDim_tensor W.1 X.2).symm (finMul w1 (finMulSnd x12)))
        else
          let y12 : Fin (mulDim Y.1 * mulDim Y.2) := ⟨s.1 - dx, by have := s.2; omega⟩
          g (finCast (mulDim_tensor Y.1 W.2).symm (finMul (finMulFst y12) w2))
            (finCast (mulDim_tensor W.1 Y.2).symm (finMul w1 (finMulSnd y12)))
    have hComp : ∀ {A B D : (IntCat MatBoolMul).Obj}
        (h : IntHom MatBoolMul B D) (k : IntHom MatBoolMul A B)
        (a1 : Fin (mulDim A.1)) (d2 : Fin (mulDim D.2))
        (d1 : Fin (mulDim D.1)) (a2 : Fin (mulDim A.2)),
        intComp MatBoolMul h k
          (finCast (mulDim_tensor A.1 D.2).symm (finMul a1 d2))
          (finCast (mulDim_tensor D.1 A.2).symm (finMul d1 a2)) = true ↔
        ∃ (b1 : Fin (mulDim B.1)) (b2 : Fin (mulDim B.2)),
          k (finCast (mulDim_tensor A.1 B.2).symm (finMul a1 b2))
            (finCast (mulDim_tensor B.1 A.2).symm (finMul b1 a2)) = true ∧
          h (finCast (mulDim_tensor B.1 D.2).symm (finMul b1 d2))
            (finCast (mulDim_tensor D.1 B.2).symm (finMul d1 b2)) = true := by
      intro A B D h k a1 d2 d1 a2
      unfold intComp
      dsimp only [MatBoolMul, castHom]
      simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hSwap : ∀ (P Q R : MulObj) (p : Fin (mulDim P)) (q : Fin (mulDim Q)) (r : Fin (mulDim R))
          (y : Fin (mulDim (mulTensorObj (mulTensorObj P R) Q))),
          (finMulFst (finCast (mulDim_tensor P (mulTensorObj Q R))
              (finCast (mulDim_tensor (mulTensorObj P Q) R).symm (finMul (finCast (mulDim_tensor P Q).symm (finMul p q)) r))) =
            finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y) ∧
           finMulFst (finCast (mulDim_tensor Q R)
              (finMulSnd (finCast (mulDim_tensor P (mulTensorObj Q R))
                (finCast (mulDim_tensor (mulTensorObj P Q) R).symm (finMul (finCast (mulDim_tensor P Q).symm (finMul p q)) r))))) =
            finMulSnd (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y))) ∧
           finMulSnd (finCast (mulDim_tensor Q R)
              (finMulSnd (finCast (mulDim_tensor P (mulTensorObj Q R))
                (finCast (mulDim_tensor (mulTensorObj P Q) R).symm (finMul (finCast (mulDim_tensor P Q).symm (finMul p q)) r))))) =
            finMulFst (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)))) ↔
          y = finCast (mulDim_tensor (mulTensorObj P R) Q).symm
            (finMul (finCast (mulDim_tensor P R).symm (finMul p r)) q) := by
        intro P Q R p q r y
        have hLHS : finCast (mulDim_tensor P (mulTensorObj Q R))
              (finCast (mulDim_tensor (mulTensorObj P Q) R).symm (finMul (finCast (mulDim_tensor P Q).symm (finMul p q)) r)) =
            finMul p (finCast (mulDim_tensor Q R).symm (finMul q r)) := by
          apply Fin.ext; dsimp [finCast, finMul]
          rw [mulDim_tensor Q R, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        rw [hLHS, finMulFst_finMul, finMulSnd_finMul]
        have hcf : finCast (mulDim_tensor Q R) (finCast (mulDim_tensor Q R).symm (finMul q r)) = finMul q r := rfl
        rw [hcf, finMulFst_finMul, finMulSnd_finMul]
        constructor
        · rintro ⟨hp, hq, hr⟩
          apply Fin.ext; dsimp [finCast, finMul]
          have hy1 := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor P (mulTensorObj R Q)) y))
          have hy2 := congrArg Fin.val (finMul_eta (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y))))
          dsimp [finCast, finMul] at hy1 hy2
          have hRQ : mulDim (mulTensorObj R Q) = mulDim R * mulDim Q := mulDim_tensor R Q
          have hpv : p.1 = (finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 := congrArg Fin.val hp
          have hqv : q.1 = (finMulSnd (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)))).1 := congrArg Fin.val hq
          have hrv : r.1 = (finMulFst (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)))).1 := congrArg Fin.val hr
          calc y.1
              = (finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 * mulDim (mulTensorObj R Q) +
                  (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 := hy1.symm
            _ = (finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 * (mulDim R * mulDim Q) +
                  (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 :=
                congrArg (fun a => (finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 * a +
                  (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1) hRQ
            _ = (finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 * (mulDim R * mulDim Q) +
                  ((finMulFst (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)))).1 * mulDim Q +
                    (finMulSnd (finCast (mulDim_tensor R Q) (finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q)) y)))).1) :=
                congrArg (fun a => (finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q)) y)).1 * (mulDim R * mulDim Q) + a) hy2.symm
            _ = p.1 * (mulDim R * mulDim Q) + (r.1 * mulDim Q + q.1) := by
                rw [← hpv, ← hrv, ← hqv]
            _ = (p.1 * mulDim R + r.1) * mulDim Q + q.1 := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        · rintro rfl
          have hRHS : finCast (mulDim_tensor P (mulTensorObj R Q))
                (finCast (mulDim_tensor (mulTensorObj P R) Q).symm (finMul (finCast (mulDim_tensor P R).symm (finMul p r)) q)) =
              finMul p (finCast (mulDim_tensor R Q).symm (finMul r q)) := by
            apply Fin.ext; dsimp [finCast, finMul]
            rw [mulDim_tensor R Q, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          have h1 : finMulFst (finCast (mulDim_tensor P (mulTensorObj R Q))
              (finCast (mulDim_tensor (mulTensorObj P R) Q).symm (finMul (finCast (mulDim_tensor P R).symm (finMul p r)) q))) = p := by
            rw [hRHS, finMulFst_finMul]
          have h2 : finMulSnd (finCast (mulDim_tensor P (mulTensorObj R Q))
              (finCast (mulDim_tensor (mulTensorObj P R) Q).symm (finMul (finCast (mulDim_tensor P R).symm (finMul p r)) q))) =
              finCast (mulDim_tensor R Q).symm (finMul r q) := by
            rw [hRHS, finMulSnd_finMul]
          refine ⟨h1.symm, ?_, ?_⟩
          · exact ((congrArg (fun z => finMulSnd (finCast (mulDim_tensor R Q) z)) h2).trans (finMulSnd_finMul r q)).symm
          · exact ((congrArg (fun z => finMulFst (finCast (mulDim_tensor R Q) z)) h2).trans (finMulFst_finMul r q)).symm
      constructor
      · rintro ⟨b2, x4, ⟨x3, ⟨x2, ⟨x1, hs1, hk, hx2⟩, hs3⟩, hh, hx4⟩, hs5⟩
        have hs1' := (hSwap A.1 D.2 B.2 a1 d2 b2 x1).mp hs1
        subst hs1'
        simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at hk hx2
        let b1 := finMulFst (finCast (mulDim_tensor B.1 A.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2) x2)))
        let a2' := finMulSnd (finCast (mulDim_tensor B.1 A.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2) x2)))
        have hx2Eq : x2 = finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2).symm
            (finMul (finCast (mulDim_tensor B.1 A.2).symm (finMul b1 a2')) d2) := by
          apply Fin.ext; dsimp [finCast, finMul]
          have h1 := congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2) x2))
          have h2 := congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor B.1 A.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2) x2))))
          dsimp [finCast, finMul] at h1 h2
          rw [← h1, ← h2]; exact congrArg (((b1.1 * mulDim A.2 + a2'.1) * mulDim D.2) + ·) (congrArg Fin.val hx2.symm)
        rw [hx2Eq] at hs3
        have hs3' := (hSwap B.1 A.2 D.2 b1 a2' d2 x3).mp hs3
        subst hs3'
        simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul] at hh hx4
        let d1' := finMulFst (finCast (mulDim_tensor D.1 B.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2) x4)))
        let b2' := finMulSnd (finCast (mulDim_tensor D.1 B.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2) x4)))
        have hx4Eq : x4 = finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2).symm
            (finMul (finCast (mulDim_tensor D.1 B.2).symm (finMul d1' b2')) a2') := by
          apply Fin.ext; dsimp [finCast, finMul]
          have h1 := congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2) x4))
          have h2 := congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor D.1 B.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2) x4))))
          dsimp [finCast, finMul] at h1 h2
          rw [← h1, ← h2]; exact congrArg (((d1'.1 * mulDim B.2 + b2'.1) * mulDim A.2) + ·) (congrArg Fin.val hx4.symm)
        rw [hx4Eq] at hs5
        have hs5 := (hSwap D.1 B.2 A.2 d1' b2' a2' _).mp hs5
        have hs5' := finMul_inj (congrArg (finCast (mulDim_tensor (mulTensorObj D.1 A.2) B.2)) hs5)
        have hda := finMul_inj (congrArg (finCast (mulDim_tensor D.1 A.2)) hs5'.1)
        rcases hda with ⟨hd1, ha2⟩
        have hb2 : b2' = b2 := hs5'.2.symm
        have hx2f : finMulFst (finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2) x2) =
            finCast (mulDim_tensor B.1 A.2).symm (finMul b1 a2') := by
          apply Fin.ext; exact (congrArg Fin.val (finMul_eta (finCast (mulDim_tensor B.1 A.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2) x2))))).symm
        have hx4f : finMulFst (finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2) x4) =
            finCast (mulDim_tensor D.1 B.2).symm (finMul d1' b2') := by
          apply Fin.ext; exact (congrArg Fin.val (finMul_eta (finCast (mulDim_tensor D.1 B.2) (finMulFst (finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2) x4))))).symm
        rw [hx2f, ← ha2] at hk
        rw [hx4f, ← hd1, hb2] at hh
        exact ⟨b1, b2, hk, hh⟩
      · rintro ⟨b1, b2, hk, hh⟩
        refine ⟨b2,
          finCast (mulDim_tensor (mulTensorObj D.1 B.2) A.2).symm (finMul (finCast (mulDim_tensor D.1 B.2).symm (finMul d1 b2)) a2),
          ⟨finCast (mulDim_tensor (mulTensorObj B.1 D.2) A.2).symm (finMul (finCast (mulDim_tensor B.1 D.2).symm (finMul b1 d2)) a2),
            ⟨finCast (mulDim_tensor (mulTensorObj B.1 A.2) D.2).symm (finMul (finCast (mulDim_tensor B.1 A.2).symm (finMul b1 a2)) d2),
              ⟨finCast (mulDim_tensor (mulTensorObj A.1 B.2) D.2).symm (finMul (finCast (mulDim_tensor A.1 B.2).symm (finMul a1 b2)) d2),
                (hSwap A.1 D.2 B.2 a1 d2 b2 _).mpr rfl, ?_⟩,
              (hSwap B.1 A.2 D.2 b1 a2 d2 _).mpr rfl⟩,
            ?_⟩,
          (hSwap D.1 B.2 A.2 d1 b2 a2 _).mpr rfl⟩
        · simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]; exact ⟨hk, trivial⟩
        · simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]; exact ⟨hh, trivial⟩
    refine ⟨{
      obj := S
      ι₁ := ι₁
      ι₂ := ι₂
      desc := desc
      desc_ι₁ := fun {W} f g => by
        funext i j
        have hi : i = finCast (mulDim_tensor X.1 W.2).symm
            (finMul (finMulFst (finCast (mulDim_tensor X.1 W.2) i)) (finMulSnd (finCast (mulDim_tensor X.1 W.2) i))) := by
          apply Fin.ext; exact (congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor X.1 W.2) i))).symm
        have hj : j = finCast (mulDim_tensor W.1 X.2).symm
            (finMul (finMulFst (finCast (mulDim_tensor W.1 X.2) j)) (finMulSnd (finCast (mulDim_tensor W.1 X.2) j))) := by
          apply Fin.ext; exact (congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor W.1 X.2) j))).symm
        rw [hi, hj]
        apply Bool.eq_iff_iff.mpr
        refine (hComp (desc f g) ι₁ _ _ _ _).trans ?_
        let x1 := finMulFst (finCast (mulDim_tensor X.1 W.2) i)
        let w2 := finMulSnd (finCast (mulDim_tensor X.1 W.2) i)
        let w1 := finMulFst (finCast (mulDim_tensor W.1 X.2) j)
        let x2 := finMulSnd (finCast (mulDim_tensor W.1 X.2) j)
        constructor
        · rintro ⟨s, s2, h1, h2⟩
          dsimp [ι₁, desc] at h1 h2
          simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h1 h2
          have hs : (finCast hS1 s).1 < dx := by rw [h1]; exact (finMul x1 x2).2
          rw [dif_pos hs] at h2
          have hpair : (⟨(finCast hS1 s).1, hs⟩ : Fin (mulDim X.1 * mulDim X.2)) = finMul x1 x2 := Fin.ext h1
          rw [hpair, finMulFst_finMul, finMulSnd_finMul] at h2
          exact h2
        · intro hf
          let s : Fin (mulDim S.1) := finCast hS1.symm ⟨(finMul x1 x2).1, Nat.lt_of_lt_of_le (finMul x1 x2).2 (Nat.le_add_right dx dy)⟩
          refine ⟨s, ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
          · dsimp [ι₁]; simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul]; rfl
          · dsimp [desc]; simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
            have hs : (finCast hS1 s).1 < dx := (finMul x1 x2).2
            rw [dif_pos hs]
            have hpair : (⟨(finCast hS1 s).1, hs⟩ : Fin (mulDim X.1 * mulDim X.2)) = finMul x1 x2 := rfl
            rw [hpair, finMulFst_finMul, finMulSnd_finMul]
            exact hf
      desc_ι₂ := fun {W} f g => by
        funext i j
        have hi : i = finCast (mulDim_tensor Y.1 W.2).symm
            (finMul (finMulFst (finCast (mulDim_tensor Y.1 W.2) i)) (finMulSnd (finCast (mulDim_tensor Y.1 W.2) i))) := by
          apply Fin.ext; exact (congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor Y.1 W.2) i))).symm
        have hj : j = finCast (mulDim_tensor W.1 Y.2).symm
            (finMul (finMulFst (finCast (mulDim_tensor W.1 Y.2) j)) (finMulSnd (finCast (mulDim_tensor W.1 Y.2) j))) := by
          apply Fin.ext; exact (congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor W.1 Y.2) j))).symm
        rw [hi, hj]
        apply Bool.eq_iff_iff.mpr
        refine (hComp (desc f g) ι₂ _ _ _ _).trans ?_
        let y1 := finMulFst (finCast (mulDim_tensor Y.1 W.2) i)
        let w2 := finMulSnd (finCast (mulDim_tensor Y.1 W.2) i)
        let w1 := finMulFst (finCast (mulDim_tensor W.1 Y.2) j)
        let y2 := finMulSnd (finCast (mulDim_tensor W.1 Y.2) j)
        constructor
        · rintro ⟨s, s2, h1, h2⟩
          dsimp [ι₂, desc] at h1 h2
          simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul] at h1 h2
          have hs : ¬ ((finCast hS1 s).1 < dx) := by rw [h1]; omega
          rw [dif_neg hs] at h2
          have hpair : (⟨(finCast hS1 s).1 - dx, by have := (finCast hS1 s).2; omega⟩ : Fin (mulDim Y.1 * mulDim Y.2)) = finMul y1 y2 := by
            apply Fin.ext; dsimp; rw [h1, Nat.add_sub_cancel_left]
          rw [hpair, finMulFst_finMul, finMulSnd_finMul] at h2
          exact h2
        · intro hg
          let s : Fin (mulDim S.1) := finCast hS1.symm ⟨dx + (finMul y1 y2).1, Nat.add_lt_add_left (finMul y1 y2).2 dx⟩
          refine ⟨s, ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
          · dsimp [ι₂]; simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul]; rfl
          · dsimp [desc]; simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
            have hs : ¬ ((finCast hS1 s).1 < dx) := by dsimp [s, finCast]; omega
            rw [dif_neg hs]
            have hpair : (⟨(finCast hS1 s).1 - dx, by have := (finCast hS1 s).2; omega⟩ : Fin (mulDim Y.1 * mulDim Y.2)) = finMul y1 y2 := by
              apply Fin.ext; dsimp [s, finCast]; exact Nat.add_sub_cancel_left dx _
            rw [hpair, finMulFst_finMul, finMulSnd_finMul]
            exact hg
      uniq := fun {W} f g h h1 h2 => by
        funext i j
        have hi : i = finCast (mulDim_tensor S.1 W.2).symm
            (finMul (finMulFst (finCast (mulDim_tensor S.1 W.2) i)) (finMulSnd (finCast (mulDim_tensor S.1 W.2) i))) := by
          apply Fin.ext; exact (congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor S.1 W.2) i))).symm
        have hj : j = finCast (mulDim_tensor W.1 S.2).symm
            (finMul (finMulFst (finCast (mulDim_tensor W.1 S.2) j)) (finMulSnd (finCast (mulDim_tensor W.1 S.2) j))) := by
          apply Fin.ext; exact (congrArg (fun x : Fin _ => x.1) (finMul_eta (finCast (mulDim_tensor W.1 S.2) j))).symm
        rw [hi, hj]
        let s := finMulFst (finCast (mulDim_tensor S.1 W.2) i)
        let w2 := finMulSnd (finCast (mulDim_tensor S.1 W.2) i)
        let w1 := finMulFst (finCast (mulDim_tensor W.1 S.2) j)
        let s2 := finMulSnd (finCast (mulDim_tensor W.1 S.2) j)
        have hs20 : s2 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s2.2)
        change h (finCast (mulDim_tensor S.1 W.2).symm (finMul s w2)) (finCast (mulDim_tensor W.1 S.2).symm (finMul w1 s2)) =
          desc f g (finCast (mulDim_tensor S.1 W.2).symm (finMul s w2)) (finCast (mulDim_tensor W.1 S.2).symm (finMul w1 s2))
        rw [hs20]
        apply Bool.eq_iff_iff.mpr
        dsimp [desc]
        simp only [finCast_symm, finMulFst_finMul, finMulSnd_finMul]
        by_cases hs : (finCast hS1 s).1 < dx
        · rw [dif_pos hs]
          let x12 : Fin (mulDim X.1 * mulDim X.2) := ⟨(finCast hS1 s).1, hs⟩
          rw [← h1]
          refine Iff.trans ?_ (hComp h ι₁ (finMulFst x12) w2 w1 (finMulSnd x12)).symm
          constructor
          · intro hh
            refine ⟨s, ⟨0, Nat.zero_lt_one⟩, ?_, hh⟩
            dsimp [ι₁]; simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul, finMul_eta]; rfl
          · rintro ⟨s', s2', hi1, hh⟩
            have hs2'0 : s2' = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s2'.2)
            subst hs2'0
            dsimp [ι₁] at hi1; simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul, finMul_eta] at hi1
            have hss' : s' = s := Fin.ext hi1
            rwa [hss'] at hh
        · rw [dif_neg hs]
          let y12 : Fin (mulDim Y.1 * mulDim Y.2) := ⟨(finCast hS1 s).1 - dx, by have := (finCast hS1 s).2; omega⟩
          rw [← h2]
          refine Iff.trans ?_ (hComp h ι₂ (finMulFst y12) w2 w1 (finMulSnd y12)).symm
          constructor
          · intro hh
            refine ⟨s, ⟨0, Nat.zero_lt_one⟩, ?_, hh⟩
            dsimp [ι₂]; simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul, finMul_eta]
            dsimp [y12]; omega
          · rintro ⟨s', s2', hi2, hh⟩
            have hs2'0 : s2' = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s2'.2)
            subst hs2'0
            dsimp [ι₂] at hi2; simp only [decide_eq_true_eq, finCast_symm, finMulFst_finMul, finMulSnd_finMul, finMul_eta] at hi2
            have hss' : s' = s := by apply Fin.ext; dsimp [y12, finCast] at hi2 hs ⊢; omega
            rwa [hss'] at hh
    }⟩

theorem intCat_matBoolMul_hasFiniteBiproducts : HasFiniteBiproducts (IntCat MatBoolMul) :=
  intCat_hasFiniteCoproducts_imp_hasFiniteBiproducts MatBoolMul intCat_matBoolMul_hasFiniteCoproducts

end PositiveWitness

/-! ## Section 5: Negative Witness — `MatBoolAdd` (Direct-Sum Boolean Matrices with Kleene-Star Trace) -/

section NegativeWitness

/-- Cayley representation of additive natural numbers so that strict monoidal laws are `rfl`. -/
abbrev AddObj := { f : Nat → Nat // ∀ x, f x = f 0 + x }

abbrev addDim (A : AddObj) : Nat := A.1 0

def addObjOf (n : Nat) : AddObj :=
  ⟨fun x => n + x, fun _ => (Nat.add_zero n).symm ▸ rfl⟩

theorem addDim_of (n : Nat) : addDim (addObjOf n) = n := Nat.add_zero n

abbrev addUnit : AddObj := ⟨id, fun x => (Nat.zero_add x).symm⟩

theorem addDim_unit : addDim addUnit = 0 := rfl

def addTensorObj (A B : AddObj) : AddObj :=
  ⟨fun x => A.1 (B.1 x), fun x => by
    dsimp only
    have hA1 := A.2 (B.1 x)
    have hB1 := B.2 x
    have hA0 := A.2 (B.1 0)
    have hB0 := B.2 0
    omega⟩

theorem addDim_tensor (A B : AddObj) : addDim (addTensorObj A B) = addDim A + addDim B := by
  dsimp [addDim, addTensorObj]
  exact A.2 (B.1 0)

def finInl {m n : Nat} (i : Fin m) : Fin (m + n) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩

def finInr {m n : Nat} (j : Fin n) : Fin (m + n) :=
  ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩

theorem finInl_inj {m n : Nat} {i₁ i₂ : Fin m} (h : finInl (n := n) i₁ = finInl i₂) : i₁ = i₂ :=
  Fin.ext (congrArg (fun x : Fin (m + n) => x.1) h)

theorem finInr_inj {m n : Nat} {j₁ j₂ : Fin n} (h : finInr (m := m) j₁ = finInr j₂) : j₁ = j₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [finInr] at hv
  omega

theorem finInl_ne_finInr {m n : Nat} (i : Fin m) (j : Fin n) : finInl i ≠ finInr j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finInl, finInr] at hv
  have := i.2
  omega

theorem finSum_dichotomy {m n : Nat} (k : Fin (m + n)) :
    (∃ i : Fin m, k = finInl i) ∨ (∃ j : Fin n, k = finInr j) := by
  by_cases h : k.1 < m
  · exact Or.inl ⟨⟨k.1, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨k.1 - m, by have := k.2; omega⟩, Fin.ext ?_⟩
    dsimp [finInr]; omega

theorem anyFin_add {m n : Nat} (P : Fin (m + n) → Bool) :
    anyFin (m + n) P = true ↔
      (∃ i : Fin m, P (finInl i) = true) ∨ (∃ j : Fin n, P (finInr j) = true) := by
  rw [anyFin_eq_true]
  constructor
  · rintro ⟨k, hk⟩
    rcases finSum_dichotomy k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, hk⟩
    · exact Or.inr ⟨j, hk⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨finInl i, hi⟩
    · exact ⟨finInr j, hj⟩

def addInl {A B : AddObj} (a : Fin (addDim A)) : Fin (addDim (addTensorObj A B)) :=
  finCast (addDim_tensor A B).symm (finInl a)

def addInr {A B : AddObj} (b : Fin (addDim B)) : Fin (addDim (addTensorObj A B)) :=
  finCast (addDim_tensor A B).symm (finInr b)

theorem addInl_inj {A B : AddObj} {a₁ a₂ : Fin (addDim A)}
    (h : addInl (B := B) a₁ = addInl a₂) : a₁ = a₂ :=
  Fin.ext (congrArg (fun x : Fin (addDim (addTensorObj A B)) => x.1) h)

theorem addInr_inj {A B : AddObj} {b₁ b₂ : Fin (addDim B)}
    (h : addInr (A := A) b₁ = addInr b₂) : b₁ = b₂ := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [addInr, finCast, finInr] at hv
  omega

theorem addInl_ne_addInr {A B : AddObj} (a : Fin (addDim A)) (b : Fin (addDim B)) :
    addInl a ≠ addInr b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [addInl, addInr, finCast, finInl, finInr] at hv
  have := a.2
  omega

theorem addSum_dichotomy {A B : AddObj} (k : Fin (addDim (addTensorObj A B))) :
    (∃ a : Fin (addDim A), k = addInl a) ∨ (∃ b : Fin (addDim B), k = addInr b) := by
  rcases finSum_dichotomy (finCast (addDim_tensor A B) k) with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨a, Fin.ext (congrArg (fun x : Fin (addDim A + addDim B) => x.1) ha)⟩
  · exact Or.inr ⟨b, Fin.ext (congrArg (fun x : Fin (addDim A + addDim B) => x.1) hb)⟩

theorem anyFin_addObj {A B : AddObj} (P : Fin (addDim (addTensorObj A B)) → Bool) :
    anyFin (addDim (addTensorObj A B)) P = true ↔
      (∃ a : Fin (addDim A), P (addInl a) = true) ∨ (∃ b : Fin (addDim B), P (addInr b) = true) := by
  rw [anyFin_eq_true]
  constructor
  · rintro ⟨k, hk⟩
    rcases addSum_dichotomy k with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, hk⟩
    · exact Or.inr ⟨b, hk⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨addInl a, ha⟩
    · exact ⟨addInr b, hb⟩

/-- Block-diagonal direct sum of Boolean matrices. -/
def addTensorHom {A B C D : AddObj}
    (f : Fin (addDim A) → Fin (addDim B) → Bool)
    (g : Fin (addDim C) → Fin (addDim D) → Bool) :
    Fin (addDim (addTensorObj A C)) → Fin (addDim (addTensorObj B D)) → Bool :=
  fun i j =>
    if hi : i.1 < addDim A then
      if hj : j.1 < addDim B then
        f ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else
        false
    else
      if hj : j.1 < addDim B then
        false
      else
        g ⟨i.1 - addDim A, by have hlt : i.1 < addDim A + addDim C := (addDim_tensor A C) ▸ i.2; omega⟩
          ⟨j.1 - addDim B, by have hlt : j.1 < addDim B + addDim D := (addDim_tensor B D) ▸ j.2; omega⟩

theorem addTensorHom_inl_inl {A B C D : AddObj}
    (f : Fin (addDim A) → Fin (addDim B) → Bool)
    (g : Fin (addDim C) → Fin (addDim D) → Bool)
    (a : Fin (addDim A)) (b : Fin (addDim B)) :
    addTensorHom f g (addInl a) (addInl b) = f a b := by
  dsimp only [addTensorHom]
  split
  · split
    · rfl
    · exact absurd b.2 ‹_›
  · exact absurd a.2 ‹_›

theorem addTensorHom_inl_inr {A B C D : AddObj}
    (f : Fin (addDim A) → Fin (addDim B) → Bool)
    (g : Fin (addDim C) → Fin (addDim D) → Bool)
    (a : Fin (addDim A)) (d : Fin (addDim D)) :
    addTensorHom f g (addInl a) (addInr d) = false := by
  dsimp only [addTensorHom]
  split
  · split
    · rename_i _ h; change addDim B + d.1 < addDim B at h; omega
    · rfl
  · exact absurd a.2 ‹_›

theorem addTensorHom_inr_inl {A B C D : AddObj}
    (f : Fin (addDim A) → Fin (addDim B) → Bool)
    (g : Fin (addDim C) → Fin (addDim D) → Bool)
    (c : Fin (addDim C)) (b : Fin (addDim B)) :
    addTensorHom f g (addInr c) (addInl b) = false := by
  dsimp only [addTensorHom]
  split
  · rename_i h; change addDim A + c.1 < addDim A at h; omega
  · split
    · rfl
    · exact absurd b.2 ‹_›

theorem addTensorHom_inr_inr {A B C D : AddObj}
    (f : Fin (addDim A) → Fin (addDim B) → Bool)
    (g : Fin (addDim C) → Fin (addDim D) → Bool)
    (c : Fin (addDim C)) (d : Fin (addDim D)) :
    addTensorHom f g (addInr c) (addInr d) = g c d := by
  dsimp only [addTensorHom]
  split
  · rename_i h; change addDim A + c.1 < addDim A at h; omega
  · split
    · rename_i _ h; change addDim B + d.1 < addDim B at h; omega
    · congr 1 <;> apply Fin.ext <;> exact Nat.add_sub_cancel_left _ _

/-- Swap symmetry on `A ⊕ B → B ⊕ A`. -/
def addSymm (A B : AddObj) :
    Fin (addDim (addTensorObj A B)) → Fin (addDim (addTensorObj B A)) → Bool :=
  fun i j =>
    if i.1 < addDim A then
      if j.1 < addDim B then
        false
      else
        decide (i.1 = j.1 - addDim B)
    else
      if j.1 < addDim B then
        decide (i.1 - addDim A = j.1)
      else
        false

theorem addSymm_inl_inl {A B : AddObj} (a : Fin (addDim A)) (b : Fin (addDim B)) :
    addSymm A B (addInl a) (addInl b) = false := by
  dsimp [addSymm, addInl, finCast, finInl]
  rw [if_pos a.2, if_pos b.2]

theorem addSymm_inl_inr {A B : AddObj} (a : Fin (addDim A)) (a' : Fin (addDim A)) :
    addSymm A B (addInl a) (addInr a') = decide (a = a') := by
  dsimp [addSymm, addInl, addInr, finCast, finInl, finInr]
  rw [if_pos a.2, if_neg (by omega), Nat.add_sub_cancel_left]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => Fin.ext h, congrArg Fin.val⟩

theorem addSymm_inr_inl {A B : AddObj} (b : Fin (addDim B)) (b' : Fin (addDim B)) :
    addSymm A B (addInr b) (addInl b') = decide (b = b') := by
  dsimp [addSymm, addInl, addInr, finCast, finInl, finInr]
  rw [if_neg (by omega), if_pos b'.2, Nat.add_sub_cancel_left]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => Fin.ext h, congrArg Fin.val⟩

theorem addSymm_inr_inr {A B : AddObj} (b : Fin (addDim B)) (a : Fin (addDim A)) :
    addSymm A B (addInr b) (addInr a) = false := by
  dsimp [addSymm, addInr, finCast, finInr]
  rw [if_neg (by omega), if_neg (by omega)]

/-! ### Constructive Kleene-Star Reachability and `Fin` Pigeonhole -/

def reach {u : Nat} (R : Fin u → Fin u → Bool) : Nat → Fin u → Fin u → Bool
  | 0, x, y => decide (x = y)
  | k + 1, x, y => reach R k x y || anyFin u (fun z => reach R k x z && R z y)

inductive ReachProp {u : Nat} (R : Fin u → Fin u → Bool) : Fin u → Fin u → Prop
  | refl (x : Fin u) : ReachProp R x x
  | step {x y z : Fin u} : ReachProp R x y → R y z = true → ReachProp R x z

theorem ReachProp.trans {u : Nat} {R : Fin u → Fin u → Bool} {x y z : Fin u}
    (h1 : ReachProp R x y) (h2 : ReachProp R y z) : ReachProp R x z := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact ReachProp.step ih hstep

theorem reach_imp_ReachProp {u : Nat} {R : Fin u → Fin u → Bool} :
    ∀ (k : Nat) (x y : Fin u), reach R k x y = true → ReachProp R x y
  | 0, x, y, h => by
    dsimp [reach] at h
    rw [decide_eq_true_eq] at h
    subst h
    exact ReachProp.refl x
  | k + 1, x, y, h => by
    dsimp [reach] at h
    rw [Bool.or_eq_true, anyFin_eq_true] at h
    rcases h with h | ⟨z, hz⟩
    · exact reach_imp_ReachProp k x y h
    · rw [Bool.and_eq_true] at hz
      exact ReachProp.step (reach_imp_ReachProp k x z hz.1) hz.2

theorem reach_mono {u : Nat} {R : Fin u → Fin u → Bool} {k k' : Nat} (hle : k ≤ k')
    {x y : Fin u} (h : reach R k x y = true) : reach R k' x y = true := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    dsimp [reach]
    rw [Bool.or_eq_true]
    exact Or.inl ih

def splitFirst {α : Type} [DecidableEq α] (a : α) : List α → Option (List α × List α)
  | [] => none
  | x :: xs =>
    if x = a then some ([], xs)
    else match splitFirst a xs with
      | none => none
      | some (pre, post) => some (x :: pre, post)

theorem splitFirst_none {α : Type} [DecidableEq α] (a : α) :
    ∀ (L : List α), splitFirst a L = none → ∀ x ∈ L, x ≠ a
  | [], _, _, hmem => by cases hmem
  | y :: ys, h, x, hmem => by
    dsimp [splitFirst] at h
    by_cases hya : y = a
    · rw [if_pos hya] at h; cases h
    · rw [if_neg hya] at h
      cases hsp : splitFirst a ys with
      | none =>
        cases hmem with
        | head => exact hya
        | tail _ hmem' => exact splitFirst_none a ys hsp x hmem'
      | some p => rw [hsp] at h; cases h

theorem splitFirst_some {α : Type} [DecidableEq α] (a : α) :
    ∀ (L pre post : List α), splitFirst a L = some (pre, post) →
      L = pre ++ a :: post ∧ ∀ x ∈ pre, x ≠ a
  | [], _, _, h => by cases h
  | y :: ys, pre, post, h => by
    dsimp [splitFirst] at h
    by_cases hya : y = a
    · rw [if_pos hya] at h
      injection h with hp
      injection hp with hpre hpost
      subst hpre; subst hpost; subst hya
      exact ⟨rfl, fun _ hm => by cases hm⟩
    · rw [if_neg hya] at h
      cases hsp : splitFirst a ys with
      | none => rw [hsp] at h; cases h
      | some p =>
        rw [hsp] at h
        injection h with hp
        rcases p with ⟨pre', post'⟩
        injection hp with hpre hpost
        subst hpre; subst hpost
        rcases splitFirst_some a ys pre' post' hsp with ⟨hL, hnot⟩
        refine ⟨by rw [hL]; rfl, fun x hm => ?_⟩
        cases hm with
        | head => exact hya
        | tail _ hm' => exact hnot x hm'

theorem insert_preserves_dup {α : Type} {a x : α}
    {pre post l1 l2 l3 : List α}
    (h : pre ++ post = l1 ++ x :: l2 ++ x :: l3) :
    ∃ r1 r2 r3 : List α, pre ++ a :: post = r1 ++ x :: r2 ++ x :: r3 := by
  by_cases h1 : pre.length ≤ l1.length
  · have hpre : pre = l1.take pre.length := by
      have := congrArg (List.take pre.length) h
      rw [List.take_left, List.append_assoc, List.take_append_of_le_length h1] at this
      exact this
    have hpost : post = l1.drop pre.length ++ x :: l2 ++ x :: l3 := by
      have := congrArg (List.drop pre.length) h
      rw [List.drop_left] at this
      rw [List.append_assoc, List.drop_append_of_le_length h1, ← List.append_assoc] at this
      exact this
    refine ⟨pre ++ a :: l1.drop pre.length, l2, l3, ?_⟩
    rw [hpost]; simp only [List.append_assoc, List.cons_append]
  · by_cases h2 : pre.length ≤ (l1 ++ x :: l2).length
    · let k := pre.length - l1.length - 1
      have hpre : pre = l1 ++ x :: l2.take k := by
        have := congrArg (List.take pre.length) h
        rw [List.take_left] at this
        rw [this, List.append_assoc, List.take_append]
        have hlt1 : l1.length ≤ pre.length := by omega
        rw [List.take_of_length_le hlt1]
        have hsub : pre.length - l1.length = k + 1 := by omega
        rw [hsub]; dsimp [List.take]
        have hk : k ≤ l2.length := by
          simp only [List.length_append, List.length_cons] at h2; omega
        rw [List.take_append_of_le_length hk]
      have hpost : post = l2.drop k ++ x :: l3 := by
        have := congrArg (List.drop pre.length) h
        rw [List.drop_left] at this
        rw [this, List.append_assoc, List.drop_append]
        have hlt1 : l1.length ≤ pre.length := by omega
        rw [List.drop_of_length_le hlt1, List.nil_append]
        have hsub : pre.length - l1.length = k + 1 := by omega
        rw [hsub]; dsimp [List.drop]
        have hk : k ≤ l2.length := by
          simp only [List.length_append, List.length_cons] at h2; omega
        rw [List.drop_append_of_le_length hk]
      refine ⟨l1, l2.take k ++ a :: l2.drop k, l3, ?_⟩
      rw [hpre, hpost]; simp only [List.append_assoc, List.cons_append]
    · have hlen2 : (l1 ++ x :: l2 ++ [x]).length ≤ pre.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢; omega
      let m := pre.length - (l1 ++ x :: l2 ++ [x]).length
      have hpre : pre = l1 ++ x :: l2 ++ x :: l3.take m := by
        have h' : pre ++ post = (l1 ++ x :: l2 ++ [x]) ++ l3 := by
          rw [h]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        have := congrArg (List.take pre.length) h'
        rw [List.take_left, List.take_append, List.take_of_length_le hlen2] at this
        have hsimp : (l1 ++ x :: l2 ++ [x]) ++ l3.take m = l1 ++ x :: l2 ++ x :: l3.take m := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact this.trans hsimp
      refine ⟨l1, l2, l3.take m ++ a :: post, ?_⟩
      rw [hpre]; simp only [List.append_assoc, List.cons_append]

def shrinkFinList {u : Nat} : ∀ (L : List (Fin (u + 1))),
    (∀ x ∈ L, x ≠ ⟨u, Nat.lt_succ_self u⟩) → List (Fin u)
  | [], _ => []
  | x :: xs, h =>
    ⟨x.1, by
      have hx := h x (List.Mem.head xs)
      have hlt := x.2
      have hne : x.1 ≠ u := fun heq => hx (Fin.ext heq)
      omega⟩ :: shrinkFinList xs (fun y hy => h y (List.Mem.tail x hy))

theorem shrinkFinList_length {u : Nat} : ∀ (L : List (Fin (u + 1))) (h : ∀ x ∈ L, x ≠ ⟨u, Nat.lt_succ_self u⟩),
    (shrinkFinList L h).length = L.length
  | [], _ => rfl
  | _ :: xs, _ => congrArg Nat.succ (shrinkFinList_length xs _)

theorem shrinkFinList_map_castSucc {u : Nat} :
    ∀ (L : List (Fin (u + 1))) (h : ∀ x ∈ L, x ≠ ⟨u, Nat.lt_succ_self u⟩),
      (shrinkFinList L h).map (fun y : Fin u => (⟨y.1, Nat.lt_succ_of_lt y.2⟩ : Fin (u + 1))) = L
  | [], _ => rfl
  | x :: xs, _ => by
    dsimp [shrinkFinList, List.map]
    exact congrArg (x :: ·) (shrinkFinList_map_castSucc xs _)

theorem fin_list_dup : ∀ (u : Nat) (L : List (Fin u)), L.length > u →
    ∃ (l1 l2 l3 : List (Fin u)) (x : Fin u), L = l1 ++ x :: l2 ++ x :: l3
  | 0, [], h => by cases h
  | 0, x :: _, _ => Fin.elim0 x
  | u + 1, L, hlen => by
    let top : Fin (u + 1) := ⟨u, Nat.lt_succ_self u⟩
    cases hsp1 : splitFirst top L with
    | none =>
      have hnot := splitFirst_none top L hsp1
      let L' := shrinkFinList L hnot
      have hlen' : L'.length > u := by rw [shrinkFinList_length]; omega
      rcases fin_list_dup u L' hlen' with ⟨l1', l2', l3', x', hL'⟩
      let lift : Fin u → Fin (u + 1) := fun y => ⟨y.1, Nat.lt_succ_of_lt y.2⟩
      refine ⟨l1'.map lift, l2'.map lift, l3'.map lift, lift x', ?_⟩
      have hmap := congrArg (List.map lift) hL'
      rw [shrinkFinList_map_castSucc] at hmap
      simpa only [List.map_append, List.map_cons] using hmap
    | some p =>
      rcases p with ⟨pre, post⟩
      rcases splitFirst_some top L pre post hsp1 with ⟨hL, hnotPre⟩
      cases hsp2 : splitFirst top post with
      | some q =>
        rcases q with ⟨mid, tail⟩
        rcases splitFirst_some top post mid tail hsp2 with ⟨hpost, _⟩
        refine ⟨pre, mid, tail, top, ?_⟩
        rw [hL, hpost, List.append_assoc, List.cons_append]
      | none =>
        have hnotPost := splitFirst_none top post hsp2
        have hnotBoth : ∀ y ∈ pre ++ post, y ≠ top := by
          intro y hy
          rw [List.mem_append] at hy
          rcases hy with hy | hy
          · exact hnotPre y hy
          · exact hnotPost y hy
        let M' := shrinkFinList (pre ++ post) hnotBoth
        have hlenM : M'.length > u := by
          rw [shrinkFinList_length, List.length_append]
          rw [hL, List.length_append, List.length_cons] at hlen
          omega
        rcases fin_list_dup u M' hlenM with ⟨l1', l2', l3', x', hM'⟩
        let lift : Fin u → Fin (u + 1) := fun y => ⟨y.1, Nat.lt_succ_of_lt y.2⟩
        have hmap := congrArg (List.map lift) hM'
        rw [shrinkFinList_map_castSucc] at hmap
        simp only [List.map_append, List.map_cons] at hmap
        rcases insert_preserves_dup (a := top) hmap with ⟨r1, r2, r3, hr⟩
        exact ⟨r1, r2, r3, lift x', hL.trans hr⟩

inductive ValidPath {u : Nat} (R : Fin u → Fin u → Bool) : Fin u → Fin u → List (Fin u) → Prop
  | single (x : Fin u) : ValidPath R x x [x]
  | cons {x y z : Fin u} {l : List (Fin u)} :
      R x y = true → ValidPath R y z (y :: l) → ValidPath R x z (x :: y :: l)

theorem validPath_head {u : Nat} {R : Fin u → Fin u → Bool} {x y : Fin u} {l : List (Fin u)}
    (h : ValidPath R x y l) : ∃ t, l = x :: t := by
  cases h with
  | single => exact ⟨[], rfl⟩
  | cons _ _ => exact ⟨_, rfl⟩

theorem validPath_append {u : Nat} {R : Fin u → Fin u → Bool} {x y z : Fin u}
    {l1 l2 : List (Fin u)} (h1 : ValidPath R x y (l1 ++ [y])) (h2 : ValidPath R y z (y :: l2)) :
    ValidPath R x z (l1 ++ y :: l2) := by
  induction l1 generalizing x with
  | nil =>
    cases h1 with
    | single => exact h2
  | cons a as ih =>
    cases as with
    | nil =>
      dsimp at h1 ⊢
      cases h1 with
      | cons had hrest =>
        cases hrest with
        | single => exact ValidPath.cons had h2
    | cons b bs =>
      dsimp at h1 ⊢
      cases h1 with
      | cons had hrest =>
        exact ValidPath.cons had (ih hrest)

theorem validPath_split {u : Nat} {R : Fin u → Fin u → Bool} {x z : Fin u}
    {l1 l2 : List (Fin u)} {m : Fin u}
    (h : ValidPath R x z (l1 ++ m :: l2)) :
    ValidPath R x m (l1 ++ [m]) ∧ ValidPath R m z (m :: l2) := by
  induction l1 generalizing x with
  | nil =>
    dsimp at h
    rcases validPath_head h with ⟨t, ht⟩
    injection ht with hxm _
    subst hxm
    exact ⟨ValidPath.single m, h⟩
  | cons a as ih =>
    cases as with
    | nil =>
      dsimp at h ⊢
      cases h with
      | cons hab hrest =>
        exact ⟨ValidPath.cons hab (ValidPath.single m), hrest⟩
    | cons b bs =>
      dsimp at h ⊢
      cases h with
      | cons hab hrest =>
        rcases ih hrest with ⟨hL, hR⟩
        exact ⟨ValidPath.cons hab hL, hR⟩

theorem reachProp_imp_validPath {u : Nat} {R : Fin u → Fin u → Bool} {x y : Fin u}
    (h : ReachProp R x y) : ∃ L, ValidPath R x y L := by
  induction h with
  | refl => exact ⟨[x], ValidPath.single x⟩
  | @step y z _ hyz ih =>
    rcases ih with ⟨L, hL⟩
    have hL_snoc : ∀ {a b : Fin u} {M : List (Fin u)},
        ValidPath R a b M → R b z = true → ∃ M', ValidPath R a z M' := by
      intro a b M hM hbz
      induction hM with
      | single a => exact ⟨[a, z], ValidPath.cons hbz (ValidPath.single z)⟩
      | cons hab _ ihM =>
        rcases ihM hbz with ⟨M', hM'⟩
        rcases validPath_head hM' with ⟨t, ht⟩
        subst ht
        exact ⟨_, ValidPath.cons hab hM'⟩
    exact hL_snoc hL hyz

theorem validPath_imp_reach {u : Nat} {R : Fin u → Fin u → Bool} {x y : Fin u} {L : List (Fin u)}
    (h : ValidPath R x y L) : reach R (L.length - 1) x y = true := by
  induction h with
  | single x => exact decide_eq_true rfl
  | @cons x y z l hxy hrest ih =>
    have hlen : (x :: y :: l).length - 1 = (y :: l).length := rfl
    rw [hlen]
    have hstepLeft : ∀ (k : Nat) (a b c : Fin u),
        R a b = true → reach R k b c = true → reach R (k + 1) a c = true := by
      intro k
      induction k with
      | zero =>
        intro a b c hab hbc
        dsimp [reach] at hbc ⊢
        rw [decide_eq_true_eq] at hbc; subst hbc
        rw [Bool.or_eq_true, anyFin_eq_true]
        refine Or.inr ⟨a, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, hab⟩
      | succ k ihk =>
        intro a b c hab hbc
        dsimp [reach] at hbc
        rw [Bool.or_eq_true, anyFin_eq_true] at hbc
        rcases hbc with hbc | ⟨w, hw⟩
        · exact reach_mono (Nat.le_succ _) (ihk a b c hab hbc)
        · rw [Bool.and_eq_true] at hw
          dsimp [reach]
          rw [Bool.or_eq_true, anyFin_eq_true]
          refine Or.inr ⟨w, ?_⟩
          rw [Bool.and_eq_true]
          exact ⟨ihk a b w hab hw.1, hw.2⟩
    have hsub : (y :: l).length = ((y :: l).length - 1) + 1 := by simp only [List.length_cons, Nat.add_sub_cancel]
    rw [hsub]
    exact hstepLeft _ x y z hxy ih

theorem validPath_shorten {u : Nat} {R : Fin u → Fin u → Bool} :
    ∀ (n : Nat) (x y : Fin u) (L : List (Fin u)), L.length ≤ n → ValidPath R x y L →
      ∃ L', ValidPath R x y L' ∧ L'.length ≤ u + 1
  | 0, _, _, [], _, h => by cases h
  | 0, _, _, _ :: _, hlen, _ => by dsimp at hlen; omega
  | n + 1, x, y, L, hlen, hP => by
    by_cases hle : L.length ≤ u + 1
    · exact ⟨L, hP, hle⟩
    · have hgt : L.length > u := by omega
      rcases fin_list_dup u L hgt with ⟨l1, l2, l3, m, hL⟩
      subst hL
      rcases validPath_split hP with ⟨h12, h3⟩
      have h12' : ValidPath R x m (l1 ++ m :: (l2 ++ [m])) := by
        simpa only [List.append_assoc, List.cons_append] using h12
      rcases validPath_split h12' with ⟨h1, _⟩
      have hshort : ValidPath R x y (l1 ++ m :: l3) := validPath_append h1 h3
      have hlen' : (l1 ++ m :: l3).length ≤ n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      exact validPath_shorten n x y (l1 ++ m :: l3) hlen' hshort

theorem reach_iff_ReachProp {u : Nat} {R : Fin u → Fin u → Bool} (x y : Fin u) :
    reach R u x y = true ↔ ReachProp R x y := by
  constructor
  · exact reach_imp_ReachProp u x y
  · intro h
    rcases reachProp_imp_validPath h with ⟨L, hL⟩
    rcases validPath_shorten L.length x y L (Nat.le_refl _) hL with ⟨L', hL', hlen'⟩
    have hr := validPath_imp_reach hL'
    exact reach_mono (by omega) hr

/-- Kleene-star trace operator on `MatBoolAdd`. -/
def matAddTrace {A B U : AddObj}
    (f : Fin (addDim (addTensorObj A U)) → Fin (addDim (addTensorObj B U)) → Bool) :
    Fin (addDim A) → Fin (addDim B) → Bool :=
  let fUU : Fin (addDim U) → Fin (addDim U) → Bool :=
    fun u1 u2 => f (addInr u1) (addInr u2)
  fun a b =>
    f (addInl a) (addInl b) ||
      anyFin (addDim U) (fun u1 =>
        anyFin (addDim U) (fun u2 =>
          f (addInl a) (addInr u1) && reach fUU (addDim U) u1 u2 && f (addInr u2) (addInl b)))

theorem matAddTrace_eq_true {A B U : AddObj}
    (f : Fin (addDim (addTensorObj A U)) → Fin (addDim (addTensorObj B U)) → Bool)
    (a : Fin (addDim A)) (b : Fin (addDim B)) :
    matAddTrace f a b = true ↔
      f (addInl a) (addInl b) = true ∨
      ∃ u1 u2 : Fin (addDim U),
        f (addInl a) (addInr u1) = true ∧
        ReachProp (fun x y => f (addInr x) (addInr y)) u1 u2 ∧
        f (addInr u2) (addInl b) = true := by
  dsimp [matAddTrace]
  simp only [Bool.or_eq_true, anyFin_eq_true, Bool.and_eq_true, reach_iff_ReachProp]
  constructor
  · rintro (h | ⟨u1, u2, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u1, u2, h1, h2, h3⟩
  · rintro (h | ⟨u1, u2, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u1, u2, ⟨h1, h2⟩, h3⟩

/-- `MatBoolAdd`: Boolean matrices under direct sum `⊕` and Kleene-star trace. -/
abbrev MatBoolAdd : StrictTracedSMC where
  Obj := AddObj
  Hom A B := Fin (addDim A) → Fin (addDim B) → Bool
  id A := fun i j => decide (i = j)
  comp g f := fun i k => anyFin (addDim _) (fun j => f i j && g j k)
  assoc h g f := by
    funext i l
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨j, hij, k, hjk, hkl⟩; exact ⟨k, ⟨j, hij, hjk⟩, hkl⟩
    · rintro ⟨k, ⟨j, hij, hjk⟩, hkl⟩; exact ⟨j, hij, k, hjk, hkl⟩
  id_comp f := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨k, h1, h2⟩ => h2 ▸ h1, fun h => ⟨j, h, rfl⟩⟩
  comp_id f := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨k, h1, h2⟩ => h1 ▸ h2, fun h => ⟨i, rfl, h⟩⟩
  unit := addUnit
  tensorObj := addTensorObj
  tensor_assoc _ _ _ := rfl
  unit_tensor _ := rfl
  tensor_unit _ := rfl
  tensorHom f g := addTensorHom f g
  tensor_id A B := by
    funext i j
    rcases addSum_dichotomy i with ⟨a1, rfl⟩ | ⟨b1, rfl⟩ <;>
      rcases addSum_dichotomy j with ⟨a2, rfl⟩ | ⟨b2, rfl⟩
    · rw [addTensorHom_inl_inl]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => congrArg addInl h, addInl_inj⟩
    · rw [addTensorHom_inl_inr]
      exact (decide_eq_false (addInl_ne_addInr a1 b2)).symm
    · rw [addTensorHom_inr_inl]
      exact (decide_eq_false (fun h => addInl_ne_addInr a2 b1 h.symm)).symm
    · rw [addTensorHom_inr_inr]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => congrArg addInr h, addInr_inj⟩
  tensor_comp f₂ f₁ g₂ g₁ := by
    funext i k
    apply Bool.eq_iff_iff.mpr
    rw [anyFin_addObj]
    rcases addSum_dichotomy i with ⟨a, rfl⟩ | ⟨d, rfl⟩ <;>
      rcases addSum_dichotomy k with ⟨c, rfl⟩ | ⟨e, rfl⟩
    · simp only [addTensorHom_inl_inl, addTensorHom_inl_inr, addTensorHom_inr_inl,
        Bool.and_false, Bool.false_eq_true, exists_false, or_false,
        anyFin_eq_true, Bool.and_eq_true]
    · simp only [addTensorHom_inl_inl, addTensorHom_inl_inr, addTensorHom_inr_inr,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, exists_false, or_false]
    · simp only [addTensorHom_inr_inl, addTensorHom_inr_inr, addTensorHom_inl_inl,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, exists_false, or_false]
    · simp only [addTensorHom_inr_inl, addTensorHom_inr_inr, addTensorHom_inl_inr,
        Bool.and_false, Bool.false_eq_true, exists_false, false_or,
        anyFin_eq_true, Bool.and_eq_true]
  tensorHom_assoc f g h := by
    funext i j
    dsimp [castHom]
    have hLL : ∀ {P Q R : AddObj} (p : Fin (addDim P)),
        addInl (B := R) (addInl (B := Q) p) = addInl (B := addTensorObj Q R) p := fun _ => Fin.ext rfl
    have hLR : ∀ {P Q R : AddObj} (q : Fin (addDim Q)),
        addInl (B := R) (addInr (A := P) q) = addInr (A := P) (addInl (B := R) q) := fun _ => Fin.ext rfl
    have hRR : ∀ {P Q R : AddObj} (r : Fin (addDim R)),
        addInr (A := addTensorObj P Q) r = addInr (A := P) (addInr (A := Q) r) := by
      intro P Q R r; apply Fin.ext; dsimp [addInr, finCast, finInr]
      rw [addDim_tensor P Q, Nat.add_assoc]
    rcases addSum_dichotomy i with ⟨i1, rfl⟩ | ⟨i23, rfl⟩
    · rcases addSum_dichotomy j with ⟨j1, rfl⟩ | ⟨j23, rfl⟩
      · rw [addTensorHom_inl_inl, ← hLL, ← hLL, addTensorHom_inl_inl, addTensorHom_inl_inl]
      · rcases addSum_dichotomy j23 with ⟨j2, rfl⟩ | ⟨j3, rfl⟩
        · rw [addTensorHom_inl_inr, ← hLL, ← hLR, addTensorHom_inl_inl, addTensorHom_inl_inr]
        · rw [addTensorHom_inl_inr, ← hLL, ← hRR, addTensorHom_inl_inr]
    · rcases addSum_dichotomy i23 with ⟨i2, rfl⟩ | ⟨i3, rfl⟩
      · rcases addSum_dichotomy j with ⟨j1, rfl⟩ | ⟨j23, rfl⟩
        · rw [addTensorHom_inr_inl, ← hLR, ← hLL, addTensorHom_inl_inl, addTensorHom_inr_inl]
        · rcases addSum_dichotomy j23 with ⟨j2, rfl⟩ | ⟨j3, rfl⟩
          · rw [addTensorHom_inr_inr, addTensorHom_inl_inl, ← hLR, ← hLR, addTensorHom_inl_inl, addTensorHom_inr_inr]
          · rw [addTensorHom_inr_inr, addTensorHom_inl_inr, ← hLR, ← hRR, addTensorHom_inl_inr]
      · rcases addSum_dichotomy j with ⟨j1, rfl⟩ | ⟨j23, rfl⟩
        · rw [addTensorHom_inr_inl, ← hRR, ← hLL, addTensorHom_inr_inl]
        · rcases addSum_dichotomy j23 with ⟨j2, rfl⟩ | ⟨j3, rfl⟩
          · rw [addTensorHom_inr_inr, addTensorHom_inr_inl, ← hRR, ← hLR, addTensorHom_inr_inl]
          · rw [addTensorHom_inr_inr, addTensorHom_inr_inr, ← hRR, ← hRR, addTensorHom_inr_inr]
  tensorHom_unit_left {A B} f := by
    funext i j
    dsimp [castHom]
    have hi : (i : Fin (addDim (addTensorObj addUnit A))) = addInr (A := addUnit) i :=
      Fin.ext (Nat.zero_add i.1).symm
    have hj : (j : Fin (addDim (addTensorObj addUnit B))) = addInr (A := addUnit) j :=
      Fin.ext (Nat.zero_add j.1).symm
    exact (congrFun (congrArg (addTensorHom (fun x y : Fin (addDim addUnit) => decide (x = y)) f) hi) j).trans
      ((congrArg (addTensorHom (fun x y : Fin (addDim addUnit) => decide (x = y)) f (addInr i)) hj).trans
        (addTensorHom_inr_inr _ f i j))
  tensorHom_unit_right {A B} f := by
    funext i j
    dsimp [castHom]
    have hi : (i : Fin (addDim (addTensorObj A addUnit))) = addInl (B := addUnit) i := Fin.ext rfl
    have hj : (j : Fin (addDim (addTensorObj B addUnit))) = addInl (B := addUnit) j := Fin.ext rfl
    exact (congrFun (congrArg (addTensorHom f (fun x y : Fin (addDim addUnit) => decide (x = y))) hi) j).trans
      ((congrArg (addTensorHom f (fun x y : Fin (addDim addUnit) => decide (x = y)) (addInl i)) hj).trans
        (addTensorHom_inl_inl f _ i j))
  symm := addSymm
  symm_symm A B := by
    funext i k
    apply Bool.eq_iff_iff.mpr
    rw [anyFin_addObj]
    rcases addSum_dichotomy i with ⟨a1, rfl⟩ | ⟨b1, rfl⟩ <;>
      rcases addSum_dichotomy k with ⟨a2, rfl⟩ | ⟨b2, rfl⟩
    · simp only [addSymm_inl_inl, addSymm_inl_inr, addSymm_inr_inl,
        Bool.and_false, Bool.false_eq_true, exists_false, false_or,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨a, h1, h2⟩ => congrArg addInl (h1.trans h2), fun h => ⟨a1, rfl, addInl_inj h⟩⟩
    · simp only [addSymm_inl_inl, addSymm_inl_inr, addSymm_inr_inr,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, exists_false, or_false,
        decide_eq_true_eq]
      exact ⟨False.elim, fun h => addInl_ne_addInr a1 b2 h⟩
    · simp only [addSymm_inr_inl, addSymm_inr_inr, addSymm_inl_inl,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, exists_false, or_false,
        decide_eq_true_eq]
      exact ⟨False.elim, fun h => addInl_ne_addInr a2 b1 h.symm⟩
    · simp only [addSymm_inr_inl, addSymm_inr_inr, addSymm_inl_inr,
        Bool.and_false, Bool.false_eq_true, exists_false, or_false,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨b, h1, h2⟩ => congrArg addInr (h1.trans h2), fun h => ⟨b1, rfl, addInr_inj h⟩⟩
  symm_nat f g := by
    funext i k
    apply Bool.eq_iff_iff.mpr
    rw [anyFin_addObj, anyFin_addObj]
    rcases addSum_dichotomy i with ⟨a, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases addSum_dichotomy k with ⟨d, rfl⟩ | ⟨b, rfl⟩
    · simp only [addTensorHom_inl_inl, addTensorHom_inl_inr, addSymm_inl_inl, addSymm_inl_inr,
        addTensorHom_inr_inl, addSymm_inr_inl,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, exists_false, or_false]
    · simp only [addTensorHom_inl_inl, addTensorHom_inl_inr, addSymm_inl_inl, addSymm_inl_inr,
        addTensorHom_inr_inr, addSymm_inr_inr,
        Bool.and_false, Bool.false_eq_true, exists_false, or_false, false_or,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨b', h1, h2⟩ => h2 ▸ ⟨a, rfl, h1⟩, fun ⟨a', h1, h2⟩ => h1 ▸ ⟨b, h2, rfl⟩⟩
    · simp only [addTensorHom_inr_inl, addTensorHom_inr_inr, addSymm_inr_inl, addSymm_inr_inr,
        addTensorHom_inl_inl, addSymm_inl_inl,
        Bool.and_false, Bool.false_eq_true, exists_false, or_false, false_or,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨d', h1, h2⟩ => h2 ▸ ⟨c, rfl, h1⟩, fun ⟨c', h1, h2⟩ => h1 ▸ ⟨d, h2, rfl⟩⟩
    · simp only [addTensorHom_inr_inl, addTensorHom_inr_inr, addSymm_inr_inl, addSymm_inr_inr,
        addTensorHom_inl_inr, addSymm_inl_inr,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, exists_false, or_false]
  symm_unit_left A := by
    funext i j
    dsimp [castHom]
    have hi : (i : Fin (addDim (addTensorObj addUnit A))) = addInr (A := addUnit) i :=
      Fin.ext (Nat.zero_add i.1).symm
    have hj : (j : Fin (addDim (addTensorObj A addUnit))) = addInl (B := addUnit) j := Fin.ext rfl
    exact (congrFun (congrArg (addSymm addUnit A) hi) j).trans
      ((congrArg (addSymm addUnit A (addInr i)) hj).trans (addSymm_inr_inl i j))
  symm_tensor_right A B C := by
    funext i k
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    rw [anyFin_addObj]
    have hLL : ∀ {P Q R : AddObj} (p : Fin (addDim P)),
        addInl (B := R) (addInl (B := Q) p) = addInl (B := addTensorObj Q R) p := fun _ => Fin.ext rfl
    have hLR : ∀ {P Q R : AddObj} (q : Fin (addDim Q)),
        addInl (B := R) (addInr (A := P) q) = addInr (A := P) (addInl (B := R) q) := fun _ => Fin.ext rfl
    have hRR : ∀ {P Q R : AddObj} (r : Fin (addDim R)),
        addInr (A := addTensorObj P Q) r = addInr (A := P) (addInr (A := Q) r) := by
      intro P Q R r; apply Fin.ext; dsimp [addInr, finCast, finInr]
      rw [addDim_tensor P Q, Nat.add_assoc]
    -- i : (A ⊕ B) ⊕ C, k : (B ⊕ C) ⊕ A
    rcases addSum_dichotomy i with ⟨ab, rfl⟩ | ⟨c, rfl⟩
    · rcases addSum_dichotomy ab with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rcases addSum_dichotomy k with ⟨bc', rfl⟩ | ⟨a', rfl⟩
        · rcases addSum_dichotomy bc' with ⟨b', rfl⟩ | ⟨c', rfl⟩
          · conv => rhs; rw [hLL, addSymm_inl_inl]
            simp only [Bool.false_eq_true, iff_false, not_or, not_exists]
            refine ⟨fun ba => ?_, fun c1 => ?_⟩
            · rcases addSum_dichotomy ba with ⟨b1, rfl⟩ | ⟨a1, rfl⟩
              · rw [addTensorHom_inl_inl, addSymm_inl_inl, Bool.false_and]; exact Bool.false_ne_true
              · rw [addTensorHom_inl_inl, addSymm_inl_inr, hLR, hLL, addTensorHom_inr_inl, Bool.and_false]
                exact Bool.false_ne_true
            · rw [addTensorHom_inl_inr, Bool.false_and]; exact Bool.false_ne_true
          · conv => rhs; rw [hLL, addSymm_inl_inl]
            simp only [Bool.false_eq_true, iff_false, not_or, not_exists]
            refine ⟨fun ba => ?_, fun c1 => ?_⟩
            · rcases addSum_dichotomy ba with ⟨b1, rfl⟩ | ⟨a1, rfl⟩
              · rw [addTensorHom_inl_inl, addSymm_inl_inl, Bool.false_and]; exact Bool.false_ne_true
              · rw [addTensorHom_inl_inl, addSymm_inl_inr, hLR, hLR, addTensorHom_inr_inr, addSymm_inl_inl, Bool.and_false]
                exact Bool.false_ne_true
            · rw [addTensorHom_inl_inr, Bool.false_and]; exact Bool.false_ne_true
        · conv => rhs; rw [hLL, addSymm_inl_inr, decide_eq_true_eq]
          constructor
          · rintro (⟨ba, hm⟩ | ⟨c1, hm⟩)
            · rcases addSum_dichotomy ba with ⟨b1, rfl⟩ | ⟨a1, rfl⟩
              · rw [addTensorHom_inl_inl, addSymm_inl_inl, Bool.false_and] at hm
                exact absurd hm Bool.false_ne_true
              · rw [addTensorHom_inl_inl, addSymm_inl_inr, hLR, hRR, addTensorHom_inr_inr, addSymm_inl_inr,
                  Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm
                exact hm.1.trans hm.2
            · rw [addTensorHom_inl_inr, Bool.false_and] at hm
              exact absurd hm Bool.false_ne_true
          · rintro rfl
            refine Or.inl ⟨addInr a, ?_⟩
            rw [addTensorHom_inl_inl, addSymm_inl_inr, hLR, hRR, addTensorHom_inr_inr, addSymm_inl_inr]
            simp only [decide_eq_true_eq, Bool.and_self]
      · rcases addSum_dichotomy k with ⟨bc', rfl⟩ | ⟨a', rfl⟩
        · rcases addSum_dichotomy bc' with ⟨b', rfl⟩ | ⟨c', rfl⟩
          · conv => rhs; rw [hLR, addSymm_inr_inl, decide_eq_true_eq]
            constructor
            · rintro (⟨ba, hm⟩ | ⟨c1, hm⟩)
              · rcases addSum_dichotomy ba with ⟨b1, rfl⟩ | ⟨a1, rfl⟩
                · rw [addTensorHom_inl_inl, addSymm_inr_inl, hLL, hLL, addTensorHom_inl_inl,
                    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm
                  exact congrArg addInl (hm.1.trans hm.2)
                · rw [addTensorHom_inl_inl, addSymm_inr_inr, Bool.false_and] at hm
                  exact absurd hm Bool.false_ne_true
              · rw [addTensorHom_inl_inr, Bool.false_and] at hm
                exact absurd hm Bool.false_ne_true
            · intro hbb
              have hbb' : b = b' := addInl_inj hbb
              subst hbb'
              refine Or.inl ⟨addInl b, ?_⟩
              rw [addTensorHom_inl_inl, addSymm_inr_inl, hLL, hLL, addTensorHom_inl_inl]
              simp only [decide_eq_true_eq, Bool.and_self]
          · conv => rhs; rw [hLR, addSymm_inr_inl, decide_eq_true_eq]
            constructor
            · rintro (⟨ba, hm⟩ | ⟨c1, hm⟩)
              · rcases addSum_dichotomy ba with ⟨b1, rfl⟩ | ⟨a1, rfl⟩
                · rw [addTensorHom_inl_inl, addSymm_inr_inl, hLL, hLR, addTensorHom_inl_inr, Bool.and_false] at hm
                  exact absurd hm Bool.false_ne_true
                · rw [addTensorHom_inl_inl, addSymm_inr_inr, Bool.false_and] at hm
                  exact absurd hm Bool.false_ne_true
              · rw [addTensorHom_inl_inr, Bool.false_and] at hm
                exact absurd hm Bool.false_ne_true
            · intro h; exact absurd h (addInl_ne_addInr b c')
        · conv => rhs; rw [hLR, addSymm_inr_inr]
          simp only [Bool.false_eq_true, iff_false, not_or, not_exists]
          refine ⟨fun ba => ?_, fun c1 => ?_⟩
          · rcases addSum_dichotomy ba with ⟨b1, rfl⟩ | ⟨a1, rfl⟩
            · rw [addTensorHom_inl_inl, addSymm_inr_inl, hLL, hRR, addTensorHom_inl_inr, Bool.and_false]
              exact Bool.false_ne_true
            · rw [addTensorHom_inl_inl, addSymm_inr_inr, Bool.false_and]
              exact Bool.false_ne_true
          · rw [addTensorHom_inl_inr, Bool.false_and]; exact Bool.false_ne_true
    · rcases addSum_dichotomy k with ⟨bc', rfl⟩ | ⟨a', rfl⟩
      · rcases addSum_dichotomy bc' with ⟨b', rfl⟩ | ⟨c', rfl⟩
        · conv => rhs; rw [hRR, addSymm_inr_inl, decide_eq_true_eq]
          constructor
          · rintro (⟨ba, hm⟩ | ⟨c1, hm⟩)
            · rw [addTensorHom_inr_inl, Bool.false_and] at hm
              exact absurd hm Bool.false_ne_true
            · rw [addTensorHom_inr_inr, hRR, hLL, addTensorHom_inr_inl, Bool.and_false] at hm
              exact absurd hm Bool.false_ne_true
          · intro h; exact absurd h.symm (addInl_ne_addInr b' c)
        · conv => rhs; rw [hRR, addSymm_inr_inl, decide_eq_true_eq]
          constructor
          · rintro (⟨ba, hm⟩ | ⟨c1, hm⟩)
            · rw [addTensorHom_inr_inl, Bool.false_and] at hm
              exact absurd hm Bool.false_ne_true
            · rw [addTensorHom_inr_inr, hRR, hLR, addTensorHom_inr_inr, addSymm_inr_inl,
                Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm
              exact congrArg addInr (hm.1.trans hm.2)
          · intro hcc
            have hcc' : c = c' := addInr_inj hcc
            subst hcc'
            refine Or.inr ⟨c, ?_⟩
            rw [addTensorHom_inr_inr, hRR, hLR, addTensorHom_inr_inr, addSymm_inr_inl]
            simp only [decide_eq_true_eq, Bool.and_self]
      · conv => rhs; rw [hRR, addSymm_inr_inr]
        simp only [Bool.false_eq_true, iff_false, not_or, not_exists]
        refine ⟨fun ba => ?_, fun c1 => ?_⟩
        · rw [addTensorHom_inr_inl, Bool.false_and]; exact Bool.false_ne_true
        · rw [addTensorHom_inr_inr, hRR, hRR, addTensorHom_inr_inr, addSymm_inr_inr, Bool.and_false]
          exact Bool.false_ne_true
  trace f := matAddTrace f
  trace_tight_left {A B C U} g f := by
    funext a c
    apply Bool.eq_iff_iff.mpr
    rw [matAddTrace_eq_true]
    have hComp : ∀ (x : Fin (addDim (addTensorObj A U))) (y : Fin (addDim (addTensorObj C U))),
        anyFin (addDim (addTensorObj B U)) (fun z => f x z && addTensorHom g (fun i j => decide (i = j)) z y) = true ↔
        (∃ b : Fin (addDim B), f x (addInl b) = true ∧ addTensorHom g (fun i j => decide (i = j)) (addInl b) y = true) ∨
        (∃ u : Fin (addDim U), f x (addInr u) = true ∧ addTensorHom g (fun i j => decide (i = j)) (addInr u) y = true) := by
      intro x y; rw [anyFin_addObj]; simp only [Bool.and_eq_true]
    have hUU : (fun u1 u2 => anyFin (addDim (addTensorObj B U))
        (fun z => f (addInr u1) z && addTensorHom g (fun i j => decide (i = j)) z (addInr u2))) =
        (fun u1 u2 => f (addInr u1) (addInr u2)) := by
      funext u1 u2; apply Bool.eq_iff_iff.mpr; rw [hComp]
      simp only [addTensorHom_inl_inr, addTensorHom_inr_inr, Bool.false_eq_true, and_false,
        exists_false, false_or, decide_eq_true_eq]
      exact ⟨fun ⟨u, hf, hu⟩ => hu ▸ hf, fun hf => ⟨u2, hf, rfl⟩⟩
    have hAU : ∀ u1, anyFin (addDim (addTensorObj B U))
        (fun z => f (addInl a) z && addTensorHom g (fun i j => decide (i = j)) z (addInr u1)) = true ↔
        f (addInl a) (addInr u1) = true := by
      intro u1; rw [hComp]
      simp only [addTensorHom_inl_inr, addTensorHom_inr_inr, Bool.false_eq_true, and_false,
        exists_false, false_or, decide_eq_true_eq]
      exact ⟨fun ⟨u, hf, hu⟩ => hu ▸ hf, fun hf => ⟨u1, hf, rfl⟩⟩
    have hAA : anyFin (addDim (addTensorObj B U))
        (fun z => f (addInl a) z && addTensorHom g (fun i j => decide (i = j)) z (addInl c)) = true ↔
        ∃ b : Fin (addDim B), f (addInl a) (addInl b) = true ∧ g b c = true := by
      rw [hComp]
      simp only [addTensorHom_inl_inl, addTensorHom_inr_inl, Bool.false_eq_true, and_false,
        exists_false, or_false]
    have hUA : ∀ u2, anyFin (addDim (addTensorObj B U))
        (fun z => f (addInr u2) z && addTensorHom g (fun i j => decide (i = j)) z (addInl c)) = true ↔
        ∃ b : Fin (addDim B), f (addInr u2) (addInl b) = true ∧ g b c = true := by
      intro u2; rw [hComp]
      simp only [addTensorHom_inl_inl, addTensorHom_inr_inl, Bool.false_eq_true, and_false,
        exists_false, or_false]
    rw [hUU, hAA, anyFin_eq_true]
    simp only [hAU, hUA, Bool.and_eq_true, matAddTrace_eq_true]
    constructor
    · rintro (⟨b, hf, hg⟩ | ⟨u1, u2, hf1, hr, ⟨b, hf2, hg⟩⟩)
      · exact ⟨b, Or.inl hf, hg⟩
      · exact ⟨b, Or.inr ⟨u1, u2, hf1, hr, hf2⟩, hg⟩
    · rintro ⟨b, hf | ⟨u1, u2, hf1, hr, hf2⟩, hg⟩
      · exact Or.inl ⟨b, hf, hg⟩
      · exact Or.inr ⟨u1, u2, hf1, hr, ⟨b, hf2, hg⟩⟩
  trace_tight_right {A B C U} f h := by
    funext a c
    apply Bool.eq_iff_iff.mpr
    rw [matAddTrace_eq_true]
    have hComp : ∀ (x : Fin (addDim (addTensorObj A U))) (y : Fin (addDim (addTensorObj C U))),
        anyFin (addDim (addTensorObj B U)) (fun z => addTensorHom h (fun i j => decide (i = j)) x z && f z y) = true ↔
        (∃ b : Fin (addDim B), addTensorHom h (fun i j => decide (i = j)) x (addInl b) = true ∧ f (addInl b) y = true) ∨
        (∃ u : Fin (addDim U), addTensorHom h (fun i j => decide (i = j)) x (addInr u) = true ∧ f (addInr u) y = true) := by
      intro x y; rw [anyFin_addObj]; simp only [Bool.and_eq_true]
    have hUU : (fun u1 u2 => anyFin (addDim (addTensorObj B U))
        (fun z => addTensorHom h (fun i j => decide (i = j)) (addInr u1) z && f z (addInr u2))) =
        (fun u1 u2 => f (addInr u1) (addInr u2)) := by
      funext u1 u2; apply Bool.eq_iff_iff.mpr; rw [hComp]
      simp only [addTensorHom_inr_inl, addTensorHom_inr_inr, Bool.false_eq_true, false_and,
        exists_false, false_or, decide_eq_true_eq]
      exact ⟨fun ⟨u, hu, hf⟩ => hu ▸ hf, fun hf => ⟨u1, rfl, hf⟩⟩
    have hUA : ∀ u2, anyFin (addDim (addTensorObj B U))
        (fun z => addTensorHom h (fun i j => decide (i = j)) (addInr u2) z && f z (addInl c)) = true ↔
        f (addInr u2) (addInl c) = true := by
      intro u2; rw [hComp]
      simp only [addTensorHom_inr_inl, addTensorHom_inr_inr, Bool.false_eq_true, false_and,
        exists_false, false_or, decide_eq_true_eq]
      exact ⟨fun ⟨u, hu, hf⟩ => hu ▸ hf, fun hf => ⟨u2, rfl, hf⟩⟩
    have hAA : anyFin (addDim (addTensorObj B U))
        (fun z => addTensorHom h (fun i j => decide (i = j)) (addInl a) z && f z (addInl c)) = true ↔
        ∃ b : Fin (addDim B), h a b = true ∧ f (addInl b) (addInl c) = true := by
      rw [hComp]
      simp only [addTensorHom_inl_inl, addTensorHom_inl_inr, Bool.false_eq_true, false_and,
        exists_false, or_false]
    have hAU : ∀ u1, anyFin (addDim (addTensorObj B U))
        (fun z => addTensorHom h (fun i j => decide (i = j)) (addInl a) z && f z (addInr u1)) = true ↔
        ∃ b : Fin (addDim B), h a b = true ∧ f (addInl b) (addInr u1) = true := by
      intro u1; rw [hComp]
      simp only [addTensorHom_inl_inl, addTensorHom_inl_inr, Bool.false_eq_true, false_and,
        exists_false, or_false]
    rw [hUU, hAA, anyFin_eq_true]
    simp only [hAU, hUA, Bool.and_eq_true, matAddTrace_eq_true]
    constructor
    · rintro (⟨b, hh, hf⟩ | ⟨u1, u2, ⟨b, hh, hf1⟩, hr, hf2⟩)
      · exact ⟨b, hh, Or.inl hf⟩
      · exact ⟨b, hh, Or.inr ⟨u1, u2, hf1, hr, hf2⟩⟩
    · rintro ⟨b, hh, hf | ⟨u1, u2, hf1, hr, hf2⟩⟩
      · exact Or.inl ⟨b, hh, hf⟩
      · exact Or.inr ⟨u1, u2, ⟨b, hh, hf1⟩, hr, hf2⟩
  trace_slide {A B U V} f k := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    rw [matAddTrace_eq_true, matAddTrace_eq_true]
    let RV : Fin (addDim V) → Fin (addDim V) → Bool :=
      fun v1 v2 => anyFin (addDim (addTensorObj B U))
        (fun z => f (addInr v1) z && addTensorHom (fun i j => decide (i = j)) k z (addInr v2))
    let RU : Fin (addDim U) → Fin (addDim U) → Bool :=
      fun u1 u2 => anyFin (addDim (addTensorObj A V))
        (fun z => addTensorHom (fun i j => decide (i = j)) k (addInr u1) z && f z (addInr u2))
    have hRV : ∀ v1 v2, RV v1 v2 = true ↔ ∃ u, f (addInr v1) (addInr u) = true ∧ k u v2 = true := by
      intro v1 v2; dsimp [RV]; rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inl_inr, addTensorHom_inr_inr, Bool.false_eq_true,
        and_false, exists_false, false_or]
    have hRU : ∀ u1 u2, RU u1 u2 = true ↔ ∃ v, k u1 v = true ∧ f (addInr v) (addInr u2) = true := by
      intro u1 u2; dsimp [RU]; rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inr_inl, addTensorHom_inr_inr, Bool.false_eq_true,
        false_and, exists_false, false_or]
    have hL_AA : anyFin (addDim (addTensorObj A V))
        (fun z => addTensorHom (fun i j => decide (i = j)) k (addInl a) z && f z (addInl b)) = true ↔
        f (addInl a) (addInl b) = true := by
      rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inl_inl, addTensorHom_inl_inr, Bool.false_eq_true,
        false_and, exists_false, or_false, decide_eq_true_eq]
      exact ⟨fun ⟨a', ha', hf⟩ => ha' ▸ hf, fun hf => ⟨a, rfl, hf⟩⟩
    have hR_AA : anyFin (addDim (addTensorObj B U))
        (fun z => f (addInl a) z && addTensorHom (fun i j => decide (i = j)) k z (addInl b)) = true ↔
        f (addInl a) (addInl b) = true := by
      rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inl_inl, addTensorHom_inr_inl, Bool.false_eq_true,
        and_false, exists_false, or_false, decide_eq_true_eq]
      exact ⟨fun ⟨b', hf, hb'⟩ => hb' ▸ hf, fun hf => ⟨b, hf, rfl⟩⟩
    have hL_AU : ∀ u1, anyFin (addDim (addTensorObj A V))
        (fun z => addTensorHom (fun i j => decide (i = j)) k (addInl a) z && f z (addInr u1)) = true ↔
        f (addInl a) (addInr u1) = true := by
      intro u1; rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inl_inl, addTensorHom_inl_inr, Bool.false_eq_true,
        false_and, exists_false, or_false, decide_eq_true_eq]
      exact ⟨fun ⟨a', ha', hf⟩ => ha' ▸ hf, fun hf => ⟨a, rfl, hf⟩⟩
    have hL_UB : ∀ u2, anyFin (addDim (addTensorObj A V))
        (fun z => addTensorHom (fun i j => decide (i = j)) k (addInr u2) z && f z (addInl b)) = true ↔
        ∃ v2, k u2 v2 = true ∧ f (addInr v2) (addInl b) = true := by
      intro u2; rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inr_inl, addTensorHom_inr_inr, Bool.false_eq_true,
        false_and, exists_false, false_or]
    have hR_AV : ∀ v1, anyFin (addDim (addTensorObj B U))
        (fun z => f (addInl a) z && addTensorHom (fun i j => decide (i = j)) k z (addInr v1)) = true ↔
        ∃ u1, f (addInl a) (addInr u1) = true ∧ k u1 v1 = true := by
      intro v1; rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inl_inr, addTensorHom_inr_inr, Bool.false_eq_true,
        and_false, exists_false, false_or]
    have hR_VB : ∀ v2, anyFin (addDim (addTensorObj B U))
        (fun z => f (addInr v2) z && addTensorHom (fun i j => decide (i = j)) k z (addInl b)) = true ↔
        f (addInr v2) (addInl b) = true := by
      intro v2; rw [anyFin_addObj]
      simp only [Bool.and_eq_true, addTensorHom_inl_inl, addTensorHom_inr_inl, Bool.false_eq_true,
        and_false, exists_false, or_false, decide_eq_true_eq]
      exact ⟨fun ⟨b', hf, hb'⟩ => hb' ▸ hf, fun hf => ⟨b, hf, rfl⟩⟩
    have hShift1 : ∀ {v1 v2}, ReachProp RV v1 v2 → ∀ u1, k u1 v1 = true →
        ∃ u2, ReachProp RU u1 u2 ∧ k u2 v2 = true := by
      intro v1 v2 hr
      induction hr with
      | refl => intro u1 hk; exact ⟨u1, ReachProp.refl u1, hk⟩
      | @step vmid v2 _ hstep ih =>
        intro u1 hk
        rcases ih u1 hk with ⟨um, hru, hkm⟩
        rcases (hRV vmid v2).mp hstep with ⟨u2, hfu, hk2⟩
        exact ⟨u2, ReachProp.step hru ((hRU um u2).mpr ⟨vmid, hkm, hfu⟩), hk2⟩
    have hShift2 : ∀ {u1 u2}, ReachProp RU u1 u2 → ∀ v2, k u2 v2 = true →
        ∃ v1, k u1 v1 = true ∧ ReachProp RV v1 v2 := by
      intro u1 u2 hr
      induction hr with
      | refl => intro v2 hk; exact ⟨v2, hk, ReachProp.refl v2⟩
      | @step um u2 _ hstep ih =>
        intro v2 hk2
        rcases (hRU um u2).mp hstep with ⟨vm, hkm, hfu⟩
        rcases ih vm hkm with ⟨v1, hk1, hrv⟩
        exact ⟨v1, hk1, ReachProp.step hrv ((hRV vm v2).mpr ⟨u2, hfu, hk2⟩)⟩
    rw [hL_AA, hR_AA]
    simp only [hL_AU, hL_UB, hR_AV, hR_VB]
    constructor
    · rintro (h | ⟨u1, u2, hfa, hru, v2, hk2, hfb⟩)
      · exact Or.inl h
      · rcases hShift2 hru v2 hk2 with ⟨v1, hk1, hrv⟩
        exact Or.inr ⟨v1, v2, ⟨u1, hfa, hk1⟩, hrv, hfb⟩
    · rintro (h | ⟨v1, v2, ⟨u1, hfa, hk1⟩, hrv, hfb⟩)
      · exact Or.inl h
      · rcases hShift1 hrv u1 hk1 with ⟨u2, hru, hk2⟩
        exact Or.inr ⟨u1, u2, hfa, hru, v2, hk2, hfb⟩
  trace_vanish_unit {A B} f := by
    funext a b
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    rw [matAddTrace_eq_true]
    have ha : addInl (B := addUnit) a = a := Fin.ext rfl
    have hb : addInl (B := addUnit) b = b := Fin.ext rfl
    rw [ha, hb]
    exact ⟨fun h => h.elim id (fun ⟨u1, _⟩ => Fin.elim0 u1), Or.inl⟩
  trace_vanish_tensor {A B U V} f := by
    funext a b
    dsimp [castHom]
    apply Bool.eq_iff_iff.mpr
    rw [matAddTrace_eq_true, matAddTrace_eq_true]
    have hLL : ∀ {P Q R : AddObj} (p : Fin (addDim P)),
        addInl (B := R) (addInl (B := Q) p) = addInl (B := addTensorObj Q R) p := fun _ => Fin.ext rfl
    have hLR : ∀ {P Q R : AddObj} (q : Fin (addDim Q)),
        addInl (B := R) (addInr (A := P) q) = addInr (A := P) (addInl (B := R) q) := fun _ => Fin.ext rfl
    have hRR : ∀ {P Q R : AddObj} (r : Fin (addDim R)),
        addInr (A := addTensorObj P Q) r = addInr (A := P) (addInr (A := Q) r) := by
      intro P Q R r; apply Fin.ext; dsimp [addInr, finCast, finInr]
      rw [addDim_tensor P Q, Nat.add_assoc]
    -- `f'` is `f` viewed with domain `(A ⊕ U) ⊕ V → (B ⊕ U) ⊕ V` (definitionally equal)
    let f' : Fin (addDim (addTensorObj (addTensorObj A U) V)) →
             Fin (addDim (addTensorObj (addTensorObj B U) V)) → Bool := f
    let RUV : Fin (addDim (addTensorObj U V)) → Fin (addDim (addTensorObj U V)) → Bool :=
      fun x y => f (addInr x) (addInr y)
    let RV : Fin (addDim V) → Fin (addDim V) → Bool :=
      fun v1 v2 => f' (addInr v1) (addInr v2)
    let RU : Fin (addDim U) → Fin (addDim U) → Bool :=
      fun u1 u2 => matAddTrace f' (addInr u1) (addInr u2)
    have hRV_to_RUV : ∀ {v1 v2}, ReachProp RV v1 v2 → ReachProp RUV (addInr v1) (addInr v2) := by
      intro v1 v2 hr
      induction hr with
      | refl => exact ReachProp.refl (addInr v1)
      | step _ hstep ih => exact ReachProp.step ih (by dsimp [RUV]; rw [← hRR, ← hRR]; exact hstep)
    have hRU_to_RUV : ∀ {u1 u2}, ReachProp RU u1 u2 → ReachProp RUV (addInl u1) (addInl u2) := by
      intro u1 u2 hr
      induction hr with
      | refl => exact ReachProp.refl (addInl u1)
      | @step um u2 _ hstep ih =>
        have hs := (matAddTrace_eq_true f' (addInr um) (addInr u2)).mp hstep
        rcases hs with hdir | ⟨v1, v2, hv1, hrv, hv2⟩
        · exact ReachProp.step ih (by dsimp [RUV]; rw [← hLR, ← hLR]; exact hdir)
        · exact ReachProp.step
            (ReachProp.trans (ReachProp.step ih (by dsimp [RUV]; rw [← hLR, ← hRR]; exact hv1)) (hRV_to_RUV hrv))
            (by dsimp [RUV]; rw [← hRR, ← hLR]; exact hv2)
    have hDecomp : ∀ {x y : Fin (addDim (addTensorObj U V))}, ReachProp RUV x y →
        (∀ u1 u2, x = addInl u1 → y = addInl u2 → ReachProp RU u1 u2) ∧
        (∀ u1 v2, x = addInl u1 → y = addInr v2 →
          ∃ u2 v1, ReachProp RU u1 u2 ∧ f' (addInl (addInr u2)) (addInr v1) = true ∧ ReachProp RV v1 v2) ∧
        (∀ v1 u2, x = addInr v1 → y = addInl u2 →
          ∃ v2 u1, ReachProp RV v1 v2 ∧ f' (addInr v2) (addInl (addInr u1)) = true ∧ ReachProp RU u1 u2) ∧
        (∀ v1 v2, x = addInr v1 → y = addInr v2 →
          ReachProp RV v1 v2 ∨
          ∃ v1' u1 u2 v2', ReachProp RV v1 v1' ∧ f' (addInr v1') (addInl (addInr u1)) = true ∧
            ReachProp RU u1 u2 ∧ f' (addInl (addInr u2)) (addInr v2') = true ∧ ReachProp RV v2' v2) := by
      intro x y hr
      induction hr with
      | refl =>
        refine ⟨fun u1 u2 h1 h2 => ?_, fun u1 v2 h1 h2 => ?_, fun v1 u2 h1 h2 => ?_, fun v1 v2 h1 h2 => ?_⟩
        · rw [addInl_inj (h1.symm.trans h2)]; exact ReachProp.refl u2
        · exact absurd (h1.symm.trans h2) (addInl_ne_addInr u1 v2)
        · exact absurd (h2.symm.trans h1) (addInl_ne_addInr u2 v1)
        · left; rw [addInr_inj (h1.symm.trans h2)]; exact ReachProp.refl v2
      | @step m y _ hmy ih =>
        rcases ih with ⟨ihLL, ihLR, ihRL, ihRR⟩
        rcases addSum_dichotomy m with ⟨um, rfl⟩ | ⟨vm, rfl⟩
        · refine ⟨fun u1 u2 hx hy => ?_, fun u1 v2 hx hy => ?_, fun v1 u2 hx hy => ?_, fun v1 v2 hx hy => ?_⟩
          · subst hy
            have hstep : RU um u2 = true := (matAddTrace_eq_true f' (addInr um) (addInr u2)).mpr
              (Or.inl (by dsimp [f']; rw [hLR, hLR]; exact hmy))
            exact ReachProp.step (ihLL u1 um hx rfl) hstep
          · subst hy
            exact ⟨um, v2, ihLL u1 um hx rfl, by dsimp [f']; rw [hLR, hRR]; exact hmy, ReachProp.refl v2⟩
          · subst hy
            rcases ihRL v1 um hx rfl with ⟨va, ua, hva, hfa, hua⟩
            have hstep : RU um u2 = true := (matAddTrace_eq_true f' (addInr um) (addInr u2)).mpr
              (Or.inl (by dsimp [f']; rw [hLR, hLR]; exact hmy))
            exact ⟨va, ua, hva, hfa, ReachProp.step hua hstep⟩
          · subst hy
            rcases ihRL v1 um hx rfl with ⟨va, ua, hva, hfa, hua⟩
            exact Or.inr ⟨va, ua, um, v2, hva, hfa, hua, by dsimp [f']; rw [hLR, hRR]; exact hmy, ReachProp.refl v2⟩
        · refine ⟨fun u1 u2 hx hy => ?_, fun u1 v2 hx hy => ?_, fun v1 u2 hx hy => ?_, fun v1 v2 hx hy => ?_⟩
          · subst hy
            rcases ihLR u1 vm hx rfl with ⟨ua, va, hua, hfa, hva⟩
            have hstep : RU ua u2 = true := (matAddTrace_eq_true f' (addInr ua) (addInr u2)).mpr
              (Or.inr ⟨va, vm, hfa, hva, by dsimp [f']; rw [hRR, hLR]; exact hmy⟩)
            exact ReachProp.step hua hstep
          · subst hy
            rcases ihLR u1 vm hx rfl with ⟨ua, va, hua, hfa, hva⟩
            exact ⟨ua, va, hua, hfa, ReachProp.step hva (by dsimp [RV, f']; rw [hRR, hRR]; exact hmy)⟩
          · subst hy
            rcases ihRR v1 vm hx rfl with hrv | ⟨v1', ua, ub, v2', hv1, hf1, hu, hf2, hv2⟩
            · exact ⟨vm, u2, hrv, by dsimp [f']; rw [hRR, hLR]; exact hmy, ReachProp.refl u2⟩
            · have hstep : RU ub u2 = true := (matAddTrace_eq_true f' (addInr ub) (addInr u2)).mpr
                (Or.inr ⟨v2', vm, hf2, hv2, by dsimp [f']; rw [hRR, hLR]; exact hmy⟩)
              exact ⟨v1', ua, hv1, hf1, ReachProp.step hu hstep⟩
          · subst hy
            rcases ihRR v1 vm hx rfl with hrv | ⟨v1', ua, ub, v2', hv1, hf1, hu, hf2, hv2⟩
            · exact Or.inl (ReachProp.step hrv (by dsimp [RV, f']; rw [hRR, hRR]; exact hmy))
            · exact Or.inr ⟨v1', ua, ub, v2', hv1, hf1, hu, hf2, ReachProp.step hv2 (by dsimp [RV, f']; rw [hRR, hRR]; exact hmy)⟩
    constructor
    · -- LHS `Tr^(U+V)(f)` → RHS `Tr^U(Tr^V(f'))`
      rintro (hdir | ⟨x, y, hx, hxy, hy⟩)
      · exact Or.inl ((matAddTrace_eq_true f' (addInl a) (addInl b)).mpr (Or.inl (by dsimp [f']; rw [hLL, hLL]; exact hdir)))
      · rcases hDecomp hxy with ⟨hLL', hLR', hRL', hRR'⟩
        rcases addSum_dichotomy x with ⟨u1, rfl⟩ | ⟨v1, rfl⟩ <;>
          rcases addSum_dichotomy y with ⟨u2, rfl⟩ | ⟨v2, rfl⟩
        · exact Or.inr ⟨u1, u2,
            (matAddTrace_eq_true f' (addInl a) (addInr u1)).mpr (Or.inl (by dsimp [f']; rw [hLL, hLR]; exact hx)),
            hLL' u1 u2 rfl rfl,
            (matAddTrace_eq_true f' (addInr u2) (addInl b)).mpr (Or.inl (by dsimp [f']; rw [hLR, hLL]; exact hy))⟩
        · rcases hLR' u1 v2 rfl rfl with ⟨u2, v1, hru, hf1, hrv⟩
          exact Or.inr ⟨u1, u2,
            (matAddTrace_eq_true f' (addInl a) (addInr u1)).mpr (Or.inl (by dsimp [f']; rw [hLL, hLR]; exact hx)),
            hru,
            (matAddTrace_eq_true f' (addInr u2) (addInl b)).mpr (Or.inr ⟨v1, v2, hf1, hrv, by dsimp [f']; rw [hRR, hLL]; exact hy⟩)⟩
        · rcases hRL' v1 u2 rfl rfl with ⟨v2, u1, hrv, hf1, hru⟩
          exact Or.inr ⟨u1, u2,
            (matAddTrace_eq_true f' (addInl a) (addInr u1)).mpr (Or.inr ⟨v1, v2, by dsimp [f']; rw [hLL, hRR]; exact hx, hrv, hf1⟩),
            hru,
            (matAddTrace_eq_true f' (addInr u2) (addInl b)).mpr (Or.inl (by dsimp [f']; rw [hLR, hLL]; exact hy))⟩
        · rcases hRR' v1 v2 rfl rfl with hrv | ⟨v1', u1, u2, v2', hv1, hf1, hru, hf2, hv2⟩
          · exact Or.inl ((matAddTrace_eq_true f' (addInl a) (addInl b)).mpr
              (Or.inr ⟨v1, v2, by dsimp [f']; rw [hLL, hRR]; exact hx, hrv, by dsimp [f']; rw [hRR, hLL]; exact hy⟩))
          · exact Or.inr ⟨u1, u2,
              (matAddTrace_eq_true f' (addInl a) (addInr u1)).mpr (Or.inr ⟨v1, v1', by dsimp [f']; rw [hLL, hRR]; exact hx, hv1, hf1⟩),
              hru,
              (matAddTrace_eq_true f' (addInr u2) (addInl b)).mpr (Or.inr ⟨v2', v2, hf2, hv2, by dsimp [f']; rw [hRR, hLL]; exact hy⟩)⟩
    · -- RHS `Tr^U(Tr^V(f'))` → LHS `Tr^(U+V)(f)`
      rintro (h | ⟨u1, u2, h1, hru, h2⟩)
      · replace h := (matAddTrace_eq_true f' (addInl a) (addInl b)).mp h
        rcases h with hdir | ⟨v1, v2, hv1, hrv, hv2⟩
        · exact Or.inl (by rw [← hLL, ← hLL]; exact hdir)
        · exact Or.inr ⟨addInr v1, addInr v2, by rw [← hLL, ← hRR]; exact hv1, hRV_to_RUV hrv, by rw [← hRR, ← hLL]; exact hv2⟩
      · replace h1 := (matAddTrace_eq_true f' (addInl a) (addInr u1)).mp h1
        replace h2 := (matAddTrace_eq_true f' (addInr u2) (addInl b)).mp h2
        rcases h1 with h1dir | ⟨v1, v1', hv1, hrv1, hv1'⟩
        · rcases h2 with h2dir | ⟨v2, v2', hv2, hrv2, hv2'⟩
          · exact Or.inr ⟨addInl u1, addInl u2, by rw [← hLL, ← hLR]; exact h1dir, hRU_to_RUV hru, by rw [← hLR, ← hLL]; exact h2dir⟩
          · exact Or.inr ⟨addInl u1, addInr v2', by rw [← hLL, ← hLR]; exact h1dir,
              ReachProp.trans (ReachProp.step (hRU_to_RUV hru) (by rw [← hLR, ← hRR]; exact hv2)) (hRV_to_RUV hrv2),
              by rw [← hRR, ← hLL]; exact hv2'⟩
        · rcases h2 with h2dir | ⟨v2, v2', hv2, hrv2, hv2'⟩
          · exact Or.inr ⟨addInr v1, addInl u2, by rw [← hLL, ← hRR]; exact hv1,
              ReachProp.trans (ReachProp.step (hRV_to_RUV hrv1) (by rw [← hRR, ← hLR]; exact hv1')) (hRU_to_RUV hru),
              by rw [← hLR, ← hLL]; exact h2dir⟩
          · exact Or.inr ⟨addInr v1, addInr v2', by rw [← hLL, ← hRR]; exact hv1,
              ReachProp.trans (ReachProp.step (ReachProp.trans (ReachProp.step (hRV_to_RUV hrv1)
                (by rw [← hRR, ← hLR]; exact hv1')) (hRU_to_RUV hru))
                (by rw [← hLR, ← hRR]; exact hv2)) (hRV_to_RUV hrv2),
              by rw [← hRR, ← hLL]; exact hv2'⟩
  trace_superpose {A B C U} f := by
    funext i j
    dsimp [castHom]
    have hLL : ∀ {P Q R : AddObj} (p : Fin (addDim P)),
        addInl (B := R) (addInl (B := Q) p) = addInl (B := addTensorObj Q R) p := fun _ => Fin.ext rfl
    have hLR : ∀ {P Q R : AddObj} (q : Fin (addDim Q)),
        addInl (B := R) (addInr (A := P) q) = addInr (A := P) (addInl (B := R) q) := fun _ => Fin.ext rfl
    have hRR : ∀ {P Q R : AddObj} (r : Fin (addDim R)),
        addInr (A := addTensorObj P Q) r = addInr (A := P) (addInr (A := Q) r) := by
      intro P Q R r; apply Fin.ext; dsimp [addInr, finCast, finInr]
      rw [addDim_tensor P Q, Nat.add_assoc]
    let g : Fin (addDim (addTensorObj (addTensorObj C A) U)) →
            Fin (addDim (addTensorObj (addTensorObj C B) U)) → Bool :=
      addTensorHom (A := C) (B := C) (C := addTensorObj A U) (D := addTensorObj B U) (fun x y : Fin (addDim C) => decide (x = y)) f
    apply Bool.eq_iff_iff.mpr
    change addTensorHom (fun x y : Fin (addDim C) => decide (x = y)) (matAddTrace f) i j = true ↔
      matAddTrace g i j = true
    rw [matAddTrace_eq_true]
    rcases addSum_dichotomy i with ⟨c1, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases addSum_dichotomy j with ⟨c2, rfl⟩ | ⟨b, rfl⟩
    · rw [addTensorHom_inl_inl]
      have hgLL : g (addInl (addInl c1)) (addInl (addInl c2)) = decide (c1 = c2) := by
        dsimp [g]; rw [hLL, hLL, addTensorHom_inl_inl]
      rw [hgLL]
      constructor
      · exact Or.inl
      · rintro (h | ⟨u1, _, h1, _, _⟩)
        · exact h
        · dsimp [g] at h1; rw [hLL, hRR, addTensorHom_inl_inr] at h1; exact absurd h1 Bool.false_ne_true
    · rw [addTensorHom_inl_inr]
      have hgLR : g (addInl (addInl c1)) (addInl (addInr b)) = false := by
        dsimp [g]; rw [hLL, hLR, addTensorHom_inl_inr]
      rw [hgLR]
      constructor
      · exact Or.inl
      · rintro (h | ⟨u1, _, h1, _, _⟩)
        · exact h
        · dsimp [g] at h1; rw [hLL, hRR, addTensorHom_inl_inr] at h1; exact absurd h1 Bool.false_ne_true
    · rw [addTensorHom_inr_inl]
      have hgRL : g (addInl (addInr a)) (addInl (addInl c2)) = false := by
        dsimp [g]; rw [hLR, hLL, addTensorHom_inr_inl]
      rw [hgRL]
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, u2, _, _, h2⟩)
        · exact h
        · dsimp [g] at h2; rw [hRR, hLL, addTensorHom_inr_inl] at h2; exact absurd h2 Bool.false_ne_true
    · rw [addTensorHom_inr_inr, matAddTrace_eq_true]
      have hUU : (fun u1 u2 => g (addInr u1) (addInr u2)) = (fun u1 u2 => f (addInr u1) (addInr u2)) := by
        funext u1 u2; dsimp [g]; rw [hRR, hRR, addTensorHom_inr_inr]
      have hgAA : g (addInl (addInr a)) (addInl (addInr b)) = f (addInl a) (addInl b) := by
        dsimp [g]; rw [hLR, hLR, addTensorHom_inr_inr]
      rw [hUU, hgAA]
      constructor
      · rintro (h | ⟨u1, u2, h1, hr, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u1, u2, by dsimp [g]; rw [hLR, hRR, addTensorHom_inr_inr]; exact h1, hr,
            by dsimp [g]; rw [hRR, hLR, addTensorHom_inr_inr]; exact h2⟩
      · rintro (h | ⟨u1, u2, h1, hr, h2⟩)
        · exact Or.inl h
        · dsimp [g] at h1 h2; rw [hLR, hRR, addTensorHom_inr_inr] at h1; rw [hRR, hLR, addTensorHom_inr_inr] at h2
          exact Or.inr ⟨u1, u2, h1, hr, h2⟩
  trace_yank U := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [matAddTrace_eq_true]
    simp only [addSymm_inl_inl, addSymm_inl_inr, addSymm_inr_inl, addSymm_inr_inr,
      Bool.false_eq_true, false_or, decide_eq_true_eq]
    have hRfalse : ∀ {x y : Fin (addDim U)}, ReachProp (fun _ _ => false) x y → x = y := by
      intro x y hr
      induction hr with
      | refl => rfl
      | step _ hs => exact absurd hs Bool.false_ne_true
    constructor
    · rintro ⟨u1, u2, h1, hr, h2⟩
      exact h1.trans ((hRfalse hr).trans h2)
    · rintro rfl
      exact ⟨i, i, rfl, ReachProp.refl i, rfl⟩

/-- `MatBoolAdd` is non-thin: on `addObjOf 1`, `false ≠ true`. -/
theorem matBoolAdd_isNonThin : IsNonThin MatBoolAdd.toCat := by
  refine ⟨addObjOf 1, addObjOf 1, fun _ _ => false, fun _ _ => true, ?_⟩
  intro h
  have h0 := congrFun (congrFun h (finCast (addDim_of 1).symm ⟨0, Nat.zero_lt_one⟩))
    (finCast (addDim_of 1).symm ⟨0, Nat.zero_lt_one⟩)
  exact Bool.false_ne_true h0

/-- `MatBoolAdd` itself has all finite biproducts (zero object `addUnit`, biproduct `addTensorObj`). -/
theorem matBoolAdd_hasFiniteBiproducts : HasFiniteBiproducts MatBoolAdd.toCat := by
  refine ⟨addUnit, ⟨fun X => ⟨fun i _ => Fin.elim0 i, fun g => by funext i _; exact Fin.elim0 i⟩,
                    fun X => ⟨fun _ j => Fin.elim0 j, fun g => by funext _ j; exact Fin.elim0 j⟩⟩,
    fun X Y => ?_⟩
  let P : AddObj := addTensorObj X Y
  let p1 : MatBoolAdd.Hom P X := fun i x =>
    if h : i.1 < addDim X then decide (⟨i.1, h⟩ = x) else false
  let p2 : MatBoolAdd.Hom P Y := fun i y =>
    if hi : i.1 < addDim X then false
    else decide (⟨i.1 - addDim X, by have hlt : i.1 < addDim X + addDim Y := (addDim_tensor X Y) ▸ i.2; omega⟩ = y)
  let i1 : MatBoolAdd.Hom X P := fun x j =>
    if h : j.1 < addDim X then decide (x = ⟨j.1, h⟩) else false
  let i2 : MatBoolAdd.Hom Y P := fun y j =>
    if hj : j.1 < addDim X then false
    else decide (y = ⟨j.1 - addDim X, by have hlt : j.1 < addDim X + addDim Y := (addDim_tensor X Y) ▸ j.2; omega⟩)
  have hp1L : ∀ x x', p1 (addInl x) x' = decide (x = x') := fun x x' => by
    dsimp only [p1]
    split
    · rfl
    · exact absurd x.2 ‹_›
  have hp1R : ∀ y x', p1 (addInr y) x' = false := fun y x' => by
    dsimp only [p1]
    split
    · rename_i h; change addDim X + y.1 < addDim X at h; omega
    · rfl
  have hp2L : ∀ x y', p2 (addInl x) y' = false := fun x y' => by
    dsimp only [p2]
    split
    · rfl
    · exact absurd x.2 ‹_›
  have hp2R : ∀ y y', p2 (addInr y) y' = decide (y = y') := fun y y' => by
    dsimp only [p2]
    split
    · rename_i h; change addDim X + y.1 < addDim X at h; omega
    · have hy : (⟨(addInr y).1 - addDim X, by change addDim X + y.1 - addDim X < addDim Y; have := y.2; omega⟩ : Fin (addDim Y)) = y :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hy]
  have hi1L : ∀ x x', i1 x (addInl x') = decide (x = x') := fun x x' => by
    dsimp only [i1]
    split
    · rfl
    · exact absurd x'.2 ‹_›
  have hi1R : ∀ x y', i1 x (addInr y') = false := fun x y' => by
    dsimp only [i1]
    split
    · rename_i h; change addDim X + y'.1 < addDim X at h; omega
    · rfl
  have hi2L : ∀ y x', i2 y (addInl x') = false := fun y x' => by
    dsimp only [i2]
    split
    · rfl
    · exact absurd x'.2 ‹_›
  have hi2R : ∀ y y', i2 y (addInr y') = decide (y = y') := fun y y' => by
    dsimp only [i2]
    split
    · rename_i h; change addDim X + y'.1 < addDim X at h; omega
    · have hy : (⟨(addInr y').1 - addDim X, by change addDim X + y'.1 - addDim X < addDim Y; have := y'.2; omega⟩ : Fin (addDim Y)) = y' :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hy]
  refine ⟨{
    prod := {
      obj := P
      π₁ := p1
      π₂ := p2
      lift := fun f g w j =>
        if h : j.1 < addDim X then f w ⟨j.1, h⟩
        else g w ⟨j.1 - addDim X, by have hlt : j.1 < addDim X + addDim Y := (addDim_tensor X Y) ▸ j.2; omega⟩
      π₁_lift := fun f g => by
        funext w x
        apply Bool.eq_iff_iff.mpr
        rw [anyFin_addObj]
        simp only [Bool.and_eq_true, hp1L, hp1R, Bool.false_eq_true, and_false,
          exists_false, or_false, decide_eq_true_eq]
        constructor
        · rintro ⟨x', h1, rfl⟩
          split at h1
          · exact h1
          · exact absurd x'.2 ‹_›
        · intro hf
          refine ⟨x, ?_, rfl⟩
          split
          · exact hf
          · exact absurd x.2 ‹_›
      π₂_lift := fun f g => by
        funext w y
        apply Bool.eq_iff_iff.mpr
        rw [anyFin_addObj]
        simp only [Bool.and_eq_true, hp2L, hp2R, Bool.false_eq_true, and_false,
          exists_false, false_or, decide_eq_true_eq]
        constructor
        · rintro ⟨y', h1, rfl⟩
          split at h1
          · rename_i h; change addDim X + y'.1 < addDim X at h; omega
          · have hy : (⟨(addInr y').1 - addDim X, by change addDim X + y'.1 - addDim X < addDim Y; have := y'.2; omega⟩ : Fin (addDim Y)) = y' :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rwa [hy] at h1
        · intro hg
          refine ⟨y, ?_, rfl⟩
          split
          · rename_i h; change addDim X + y.1 < addDim X at h; omega
          · have hy : (⟨(addInr y).1 - addDim X, by change addDim X + y.1 - addDim X < addDim Y; have := y.2; omega⟩ : Fin (addDim Y)) = y :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rwa [hy]
      uniq := fun f g h h1 h2 => by
        funext w j
        rcases addSum_dichotomy j with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · split
          · rw [← h1]
            apply Bool.eq_iff_iff.mpr
            rw [anyFin_addObj]
            simp only [Bool.and_eq_true, hp1L, hp1R, Bool.false_eq_true, and_false,
              exists_false, or_false, decide_eq_true_eq]
            exact ⟨fun hh => ⟨x, hh, rfl⟩, fun ⟨x', hh, hx'⟩ => by have : x' = x := hx'; subst this; exact hh⟩
          · exact absurd x.2 ‹_›
        · split
          · rename_i hlt; change addDim X + y.1 < addDim X at hlt; omega
          · have hy : (⟨(addInr y).1 - addDim X, by change addDim X + y.1 - addDim X < addDim Y; have := y.2; omega⟩ : Fin (addDim Y)) = y :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rw [hy, ← h2]
            apply Bool.eq_iff_iff.mpr
            rw [anyFin_addObj]
            simp only [Bool.and_eq_true, hp2L, hp2R, Bool.false_eq_true, and_false,
              exists_false, false_or, decide_eq_true_eq]
            exact ⟨fun hh => ⟨y, hh, rfl⟩, fun ⟨y', hh, hy'⟩ => hy' ▸ hh⟩
    }
    coprod := {
      obj := P
      ι₁ := i1
      ι₂ := i2
      desc := fun f g i w =>
        if h : i.1 < addDim X then f ⟨i.1, h⟩ w
        else g ⟨i.1 - addDim X, by have hlt : i.1 < addDim X + addDim Y := (addDim_tensor X Y) ▸ i.2; omega⟩ w
      desc_ι₁ := fun f g => by
        funext x w
        apply Bool.eq_iff_iff.mpr
        rw [anyFin_addObj]
        simp only [Bool.and_eq_true, hi1L, hi1R, Bool.false_eq_true, false_and,
          exists_false, or_false, decide_eq_true_eq]
        constructor
        · rintro ⟨x', rfl, h1⟩
          split at h1
          · exact h1
          · exact absurd x.2 ‹_›
        · intro hf
          refine ⟨x, rfl, ?_⟩
          split
          · exact hf
          · exact absurd x.2 ‹_›
      desc_ι₂ := fun f g => by
        funext y w
        apply Bool.eq_iff_iff.mpr
        rw [anyFin_addObj]
        simp only [Bool.and_eq_true, hi2L, hi2R, Bool.false_eq_true, false_and,
          exists_false, false_or, decide_eq_true_eq]
        constructor
        · rintro ⟨y', rfl, h1⟩
          split at h1
          · rename_i h; change addDim X + y.1 < addDim X at h; omega
          · have hy : (⟨(addInr y).1 - addDim X, by change addDim X + y.1 - addDim X < addDim Y; have := y.2; omega⟩ : Fin (addDim Y)) = y :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rwa [hy] at h1
        · intro hg
          refine ⟨y, rfl, ?_⟩
          split
          · rename_i h; change addDim X + y.1 < addDim X at h; omega
          · have hy : (⟨(addInr y).1 - addDim X, by change addDim X + y.1 - addDim X < addDim Y; have := y.2; omega⟩ : Fin (addDim Y)) = y :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rwa [hy]
      uniq := fun f g h h1 h2 => by
        funext i w
        rcases addSum_dichotomy i with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · split
          · rw [← h1]
            apply Bool.eq_iff_iff.mpr
            rw [anyFin_addObj]
            simp only [Bool.and_eq_true, hi1L, hi1R, Bool.false_eq_true, false_and,
              exists_false, or_false, decide_eq_true_eq]
            exact ⟨fun hh => ⟨x, rfl, hh⟩, fun ⟨x', hx', hh⟩ => by have : x = x' := hx'; subst this; exact hh⟩
          · exact absurd x.2 ‹_›
        · split
          · rename_i hlt; change addDim X + y.1 < addDim X at hlt; omega
          · have hy : (⟨(addInr y).1 - addDim X, by change addDim X + y.1 - addDim X < addDim Y; have := y.2; omega⟩ : Fin (addDim Y)) = y :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rw [hy, ← h2]
            apply Bool.eq_iff_iff.mpr
            rw [anyFin_addObj]
            simp only [Bool.and_eq_true, hi2L, hi2R, Bool.false_eq_true, false_and,
              exists_false, false_or, decide_eq_true_eq]
            exact ⟨fun hh => ⟨y, rfl, hh⟩, fun ⟨y', hy', hh⟩ => hy' ▸ hh⟩
    }
    same_obj := rfl
    π₁_ι₁ := by
      funext x1 x2
      apply Bool.eq_iff_iff.mpr
      rw [anyFin_addObj]
      simp only [Bool.and_eq_true, hi1L, hi1R, hp1L, hp1R, Bool.false_eq_true,
        false_and, exists_false, or_false, decide_eq_true_eq]
      exact ⟨fun ⟨x, h1, h2⟩ => h1.trans h2, fun h => ⟨x1, rfl, h⟩⟩
    π₂_ι₂ := by
      funext y1 y2
      apply Bool.eq_iff_iff.mpr
      rw [anyFin_addObj]
      simp only [Bool.and_eq_true, hi2L, hi2R, hp2L, hp2R, Bool.false_eq_true,
        false_and, exists_false, false_or, decide_eq_true_eq]
      exact ⟨fun ⟨y, h1, h2⟩ => h1.trans h2, fun h => ⟨y1, rfl, h⟩⟩
    π₁_ι₂ := ⟨fun _ j => Fin.elim0 j, fun i _ => Fin.elim0 i, by
      funext y x
      apply Bool.eq_iff_iff.mpr
      rw [anyFin_addObj, anyFin_eq_true]
      simp only [Bool.and_eq_true, hi2L, hi2R, hp1L, hp1R, Bool.false_eq_true,
        false_and, and_false, exists_false, or_false, false_iff]
      rintro ⟨z, _⟩; exact Fin.elim0 z⟩
    π₂_ι₁ := ⟨fun _ j => Fin.elim0 j, fun i _ => Fin.elim0 i, by
      funext x y
      apply Bool.eq_iff_iff.mpr
      rw [anyFin_addObj, anyFin_eq_true]
      simp only [Bool.and_eq_true, hi1L, hi1R, hp2L, hp2R, Bool.false_eq_true,
        false_and, and_false, exists_false, or_false, false_iff]
      rintro ⟨z, _⟩; exact Fin.elim0 z⟩
  }⟩

/-- `Int(MatBoolAdd)` has NO terminal object: for any `T = (t⁺, t⁻)`,
    `Hom((1, 1), T) = Mat(1 + t⁻, t⁺ + 1)` has at least two morphisms (`false` and `true`). -/
theorem intCat_matBoolAdd_no_terminal : ¬ ∃ T : (IntCat MatBoolAdd).Obj, IsTerminal (IntCat MatBoolAdd) T := by
  rintro ⟨T, hT⟩
  let A : (IntCat MatBoolAdd).Obj := (addObjOf 1, addObjOf 1)
  rcases hT A with ⟨u, hu⟩
  have h1 := hu (fun _ _ => false)
  have h2 := hu (fun _ _ => true)
  have heq : (fun _ _ => false : (IntCat MatBoolAdd).Hom A T) = (fun _ _ => true) := h1.trans h2.symm
  have hpos1 : 0 < addDim (addTensorObj (addObjOf 1) T.2) := by
    rw [addDim_tensor, addDim_of]; omega
  have hpos2 : 0 < addDim (addTensorObj T.1 (addObjOf 1)) := by
    rw [addDim_tensor, addDim_of]; omega
  exact Bool.false_ne_true (congrFun (congrFun heq ⟨0, hpos1⟩) ⟨0, hpos2⟩)

theorem intCat_matBoolAdd_no_products : ¬ HasFiniteProducts (IntCat MatBoolAdd) :=
  fun h => intCat_matBoolAdd_no_terminal h.1

theorem intCat_matBoolAdd_no_coproducts : ¬ HasFiniteCoproducts (IntCat MatBoolAdd) :=
  fun h => intCat_matBoolAdd_no_products ((intCat_prod_iff_coprod MatBoolAdd).mpr h)

theorem intCat_matBoolAdd_no_biproducts : ¬ HasFiniteBiproducts (IntCat MatBoolAdd) :=
  fun h => intCat_matBoolAdd_no_coproducts ((intCat_coprod_iff_biprod MatBoolAdd).mpr h)

end NegativeWitness

end OMA.P_mo_514527

/-! ## Section 6: Final Assembly of `OMA.S_mo_514527.main` -/

theorem OMA.solution : type_of% @OMA.S_mo_514527.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C
    exact ⟨OMA.P_mo_514527.IntCat C,
      OMA.P_mo_514527.isIntCat_intCat C,
      OMA.P_mo_514527.intCat_prod_iff_coprod C,
      OMA.P_mo_514527.intCat_coprod_iff_biprod C,
      OMA.P_mo_514527.hasFiniteBiproducts_imp_isSemiAdditive (OMA.P_mo_514527.IntCat C)⟩
  · exact ⟨OMA.P_mo_514527.MatBoolMul,
      OMA.P_mo_514527.IntCat OMA.P_mo_514527.MatBoolMul,
      OMA.P_mo_514527.isIntCat_intCat OMA.P_mo_514527.MatBoolMul,
      OMA.P_mo_514527.matBoolMul_isNonThin,
      OMA.P_mo_514527.intCat_matBoolMul_isNonThin,
      OMA.P_mo_514527.intCat_matBoolMul_hasFiniteBiproducts⟩
  · exact ⟨OMA.P_mo_514527.MatBoolAdd,
      OMA.P_mo_514527.IntCat OMA.P_mo_514527.MatBoolAdd,
      OMA.P_mo_514527.isIntCat_intCat OMA.P_mo_514527.MatBoolAdd,
      OMA.P_mo_514527.matBoolAdd_isNonThin,
      OMA.P_mo_514527.matBoolAdd_hasFiniteBiproducts,
      OMA.P_mo_514527.intCat_matBoolAdd_no_terminal,
      OMA.P_mo_514527.intCat_matBoolAdd_no_products,
      OMA.P_mo_514527.intCat_matBoolAdd_no_coproducts,
      OMA.P_mo_514527.intCat_matBoolAdd_no_biproducts⟩
