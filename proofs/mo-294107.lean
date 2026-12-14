import OMAStatements.S_mo_294107
import Mathlib

open OMA.S_mo_294107

namespace OMA.P_mo_294107

universe u
variable {G H A B : Type u} [CommGroup G] [CommGroup H] [AddCommGroup A] [AddCommGroup B]

@[simp] lemma gOne (f : GrpHom G H) : f.toFun 1 = 1 := by
  apply mul_left_cancel (a := f.toFun 1)
  simpa using (f.map_mul 1 1).symm

@[simp] lemma gInv (f : GrpHom G H) (x : G) : f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← f.map_mul, mul_inv_cancel, gOne]

@[simp] lemma aZero (f : AddGrpHom A B) : f.toFun 0 = 0 := by
  apply add_left_cancel (a := f.toFun 0)
  simpa using (f.map_add 0 0).symm

@[simp] lemma aNeg (f : AddGrpHom A B) (x : A) : f.toFun (-x) = -(f.toFun x) := by
  apply eq_neg_of_add_eq_zero_right
  rw [← f.map_add, add_neg_cancel, aZero]

@[simp] lemma dOne (f : DLogHom G A) : f.toFun 1 = 0 := by
  apply add_left_cancel (a := f.toFun 1)
  simpa using (f.map_mul 1 1).symm

@[simp] lemma dInv (f : DLogHom G A) (x : G) : f.toFun x⁻¹ = -(f.toFun x) := by
  apply eq_neg_of_add_eq_zero_right
  rw [← f.map_mul, mul_inv_cancel, dOne]

variable (X : CechDLogData.{u})

def pc : Subgroup (∀ i j : X.I, X.U2 i j) where
  carrier := {g | ∀ i j k, (X.resU₁₂ i j k).toFun (g i j) * (X.resU₂₃ i j k).toFun (g j k) = (X.resU₁₃ i j k).toFun (g i k)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb i j k
    change _ = _
    simp only [Pi.mul_apply, GrpHom.map_mul]
    rw [mul_mul_mul_comm, ha i j k, hb i j k]
  inv_mem' := by
    intro a ha i j k
    simp only [Pi.inv_apply, gInv, ← mul_inv]
    rw [ha i j k]

instance pcGroup : CommGroup (MultCocycle X) := inferInstanceAs (CommGroup ↥(pc X))

def cc : Subgroup (MultCocycle X × Multiplicative (∀ i : X.I, X.Ω i)) where
  carrier := { c | ∀ i j, (X.resΩ₂ i j).toFun (c.2.toAdd j) + -((X.resΩ₁ i j).toFun (c.2.toAdd i)) = (X.dlog2 i j).toFun (c.1.val i j)}
  one_mem' := by
    intro i j
    change (X.resΩ₂ i j).toFun 0 + -(X.resΩ₁ i j).toFun 0 = (X.dlog2 i j).toFun 1
    simp
  mul_mem' := by
    intro a b ha hb i j
    change (X.resΩ₂ i j).toFun (a.2.toAdd j + b.2.toAdd j) + -((X.resΩ₁ i j).toFun (a.2.toAdd i + b.2.toAdd i)) = (X.dlog2 i j).toFun (a.1.val i j * b.1.val i j)
    rw [AddGrpHom.map_add, AddGrpHom.map_add, DLogHom.map_mul, ← ha i j, ← hb i j]
    abel
  inv_mem' := by
    intro a ha i j
    change (X.resΩ₂ i j).toFun (-a.2.toAdd j) + -((X.resΩ₁ i j).toFun (-a.2.toAdd i)) = (X.dlog2 i j).toFun (a.1.val i j)⁻¹
    rw [aNeg, aNeg, dInv, ← ha i j]
    abel

def ce : ConnCocycle X ≃ ↥(cc X) where
  toFun c := ⟨(c.g, Multiplicative.ofAdd c.ω), c.compat⟩
  invFun c := ⟨c.val.1, c.val.2.toAdd, c.property⟩
  left_inv := by intro c; cases c; rfl
  right_inv := by intro c; cases c; rfl

instance ccGroup : CommGroup (ConnCocycle X) := (ce X).commGroup

def pcCon : Con (MultCocycle X) where
  toSetoid := picSetoid X
  mul' := by
    rintro a b c d ⟨v, hv⟩ ⟨w, hw⟩
    refine ⟨fun i => v i * w i, fun i j => ?_⟩
    change b.val i j * d.val i j = ((X.resU₁ i j).toFun (v i * w i))⁻¹ * (a.val i j * c.val i j) * (X.resU₂ i j).toFun (v j * w j)
    rw [hv i j, hw i j, GrpHom.map_mul, GrpHom.map_mul]
    simp only [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

def ccCon : Con (ConnCocycle X) where
  toSetoid := lineConnSetoid X
  mul' := by
    rintro a b c d ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
    refine ⟨fun i => v i * w i, fun i j => ?_, fun i => ?_⟩
    · change b.g.val i j * d.g.val i j = ((X.resU₁ i j).toFun (v i * w i))⁻¹ * (a.g.val i j * c.g.val i j) * (X.resU₂ i j).toFun (v j * w j)
      rw [hv i j, hw i j, GrpHom.map_mul, GrpHom.map_mul]
      simp only [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    · change b.ω i + d.ω i = a.ω i + c.ω i + (X.dlog i).toFun (v i * w i)
      rw [hv' i, hw' i, DLogHom.map_mul]
      abel

lemma groups :
    ∃ (lc : AddCommGroup (LineConn X)) (pc' : AddCommGroup (Pic X)),
      (lc.zero = lineConnZero X) ∧ (pc'.zero = picOne X) ∧
      (∀ α β : H0Omega X, lc.add (iotaConn X α) (iotaConn X β) =
        iotaConn X ⟨fun i => α.val i + β.val i, fun i j => by
          rw [AddGrpHom.map_add, AddGrpHom.map_add, α.property i j, β.property i j]⟩) ∧
      (∀ x y : LineConn X, piPic X (lc.add x y) = pc'.add (piPic X x) (piPic X y)) := by
  refine ⟨inferInstanceAs (AddCommGroup (Additive (ccCon X).Quotient)),
    inferInstanceAs (AddCommGroup (Additive (pcCon X).Quotient)), rfl, rfl, ?_, ?_⟩
  · intro α β
    apply congrArg (Quotient.mk (lineConnSetoid X))
    apply (ce X).injective
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      exact one_mul 1
    · rfl
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => rfl

lemma sameG {a b g : G} (h : g = a⁻¹ * g * b) : a = b := by
  calc
    a = a * g * g⁻¹ := by group
    _ = a * (a⁻¹ * g * b) * g⁻¹ := by nth_rw 1 [h]
    _ = b := by simp [mul_assoc, mul_comm, mul_left_comm]

lemma eqUnits {α β : H0Omega X} (h : iotaConn X α = iotaConn X β) :
    ∃ v : H0Units X, ∀ i, β.val i = α.val i + (X.dlog i).toFun (v.val i) := by
  obtain ⟨v, hv, hv'⟩ := Quotient.exact h
  exact ⟨⟨v, fun i j => sameG (hv i j)⟩, hv'⟩

lemma firstExact (α : H0Omega X) :
    iotaConn X α = lineConnZero X ↔ ∃ v : H0Units X, h0DLog X v = α := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := eqUnits X h.symm
    exact ⟨v, Subtype.ext (funext fun i => by simpa [h0OmegaZero, h0DLog] using (hv i).symm)⟩
  · rintro ⟨v, rfl⟩
    symm
    apply Quotient.sound
    refine ⟨v.val, fun i j => ?_, fun i => ?_⟩
    · change (1 : X.U2 i j) = ((X.resU₁ i j).toFun (v.val i))⁻¹ * 1 * (X.resU₂ i j).toFun (v.val j)
      rw [v.property i j, mul_one, inv_mul_cancel]
    · exact (zero_add _).symm

def moveConn {g h : MultCocycle X} (ω : ConnOn X g) (v : ∀ i, X.U i)
    (hv : ∀ i j, h.val i j = ((X.resU₁ i j).toFun (v i))⁻¹ * g.val i j * (X.resU₂ i j).toFun (v j)) : ConnOn X h :=
  ⟨fun i => ω.val i + (X.dlog i).toFun (v i), fun i j => by
    rw [AddGrpHom.map_add, AddGrpHom.map_add, hv i j, DLogHom.map_mul, DLogHom.map_mul, dInv,
      X.dlog_res₁, X.dlog_res₂, ← ω.property i j]
    abel⟩

lemma fiberSurj (g : MultCocycle X) (y : { x : LineConn X // piPic X x = Quotient.mk (picSetoid X) g }) :
    ∃ a : ModuliConnOn X g, moduliToFiber X g a = y := by
  obtain ⟨x, hx⟩ := y
  induction x using Quotient.inductionOn with
  | _ c =>
    obtain ⟨v, hv⟩ := Quotient.exact hx
    let ω := moveConn X ⟨c.ω, c.compat⟩ v hv
    refine ⟨Quotient.mk (gaugeSetoid X g) ω, Subtype.ext ?_⟩
    symm
    exact Quotient.sound ⟨v, hv, fun i => rfl⟩

lemma secondExact (x : LineConn X) : piPic X x = picOne X ↔ ∃ α : H0Omega X, iotaConn X α = x := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := fiberSurj X (multCocycleOne X) ⟨x, hx⟩
    induction a using Quotient.inductionOn with
    | _ ω =>
      refine ⟨⟨ω.val, fun i j => ?_⟩, congrArg Subtype.val ha⟩
      have h := ω.property i j
      change (X.resΩ₂ i j).toFun (ω.val j) + -(X.resΩ₁ i j).toFun (ω.val i) = (X.dlog2 i j).toFun 1 at h
      rw [dOne] at h
      exact (eq_neg_of_add_eq_zero_left h).symm ▸ (neg_neg _).symm
  · rintro ⟨α, rfl⟩
    rfl

lemma hasConn (g : MultCocycle X) : Nonempty (ConnOn X g) ↔ atiyahClass X (Quotient.mk (picSetoid X) g) = h1OmegaZero X := by
  constructor
  · rintro ⟨ω⟩
    symm
    exact Quotient.sound ⟨ω.val, fun i j => by simpa [addCocycleZero] using (ω.property i j).symm⟩
  · intro h
    obtain ⟨ω, hω⟩ := Quotient.exact h.symm
    exact ⟨⟨ω, fun i j => by simpa [addCocycleZero] using (hω i j).symm⟩⟩

lemma thirdExact (L : Pic X) : atiyahClass X L = h1OmegaZero X ↔ ∃ x : LineConn X, piPic X x = L := by
  induction L using Quotient.inductionOn with
  | _ g =>
    rw [← hasConn]
    constructor
    · rintro ⟨ω⟩
      exact ⟨Quotient.mk (lineConnSetoid X) ⟨g, ω.val, ω.property⟩, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨a, _⟩ := fiberSurj X g ⟨x, hx⟩
      induction a using Quotient.inductionOn with
      | _ ω => exact ⟨ω⟩

lemma diffSwap {a b c d : A} (h : b + -a = d + -c) : c + -a = d + -b := by
  calc
    c + -a = (b + -a) + (c + -b) := by abel
    _ = (d + -c) + (c + -b) := by rw [h]
    _ = d + -b := by abel

lemma sumDiff (a b : A) : a = b + (a + -b) := by abel

lemma torsor (g : MultCocycle X) (ω₁ ω₂ : ConnOn X g) :
    ∃ α : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + α.val i) ∧
      ∀ β : H0Omega X, (∀ i, ω₂.val i = ω₁.val i + β.val i) → β = α := by
  refine ⟨⟨fun i => ω₂.val i + -ω₁.val i, fun i j => ?_⟩, fun i => ?_, ?_⟩
  · rw [AddGrpHom.map_add, AddGrpHom.map_add, aNeg, aNeg]
    exact diffSwap ((ω₁.property i j).trans (ω₂.property i j).symm)
  · change ω₂.val i = ω₁.val i + (ω₂.val i + -ω₁.val i)
    exact sumDiff (ω₂.val i) (ω₁.val i)
  · intro β h
    apply Subtype.ext
    funext i
    change β.val i = ω₂.val i + -ω₁.val i
    rw [h i]
    abel

lemma fiberInj (g : MultCocycle X) (a b : ModuliConnOn X g) (h : moduliToFiber X g a = moduliToFiber X g b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ v =>
    induction b using Quotient.inductionOn with
    | _ w =>
      obtain ⟨s, hs, hs'⟩ := Quotient.exact (congrArg Subtype.val h)
      exact Quotient.sound ⟨⟨s, fun i j => sameG (hs i j)⟩, hs'⟩

def exampleX : CechDLogData.{0} where
  I := PUnit
  U _ := PUnit
  U2 _ _ := Multiplicative Int
  U3 _ _ _ := PUnit
  Ω _ := PUnit
  Ω2 _ _ := Int
  Ω3 _ _ _ := PUnit
  instU _ := inferInstance
  instU2 _ _ := inferInstance
  instU3 _ _ _ := inferInstance
  instΩ _ := inferInstance
  instΩ2 _ _ := inferInstance
  instΩ3 _ _ _ := inferInstance
  resU₁ _ _ := ⟨fun _ => 1, by simp⟩
  resU₂ _ _ := ⟨fun _ => 1, by simp⟩
  resU₁₂ _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  resU₂₃ _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  resU₁₃ _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  resU_compat_1 := by intros; rfl
  resU_compat_2 := by intros; rfl
  resU_compat_3 := by intros; rfl
  resΩ₁ _ _ := ⟨fun _ => 0, by simp⟩
  resΩ₂ _ _ := ⟨fun _ => 0, by simp⟩
  resΩ₁₂ _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  resΩ₂₃ _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  resΩ₁₃ _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  resΩ_compat_1 := by intros; rfl
  resΩ_compat_2 := by intros; rfl
  resΩ_compat_3 := by intros; rfl
  dlog _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  dlog2 _ _ := ⟨Multiplicative.toAdd, by intros; rfl⟩
  dlog3 _ _ _ := ⟨fun _ => PUnit.unit, by intros; rfl⟩
  dlog_res₁ := by intros; rfl
  dlog_res₂ := by intros; rfl
  dlog_res₁₂ := by intros; rfl
  dlog_res₂₃ := by intros; rfl
  dlog_res₁₃ := by intros; rfl

def exG (l : Int) : MultCocycle exampleX := ⟨fun _ _ => Multiplicative.ofAdd l, by intros; rfl⟩

def exL (l : Int) : Pic exampleX := Quotient.mk (picSetoid exampleX) (exG l)

lemma exInj (a b : Int) (h : exL a = exL b) : a = b := by
  obtain ⟨v, hv⟩ := Quotient.exact h
  have hh := hv PUnit.unit PUnit.unit
  change Multiplicative.ofAdd b = (1 : Multiplicative Int)⁻¹ * Multiplicative.ofAdd a * (1 : Multiplicative Int) at hh
  simp only [inv_one, one_mul, mul_one] at hh
  exact congrArg Multiplicative.toAdd hh.symm

lemma exOmega (α : H0Omega exampleX) : α = h0OmegaZero exampleX := by
  apply Subtype.ext
  funext i
  exact @Subsingleton.elim PUnit inferInstance (α.val i) _

lemma exZero (c : LineConn exampleX) : c = lineConnZero exampleX := by
  induction c using Quotient.inductionOn with
  | _ c =>
    apply Quotient.sound
    refine ⟨fun _ => 1, fun i j => ?_, fun i => ?_⟩
    · have h := c.compat i j
      let t : Multiplicative Int := c.g.val i j
      change (0 : Int) + -0 = t.toAdd at h
      change (1 : Multiplicative Int) = (1 : Multiplicative Int)⁻¹ * t * (1 : Multiplicative Int)
      simp only [inv_one, one_mul, mul_one]
      have h' : (0 : Int) = t.toAdd := by simpa only [neg_zero, add_zero] using h
      exact congrArg Multiplicative.ofAdd h'
    · apply @Subsingleton.elim PUnit inferInstance

end OMA.P_mo_294107

open OMA.P_mo_294107

theorem OMA.solution : type_of% @OMA.S_mo_294107.main := by
  refine ⟨groups, fun X => ⟨firstExact X, secondExact X, thirdExact X⟩, ?_, ?_, ?_⟩
  · intro X h
    refine ⟨?_, secondExact X, fun L => (thirdExact X L).symm⟩
    intro α β hab
    obtain ⟨v, hv⟩ := eqUnits X hab
    apply Subtype.ext
    funext i
    have hz := congrArg (fun w : H0Omega X => w.val i) (h v)
    change (X.dlog i).toFun (v.val i) = 0 at hz
    simpa [hz] using (hv i).symm
  · exact fun X g => ⟨hasConn X g, torsor X g, fiberInj X g, fiberSurj X g⟩
  · refine ⟨exampleX, exL, exInj, ?_, exOmega, fun v => exOmega _, ?_, exZero, ?_⟩
    · intro P
      induction P using Quotient.inductionOn with
      | _ g =>
        refine ⟨(g.val PUnit.unit PUnit.unit).toAdd, congrArg (Quotient.mk (picSetoid exampleX)) ?_⟩
        apply Subtype.ext
        funext i j
        cases i; cases j; rfl
    · intro l
      constructor
      · rintro ⟨x, hx⟩
        rw [exZero x] at hx
        exact exInj _ _ hx.symm
      · rintro rfl
        exact ⟨lineConnZero exampleX, rfl⟩
    · intro h
      obtain ⟨ω⟩ := (hasConn exampleX (exG 1)).2 h
      have hh := ω.property PUnit.unit PUnit.unit
      change (0 : Int) + -0 = 1 at hh
      omega
