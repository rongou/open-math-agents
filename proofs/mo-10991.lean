import OMAStatements.S_mo_10991
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_10991

instance fact3' : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The field `ZMod 3`. -/
def k3 : FieldStruct where
  Carrier := ZMod 3
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  zero_ne_one := zero_ne_one

inductive Shp : Type
  | zero : Shp
  | one : Shp
  | sum : Shp → Shp → Shp
  | tens : Shp → Shp → Shp

abbrev Shp.Idx : Shp → Type
  | .zero => Empty
  | .one => Unit
  | .sum A B => A.Idx ⊕ B.Idx
  | .tens A B => A.Idx × B.Idx

instance Shp.ftIdx : (S : Shp) → Fintype S.Idx
  | .zero => (inferInstance : Fintype Empty)
  | .one => (inferInstance : Fintype Unit)
  | .sum A B => @instFintypeSum _ _ (Shp.ftIdx A) (Shp.ftIdx B)
  | .tens A B => @instFintypeProd _ _ (Shp.ftIdx A) (Shp.ftIdx B)

instance Shp.deIdx : (S : Shp) → DecidableEq S.Idx
  | .zero => (inferInstance : DecidableEq Empty)
  | .one => (inferInstance : DecidableEq Unit)
  | .sum A B => @instDecidableEqSum _ _ (Shp.deIdx A) (Shp.deIdx B)
  | .tens A B => @instDecidableEqProd _ _ (Shp.deIdx A) (Shp.deIdx B)

abbrev K3 := ZMod 3

abbrev Ob (L : Type) := Σ S : Shp, (S.Idx → L)

structure Mor {L : Type} (X Y : Ob L) : Type where
  m : Matrix Y.1.Idx X.1.Idx K3
  h : ∀ i j, m i j ≠ 0 → Y.2 i = X.2 j

section MorDefs

variable {L : Type}

theorem Mor.ext' {X Y : Ob L} {f g : Mor X Y} (h : f.m = g.m) : f = g := by
  cases f; cases g; cases h; rfl

def Mor.comp {X Y Z : Ob L} (g : Mor Y Z) (f : Mor X Y) : Mor X Z :=
  ⟨g.m * f.m, fun i k hne => by
    rw [Matrix.mul_apply] at hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (g.h i j (left_ne_zero_of_mul hj)).trans (f.h j k (right_ne_zero_of_mul hj))⟩

def Mor.id (X : Ob L) : Mor X X :=
  ⟨1, fun i j h => by
    rw [Matrix.one_apply] at h
    split_ifs at h with e
    · rw [e]
    · exact absurd rfl h⟩

def Mor.zero (X Y : Ob L) : Mor X Y := ⟨0, fun _ _ h => absurd rfl h⟩

def Mor.add {X Y : Ob L} (f g : Mor X Y) : Mor X Y :=
  ⟨f.m + g.m, fun i j h => by
    by_cases hf : f.m i j = 0
    · rw [Matrix.add_apply, hf, zero_add] at h
      exact g.h i j h
    · exact f.h i j hf⟩

def Mor.neg {X Y : Ob L} (f : Mor X Y) : Mor X Y :=
  ⟨-f.m, fun i j h => f.h i j (by simpa using h)⟩

def Mor.smul {X Y : Ob L} (c : K3) (f : Mor X Y) : Mor X Y :=
  ⟨c • f.m, fun i j h => f.h i j (by
    rw [Matrix.smul_apply, smul_eq_mul] at h
    exact right_ne_zero_of_mul h)⟩

theorem Mor.comp_m {X Y Z : Ob L} (g : Mor Y Z) (f : Mor X Y) : (Mor.comp g f).m = g.m * f.m := rfl
theorem Mor.id_m (X : Ob L) : (Mor.id X).m = 1 := rfl

end MorDefs

def linCat (L : Type) : KLinCat k3 where
  Obj := Ob L
  Hom := Mor
  id := Mor.id
  comp := Mor.comp
  id_comp := fun f => Mor.ext' (Matrix.one_mul f.m)
  comp_id := fun f => Mor.ext' (Matrix.mul_one f.m)
  assoc := fun h g f => Mor.ext' (Matrix.mul_assoc h.m g.m f.m)
  zero := Mor.zero
  add := Mor.add
  neg := Mor.neg
  smul := Mor.smul
  add_assoc := fun f g h => Mor.ext' (add_assoc f.m g.m h.m)
  add_comm := fun f g => Mor.ext' (add_comm f.m g.m)
  zero_add := fun f => Mor.ext' (zero_add f.m)
  add_left_neg := fun f => Mor.ext' (neg_add_cancel f.m)
  smul_add := fun c f g => Mor.ext' (smul_add (show K3 from c) f.m g.m)
  add_smul := fun c d f => Mor.ext' (add_smul (show K3 from c) (show K3 from d) f.m)
  smul_smul := fun c d f => Mor.ext' (mul_smul (show K3 from c) (show K3 from d) f.m)
  one_smul := fun f => Mor.ext' (one_smul K3 f.m)
  zero_smul := fun f => Mor.ext' (zero_smul K3 f.m)
  comp_add := fun g f₁ f₂ => Mor.ext' (Matrix.mul_add g.m f₁.m f₂.m)
  add_comp := fun g₁ g₂ f => Mor.ext' (Matrix.add_mul g₁.m g₂.m f.m)
  comp_smul := fun c g f => Mor.ext' (Matrix.mul_smul g.m (show K3 from c) f.m)
  smul_comp := fun c g f => Mor.ext' (Matrix.smul_mul (show K3 from c) g.m f.m)

/-! Permutation-with-weights matrices. -/

def Pm {α β : Type} [DecidableEq β] (e : α ≃ β) (w : α → K3) : Matrix β α K3 :=
  fun i j => if i = e j then w j else 0

theorem Pm_mul_Pm {α β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (e : β ≃ γ) (w : β → K3) (f : α ≃ β) (v : α → K3) :
    Pm e w * Pm f v = Pm (f.trans e) (fun j => w (f j) * v j) := by
  ext i j
  simp only [Matrix.mul_apply, Pm]
  rw [Finset.sum_eq_single (f j)]
  · split_ifs <;> simp_all
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem one_eq_Pm {α : Type} [DecidableEq α] :
    (1 : Matrix α α K3) = Pm (Equiv.refl α) (fun _ => 1) := by
  ext i j
  unfold Pm
  rw [Matrix.one_apply]
  split_ifs <;> simp_all

theorem kron_Pm {α β γ δ : Type} [DecidableEq β] [DecidableEq δ]
    (e : α ≃ β) (w : α → K3) (f : γ ≃ δ) (v : γ → K3) :
    Matrix.kroneckerMap (· * ·) (Pm e w) (Pm f v) =
      Pm (e.prodCongr f) (fun p => w p.1 * v p.2) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.kroneckerMap_apply, Pm, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem Pm_congr {α β : Type} {d1 d2 : DecidableEq β} {e1 e2 : α ≃ β} {w1 w2 : α → K3}
    (he : e1 = e2) (hw : ∀ j, w1 j = w2 j) : @Pm α β d1 e1 w1 = @Pm α β d2 e2 w2 := by
  subst he
  have : d1 = d2 := Subsingleton.elim _ _
  subst this
  have : w1 = w2 := funext hw
  subst this
  rfl

theorem Pm_mul_apply {α β γ : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (w : α → K3) (M : Matrix α γ K3) (i : β) (j : γ) :
    (Pm e w * M) i j = w (e.symm i) * M (e.symm i) j := by
  simp only [Matrix.mul_apply, Pm]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro b _ hb
    have : i ≠ e b := by
      intro h; apply hb; rw [h]; simp
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_Pm_apply {α β γ : Type} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (w : α → K3) (M : Matrix γ β K3) (i : γ) (j : α) :
    (M * Pm e w) i j = M i (e j) * w j := by
  simp only [Matrix.mul_apply, Pm]
  rw [Finset.sum_eq_single (e j)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

structure BiChar (L : Type) [AddCommGroup L] where
  β : L → L → K3
  left : ∀ a b c, β (a + b) c = β a c * β b c
  right : ∀ a b c, β a (b + c) = β a b * β a c
  sq : ∀ a b, β a b * β a b = 1
  zz : β 0 0 = 1
  negneg : ∀ a, β (-a) (-a) = β a a

section Mon

variable {L : Type} [AddCommGroup L]

abbrev tObj (X Y : Ob L) : Ob L := ⟨.tens X.1 Y.1, fun (p : X.1.Idx × Y.1.Idx) => X.2 p.1 + Y.2 p.2⟩
abbrev uObj : Ob L := ⟨.one, fun _ => 0⟩
abbrev dObj (X : Ob L) : Ob L := ⟨X.1, fun i => - X.2 i⟩

def tHom {X₁ Y₁ X₂ Y₂ : Ob L} (f : Mor X₁ Y₁) (g : Mor X₂ Y₂) : Mor (tObj X₁ X₂) (tObj Y₁ Y₂) :=
  ⟨Matrix.kroneckerMap (· * ·) f.m g.m, by
    rintro ⟨i1, i2⟩ ⟨j1, j2⟩ h
    simp only [Matrix.kroneckerMap_apply] at h
    show Y₁.2 i1 + Y₂.2 i2 = X₁.2 j1 + X₂.2 j2
    rw [f.h _ _ (left_ne_zero_of_mul h), g.h _ _ (right_ne_zero_of_mul h)]⟩

theorem tHom_m {X₁ Y₁ X₂ Y₂ : Ob L} (f : Mor X₁ Y₁) (g : Mor X₂ Y₂) :
    (tHom f g).m = Matrix.kroneckerMap (· * ·) f.m g.m := rfl

def pmor (X Y : Ob L) (e : X.1.Idx ≃ Y.1.Idx) (w : X.1.Idx → K3)
    (he : ∀ j, Y.2 (e j) = X.2 j) : Mor X Y :=
  ⟨Pm e w, by
    intro i j h
    unfold Pm at h
    split_ifs at h with hij
    · rw [hij, he]
    · exact absurd rfl h⟩

theorem pmor_m (X Y : Ob L) (e : X.1.Idx ≃ Y.1.Idx) (w : X.1.Idx → K3)
    (he : ∀ j, Y.2 (e j) = X.2 j) : (pmor X Y e w he).m = Pm e w := rfl

def pIso (X Y : Ob L) (e : X.1.Idx ≃ Y.1.Idx) (w : X.1.Idx → K3) (w' : Y.1.Idx → K3)
    (he : ∀ j, Y.2 (e j) = X.2 j) (hw : ∀ j, w' (e j) * w j = 1) : Iso (linCat L) X Y where
  hom := pmor X Y e w he
  inv := pmor Y X e.symm w' (fun i => by rw [← he (e.symm i)]; simp)
  hom_inv := Mor.ext' (by
    show Pm e.symm w' * Pm e w = 1
    rw [Pm_mul_Pm, one_eq_Pm]
    apply Pm_congr
    · simp
    · intro j; simp [hw])
  inv_hom := Mor.ext' (by
    show Pm e w * Pm e.symm w' = 1
    rw [Pm_mul_Pm, one_eq_Pm]
    apply Pm_congr
    · simp
    · intro j
      have := hw (e.symm j)
      simp only [Equiv.apply_symm_apply] at this
      simp [mul_comm, this])

theorem pIso_hom_m (X Y : Ob L) (e : X.1.Idx ≃ Y.1.Idx) (w : X.1.Idx → K3) (w' : Y.1.Idx → K3)
    (he : ∀ j, Y.2 (e j) = X.2 j) (hw : ∀ j, w' (e j) * w j = 1) :
    (pIso X Y e w w' he hw).hom.m = Pm e w := rfl

theorem pIso_inv_m (X Y : Ob L) (e : X.1.Idx ≃ Y.1.Idx) (w : X.1.Idx → K3) (w' : Y.1.Idx → K3)
    (he : ∀ j, Y.2 (e j) = X.2 j) (hw : ∀ j, w' (e j) * w j = 1) :
    (pIso X Y e w w' he hw).inv.m = Pm e.symm w' := rfl

theorem assoc_lab (X Y Z : Ob L) : ∀ j, (tObj X (tObj Y Z)).2 (Equiv.prodAssoc X.1.Idx Y.1.Idx Z.1.Idx j) = (tObj (tObj X Y) Z).2 j :=
  fun _ => (add_assoc _ _ _).symm

theorem leftU_lab (X : Ob L) : ∀ j, X.2 (Equiv.punitProd X.1.Idx j) = (tObj uObj X).2 j :=
  fun j => by show X.2 j.2 = 0 + X.2 j.2; rw [zero_add]

theorem rightU_lab (X : Ob L) : ∀ j, X.2 (Equiv.prodPUnit X.1.Idx j) = (tObj X uObj).2 j :=
  fun j => by show X.2 j.1 = X.2 j.1 + 0; rw [add_zero]

def assocI (X Y Z : Ob L) : Iso (linCat L) (tObj (tObj X Y) Z) (tObj X (tObj Y Z)) :=
  pIso _ _ (Equiv.prodAssoc X.1.Idx Y.1.Idx Z.1.Idx) (fun _ => 1) (fun _ => 1)
    (assoc_lab X Y Z) (fun _ => by simp)

def leftU (X : Ob L) : Iso (linCat L) (tObj uObj X) X :=
  pIso _ _ (Equiv.punitProd X.1.Idx) (fun _ => 1) (fun _ => 1) (leftU_lab X) (fun _ => by simp)

def rightU (X : Ob L) : Iso (linCat L) (tObj X uObj) X :=
  pIso _ _ (Equiv.prodPUnit X.1.Idx) (fun _ => 1) (fun _ => 1) (rightU_lab X) (fun _ => by simp)

def assocH (X Y Z : Ob L) : Mor (tObj (tObj X Y) Z) (tObj X (tObj Y Z)) :=
  pmor _ _ (Equiv.prodAssoc X.1.Idx Y.1.Idx Z.1.Idx) (fun _ => 1) (assoc_lab X Y Z)

def leftH (X : Ob L) : Mor (tObj uObj X) X :=
  pmor _ _ (Equiv.punitProd X.1.Idx) (fun _ => 1) (leftU_lab X)

def rightH (X : Ob L) : Mor (tObj X uObj) X :=
  pmor _ _ (Equiv.prodPUnit X.1.Idx) (fun _ => 1) (rightU_lab X)

theorem assocH_m (X Y Z : Ob L) :
    (assocH X Y Z).m = Pm (Equiv.prodAssoc X.1.Idx Y.1.Idx Z.1.Idx) (fun _ => 1) := rfl
theorem leftH_m (X : Ob L) : (leftH X).m = Pm (Equiv.punitProd X.1.Idx) (fun _ => 1) := rfl
theorem rightH_m (X : Ob L) : (rightH X).m = Pm (Equiv.prodPUnit X.1.Idx) (fun _ => 1) := rfl

def assocHi (X Y Z : Ob L) : Mor (tObj X (tObj Y Z)) (tObj (tObj X Y) Z) := (assocI X Y Z).inv
def leftHi (X : Ob L) : Mor X (tObj uObj X) := (leftU X).inv
def rightHi (X : Ob L) : Mor X (tObj X uObj) := (rightU X).inv

theorem assocHi_m (X Y Z : Ob L) :
    (assocHi X Y Z).m = Pm (Equiv.prodAssoc X.1.Idx Y.1.Idx Z.1.Idx).symm (fun _ => 1) := rfl
theorem leftHi_m (X : Ob L) : (leftHi X).m = Pm (Equiv.punitProd X.1.Idx).symm (fun _ => 1) := rfl
theorem rightHi_m (X : Ob L) : (rightHi X).m = Pm (Equiv.prodPUnit X.1.Idx).symm (fun _ => 1) :=
  rfl

theorem tensor_id' (X Y : Ob L) : tHom (Mor.id X) (Mor.id Y) = Mor.id (tObj X Y) := by
  apply Mor.ext'
  simp only [tHom_m, Mor.id_m]
  rw [one_eq_Pm, one_eq_Pm, one_eq_Pm, kron_Pm]
  exact Pm_congr (Equiv.ext fun _ => rfl) (fun _ => by simp)

theorem tensor_comp' {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Ob L}
    (g₁ : Mor Y₁ Z₁) (f₁ : Mor X₁ Y₁) (g₂ : Mor Y₂ Z₂) (f₂ : Mor X₂ Y₂) :
    tHom (Mor.comp g₁ f₁) (Mor.comp g₂ f₂) = Mor.comp (tHom g₁ g₂) (tHom f₁ f₂) := by
  apply Mor.ext'
  exact Matrix.mul_kronecker_mul g₁.m f₁.m g₂.m f₂.m

theorem assoc_nat' {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Ob L} (f₁ : Mor X₁ Y₁) (f₂ : Mor X₂ Y₂) (f₃ : Mor X₃ Y₃) :
    Mor.comp (assocH Y₁ Y₂ Y₃) (tHom (tHom f₁ f₂) f₃) =
      Mor.comp (tHom f₁ (tHom f₂ f₃)) (assocH X₁ X₂ X₃) := by
  apply Mor.ext'
  simp only [assocH_m, Mor.comp_m, tHom_m]
  ext ⟨i1, i2, i3⟩ ⟨⟨j1, j2⟩, j3⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp only [Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply]
  ring

theorem leftU_nat' {X Y : Ob L} (f : Mor X Y) :
    Mor.comp (leftH Y) (tHom (Mor.id uObj) f) = Mor.comp f (leftH X) := by
  apply Mor.ext'
  simp only [leftH_m, Mor.comp_m, tHom_m, Mor.id_m]
  ext i ⟨u, j⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [Matrix.one_apply]

theorem rightU_nat' {X Y : Ob L} (f : Mor X Y) :
    Mor.comp (rightH Y) (tHom f (Mor.id uObj)) = Mor.comp f (rightH X) := by
  apply Mor.ext'
  simp only [rightH_m, Mor.comp_m, tHom_m, Mor.id_m]
  ext i ⟨j, u⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [Matrix.one_apply]

theorem pentagon' (W X Y Z : Ob L) :
    Mor.comp (assocH W X (tObj Y Z)) (assocH (tObj W X) Y Z) =
      Mor.comp (tHom (Mor.id W) (assocH X Y Z))
        (Mor.comp (assocH W (tObj X Y) Z) (tHom (assocH W X Y) (Mor.id Z))) := by
  apply Mor.ext'
  simp only [assocH_m, Mor.comp_m, tHom_m, Mor.id_m]
  rw [one_eq_Pm, one_eq_Pm, kron_Pm, kron_Pm, Pm_mul_Pm, Pm_mul_Pm, Pm_mul_Pm]
  exact Pm_congr (Equiv.ext fun _ => rfl) (fun _ => by simp)

theorem triangle' (X Y : Ob L) :
    Mor.comp (tHom (Mor.id X) (leftH Y)) (assocH X uObj Y) =
      tHom (rightH X) (Mor.id Y) := by
  apply Mor.ext'
  simp only [assocH_m, leftH_m, rightH_m, Mor.comp_m, tHom_m, Mor.id_m]
  rw [one_eq_Pm, one_eq_Pm, kron_Pm, kron_Pm, Pm_mul_Pm]
  exact Pm_congr (Equiv.ext fun _ => rfl) (fun _ => by simp)

end Mon

section Rib

variable {L : Type} [AddCommGroup L] (B : BiChar L)

theorem braid_lab (X Y : Ob L) :
    ∀ j, (tObj Y X).2 (Equiv.prodComm X.1.Idx Y.1.Idx j) = (tObj X Y).2 j :=
  fun _ => add_comm _ _

def braidI (X Y : Ob L) : Iso (linCat L) (tObj X Y) (tObj Y X) :=
  pIso _ _ (Equiv.prodComm X.1.Idx Y.1.Idx) (fun p => B.β (X.2 p.1) (Y.2 p.2))
    (fun q => B.β (X.2 q.2) (Y.2 q.1)) (braid_lab X Y) (fun j => B.sq _ _)

def braidH (X Y : Ob L) : Mor (tObj X Y) (tObj Y X) :=
  pmor _ _ (Equiv.prodComm X.1.Idx Y.1.Idx) (fun p => B.β (X.2 p.1) (Y.2 p.2)) (braid_lab X Y)

theorem braidH_m (X Y : Ob L) : (braidH B X Y).m =
    Pm (Equiv.prodComm X.1.Idx Y.1.Idx) (fun p => B.β (X.2 p.1) (Y.2 p.2)) := rfl

def twistI (X : Ob L) : Iso (linCat L) X X :=
  pIso _ _ (Equiv.refl X.1.Idx) (fun i => B.β (X.2 i) (X.2 i)) (fun i => B.β (X.2 i) (X.2 i))
    (fun _ => rfl) (fun j => B.sq _ _)

def twistH (X : Ob L) : Mor X X :=
  pmor _ _ (Equiv.refl X.1.Idx) (fun i => B.β (X.2 i) (X.2 i)) (fun _ => rfl)

theorem twistH_m (X : Ob L) : (twistH B X).m =
    Pm (Equiv.refl X.1.Idx) (fun i => B.β (X.2 i) (X.2 i)) := rfl

def ev (X : Ob L) : Mor (tObj (dObj X) X) uObj :=
  ⟨fun _ (p : X.1.Idx × X.1.Idx) => if p.1 = p.2 then 1 else 0, by
    rintro u ⟨a, b⟩ h
    show (0 : L) = -X.2 a + X.2 b
    by_cases hab : a = b
    · rw [hab, neg_add_cancel]
    · simp [hab] at h⟩

def coev (X : Ob L) : Mor uObj (tObj X (dObj X)) :=
  ⟨fun (p : X.1.Idx × X.1.Idx) _ => if p.1 = p.2 then 1 else 0, by
    rintro ⟨a, b⟩ u h
    show X.2 a + -X.2 b = 0
    by_cases hab : a = b
    · rw [hab, add_neg_cancel]
    · simp [hab] at h⟩

theorem braid_nat' {X₁ Y₁ X₂ Y₂ : Ob L} (f : Mor X₁ Y₁) (g : Mor X₂ Y₂) :
    Mor.comp (braidH B Y₁ Y₂) (tHom f g) = Mor.comp (tHom g f) (braidH B X₁ X₂) := by
  apply Mor.ext'
  simp only [braidH_m, Mor.comp_m, tHom_m]
  ext ⟨i2, i1⟩ ⟨j1, j2⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp only [Matrix.kroneckerMap_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
  by_cases hf : f.m i1 j1 = 0
  · simp [hf]
  by_cases hg : g.m i2 j2 = 0
  · simp [hg]
  rw [f.h _ _ hf, g.h _ _ hg]
  ring

theorem hexL' (X Y Z : Ob L) :
    Mor.comp (assocH Y Z X) (Mor.comp (braidH B X (tObj Y Z)) (assocH X Y Z)) =
      Mor.comp (tHom (Mor.id Y) (braidH B X Z))
        (Mor.comp (assocH Y X Z) (tHom (braidH B X Y) (Mor.id Z))) := by
  apply Mor.ext'
  simp only [assocH_m, braidH_m, Mor.comp_m, tHom_m, Mor.id_m]
  rw [one_eq_Pm, one_eq_Pm, kron_Pm, kron_Pm, Pm_mul_Pm, Pm_mul_Pm, Pm_mul_Pm, Pm_mul_Pm]
  refine Pm_congr (Equiv.ext fun _ => rfl) (fun _ => ?_)
  simp [B.right, mul_comm]

theorem hexR' (X Y Z : Ob L) :
    Mor.comp (assocHi Z X Y) (Mor.comp (braidH B (tObj X Y) Z) (assocHi X Y Z)) =
      Mor.comp (tHom (braidH B X Z) (Mor.id Y))
        (Mor.comp (assocHi X Z Y) (tHom (Mor.id X) (braidH B Y Z))) := by
  apply Mor.ext'
  simp only [assocHi_m, braidH_m, Mor.comp_m, tHom_m, Mor.id_m]
  rw [one_eq_Pm, one_eq_Pm, kron_Pm, kron_Pm, Pm_mul_Pm, Pm_mul_Pm, Pm_mul_Pm, Pm_mul_Pm]
  refine Pm_congr (Equiv.ext fun _ => rfl) (fun _ => ?_)
  simp [B.left, mul_comm]

theorem twist_nat' {X Y : Ob L} (f : Mor X Y) :
    Mor.comp (twistH B Y) f = Mor.comp f (twistH B X) := by
  apply Mor.ext'
  simp only [twistH_m, Mor.comp_m]
  ext i j
  rw [Pm_mul_apply, mul_Pm_apply]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  by_cases hf : f.m i j = 0
  · simp [hf]
  rw [f.h _ _ hf]
  ring

theorem twist_unit' : twistH B (uObj : Ob L) = Mor.id uObj := by
  apply Mor.ext'
  simp only [twistH_m, Mor.id_m]
  rw [one_eq_Pm]
  exact Pm_congr rfl (fun _ => B.zz)

theorem twist_tensor' (X Y : Ob L) :
    twistH B (tObj X Y) =
      Mor.comp (tHom (twistH B X) (twistH B Y)) (Mor.comp (braidH B Y X) (braidH B X Y)) := by
  apply Mor.ext'
  simp only [twistH_m, braidH_m, Mor.comp_m, tHom_m]
  rw [kron_Pm, Pm_mul_Pm, Pm_mul_Pm]
  refine Pm_congr (Equiv.ext fun _ => rfl) (fun _ => ?_)
  simp [B.left, B.right]
  ring

theorem twist_dual' (X : Ob L) :
    Mor.comp (ev X) (tHom (twistH B (dObj X)) (Mor.id X)) =
      Mor.comp (ev X) (tHom (Mor.id (dObj X)) (twistH B X)) := by
  apply Mor.ext'
  simp only [twistH_m, Mor.comp_m, tHom_m, Mor.id_m]
  rw [one_eq_Pm, kron_Pm, kron_Pm]
  ext u ⟨a, b⟩
  rw [mul_Pm_apply, mul_Pm_apply]
  simp only [ev, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
  by_cases hab : a = b
  · subst hab
    simp [B.negneg]
  · simp [hab]

theorem snakeL' (X : Ob L) :
    Mor.comp (leftH (dObj X)) (Mor.comp (tHom (ev X) (Mor.id (dObj X)))
      (Mor.comp (assocHi (dObj X) X (dObj X))
        (Mor.comp (tHom (Mor.id (dObj X)) (coev X)) (rightHi (dObj X))))) = Mor.id (dObj X) := by
  apply Mor.ext'
  simp only [leftH_m, assocHi_m, rightHi_m, Mor.comp_m, tHom_m, Mor.id_m]
  ext i j
  rw [Pm_mul_apply, Matrix.mul_apply]
  simp only [Pm_mul_apply, mul_Pm_apply]
  simp only [Fintype.sum_prod_type, ev, coev, Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

theorem snakeR' (X : Ob L) :
    Mor.comp (rightH X) (Mor.comp (tHom (Mor.id X) (ev X))
      (Mor.comp (assocH X (dObj X) X)
        (Mor.comp (tHom (coev X) (Mor.id X)) (leftHi X)))) = Mor.id X := by
  apply Mor.ext'
  simp only [rightH_m, assocH_m, leftHi_m, Mor.comp_m, tHom_m, Mor.id_m]
  ext i j
  rw [Pm_mul_apply, Matrix.mul_apply]
  simp only [Pm_mul_apply, mul_Pm_apply]
  simp only [Fintype.sum_prod_type, ev, coev, Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

end Rib

def monCat (L : Type) [AddCommGroup L] : MonoidalKLinCat k3 where
  toKLinCat := linCat L
  unit := uObj
  tensorObj := tObj
  tensorHom := tHom
  tensor_id := tensor_id'
  tensor_comp := tensor_comp'
  tensor_add_left := fun f₁ g₁ f₂ => Mor.ext' (Matrix.add_kronecker f₁.m g₁.m f₂.m)
  tensor_add_right := fun f₁ f₂ g₂ => Mor.ext' (Matrix.kronecker_add f₁.m f₂.m g₂.m)
  tensor_smul_left := fun c f₁ f₂ => Mor.ext' (Matrix.smul_kronecker (show K3 from c) f₁.m f₂.m)
  tensor_smul_right := fun c f₁ f₂ => Mor.ext' (Matrix.kronecker_smul (show K3 from c) f₁.m f₂.m)
  assocIso := assocI
  leftUnitor := leftU
  rightUnitor := rightU
  assoc_natural := assoc_nat'
  leftUnitor_natural := leftU_nat'
  rightUnitor_natural := rightU_nat'
  pentagon := pentagon'
  triangle := triangle'

def braidCat (L : Type) [AddCommGroup L] (B : BiChar L) : BraidedKLinCat k3 where
  toMonoidalKLinCat := monCat L
  braid := braidI B
  braid_natural := braid_nat' B
  hexagon_left := hexL' B
  hexagon_right := hexR' B

def ribCat (L : Type) [AddCommGroup L] (B : BiChar L) : RibbonKLinCat k3 where
  toBraidedKLinCat := braidCat L B
  dual := dObj
  ev := ev
  coev := coev
  snake_left := snakeL'
  snake_right := snakeR'
  twist := twistI B
  twist_natural := twist_nat' B
  twist_unit := twist_unit' B
  twist_tensor := twist_tensor' B
  twist_dual := twist_dual' B

section ProdCat

variable {k : FieldStruct} (C D : RibbonKLinCat k)

def prodLin : KLinCat k where
  Obj := C.Obj × D.Obj
  Hom X Y := C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id X := (C.id X.1, D.id X.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  assoc h g f := Prod.ext (C.assoc h.1 g.1 f.1) (D.assoc h.2 g.2 f.2)
  zero X Y := (C.zero X.1 Y.1, D.zero X.2 Y.2)
  add f g := (C.add f.1 g.1, D.add f.2 g.2)
  neg f := (C.neg f.1, D.neg f.2)
  smul c f := (C.smul c f.1, D.smul c f.2)
  add_assoc f g h := Prod.ext (C.add_assoc f.1 g.1 h.1) (D.add_assoc f.2 g.2 h.2)
  add_comm f g := Prod.ext (C.add_comm f.1 g.1) (D.add_comm f.2 g.2)
  zero_add f := Prod.ext (C.zero_add f.1) (D.zero_add f.2)
  add_left_neg f := Prod.ext (C.add_left_neg f.1) (D.add_left_neg f.2)
  smul_add c f g := Prod.ext (C.smul_add c f.1 g.1) (D.smul_add c f.2 g.2)
  add_smul c d f := Prod.ext (C.add_smul c d f.1) (D.add_smul c d f.2)
  smul_smul c d f := Prod.ext (C.smul_smul c d f.1) (D.smul_smul c d f.2)
  one_smul f := Prod.ext (C.one_smul f.1) (D.one_smul f.2)
  zero_smul f := Prod.ext (C.zero_smul f.1) (D.zero_smul f.2)
  comp_add g f₁ f₂ := Prod.ext (C.comp_add g.1 f₁.1 f₂.1) (D.comp_add g.2 f₁.2 f₂.2)
  add_comp g₁ g₂ f := Prod.ext (C.add_comp g₁.1 g₂.1 f.1) (D.add_comp g₁.2 g₂.2 f.2)
  comp_smul c g f := Prod.ext (C.comp_smul c g.1 f.1) (D.comp_smul c g.2 f.2)
  smul_comp c g f := Prod.ext (C.smul_comp c g.1 f.1) (D.smul_comp c g.2 f.2)

def isoP {X Y : C.Obj} {X' Y' : D.Obj} (i : Iso C.toKLinCat X Y) (j : Iso D.toKLinCat X' Y') :
    Iso (prodLin C D) (X, X') (Y, Y') where
  hom := (i.hom, j.hom)
  inv := (i.inv, j.inv)
  hom_inv := Prod.ext i.hom_inv j.hom_inv
  inv_hom := Prod.ext i.inv_hom j.inv_hom

def prodMon : MonoidalKLinCat k where
  toKLinCat := prodLin C D
  unit := (C.unit, D.unit)
  tensorObj X Y := (C.tensorObj X.1 Y.1, D.tensorObj X.2 Y.2)
  tensorHom f g := (C.tensorHom f.1 g.1, D.tensorHom f.2 g.2)
  tensor_id X Y := Prod.ext (C.tensor_id X.1 Y.1) (D.tensor_id X.2 Y.2)
  tensor_comp g₁ f₁ g₂ f₂ := Prod.ext (C.tensor_comp g₁.1 f₁.1 g₂.1 f₂.1)
    (D.tensor_comp g₁.2 f₁.2 g₂.2 f₂.2)
  tensor_add_left f₁ g₁ f₂ := Prod.ext (C.tensor_add_left f₁.1 g₁.1 f₂.1)
    (D.tensor_add_left f₁.2 g₁.2 f₂.2)
  tensor_add_right f₁ f₂ g₂ := Prod.ext (C.tensor_add_right f₁.1 f₂.1 g₂.1)
    (D.tensor_add_right f₁.2 f₂.2 g₂.2)
  tensor_smul_left c f₁ f₂ := Prod.ext (C.tensor_smul_left c f₁.1 f₂.1)
    (D.tensor_smul_left c f₁.2 f₂.2)
  tensor_smul_right c f₁ f₂ := Prod.ext (C.tensor_smul_right c f₁.1 f₂.1)
    (D.tensor_smul_right c f₁.2 f₂.2)
  assocIso X Y Z := isoP C D (C.assocIso X.1 Y.1 Z.1) (D.assocIso X.2 Y.2 Z.2)
  leftUnitor X := isoP C D (C.leftUnitor X.1) (D.leftUnitor X.2)
  rightUnitor X := isoP C D (C.rightUnitor X.1) (D.rightUnitor X.2)
  assoc_natural f₁ f₂ f₃ := Prod.ext (C.assoc_natural f₁.1 f₂.1 f₃.1)
    (D.assoc_natural f₁.2 f₂.2 f₃.2)
  leftUnitor_natural f := Prod.ext (C.leftUnitor_natural f.1) (D.leftUnitor_natural f.2)
  rightUnitor_natural f := Prod.ext (C.rightUnitor_natural f.1) (D.rightUnitor_natural f.2)
  pentagon W X Y Z := Prod.ext (C.pentagon W.1 X.1 Y.1 Z.1) (D.pentagon W.2 X.2 Y.2 Z.2)
  triangle X Y := Prod.ext (C.triangle X.1 Y.1) (D.triangle X.2 Y.2)

def prodBr : BraidedKLinCat k where
  toMonoidalKLinCat := prodMon C D
  braid X Y := isoP C D (C.braid X.1 Y.1) (D.braid X.2 Y.2)
  braid_natural f g := Prod.ext (C.braid_natural f.1 g.1) (D.braid_natural f.2 g.2)
  hexagon_left X Y Z := Prod.ext (C.hexagon_left X.1 Y.1 Z.1) (D.hexagon_left X.2 Y.2 Z.2)
  hexagon_right X Y Z := Prod.ext (C.hexagon_right X.1 Y.1 Z.1) (D.hexagon_right X.2 Y.2 Z.2)

def prodRib : RibbonKLinCat k where
  toBraidedKLinCat := prodBr C D
  dual X := (C.dual X.1, D.dual X.2)
  ev X := (C.ev X.1, D.ev X.2)
  coev X := (C.coev X.1, D.coev X.2)
  snake_left X := Prod.ext (C.snake_left X.1) (D.snake_left X.2)
  snake_right X := Prod.ext (C.snake_right X.1) (D.snake_right X.2)
  twist X := isoP C D (C.twist X.1) (D.twist X.2)
  twist_natural f := Prod.ext (C.twist_natural f.1) (D.twist_natural f.2)
  twist_unit := Prod.ext C.twist_unit D.twist_unit
  twist_tensor X Y := Prod.ext (C.twist_tensor X.1 Y.1) (D.twist_tensor X.2 Y.2)
  twist_dual X := Prod.ext (C.twist_dual X.1) (D.twist_dual X.2)

def idIso' (E : KLinCat k) (X : E.Obj) : Iso E X X where
  hom := E.id X
  inv := E.id X
  hom_inv := E.id_comp _
  inv_hom := E.id_comp _

def proj1 : RibbonFunctor (prodRib C D) C where
  obj := Prod.fst
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  muUnit := idIso' C.toKLinCat C.unit
  mu X Y := idIso' C.toKLinCat (C.tensorObj X.1 Y.1)
  mu_natural f g := by
    show C.comp (C.id _) (C.tensorHom f.1 g.1) = C.comp (C.tensorHom f.1 g.1) (C.id _)
    rw [C.id_comp, C.comp_id]
  mu_assoc X Y Z := by
    show C.comp (C.assocIso X.1 Y.1 Z.1).hom (C.comp (C.id _) (C.tensorHom (C.id _) (C.id _))) =
      C.comp (C.id _) (C.comp (C.tensorHom (C.id _) (C.id _)) (C.assocIso X.1 Y.1 Z.1).hom)
    rw [C.tensor_id, C.tensor_id, C.id_comp, C.comp_id, C.id_comp, C.id_comp]
  mu_leftUnitor X := by
    show C.comp (C.leftUnitor X.1).hom (C.comp (C.id _) (C.tensorHom (C.id _) (C.id _))) =
      (C.leftUnitor X.1).hom
    rw [C.tensor_id, C.id_comp, C.comp_id]
  mu_rightUnitor X := by
    show C.comp (C.rightUnitor X.1).hom (C.comp (C.id _) (C.tensorHom (C.id _) (C.id _))) =
      (C.rightUnitor X.1).hom
    rw [C.tensor_id, C.id_comp, C.comp_id]
  map_braid X Y := by
    show C.comp (C.braid X.1 Y.1).hom (C.id _) = C.comp (C.id _) (C.braid X.1 Y.1).hom
    rw [C.id_comp, C.comp_id]
  map_twist _ := rfl

def proj2 : RibbonFunctor (prodRib C D) D where
  obj := Prod.snd
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  muUnit := idIso' D.toKLinCat D.unit
  mu X Y := idIso' D.toKLinCat (D.tensorObj X.2 Y.2)
  mu_natural f g := by
    show D.comp (D.id _) (D.tensorHom f.2 g.2) = D.comp (D.tensorHom f.2 g.2) (D.id _)
    rw [D.id_comp, D.comp_id]
  mu_assoc X Y Z := by
    show D.comp (D.assocIso X.2 Y.2 Z.2).hom (D.comp (D.id _) (D.tensorHom (D.id _) (D.id _))) =
      D.comp (D.id _) (D.comp (D.tensorHom (D.id _) (D.id _)) (D.assocIso X.2 Y.2 Z.2).hom)
    rw [D.tensor_id, D.tensor_id, D.id_comp, D.comp_id, D.id_comp, D.id_comp]
  mu_leftUnitor X := by
    show D.comp (D.leftUnitor X.2).hom (D.comp (D.id _) (D.tensorHom (D.id _) (D.id _))) =
      (D.leftUnitor X.2).hom
    rw [D.tensor_id, D.id_comp, D.comp_id]
  mu_rightUnitor X := by
    show D.comp (D.rightUnitor X.2).hom (D.comp (D.id _) (D.tensorHom (D.id _) (D.id _))) =
      (D.rightUnitor X.2).hom
    rw [D.tensor_id, D.id_comp, D.comp_id]
  map_braid X Y := by
    show D.comp (D.braid X.2 Y.2).hom (D.id _) = D.comp (D.id _) (D.braid X.2 Y.2).hom
    rw [D.id_comp, D.comp_id]
  map_twist _ := rfl

theorem proj1_dom : IsDominant (proj1 C D) := fun Y =>
  ⟨(Y, D.unit), C.id Y, C.id Y, C.id_comp _⟩

theorem proj2_dom : IsDominant (proj2 C D) := fun Y =>
  ⟨(C.unit, Y), D.id Y, D.id Y, D.id_comp _⟩

end ProdCat

section Generic

variable {k : FieldStruct} (E : KLinCat k)

theorem comp_zero' {X Y Z : E.Obj} (g : E.Hom Y Z) : E.comp g (E.zero X Y) = E.zero X Z := by
  rw [← E.zero_smul (E.zero X Y), E.comp_smul, E.zero_smul]

theorem zero_comp' {X Y Z : E.Obj} (f : E.Hom X Y) : E.comp (E.zero Y Z) f = E.zero X Z := by
  rw [← E.zero_smul (E.zero Y Z), E.smul_comp, E.zero_smul]

theorem add_zero' {X Y : E.Obj} (f : E.Hom X Y) : E.add f (E.zero X Y) = f := by
  rw [E.add_comm, E.zero_add]

theorem fsf_iso (l : List E.Obj) (Z : E.Obj) (hZ : IsZeroObj E Z) {X Y : E.Obj}
    (hY : FiniteSumFrom E l Y) (i : Iso E X Y) : FiniteSumFrom E l X := by
  cases hY with
  | zero Z' hZ' =>
    refine FiniteSumFrom.zero X (fun W => ⟨fun f => ?_, fun g => ?_⟩)
    · rw [← E.comp_id f, ← i.hom_inv, ← E.assoc, (hZ' W).1 (E.comp f i.inv), zero_comp']
    · rw [← E.id_comp g, ← i.hom_inv, E.assoc, (hZ' W).2 (E.comp i.hom g), comp_zero']
  | single _ hS =>
    let ds : DirectSum E Y Z :=
      { sum := X
        inl := i.inv
        inr := E.zero Z X
        fst := i.hom
        snd := E.zero X Z
        fst_inl := i.inv_hom
        snd_inr := by rw [comp_zero']; exact ((hZ Z).1 _).symm
        fst_inr := comp_zero' E _
        snd_inl := zero_comp' E _
        inl_fst_add_inr_snd := by rw [comp_zero', add_zero', i.hom_inv] }
    exact FiniteSumFrom.sum ds (FiniteSumFrom.single Y hS) (FiniteSumFrom.zero Z hZ)
  | sum ds hA hB =>
    let ds' : DirectSum E _ _ :=
      { sum := X
        inl := E.comp i.inv ds.inl
        inr := E.comp i.inv ds.inr
        fst := E.comp ds.fst i.hom
        snd := E.comp ds.snd i.hom
        fst_inl := by
          rw [E.assoc, ← E.assoc i.hom, i.inv_hom, E.id_comp, ds.fst_inl]
        snd_inr := by
          rw [E.assoc, ← E.assoc i.hom, i.inv_hom, E.id_comp, ds.snd_inr]
        fst_inr := by
          rw [E.assoc, ← E.assoc i.hom, i.inv_hom, E.id_comp, ds.fst_inr]
        snd_inl := by
          rw [E.assoc, ← E.assoc i.hom, i.inv_hom, E.id_comp, ds.snd_inl]
        inl_fst_add_inr_snd := by
          rw [E.assoc, E.assoc, ← E.assoc ds.inl, ← E.assoc ds.inr, ← E.comp_add, ← E.add_comp,
            ds.inl_fst_add_inr_snd, E.id_comp, i.hom_inv] }
    exact FiniteSumFrom.sum ds' hA hB

theorem retract_conj {A B A' B' : E.Obj} (u : Iso E A' A) (v : Iso E B' B)
    (i : E.Hom A' B') (p : E.Hom B' A') (h : E.comp p i = E.id A') : IsRetract E A B := by
  refine ⟨E.comp v.hom (E.comp i u.inv), E.comp u.hom (E.comp p v.inv), ?_⟩
  rw [E.assoc, E.assoc, ← E.assoc v.inv, v.hom_inv, E.id_comp, ← E.assoc p, h, E.id_comp,
    u.inv_hom]

end Generic

section MTCproof

variable {L : Type} [AddCommGroup L]

abbrev leafO (a : L) : Ob L := ⟨Shp.one, fun _ => a⟩
abbrev zeroO : Ob L := ⟨Shp.zero, fun i => Empty.elim i⟩

theorem isZero_of_empty (X : Ob L) (h : IsEmpty X.1.Idx) : IsZeroObj (linCat L) X := by
  intro W
  refine ⟨fun f => Mor.ext' ?_, fun g => Mor.ext' ?_⟩
  · ext i j; exact (h.false j).elim
  · ext i j; exact (h.false i).elim

theorem leaf_simple (a : L) : IsSimple (linCat L) (leafO a) := by
  refine ⟨fun h => ?_, fun f => ⟨f.m () (), Mor.ext' ?_⟩⟩
  · have h2 : (1 : Matrix Unit Unit K3) () () = (0 : Matrix Unit Unit K3) () () :=
      congrArg (fun g : Mor (leafO a) (leafO a) => g.m () ()) h
    simp at h2
  · ext i j
    cases i; cases j
    show f.m () () = f.m () () • (1 : Matrix Unit Unit K3) () ()
    simp

theorem leaf_hom_zero {a b : L} (hab : a ≠ b) (f : Mor (leafO a) (leafO b)) : f.m () () = 0 := by
  by_contra h
  exact hab (f.h () () h).symm

theorem leaf_not_retract {a b : L} (hab : a ≠ b) : ¬ IsRetract (linCat L) (leafO a) (leafO b) := by
  rintro ⟨i, p, h⟩
  have h2 : ((p : Mor (leafO b) (leafO a)).m * (i : Mor (leafO a) (leafO b)).m) () () =
      (1 : Matrix Unit Unit K3) () () :=
    congrArg (fun g : Mor (leafO a) (leafO a) => g.m () ()) h
  rw [Matrix.mul_apply] at h2
  simp [leaf_hom_zero hab i] at h2

theorem leaf_not_iso {a b : L} (hab : a ≠ b) : ¬ Nonempty (Iso (linCat L) (leafO a) (leafO b)) := by
  rintro ⟨i⟩
  exact leaf_not_retract hab ⟨i.hom, i.inv, i.hom_inv⟩

abbrev sumO (X Y : Ob L) : Ob L := ⟨Shp.sum X.1 Y.1, Sum.elim X.2 Y.2⟩

def inlM (X Y : Ob L) : Mor X (sumO X Y) :=
  ⟨fun p j => Sum.elim (fun i => if i = j then (1 : K3) else 0) (fun _ => 0) p, by
    rintro (i | i) j h
    · by_cases hij : i = j
      · subst hij; rfl
      · simp [hij] at h
    · simp at h⟩

def inrM (X Y : Ob L) : Mor Y (sumO X Y) :=
  ⟨fun p j => Sum.elim (fun _ => 0) (fun i => if i = j then (1 : K3) else 0) p, by
    rintro (i | i) j h
    · simp at h
    · by_cases hij : i = j
      · subst hij; rfl
      · simp [hij] at h⟩

def fstM (X Y : Ob L) : Mor (sumO X Y) X :=
  ⟨fun i p => Sum.elim (fun j => if i = j then (1 : K3) else 0) (fun _ => 0) p, by
    rintro i (j | j) h
    · by_cases hij : i = j
      · subst hij; rfl
      · simp [hij] at h
    · simp at h⟩

def sndM (X Y : Ob L) : Mor (sumO X Y) Y :=
  ⟨fun i p => Sum.elim (fun _ => 0) (fun j => if i = j then (1 : K3) else 0) p, by
    rintro i (j | j) h
    · simp at h
    · by_cases hij : i = j
      · subst hij; rfl
      · simp [hij] at h⟩

def sumDS (X Y : Ob L) : DirectSum (linCat L) X Y where
  sum := sumO X Y
  inl := inlM X Y
  inr := inrM X Y
  fst := fstM X Y
  snd := sndM X Y
  fst_inl := Mor.ext' (by
    show (fstM X Y).m * (inlM X Y).m = 1
    ext i j
    rw [Matrix.mul_apply]
    simp [Fintype.sum_sum_type, fstM, inlM, Matrix.one_apply])
  snd_inr := Mor.ext' (by
    show (sndM X Y).m * (inrM X Y).m = 1
    ext i j
    rw [Matrix.mul_apply]
    simp [Fintype.sum_sum_type, sndM, inrM, Matrix.one_apply])
  fst_inr := Mor.ext' (by
    show (fstM X Y).m * (inrM X Y).m = 0
    ext i j
    rw [Matrix.mul_apply]
    simp [Fintype.sum_sum_type, fstM, inrM])
  snd_inl := Mor.ext' (by
    show (sndM X Y).m * (inlM X Y).m = 0
    ext i j
    rw [Matrix.mul_apply]
    simp [Fintype.sum_sum_type, sndM, inlM])
  inl_fst_add_inr_snd := Mor.ext' (by
    show (inlM X Y).m * (fstM X Y).m + (inrM X Y).m * (sndM X Y).m = 1
    ext (i | i) (j | j) <;>
      simp only [Matrix.add_apply, Matrix.mul_apply] <;>
      simp [ Fintype.sum_sum_type, fstM, inlM, sndM, inrM, Matrix.one_apply])

abbrev eObj (X : Ob L) (S' : Shp) (e : X.1.Idx ≃ S'.Idx) : Ob L := ⟨S', fun j => X.2 (e.symm j)⟩

def eIso (X : Ob L) (S' : Shp) (e : X.1.Idx ≃ S'.Idx) : Iso (linCat L) X (eObj X S' e) :=
  pIso X (eObj X S' e) e (fun _ => 1) (fun _ => 1) (fun j => by simp [eObj]) (fun _ => by simp)

def mu : Shp → ℕ
  | .zero => 2
  | .one => 2
  | .sum A B => mu A + mu B
  | .tens A B => mu A * mu A * mu B

theorem mu_ge : ∀ S : Shp, 2 ≤ mu S
  | .zero => le_refl _
  | .one => le_refl _
  | .sum A B => by have := mu_ge A; simp only [mu]; omega
  | .tens A B => by
    have := mu_ge A; have := mu_ge B
    simp only [mu]; nlinarith

variable [Fintype L]

noncomputable def simplesL (L : Type) [AddCommGroup L] [Fintype L] : List (Ob L) :=
  (Finset.univ : Finset L).toList.map leafO

theorem leaf_mem (a : L) : leafO a ∈ simplesL L :=
  List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩

theorem fsf_aux (n : ℕ) : ∀ X : Ob L, mu X.1 ≤ n → FiniteSumFrom (linCat L) (simplesL L) X := by
  induction n with
  | zero => intro X h; have := mu_ge X.1; omega
  | succ n ih =>
    have hZ : IsZeroObj (linCat L) (zeroO : Ob L) :=
      isZero_of_empty _ (inferInstanceAs (IsEmpty Empty))
    rintro ⟨S, l⟩ h
    cases S with
    | zero => exact FiniteSumFrom.zero _ (isZero_of_empty _ (inferInstanceAs (IsEmpty Empty)))
    | one => exact FiniteSumFrom.single _ (leaf_mem (l ()))
    | sum A B =>
      have hA := mu_ge A
      have hB := mu_ge B
      simp only [mu] at h
      have h1 := ih ⟨A, fun i => l (Sum.inl i)⟩ (by simp only; omega)
      have h2 := ih ⟨B, fun i => l (Sum.inr i)⟩ (by simp only; omega)
      refine fsf_iso (linCat L) _ zeroO hZ (FiniteSumFrom.sum (sumDS _ _) h1 h2) ?_
      exact pIso _ _ (Equiv.refl _) (fun _ => 1) (fun _ => 1)
        (fun j => by rcases j with j | j <;> rfl) (fun _ => by simp)
    | tens A T =>
      cases A with
      | zero => exact FiniteSumFrom.zero _ (isZero_of_empty _
          (inferInstanceAs (IsEmpty (Empty × T.Idx))))
      | one =>
        have hT := mu_ge T
        simp only [mu] at h
        refine fsf_iso (linCat L) _ zeroO hZ (ih _ ?_) (eIso _ T (Equiv.punitProd T.Idx))
        simp only [eObj]; nlinarith
      | sum A1 A2 =>
        have h1 := mu_ge A1; have h2 := mu_ge A2; have hT := mu_ge T
        simp only [mu] at h
        refine fsf_iso (linCat L) _ zeroO hZ (ih _ ?_)
          (eIso _ (.sum (.tens A1 T) (.tens A2 T)) (Equiv.sumProdDistrib A1.Idx A2.Idx T.Idx))
        simp only [eObj, mu]
        have h5 : 0 < mu A1 * mu A2 * mu T := by positivity
        nlinarith
      | tens A1 A2 =>
        have h1 := mu_ge A1; have h2 := mu_ge A2; have hT := mu_ge T
        simp only [mu] at h
        refine fsf_iso (linCat L) _ zeroO hZ (ih _ ?_)
          (eIso _ (.tens A1 (.tens A2 T)) (Equiv.prodAssoc A1.Idx A2.Idx T.Idx))
        simp only [eObj, mu]
        have h3 : 4 ≤ mu A1 * mu A1 := by nlinarith
        have h4 : 1 ≤ mu A2 * mu A2 * mu T := by nlinarith
        nlinarith

end MTCproof

section Final

variable {L : Type} [AddCommGroup L]

theorem simple_unique (X : Ob L) (hS : IsSimple (linCat L) X) : ∃ i0 : X.1.Idx, ∀ j, j = i0 := by
  obtain ⟨hne, hsc⟩ := hS
  have hne' : Nonempty X.1.Idx := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact hne (Mor.ext' (by ext i j; exact (hc.false i).elim))
  obtain ⟨i0⟩ := hne'
  refine ⟨i0, fun j => ?_⟩
  by_contra hj
  let f : Mor X X := ⟨fun p q => if p = i0 ∧ q = i0 then 1 else 0, by
    intro p q h
    split_ifs at h with hpq
    · rw [hpq.1, hpq.2]
    · exact absurd rfl h⟩
  obtain ⟨c, hc⟩ := hsc f
  have e1 : f.m i0 i0 = (show K3 from c) • (1 : Matrix X.1.Idx X.1.Idx K3) i0 i0 :=
    congrArg (fun g : Mor X X => g.m i0 i0) hc
  have e2 : f.m j j = (show K3 from c) • (1 : Matrix X.1.Idx X.1.Idx K3) j j :=
    congrArg (fun g : Mor X X => g.m j j) hc
  simp [f, hj] at e1 e2
  rw [← e2] at e1
  exact one_ne_zero e1

theorem nondeg' (B : BiChar L) (hnd : ∀ a, (∀ b, B.β a b * B.β b a = 1) → a = 0) (S : Ob L)
    (hS : IsSimple (linCat L) S)
    (hb : ∀ Y : Ob L, Mor.comp (braidH B Y S) (braidH B S Y) = Mor.id (tObj S Y)) :
    Nonempty (Iso (linCat L) S uObj) := by
  obtain ⟨i0, hi0⟩ := simple_unique S hS
  have ha : S.2 i0 = 0 := by
    apply hnd
    intro b
    have h0 := congrArg Mor.m (hb (leafO b))
    simp only [Mor.comp_m, braidH_m, Mor.id_m] at h0
    rw [Pm_mul_Pm] at h0
    have h := congrFun (congrFun h0 (i0, ())) (i0, ())
    simp [Pm] at h
    rw [mul_comm]
    exact h
  let e : S.1.Idx ≃ Unit := ⟨fun _ => (), fun _ => i0, fun j => (hi0 j).symm, fun _ => rfl⟩
  exact ⟨pIso S uObj e (fun _ => 1) (fun _ => 1)
    (fun j => by rw [hi0 j, ha]) (fun _ => by simp)⟩

variable [Fintype L]

theorem get_map_leaf (l : List L) (i : Fin (l.map leafO).length) :
    (l.map leafO).get i = leafO (l.get ⟨i.1, by simpa using i.2⟩) := by
  rw [List.get_eq_getElem, List.getElem_map]; rfl

theorem simples_noiso (i j : Fin (simplesL L).length) (hij : i ≠ j) :
    ¬ Nonempty (Iso (linCat L) ((simplesL L).get i) ((simplesL L).get j)) := by
  have hi : (simplesL L).get i = leafO ((Finset.univ : Finset L).toList.get ⟨i.1, by
      have := i.2; simp only [simplesL, List.length_map] at this; exact this⟩) := by
    exact get_map_leaf _ i
  have hj : (simplesL L).get j = leafO ((Finset.univ : Finset L).toList.get ⟨j.1, by
      have := j.2; simp only [simplesL, List.length_map] at this; exact this⟩) := by
    exact get_map_leaf _ j
  rw [hi, hj]
  apply leaf_not_iso
  intro heq
  apply hij
  have := (Finset.nodup_toList (Finset.univ : Finset L)).get_inj_iff.mp heq
  have h2 := congrArg Fin.val this
  exact Fin.ext h2

theorem mtc (B : BiChar L) (hnd : ∀ a, (∀ b, B.β a b * B.β b a = 1) → a = 0) :
    IsModularTensorCategory (ribCat L B) where
  has_zero := ⟨zeroO, isZero_of_empty _ (inferInstanceAs (IsEmpty Empty))⟩
  has_sum X Y := ⟨sumDS X Y⟩
  simple_unit := leaf_simple 0
  has_simples := by
    refine ⟨simplesL L, ?_, ?_, fun X => fsf_aux _ X le_rfl⟩
    · intro S hS
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hS
      exact leaf_simple a
    · exact simples_noiso
  nondegenerate_braiding S hS hb := nondeg' B hnd S hS hb

end Final

def B1 : BiChar Unit where
  β := fun _ _ => 1
  left := fun _ _ _ => by simp
  right := fun _ _ _ => by simp
  sq := fun _ _ => by simp
  zz := rfl
  negneg := fun _ => rfl

abbrev L2 := ZMod 2 × ZMod 2

def beta2 (a b : L2) : K3 := if a.1 = 1 ∧ b.2 = 1 then -1 else 1

def B2 : BiChar L2 where
  β := beta2
  left := by unfold beta2; decide
  right := by unfold beta2; decide
  sq := by unfold beta2; decide
  zz := by unfold beta2; decide
  negneg := by unfold beta2; decide

theorem hnd2 : ∀ a, (∀ b, B2.β a b * B2.β b a = 1) → a = 0 := by
  show ∀ a, (∀ b, beta2 a b * beta2 b a = 1) → a = 0
  unfold beta2; decide

theorem hnd1 : ∀ a, (∀ b, B1.β a b * B1.β b a = 1) → a = 0 := fun _ _ => rfl

theorem retract_of_card (X Y : Ob Unit) (h : Fintype.card X.1.Idx ≤ Fintype.card Y.1.Idx) :
    IsRetract (linCat Unit) X Y := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let iM : Mor X Y := ⟨fun q p => if q = e p then 1 else 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let pM : Mor Y X := ⟨fun p q => if q = e p then 1 else 0, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨iM, pM, Mor.ext' ?_⟩
  show pM.m * iM.m = (1 : Matrix X.1.Idx X.1.Idx K3)
  ext p p'
  rw [Matrix.mul_apply]
  simp [iM, pM, Matrix.one_apply, e.injective.eq_iff, eq_comm]

theorem unit_total (X Y : Ob Unit) : IsRetract (linCat Unit) X Y ∨ IsRetract (linCat Unit) Y X := by
  rcases le_total (Fintype.card X.1.Idx) (Fintype.card Y.1.Idx) with h | h
  · exact Or.inl (retract_of_card X Y h)
  · exact Or.inr (retract_of_card Y X h)

theorem no_equiv : IsEmpty (CatEquiv (ribCat Unit B1) (ribCat L2 B2)) := ⟨fun E => by
  have key : ∀ Y1 Y2 : Ob L2, IsRetract (ribCat Unit B1).toKLinCat (E.invFun Y1) (E.invFun Y2) →
      IsRetract (ribCat L2 B2).toKLinCat Y1 Y2 := by
    rintro Y1 Y2 ⟨i, p, h⟩
    have h2 : (ribCat L2 B2).comp (E.map p) (E.map i) = (ribCat L2 B2).id _ := by
      rw [← E.map_comp, h, E.map_id]
    exact retract_conj (ribCat L2 B2).toKLinCat (E.counitIso Y1) (E.counitIso Y2) _ _ h2
  have hab : ((0, 1) : L2) ≠ (1, 0) := by decide
  rcases unit_total (E.invFun (leafO (0, 1))) (E.invFun (leafO (1, 0))) with h | h
  · exact leaf_not_retract hab (key _ _ h)
  · exact leaf_not_retract hab.symm (key _ _ h)⟩

end OMA.S_mo_10991

open OMA.S_mo_10991 in
theorem OMA.solution : type_of% @OMA.S_mo_10991.main :=
  ⟨k3, prodRib (ribCat Unit B1) (ribCat L2 B2), ribCat Unit B1, ribCat L2 B2,
    proj1 _ _, proj2 _ _, mtc B1 hnd1, mtc B2 hnd2, proj1_dom _ _, proj2_dom _ _, no_equiv⟩
