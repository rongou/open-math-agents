import OMAStatements.S_mo_498672

namespace OMA.S_mo_498672.Proof

open OMA.S_mo_498672

-- ============================================================================
-- Section 1: KMod, LinMap, and Tensor Product Coherence Lemmas
-- ============================================================================

lemma kmod_add_zero {k : CRing} (M : KMod k) (x : M.Carrier) : M.add x M.zero = x :=
  (M.add_comm x M.zero).trans (M.zero_add x)

lemma kmod_add_right_neg {k : CRing} (M : KMod k) (x : M.Carrier) : M.add x (M.neg x) = M.zero :=
  (M.add_comm x (M.neg x)).trans (M.add_left_neg x)

lemma kmod_eq_neg_of_add_eq_zero {k : CRing} (M : KMod k) {x y : M.Carrier}
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 := congrArg (fun z => M.add z (M.neg y)) h
  rw [M.add_assoc, kmod_add_right_neg, kmod_add_zero, M.zero_add] at h1
  exact h1

lemma kmod_neg_add {k : CRing} (M : KMod k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply kmod_eq_neg_of_add_eq_zero
  rw [M.add_assoc, M.add_comm x y, ← M.add_assoc (M.neg y), M.add_left_neg, M.zero_add,
      M.add_left_neg]

lemma kmod_smul_zero {k : CRing} (M : KMod k) (r : k.Carrier) : M.smul r M.zero = M.zero := by
  have h1 := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

lemma kmod_smul_neg {k : CRing} (M : KMod k) (r : k.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply kmod_eq_neg_of_add_eq_zero
  rw [← M.smul_add, M.add_left_neg, kmod_smul_zero]

lemma linMap_ext {k : CRing} {M N : KMod k} {f g : LinMap M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hf := funext h
  subst hf
  rfl

lemma linMap_map_zero {k : CRing} {M N : KMod k} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

lemma linMap_map_neg {k : CRing} {M N : KMod k} (f : LinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply kmod_eq_neg_of_add_eq_zero
  rw [← f.map_add, M.add_left_neg, linMap_map_zero]

lemma linMap_comp_assoc {k : CRing} {A B C D : KMod k}
    (h : LinMap C D) (g : LinMap B C) (f : LinMap A B) :
    LinMap.comp (LinMap.comp h g) f = LinMap.comp h (LinMap.comp g f) :=
  linMap_ext fun _ => rfl

lemma linMap_id_comp {k : CRing} {A B : KMod k} (f : LinMap A B) :
    LinMap.comp (LinMap.id B) f = f :=
  linMap_ext fun _ => rfl

lemma linMap_comp_id {k : CRing} {A B : KMod k} (f : LinMap A B) :
    LinMap.comp f (LinMap.id A) = f :=
  linMap_ext fun _ => rfl

lemma linIso_ext {k : CRing} {M N : KMod k} {e₁ e₂ : LinIso M N}
    (h : e₁.toLin = e₂.toLin) : e₁ = e₂ := by
  cases e₁ with | mk f₁ g₁ l₁ r₁ =>
  cases e₂ with | mk f₂ g₂ l₂ r₂ =>
  dsimp at h
  subst h
  have hg : g₁ = g₂ := by
    calc g₁ = LinMap.comp (LinMap.id M) g₁ := (linMap_id_comp g₁).symm
      _ = LinMap.comp (LinMap.comp g₂ f₁) g₁ := by rw [l₂]
      _ = LinMap.comp g₂ (LinMap.comp f₁ g₁) := linMap_comp_assoc g₂ f₁ g₁
      _ = LinMap.comp g₂ (LinMap.id N) := by rw [r₁]
      _ = g₂ := linMap_comp_id g₂
  subst hg
  rfl

lemma tensor_tmul_zero_left {k : CRing} {M N : KMod k} (n : N.Carrier) :
    tmul M.zero n = (tensorMod M N).zero :=
  Quot.sound (TensorRel.tmul_zero_left n)

lemma tensor_tmul_zero_right {k : CRing} {M N : KMod k} (m : M.Carrier) :
    tmul m N.zero = (tensorMod M N).zero :=
  Quot.sound (TensorRel.tmul_zero_right m)

lemma tensor_tmul_add_left {k : CRing} {M N : KMod k} (m₁ m₂ : M.Carrier) (n : N.Carrier) :
    tmul (M.add m₁ m₂) n = (tensorMod M N).add (tmul m₁ n) (tmul m₂ n) :=
  Quot.sound (TensorRel.tmul_add_left m₁ m₂ n)

lemma tensor_tmul_add_right {k : CRing} {M N : KMod k} (m : M.Carrier) (n₁ n₂ : N.Carrier) :
    tmul m (N.add n₁ n₂) = (tensorMod M N).add (tmul m n₁) (tmul m n₂) :=
  Quot.sound (TensorRel.tmul_add_right m n₁ n₂)

lemma tensor_tmul_neg_left {k : CRing} {M N : KMod k} (m : M.Carrier) (n : N.Carrier) :
    tmul (M.neg m) n = (tensorMod M N).neg (tmul m n) := by
  apply kmod_eq_neg_of_add_eq_zero
  rw [← tensor_tmul_add_left, M.add_left_neg, tensor_tmul_zero_left]

lemma tensor_tmul_neg_right {k : CRing} {M N : KMod k} (m : M.Carrier) (n : N.Carrier) :
    tmul m (N.neg n) = (tensorMod M N).neg (tmul m n) := by
  apply kmod_eq_neg_of_add_eq_zero
  rw [← tensor_tmul_add_right, N.add_left_neg, tensor_tmul_zero_right]

lemma tensor_tmul_smul_left {k : CRing} {M N : KMod k} (r : k.Carrier) (m : M.Carrier) (n : N.Carrier) :
    tmul (M.smul r m) n = (tensorMod M N).smul r (tmul m n) := rfl

lemma tensor_tmul_smul_right {k : CRing} {M N : KMod k} (r : k.Carrier) (m : M.Carrier) (n : N.Carrier) :
    tmul m (N.smul r n) = (tensorMod M N).smul r (tmul m n) :=
  (Quot.sound (TensorRel.tmul_smul r m n)).symm

lemma tensor_ext {k : CRing} {M N P : KMod k} {f g : LinMap (tensorMod M N) P}
    (h : ∀ m n, f.toFun (tmul m n) = g.toFun (tmul m n)) : f = g := by
  apply linMap_ext
  intro x
  induction x using Quot.ind with | _ q =>
  induction q with
  | zero => exact (linMap_map_zero f).trans (linMap_map_zero g).symm
  | tmul m n => exact h m n
  | add u v ihu ihv =>
    let xu : (tensorMod M N).Carrier := Quot.mk _ u
    let xv : (tensorMod M N).Carrier := Quot.mk _ v
    exact (f.map_add xu xv).trans ((congrArg₂ P.add ihu ihv).trans (g.map_add xu xv).symm)
  | neg u ihu =>
    let xu : (tensorMod M N).Carrier := Quot.mk _ u
    exact (linMap_map_neg f xu).trans ((congrArg P.neg ihu).trans (linMap_map_neg g xu).symm)

def fixRightLin {k : CRing} {M N P : KMod k} (f : LinMap (tensorMod M N) P) (n : N.Carrier) :
    LinMap M P where
  toFun m := f.toFun (tmul m n)
  map_add m₁ m₂ := by rw [tensor_tmul_add_left, f.map_add]
  map_smul r m := by rw [tensor_tmul_smul_left, f.map_smul]

def fixLeftLin {k : CRing} {M N P : KMod k} (f : LinMap (tensorMod M N) P) (m : M.Carrier) :
    LinMap N P where
  toFun n := f.toFun (tmul m n)
  map_add n₁ n₂ := by rw [tensor_tmul_add_right, f.map_add]
  map_smul r n := by rw [tensor_tmul_smul_right, f.map_smul]

lemma tensor_ext3_l {k : CRing} {M N P Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod M N) P) Q}
    (h : ∀ m n p, f.toFun (tmul (tmul m n) p) = g.toFun (tmul (tmul m n) p)) : f = g := by
  apply tensor_ext
  intro x p
  exact congrArg (fun φ : LinMap (tensorMod M N) Q => φ.toFun x)
    (tensor_ext (f := fixRightLin f p) (g := fixRightLin g p) fun m n => h m n p)

lemma tensor_ext3_r {k : CRing} {M N P Q : KMod k}
    {f g : LinMap (tensorMod M (tensorMod N P)) Q}
    (h : ∀ m n p, f.toFun (tmul m (tmul n p)) = g.toFun (tmul m (tmul n p))) : f = g := by
  apply tensor_ext
  intro m y
  exact congrArg (fun φ : LinMap (tensorMod N P) Q => φ.toFun y)
    (tensor_ext (f := fixLeftLin f m) (g := fixLeftLin g m) fun n p => h m n p)

lemma tensor_ext4_ll {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod (tensorMod A B) C) D) Q}
    (h : ∀ a b c d, f.toFun (tmul (tmul (tmul a b) c) d) = g.toFun (tmul (tmul (tmul a b) c) d)) :
    f = g := by
  apply tensor_ext
  intro x d
  exact congrArg (fun φ : LinMap (tensorMod (tensorMod A B) C) Q => φ.toFun x)
    (tensor_ext3_l (f := fixRightLin f d) (g := fixRightLin g d) fun a b c => h a b c d)

lemma tensor_ext4_lr {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod A B) (tensorMod C D)) Q}
    (h : ∀ a b c d, f.toFun (tmul (tmul a b) (tmul c d)) = g.toFun (tmul (tmul a b) (tmul c d))) :
    f = g := by
  apply tensor_ext3_l
  intro a b y
  exact congrArg (fun φ : LinMap (tensorMod C D) Q => φ.toFun y)
    (tensor_ext (f := fixLeftLin f (tmul a b)) (g := fixLeftLin g (tmul a b)) fun c d => h a b c d)

lemma tensor_ext4_rr {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod A (tensorMod B (tensorMod C D))) Q}
    (h : ∀ a b c d, f.toFun (tmul a (tmul b (tmul c d))) = g.toFun (tmul a (tmul b (tmul c d)))) :
    f = g := by
  apply tensor_ext
  intro a y
  exact congrArg (fun φ : LinMap (tensorMod B (tensorMod C D)) Q => φ.toFun y)
    (tensor_ext3_r (f := fixLeftLin f a) (g := fixLeftLin g a) fun b c d => h a b c d)

lemma tensorMap_id {k : CRing} (M N : KMod k) :
    tensorMap (LinMap.id M) (LinMap.id N) = LinMap.id (tensorMod M N) :=
  tensor_ext fun _ _ => rfl

lemma tensorMap_comp {k : CRing} {M₁ M₂ M₃ N₁ N₂ N₃ : KMod k}
    (f₂ : LinMap M₂ M₃) (f₁ : LinMap M₁ M₂) (g₂ : LinMap N₂ N₃) (g₁ : LinMap N₁ N₂) :
    LinMap.comp (tensorMap f₂ g₂) (tensorMap f₁ g₁) =
      tensorMap (LinMap.comp f₂ f₁) (LinMap.comp g₂ g₁) :=
  tensor_ext fun _ _ => rfl

lemma tensorSwap_invol {k : CRing} (M N : KMod k) :
    LinMap.comp (tensorSwap N M) (tensorSwap M N) = LinMap.id (tensorMod M N) :=
  tensor_ext fun _ _ => rfl

lemma tensorSwap_nat {k : CRing} {M₁ M₂ N₁ N₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) :
    LinMap.comp (tensorSwap M₂ N₂) (tensorMap f g) =
      LinMap.comp (tensorMap g f) (tensorSwap M₁ N₁) :=
  tensor_ext fun _ _ => rfl

lemma tensorLid_inv {k : CRing} (M : KMod k) :
    LinMap.comp (tensorLid M) (tensorLidInv M) = LinMap.id M :=
  linMap_ext fun m => M.one_smul m

lemma tensorLidInv_lid {k : CRing} (M : KMod k) :
    LinMap.comp (tensorLidInv M) (tensorLid M) = LinMap.id (tensorMod (KMod.self k) M) :=
  tensor_ext fun r m => by
    let oneK : (KMod.self k).Carrier := k.one
    let r0 : k.Carrier := r
    change tmul oneK (M.smul r0 m) = tmul r m
    rw [tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    exact congrArg (fun s => tmul s m) (k.mul_comm r0 k.one |>.trans (k.one_mul r0))

lemma tensorLid_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp f (tensorLid M) = LinMap.comp (tensorLid N) (tensorMap (LinMap.id (KMod.self k)) f) :=
  tensor_ext fun r m => f.map_smul r m

lemma tensorLidInv_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp (tensorMap (LinMap.id (KMod.self k)) f) (tensorLidInv M) =
      LinMap.comp (tensorLidInv N) f :=
  linMap_ext fun _ => rfl

lemma tensorRid_inv {k : CRing} (M : KMod k) :
    LinMap.comp (tensorRid M) (tensorRidInv M) = LinMap.id M :=
  linMap_ext fun m => M.one_smul m

lemma tensorRidInv_rid {k : CRing} (M : KMod k) :
    LinMap.comp (tensorRidInv M) (tensorRid M) = LinMap.id (tensorMod M (KMod.self k)) :=
  tensor_ext fun m r => by
    let oneK : (KMod.self k).Carrier := k.one
    let r0 : k.Carrier := r
    change tmul (M.smul r0 m) oneK = tmul m r
    rw [tensor_tmul_smul_left, ← tensor_tmul_smul_right]
    exact congrArg (fun s => tmul m s) (k.mul_comm r0 k.one |>.trans (k.one_mul r0))

lemma tensorRid_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp f (tensorRid M) = LinMap.comp (tensorRid N) (tensorMap f (LinMap.id (KMod.self k))) :=
  tensor_ext fun m r => f.map_smul r m

lemma tensorRidInv_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp (tensorMap f (LinMap.id (KMod.self k))) (tensorRidInv M) =
      LinMap.comp (tensorRidInv N) f :=
  linMap_ext fun _ => rfl

lemma tensorAssoc_inv {k : CRing} (M N P : KMod k) :
    LinMap.comp (tensorAssoc M N P) (tensorAssocInv M N P) =
      LinMap.id (tensorMod M (tensorMod N P)) :=
  tensor_ext3_r fun _ _ _ => rfl

lemma tensorAssocInv_assoc {k : CRing} (M N P : KMod k) :
    LinMap.comp (tensorAssocInv M N P) (tensorAssoc M N P) =
      LinMap.id (tensorMod (tensorMod M N) P) :=
  tensor_ext3_l fun _ _ _ => rfl

lemma tensorAssoc_nat {k : CRing} {M₁ M₂ N₁ N₂ P₁ P₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) (h : LinMap P₁ P₂) :
    LinMap.comp (tensorAssoc M₂ N₂ P₂) (tensorMap (tensorMap f g) h) =
      LinMap.comp (tensorMap f (tensorMap g h)) (tensorAssoc M₁ N₁ P₁) :=
  tensor_ext3_l fun _ _ _ => rfl

lemma tensorAssocInv_nat {k : CRing} {M₁ M₂ N₁ N₂ P₁ P₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) (h : LinMap P₁ P₂) :
    LinMap.comp (tensorAssocInv M₂ N₂ P₂) (tensorMap f (tensorMap g h)) =
      LinMap.comp (tensorMap (tensorMap f g) h) (tensorAssocInv M₁ N₁ P₁) :=
  tensor_ext3_r fun _ _ _ => rfl

lemma tensorInterchange_nat {k : CRing} {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : KMod k}
    (fa : LinMap A₁ A₂) (fb : LinMap B₁ B₂) (fc : LinMap C₁ C₂) (fd : LinMap D₁ D₂) :
    LinMap.comp (tensorInterchange A₂ B₂ C₂ D₂) (tensorMap (tensorMap fa fb) (tensorMap fc fd)) =
      LinMap.comp (tensorMap (tensorMap fa fc) (tensorMap fb fd)) (tensorInterchange A₁ B₁ C₁ D₁) :=
  tensor_ext4_lr fun _ _ _ _ => rfl

-- ============================================================================
-- Section 2: Antipode Anti-Algebra & Bijective Antipode Flipped Identities
-- ============================================================================

lemma antipode_unit {k : CRing} (A : HopfAlgebra k) :
    LinMap.comp A.antipode A.unit = A.unit := by
  have h1 : LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod))
      (LinMap.comp A.comul A.unit)) =
      LinMap.comp A.unit (LinMap.comp A.counit A.unit) := by
    have h0 := congrArg (fun φ => LinMap.comp φ A.unit) A.antipode_left
    simp only [linMap_comp_assoc] at h0
    exact h0
  rw [A.comul_unit, A.counit_unit, linMap_comp_id] at h1
  have h2 : LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod))
      (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k)))) =
      LinMap.comp A.antipode A.unit := by
    rw [← linMap_comp_assoc (tensorMap A.antipode (LinMap.id A.Mod)),
        tensorMap_comp, linMap_id_comp]
    have hsplit : tensorMap (LinMap.comp A.antipode A.unit) A.unit =
        LinMap.comp (tensorMap (LinMap.id A.Mod) A.unit)
          (tensorMap (LinMap.comp A.antipode A.unit) (LinMap.id (KMod.self k))) := by
      rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
    rw [hsplit]
    simp only [linMap_comp_assoc]
    have hrid : LinMap.comp (tensorMap (LinMap.comp A.antipode A.unit) (LinMap.id (KMod.self k)))
        (tensorLidInv (KMod.self k)) =
        LinMap.comp (tensorRidInv A.Mod) (LinMap.comp A.antipode A.unit) :=
      linMap_ext fun r => by
        let oneK : (KMod.self k).Carrier := k.one
        let r0 : k.Carrier := r
        let a0 : A.Mod.Carrier := A.antipode.toFun (A.unit.toFun oneK)
        have hr : A.antipode.toFun (A.unit.toFun r) = A.Mod.smul r0 a0 := by
          have h1r : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.antipode.toFun (A.unit.toFun r)
              = A.antipode.toFun (A.unit.toFun ((KMod.self k).smul r0 oneK)) :=
                congrArg (fun s => A.antipode.toFun (A.unit.toFun s)) h1r
            _ = A.Mod.smul r0 a0 := by rw [A.unit.map_smul, A.antipode.map_smul]
        change tmul a0 r = tmul (A.antipode.toFun (A.unit.toFun r)) oneK
        rw [hr, tensor_tmul_smul_left, ← tensor_tmul_smul_right]
        exact congrArg (fun s => tmul a0 s) (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
    rw [hrid]
    have hmu := congrArg (fun φ => LinMap.comp φ (LinMap.comp A.antipode A.unit)) A.mul_one
    simp only [linMap_comp_assoc, linMap_id_comp] at hmu
    exact hmu
  exact h2.symm.trans h1

-- Convolution product on Hom(A ⊗ A, A)
def convMul2 {k : CRing} (A : Bialgebra k)
    (f g : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    LinMap (tensorMod A.Mod A.Mod) A.Mod :=
  LinMap.comp A.mul
    (LinMap.comp (tensorMap f g)
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod)
        (tensorMap A.comul A.comul)))

def convUnit2 {k : CRing} (A : Bialgebra k) :
    LinMap (tensorMod A.Mod A.Mod) A.Mod :=
  LinMap.comp A.unit (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit))

lemma convMul2_unit_left {k : CRing} (A : Bialgebra k)
    (f : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    convMul2 A (convUnit2 A) f = f := by
  unfold convMul2 convUnit2
  have h1 : tensorMap (LinMap.comp A.unit (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit))) f =
      LinMap.comp (tensorMap A.unit (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (tensorLid (KMod.self k)) f)
          (tensorMap (tensorMap A.counit A.counit) (LinMap.id (tensorMod A.Mod A.Mod)))) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [h1]
  have h2 : LinMap.comp (tensorMap (tensorMap A.counit A.counit) (LinMap.id (tensorMod A.Mod A.Mod)))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
      LinMap.comp (tensorInterchange (KMod.self k) A.Mod (KMod.self k) A.Mod)
        (tensorMap (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)
                   (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)) := by
    rw [← tensorMap_id A.Mod A.Mod, ← linMap_comp_assoc, ← tensorInterchange_nat,
        linMap_comp_assoc, tensorMap_comp]
  simp only [linMap_comp_assoc]
  rw [h2]
  have hwire : LinMap.comp (tensorMap (tensorLid (KMod.self k)) f)
      (tensorInterchange (KMod.self k) A.Mod (KMod.self k) A.Mod) =
      LinMap.comp (LinMap.comp (tensorLidInv A.Mod) f)
        (tensorMap (tensorLid A.Mod) (tensorLid A.Mod)) :=
    tensor_ext4_lr fun r a s b => by
      let oneK : (KMod.self k).Carrier := k.one
      let r0 : k.Carrier := r
      let s0 : k.Carrier := s
      change tmul ((KMod.self k).smul r0 s) (f.toFun (tmul a b)) =
        tmul oneK (f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b)))
      have h1 : f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b)) =
          A.Mod.smul (k.mul r0 s0) (f.toFun (tmul a b)) := by
        rw [tensor_tmul_smul_left, f.map_smul, tensor_tmul_smul_right, f.map_smul, A.Mod.mul_smul]
      rw [h1, tensor_tmul_smul_right, ← tensor_tmul_smul_left]
      exact congrArg (fun t => tmul t (f.toFun (tmul a b)))
        (k.mul_comm (k.mul r0 s0) k.one |>.trans (k.one_mul (k.mul r0 s0))).symm
  rw [← linMap_comp_assoc (tensorMap (tensorLid (KMod.self k)) f), hwire,
      linMap_comp_assoc, tensorMap_comp, A.counit_left, tensorMap_id, linMap_comp_id]
  have hml := congrArg (fun φ => LinMap.comp φ f) A.one_mul
  simp only [linMap_comp_assoc, linMap_id_comp] at hml ⊢
  exact hml

lemma convMul2_unit_right {k : CRing} (A : Bialgebra k)
    (f : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    convMul2 A f (convUnit2 A) = f := by
  unfold convMul2 convUnit2
  have h1 : tensorMap f (LinMap.comp A.unit (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit))) =
      LinMap.comp (tensorMap (LinMap.id A.Mod) A.unit)
        (LinMap.comp (tensorMap f (tensorLid (KMod.self k)))
          (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorMap A.counit A.counit))) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [h1]
  have h2 : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorMap A.counit A.counit))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
      LinMap.comp (tensorInterchange A.Mod (KMod.self k) A.Mod (KMod.self k))
        (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.counit) A.comul)
                   (LinMap.comp (tensorMap (LinMap.id A.Mod) A.counit) A.comul)) := by
    rw [← tensorMap_id A.Mod A.Mod, ← linMap_comp_assoc, ← tensorInterchange_nat,
        linMap_comp_assoc, tensorMap_comp]
  simp only [linMap_comp_assoc]
  rw [h2]
  have hwire : LinMap.comp (tensorMap f (tensorLid (KMod.self k)))
      (tensorInterchange A.Mod (KMod.self k) A.Mod (KMod.self k)) =
      LinMap.comp (LinMap.comp (tensorRidInv A.Mod) f)
        (tensorMap (tensorRid A.Mod) (tensorRid A.Mod)) :=
    tensor_ext4_lr fun a r b s => by
      let oneK : (KMod.self k).Carrier := k.one
      let r0 : k.Carrier := r
      let s0 : k.Carrier := s
      change tmul (f.toFun (tmul a b)) ((KMod.self k).smul r0 s) =
        tmul (f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b))) oneK
      have h1 : f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b)) =
          A.Mod.smul (k.mul r0 s0) (f.toFun (tmul a b)) := by
        rw [tensor_tmul_smul_left, f.map_smul, tensor_tmul_smul_right, f.map_smul, A.Mod.mul_smul]
      rw [h1, tensor_tmul_smul_left, ← tensor_tmul_smul_right]
      exact congrArg (fun t => tmul (f.toFun (tmul a b)) t)
        (k.mul_comm (k.mul r0 s0) k.one |>.trans (k.one_mul (k.mul r0 s0))).symm
  rw [← linMap_comp_assoc (tensorMap f (tensorLid (KMod.self k))), hwire,
      linMap_comp_assoc, tensorMap_comp, A.counit_right, tensorMap_id, linMap_comp_id]
  have hmr := congrArg (fun φ => LinMap.comp φ f) A.mul_one
  simp only [linMap_comp_assoc, linMap_id_comp] at hmr ⊢
  exact hmr

def comul2 {k : CRing} (A : Bialgebra k) :
    LinMap (tensorMod A.Mod A.Mod) (tensorMod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod)) :=
  LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)

lemma comul2_coassoc {k : CRing} (A : Bialgebra k) :
    LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (comul2 A)) (comul2 A) =
      LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
        (LinMap.comp (tensorMap (comul2 A) (LinMap.id (tensorMod A.Mod A.Mod))) (comul2 A)) := by
  unfold comul2
  have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
      LinMap.comp
        (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
          (tensorInterchange A.Mod (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod)))
        (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.comul) A.comul)
                   (LinMap.comp (tensorMap (LinMap.id A.Mod) A.comul) A.comul)) := by
    have hsplit : tensorMap (LinMap.id (tensorMod A.Mod A.Mod))
        (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
          (tensorMap (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod)) (tensorMap A.comul A.comul)) := by
      rw [tensorMap_id, tensorMap_comp, linMap_id_comp]
    rw [hsplit, linMap_comp_assoc,
        ← linMap_comp_assoc (tensorMap (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod)) (tensorMap A.comul A.comul)),
        ← tensorInterchange_nat, linMap_comp_assoc, tensorMap_comp, ← linMap_comp_assoc]
  have hR : LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorMap (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))
        (LinMap.id (tensorMod A.Mod A.Mod)))
        (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))) =
      LinMap.comp
        (LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorInterchange (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod) A.Mod)))
        (tensorMap (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)
                   (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)) := by
    have hsplit : tensorMap (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))
        (LinMap.id (tensorMod A.Mod A.Mod)) =
        LinMap.comp (tensorMap (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
          (tensorMap (tensorMap A.comul A.comul) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))) := by
      rw [tensorMap_id, tensorMap_comp, linMap_id_comp]
    rw [hsplit, linMap_comp_assoc,
        ← linMap_comp_assoc (tensorMap (tensorMap A.comul A.comul) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))),
        ← tensorInterchange_nat, linMap_comp_assoc, tensorMap_comp]
    simp only [linMap_comp_assoc]
  rw [hL, hR, A.comul_coassoc]
  have hsplitA : tensorMap (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul))
      (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)) =
      LinMap.comp (tensorMap (tensorAssoc A.Mod A.Mod A.Mod) (tensorAssoc A.Mod A.Mod A.Mod))
        (tensorMap (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)
                   (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)) :=
    (tensorMap_comp _ _ _ _).symm
  rw [hsplitA, ← linMap_comp_assoc]
  refine congrArg (fun φ => LinMap.comp φ _) ?_
  apply tensor_ext
  intro x y
  let lhs := LinMap.comp
      (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
        (tensorInterchange A.Mod (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod)))
      (tensorMap (tensorAssoc A.Mod A.Mod A.Mod) (tensorAssoc A.Mod A.Mod A.Mod))
  let rhs := LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorMap (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
        (tensorInterchange (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod) A.Mod))
  change lhs.toFun (tmul x y) = rhs.toFun (tmul x y)
  exact congrArg (fun φ => φ.toFun y)
    (tensor_ext3_l (f := fixLeftLin lhs x) (g := fixLeftLin rhs x) fun b₁ b₂ b₃ =>
      congrArg (fun φ => φ.toFun x)
        (tensor_ext3_l (f := fixRightLin lhs (tmul (tmul b₁ b₂) b₃))
                       (g := fixRightLin rhs (tmul (tmul b₁ b₂) b₃)) fun a₁ a₂ a₃ => rfl))

lemma convMul2_assoc {k : CRing} (A : Bialgebra k)
    (f g h : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    convMul2 A (convMul2 A f g) h = convMul2 A f (convMul2 A g h) := by
  unfold convMul2
  change LinMap.comp A.mul
      (LinMap.comp (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap f g) (comul2 A))) h) (comul2 A)) =
    LinMap.comp A.mul
      (LinMap.comp (tensorMap f (LinMap.comp A.mul (LinMap.comp (tensorMap g h) (comul2 A)))) (comul2 A))
  have hL : tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap f g) (comul2 A))) h =
      LinMap.comp (tensorMap A.mul (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (tensorMap f g) h)
          (tensorMap (comul2 A) (LinMap.id (tensorMod A.Mod A.Mod)))) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id]
  have hR : tensorMap f (LinMap.comp A.mul (LinMap.comp (tensorMap g h) (comul2 A))) =
      LinMap.comp (tensorMap (LinMap.id A.Mod) A.mul)
        (LinMap.comp (tensorMap f (tensorMap g h))
          (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (comul2 A))) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [hL, hR]
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc A.mul (tensorMap A.mul (LinMap.id A.Mod)), A.mul_assoc]
  simp only [linMap_comp_assoc]
  rw [comul2_coassoc A, ← linMap_comp_assoc (tensorMap f (tensorMap g h)),
      ← tensorAssoc_nat f g h]
  simp only [linMap_comp_assoc]

lemma antipode_mul {k : CRing} (A : HopfAlgebra k) :
    LinMap.comp A.antipode A.mul =
      LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode A.antipode) (tensorSwap A.Mod A.Mod)) := by
  let f : LinMap (tensorMod A.Mod A.Mod) A.Mod := A.mul
  let g : LinMap (tensorMod A.Mod A.Mod) A.Mod := LinMap.comp A.antipode A.mul
  let h : LinMap (tensorMod A.Mod A.Mod) A.Mod :=
    LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode A.antipode) (tensorSwap A.Mod A.Mod))
  have hgf : convMul2 A.toBialgebra g f = convUnit2 A.toBialgebra := by
    unfold convMul2 convUnit2
    dsimp only [f, g]
    have h1 : tensorMap (LinMap.comp A.antipode A.mul) A.mul =
        LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) (tensorMap A.mul A.mul) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [h1]
    simp only [linMap_comp_assoc]
    rw [← A.comul_mul]
    have h0 := congrArg (fun φ => LinMap.comp φ A.mul) A.antipode_left
    simp only [linMap_comp_assoc] at h0
    rw [h0, A.counit_mul]
  have hfh : convMul2 A.toBialgebra f h = convUnit2 A.toBialgebra := by
    unfold convMul2 convUnit2
    dsimp only [f, h]
    have hsplit : tensorMap A.mul (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode A.antipode) (tensorSwap A.Mod A.Mod))) =
        LinMap.comp (tensorMap (LinMap.id A.Mod) A.mul)
          (LinMap.comp (tensorMap A.mul (tensorMap A.antipode A.antipode))
            (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorSwap A.Mod A.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id]
    rw [hsplit]
    have hmul4 : LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) A.mul) =
        LinMap.comp A.mul (LinMap.comp (tensorMap A.mul (LinMap.id A.Mod)) (tensorAssocInv A.Mod A.Mod A.Mod)) := by
      rw [← linMap_comp_assoc A.mul (tensorMap A.mul (LinMap.id A.Mod)), A.mul_assoc]
      simp only [linMap_comp_assoc]
      rw [tensorAssoc_inv, linMap_comp_id]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc A.mul (tensorMap (LinMap.id A.Mod) A.mul), hmul4]
    simp only [linMap_comp_assoc]
    have hwire1 : LinMap.comp (tensorMap A.mul (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap A.mul (tensorMap A.antipode A.antipode))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorSwap A.Mod A.Mod))
              (tensorInterchange A.Mod A.Mod A.Mod A.Mod)))) =
        LinMap.comp
          (tensorMap (LinMap.comp A.mul (tensorMap A.mul (LinMap.id A.Mod))) A.antipode)
          (LinMap.comp
            (tensorMap (tensorAssocInv A.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (LinMap.comp
              (tensorMap (tensorMap (LinMap.id A.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
                  (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod)))))) :=
      tensor_ext4_lr fun _ _ _ _ => rfl
    have hstep1 : LinMap.comp (tensorMap A.mul (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap A.mul (tensorMap A.antipode A.antipode))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorSwap A.Mod A.Mod))
              (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))))) =
        LinMap.comp
          (tensorMap (LinMap.comp A.mul (tensorMap A.mul (LinMap.id A.Mod))) A.antipode)
          (LinMap.comp
            (tensorMap (tensorAssocInv A.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (LinMap.comp
              (tensorMap (tensorMap (LinMap.id A.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod))
                    (tensorMap A.comul A.comul)))))) := by
      have := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul A.comul)) hwire1
      simp only [linMap_comp_assoc] at this
      exact this
    rw [hstep1, A.mul_assoc]
    have hpull : LinMap.comp
        (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.mul) (tensorAssoc A.Mod A.Mod A.Mod))) A.antipode)
        (LinMap.comp (tensorMap (tensorAssocInv A.Mod A.Mod A.Mod) (LinMap.id A.Mod))
          (tensorMap (tensorMap (LinMap.id A.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id A.Mod))) =
        tensorMap (LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) (LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) A.antipode)))) A.antipode := by
      rw [← linMap_comp_assoc (tensorMap _ A.antipode), tensorMap_comp, linMap_comp_id,
          linMap_comp_assoc, linMap_comp_assoc, tensorAssoc_inv, linMap_comp_id,
          tensorMap_comp, linMap_comp_id, linMap_comp_assoc, tensorMap_comp, linMap_id_comp]
    have hpush_b : LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
          (LinMap.comp (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod)) (tensorMap A.comul A.comul))) =
        LinMap.comp
          (tensorMap (tensorMap (LinMap.id A.Mod) A.comul) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
              (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (tensorMap A.comul (LinMap.id A.Mod))))) := by
      have hsplit2 : tensorMap A.comul A.comul =
          LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) A.comul)
            (tensorMap A.comul (LinMap.id A.Mod)) := by
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
      rw [hsplit2]
      have hcomm : LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) A.comul))) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id A.Mod) A.comul) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
                (tensorAssoc A.Mod A.Mod A.Mod))) :=
        tensor_ext3_l fun _ _ _ => rfl
      have := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul (LinMap.id A.Mod))) hcomm
      simp only [linMap_comp_assoc] at this
      exact this
    rw [hpush_b]
    have hstep2 := congrArg (fun φ => LinMap.comp φ (LinMap.comp (tensorMap (tensorMap (LinMap.id A.Mod) A.comul) (LinMap.id A.Mod))
      (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
          (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (tensorMap A.comul (LinMap.id A.Mod))))))) hpull
    simp only [linMap_comp_assoc] at hstep2
    rw [hstep2, ← linMap_comp_assoc (tensorMap _ A.antipode), tensorMap_comp, linMap_comp_id,
        linMap_comp_assoc, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, A.antipode_right]
    have hmul_ue : LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) (LinMap.comp A.unit A.counit)) =
        LinMap.comp (tensorRid A.Mod) (tensorMap (LinMap.id A.Mod) A.counit) := by
      have hsp : tensorMap (LinMap.id A.Mod) (LinMap.comp A.unit A.counit) =
          LinMap.comp (tensorMap (LinMap.id A.Mod) A.unit)
            (tensorMap (LinMap.id A.Mod) A.counit) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hsp, ← linMap_comp_assoc]
      have hm1 : LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) A.unit) = tensorRid A.Mod := by
        have h0 := congrArg (fun φ => LinMap.comp φ (tensorRid A.Mod)) A.mul_one
        rw [linMap_id_comp, linMap_comp_assoc, linMap_comp_assoc, tensorRidInv_rid,
            linMap_comp_id] at h0
        exact h0
      rw [hm1]
    rw [hmul_ue]
    have hwire2 : LinMap.comp
        (tensorMap (LinMap.comp (tensorRid A.Mod) (tensorMap (LinMap.id A.Mod) A.counit)) A.antipode)
        (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
            (tensorAssoc A.Mod A.Mod A.Mod))) =
        LinMap.comp (tensorRid (tensorMod A.Mod A.Mod))
          (tensorMap (tensorMap (LinMap.id A.Mod) A.antipode) A.counit) :=
      tensor_ext3_l fun a₁ a₂ b => by
        change tmul (A.Mod.smul (A.counit.toFun b) a₁) (A.antipode.toFun a₂) =
          (tensorMod A.Mod A.Mod).smul (A.counit.toFun b) (tmul a₁ (A.antipode.toFun a₂))
        exact tensor_tmul_smul_left _ _ _
    have hstep3 := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul (LinMap.id A.Mod))) hwire2
    simp only [linMap_comp_assoc] at hstep3
    rw [hstep3, ← linMap_comp_assoc A.mul, tensorRid_nat A.mul]
    simp only [linMap_comp_assoc]
    rw [tensorMap_comp, linMap_comp_id, tensorMap_comp, linMap_id_comp, A.antipode_right]
    exact tensor_ext fun a b => by
      let ea : k.Carrier := A.counit.toFun a
      let eb : k.Carrier := A.counit.toFun b
      change A.Mod.smul eb (A.unit.toFun (A.counit.toFun a)) = A.unit.toFun (k.mul ea eb)
      exact (A.unit.map_smul eb (A.counit.toFun a)).symm.trans
        (congrArg A.unit.toFun (k.mul_comm eb ea))
  calc g = convMul2 A.toBialgebra g (convUnit2 A.toBialgebra) := (convMul2_unit_right A.toBialgebra g).symm
    _ = convMul2 A.toBialgebra g (convMul2 A.toBialgebra f h) := by rw [hfh]
    _ = convMul2 A.toBialgebra (convMul2 A.toBialgebra g f) h := (convMul2_assoc A.toBialgebra g f h).symm
    _ = convMul2 A.toBialgebra (convUnit2 A.toBialgebra) h := by rw [hgf]
    _ = h := convMul2_unit_left A.toBialgebra h

lemma antipode_inv_left {k : CRing} (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
      (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)) =
    LinMap.comp A.unit A.counit := by
  have hS : LinMap.comp A.antipode
      (LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) =
      LinMap.comp A.antipode (LinMap.comp A.unit A.counit) := by
    rw [← linMap_comp_assoc A.antipode A.mul, antipode_mul A]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorSwap A.Mod A.Mod) (tensorMap B.antipodeInv (LinMap.id A.Mod)),
        tensorSwap_nat, linMap_comp_assoc,
        ← linMap_comp_assoc (tensorSwap A.Mod A.Mod) (tensorSwap A.Mod A.Mod),
        tensorSwap_invol, linMap_id_comp,
        ← linMap_comp_assoc (tensorMap A.antipode A.antipode),
        tensorMap_comp, linMap_comp_id, B.right_inv,
        A.antipode_left, ← linMap_comp_assoc A.antipode A.unit, antipode_unit A]
  have hL := congrArg (LinMap.comp B.antipodeInv) hS
  rw [← linMap_comp_assoc B.antipodeInv A.antipode, ← linMap_comp_assoc B.antipodeInv A.antipode,
      B.left_inv, linMap_id_comp, linMap_id_comp] at hL
  exact hL

lemma antipode_inv_right {k : CRing} (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
      (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)) =
    LinMap.comp A.unit A.counit := by
  have hS : LinMap.comp A.antipode
      (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) =
      LinMap.comp A.antipode (LinMap.comp A.unit A.counit) := by
    rw [← linMap_comp_assoc A.antipode A.mul, antipode_mul A]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorSwap A.Mod A.Mod) (tensorMap (LinMap.id A.Mod) B.antipodeInv),
        tensorSwap_nat, linMap_comp_assoc,
        ← linMap_comp_assoc (tensorSwap A.Mod A.Mod) (tensorSwap A.Mod A.Mod),
        tensorSwap_invol, linMap_id_comp,
        ← linMap_comp_assoc (tensorMap A.antipode A.antipode),
        tensorMap_comp, linMap_comp_id, B.right_inv,
        A.antipode_right, ← linMap_comp_assoc A.antipode A.unit, antipode_unit A]
  have hL := congrArg (LinMap.comp B.antipodeInv) hS
  rw [← linMap_comp_assoc B.antipodeInv A.antipode, ← linMap_comp_assoc B.antipodeInv A.antipode,
      B.left_inv, linMap_id_comp, linMap_id_comp] at hL
  exact hL

-- ============================================================================
-- Section 3: Diagonal Tensor Modules/Comodules & Part (1): Z_r(M_A) ≅ ^A YD_A
-- ============================================================================

lemma tensor_ext4_rl {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod A (tensorMod B C)) D) Q}
    (h : ∀ a b c d, f.toFun (tmul (tmul a (tmul b c)) d) = g.toFun (tmul (tmul a (tmul b c)) d)) :
    f = g := by
  apply tensor_ext
  intro x d
  exact congrArg (fun φ : LinMap (tensorMod A (tensorMod B C)) Q => φ.toFun x)
    (tensor_ext3_r (f := fixRightLin f d) (g := fixRightLin g d) fun a b c => h a b c d)

lemma tensor_ext5_lrr {k : CRing} {A B C D E Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod (tensorMod A B) C) (tensorMod D E)) Q}
    (h : ∀ a b c d e,
      f.toFun (tmul (tmul (tmul a b) c) (tmul d e)) =
        g.toFun (tmul (tmul (tmul a b) c) (tmul d e))) : f = g := by
  apply tensor_ext
  intro x y
  exact congrArg (fun φ : LinMap (tensorMod D E) Q => φ.toFun y)
    (tensor_ext (f := fixLeftLin f x) (g := fixLeftLin g x) fun d e =>
      congrArg (fun φ : LinMap (tensorMod (tensorMod A B) C) Q => φ.toFun x)
        (tensor_ext3_l (f := fixRightLin f (tmul d e)) (g := fixRightLin g (tmul d e)) fun a b c => h a b c d e))

lemma rightDrinfeldMod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : RightDrinfeldMod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hhb : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with | mk o₁ hb₁ _ _ _ _ =>
  cases Z₂ with | mk o₂ hb₂ _ _ _ _ =>
  dsimp at hobj
  subst hobj
  have h : hb₁ = hb₂ := funext fun W => linIso_ext (hhb W)
  subst h
  rfl

lemma ydLeftRight_ext {k : CRing} {A : Bialgebra k}
    {V₁ V₂ : YDLeftRight A}
    (hmod : V₁.mod = V₂.mod)
    (hco : hmod ▸ V₁.coact = V₂.coact) :
    V₁ = V₂ := by
  cases V₁ with | mk m₁ c₁ _ _ _ =>
  cases V₂ with | mk m₂ c₂ _ _ _ =>
  dsimp at hmod
  subst hmod
  dsimp at hco
  subst hco
  rfl

lemma diagRightAct_assoc {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightMod A) :
    LinMap.comp (diagRightAct W₁ W₂) (tensorMap (diagRightAct W₁ W₂) (LinMap.id A.Mod)) =
      LinMap.comp (diagRightAct W₁ W₂)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
          (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)) := by
  unfold diagRightAct
  have hL : LinMap.comp (tensorMap W₁.act W₂.act)
      (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)
          (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id A.Mod)))) =
      LinMap.comp (tensorMap (LinMap.comp W₁.act (tensorMap W₁.act (LinMap.id A.Mod)))
                             (LinMap.comp W₂.act (tensorMap W₂.act (LinMap.id A.Mod))))
        (LinMap.comp
          (LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
            (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))) := by
    have h1 : tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
        (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
          (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (LinMap.id A.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [h1]
    have h2 : LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)
        (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id A.Mod)) =
        LinMap.comp (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id (tensorMod A.Mod A.Mod)))
          (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.comul) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_id_comp, linMap_comp_id]
    have h3 : LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
        (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id (tensorMod A.Mod A.Mod))) =
        LinMap.comp (tensorMap (tensorMap W₁.act (LinMap.id A.Mod)) (tensorMap W₂.act (LinMap.id A.Mod)))
          (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod) := by
      rw [← tensorMap_id A.Mod A.Mod, tensorInterchange_nat]
    have h4 : LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.comul)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (LinMap.id A.Mod)))) =
        LinMap.comp
          (LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
            (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)) := by
      have hcomm : LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.comul)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (LinMap.id A.Mod))) =
          LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) A.comul) := by
        rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, tensorMap_comp,
            linMap_id_comp, linMap_comp_id, linMap_id_comp]
      rw [hcomm]
      have hsplit : tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) A.comul =
          LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
              (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)) :=
        tensor_ext3_l fun _ _ _ => rfl
      rw [hsplit]
      have hwire : LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))) =
          LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))) := by
        let lhs := LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod)))
        let rhs := LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
          (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod)))
        change lhs = rhs
        apply tensor_ext
        intro w xy
        exact congrArg (fun φ => φ.toFun xy)
          (tensor_ext4_lr (f := fixLeftLin lhs w) (g := fixLeftLin rhs w) fun a₁ a₂ b₁ b₂ =>
            congrArg (fun φ => φ.toFun w)
              (tensor_ext (f := fixRightLin lhs (tmul (tmul a₁ a₂) (tmul b₁ b₂)))
                          (g := fixRightLin rhs (tmul (tmul a₁ a₂) (tmul b₁ b₂))) fun _ _ => rfl))
      have := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
          (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))) hwire
      simp only [linMap_comp_assoc] at this ⊢
      exact this
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id A.Mod)),
        h2]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id (tensorMod A.Mod A.Mod))),
        h3]
    simp only [linMap_comp_assoc]
    rw [h4, ← linMap_comp_assoc (tensorMap W₁.act W₂.act), tensorMap_comp]
    simp only [linMap_comp_assoc]
  simp only [linMap_comp_assoc] at hL ⊢
  rw [hL, W₁.act_assoc, W₂.act_assoc]
  have hR : LinMap.comp (tensorMap (LinMap.comp W₁.act (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.mul) (tensorAssoc W₁.Mod A.Mod A.Mod)))
                                   (LinMap.comp W₂.act (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.mul) (tensorAssoc W₂.Mod A.Mod A.Mod))))
      (LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
        (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
              (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))))) =
      LinMap.comp (tensorMap W₁.act W₂.act)
        (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
            (LinMap.comp (tensorMap A.mul A.mul)
              (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))))
            (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))) := by
    rw [← linMap_comp_assoc (tensorMap _ _), tensorMap_comp]
    simp only [linMap_comp_assoc, tensorAssoc_inv, linMap_comp_id]
    have hsp1 : tensorMap (LinMap.comp W₁.act (tensorMap (LinMap.id W₁.Mod) A.mul))
                          (LinMap.comp W₂.act (tensorMap (LinMap.id W₂.Mod) A.mul)) =
        LinMap.comp (tensorMap W₁.act W₂.act)
          (tensorMap (tensorMap (LinMap.id W₁.Mod) A.mul) (tensorMap (LinMap.id W₂.Mod) A.mul)) := by
      rw [tensorMap_comp]
    rw [hsp1]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (tensorMap (LinMap.id W₁.Mod) A.mul) (tensorMap (LinMap.id W₂.Mod) A.mul)),
        ← tensorInterchange_nat, tensorMap_id]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul)),
        tensorMap_comp, linMap_id_comp,
        ← linMap_comp_assoc (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) _),
        tensorMap_comp, linMap_id_comp]
    simp only [linMap_comp_assoc]
  rw [hR, ← A.comul_mul]
  have hsp2 : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (LinMap.comp A.comul A.mul) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)
        (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) := by
    rw [tensorMap_comp, linMap_id_comp]
  rw [hsp2]
  simp only [linMap_comp_assoc]

lemma diagRightAct_unit {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightMod A) :
    LinMap.comp (diagRightAct W₁ W₂)
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.unit)
        (tensorRidInv (tensorMod W₁.Mod W₂.Mod))) =
      LinMap.id (tensorMod W₁.Mod W₂.Mod) := by
  unfold diagRightAct
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul),
      tensorMap_comp, linMap_id_comp, A.comul_unit]
  have hwire : LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
        (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k))))
        (tensorRidInv (tensorMod W₁.Mod W₂.Mod))) =
      tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.unit) (tensorRidInv W₁.Mod))
                (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.unit) (tensorRidInv W₂.Mod)) :=
    tensor_ext fun _ _ => rfl
  rw [hwire, tensorMap_comp, W₁.act_unit, W₂.act_unit, tensorMap_id]

def tensorRightMod {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightMod A) : RightMod A where
  Mod := tensorMod W₁.Mod W₂.Mod
  act := diagRightAct W₁ W₂
  act_assoc := diagRightAct_assoc W₁ W₂
  act_unit := diagRightAct_unit W₁ W₂

def rightModActionHom {k : CRing} {A : Bialgebra k} (W : RightMod A) (w : W.Mod.Carrier) :
    RightModHom (RightMod.regular A) W where
  toLin := fixLeftLin W.act w
  map_act := tensor_ext fun a b =>
    congrArg (fun φ : LinMap (tensorMod (tensorMod W.Mod A.Mod) A.Mod) W.Mod =>
      φ.toFun (tmul (tmul w a) b)) W.act_assoc.symm

def rightModCounitHom {k : CRing} (A : Bialgebra k) :
    RightModHom (RightMod.regular A) (RightMod.unit A) where
  toLin := A.counit
  map_act := tensor_ext fun a b => by
    have hcm : A.counit.toFun (A.mul.toFun (tmul a b)) =
        k.mul (A.counit.toFun a) (A.counit.toFun b) :=
      congrArg (fun f => f.toFun (tmul a b)) A.counit_mul
    let ea : k.Carrier := A.counit.toFun a
    let eb : k.Carrier := A.counit.toFun b
    exact hcm.trans (k.mul_comm ea eb)

def rightModComulHom {k : CRing} (A : Bialgebra k) :
    RightModHom (RightMod.regular A) (tensorRightMod (RightMod.regular A) (RightMod.regular A)) where
  toLin := A.comul
  map_act := by
    dsimp only [RightMod.regular, tensorRightMod, diagRightAct]
    rw [A.comul_mul]
    have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) A.comul)
        (tensorMap A.comul (LinMap.id A.Mod)) = tensorMap A.comul A.comul := by
      rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
    simp only [linMap_comp_assoc]
    rw [h1]

lemma rightDrinfeldMod_halfBraid_eq {k : CRing} {A : Bialgebra k}
    (Z : RightDrinfeldMod A) (W : RightMod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorMap W.act (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) W.Mod)
            (tensorMap (extractLeftCoact Z) (LinMap.id W.Mod)))) := by
  apply tensor_ext
  intro v w
  have hnat := congrArg (fun φ => φ.toFun (tmul v (A.unit.toFun k.one)))
    (Z.halfBraid_nat (rightModActionHom W w))
  have hw : W.act.toFun (tmul w (A.unit.toFun k.one)) = w :=
    congrArg (fun φ => φ.toFun w) W.act_unit
  change (Z.halfBraid W).toLin.toFun (tmul v (W.act.toFun (tmul w (A.unit.toFun k.one)))) =
    (tensorMap (fixLeftLin W.act w) (LinMap.id Z.obj.Mod)).toFun
      ((Z.halfBraid (RightMod.regular A)).toLin.toFun (tmul v (A.unit.toFun k.one))) at hnat
  rw [hw] at hnat
  have hRHS : (LinMap.comp (tensorMap W.act (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) W.Mod)
            (tensorMap (extractLeftCoact Z) (LinMap.id W.Mod))))).toFun (tmul v w) =
      (tensorMap (fixLeftLin W.act w) (LinMap.id Z.obj.Mod)).toFun
        ((extractLeftCoact Z).toFun v) := by
    have hlin : LinMap.comp (tensorMap W.act (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) W.Mod)
            (fixRightLin (LinMap.id (tensorMod (tensorMod A.Mod Z.obj.Mod) W.Mod)) w))) =
        tensorMap (fixLeftLin W.act w) (LinMap.id Z.obj.Mod) :=
      tensor_ext fun _ _ => rfl
    exact congrArg (fun φ => φ.toFun ((extractLeftCoact Z).toFun v)) hlin
  exact hnat.trans hRHS.symm

def toYDLeftRight {k : CRing} {A : Bialgebra k} (Z : RightDrinfeldMod A) : YDLeftRight A where
  mod := Z.obj
  coact := extractLeftCoact Z
  coact_coassoc := by
    let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    let cAA : LinMap (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod))
        (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod) :=
      (Z.halfBraid (tensorRightMod (RightMod.regular A) (RightMod.regular A))).toLin
    have hnat : LinMap.comp cAA (tensorMap (LinMap.id Z.obj.Mod) A.comul) =
        LinMap.comp (tensorMap A.comul (LinMap.id Z.obj.Mod)) cA :=
      Z.halfBraid_nat (rightModComulHom A)
    have hhex : LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod) cAA =
        LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
          (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) :=
      Z.halfBraid_hex (RightMod.regular A) (RightMod.regular A)
        (diagRightAct_assoc (RightMod.regular A) (RightMod.regular A))
        (diagRightAct_unit (RightMod.regular A) (RightMod.regular A))
    have hhex' : cAA = LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
          (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod)))) := by
      have h0 := congrArg (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)) hhex
      rw [← linMap_comp_assoc (tensorAssocInv A.Mod A.Mod Z.obj.Mod) (tensorAssoc A.Mod A.Mod Z.obj.Mod),
          tensorAssocInv_assoc, linMap_id_comp] at h0
      exact h0
    change LinMap.comp (tensorMap A.comul (LinMap.id Z.obj.Mod))
        (LinMap.comp cA (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))) =
      LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftCoact Z)) (extractLeftCoact Z))
    rw [← linMap_comp_assoc, ← hnat, hhex']
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (LinMap.id Z.obj.Mod) A.comul) (tensorMap (LinMap.id Z.obj.Mod) A.unit),
        tensorMap_comp, linMap_id_comp, A.comul_unit]
    have hunit2 : LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k))))
          (tensorRidInv Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) A.unit)
          (tensorRidInv Z.obj.Mod) :=
      linMap_ext fun _ => rfl
    rw [hunit2, ← linMap_comp_assoc (tensorMap cA (LinMap.id A.Mod)),
        tensorMap_comp, linMap_id_comp]
    have hsplit : tensorMap (LinMap.comp cA (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))) A.unit =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.unit)
          (tensorMap (extractLeftCoact Z) (LinMap.id (KMod.self k))) := by
      rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
      rfl
    rw [hsplit]
    simp only [linMap_comp_assoc]
    rw [tensorRidInv_nat (extractLeftCoact Z)]
    have hwire : LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.unit)
          (tensorRidInv (tensorMod A.Mod Z.obj.Mod))) =
        tensorMap (LinMap.id A.Mod) (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) :=
      tensor_ext fun _ _ => rfl
    have hstep2 := congrArg (fun φ => LinMap.comp φ (extractLeftCoact Z)) hwire
    simp only [linMap_comp_assoc] at hstep2
    rw [hstep2, ← linMap_comp_assoc (tensorMap (LinMap.id A.Mod) cA),
        tensorMap_comp, linMap_id_comp]
    rfl
  coact_counit := by
    unfold extractLeftCoact
    have hnat : LinMap.comp (Z.halfBraid (RightMod.unit A)).toLin
        (tensorMap (LinMap.id Z.obj.Mod) A.counit) =
        LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) (Z.halfBraid (RightMod.regular A)).toLin :=
      Z.halfBraid_nat (rightModCounitHom A)
    have hstep : LinMap.comp (tensorLid Z.obj.Mod)
        (LinMap.comp (Z.halfBraid (RightMod.unit A)).toLin
          (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
            (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)))) =
        LinMap.comp (tensorLid Z.obj.Mod)
          (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod))
            (LinMap.comp (Z.halfBraid (RightMod.regular A)).toLin
              (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)))) :=
      congrArg (fun φ => LinMap.comp (tensorLid Z.obj.Mod)
        (LinMap.comp φ (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)))) hnat
    rw [← hstep, Z.halfBraid_unit]
    exact linMap_ext fun v => by
      have hcu : A.counit.toFun (A.unit.toFun k.one) = k.one :=
        congrArg (fun φ => φ.toFun k.one) A.counit_unit
      change Z.obj.Mod.smul (A.counit.toFun (A.unit.toFun k.one)) v = v
      exact (congrArg (fun r => Z.obj.Mod.smul r v) hcu).trans (Z.obj.Mod.one_smul v)
  yd_compat := by
    unfold ydLeftRightLHS ydLeftRightRHS
    have hact := Z.halfBraid_act (RightMod.regular A)
    have hpre := congrArg (fun φ => LinMap.comp φ
      (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))
                 (LinMap.id A.Mod))) hact
    have hLHS : LinMap.comp (Z.halfBraid (RightMod.regular A)).toLin
        (LinMap.comp (diagRightAct Z.obj (RightMod.regular A))
          (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod))) =
        LinMap.comp (tensorMap A.mul (LinMap.id Z.obj.Mod))
          (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) A.Mod)
              (LinMap.comp (tensorMap (LinMap.comp (extractLeftCoact Z) Z.obj.act) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id Z.obj.Mod) A.comul))))) := by
      rw [rightDrinfeldMod_halfBraid_eq Z (RightMod.regular A)]
      dsimp only [RightMod.regular]
      unfold diagRightAct
      simp only [linMap_comp_assoc]
      have hmid : LinMap.comp (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap Z.obj.act A.mul)
            (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.comul)
                (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod))))) =
          LinMap.comp (tensorMap (LinMap.comp (extractLeftCoact Z) Z.obj.act) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id Z.obj.Mod) A.comul)) := by
        have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.comul)
            (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod)) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
              (tensorMap (LinMap.id Z.obj.Mod) A.comul) := by
          rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_id_comp, linMap_comp_id]
        rw [h1]
        have h2 : LinMap.comp (tensorMap Z.obj.act A.mul)
            (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
              (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))
                         (LinMap.id (tensorMod A.Mod A.Mod)))) =
            LinMap.comp (tensorMap Z.obj.act (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod) :=
          tensor_ext3_r fun v a₁ a₂ => by
            change tmul (Z.obj.act.toFun (tmul v a₁)) (A.mul.toFun (tmul (A.unit.toFun k.one) a₂)) =
              tmul (Z.obj.act.toFun (tmul v a₁)) a₂
            have h1a : A.mul.toFun (tmul (A.unit.toFun k.one) a₂) = a₂ :=
              congrArg (fun φ => φ.toFun a₂) A.one_mul
            rw [h1a]
        have hstep := congrArg (fun φ => LinMap.comp (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod))
          (LinMap.comp φ (tensorMap (LinMap.id Z.obj.Mod) A.comul))) h2
        simp only [linMap_comp_assoc] at hstep
        rw [hstep, ← linMap_comp_assoc (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod)),
            tensorMap_comp, linMap_id_comp]
      exact congrArg (fun φ => LinMap.comp (tensorMap A.mul (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) A.Mod) φ))) hmid
    have hRHS : LinMap.comp (diagRightAct (RightMod.regular A) Z.obj)
        (LinMap.comp (tensorMap (Z.halfBraid (RightMod.regular A)).toLin (LinMap.id A.Mod))
          (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod))) =
        LinMap.comp (tensorMap A.mul Z.obj.act)
          (LinMap.comp (tensorInterchange A.Mod Z.obj.Mod A.Mod A.Mod)
            (tensorMap (extractLeftCoact Z) A.comul)) := by
      unfold diagRightAct
      rw [tensorMap_comp, linMap_id_comp]
      change LinMap.comp (tensorMap A.mul Z.obj.act)
        (LinMap.comp (tensorInterchange A.Mod Z.obj.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.comul)
            (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod)))) = _
      rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
    exact hLHS.symm.trans (hpre.trans hRHS)

def halfBraidInvOfYDLeftRight {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) (W : RightMod A.toBialgebra) :
    LinMap (tensorMod W.Mod V.mod.Mod) (tensorMod V.mod.Mod W.Mod) :=
  LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) V.coact))))

lemma halfBraidOfYDLeftRight_left_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) (W : RightMod A.toBialgebra) :
    LinMap.comp (halfBraidInvOfYDLeftRight V W) (halfBraidOfYDLeftRight V W) =
      LinMap.id (tensorMod V.mod.Mod W.Mod) := by
  unfold halfBraidInvOfYDLeftRight halfBraidOfYDLeftRight
  simp only [linMap_comp_assoc]
  have h1 : LinMap.comp (tensorMap (LinMap.id W.Mod) V.coact)
      (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))) =
      LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
          (LinMap.comp (tensorSwap (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod)) W.Mod)
            (tensorMap (tensorMap (LinMap.id A.Mod) V.coact) (LinMap.id W.Mod)))) :=
    tensor_ext3_l fun _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))
          (LinMap.comp φ (tensorMap V.coact (LinMap.id W.Mod))))))) h1
  simp only [linMap_comp_assoc] at hs1
  rw [hs1, tensorMap_comp, linMap_id_comp]
  have hco : LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact =
      LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact) := by
    have h0 := congrArg (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)) V.coact_coassoc
    rw [← linMap_comp_assoc (tensorAssoc A.Mod A.Mod V.mod.Mod) (tensorAssocInv A.Mod A.Mod V.mod.Mod),
        tensorAssoc_inv, linMap_id_comp] at h0
    exact h0.symm
  rw [hco]
  have hsp : tensorMap (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact)) (LinMap.id W.Mod) =
      LinMap.comp (tensorMap (tensorAssoc A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))
        (LinMap.comp (tensorMap (tensorMap A.comul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
          (tensorMap V.coact (LinMap.id W.Mod))) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
  rw [hsp]
  have hwire : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))
          (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
              (LinMap.comp (tensorSwap (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod)) W.Mod)
                (tensorMap (tensorAssoc A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))))))) =
      LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
              (tensorMap (tensorMap (tensorMap (LinMap.id A.Mod) A.antipode) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))))) :=
    tensor_ext4_ll fun _ _ _ _ => rfl
  have hs2 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp φ (LinMap.comp (tensorMap (tensorMap A.comul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
      (tensorMap V.coact (LinMap.id W.Mod))))) hwire
  simp only [linMap_comp_assoc] at hs2 ⊢
  rw [hs2, W.act_assoc]
  rw [← linMap_comp_assoc (tensorMap (LinMap.comp W.act _) (LinMap.id V.mod.Mod)),
      tensorMap_comp, linMap_id_comp, linMap_comp_assoc, linMap_comp_assoc, tensorAssoc_inv, linMap_comp_id]
  have hpull : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
        (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
          (LinMap.comp (tensorMap (tensorMap (tensorMap (LinMap.id A.Mod) A.antipode) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
            (tensorMap (tensorMap A.comul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))))) =
      LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (tensorMap (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul))
                                  (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)))) := by
    rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    have hspA : tensorMap (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap A.mul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
          (tensorMap (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspA]
    have hww : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
          (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)) =
        LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (tensorMap (tensorMap A.mul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)))) :=
      tensor_ext3_l fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (tensorMap (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))) hww
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  have hs3 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp φ (tensorMap V.coact (LinMap.id W.Mod)))) hpull
  simp only [linMap_comp_assoc] at hs3
  rw [hs3, A.antipode_right]
  have hfin : LinMap.comp (tensorSwap W.Mod V.mod.Mod)
      (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (LinMap.comp (tensorMap (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
              (tensorMap V.coact (LinMap.id W.Mod)))))) =
      tensorMap (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact))
                (LinMap.id W.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap A.unit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
          (tensorMap (tensorMap A.counit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspU]
    have hspL : tensorMap (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorLid V.mod.Mod) (LinMap.id W.Mod))
          (LinMap.comp (tensorMap (tensorMap A.counit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
            (tensorMap V.coact (LinMap.id W.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspL]
    have hwireU : LinMap.comp (tensorSwap W.Mod V.mod.Mod)
        (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (tensorMap (tensorMap A.unit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))))) =
        tensorMap (tensorLid V.mod.Mod) (LinMap.id W.Mod) :=
      tensor_ext3_l fun r v w => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul v (W.act.toFun (tmul w (A.unit.toFun r))) = tmul (V.mod.Mod.smul r0 v) w
        rw [h1, tensor_tmul_smul_right, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap A.counit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
        (tensorMap V.coact (LinMap.id W.Mod)))) hwireU
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hfin, V.coact_counit, tensorMap_id]

lemma halfBraidOfYDLeftRight_right_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) (W : RightMod A.toBialgebra) :
    LinMap.comp (halfBraidOfYDLeftRight V W) (halfBraidInvOfYDLeftRight V W) =
      LinMap.id (tensorMod W.Mod V.mod.Mod) := by
  unfold halfBraidOfYDLeftRight halfBraidInvOfYDLeftRight
  simp only [linMap_comp_assoc]
  have h1 : LinMap.comp (tensorMap V.coact (LinMap.id W.Mod))
      (LinMap.comp (tensorSwap W.Mod V.mod.Mod)
        (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))))) =
      LinMap.comp (tensorSwap W.Mod (tensorMod A.Mod V.mod.Mod))
        (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id (tensorMod A.Mod V.mod.Mod))))
              (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) V.coact))))) :=
    tensor_ext3_r fun _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
      (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
        (LinMap.comp φ (tensorMap (LinMap.id W.Mod) V.coact))))) h1
  simp only [linMap_comp_assoc] at hs1 ⊢
  rw [hs1, tensorMap_comp, linMap_id_comp]
  have hco : LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact =
      LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact) := by
    have h0 := congrArg (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)) V.coact_coassoc
    rw [← linMap_comp_assoc (tensorAssoc A.Mod A.Mod V.mod.Mod) (tensorAssocInv A.Mod A.Mod V.mod.Mod),
        tensorAssoc_inv, linMap_id_comp] at h0
    exact h0.symm
  rw [hco]
  have hsp : tensorMap (LinMap.id W.Mod)
      (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact)) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod A.Mod V.mod.Mod))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) V.coact)) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
  rw [hsp]
  have hwire : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
          (LinMap.comp (tensorSwap W.Mod (tensorMod A.Mod V.mod.Mod))
            (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id (tensorMod A.Mod V.mod.Mod))))
                  (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod A.Mod V.mod.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap (tensorMap A.antipode (LinMap.id A.Mod)) (LinMap.id V.mod.Mod))))) := by
    let lhs := LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
          (LinMap.comp (tensorSwap W.Mod (tensorMod A.Mod V.mod.Mod))
            (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id (tensorMod A.Mod V.mod.Mod))))
                  (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod A.Mod V.mod.Mod))))))))
    let rhs := LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
          (tensorMap (LinMap.id W.Mod) (tensorMap (tensorMap A.antipode (LinMap.id A.Mod)) (LinMap.id V.mod.Mod)))))
    change lhs = rhs
    apply tensor_ext
    intro w x
    exact congrArg (fun φ => φ.toFun x)
      (tensor_ext3_l (f := fixLeftLin lhs w) (g := fixLeftLin rhs w) fun _ _ _ => rfl)
  have hs2 := congrArg (fun φ => LinMap.comp φ
    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.mod.Mod)))
      (tensorMap (LinMap.id W.Mod) V.coact))) hwire
  simp only [linMap_comp_assoc] at hs2 ⊢
  rw [hs2, W.act_assoc]
  rw [← linMap_comp_assoc (tensorMap (LinMap.comp W.act _) (LinMap.id V.mod.Mod)),
      tensorMap_comp, linMap_id_comp, linMap_comp_assoc, linMap_comp_assoc, tensorAssoc_inv, linMap_comp_id]
  have hpull : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorMap A.antipode (LinMap.id A.Mod)) (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.mod.Mod))))) =
      LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (tensorMap (LinMap.id W.Mod)
            (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.mod.Mod)))) := by
    rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    have hspA : tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.mod.Mod)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.mul (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul) (LinMap.id V.mod.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspA]
    have hww : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
        (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod) =
        LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap A.mul (LinMap.id V.mod.Mod)))) :=
      tensor_ext3_r fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul) (LinMap.id V.mod.Mod)))) hww
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  have hs3 := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id W.Mod) V.coact)) hpull
  simp only [linMap_comp_assoc] at hs3
  rw [hs3, A.antipode_left]
  have hfin : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) V.coact))) =
      tensorMap (LinMap.id W.Mod)
        (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact)) := by
    have hspU : tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.unit (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspU]
    have hspL : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorLid V.mod.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod)))
            (tensorMap (LinMap.id W.Mod) V.coact)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspL]
    have hwireU : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (tensorMap (LinMap.id W.Mod) (tensorMap A.unit (LinMap.id V.mod.Mod)))) =
        tensorMap (LinMap.id W.Mod) (tensorLid V.mod.Mod) :=
      tensor_ext3_r fun w r v => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul (W.act.toFun (tmul w (A.unit.toFun r))) v = tmul w (V.mod.Mod.smul r0 v)
        rw [h1, tensor_tmul_smul_right, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, tensor_tmul_smul_left, ← tensor_tmul_smul_right]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod)))
        (tensorMap (LinMap.id W.Mod) V.coact))) hwireU
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hfin, V.coact_counit, tensorMap_id]

def ofYDLeftRight {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) : RightDrinfeldMod A.toBialgebra where
  obj := V.mod
  halfBraid W :=
    { toLin := halfBraidOfYDLeftRight V W
      invLin := halfBraidInvOfYDLeftRight V W
      left_inv := halfBraidOfYDLeftRight_left_inv V W
      right_inv := halfBraidOfYDLeftRight_right_inv V W }
  halfBraid_act W := by
    unfold halfBraidOfYDLeftRight diagRightAct
    have hL : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (LinMap.comp (tensorMap V.coact (LinMap.id W.Mod))
              (LinMap.comp (tensorMap V.mod.act W.act)
                (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))))) =
        LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (LinMap.comp (tensorMap (ydLeftRightLHS V.mod V.coact) (LinMap.id W.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                  (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                    (tensorAssoc V.mod.Mod W.Mod A.Mod)))))) := by
      unfold ydLeftRightLHS
      have h1 : LinMap.comp (tensorMap V.coact (LinMap.id W.Mod)) (tensorMap V.mod.act W.act) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) W.act)
            (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod))) := by
        rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_id_comp]
      have h2 : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) W.act))) =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
                  (LinMap.comp (tensorMap (tensorAssocInv A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))
                    (LinMap.comp (tensorMap (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod) (LinMap.id W.Mod))
                      (LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
                        (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod)))))))) :=
        tensor_ext4_lr fun _ _ _ _ => rfl
      have hstep := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
          (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))) h2
      simp only [linMap_comp_assoc] at hstep ⊢
      rw [← linMap_comp_assoc (tensorMap V.coact (LinMap.id W.Mod)) (tensorMap V.mod.act W.act), h1]
      simp only [linMap_comp_assoc]
      rw [hstep, W.act_assoc]
      rw [← linMap_comp_assoc (tensorMap (LinMap.comp W.act _) (LinMap.id V.mod.Mod)),
          tensorMap_comp, linMap_id_comp, linMap_comp_assoc, linMap_comp_assoc, tensorAssoc_inv, linMap_comp_id]
      have hcomm1 : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
              (LinMap.comp (tensorMap (tensorAssocInv A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))
                (tensorMap (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod) (LinMap.id W.Mod))))) =
          LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                (tensorMap (LinMap.comp (tensorMap A.mul (LinMap.id V.mod.Mod))
                  (LinMap.comp (tensorAssocInv A.Mod A.Mod V.mod.Mod)
                    (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod))) (LinMap.id W.Mod)))) :=
        tensor_ext4_ll fun _ _ _ _ => rfl
      have hcomm2 : LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
              (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))) =
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id V.mod.Mod) A.comul))) (LinMap.id W.Mod))
            (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                (tensorAssoc V.mod.Mod W.Mod A.Mod))) := by
        have hwire2 : LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
                (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod))) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id A.Mod))
              (tensorAssocInv V.mod.Mod A.Mod A.Mod)) (LinMap.id W.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod A.Mod A.Mod) W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
                  (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod)))) :=
          tensor_ext4_lr fun _ _ _ _ => rfl
        have hstep2 := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)) hwire2
        simp only [linMap_comp_assoc] at hstep2 ⊢
        rw [hstep2]
        have hpush : LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod A.Mod A.Mod) W.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul))) =
            LinMap.comp (tensorMap (tensorMap (LinMap.id V.mod.Mod) A.comul) (LinMap.id W.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                  (tensorAssoc V.mod.Mod W.Mod A.Mod))) :=
          tensor_ext3_l fun _ _ _ => rfl
        rw [hpush, ← linMap_comp_assoc (tensorMap _ (LinMap.id W.Mod)), tensorMap_comp, linMap_id_comp]
        simp only [linMap_comp_assoc]
      have hs3 := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
              (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))))) hcomm1
      simp only [linMap_comp_assoc] at hs3
      rw [hs3, hcomm2, ← linMap_comp_assoc (tensorMap _ (LinMap.id W.Mod)), tensorMap_comp, linMap_id_comp]
      simp only [linMap_comp_assoc]
    have hR : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (LinMap.comp (tensorMap (ydLeftRightRHS V.mod V.coact) (LinMap.id W.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                  (tensorAssoc V.mod.Mod W.Mod A.Mod)))))) =
        LinMap.comp (tensorMap W.act V.mod.act)
          (LinMap.comp (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul)
              (tensorMap (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
                (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
                  (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                    (tensorMap V.coact (LinMap.id W.Mod))))) (LinMap.id A.Mod)))) := by
      unfold ydLeftRightRHS
      have hL2 : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (LinMap.comp (tensorMap (LinMap.comp (tensorMap A.mul V.mod.act)
                (LinMap.comp (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))) (LinMap.id W.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                  (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                    (tensorAssoc V.mod.Mod W.Mod A.Mod)))))) =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) V.mod.act)
            (LinMap.comp
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                (LinMap.comp (tensorInterchange (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                             (LinMap.id (tensorMod A.Mod A.Mod)))))
              (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) := by
        have hsp1 : tensorMap (LinMap.comp (tensorMap A.mul V.mod.act)
            (LinMap.comp (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))) (LinMap.id W.Mod) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap A.mul V.mod.act) (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod)) (LinMap.id W.Mod))
              (tensorMap (tensorMap V.coact A.comul) (LinMap.id W.Mod)) := by
          rw [tensorMap_comp, linMap_id_comp, linMap_comp_assoc]
        rw [hsp1]
        have hpush : LinMap.comp (tensorMap (tensorMap V.coact A.comul) (LinMap.id W.Mod))
            (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                (tensorAssoc V.mod.Mod W.Mod A.Mod))) =
            LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) (tensorMod A.Mod A.Mod) W.Mod)
              (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorAssoc (tensorMod A.Mod V.mod.Mod) W.Mod (tensorMod A.Mod A.Mod))
                  (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul))) :=
          tensor_ext3_l fun _ _ _ => rfl
        simp only [linMap_comp_assoc]
        rw [hpush]
        have hww : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                (LinMap.comp (tensorMap (LinMap.comp (tensorMap A.mul V.mod.act) (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod)) (LinMap.id W.Mod))
                  (LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) (tensorMod A.Mod A.Mod) W.Mod)
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
                      (tensorAssoc (tensorMod A.Mod V.mod.Mod) W.Mod (tensorMod A.Mod A.Mod))))))) =
            LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) V.mod.act)
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                (LinMap.comp (tensorInterchange (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                             (LinMap.id (tensorMod A.Mod A.Mod))))) :=
          tensor_ext5_lrr fun _ _ _ _ _ => rfl
        have := congrArg (fun φ => LinMap.comp φ (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) hww
        simp only [linMap_comp_assoc] at this ⊢
        exact this
      have hR2 : LinMap.comp (tensorMap W.act V.mod.act)
          (LinMap.comp (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul)
              (tensorMap (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
                (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
                  (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                    (tensorMap V.coact (LinMap.id W.Mod))))) (LinMap.id A.Mod)))) =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) V.mod.act)
            (LinMap.comp
              (LinMap.comp (tensorInterchange (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod A.Mod)
                (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                           (LinMap.id (tensorMod A.Mod A.Mod))))
              (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) := by
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
        have hsp : tensorMap (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                  (tensorMap V.coact (LinMap.id W.Mod))))) A.comul =
            LinMap.comp (tensorMap (tensorMap W.act (LinMap.id V.mod.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                                      (LinMap.id (tensorMod A.Mod A.Mod)))
                (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) := by
          rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp, linMap_comp_assoc]
        rw [hsp]
        simp only [linMap_comp_assoc]
        rw [← linMap_comp_assoc (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod) (tensorMap (tensorMap W.act (LinMap.id V.mod.Mod)) _),
            ← tensorMap_id A.Mod A.Mod, tensorInterchange_nat]
        simp only [linMap_comp_assoc]
        rw [← linMap_comp_assoc (tensorMap W.act V.mod.act), tensorMap_comp, tensorMap_id, linMap_comp_id]
      rw [hL2, hR2, W.act_assoc]
      have hspA : tensorMap (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))) V.mod.act =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) V.mod.act)
            (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.mod.Mod A.Mod))) := by
        rw [tensorMap_comp, linMap_comp_id, linMap_comp_assoc]
      rw [hspA]
      simp only [linMap_comp_assoc]
    simp only [linMap_comp_assoc] at hL hR ⊢
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDLeftRight
    have h1 : LinMap.comp (tensorMap V.coact (LinMap.id _)) (tensorMap (LinMap.id V.mod.Mod) f.toLin) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) f.toLin) (tensorMap V.coact (LinMap.id _)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_id_comp, linMap_comp_id]
    simp only [linMap_comp_assoc]
    rw [h1, ← linMap_comp_assoc (tensorSwap (tensorMod A.Mod V.mod.Mod) _), tensorSwap_nat,
        linMap_comp_assoc, ← linMap_comp_assoc (tensorAssocInv _ A.Mod V.mod.Mod),
        ← tensorMap_id A.Mod V.mod.Mod,
        tensorAssocInv_nat f.toLin (LinMap.id A.Mod) (LinMap.id V.mod.Mod),
        linMap_comp_assoc, ← linMap_comp_assoc (tensorMap _ (LinMap.id V.mod.Mod)),
        tensorMap_comp, linMap_id_comp, ← f.map_act]
    have hsplit : tensorMap (LinMap.comp f.toLin W₁.act) (LinMap.id V.mod.Mod) =
        LinMap.comp (tensorMap f.toLin (LinMap.id V.mod.Mod)) (tensorMap W₁.act (LinMap.id V.mod.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsplit]
    simp only [linMap_comp_assoc]
  halfBraid_unit := by
    unfold halfBraidOfYDLeftRight
    dsimp only [RightMod.unit]
    have hwire : LinMap.comp (tensorMap (trivRightAct A.toBialgebra (KMod.self k)) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv (KMod.self k) A.Mod V.mod.Mod)
          (tensorSwap (tensorMod A.Mod V.mod.Mod) (KMod.self k))) =
        LinMap.comp (tensorSwap V.mod.Mod (KMod.self k))
          (tensorMap (LinMap.comp (tensorLid V.mod.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod)))
                     (LinMap.id (KMod.self k))) :=
      tensor_ext3_l fun a v r => by
        let ea : k.Carrier := A.counit.toFun a
        change tmul ((KMod.self k).smul ea r) v = tmul r (V.mod.Mod.smul ea v)
        rw [tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    have hstep := congrArg (fun φ => LinMap.comp φ (tensorMap V.coact (LinMap.id (KMod.self k)))) hwire
    simp only [linMap_comp_assoc] at hstep
    rw [hstep, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, V.coact_counit, tensorMap_id, linMap_comp_id]
  halfBraid_hex W₁ W₂ actAssoc actUnit := by
    unfold halfBraidOfYDLeftRight diagRightAct
    -- Use tensor_ext3_r to fix v, w₁, w₂, then compare linear maps applied to V.coact v!
    apply tensor_ext3_r
    intro v w₁ w₂
    let fL : LinMap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod)
        (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
      LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))
              (fixRightLin (LinMap.id (tensorMod (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))) (tmul w₁ w₂)))))
    let fR : LinMap (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod))
        (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
      LinMap.comp (tensorMap (fixLeftLin W₁.act w₁)
          (LinMap.comp (tensorMap (fixLeftLin W₂.act w₂) (LinMap.id V.mod.Mod)) (LinMap.id (tensorMod A.Mod V.mod.Mod))))
        (LinMap.id (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod)))
    have hLHS_eq : (LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
          (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))
              (tensorMap V.coact (LinMap.id (tensorMod W₁.Mod W₂.Mod))))))).toFun (tmul v (tmul w₁ w₂)) =
        fL.toFun ((LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact).toFun v) := by
      have hlin : LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))
                (fixRightLin (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))) (tmul w₁ w₂))))) =
          LinMap.comp fL (tensorMap A.comul (LinMap.id V.mod.Mod)) :=
        tensor_ext fun _ _ => rfl
      exact congrArg (fun φ => φ.toFun (V.coact.toFun v)) hlin
    have hRHS_eq : (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap W₂.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W₂.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₂.Mod)
                (tensorMap V.coact (LinMap.id W₂.Mod))))))
        (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W₁.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₁.Mod)
                (tensorMap V.coact (LinMap.id W₁.Mod))))) (LinMap.id W₂.Mod))
            (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)))).toFun (tmul v (tmul w₁ w₂)) =
        fR.toFun ((LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact).toFun v) := by
      have hlin : LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorMap W₂.act (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W₂.Mod A.Mod V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₂.Mod)
                  (tensorMap V.coact (LinMap.id W₂.Mod))))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W₁.Mod A.Mod V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₁.Mod)
                  (fixRightLin (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) W₁.Mod)) w₁)))) (LinMap.id W₂.Mod))
              (fixRightLin (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) W₂.Mod)) w₂))) =
          LinMap.comp fR (tensorMap (LinMap.id A.Mod) V.coact) :=
        tensor_ext fun a v' => by
          have hinner : LinMap.comp (tensorMap (LinMap.id W₁.Mod)
                (LinMap.comp (tensorMap W₂.act (LinMap.id V.mod.Mod))
                  (LinMap.comp (tensorAssocInv W₂.Mod A.Mod V.mod.Mod)
                    (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₂.Mod)
                      (fixRightLin (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) W₂.Mod)) w₂)))))
              (fixLeftLin (LinMap.id (tensorMod W₁.Mod (tensorMod A.Mod V.mod.Mod))) (W₁.act.toFun (tmul w₁ a))) =
              LinMap.comp fR (fixLeftLin (LinMap.id (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod))) a) :=
            tensor_ext fun _ _ => rfl
          exact congrArg (fun φ => φ.toFun (V.coact.toFun v')) hinner
      exact congrArg (fun φ => φ.toFun (V.coact.toFun v)) hlin
    have hcomp : LinMap.comp fL (tensorAssocInv A.Mod A.Mod V.mod.Mod) = fR :=
      tensor_ext3_r fun _ _ _ => rfl
    rw [hLHS_eq, hRHS_eq, V.coact_coassoc]
    exact congrArg (fun φ => φ.toFun ((LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact).toFun v)) hcomp

lemma part1_ZModRight_equiv (k : CRing) (A : HopfAlgebra k) :
    ∃ (toYD : RightDrinfeldMod A.toBialgebra → YDLeftRight A.toBialgebra)
      (ofYD : YDLeftRight A.toBialgebra → RightDrinfeldMod A.toBialgebra),
      (∀ Z, ∃ h : (toYD Z).mod = Z.obj,
        h ▸ (toYD Z).coact = extractLeftCoact Z) ∧
      (∀ V, ∃ h : (ofYD V).obj = V.mod,
        ∀ W, h ▸ ((ofYD V).halfBraid W).toLin = halfBraidOfYDLeftRight V W) ∧
      (∀ Z, ofYD (toYD Z) = Z) ∧
      (∀ V, toYD (ofYD V) = V) ∧
      (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
        IsZModRightHom Z₁ Z₂ f ↔
          LinMap.comp (extractLeftCoact Z₂) f.toLin =
            LinMap.comp (tensorMap (LinMap.id A.Mod) f.toLin) (extractLeftCoact Z₁)) := by
  refine ⟨toYDLeftRight, ofYDLeftRight, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact rightDrinfeldMod_ext rfl fun W => (rightDrinfeldMod_halfBraid_eq Z W).symm
  · intro V
    refine ydLeftRight_ext rfl ?_
    change LinMap.comp (halfBraidOfYDLeftRight V (RightMod.regular A.toBialgebra))
        (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.unit) (tensorRidInv V.mod.Mod)) = V.coact
    unfold halfBraidOfYDLeftRight
    dsimp only [RightMod.regular]
    have h1 : LinMap.comp (tensorMap V.coact (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.unit) (tensorRidInv V.mod.Mod)) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) A.unit)
          (LinMap.comp (tensorRidInv (tensorMod A.Mod V.mod.Mod)) V.coact) := by
      rw [← linMap_comp_assoc, tensorMap_comp, linMap_comp_id, linMap_id_comp]
      have hsp : tensorMap V.coact A.unit =
          LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) A.unit)
            (tensorMap V.coact (LinMap.id (KMod.self k))) := by
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
      rw [hsp, linMap_comp_assoc, tensorRidInv_nat V.coact]
    have h2 : LinMap.comp (tensorMap A.mul (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) A.unit)
              (tensorRidInv (tensorMod A.Mod V.mod.Mod))))) =
        LinMap.id (tensorMod A.Mod V.mod.Mod) :=
      tensor_ext fun a v => by
        change tmul (A.mul.toFun (tmul (A.unit.toFun k.one) a)) v = tmul a v
        have h1a : A.mul.toFun (tmul (A.unit.toFun k.one) a) = a :=
          congrArg (fun φ => φ.toFun a) A.one_mul
        rw [h1a]
    simp only [linMap_comp_assoc]
    rw [h1]
    have hs := congrArg (fun φ => LinMap.comp φ V.coact) h2
    simp only [linMap_comp_assoc, linMap_id_comp] at hs
    exact hs
  · intro Z₁ Z₂ f
    constructor
    · intro h
      exact linMap_ext fun v =>
        (congrArg (fun φ => φ.toFun (tmul v (A.unit.toFun k.one))) (h (RightMod.regular A.toBialgebra))).symm
    · intro hco W
      rw [rightDrinfeldMod_halfBraid_eq Z₁ W, rightDrinfeldMod_halfBraid_eq Z₂ W]
      simp only [linMap_comp_assoc]
      have h1 : LinMap.comp (tensorMap (extractLeftCoact Z₂) (LinMap.id W.Mod))
          (tensorMap f.toLin (LinMap.id W.Mod)) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id A.Mod) f.toLin) (LinMap.id W.Mod))
            (tensorMap (extractLeftCoact Z₁) (LinMap.id W.Mod)) := by
        rw [tensorMap_comp, hco, ← tensorMap_comp (tensorMap (LinMap.id A.Mod) f.toLin)]
      rw [h1]
      have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin)
          (LinMap.comp (tensorMap W.act (LinMap.id Z₁.obj.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod Z₁.obj.Mod)
              (tensorSwap (tensorMod A.Mod Z₁.obj.Mod) W.Mod))) =
          LinMap.comp (tensorMap W.act (LinMap.id Z₂.obj.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod Z₂.obj.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod Z₂.obj.Mod) W.Mod)
                (tensorMap (tensorMap (LinMap.id A.Mod) f.toLin) (LinMap.id W.Mod)))) :=
        tensor_ext3_l fun _ _ _ => rfl
      have := congrArg (fun φ => LinMap.comp φ (tensorMap (extractLeftCoact Z₁) (LinMap.id W.Mod))) hww
      simp only [linMap_comp_assoc] at this ⊢
      exact this

-- ============================================================================
-- Section 4: Diagonal Tensor Comodules & Part (2): Z_l(M^A) ≅ _A YD^A
-- ============================================================================

lemma leftDrinfeldComod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : LeftDrinfeldComod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hhb : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with | mk o₁ hb₁ _ _ _ _ =>
  cases Z₂ with | mk o₂ hb₂ _ _ _ _ =>
  dsimp at hobj
  subst hobj
  have h : hb₁ = hb₂ := funext fun W => linIso_ext (hhb W)
  subst h
  rfl

lemma ydLeftModRightComod_ext {k : CRing} {A : Bialgebra k}
    {V₁ V₂ : YDLeftModRightComod A}
    (hco : V₁.comod = V₂.comod)
    (hact : hco ▸ V₁.act = V₂.act) :
    V₁ = V₂ := by
  cases V₁ with | mk c₁ a₁ _ _ _ =>
  cases V₂ with | mk c₂ a₂ _ _ _ =>
  dsimp at hco
  subst hco
  dsimp at hact
  subst hact
  rfl

lemma diagRightCoact_coassoc {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightComod A) :
    LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (diagRightCoact W₁ W₂) =
      LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
        (LinMap.comp (tensorMap (diagRightCoact W₁ W₂) (LinMap.id A.Mod)) (diagRightCoact W₁ W₂)) := by
  unfold diagRightCoact
  rw [← linMap_comp_assoc (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul),
      tensorMap_comp, linMap_id_comp, A.comul_mul]
  have hsp : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorMap A.mul A.mul)
        (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
          (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))) := by
    rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
  rw [hsp]
  simp only [linMap_comp_assoc]
  have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
      (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact)) =
      LinMap.comp (tensorInterchange W₁.Mod (tensorMod A.Mod A.Mod) W₂.Mod (tensorMod A.Mod A.Mod))
        (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.comul) W₁.coact)
                   (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.comul) W₂.coact)) := by
    rw [← tensorMap_id W₁.Mod W₂.Mod, ← linMap_comp_assoc, ← tensorInterchange_nat,
        linMap_comp_assoc, tensorMap_comp]
  rw [hL, W₁.coact_coassoc, W₂.coact_coassoc]
  have hspA : tensorMap (LinMap.comp (tensorAssoc W₁.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact))
                        (LinMap.comp (tensorAssoc W₂.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)) =
      LinMap.comp (tensorMap (tensorAssoc W₁.Mod A.Mod A.Mod) (tensorAssoc W₂.Mod A.Mod A.Mod))
        (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                   (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)) :=
    (tensorMap_comp _ _ _ _).symm
  rw [hspA]
  have hR : LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
      (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact))) (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
          (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact)))) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
        (LinMap.comp
          (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod)))
          (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                     (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact))) := by
    have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact))) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap W₁.coact W₂.coact) (LinMap.id A.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hsp1]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (tensorMap W₁.coact W₂.coact) (LinMap.id A.Mod)),
        tensorMap_comp, linMap_comp_id, linMap_id_comp]
    have hsp2 : tensorMap (tensorMap W₁.coact W₂.coact) A.mul =
        LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.mul)
          (tensorMap (tensorMap W₁.coact W₂.coact) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))) := by
      rw [tensorMap_id, tensorMap_comp, linMap_id_comp, linMap_comp_id]
    rw [hsp2]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (tensorMap W₁.coact W₂.coact) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))),
        ← tensorInterchange_nat, linMap_comp_assoc, tensorMap_comp]
    have hwireR : LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.mul))) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
          (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))) := by
      apply tensor_ext3_r
      intro p b₁ b₂
      have hp : fixRightLin
          (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) (LinMap.id A.Mod))
              (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id A.Mod))
                (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.mul)))) (tmul b₁ b₂) =
          fixRightLin
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod))))) (tmul b₁ b₂) :=
        tensor_ext4_lr fun _ _ _ _ => rfl
      exact congrArg (fun φ => φ.toFun p) hp
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod)
        (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                   (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)))) hwireR
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hR]
  have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
      (LinMap.comp (tensorInterchange W₁.Mod (tensorMod A.Mod A.Mod) W₂.Mod (tensorMod A.Mod A.Mod))
        (tensorMap (tensorAssoc W₁.Mod A.Mod A.Mod) (tensorAssoc W₂.Mod A.Mod A.Mod))) =
      LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
        (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
          (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod)) := by
    let lhs := LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
      (LinMap.comp (tensorInterchange W₁.Mod (tensorMod A.Mod A.Mod) W₂.Mod (tensorMod A.Mod A.Mod))
        (tensorMap (tensorAssoc W₁.Mod A.Mod A.Mod) (tensorAssoc W₂.Mod A.Mod A.Mod)))
    let rhs := LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
        (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod))
    change lhs = rhs
    apply tensor_ext
    intro x y
    exact congrArg (fun φ => φ.toFun y)
      (tensor_ext3_l (f := fixLeftLin lhs x) (g := fixLeftLin rhs x) fun b₁ b₂ b₃ =>
        congrArg (fun φ => φ.toFun x)
          (tensor_ext3_l (f := fixRightLin lhs (tmul (tmul b₁ b₂) b₃))
                         (g := fixRightLin rhs (tmul (tmul b₁ b₂) b₃)) fun _ _ _ => rfl))
  have hs := congrArg (fun φ => LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
    (LinMap.comp φ (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                              (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)))) hwire
  simp only [linMap_comp_assoc] at hs ⊢
  exact hs

lemma diagRightCoact_counit {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightComod A) :
    LinMap.comp (tensorRid (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.counit) (diagRightCoact W₁ W₂)) =
      LinMap.id (tensorMod W₁.Mod W₂.Mod) := by
  unfold diagRightCoact
  rw [← linMap_comp_assoc (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.counit),
      tensorMap_comp, linMap_id_comp, A.counit_mul]
  have hsp : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit)) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorLid (KMod.self k)))
        (tensorMap (tensorMap (LinMap.id W₁.Mod) (LinMap.id W₂.Mod)) (tensorMap A.counit A.counit)) := by
    rw [tensorMap_id, tensorMap_comp, linMap_id_comp]
  rw [hsp]
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorMap (tensorMap (LinMap.id W₁.Mod) (LinMap.id W₂.Mod)) (tensorMap A.counit A.counit)),
      ← tensorInterchange_nat, linMap_comp_assoc, tensorMap_comp]
  have hwire : LinMap.comp (tensorRid (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorLid (KMod.self k)))
        (tensorInterchange W₁.Mod (KMod.self k) W₂.Mod (KMod.self k))) =
      tensorMap (tensorRid W₁.Mod) (tensorRid W₂.Mod) :=
    tensor_ext4_lr fun w₁ r₁ w₂ r₂ => by
      let r1 : k.Carrier := r₁
      let r2 : k.Carrier := r₂
      change (tensorMod W₁.Mod W₂.Mod).smul (k.mul r1 r2) (tmul w₁ w₂) =
        tmul (W₁.Mod.smul r1 w₁) (W₂.Mod.smul r2 w₂)
      rw [tensor_tmul_smul_left, tensor_tmul_smul_right, (tensorMod W₁.Mod W₂.Mod).mul_smul]
  have hs := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.counit) W₁.coact)
               (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.counit) W₂.coact))) hwire
  simp only [linMap_comp_assoc] at hs ⊢
  rw [hs, tensorMap_comp, W₁.coact_counit, W₂.coact_counit, tensorMap_id]

def tensorRightComod {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightComod A) : RightComod A where
  Mod := tensorMod W₁.Mod W₂.Mod
  coact := diagRightCoact W₁ W₂
  coact_coassoc := diagRightCoact_coassoc W₁ W₂
  coact_counit := diagRightCoact_counit W₁ W₂

def trivRightComod {k : CRing} (A : Bialgebra k) (M : KMod k) : RightComod A where
  Mod := M
  coact := trivRightCoact A M
  coact_coassoc := by
    unfold trivRightCoact
    exact linMap_ext fun m => by
      have hcu : A.comul.toFun (A.unit.toFun k.one) = tmul (A.unit.toFun k.one) (A.unit.toFun k.one) :=
        congrArg (fun φ => φ.toFun k.one) A.comul_unit
      exact congrArg (tmul m) hcu
  coact_counit := by
    unfold trivRightCoact
    exact linMap_ext fun m => by
      have hcu : A.counit.toFun (A.unit.toFun k.one) = k.one :=
        congrArg (fun φ => φ.toFun k.one) A.counit_unit
      change M.smul (A.counit.toFun (A.unit.toFun k.one)) m = m
      exact (congrArg (fun r => M.smul r m) hcu).trans (M.one_smul m)

def rightComodTrivElemHom {k : CRing} (A : Bialgebra k) (M : KMod k) (m : M.Carrier) :
    RightComodHom (RightComod.unit A) (trivRightComod A M) where
  toLin :=
    { toFun := fun r => M.smul r m
      map_add := fun r₁ r₂ => M.add_smul r₁ r₂ m
      map_smul := fun r s => M.mul_smul r s m }
  map_coact := linMap_ext fun r => by
    let r0 : k.Carrier := r
    change tmul (M.smul r0 m) (A.unit.toFun k.one) = tmul (M.smul r0 m) (A.unit.toFun k.one)
    rfl

def rightComodUnitHom {k : CRing} (A : Bialgebra k) :
    RightComodHom (RightComod.unit A) (RightComod.regular A) where
  toLin := A.unit
  map_coact := by
    dsimp only [RightComod.unit, RightComod.regular, trivRightCoact]
    rw [A.comul_unit]
    exact linMap_ext fun r => by
      let oneK : (KMod.self k).Carrier := k.one
      let r0 : k.Carrier := r
      have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
        have hr : r = (KMod.self k).smul r0 oneK :=
          (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
        calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
          _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
      change tmul (A.unit.toFun oneK) (A.unit.toFun r) = tmul (A.unit.toFun r) (A.unit.toFun oneK)
      rw [h1, tensor_tmul_smul_right, ← tensor_tmul_smul_left]

def rightComodMulHom {k : CRing} (A : Bialgebra k) :
    RightComodHom (tensorRightComod (RightComod.regular A) (RightComod.regular A))
                  (RightComod.regular A) where
  toLin := A.mul
  map_coact := by
    dsimp only [RightComod.regular, tensorRightComod, diagRightCoact]
    rw [A.comul_mul]
    rw [← linMap_comp_assoc (tensorMap A.mul (LinMap.id A.Mod)),
        tensorMap_comp, linMap_comp_id, linMap_id_comp]

def rightComodCoactHom {k : CRing} {A : Bialgebra k} (W : RightComod A) :
    RightComodHom W (tensorRightComod (trivRightComod A W.Mod) (RightComod.regular A)) where
  toLin := W.coact
  map_coact := by
    dsimp only [tensorRightComod, trivRightComod, RightComod.regular, diagRightCoact, trivRightCoact]
    have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W.Mod A.Mod A.Mod A.Mod)
          (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod)) A.comul)) =
        LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (tensorMap (LinMap.id W.Mod) A.comul) := by
      have hsp : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod)) A.comul =
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorMap (LinMap.id W.Mod) A.comul) := by
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
      rw [hsp]
      have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.mul)
          (LinMap.comp (tensorInterchange W.Mod A.Mod A.Mod A.Mod)
            (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod))
                       (LinMap.id (tensorMod A.Mod A.Mod)))) =
          tensorAssocInv W.Mod A.Mod A.Mod :=
        tensor_ext3_r fun w a₁ a₂ => by
          change tmul (tmul w a₁) (A.mul.toFun (tmul (A.unit.toFun k.one) a₂)) = tmul (tmul w a₁) a₂
          have h1a : A.mul.toFun (tmul (A.unit.toFun k.one) a₂) = a₂ :=
            congrArg (fun φ => φ.toFun a₂) A.one_mul
          rw [h1a]
      have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id W.Mod) A.comul)) hwire
      simp only [linMap_comp_assoc] at this ⊢
      exact this
    have hs := congrArg (fun φ => LinMap.comp φ W.coact) h1
    simp only [linMap_comp_assoc] at hs ⊢
    rw [hs, W.coact_coassoc, ← linMap_comp_assoc (tensorAssocInv W.Mod A.Mod A.Mod) (tensorAssoc W.Mod A.Mod A.Mod),
        tensorAssocInv_assoc, linMap_id_comp]

lemma leftDrinfeldComod_triv {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldComod A) (M : KMod k) :
    (Z.halfBraid (trivRightComod A M)).toLin = tensorSwap M Z.obj.Mod := by
  apply tensor_ext
  intro m v
  have hnat := congrArg (fun φ => φ.toFun (tmul k.one v))
    (Z.halfBraid_nat (rightComodTrivElemHom A M m))
  have hm : M.smul k.one m = m := M.one_smul m
  change (Z.halfBraid (trivRightComod A M)).toLin.toFun (tmul (M.smul k.one m) v) =
    (tensorMap (LinMap.id Z.obj.Mod) (rightComodTrivElemHom A M m).toLin).toFun
      ((Z.halfBraid (RightComod.unit A)).toLin.toFun (tmul k.one v)) at hnat
  rw [hm, Z.halfBraid_unit] at hnat
  change (Z.halfBraid (trivRightComod A M)).toLin.toFun (tmul m v) = tmul v (M.smul k.one m) at hnat
  rw [hm] at hnat
  exact hnat

lemma leftDrinfeldComod_halfBraid_eq {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldComod A) (W : RightComod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorSwap W.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (extractLeftAct Z))
          (LinMap.comp (tensorAssoc W.Mod A.Mod Z.obj.Mod)
            (tensorMap W.coact (LinMap.id Z.obj.Mod)))) := by
  let cW : LinMap (tensorMod W.Mod Z.obj.Mod) (tensorMod Z.obj.Mod W.Mod) := (Z.halfBraid W).toLin
  let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
    (Z.halfBraid (RightComod.regular A)).toLin
  let cT : LinMap (tensorMod W.Mod Z.obj.Mod) (tensorMod Z.obj.Mod W.Mod) :=
    (Z.halfBraid (trivRightComod A W.Mod)).toLin
  let cTA : LinMap (tensorMod (tensorMod W.Mod A.Mod) Z.obj.Mod)
      (tensorMod Z.obj.Mod (tensorMod W.Mod A.Mod)) :=
    (Z.halfBraid (tensorRightComod (trivRightComod A W.Mod) (RightComod.regular A))).toLin
  have hnat : LinMap.comp cTA (tensorMap W.coact (LinMap.id Z.obj.Mod)) =
      LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.coact) cW :=
    Z.halfBraid_nat (rightComodCoactHom W)
  have hhex : LinMap.comp (tensorAssocInv Z.obj.Mod W.Mod A.Mod) cTA =
      LinMap.comp (tensorMap cT (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) cA) (tensorAssoc W.Mod A.Mod Z.obj.Mod))) :=
    Z.halfBraid_hex (trivRightComod A W.Mod) (RightComod.regular A)
      (diagRightCoact_coassoc (trivRightComod A W.Mod) (RightComod.regular A))
      (diagRightCoact_counit (trivRightComod A W.Mod) (RightComod.regular A))
  have hcT : cT = tensorSwap W.Mod Z.obj.Mod := leftDrinfeldComod_triv Z W.Mod
  rw [hcT] at hhex
  have hproj : LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)))
      (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.coact) cW) = cW := by
    rw [← linMap_comp_assoc, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, W.coact_counit,
        tensorMap_id, linMap_id_comp]
  have hstep := congrArg (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)))) hnat
  rw [hproj] at hstep
  change cW = _
  rw [← hstep]
  have hcTA : cTA = LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) cA) (tensorAssoc W.Mod A.Mod Z.obj.Mod)))) := by
    have h0 := congrArg (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)) hhex
    rw [← linMap_comp_assoc (tensorAssoc Z.obj.Mod W.Mod A.Mod) (tensorAssocInv Z.obj.Mod W.Mod A.Mod),
        tensorAssoc_inv, linMap_id_comp] at h0
    exact h0
  rw [hcTA]
  have hwire : LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)))
      (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
          (tensorAssocInv W.Mod Z.obj.Mod A.Mod))) =
      LinMap.comp (tensorSwap W.Mod Z.obj.Mod)
        (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit))) :=
    tensor_ext3_r fun w v a => by
      let ea : k.Carrier := A.counit.toFun a
      change tmul v (W.Mod.smul ea w) = tmul (Z.obj.Mod.smul ea v) w
      rw [tensor_tmul_smul_right, ← tensor_tmul_smul_left]
  have hs := congrArg (fun φ => LinMap.comp φ
    (LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
      (LinMap.comp (tensorAssoc W.Mod A.Mod Z.obj.Mod) (tensorMap W.coact (LinMap.id Z.obj.Mod))))) hwire
  simp only [linMap_comp_assoc] at hs ⊢
  rw [hs, ← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) _), tensorMap_comp, linMap_id_comp]
  rfl

def toYDLeftModRightComod {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldComod A) : YDLeftModRightComod A where
  comod := Z.obj
  act := extractLeftAct Z
  act_assoc := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    let cAA : LinMap (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod)
        (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod)) :=
      (Z.halfBraid (tensorRightComod (RightComod.regular A) (RightComod.regular A))).toLin
    have hnat : LinMap.comp cA (tensorMap A.mul (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul) cAA :=
      Z.halfBraid_nat (rightComodMulHom A)
    have hhex : LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod) cAA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod))) :=
      Z.halfBraid_hex (RightComod.regular A) (RightComod.regular A)
        (diagRightCoact_coassoc (RightComod.regular A) (RightComod.regular A))
        (diagRightCoact_counit (RightComod.regular A) (RightComod.regular A))
    have hcAA : cAA = LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod)))) := by
      have h0 := congrArg (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)) hhex
      rw [← linMap_comp_assoc (tensorAssoc Z.obj.Mod A.Mod A.Mod) (tensorAssocInv Z.obj.Mod A.Mod A.Mod),
          tensorAssoc_inv, linMap_id_comp] at h0
      exact h0
    change LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
          (LinMap.comp cA (tensorMap A.mul (LinMap.id Z.obj.Mod)))) =
      LinMap.comp (extractLeftAct Z)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftAct Z))
          (tensorAssoc A.Mod A.Mod Z.obj.Mod))
    rw [hnat, hcAA]
    rw [← linMap_comp_assoc (tensorMap (LinMap.id Z.obj.Mod) A.counit),
        tensorMap_comp, linMap_id_comp, A.counit_mul]
    have hwire1 : LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit)))
          (tensorAssoc Z.obj.Mod A.Mod A.Mod)) =
        LinMap.comp (tensorRid Z.obj.Mod)
          (LinMap.comp (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.counit)
            (LinMap.id (tensorMod (tensorMod Z.obj.Mod A.Mod) A.Mod))) :=
      tensor_ext3_l fun v a₁ a₂ => by
        let e1 : k.Carrier := A.counit.toFun a₁
        let e2 : k.Carrier := A.counit.toFun a₂
        change Z.obj.Mod.smul (k.mul e1 e2) v = Z.obj.Mod.smul e2 (Z.obj.Mod.smul e1 v)
        rw [k.mul_comm e1 e2, Z.obj.Mod.mul_smul]
    rw [linMap_comp_id] at hwire1
    have hs1 := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod))))) hwire1
    simp only [linMap_comp_assoc] at hs1 ⊢
    rw [hs1, ← linMap_comp_assoc (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.counit),
        tensorMap_comp, linMap_comp_id]
    have hwire2 :
        LinMap.comp (tensorRid Z.obj.Mod) (LinMap.comp (tensorMap (extractLeftAct Z) A.counit) (tensorAssocInv A.Mod Z.obj.Mod A.Mod)) =
        LinMap.comp (extractLeftAct Z) (tensorMap (LinMap.id A.Mod) (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit))) :=
      tensor_ext3_r fun a v b => by
        let eb : k.Carrier := A.counit.toFun b
        change Z.obj.Mod.smul eb ((extractLeftAct Z).toFun (tmul a v)) =
          (extractLeftAct Z).toFun (tmul a (Z.obj.Mod.smul eb v))
        rw [tensor_tmul_smul_right, (extractLeftAct Z).map_smul]
    have hs2 := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod))) hwire2
    simp only [linMap_comp_assoc] at hs2 ⊢
    change LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (extractLeftAct Z) A.counit)
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod)))) = _
    rw [hs2, ← linMap_comp_assoc (tensorMap (LinMap.id A.Mod) _), tensorMap_comp, linMap_id_comp]
    rfl
  act_unit := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    have hnat : LinMap.comp cA (tensorMap A.unit (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (Z.halfBraid (RightComod.unit A)).toLin :=
      Z.halfBraid_nat (rightComodUnitHom A)
    change LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
          (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))) =
      LinMap.id Z.obj.Mod
    rw [← linMap_comp_assoc cA, hnat, Z.halfBraid_unit]
    exact linMap_ext fun v => by
      have hcu : A.counit.toFun (A.unit.toFun k.one) = k.one :=
        congrArg (fun φ => φ.toFun k.one) A.counit_unit
      change Z.obj.Mod.smul (A.counit.toFun (A.unit.toFun k.one)) v = v
      exact (congrArg (fun r => Z.obj.Mod.smul r v) hcu).trans (Z.obj.Mod.one_smul v)
  yd_compat := by
    unfold ydLeftModRightComodLHS ydLeftModRightComodRHS
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    have hco : LinMap.comp (diagRightCoact Z.obj (RightComod.regular A)) cA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact (RightComod.regular A) Z.obj) :=
      Z.halfBraid_coact (RightComod.regular A)
    have hcA_eq : cA = LinMap.comp (tensorSwap A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftAct Z))
          (LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod)
            (tensorMap A.comul (LinMap.id Z.obj.Mod)))) :=
      leftDrinfeldComod_halfBraid_eq Z (RightComod.regular A)
    let proj : LinMap (tensorMod (tensorMod Z.obj.Mod A.Mod) A.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) (LinMap.id A.Mod)
    have hpost := congrArg (LinMap.comp proj) hco
    -- LHS: proj ∘ diagRightCoact Z A ∘ cA = ydLeftModRightComodLHS
    have hLHS : LinMap.comp proj (LinMap.comp (diagRightCoact Z.obj (RightComod.regular A)) cA) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorSwap A.Mod (tensorMod Z.obj.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp Z.obj.coact (extractLeftAct Z)))
                (LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod)
                  (tensorMap A.comul (LinMap.id Z.obj.Mod)))))) := by
      dsimp only [proj, RightComod.regular]
      unfold diagRightCoact
      rw [hcA_eq]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) (LinMap.id A.Mod)),
          tensorMap_comp, linMap_comp_id, linMap_id_comp]
      have h1 : LinMap.comp (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap Z.obj.coact A.comul) (tensorSwap A.Mod Z.obj.Mod))) =
          LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
            (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
              (LinMap.comp (tensorSwap A.Mod (tensorMod Z.obj.Mod A.Mod))
                (tensorMap (LinMap.comp (tensorLid A.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)) Z.obj.coact))) := by
        have hsp1 : tensorMap (LinMap.comp (tensorLid A.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)) Z.obj.coact =
            LinMap.comp (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id (tensorMod Z.obj.Mod A.Mod)))
              (tensorMap A.comul Z.obj.coact) := by
          rw [tensorMap_comp, linMap_id_comp, linMap_comp_assoc]
        rw [hsp1, ← tensorSwap_nat A.comul Z.obj.coact]
        have hwire : LinMap.comp (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.mul)
            (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
              (tensorSwap (tensorMod A.Mod A.Mod) (tensorMod Z.obj.Mod A.Mod))) =
            LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
              (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
                (LinMap.comp (tensorSwap A.Mod (tensorMod Z.obj.Mod A.Mod))
                  (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id (tensorMod Z.obj.Mod A.Mod))))) :=
          tensor_ext4_lr fun a₁ a₂ v b => by
            let e1 : k.Carrier := A.counit.toFun a₁
            change tmul (Z.obj.Mod.smul e1 v) (A.mul.toFun (tmul b a₂)) =
              tmul v (A.mul.toFun (tmul b (A.Mod.smul e1 a₂)))
            rw [tensor_tmul_smul_right, A.mul.map_smul, tensor_tmul_smul_right, ← tensor_tmul_smul_left]
        have hs := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul Z.obj.coact)) hwire
        simp only [linMap_comp_assoc] at hs ⊢
        exact hs
      have hs1 := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftAct Z))
          (LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod) (tensorMap A.comul (LinMap.id Z.obj.Mod))))) h1
      simp only [linMap_comp_assoc] at hs1 ⊢
      rw [hs1, A.counit_left, ← linMap_comp_assoc (tensorMap (LinMap.id A.Mod) Z.obj.coact),
          tensorMap_comp, linMap_id_comp]
    -- RHS: proj ∘ (cA ⊗ id) ∘ diagRightCoact A Z = ydLeftModRightComodRHS
    have hRHS : LinMap.comp proj (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact (RightComod.regular A) Z.obj)) =
        LinMap.comp (tensorMap (extractLeftAct Z) A.mul)
          (LinMap.comp (tensorInterchange A.Mod A.Mod Z.obj.Mod A.Mod)
            (tensorMap A.comul Z.obj.coact)) := by
      dsimp only [proj, RightComod.regular]
      unfold diagRightCoact
      rw [← linMap_comp_assoc (tensorMap _ (LinMap.id A.Mod)) (tensorMap cA (LinMap.id A.Mod)),
          tensorMap_comp, linMap_id_comp]
      change LinMap.comp (tensorMap (extractLeftAct Z) (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.mul)
          (LinMap.comp (tensorInterchange A.Mod A.Mod Z.obj.Mod A.Mod)
            (tensorMap A.comul Z.obj.coact))) = _
      rw [← linMap_comp_assoc (tensorMap (extractLeftAct Z) (LinMap.id A.Mod)),
          tensorMap_comp, linMap_comp_id, linMap_id_comp]
    exact hLHS.symm.trans (hpost.trans hRHS)

def halfBraidInvOfYDLeftModRightComod {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) (W : RightComod A.toBialgebra) :
    LinMap (tensorMod V.comod.Mod W.Mod) (tensorMod W.Mod V.comod.Mod) :=
  LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.comod.Mod)))
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap W.coact (LinMap.id V.comod.Mod))
          (tensorSwap V.comod.Mod W.Mod))))

lemma halfBraidOfYDLeftModRightComod_left_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) (W : RightComod A.toBialgebra) :
    LinMap.comp (halfBraidInvOfYDLeftModRightComod V W) (halfBraidOfYDLeftModRightComod V W) =
      LinMap.id (tensorMod W.Mod V.comod.Mod) := by
  unfold halfBraidInvOfYDLeftModRightComod halfBraidOfYDLeftModRightComod
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorSwap V.comod.Mod W.Mod) (tensorSwap W.Mod V.comod.Mod),
      tensorSwap_invol, linMap_id_comp,
      ← linMap_comp_assoc (tensorMap W.coact (LinMap.id V.comod.Mod)),
      tensorMap_comp, linMap_comp_id, linMap_id_comp]
  have h1 : tensorMap W.coact V.act =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
        (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) := by
    rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [h1]
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) (tensorAssoc W.Mod A.Mod V.comod.Mod),
      ← tensorMap_id A.Mod V.comod.Mod,
      ← tensorAssoc_nat W.coact (LinMap.id A.Mod) (LinMap.id V.comod.Mod),
      linMap_comp_assoc, tensorMap_comp, linMap_id_comp]
  have hco : LinMap.comp (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact := W.coact_coassoc.symm
  have hwire1 : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.comod.Mod)))
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
            (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (LinMap.comp (tensorMap (LinMap.id A.Mod) V.act) (tensorAssoc A.Mod A.Mod V.comod.Mod))))
        (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod))) (LinMap.id V.comod.Mod))
            (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod)))) :=
    tensor_ext4_ll fun _ _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))) hwire1
  simp only [linMap_comp_assoc] at hs1 ⊢
  rw [hs1, ← V.act_assoc,
      ← linMap_comp_assoc (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod))) (LinMap.id V.comod.Mod)),
      tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, hco]
  have hpull : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
      (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
        (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod)))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)) (LinMap.id V.comod.Mod))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul))) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod)))) := by
    rw [← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod))),
        tensorMap_comp, linMap_id_comp]
    have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) W.coact) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    have hsp2 : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul))) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hsp1, hsp2]
    have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
        (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
          (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
            (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))) :=
      tensor_ext3_l fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hww
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hpull, A.antipode_left]
  have hfin : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)))) =
      tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact))
                (LinMap.id V.comod.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    have hspR : tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod))
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))) =
        tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod) :=
      tensor_ext3_l fun w r v => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul w (V.act.toFun (tmul (A.unit.toFun r) v)) = tmul (W.Mod.smul r0 w) v
        rw [h1, tensor_tmul_smul_left, V.act.map_smul]
        have hv : V.act.toFun (tmul (A.unit.toFun oneK) v) = v :=
          congrArg (fun φ => φ.toFun v) V.act_unit
        rw [hv, tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hwireU
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hfin, W.coact_counit, tensorMap_id]

lemma halfBraidOfYDLeftModRightComod_right_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) (W : RightComod A.toBialgebra) :
    LinMap.comp (halfBraidOfYDLeftModRightComod V W) (halfBraidInvOfYDLeftModRightComod V W) =
      LinMap.id (tensorMod V.comod.Mod W.Mod) := by
  unfold halfBraidOfYDLeftModRightComod halfBraidInvOfYDLeftModRightComod
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorMap W.coact (LinMap.id V.comod.Mod)) (tensorMap (LinMap.id W.Mod) V.act),
      tensorMap_comp, linMap_comp_id, linMap_id_comp]
  have h1 : tensorMap W.coact V.act =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
        (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) := by
    rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [h1]
  simp only [linMap_comp_assoc]
  have h2 : LinMap.comp (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod)))
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.comod.Mod)))
        (tensorAssoc W.Mod A.Mod V.comod.Mod)) =
      LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (tensorMap W.coact A.antipode) (LinMap.id V.comod.Mod))
          (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) V.comod.Mod))) :=
    tensor_ext3_l fun _ _ _ => rfl
  rw [linMap_comp_id] at h2
  have hs0 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
          (LinMap.comp φ (LinMap.comp (tensorMap W.coact (LinMap.id V.comod.Mod)) (tensorSwap V.comod.Mod W.Mod))))))) h2
  simp only [linMap_comp_assoc] at hs0 ⊢
  rw [hs0, ← linMap_comp_assoc (tensorMap (tensorMap W.coact A.antipode) (LinMap.id V.comod.Mod)),
      tensorMap_comp, linMap_id_comp]
  have hsp : tensorMap W.coact A.antipode =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode)
        (tensorMap W.coact (LinMap.id A.Mod)) := by
    rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [hsp, linMap_comp_assoc]
  have hwire1 : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
          (LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)
            (tensorMap (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode) (LinMap.id V.comod.Mod))))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (LinMap.comp (tensorMap (LinMap.id A.Mod) V.act) (tensorAssoc A.Mod A.Mod V.comod.Mod))))
        (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id V.comod.Mod))
            (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod)))) :=
    tensor_ext4_ll fun _ _ _ _ => rfl
  have hsp2 : tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode)
      (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact)) (LinMap.id V.comod.Mod) =
      LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode) (LinMap.id V.comod.Mod))
        (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod)) := by
    rw [tensorMap_comp, linMap_id_comp]
  rw [hsp2]
  have hs1 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp φ (LinMap.comp (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))
      (tensorSwap V.comod.Mod W.Mod)))) hwire1
  simp only [linMap_comp_assoc] at hs1 ⊢
  rw [hs1, ← V.act_assoc]
  have hco : LinMap.comp (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact := W.coact_coassoc.symm
  rw [← linMap_comp_assoc (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod)),
      tensorMap_comp, linMap_id_comp, hco,
      ← linMap_comp_assoc (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id V.comod.Mod)),
      tensorMap_comp, linMap_id_comp, ← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)),
      tensorMap_comp, linMap_id_comp]
  have hpull : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
      (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
        (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) W.coact) (LinMap.id V.comod.Mod))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul))) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod)))) := by
    have hspA1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) W.coact) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    have hspA2 : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul))) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspA1, hspA2]
    have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
        (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
          (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
            (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))) :=
      tensor_ext3_l fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hww
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  have hs2 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp φ (tensorSwap V.comod.Mod W.Mod))) hpull
  simp only [linMap_comp_assoc] at hs2 ⊢
  rw [hs2, A.antipode_right]
  have hfin : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)))) =
      tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact))
                (LinMap.id V.comod.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    have hspR : tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod))
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod))) := by
      rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))) =
        tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod) :=
      tensor_ext3_l fun w r v => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul w (V.act.toFun (tmul (A.unit.toFun r) v)) = tmul (W.Mod.smul r0 w) v
        rw [h1, tensor_tmul_smul_left, V.act.map_smul]
        have hv : V.act.toFun (tmul (A.unit.toFun oneK) v) = v :=
          congrArg (fun φ => φ.toFun v) V.act_unit
        rw [hv, tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hwireU
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  have hs3 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp φ (tensorSwap V.comod.Mod W.Mod))) hfin
  simp only [linMap_comp_assoc] at hs3 ⊢
  rw [hs3, W.coact_counit, tensorMap_id, linMap_id_comp, tensorSwap_invol]

def ofYDLeftModRightComod {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) : LeftDrinfeldComod A.toBialgebra where
  obj := V.comod
  halfBraid W :=
    { toLin := halfBraidOfYDLeftModRightComod V W
      invLin := halfBraidInvOfYDLeftModRightComod V W
      left_inv := halfBraidOfYDLeftModRightComod_left_inv V W
      right_inv := halfBraidOfYDLeftModRightComod_right_inv V W }
  halfBraid_coact W := by
    unfold halfBraidOfYDLeftModRightComod diagRightCoact
    simp only [linMap_comp_assoc]
    -- Pull W.coact_coassoc to express both sides via ydLeftModRightComodLHS / RHS!
    have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
        (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap V.comod.coact W.coact)
            (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
                (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
                  (tensorMap W.coact (LinMap.id V.comod.Mod))))))) =
        LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydLeftModRightComodLHS V.comod V.act))
              (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
                (tensorMap W.coact (LinMap.id V.comod.Mod))))) := by
      unfold ydLeftModRightComodLHS
      have h1 : LinMap.comp (tensorMap V.comod.coact W.coact)
          (LinMap.comp (tensorSwap W.Mod V.comod.Mod) (tensorMap (LinMap.id W.Mod) V.act)) =
          LinMap.comp (tensorSwap (tensorMod W.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
            (tensorMap W.coact (LinMap.comp V.comod.coact V.act)) := by
        rw [← linMap_comp_assoc, ← tensorSwap_nat W.coact V.comod.coact, linMap_comp_assoc, tensorMap_comp, linMap_comp_id]
      have hs1 := congrArg (fun φ => LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
        (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
          (LinMap.comp φ (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod)))))) h1
      simp only [linMap_comp_assoc] at hs1 ⊢
      rw [hs1]
      have hsp : tensorMap W.coact (LinMap.comp V.comod.coact V.act) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.comod.coact V.act))
            (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) := by
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
      rw [hsp]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) (tensorAssoc W.Mod A.Mod V.comod.Mod),
          ← tensorMap_id A.Mod V.comod.Mod,
          ← tensorAssoc_nat W.coact (LinMap.id A.Mod) (LinMap.id V.comod.Mod),
          linMap_comp_assoc, tensorMap_comp, linMap_id_comp]
      have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
          (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
            (LinMap.comp (tensorSwap (tensorMod W.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.comod.coact V.act))
                (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)))) =
          LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.mul)
                  (LinMap.comp (tensorAssoc V.comod.Mod A.Mod A.Mod)
                    (LinMap.comp (tensorSwap A.Mod (tensorMod V.comod.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.comod.coact V.act))
                        (tensorAssoc A.Mod A.Mod V.comod.Mod))))))
                (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
                  (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))))) := by
        apply tensor_ext4_ll
        intro w a₁ a₂ v
        -- Both sides apply (V.comod.coact ∘ V.act) to (a₂ ⊗ v) and wire w, a₁ around it!
        let gL : LinMap (tensorMod V.comod.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
            (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
              (fixRightLin (LinMap.id (tensorMod (tensorMod V.comod.Mod A.Mod) (tensorMod W.Mod A.Mod))) (tmul w a₁)))
        let gR : LinMap (tensorMod V.comod.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.mul)
                (LinMap.comp (tensorAssoc V.comod.Mod A.Mod A.Mod) (tensorSwap A.Mod (tensorMod V.comod.Mod A.Mod)))))
                (fixLeftLin (tensorMap (LinMap.id W.Mod) (fixLeftLin (LinMap.id (tensorMod A.Mod (tensorMod V.comod.Mod A.Mod))) a₁)) w)))
        have hg : gL = gR := tensor_ext fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.comod.coact.toFun (V.act.toFun (tmul a₂ v)))) hg
      have hs2 := congrArg (fun φ => LinMap.comp φ
        (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))) hwire
      simp only [linMap_comp_assoc] at hs2 ⊢
      rw [hs2, tensorMap_comp, linMap_id_comp, ← W.coact_coassoc]
      have hspA : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact) (LinMap.id V.comod.Mod) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hspA]
      have hpush : LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
          (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))
            (tensorAssoc W.Mod A.Mod V.comod.Mod) :=
        tensor_ext3_l fun _ _ _ => rfl
      have hs3 := congrArg (fun φ => LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.mul)
              (LinMap.comp (tensorAssoc V.comod.Mod A.Mod A.Mod)
                (LinMap.comp (tensorSwap A.Mod (tensorMod V.comod.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.comod.coact V.act))
                    (tensorAssoc A.Mod A.Mod V.comod.Mod))))))
            (LinMap.comp φ (tensorMap W.coact (LinMap.id V.comod.Mod)))))) hpush
      simp only [linMap_comp_assoc] at hs3 ⊢
      rw [hs3, ← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) _), tensorMap_comp, linMap_id_comp]
      simp only [linMap_comp_assoc]
    have hR : LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydLeftModRightComodRHS V.comod V.act))
            (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
              (tensorMap W.coact (LinMap.id V.comod.Mod))))) =
        LinMap.comp (tensorMap (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
            (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod))))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.comod.Mod)) A.mul)
            (LinMap.comp (tensorInterchange W.Mod A.Mod V.comod.Mod A.Mod)
              (tensorMap W.coact V.comod.coact))) := by
      unfold ydLeftModRightComodRHS
      have hsp : tensorMap (LinMap.id W.Mod)
          (LinMap.comp (tensorMap V.act A.mul)
            (LinMap.comp (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)
              (tensorMap A.comul V.comod.coact))) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.act A.mul) (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)))
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
              (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))) := by
        rw [tensorMap_comp, tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp, linMap_id_comp, linMap_comp_id, linMap_comp_assoc]
      rw [hsp]
      simp only [linMap_comp_assoc]
      have hpullC : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))
          (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod))) =
          LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
            (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))
              (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))) := by
        rw [tensorMap_comp, linMap_id_comp, ← W.coact_coassoc]
        have h1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact) (LinMap.id V.comod.Mod) =
            LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod))
              (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
          rw [tensorMap_comp, linMap_id_comp]
        rw [h1]
        have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))
            (tensorAssoc W.Mod A.Mod V.comod.Mod) =
            LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
              (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod)) :=
          tensor_ext3_l fun _ _ _ => rfl
        have := congrArg (fun φ => LinMap.comp φ (tensorMap W.coact (LinMap.id V.comod.Mod))) hww
        simp only [linMap_comp_assoc] at this ⊢
        exact this
      rw [hpullC]
      have hcommV : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
          (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
            (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))
              (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod)))) =
          LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
              (LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                (tensorMap W.coact V.comod.coact))) := by
        have hspV : tensorMap W.coact V.comod.coact =
            LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.comod.coact)
              (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
          rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
        have hspW : tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod) =
            LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod))
              (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
          rw [tensorMap_comp, linMap_id_comp]
        rw [hspV, hspW]
        have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
            (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))
                (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod)))) =
            LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                (LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                  (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.comod.coact))) := by
          have hcm : LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
              (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.comod.coact) =
              LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) V.comod.coact)
                (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod)) := by
            rw [tensorMap_comp, tensorMap_comp, linMap_comp_id, linMap_id_comp, linMap_id_comp, linMap_comp_id]
          rw [hcm]
          have hcm2 : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
                (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))) =
              LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                  (tensorMap (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) V.comod.coact)) :=
            tensor_ext4_ll fun _ _ _ _ => rfl
          have := congrArg (fun φ => LinMap.comp φ (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod))) hcm2
          simp only [linMap_comp_assoc] at this ⊢
          exact this
        have := congrArg (fun φ => LinMap.comp φ (tensorMap W.coact (LinMap.id V.comod.Mod))) hww
        simp only [linMap_comp_assoc] at this ⊢
        exact this
      rw [hcommV]
      -- Now both sides end with `tensorMap W.coact V.comod.coact`, compare the prefixes on pure tensors!
      have hprefix : LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.act A.mul) (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                  (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod))))))) =
          LinMap.comp (tensorMap (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
              (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod))))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.comod.Mod)) A.mul)
              (tensorInterchange W.Mod A.Mod V.comod.Mod A.Mod)) := by
        apply tensor_ext4_lr
        intro w a₁ v a₂
        -- Both sides apply W.coact to w, then apply identical linear map on (W ⊗ A)
        let fL : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.act A.mul) (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)))
                (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
                  (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                    (fixRightLin (fixRightLin (LinMap.id (tensorMod (tensorMod (tensorMod W.Mod A.Mod) A.Mod) (tensorMod V.comod.Mod A.Mod))) (tmul v a₂)) a₁)))))
        let fR : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act) (tensorAssoc W.Mod A.Mod V.comod.Mod))) (LinMap.id A.Mod))
            (fixRightLin (fixRightLin (LinMap.id (tensorMod (tensorMod (tensorMod W.Mod A.Mod) V.comod.Mod) A.Mod)) (A.mul.toFun (tmul a₁ a₂))) v)
        have hf : fL = fR := tensor_ext fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (W.coact.toFun w)) hf
      have hs := congrArg (fun φ => LinMap.comp φ (tensorMap W.coact V.comod.coact)) hprefix
      simp only [linMap_comp_assoc] at hs ⊢
      exact hs
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDLeftModRightComod
    simp only [linMap_comp_assoc]
    rw [tensorMap_comp, linMap_id_comp, f.map_coact]
    have hsp : tensorMap (LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) W₁.coact) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap f.toLin (LinMap.id A.Mod)) (LinMap.id V.comod.Mod))
          (tensorMap W₁.coact (LinMap.id V.comod.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp]
    rw [← linMap_comp_assoc (tensorAssoc W₂.Mod A.Mod V.comod.Mod),
        tensorAssoc_nat f.toLin (LinMap.id A.Mod) (LinMap.id V.comod.Mod),
        linMap_comp_assoc, ← linMap_comp_assoc (tensorMap (LinMap.id W₂.Mod) V.act),
        tensorMap_comp, linMap_id_comp]
    have hsp2 : tensorMap f.toLin (LinMap.comp V.act (tensorMap (LinMap.id A.Mod) (LinMap.id V.comod.Mod))) =
        LinMap.comp (tensorMap f.toLin (LinMap.id V.comod.Mod)) (tensorMap (LinMap.id W₁.Mod) V.act) := by
      rw [tensorMap_id, linMap_comp_id, tensorMap_comp, linMap_comp_id, linMap_id_comp]
    rw [hsp2]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorSwap W₂.Mod V.comod.Mod), tensorSwap_nat]
    simp only [linMap_comp_assoc]
  halfBraid_unit := by
    unfold halfBraidOfYDLeftModRightComod
    dsimp only [RightComod.unit, trivRightCoact]
    apply tensor_ext
    intro r v
    let r0 : k.Carrier := r
    change tmul (V.act.toFun (tmul (A.unit.toFun k.one) v)) r = tmul v r
    have hv : V.act.toFun (tmul (A.unit.toFun k.one) v) = v :=
      congrArg (fun φ => φ.toFun v) V.act_unit
    rw [hv]
  halfBraid_hex W₁ W₂ coactCoassoc coactCounit := by
    unfold halfBraidOfYDLeftModRightComod diagRightCoact
    apply tensor_ext3_l
    intro w₁ w₂ v
    -- Both sides apply W₁.coact to w₁ and W₂.coact to w₂, then apply linear maps agreeing by V.act_assoc!
    let fL : LinMap (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
        (tensorMod (tensorMod V.comod.Mod W₁.Mod) W₂.Mod) :=
      LinMap.comp (tensorAssocInv V.comod.Mod W₁.Mod W₂.Mod)
        (LinMap.comp (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod V.comod.Mod)
              (LinMap.comp (fixRightLin (LinMap.id (tensorMod (tensorMod (tensorMod W₁.Mod W₂.Mod) A.Mod) V.comod.Mod)) v)
                (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                  (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod))))))
    let fR : LinMap (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
        (tensorMod (tensorMod V.comod.Mod W₁.Mod) W₂.Mod) :=
      LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act) (tensorAssoc W₁.Mod A.Mod V.comod.Mod))) (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod A.Mod) V.comod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod A.Mod))
            (LinMap.comp (tensorSwap W₂.Mod V.comod.Mod)
              (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.act)
                (LinMap.comp (tensorAssoc W₂.Mod A.Mod V.comod.Mod)
                  (fixRightLin (LinMap.id (tensorMod (tensorMod W₂.Mod A.Mod) V.comod.Mod)) v)))))
            (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))))
    have hf : fL = fR := tensor_ext4_lr fun w₁' a₁ w₂' a₂ => by
      have ha : V.act.toFun (tmul (A.mul.toFun (tmul a₁ a₂)) v) =
          V.act.toFun (tmul a₁ (V.act.toFun (tmul a₂ v))) :=
        congrArg (fun φ => φ.toFun (tmul (tmul a₁ a₂) v)) V.act_assoc
      change tmul (tmul (V.act.toFun (tmul (A.mul.toFun (tmul a₁ a₂)) v)) w₁') w₂' =
        tmul (tmul (V.act.toFun (tmul a₁ (V.act.toFun (tmul a₂ v)))) w₁') w₂'
      rw [ha]
    have hLHS : (LinMap.comp (tensorAssocInv V.comod.Mod W₁.Mod W₂.Mod)
        (LinMap.comp (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod V.comod.Mod)
              (tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact)))
                (LinMap.id V.comod.Mod)))))).toFun (tmul (tmul w₁ w₂) v) =
        fL.toFun (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)) := rfl
    have hRHS : (LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act)
            (LinMap.comp (tensorAssoc W₁.Mod A.Mod V.comod.Mod) (tensorMap W₁.coact (LinMap.id V.comod.Mod))))) (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv W₁.Mod V.comod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorSwap W₂.Mod V.comod.Mod)
              (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.act)
                (LinMap.comp (tensorAssoc W₂.Mod A.Mod V.comod.Mod) (tensorMap W₂.coact (LinMap.id V.comod.Mod))))))
            (tensorAssoc W₁.Mod W₂.Mod V.comod.Mod)))).toFun (tmul (tmul w₁ w₂) v) =
        fR.toFun (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)) := by
      have hlin : LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act)
              (LinMap.comp (tensorAssoc W₁.Mod A.Mod V.comod.Mod) (tensorMap W₁.coact (LinMap.id V.comod.Mod))))) (LinMap.id W₂.Mod))
          (LinMap.comp (tensorAssocInv W₁.Mod V.comod.Mod W₂.Mod)
            (fixLeftLin (LinMap.id (tensorMod W₁.Mod (tensorMod V.comod.Mod W₂.Mod))) w₁)) =
          LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act) (tensorAssoc W₁.Mod A.Mod V.comod.Mod))) (LinMap.id W₂.Mod))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod A.Mod) V.comod.Mod W₂.Mod)
              (fixLeftLin (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod V.comod.Mod W₂.Mod))) (W₁.coact.toFun w₁))) :=
        tensor_ext fun _ _ => rfl
      exact congrArg (fun φ => φ.toFun ((LinMap.comp (tensorSwap W₂.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.act)
          (LinMap.comp (tensorAssoc W₂.Mod A.Mod V.comod.Mod) (tensorMap W₂.coact (LinMap.id V.comod.Mod))))).toFun (tmul w₂ v))) hlin
    exact hLHS.trans ((congrArg (fun φ => φ.toFun (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂))) hf).trans hRHS.symm)

lemma part2_ZComodLeft_equiv (k : CRing) (A : HopfAlgebra k) :
    ∃ (toYD : LeftDrinfeldComod A.toBialgebra → YDLeftModRightComod A.toBialgebra)
      (ofYD : YDLeftModRightComod A.toBialgebra → LeftDrinfeldComod A.toBialgebra),
      (∀ Z, ∃ h : (toYD Z).comod = Z.obj,
        h ▸ (toYD Z).act = extractLeftAct Z) ∧
      (∀ V, ∃ h : (ofYD V).obj = V.comod,
        ∀ W, h ▸ ((ofYD V).halfBraid W).toLin = halfBraidOfYDLeftModRightComod V W) ∧
      (∀ Z, ofYD (toYD Z) = Z) ∧
      (∀ V, toYD (ofYD V) = V) ∧
      (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
        IsZComodLeftHom Z₁ Z₂ f ↔
          LinMap.comp f.toLin (extractLeftAct Z₁) =
            LinMap.comp (extractLeftAct Z₂) (tensorMap (LinMap.id A.Mod) f.toLin)) := by
  refine ⟨toYDLeftModRightComod, ofYDLeftModRightComod, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact leftDrinfeldComod_ext rfl fun W => (leftDrinfeldComod_halfBraid_eq Z W).symm
  · intro V
    refine ydLeftModRightComod_ext rfl ?_
    change LinMap.comp (tensorRid V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.counit)
          (halfBraidOfYDLeftModRightComod V (RightComod.regular A.toBialgebra))) = V.act
    unfold halfBraidOfYDLeftModRightComod
    dsimp only [RightComod.regular]
    have hwire : LinMap.comp (tensorRid V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.counit)
          (LinMap.comp (tensorSwap A.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) V.act) (tensorAssoc A.Mod A.Mod V.comod.Mod)))) =
        LinMap.comp V.act (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id V.comod.Mod)) :=
      tensor_ext3_l fun a₁ a₂ v => by
        let e1 : k.Carrier := A.counit.toFun a₁
        change V.comod.Mod.smul e1 (V.act.toFun (tmul a₂ v)) = V.act.toFun (tmul (A.Mod.smul e1 a₂) v)
        rw [tensor_tmul_smul_left, V.act.map_smul]
    have hs := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul (LinMap.id V.comod.Mod))) hwire
    simp only [linMap_comp_assoc] at hs ⊢
    rw [hs, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, A.counit_left, tensorMap_id, linMap_comp_id]
  · intro Z₁ Z₂ f
    constructor
    · intro h
      have hreg : LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (Z₁.halfBraid (RightComod.regular A.toBialgebra)).toLin =
          LinMap.comp (Z₂.halfBraid (RightComod.regular A.toBialgebra)).toLin (tensorMap (LinMap.id A.Mod) f.toLin) :=
        h (RightComod.regular A.toBialgebra)
      have hpost := congrArg (LinMap.comp (LinMap.comp (tensorRid Z₂.obj.Mod) (tensorMap (LinMap.id Z₂.obj.Mod) A.counit))) hreg
      have hL : LinMap.comp (LinMap.comp (tensorRid Z₂.obj.Mod) (tensorMap (LinMap.id Z₂.obj.Mod) A.counit))
          (tensorMap f.toLin (LinMap.id A.Mod)) =
          LinMap.comp f.toLin (LinMap.comp (tensorRid Z₁.obj.Mod) (tensorMap (LinMap.id Z₁.obj.Mod) A.counit)) :=
        tensor_ext fun v a => (f.toLin.map_smul (A.counit.toFun a) v).symm
      dsimp only [RightComod.regular] at hpost
      rw [← linMap_comp_assoc, hL] at hpost
      exact hpost
    · intro hact W
      rw [leftDrinfeldComod_halfBraid_eq Z₁ W, leftDrinfeldComod_halfBraid_eq Z₂ W]
      simp only [linMap_comp_assoc]
      have h1 : LinMap.comp (tensorMap W.coact (LinMap.id Z₂.obj.Mod)) (tensorMap (LinMap.id W.Mod) f.toLin) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) f.toLin) (tensorMap W.coact (LinMap.id Z₁.obj.Mod)) := by
        rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_id_comp, linMap_comp_id]
      rw [h1, ← linMap_comp_assoc (tensorAssoc W.Mod A.Mod Z₂.obj.Mod),
          ← tensorMap_id W.Mod A.Mod, tensorAssoc_nat (LinMap.id W.Mod) (LinMap.id A.Mod) f.toLin,
          linMap_comp_assoc, ← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) (extractLeftAct Z₂)),
          tensorMap_comp, linMap_id_comp, ← hact]
      have hsp : tensorMap (LinMap.id W.Mod) (LinMap.comp f.toLin (extractLeftAct Z₁)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (tensorMap (LinMap.id W.Mod) (extractLeftAct Z₁)) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hsp]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorSwap W.Mod Z₂.obj.Mod), tensorSwap_nat]
      simp only [linMap_comp_assoc]

-- ============================================================================
-- Section 5A: Shared Right-Right Half-Braiding & Part (3a) Z_l(M_A) ≅ YD^A_A
-- ============================================================================

lemma tensor_ext4_rll {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod A (tensorMod (tensorMod B C) D)) Q}
    (h : ∀ a b c d, f.toFun (tmul a (tmul (tmul b c) d)) = g.toFun (tmul a (tmul (tmul b c) d))) :
    f = g :=
  tensor_ext fun a x =>
    congrArg (fun φ => φ.toFun x)
      (tensor_ext3_l (f := fixLeftLin f a) (g := fixLeftLin g a) fun b c d => h a b c d)

def rrHalfBraid {k : CRing} {A : Bialgebra k} (W : RightMod A) (U : RightComod A) :
    LinMap (tensorMod W.Mod U.Mod) (tensorMod U.Mod W.Mod) :=
  LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
    (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
          (tensorMap (LinMap.id W.Mod) U.coact))))

def rrHalfBraidInv {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (W : RightMod A.toBialgebra) (U : RightComod A.toBialgebra) :
    LinMap (tensorMod U.Mod W.Mod) (tensorMod W.Mod U.Mod) :=
  LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
          (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
            (tensorMap U.coact (LinMap.id W.Mod))))))

lemma rrHalfBraid_left_inv {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (W : RightMod A.toBialgebra) (U : RightComod A.toBialgebra) :
    LinMap.comp (rrHalfBraidInv B W U) (rrHalfBraid W U) =
      LinMap.id (tensorMod W.Mod U.Mod) := by
  unfold rrHalfBraidInv rrHalfBraid
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorMap U.coact (LinMap.id W.Mod)) (tensorMap (LinMap.id U.Mod) W.act),
      tensorMap_comp, linMap_comp_id, linMap_id_comp]
  have h1 : tensorMap U.coact W.act =
      LinMap.comp (tensorMap (LinMap.id (tensorMod U.Mod A.Mod)) W.act)
        (tensorMap U.coact (LinMap.id (tensorMod W.Mod A.Mod))) := by
    rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
  rw [h1]
  simp only [linMap_comp_assoc]
  have h2 : LinMap.comp (tensorMap U.coact (LinMap.id (tensorMod W.Mod A.Mod)))
      (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
          (tensorAssocInv W.Mod U.Mod A.Mod))) =
      LinMap.comp (tensorAssoc (tensorMod U.Mod A.Mod) W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod (tensorMod U.Mod A.Mod)) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod U.Mod A.Mod) A.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap U.coact (LinMap.id A.Mod))))) :=
    tensor_ext3_r fun _ _ _ => rfl
  have hs0 := congrArg (fun φ => LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
          (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod U.Mod A.Mod)) W.act)
              (LinMap.comp φ (tensorMap (LinMap.id W.Mod) U.coact)))))))) h2
  simp only [linMap_comp_assoc] at hs0 ⊢
  rw [hs0, tensorMap_comp, linMap_id_comp]
  have hwire : LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
              (LinMap.comp (tensorMap (LinMap.id (tensorMod U.Mod A.Mod)) W.act)
                (LinMap.comp (tensorAssoc (tensorMod U.Mod A.Mod) W.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W.Mod (tensorMod U.Mod A.Mod)) (LinMap.id A.Mod))
                    (tensorAssocInv W.Mod (tensorMod U.Mod A.Mod) A.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id U.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id U.Mod))
            (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) U.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorMap (LinMap.id W.Mod)
                  (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod))))
                  (tensorMap (LinMap.id W.Mod) (tensorAssoc U.Mod A.Mod A.Mod)))))) :=
    tensor_ext4_rll fun _ _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap U.coact (LinMap.id A.Mod)) U.coact))) hwire
  simp only [linMap_comp_assoc] at hs1 ⊢
  rw [hs1, tensorMap_comp, linMap_id_comp, ← U.coact_coassoc, W.act_assoc]
  have hpull : LinMap.comp (tensorMap (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))) (LinMap.id U.Mod))
      (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id U.Mod))
        (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) U.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod))))
              (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact)))))) =
      LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
                (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))))
              (tensorMap (LinMap.id W.Mod) U.coact)))) := by
    have hsp1 : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.comul))
          (tensorMap (LinMap.id W.Mod) U.coact) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp1]
    have hsp2 : LinMap.comp (tensorMap (LinMap.id W.Mod)
        (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod))))
        (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.comul)) =
        tensorMap (LinMap.id W.Mod)
          (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
            (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp, linMap_comp_assoc]
    have hsp3 : tensorMap (LinMap.id W.Mod)
        (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
          (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.mul))
          (tensorMap (LinMap.id W.Mod)
            (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
              (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    rw [← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod)))),
        hsp2, hsp3]
    have hww : LinMap.comp (tensorMap (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))) (LinMap.id U.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id U.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) U.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod (tensorMod A.Mod A.Mod))))) =
        LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
              (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.mul)))) :=
      tensor_ext4_rr fun _ _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id W.Mod)
        (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
          (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))))
        (tensorMap (LinMap.id W.Mod) U.coact))) hww
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hpull, antipode_inv_right A B]
  have hfin : LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)))
            (tensorMap (LinMap.id W.Mod) U.coact)))) =
      tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) := by
    have hspU : tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.unit))
          (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.counit)) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    have hspR : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorRid U.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.counit))
            (tensorMap (LinMap.id W.Mod) U.coact)) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.unit)))) =
        tensorMap (LinMap.id W.Mod) (tensorRid U.Mod) :=
      tensor_ext3_r fun w u r => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul (W.act.toFun (tmul w (A.unit.toFun r))) u = tmul w (U.Mod.smul r0 u)
        rw [h1, tensor_tmul_smul_right, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, tensor_tmul_smul_left, ← tensor_tmul_smul_right]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.counit))
        (tensorMap (LinMap.id W.Mod) U.coact))) hwireU
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hfin, U.coact_counit, tensorMap_id]

lemma rrHalfBraid_right_inv {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (W : RightMod A.toBialgebra) (U : RightComod A.toBialgebra) :
    LinMap.comp (rrHalfBraid W U) (rrHalfBraidInv B W U) =
      LinMap.id (tensorMod U.Mod W.Mod) := by
  unfold rrHalfBraid rrHalfBraidInv
  simp only [linMap_comp_assoc]
  rw [← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) U.coact) (tensorMap W.act (LinMap.id U.Mod)),
      tensorMap_comp, linMap_id_comp, linMap_comp_id]
  have h1 : tensorMap W.act U.coact =
      LinMap.comp (tensorMap W.act (LinMap.id (tensorMod U.Mod A.Mod)))
        (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) U.coact) := by
    rw [tensorMap_comp, linMap_comp_id, linMap_id_comp]
  rw [h1]
  simp only [linMap_comp_assoc]
  have h2 : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) U.coact)
      (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)))) =
      LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod U.Mod A.Mod))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id (tensorMod U.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap (tensorMod U.Mod A.Mod) A.Mod))
            (LinMap.comp (tensorSwap (tensorMod (tensorMod U.Mod A.Mod) A.Mod) W.Mod)
              (tensorMap (tensorMap U.coact (LinMap.id A.Mod)) (LinMap.id W.Mod))))) :=
    tensor_ext3_l fun _ _ _ => rfl
  have hs0 := congrArg (fun φ => LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
    (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
          (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod U.Mod A.Mod)))
            (LinMap.comp φ (tensorMap U.coact (LinMap.id W.Mod)))))))) h2
  simp only [linMap_comp_assoc] at hs0 ⊢
  rw [hs0, tensorMap_comp, linMap_id_comp]
  have hwire : LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
      (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
            (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod U.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod U.Mod A.Mod))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id (tensorMod U.Mod A.Mod))))
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap (tensorMod U.Mod A.Mod) A.Mod))
                    (tensorSwap (tensorMod (tensorMod U.Mod A.Mod) A.Mod) W.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.id U.Mod) (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))))
        (LinMap.comp (tensorMap (LinMap.id U.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
          (LinMap.comp (tensorAssoc U.Mod W.Mod (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod U.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorSwap (tensorMod U.Mod (tensorMod A.Mod A.Mod)) W.Mod)
                  (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod))
                    (tensorMap (tensorAssoc U.Mod A.Mod A.Mod) (LinMap.id W.Mod)))))))) :=
    tensor_ext4_ll fun _ _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.comp (tensorMap U.coact (LinMap.id A.Mod)) U.coact) (LinMap.id W.Mod))) hwire
  simp only [linMap_comp_assoc] at hs1 ⊢
  rw [hs1, tensorMap_comp, linMap_id_comp, ← U.coact_coassoc, W.act_assoc]
  have hpull : LinMap.comp (tensorMap (LinMap.id U.Mod) (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))))
      (LinMap.comp (tensorMap (LinMap.id U.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
        (LinMap.comp (tensorAssoc U.Mod W.Mod (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorAssocInv W.Mod U.Mod (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorSwap (tensorMod U.Mod (tensorMod A.Mod A.Mod)) W.Mod)
                (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod))
                  (tensorMap (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact) (LinMap.id W.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
        (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
              (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
                (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
                  (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) (LinMap.id W.Mod))
                  (tensorMap U.coact (LinMap.id W.Mod))))))) := by
    have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.comul) (LinMap.id W.Mod))
          (tensorMap U.coact (LinMap.id W.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp1]
    have hsp2 : LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod))
        (tensorMap (tensorMap (LinMap.id U.Mod) A.comul) (LinMap.id W.Mod)) =
        tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
          (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) (LinMap.id W.Mod) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp, linMap_comp_assoc]
    have hsp3 : tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.mul) (LinMap.id W.Mod))
          (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
            (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) (LinMap.id W.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    rw [← linMap_comp_assoc (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod)),
        hsp2, hsp3]
    have hww : LinMap.comp (tensorMap (LinMap.id U.Mod) (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))))
        (LinMap.comp (tensorMap (LinMap.id U.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
          (LinMap.comp (tensorAssoc U.Mod W.Mod (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod U.Mod (tensorMod A.Mod A.Mod))
                (tensorSwap (tensorMod U.Mod (tensorMod A.Mod A.Mod)) W.Mod))))) =
        LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
          (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
                (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
                  (tensorMap (tensorMap (LinMap.id U.Mod) A.mul) (LinMap.id W.Mod)))))) :=
      tensor_ext4_rl fun _ _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) (LinMap.id W.Mod))
        (tensorMap U.coact (LinMap.id W.Mod)))) hww
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hpull, antipode_inv_left A B]
  have hfin : LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
      (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
            (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
              (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id W.Mod))
                (tensorMap U.coact (LinMap.id W.Mod))))))) =
      tensorMap (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) (LinMap.id W.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.unit) (LinMap.id W.Mod))
          (tensorMap (tensorMap (LinMap.id U.Mod) A.counit) (LinMap.id W.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    have hspR : tensorMap (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorRid U.Mod) (LinMap.id W.Mod))
          (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.counit) (LinMap.id W.Mod))
            (tensorMap U.coact (LinMap.id W.Mod))) := by
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
        (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
              (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
                (tensorMap (tensorMap (LinMap.id U.Mod) A.unit) (LinMap.id W.Mod)))))) =
        tensorMap (tensorRid U.Mod) (LinMap.id W.Mod) :=
      tensor_ext3_l fun u r w => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul u (W.act.toFun (tmul w (A.unit.toFun r))) = tmul (U.Mod.smul r0 u) w
        rw [h1, tensor_tmul_smul_right, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.counit) (LinMap.id W.Mod))
        (tensorMap U.coact (LinMap.id W.Mod)))) hwireU
    simp only [linMap_comp_assoc] at this ⊢
    exact this
  rw [hfin, U.coact_counit, tensorMap_id]

lemma leftDrinfeldMod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : LeftDrinfeldMod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hbr : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with
  | mk o₁ b₁ ha₁ hn₁ hu₁ hh₁ =>
    cases Z₂ with
    | mk o₂ b₂ ha₂ hn₂ hu₂ hh₂ =>
      dsimp only at hobj hbr
      subst hobj
      have hb : b₁ = b₂ := funext fun W => linIso_ext (hbr W)
      subst hb
      rfl

lemma ydRightRight_ext {k : CRing} {A : Bialgebra k}
    {V₁ V₂ : YDRightRight A}
    (hmod : V₁.mod = V₂.mod)
    (hco : hmod ▸ V₁.coact = V₂.coact) :
    V₁ = V₂ := by
  cases V₁ with
  | mk m₁ c₁ ha₁ hu₁ hy₁ =>
    cases V₂ with
    | mk m₂ c₂ ha₂ hu₂ hy₂ =>
      dsimp only at hmod hco
      subst hmod
      subst hco
      rfl

lemma leftDrinfeldMod_halfBraid_eq {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldMod A) (W : RightMod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.act)
        (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
              (tensorMap (LinMap.id W.Mod) (extractRightCoact Z))))) := by
  apply tensor_ext
  intro w v
  let f := rightModActionHom W w
  have hnat := Z.halfBraid_nat f
  have hpt := congrArg (fun φ => φ.toFun (tmul (A.unit.toFun k.one) v)) hnat
  have hL : (LinMap.comp (Z.halfBraid W).toLin (tensorMap f.toLin (LinMap.id Z.obj.Mod))).toFun
      (tmul (A.unit.toFun k.one) v) = (Z.halfBraid W).toLin.toFun (tmul w v) := by
    change (Z.halfBraid W).toLin.toFun (tmul (W.act.toFun (tmul w (A.unit.toFun k.one))) v) = _
    have hw : W.act.toFun (tmul w (A.unit.toFun k.one)) = w :=
      congrArg (fun φ => φ.toFun w) W.act_unit
    rw [hw]
  have hR : (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) f.toLin) (Z.halfBraid (RightMod.regular A)).toLin).toFun
      (tmul (A.unit.toFun k.one) v) =
      (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.act)
        (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
              (tensorMap (LinMap.id W.Mod) (extractRightCoact Z)))))).toFun (tmul w v) := by
    let g₁ : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod Z.obj.Mod W.Mod) :=
      tensorMap (LinMap.id Z.obj.Mod) f.toLin
    let g₂ : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod Z.obj.Mod W.Mod) :=
      LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.act)
        (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
              (fixLeftLin (LinMap.id (tensorMod W.Mod (tensorMod Z.obj.Mod A.Mod))) w))))
    have hg : g₁ = g₂ := tensor_ext fun _ _ => rfl
    exact congrArg (fun φ => φ.toFun ((extractRightCoact Z).toFun v)) hg
  exact hL.symm.trans (hpt.trans hR)

def toYDRightRightOfMod {k : CRing} {A : Bialgebra k} (Z : LeftDrinfeldMod A) :
    YDRightRight A where
  mod := Z.obj
  coact := extractRightCoact Z
  coact_coassoc := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    let cAA : LinMap (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod) (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod)) :=
      (Z.halfBraid (tensorRightMod (RightMod.regular A) (RightMod.regular A))).toLin
    have hnat : LinMap.comp cAA (tensorMap A.comul (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.comul) cA :=
      Z.halfBraid_nat (rightModComulHom A)
    have hhex : LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod) cAA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (tensorAssoc A.Mod A.Mod Z.obj.Mod))) :=
      Z.halfBraid_hex (RightMod.regular A) (RightMod.regular A)
        (diagRightAct_assoc (RightMod.regular A) (RightMod.regular A))
        (diagRightAct_unit (RightMod.regular A) (RightMod.regular A))
    have hcAA : cAA = LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (tensorAssoc A.Mod A.Mod Z.obj.Mod)))) := by
      have h0 := congrArg (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)) hhex
      rw [← linMap_comp_assoc (tensorAssoc Z.obj.Mod A.Mod A.Mod) (tensorAssocInv Z.obj.Mod A.Mod A.Mod),
          tensorAssoc_inv, linMap_id_comp] at h0
      exact h0
    have hpre := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) hnat
    have hR : LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.comul) (extractRightCoact Z) =
        LinMap.comp cAA (LinMap.comp (tensorMap (LinMap.comp A.comul A.unit) (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) := by
      change LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.comul)
        (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) = _
      rw [← linMap_comp_assoc, ← hpre]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorMap A.comul (LinMap.id Z.obj.Mod)), tensorMap_comp, linMap_id_comp]
    rw [hR, A.comul_unit, hcAA]
    unfold extractRightCoact
    have hwire : LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k))) (LinMap.id Z.obj.Mod))
          (tensorLidInv Z.obj.Mod)) =
        LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod A.Mod Z.obj.Mod)))
          (LinMap.comp (tensorLidInv (tensorMod A.Mod Z.obj.Mod))
            (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) :=
      linMap_ext fun _ => rfl
    have hs1 := congrArg (fun φ => LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) φ)))) hwire
    simp only [linMap_comp_assoc] at hs1 ⊢
    rw [hs1, ← linMap_comp_assoc (tensorMap (LinMap.id A.Mod) cA),
        tensorMap_comp, linMap_id_comp, linMap_comp_id]
    have hsp : tensorMap A.unit cA =
        LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod Z.obj.Mod A.Mod)))
          (tensorMap (LinMap.id (KMod.self k)) cA) := by
      rw [tensorMap_comp, linMap_comp_id, linMap_id_comp]
    rw [hsp]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorMap (LinMap.id (KMod.self k)) cA) (tensorLidInv (tensorMod A.Mod Z.obj.Mod)),
        tensorLidInv_nat cA]
    have hwire2 : LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
        (LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod Z.obj.Mod A.Mod)))
          (tensorLidInv (tensorMod Z.obj.Mod A.Mod))) =
        tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod) :=
      tensor_ext fun _ _ => rfl
    have hs2 := congrArg (fun φ => LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
        (LinMap.comp φ (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))))) hwire2
    simp only [linMap_comp_assoc] at hs2 ⊢
    rw [hs2, ← linMap_comp_assoc (tensorMap cA (LinMap.id A.Mod)),
        tensorMap_comp, linMap_id_comp]
    rfl
  coact_counit := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    have hnat : LinMap.comp (tensorSwap (KMod.self k) Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit) cA := by
      have h0 := Z.halfBraid_nat (rightModCounitHom A)
      rw [Z.halfBraid_unit] at h0
      exact h0
    change LinMap.comp (tensorRid Z.obj.Mod)
      (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
        (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))) = _
    have hpre := congrArg (fun φ => LinMap.comp (tensorRid Z.obj.Mod)
      (LinMap.comp φ (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))) hnat
    simp only [linMap_comp_assoc] at hpre ⊢
    rw [← hpre, ← linMap_comp_assoc (tensorMap A.counit (LinMap.id Z.obj.Mod)),
        tensorMap_comp, linMap_id_comp, A.counit_unit, tensorMap_id, linMap_id_comp]
    exact linMap_ext fun v => by
      change Z.obj.Mod.smul k.one v = v
      exact Z.obj.Mod.one_smul v
  yd_compat := by
    unfold ydRightRightLHS ydRightRightRHS
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    have hact : LinMap.comp cA (diagRightAct (RightMod.regular A) Z.obj) =
        LinMap.comp (diagRightAct Z.obj (RightMod.regular A)) (tensorMap cA (LinMap.id A.Mod)) :=
      Z.halfBraid_act (RightMod.regular A)
    let ins : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod (tensorMod A.Mod Z.obj.Mod) A.Mod) :=
      tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod)
    have hpre := congrArg (fun φ => LinMap.comp φ ins) hact
    -- LHS: cA ∘ diagRightAct A Z ∘ ins = ydRightRightLHS
    have hLHS : LinMap.comp (LinMap.comp cA (diagRightAct (RightMod.regular A) Z.obj)) ins =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp (extractRightCoact Z) Z.obj.act))
                  (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                      (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                        (tensorMap (LinMap.id Z.obj.Mod) A.comul)))))))) := by
      have hcA : cA = LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                (tensorMap (LinMap.id A.Mod) (extractRightCoact Z))))) :=
        leftDrinfeldMod_halfBraid_eq Z (RightMod.regular A)
      have hdiag : LinMap.comp (diagRightAct (RightMod.regular A) Z.obj) ins =
          LinMap.comp (tensorMap (LinMap.id A.Mod) Z.obj.act)
            (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id Z.obj.Mod) A.comul)))) := by
        unfold diagRightAct ins
        dsimp only [RightMod.regular]
        have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.comul)
            (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod)) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
              (tensorMap (LinMap.id Z.obj.Mod) A.comul) := by
          rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_comp_id, linMap_id_comp]
        simp only [linMap_comp_assoc]
        rw [h1]
        have hwire : LinMap.comp (tensorMap A.mul Z.obj.act)
            (LinMap.comp (tensorInterchange A.Mod Z.obj.Mod A.Mod A.Mod)
              (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))) =
            LinMap.comp (tensorMap (LinMap.id A.Mod) Z.obj.act)
              (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) :=
          tensor_ext3_r fun v a₁ a₂ => by
            change tmul (A.mul.toFun (tmul (A.unit.toFun k.one) a₁)) (Z.obj.act.toFun (tmul v a₂)) =
              tmul a₁ (Z.obj.act.toFun (tmul v a₂))
            have ha : A.mul.toFun (tmul (A.unit.toFun k.one) a₁) = a₁ :=
              congrArg (fun φ => φ.toFun a₁) A.one_mul
            rw [ha]
        have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id Z.obj.Mod) A.comul)) hwire
        simp only [linMap_comp_assoc] at this ⊢
        exact this
      dsimp only [RightMod.regular] at hdiag ⊢
      rw [linMap_comp_assoc, hdiag, hcA]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorMap (LinMap.id A.Mod) (extractRightCoact Z)),
          tensorMap_comp, linMap_id_comp]
    -- RHS: diagRightAct Z A ∘ (cA ⊗ id) ∘ ins = ydRightRightRHS
    have hRHS : LinMap.comp (LinMap.comp (diagRightAct Z.obj (RightMod.regular A)) (tensorMap cA (LinMap.id A.Mod))) ins =
        LinMap.comp (tensorMap Z.obj.act A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap (extractRightCoact Z) A.comul)) := by
      unfold diagRightAct ins
      change LinMap.comp (LinMap.comp (LinMap.comp (tensorMap Z.obj.act A.mul)
        (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
          (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.comul))) (tensorMap cA (LinMap.id A.Mod)))
        (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod)) =
        LinMap.comp (tensorMap Z.obj.act A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) A.comul))
      simp only [linMap_comp_assoc]
      rw [tensorMap_comp, linMap_id_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id]
    exact hLHS.symm.trans (hpre.trans hRHS)

def ofYDRightRightMod {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (V : YDRightRight A.toBialgebra) : LeftDrinfeldMod A.toBialgebra where
  obj := V.mod
  halfBraid W :=
    { toLin := halfBraidOfYDRightRightMod V W
      invLin := rrHalfBraidInv B W V.toRightComod
      left_inv := rrHalfBraid_left_inv B W V.toRightComod
      right_inv := rrHalfBraid_right_inv B W V.toRightComod }
  halfBraid_act W := by
    unfold halfBraidOfYDRightRightMod diagRightAct
    simp only [linMap_comp_assoc]
    have hL : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
        (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) V.coact)
                (LinMap.comp (tensorMap W.act V.mod.act)
                  (LinMap.comp (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)
                    (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul))))))) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightLHS V.mod V.coact))
                  (tensorAssoc W.Mod V.mod.Mod A.Mod))))) := by
      unfold ydRightRightLHS
      rw [← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) V.coact) (tensorMap W.act V.mod.act),
          tensorMap_comp, linMap_id_comp]
      have hsp1 : tensorMap W.act (LinMap.comp V.coact V.mod.act) =
          LinMap.comp (tensorMap W.act (LinMap.id (tensorMod V.mod.Mod A.Mod)))
            (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act)) := by
        rw [tensorMap_comp, linMap_comp_id, linMap_id_comp]
      rw [hsp1]
      simp only [linMap_comp_assoc]
      have hwireL : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act))
                    (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)))))) =
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))))
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
              (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod)))
                        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv A.Mod V.mod.Mod A.Mod))
                          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act)))
                            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod V.mod.Mod A.Mod))
                              (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod)))
                                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv V.mod.Mod A.Mod A.Mod))
                                  (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))))))))))))) := by
        apply tensor_ext4_lr
        intro w v a₁ a₂
        let gL : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod V.mod.Mod W.Mod) :=
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (fixLeftLin (LinMap.id (tensorMod W.Mod (tensorMod V.mod.Mod A.Mod))) (W.act.toFun (tmul w a₁))))))
        let gR : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod V.mod.Mod W.Mod) :=
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))))
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
              (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod)))
                        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv A.Mod V.mod.Mod A.Mod))
                          (fixLeftLin (tensorMap (LinMap.id W.Mod) (fixLeftLin (LinMap.id (tensorMod A.Mod (tensorMod V.mod.Mod A.Mod))) a₁)) w))))))))
        have hg : gL = gR := tensor_ext fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.coact.toFun (V.mod.act.toFun (tmul v a₂)))) hg
      have hs1 := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul)) hwireL
      simp only [linMap_comp_assoc] at hs1 ⊢
      rw [hs1, W.act_assoc]
      have hwireM : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                (tensorAssocInv W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))))) =
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.mul))))) :=
        tensor_ext4_rr fun _ _ _ _ => rfl
      have hpull : LinMap.comp (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
          (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul))
            (tensorAssoc W.Mod V.mod.Mod A.Mod) :=
        tensor_ext3_l fun _ _ _ => rfl
      rw [hpull]
      have hs2 := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc V.mod.Mod A.Mod A.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod)))
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv A.Mod V.mod.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act)))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod V.mod.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod)))
                    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv V.mod.Mod A.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul))
                        (tensorAssoc W.Mod V.mod.Mod A.Mod)))))))))) hwireM
      simp only [linMap_comp_assoc] at hs2 ⊢
      rw [hs2]
      repeat rw [← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) _), tensorMap_comp, linMap_id_comp]
      simp only [linMap_comp_assoc]
    have hR : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
        (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightRHS V.mod V.coact))
                (tensorAssoc W.Mod V.mod.Mod A.Mod))))) =
        LinMap.comp (tensorMap V.mod.act W.act)
          (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)
              (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
                (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                      (tensorMap (LinMap.id W.Mod) V.coact))))) (LinMap.id A.Mod)))) := by
      unfold ydRightRightRHS
      -- Compare both sides on `(w ⊗ v) ⊗ a` via `tensor_ext3_l`!
      apply tensor_ext3_l
      intro w v a
      -- Pull out `V.coact v` and `A.comul a`!
      have hcomm : ∀ (x : (tensorMod V.mod.Mod A.Mod).Carrier) (y : (tensorMod A.Mod A.Mod).Carrier),
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
                    (fixLeftLin (LinMap.id (tensorMod W.Mod (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod)))) w)))))).toFun (tmul x y) =
          (LinMap.comp (tensorMap V.mod.act W.act)
            (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
                (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                      (fixLeftLin (LinMap.id (tensorMod W.Mod (tensorMod V.mod.Mod A.Mod))) w))))) (LinMap.id (tensorMod A.Mod A.Mod)))
                (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod)))))).toFun (tmul x y) := by
        intro x y
        have hxy : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
                    (fixLeftLin (LinMap.id (tensorMod W.Mod (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod)))) w))))) =
            LinMap.comp (tensorMap V.mod.act W.act)
              (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
                  (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                      (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                        (fixLeftLin (LinMap.id (tensorMod W.Mod (tensorMod V.mod.Mod A.Mod))) w))))) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))))) :=
          tensor_ext4_lr fun v₀ b a₁ a₂ => by
            change tmul (V.mod.act.toFun (tmul v₀ a₁)) (W.act.toFun (tmul w (A.mul.toFun (tmul b a₂)))) =
              tmul (V.mod.act.toFun (tmul v₀ a₁)) (W.act.toFun (tmul (W.act.toFun (tmul w b)) a₂))
            have hw := congrArg (fun φ => φ.toFun (tmul (tmul w b) a₂)) W.act_assoc
            exact congrArg (tmul (V.mod.act.toFun (tmul v₀ a₁))) hw.symm
        exact congrArg (fun φ => φ.toFun (tmul x y)) hxy
      exact hcomm (V.coact.toFun v) (A.comul.toFun a)
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDRightRightMod
    simp only [linMap_comp_assoc]
    rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
    have h1 : tensorMap f.toLin V.coact =
        LinMap.comp (tensorMap f.toLin (LinMap.id (tensorMod V.mod.Mod A.Mod)))
          (tensorMap (LinMap.id W₁.Mod) V.coact) := by
      rw [tensorMap_comp, linMap_comp_id, linMap_id_comp]
    rw [h1]
    rw [← linMap_comp_assoc (tensorAssocInv W₂.Mod V.mod.Mod A.Mod),
        ← tensorMap_id V.mod.Mod A.Mod,
        tensorAssocInv_nat f.toLin (LinMap.id V.mod.Mod) (LinMap.id A.Mod),
        linMap_comp_assoc,
        ← linMap_comp_assoc (tensorMap (tensorSwap W₂.Mod V.mod.Mod) (LinMap.id A.Mod)),
        tensorMap_comp, linMap_id_comp, tensorSwap_nat]
    have hsp : tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) f.toLin) (tensorSwap W₁.Mod V.mod.Mod)) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id V.mod.Mod) f.toLin) (LinMap.id A.Mod))
          (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorAssoc V.mod.Mod W₂.Mod A.Mod),
        tensorAssoc_nat (LinMap.id V.mod.Mod) f.toLin (LinMap.id A.Mod),
        linMap_comp_assoc,
        ← linMap_comp_assoc (tensorMap (LinMap.id V.mod.Mod) W₂.act),
        tensorMap_comp, linMap_id_comp, ← f.map_act]
    have hsp2 : tensorMap (LinMap.id V.mod.Mod) (LinMap.comp f.toLin W₁.act) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) f.toLin) (tensorMap (LinMap.id V.mod.Mod) W₁.act) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp2]
    simp only [linMap_comp_assoc]
  halfBraid_unit := by
    unfold halfBraidOfYDRightRightMod
    dsimp only [RightMod.unit, trivRightAct]
    have hwire : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorRid (KMod.self k)) (tensorMap (LinMap.id (KMod.self k)) A.counit)))
        (LinMap.comp (tensorAssoc V.mod.Mod (KMod.self k) A.Mod)
          (LinMap.comp (tensorMap (tensorSwap (KMod.self k) V.mod.Mod) (LinMap.id A.Mod))
            (tensorAssocInv (KMod.self k) V.mod.Mod A.Mod))) =
        LinMap.comp (tensorSwap (KMod.self k) V.mod.Mod)
          (tensorMap (LinMap.id (KMod.self k)) (LinMap.comp (tensorRid V.mod.Mod) (tensorMap (LinMap.id V.mod.Mod) A.counit))) :=
      tensor_ext3_r fun r v a => by
        let ea : k.Carrier := A.counit.toFun a
        change tmul v ((KMod.self k).smul ea r) = tmul (V.mod.Mod.smul ea v) r
        rw [tensor_tmul_smul_right, ← tensor_tmul_smul_left]
    have hs := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (KMod.self k)) V.coact)) hwire
    simp only [linMap_comp_assoc] at hs ⊢
    rw [hs, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, V.coact_counit, tensorMap_id, linMap_comp_id]
  halfBraid_hex W₁ W₂ _ _ := by
    unfold halfBraidOfYDRightRightMod
    dsimp only
    unfold diagRightAct
    have hsp1 : tensorMap (LinMap.id V.mod.Mod)
        (LinMap.comp (tensorMap W₁.act W₂.act)
          (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
          (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)) := by
      rw [tensorMap_comp, linMap_id_comp, linMap_comp_assoc]
    rw [hsp1]
    simp only [linMap_comp_assoc]
    have hpull : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))
        (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
          (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod)
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact)))) =
        LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
                  (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact))))) := by
      have hww : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))
          (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
            (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id A.Mod))
              (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod))) =
          LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap (LinMap.id V.mod.Mod) A.comul)))) :=
        tensor_ext3_r fun _ _ _ => rfl
      have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact)) hww
      simp only [linMap_comp_assoc] at this ⊢
      rw [this, tensorMap_comp, linMap_id_comp, V.coact_coassoc]
      have hspA : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
          (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod) (LinMap.comp (tensorMap V.coact (LinMap.id A.Mod)) V.coact)) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact)) := by
        rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
      rw [hspA]
    rw [hpull]
    have hRHS : LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₁.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W₁.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod A.Mod) (tensorMap (LinMap.id W₁.Mod) V.coact))))) (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₂.act)
              (LinMap.comp (tensorAssoc V.mod.Mod W₂.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap W₂.Mod V.mod.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv W₂.Mod V.mod.Mod A.Mod) (tensorMap (LinMap.id W₂.Mod) V.coact))))))
            (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod))) =
        LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
            (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
                      (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact))))))) := by
      -- Compare on pure tensor `(w₁ ⊗ w₂) ⊗ v` via `fL = fR` applied to `(V.coact ⊗ id)(V.coact v)`!
      apply tensor_ext3_l
      intro w₁ w₂ v
      let gL : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
        LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₁.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W₁.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod A.Mod) (tensorMap (LinMap.id W₁.Mod) V.coact))))) (LinMap.id W₂.Mod))
          (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod W₂.Mod)
            (fixLeftLin (tensorMap (LinMap.id W₁.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₂.act)
                (LinMap.comp (tensorAssoc V.mod.Mod W₂.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W₂.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv W₂.Mod V.mod.Mod A.Mod)
                      (fixLeftLin (LinMap.id (tensorMod W₂.Mod (tensorMod V.mod.Mod A.Mod))) w₂)))))) w₁))
      let gR : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
        LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
            (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
                      (fixLeftLin (LinMap.id (tensorMod (tensorMod W₁.Mod W₂.Mod) (tensorMod V.mod.Mod A.Mod))) (tmul w₁ w₂))))))))
      have hg : gL = gR := by
        apply tensor_ext
        intro v₀ a₂
        let hL' : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₁.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W₁.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod A.Mod)
                  (fixLeftLin (LinMap.id (tensorMod W₁.Mod (tensorMod V.mod.Mod A.Mod))) w₁))))) (LinMap.id W₂.Mod))
            (fixRightLin (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) W₂.Mod)) (W₂.act.toFun (tmul w₂ a₂)))
        let hR' : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
          LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                      (fixLeftLin (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (fixRightLin (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) A.Mod)) a₂)) (tmul w₁ w₂)))))))
        have hh : hL' = hR' := tensor_ext fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.coact.toFun v₀)) hh
      exact congrArg (fun φ => φ.toFun (V.coact.toFun v)) hg
    exact hRHS.symm

lemma part3a_ZModLeft_equiv (k : CRing) (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    ∃ (toYDMod : LeftDrinfeldMod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDMod : YDRightRight A.toBialgebra → LeftDrinfeldMod A.toBialgebra),
      (∀ Z, ∃ h : (toYDMod Z).mod = Z.obj,
        h ▸ (toYDMod Z).coact = extractRightCoact Z) ∧
      (∀ V, ∃ h : (ofYDMod V).obj = V.mod,
        ∀ W, h ▸ ((ofYDMod V).halfBraid W).toLin = halfBraidOfYDRightRightMod V W) ∧
      (∀ Z, ofYDMod (toYDMod Z) = Z) ∧
      (∀ V, toYDMod (ofYDMod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
        IsZModLeftHom Z₁ Z₂ f ↔
          LinMap.comp (extractRightCoact Z₂) f.toLin =
            LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) := by
  refine ⟨toYDRightRightOfMod, ofYDRightRightMod B, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact leftDrinfeldMod_ext rfl fun W => (leftDrinfeldMod_halfBraid_eq Z W).symm
  · intro V
    refine ydRightRight_ext rfl ?_
    change extractRightCoact (ofYDRightRightMod B V) = V.coact
    unfold extractRightCoact ofYDRightRightMod halfBraidOfYDRightRightMod
    dsimp only [RightMod.regular]
    have hwire : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
        (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                (tensorLidInv (tensorMod V.mod.Mod A.Mod)))))) =
        LinMap.id (tensorMod V.mod.Mod A.Mod) :=
      tensor_ext fun v a => by
        change tmul v (A.mul.toFun (tmul (A.unit.toFun k.one) a)) = tmul v a
        have ha : A.mul.toFun (tmul (A.unit.toFun k.one) a) = a :=
          congrArg (fun φ => φ.toFun a) A.one_mul
        rw [ha]
    have hcomm : LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact)
        (LinMap.comp (tensorMap A.unit (LinMap.id V.mod.Mod)) (tensorLidInv V.mod.Mod)) =
        LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod V.mod.Mod A.Mod)))
          (LinMap.comp (tensorLidInv (tensorMod V.mod.Mod A.Mod)) V.coact) := by
      rw [← linMap_comp_assoc, tensorMap_comp, linMap_id_comp, linMap_comp_id]
      have hsp : tensorMap A.unit V.coact =
          LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod V.mod.Mod A.Mod)))
            (tensorMap (LinMap.id (KMod.self k)) V.coact) := by
        rw [tensorMap_comp, linMap_comp_id, linMap_id_comp]
      rw [hsp, linMap_comp_assoc, ← tensorLidInv_nat V.coact]
    simp only [linMap_comp_assoc]
    rw [hcomm]
    have hs := congrArg (fun φ => LinMap.comp φ V.coact) hwire
    simp only [linMap_comp_assoc, linMap_id_comp] at hs ⊢
    exact hs
  · intro Z₁ Z₂ f
    constructor
    · intro h
      have hreg := h (RightMod.regular A.toBialgebra)
      unfold extractRightCoact
      have hpre := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap A.unit (LinMap.id Z₁.obj.Mod)) (tensorLidInv Z₁.obj.Mod))) hreg
      have hR : LinMap.comp (tensorMap (LinMap.id A.Mod) f.toLin)
          (LinMap.comp (tensorMap A.unit (LinMap.id Z₁.obj.Mod)) (tensorLidInv Z₁.obj.Mod)) =
          LinMap.comp (LinMap.comp (tensorMap A.unit (LinMap.id Z₂.obj.Mod)) (tensorLidInv Z₂.obj.Mod)) f.toLin := by
        rw [← linMap_comp_assoc, tensorMap_comp, linMap_id_comp, linMap_comp_id]
        have hsp : tensorMap A.unit f.toLin =
            LinMap.comp (tensorMap A.unit (LinMap.id Z₂.obj.Mod)) (tensorMap (LinMap.id (KMod.self k)) f.toLin) := by
          rw [tensorMap_comp, linMap_comp_id, linMap_id_comp]
        rw [hsp, linMap_comp_assoc, tensorLidInv_nat f.toLin, linMap_comp_assoc]
      dsimp only [RightMod.regular] at hpre
      simp only [linMap_comp_assoc] at hpre ⊢
      rw [hR] at hpre
      simp only [linMap_comp_assoc] at hpre
      exact hpre.symm
    · intro hco W
      rw [leftDrinfeldMod_halfBraid_eq Z₁ W, leftDrinfeldMod_halfBraid_eq Z₂ W]
      simp only [linMap_comp_assoc]
      rw [tensorMap_comp, linMap_id_comp, hco]
      have hsp1 : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap f.toLin (LinMap.id A.Mod)))
            (tensorMap (LinMap.id W.Mod) (extractRightCoact Z₁)) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hsp1]
      rw [← linMap_comp_assoc (tensorAssocInv W.Mod Z₂.obj.Mod A.Mod),
          tensorAssocInv_nat (LinMap.id W.Mod) f.toLin (LinMap.id A.Mod),
          linMap_comp_assoc,
          ← linMap_comp_assoc (tensorMap (tensorSwap W.Mod Z₂.obj.Mod) (LinMap.id A.Mod)),
          tensorMap_comp, linMap_id_comp, tensorSwap_nat]
      have hsp2 : tensorMap (LinMap.comp (tensorMap f.toLin (LinMap.id W.Mod)) (tensorSwap W.Mod Z₁.obj.Mod)) (LinMap.id A.Mod) =
          LinMap.comp (tensorMap (tensorMap f.toLin (LinMap.id W.Mod)) (LinMap.id A.Mod))
            (tensorMap (tensorSwap W.Mod Z₁.obj.Mod) (LinMap.id A.Mod)) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hsp2]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorAssoc Z₂.obj.Mod W.Mod A.Mod),
          tensorAssoc_nat f.toLin (LinMap.id W.Mod) (LinMap.id A.Mod),
          linMap_comp_assoc,
          ← linMap_comp_assoc (tensorMap (LinMap.id Z₂.obj.Mod) W.act),
          tensorMap_comp, linMap_id_comp]
      have hsp3 : tensorMap f.toLin (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) (LinMap.id A.Mod))) =
          LinMap.comp (tensorMap f.toLin (LinMap.id W.Mod)) (tensorMap (LinMap.id Z₁.obj.Mod) W.act) := by
        rw [tensorMap_id, linMap_comp_id, tensorMap_comp, linMap_comp_id, linMap_id_comp]
      rw [hsp3]
      simp only [linMap_comp_assoc]

-- ============================================================================
-- Section 5B: Part (3b) Z_r(M^A) ≅ YD^A_A & Unified Part (3)
-- ============================================================================

lemma rightDrinfeldComod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : RightDrinfeldComod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hbr : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with
  | mk o₁ b₁ hc₁ hn₁ hu₁ hh₁ =>
    cases Z₂ with
    | mk o₂ b₂ hc₂ hn₂ hu₂ hh₂ =>
      dsimp only at hobj hbr
      subst hobj
      have hb : b₁ = b₂ := funext fun W => linIso_ext (hbr W)
      subst hb
      rfl

lemma rightDrinfeldComod_triv {k : CRing} {A : Bialgebra k}
    (Z : RightDrinfeldComod A) (M : KMod k) :
    (Z.halfBraid (trivRightComod A M)).toLin = tensorSwap Z.obj.Mod M := by
  apply tensor_ext
  intro v m
  have hnat := Z.halfBraid_nat (rightComodTrivElemHom A M m)
  rw [Z.halfBraid_unit] at hnat
  have hpt := congrArg (fun φ => φ.toFun (tmul v k.one)) hnat
  change (Z.halfBraid (trivRightComod A M)).toLin.toFun (tmul v (M.smul k.one m)) =
    tmul (M.smul k.one m) v at hpt
  rw [M.one_smul m] at hpt
  exact hpt

lemma rightDrinfeldComod_halfBraid_eq {k : CRing} {A : Bialgebra k}
    (Z : RightDrinfeldComod A) (W : RightComod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (extractRightAct Z))
        (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod W.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv Z.obj.Mod W.Mod A.Mod)
              (tensorMap (LinMap.id Z.obj.Mod) W.coact)))) := by
  let cW : LinMap (tensorMod Z.obj.Mod W.Mod) (tensorMod W.Mod Z.obj.Mod) := (Z.halfBraid W).toLin
  let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
    (Z.halfBraid (RightComod.regular A)).toLin
  let cT : LinMap (tensorMod Z.obj.Mod W.Mod) (tensorMod W.Mod Z.obj.Mod) :=
    (Z.halfBraid (trivRightComod A W.Mod)).toLin
  let cTA : LinMap (tensorMod Z.obj.Mod (tensorMod W.Mod A.Mod)) (tensorMod (tensorMod W.Mod A.Mod) Z.obj.Mod) :=
    (Z.halfBraid (tensorRightComod (trivRightComod A W.Mod) (RightComod.regular A))).toLin
  have hnat : LinMap.comp cTA (tensorMap (LinMap.id Z.obj.Mod) W.coact) =
      LinMap.comp (tensorMap W.coact (LinMap.id Z.obj.Mod)) cW :=
    Z.halfBraid_nat (rightComodCoactHom W)
  have hhex : LinMap.comp (tensorAssoc W.Mod A.Mod Z.obj.Mod) cTA =
      LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
        (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap cT (LinMap.id A.Mod))
            (tensorAssocInv Z.obj.Mod W.Mod A.Mod))) :=
    Z.halfBraid_hex (trivRightComod A W.Mod) (RightComod.regular A)
      (diagRightCoact_coassoc (trivRightComod A W.Mod) (RightComod.regular A))
      (diagRightCoact_counit (trivRightComod A W.Mod) (RightComod.regular A))
  have hcT : cT = tensorSwap Z.obj.Mod W.Mod := rightDrinfeldComod_triv Z W.Mod
  rw [hcT] at hhex
  have hproj : LinMap.comp (tensorMap (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)) (LinMap.id Z.obj.Mod))
      (LinMap.comp (tensorMap W.coact (LinMap.id Z.obj.Mod)) cW) = cW := by
    rw [← linMap_comp_assoc, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, W.coact_counit,
        tensorMap_id, linMap_id_comp]
  have hstep := congrArg (LinMap.comp (tensorMap (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)) (LinMap.id Z.obj.Mod))) hnat
  rw [hproj] at hstep
  change cW = _
  rw [← hstep]
  have hcTA : cTA = LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
        (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod W.Mod) (LinMap.id A.Mod))
            (tensorAssocInv Z.obj.Mod W.Mod A.Mod)))) := by
    have h0 := congrArg (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)) hhex
    rw [← linMap_comp_assoc (tensorAssocInv W.Mod A.Mod Z.obj.Mod) (tensorAssoc W.Mod A.Mod Z.obj.Mod),
        tensorAssocInv_assoc, linMap_id_comp] at h0
    exact h0
  rw [hcTA]
  have hwire : LinMap.comp (tensorMap (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)) (LinMap.id Z.obj.Mod))
      (tensorAssocInv W.Mod A.Mod Z.obj.Mod) =
      tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) :=
    tensor_ext3_r fun w a v => by
      let ea : k.Carrier := A.counit.toFun a
      change tmul (W.Mod.smul ea w) v = tmul w (Z.obj.Mod.smul ea v)
      rw [tensor_tmul_smul_left, ← tensor_tmul_smul_right]
  have hs := congrArg (fun φ => LinMap.comp φ
    (LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
      (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod W.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv Z.obj.Mod W.Mod A.Mod)
            (tensorMap (LinMap.id Z.obj.Mod) W.coact)))))) hwire
  simp only [linMap_comp_assoc] at hs ⊢
  rw [hs, ← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))),
      tensorMap_comp, linMap_id_comp]
  rfl

def toYDRightRightOfComod {k : CRing} {A : Bialgebra k} (Z : RightDrinfeldComod A) :
    YDRightRight A where
  mod :=
    { Mod := Z.obj.Mod
      act := extractRightAct Z
      act_assoc := by
        let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
          (Z.halfBraid (RightComod.regular A)).toLin
        let cAA : LinMap (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod)) (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod) :=
          (Z.halfBraid (tensorRightComod (RightComod.regular A) (RightComod.regular A))).toLin
        have hnat : LinMap.comp cA (tensorMap (LinMap.id Z.obj.Mod) A.mul) =
            LinMap.comp (tensorMap A.mul (LinMap.id Z.obj.Mod)) cAA :=
          Z.halfBraid_nat (rightComodMulHom A)
        have hhex : LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod) cAA =
            LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
                  (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) :=
          Z.halfBraid_hex (RightComod.regular A) (RightComod.regular A)
            (diagRightCoact_coassoc (RightComod.regular A) (RightComod.regular A))
            (diagRightCoact_counit (RightComod.regular A) (RightComod.regular A))
        have hcAA : cAA = LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
                  (tensorAssocInv Z.obj.Mod A.Mod A.Mod)))) := by
          have h0 := congrArg (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)) hhex
          rw [← linMap_comp_assoc (tensorAssocInv A.Mod A.Mod Z.obj.Mod) (tensorAssoc A.Mod A.Mod Z.obj.Mod),
              tensorAssocInv_assoc, linMap_id_comp] at h0
          exact h0
        have hpost := congrArg (LinMap.comp (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))) hnat
        have hL : LinMap.comp (extractRightAct Z) (tensorMap (LinMap.id Z.obj.Mod) A.mul) =
            LinMap.comp (tensorLid Z.obj.Mod)
              (LinMap.comp (tensorMap (LinMap.comp A.counit A.mul) (LinMap.id Z.obj.Mod)) cAA) := by
          change LinMap.comp (LinMap.comp (tensorLid Z.obj.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) cA))
            (tensorMap (LinMap.id Z.obj.Mod) A.mul) = _
          rw [linMap_comp_assoc, linMap_comp_assoc, hnat, ← linMap_comp_assoc (tensorMap A.counit (LinMap.id Z.obj.Mod)),
              tensorMap_comp, linMap_id_comp]
        have hLHS_goal : LinMap.comp (extractRightAct Z) (tensorMap (extractRightAct Z) (LinMap.id A.Mod)) =
            LinMap.comp (extractRightAct Z)
              (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul) (tensorAssoc Z.obj.Mod A.Mod A.Mod)) := by
          -- Equate via tensorAssocInv on the right!
          have hR0 : LinMap.comp (extractRightAct Z) (tensorMap (LinMap.id Z.obj.Mod) A.mul) =
              LinMap.comp (LinMap.comp (extractRightAct Z) (tensorMap (extractRightAct Z) (LinMap.id A.Mod)))
                (tensorAssocInv Z.obj.Mod A.Mod A.Mod) := by
            rw [hL, A.counit_mul, hcAA]
            have hwire1 : LinMap.comp (tensorLid Z.obj.Mod)
                (LinMap.comp (tensorMap (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit)) (LinMap.id Z.obj.Mod))
                  (tensorAssocInv A.Mod A.Mod Z.obj.Mod)) =
                LinMap.comp (tensorLid Z.obj.Mod)
                  (tensorMap A.counit (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))) :=
              tensor_ext3_r fun a₁ a₂ v => by
                let e1 : k.Carrier := A.counit.toFun a₁
                let e2 : k.Carrier := A.counit.toFun a₂
                change Z.obj.Mod.smul (k.mul e1 e2) v = Z.obj.Mod.smul e1 (Z.obj.Mod.smul e2 v)
                exact Z.obj.Mod.mul_smul e1 e2 v
            have hs1 := congrArg (fun φ => LinMap.comp φ
              (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
                (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                  (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
                    (tensorAssocInv Z.obj.Mod A.Mod A.Mod))))) hwire1
            simp only [linMap_comp_assoc] at hs1 ⊢
            rw [hs1, ← linMap_comp_assoc (tensorMap A.counit (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))),
                tensorMap_comp, linMap_comp_id]
            have hwire2 : LinMap.comp (tensorLid Z.obj.Mod)
                (LinMap.comp (tensorMap A.counit (extractRightAct Z)) (tensorAssoc A.Mod Z.obj.Mod A.Mod)) =
                LinMap.comp (extractRightAct Z)
                  (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)) :=
              tensor_ext3_l fun a v b => by
                let ea : k.Carrier := A.counit.toFun a
                change Z.obj.Mod.smul ea ((extractRightAct Z).toFun (tmul v b)) =
                  (extractRightAct Z).toFun (tmul (Z.obj.Mod.smul ea v) b)
                rw [tensor_tmul_smul_left, (extractRightAct Z).map_smul]
            have hs2 := congrArg (fun φ => LinMap.comp φ
              (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) hwire2
            simp only [linMap_comp_assoc] at hs2 ⊢
            change LinMap.comp (tensorLid Z.obj.Mod)
              (LinMap.comp (tensorMap A.counit (extractRightAct Z))
                (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                  (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod)))) = _
            rw [hs2, ← linMap_comp_assoc (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)),
                tensorMap_comp, linMap_id_comp]
            rfl
          have hcomp := congrArg (fun φ => LinMap.comp φ (tensorAssoc Z.obj.Mod A.Mod A.Mod)) hR0
          rw [linMap_comp_assoc, linMap_comp_assoc, tensorAssocInv_assoc, linMap_comp_id] at hcomp
          exact hcomp.symm
        exact hLHS_goal
      act_unit := by
        let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
          (Z.halfBraid (RightComod.regular A)).toLin
        have hnat : LinMap.comp cA (tensorMap (LinMap.id Z.obj.Mod) A.unit) =
            LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorSwap Z.obj.Mod (KMod.self k)) := by
          have h0 := Z.halfBraid_nat (rightComodUnitHom A)
          rw [Z.halfBraid_unit] at h0
          exact h0
        change LinMap.comp (LinMap.comp (tensorLid Z.obj.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) cA))
          (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) = _
        have hpre := congrArg (fun φ => LinMap.comp (tensorLid Z.obj.Mod)
          (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) (LinMap.comp φ (tensorRidInv Z.obj.Mod)))) hnat
        simp only [linMap_comp_assoc] at hpre ⊢
        rw [hpre, ← linMap_comp_assoc (tensorMap A.counit (LinMap.id Z.obj.Mod)),
            tensorMap_comp, linMap_id_comp, A.counit_unit, tensorMap_id, linMap_id_comp]
        exact linMap_ext fun v => by
          change Z.obj.Mod.smul k.one v = v
          exact Z.obj.Mod.one_smul v }
  coact := Z.obj.coact
  coact_coassoc := Z.obj.coact_coassoc
  coact_counit := Z.obj.coact_counit
  yd_compat := by
    unfold ydRightRightLHS ydRightRightRHS
    dsimp only
    let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    have hco : LinMap.comp (diagRightCoact (RightComod.regular A) Z.obj) cA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact Z.obj (RightComod.regular A)) :=
      Z.halfBraid_coact (RightComod.regular A)
    let proj : LinMap (tensorMod (tensorMod A.Mod Z.obj.Mod) A.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)
    have hpost := congrArg (LinMap.comp proj) hco
    -- LHS: proj ∘ diagRightCoact A Z ∘ cA = ydRightRightLHS
    have hLHS : LinMap.comp proj (LinMap.comp (diagRightCoact (RightComod.regular A) Z.obj) cA) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp Z.obj.coact (extractRightAct Z)))
                  (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                      (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                        (tensorMap (LinMap.id Z.obj.Mod) A.comul)))))))) := by
      have hcA : cA = LinMap.comp (tensorMap (LinMap.id A.Mod) (extractRightAct Z))
          (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                (tensorMap (LinMap.id Z.obj.Mod) A.comul)))) :=
        rightDrinfeldComod_halfBraid_eq Z (RightComod.regular A)
      have hdiag : LinMap.comp proj (diagRightCoact (RightComod.regular A) Z.obj) =
          LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
            (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                  (tensorMap (LinMap.id A.Mod) Z.obj.coact)))) := by
        unfold proj diagRightCoact
        dsimp only [RightComod.regular]
        rw [← linMap_comp_assoc (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)),
            tensorMap_comp, linMap_comp_id, linMap_id_comp]
        have hwire : LinMap.comp (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) A.mul)
            (tensorInterchange A.Mod A.Mod Z.obj.Mod A.Mod) =
            LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
              (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                    (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id (tensorMod Z.obj.Mod A.Mod)))))) :=
          tensor_ext4_lr fun a₁ a₂ v b => by
            let e1 : k.Carrier := A.counit.toFun a₁
            change tmul (Z.obj.Mod.smul e1 v) (A.mul.toFun (tmul a₂ b)) =
              tmul v (A.mul.toFun (tmul (A.Mod.smul e1 a₂) b))
            rw [tensor_tmul_smul_left, ← tensor_tmul_smul_right, ← A.mul.map_smul, ← tensor_tmul_smul_left]
        have hs := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul Z.obj.coact)) hwire
        rw [← linMap_comp_assoc, hs]
        simp only [linMap_comp_assoc]
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_assoc, A.counit_left]
      dsimp only [RightComod.regular] at hdiag ⊢
      rw [← linMap_comp_assoc, hdiag, hcA]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorMap (LinMap.id A.Mod) Z.obj.coact),
          tensorMap_comp, linMap_id_comp]
    -- RHS: proj ∘ (cA ⊗ id) ∘ diagRightCoact Z A = ydRightRightRHS
    have hRHS : LinMap.comp proj (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact Z.obj (RightComod.regular A))) =
        LinMap.comp (tensorMap (extractRightAct Z) A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap Z.obj.coact A.comul)) := by
      dsimp only [proj, RightComod.regular]
      unfold diagRightCoact
      rw [← linMap_comp_assoc (tensorMap _ (LinMap.id A.Mod)) (tensorMap cA (LinMap.id A.Mod)),
          tensorMap_comp, linMap_id_comp]
      change LinMap.comp (tensorMap (extractRightAct Z) (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap Z.obj.coact A.comul))) = _
      rw [← linMap_comp_assoc (tensorMap (extractRightAct Z) (LinMap.id A.Mod)),
          tensorMap_comp, linMap_comp_id, linMap_id_comp]
    exact hLHS.symm.trans (hpost.trans hRHS)

def ofYDRightRightComod {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (V : YDRightRight A.toBialgebra) : RightDrinfeldComod A.toBialgebra where
  obj := V.toRightComod
  halfBraid W :=
    { toLin := halfBraidOfYDRightRightComod V W
      invLin := rrHalfBraidInv B V.mod W
      left_inv := rrHalfBraid_left_inv B V.mod W
      right_inv := rrHalfBraid_right_inv B V.mod W }
  halfBraid_coact W := by
    unfold halfBraidOfYDRightRightComod diagRightCoact
    dsimp only [YDRightRight.toRightComod]
    simp only [linMap_comp_assoc]
    have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W.Mod A.Mod V.mod.Mod A.Mod)
          (LinMap.comp (tensorMap W.coact V.coact)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                    (tensorMap (LinMap.id V.mod.Mod) W.coact))))))) =
        LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightLHS V.mod V.coact))
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) W.coact))))) := by
      unfold ydRightRightLHS
      rw [← linMap_comp_assoc (tensorMap W.coact V.coact) (tensorMap (LinMap.id W.Mod) V.mod.act),
          tensorMap_comp, linMap_comp_id]
      have hsp1 : tensorMap W.coact (LinMap.comp V.coact V.mod.act) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act))
            (tensorMap W.coact (LinMap.id (tensorMod V.mod.Mod A.Mod))) := by
        rw [tensorMap_comp, linMap_id_comp, linMap_comp_id]
      rw [hsp1]
      simp only [linMap_comp_assoc]
      have hpullW : LinMap.comp (tensorMap W.coact (LinMap.id (tensorMod V.mod.Mod A.Mod)))
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact)))) =
          LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W.Mod A.Mod)) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul))
                    (tensorMap (LinMap.id V.mod.Mod) W.coact))))) := by
        have hww : LinMap.comp (tensorMap W.coact (LinMap.id (tensorMod V.mod.Mod A.Mod)))
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod))) =
            LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W.Mod A.Mod)) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W.Mod A.Mod) A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) (tensorMap W.coact (LinMap.id A.Mod))))) :=
          tensor_ext3_r fun _ _ _ => rfl
        have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id V.mod.Mod) W.coact)) hww
        simp only [linMap_comp_assoc] at this ⊢
        rw [this, tensorMap_comp, linMap_id_comp]
        have hco : LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact =
            LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact) := by
          have h0 := congrArg (LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod)) W.coact_coassoc
          rw [← linMap_comp_assoc (tensorAssocInv W.Mod A.Mod A.Mod) (tensorAssoc W.Mod A.Mod A.Mod),
              tensorAssocInv_assoc, linMap_id_comp] at h0
          exact h0.symm
        rw [hco]
        have hspA : tensorMap (LinMap.id V.mod.Mod)
            (LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)) =
            LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul))
                (tensorMap (LinMap.id V.mod.Mod) W.coact)) := by
          rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_id_comp]
        rw [hspA]
      rw [hpullW]
      have hpullC : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul))
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (tensorAssocInv V.mod.Mod W.Mod A.Mod))) =
          LinMap.comp (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul)))) :=
        tensor_ext3_r fun _ _ _ => rfl
      have hspC : tensorMap (LinMap.id W.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
            (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                    (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                      (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                        (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod A.Mod)
                          (tensorMap (LinMap.id V.mod.Mod) A.comul))))))))) =
          LinMap.comp (tensorMap (LinMap.id W.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
              (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                    (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                      (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                        (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                          (tensorAssocInv V.mod.Mod A.Mod A.Mod)))))))))
            (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul)) := by
        rw [tensorMap_comp, linMap_id_comp]
        simp only [linMap_comp_assoc]
      rw [hspC]
      simp only [linMap_comp_assoc]
      have hpullC2 := congrArg (fun φ => LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
            (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                    (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                      (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                        (tensorAssocInv V.mod.Mod A.Mod A.Mod)))))))))
          (LinMap.comp φ (tensorMap (LinMap.id V.mod.Mod) W.coact)))) hpullC
      simp only [linMap_comp_assoc] at hpullC2 ⊢
      rw [hpullC2]
      have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.mul)
          (LinMap.comp (tensorInterchange W.Mod A.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act))
              (LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W.Mod A.Mod)) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W.Mod A.Mod) A.Mod)
                    (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))))))) =
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
                (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                      (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                        (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                          (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                            (tensorAssocInv V.mod.Mod A.Mod A.Mod)))))))))
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))))) := by
        apply tensor_ext4_rr
        intro v w a₁ a₂
        let gL : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.mul)
            (LinMap.comp (tensorInterchange W.Mod A.Mod V.mod.Mod A.Mod)
              (fixLeftLin (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) (tensorMod V.mod.Mod A.Mod))) (tmul w a₁)))
        let gR : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
              (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv A.Mod V.mod.Mod A.Mod)))))
              (fixLeftLin (tensorMap (LinMap.id W.Mod) (fixLeftLin (LinMap.id (tensorMod A.Mod (tensorMod V.mod.Mod A.Mod))) a₁)) w))
        have hg : gL = gR := tensor_ext fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.coact.toFun (V.mod.act.toFun (tmul v a₂)))) hg
      have hs := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul))
          (tensorMap (LinMap.id V.mod.Mod) W.coact))) hwire
      simp only [linMap_comp_assoc] at hs ⊢
      exact hs
    have hR : LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightRHS V.mod V.coact))
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact))))) =
        LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact))))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.mul)
            (LinMap.comp (tensorInterchange V.mod.Mod A.Mod W.Mod A.Mod)
              (tensorMap V.coact W.coact))) := by
      unfold ydRightRightRHS
      -- Compare on pure tensor `v ⊗ w` via `V.coact v` and `W.coact w`!
      apply tensor_ext
      intro v w
      -- Use `W.coact_coassoc` on `w`!
      have hcomm : ∀ (x : (tensorMod V.mod.Mod A.Mod).Carrier) (y : (tensorMod W.Mod (tensorMod A.Mod A.Mod)).Carrier),
          (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod)))))).toFun (tmul x y) =
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod))))).toFun (tmul x y) := by
        intro x y
        have hxy : LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod))))) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
                (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                  (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod)))) :=
          tensor_ext4_lr fun v₀ b w₀ a12 =>
            congrArg (fun φ => φ.toFun a12)
              (tensor_ext (f := fixLeftLin (fixLeftLin (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                      (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod)))))) (tmul v₀ b)) w₀)
                (g := fixLeftLin (fixLeftLin (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
                  (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                      (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
                    (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                      (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod))))) (tmul v₀ b)) w₀)
                fun _ _ => rfl)
        exact congrArg (fun φ => φ.toFun (tmul x y)) hxy
      -- Relate LHS to hcomm at `(V.coact v, (id ⊗ A.comul)(W.coact w))` and RHS via `W.coact_coassoc`!
      have hL1 : (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod)
            (LinMap.comp (tensorMap V.mod.act A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))))
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) W.coact)))))).toFun (tmul v w) =
          (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod)))))).toFun
            (tmul (V.coact.toFun v) ((LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact).toFun w)) := by
        let fL : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (LinMap.comp (tensorMap V.mod.act A.mul)
                (LinMap.comp (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))))
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                    (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) v)))))
        let fR : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (fixLeftLin (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod W.Mod (tensorMod A.Mod A.Mod)))) (V.coact.toFun v))
                      (tensorMap (LinMap.id W.Mod) A.comul))))))
        have hf : fL = fR := tensor_ext fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (W.coact.toFun w)) hf
      have hR1 : (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact))))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.mul)
            (LinMap.comp (tensorInterchange V.mod.Mod A.Mod W.Mod A.Mod)
              (tensorMap V.coact W.coact)))).toFun (tmul v w) =
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod))))).toFun
            (tmul (V.coact.toFun v) ((LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact).toFun w)) := by
        have hco : ((LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)).toFun w) =
            (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact).toFun w := by
          have h0 := congrArg (LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod)) W.coact_coassoc
          rw [← linMap_comp_assoc (tensorAssocInv W.Mod A.Mod A.Mod) (tensorAssoc W.Mod A.Mod A.Mod),
              tensorAssocInv_assoc, linMap_id_comp] at h0
          exact congrArg (fun φ => φ.toFun w) h0
        change _ = (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
            (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod))).toFun
          (tmul (V.coact.toFun v) ((LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)).toFun w))
        rw [hco]
        let gL : LinMap (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod W.Mod A.Mod)) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) W.coact))))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.mul)
              (tensorInterchange V.mod.Mod A.Mod W.Mod A.Mod))
        let gR : LinMap (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod W.Mod A.Mod)) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorMap W.coact (LinMap.id A.Mod)))))
        have hg : gL = gR := tensor_ext4_lr fun v₀ b w₀ a => by
          let pL : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                    (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) v₀))))) (LinMap.id A.Mod))
              (fixRightLin (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) (A.mul.toFun (tmul b a)))
          let pR : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
                (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                  (fixLeftLin (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (fixRightLin (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) a)) (tmul v₀ b))))
          have hp : pL = pR := tensor_ext fun _ _ => rfl
          exact congrArg (fun φ => φ.toFun (W.coact.toFun w₀)) hp
        exact congrArg (fun φ => φ.toFun (tmul (V.coact.toFun v) (W.coact.toFun w))) hg
      exact hL1.trans ((hcomm (V.coact.toFun v) ((LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact).toFun w)).trans hR1.symm)
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDRightRightComod
    dsimp only [YDRightRight.toRightComod]
    simp only [linMap_comp_assoc]
    rw [tensorMap_comp, linMap_id_comp, f.map_coact]
    have hsp1 : tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) W₁.coact) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap f.toLin (LinMap.id A.Mod)))
          (tensorMap (LinMap.id V.mod.Mod) W₁.coact) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp1]
    rw [← linMap_comp_assoc (tensorAssocInv V.mod.Mod W₂.Mod A.Mod),
        tensorAssocInv_nat (LinMap.id V.mod.Mod) f.toLin (LinMap.id A.Mod),
        linMap_comp_assoc,
        ← linMap_comp_assoc (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod)),
        tensorMap_comp, linMap_id_comp, tensorSwap_nat]
    have hsp2 : tensorMap (LinMap.comp (tensorMap f.toLin (LinMap.id V.mod.Mod)) (tensorSwap V.mod.Mod W₁.Mod)) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap f.toLin (LinMap.id V.mod.Mod)) (LinMap.id A.Mod))
          (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod)) := by
      rw [tensorMap_comp, linMap_id_comp]
    rw [hsp2]
    simp only [linMap_comp_assoc]
    rw [← linMap_comp_assoc (tensorAssoc W₂.Mod V.mod.Mod A.Mod),
        tensorAssoc_nat f.toLin (LinMap.id V.mod.Mod) (LinMap.id A.Mod),
        linMap_comp_assoc,
        ← linMap_comp_assoc (tensorMap (LinMap.id W₂.Mod) V.mod.act),
        tensorMap_comp, linMap_id_comp]
    have hsp3 : tensorMap f.toLin (LinMap.comp V.mod.act (tensorMap (LinMap.id V.mod.Mod) (LinMap.id A.Mod))) =
        LinMap.comp (tensorMap f.toLin (LinMap.id V.mod.Mod)) (tensorMap (LinMap.id W₁.Mod) V.mod.act) := by
      rw [tensorMap_id, linMap_comp_id, tensorMap_comp, linMap_comp_id, linMap_id_comp]
    rw [hsp3]
    simp only [linMap_comp_assoc]
  halfBraid_unit := by
    unfold halfBraidOfYDRightRightComod
    dsimp only [YDRightRight.toRightComod, RightComod.unit, trivRightCoact]
    exact tensor_ext fun v r => by
      change tmul r (V.mod.act.toFun (tmul v (A.unit.toFun k.one))) = tmul r v
      have hv : V.mod.act.toFun (tmul v (A.unit.toFun k.one)) = v :=
        congrArg (fun φ => φ.toFun v) V.mod.act_unit
      rw [hv]
  halfBraid_hex W₁ W₂ _ _ := by
    unfold halfBraidOfYDRightRightComod
    dsimp only [YDRightRight.toRightComod]
    unfold diagRightCoact
    apply tensor_ext3_r
    intro v w₁ w₂
    have hcomm : ∀ (x : (tensorMod W₁.Mod A.Mod).Carrier) (y : (tensorMod W₂.Mod A.Mod).Carrier),
        (LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.mod.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W₁.Mod W₂.Mod)) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
                  (LinMap.comp (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod W₂.Mod) A.Mod))) v)
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                      (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod)))))))).toFun (tmul x y) =
        (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v))))).toFun (tmul x y) := by
      intro x y
      have hxy : LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.mod.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W₁.Mod W₂.Mod)) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
                  (LinMap.comp (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod W₂.Mod) A.Mod))) v)
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                      (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod))))))) =
          LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
            (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
                (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                    (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                  (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v)))) :=
        tensor_ext4_lr fun x₁ a₁ x₂ a₂ => by
          change tmul x₁ (tmul x₂ (V.mod.act.toFun (tmul v (A.mul.toFun (tmul a₁ a₂))))) =
            tmul x₁ (tmul x₂ (V.mod.act.toFun (tmul (V.mod.act.toFun (tmul v a₁)) a₂)))
          have hv := congrArg (fun φ => φ.toFun (tmul (tmul v a₁) a₂)) V.mod.act_assoc
          exact congrArg (fun u => tmul x₁ (tmul x₂ u)) hv.symm
      exact congrArg (fun φ => φ.toFun (tmul x y)) hxy
    have hR1 : (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v))))).toFun
          (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)) =
        (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W₂.Mod A.Mod) (tensorMap (LinMap.id V.mod.Mod) W₂.coact))))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod A.Mod) (tensorMap (LinMap.id V.mod.Mod) W₁.coact))))) (LinMap.id W₂.Mod))
              (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)))).toFun (tmul v (tmul w₁ w₂)) := by
      let pL : LinMap (tensorMod W₁.Mod A.Mod) (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
        LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                (LinMap.comp (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v)
                  (fixRightLin (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) (W₂.coact.toFun w₂))))))
      let pR : LinMap (tensorMod W₁.Mod A.Mod) (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
        LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W₂.Mod A.Mod) (tensorMap (LinMap.id V.mod.Mod) W₂.coact))))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)
                    (fixLeftLin (LinMap.id (tensorMod V.mod.Mod (tensorMod W₁.Mod A.Mod))) v))))) (LinMap.id W₂.Mod))
              (fixRightLin (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) W₂.Mod)) w₂)))
      have hp : pL = pR := tensor_ext fun _ _ => rfl
      exact congrArg (fun φ => φ.toFun (W₁.coact.toFun w₁)) hp
    exact (hcomm (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)).trans hR1

lemma part3b_ZComodRight_equiv (k : CRing) (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    ∃ (toYDComod : RightDrinfeldComod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDComod : YDRightRight A.toBialgebra → RightDrinfeldComod A.toBialgebra),
      (∀ Z, ∃ h : (toYDComod Z).toRightComod = Z.obj,
        (congrArg RightComod.Mod h) ▸ (toYDComod Z).mod.act = extractRightAct Z) ∧
      (∀ V, ∃ h : (ofYDComod V).obj = V.toRightComod,
        ∀ W, (@Eq.trans (KMod k) (ofYDComod V).obj.Mod V.toRightComod.Mod V.mod.Mod (congrArg RightComod.Mod h) rfl) ▸
          ((ofYDComod V).halfBraid W).toLin = halfBraidOfYDRightRightComod V W) ∧
      (∀ Z, ofYDComod (toYDComod Z) = Z) ∧
      (∀ V, toYDComod (ofYDComod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
        IsZComodRightHom Z₁ Z₂ f ↔
          LinMap.comp f.toLin (extractRightAct Z₁) =
            LinMap.comp (extractRightAct Z₂) (tensorMap f.toLin (LinMap.id A.Mod))) := by
  refine ⟨toYDRightRightOfComod, ofYDRightRightComod B, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact rightDrinfeldComod_ext rfl fun W => (rightDrinfeldComod_halfBraid_eq Z W).symm
  · intro V
    have hact : extractRightAct (ofYDRightRightComod B V) = V.mod.act := by
      unfold extractRightAct ofYDRightRightComod halfBraidOfYDRightRightComod
      dsimp only [YDRightRight.toRightComod, RightComod.regular]
      have hwire : LinMap.comp (tensorLid V.mod.Mod)
          (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorMap (LinMap.id A.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod A.Mod A.Mod))))) =
          LinMap.comp V.mod.act (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod)))) :=
        tensor_ext3_r fun v a₁ a₂ => by
          let e1 : k.Carrier := A.counit.toFun a₁
          change V.mod.Mod.smul e1 (V.mod.act.toFun (tmul v a₂)) = V.mod.act.toFun (tmul v (A.Mod.smul e1 a₂))
          rw [tensor_tmul_smul_right, V.mod.act.map_smul]
      have hs := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id V.mod.Mod) A.comul)) hwire
      simp only [linMap_comp_assoc] at hs ⊢
      rw [hs, tensorMap_comp, linMap_id_comp, linMap_comp_assoc, A.counit_left, tensorMap_id, linMap_comp_id]
    have hext : ∀ {M : KMod k} {act₁ act₂ : LinMap (tensorMod M A.Mod) M}
        {ha₁ ha₂ hu₁ hu₂} {c : LinMap M (tensorMod M A.Mod)} {hc1₁ hc1₂ hc2₁ hc2₂ hy₁ hy₂},
        act₁ = act₂ →
        (⟨⟨M, act₁, ha₁, hu₁⟩, c, hc1₁, hc2₁, hy₁⟩ : YDRightRight A.toBialgebra) =
          ⟨⟨M, act₂, ha₂, hu₂⟩, c, hc1₂, hc2₂, hy₂⟩ := by
      intro M act₁ act₂ ha₁ ha₂ hu₁ hu₂ c hc1₁ hc1₂ hc2₁ hc2₂ hy₁ hy₂ h
      subst h
      rfl
    cases V with
    | mk m c hc1 hc2 hy =>
      cases m with
      | mk M act ha hu =>
        exact hext hact
  · intro Z₁ Z₂ f
    constructor
    · intro h
      have hreg := h (RightComod.regular A.toBialgebra)
      unfold extractRightAct
      have hpost := congrArg (LinMap.comp (LinMap.comp (tensorLid Z₂.obj.Mod) (tensorMap A.counit (LinMap.id Z₂.obj.Mod)))) hreg
      have hL : LinMap.comp (LinMap.comp (tensorLid Z₂.obj.Mod) (tensorMap A.counit (LinMap.id Z₂.obj.Mod)))
          (tensorMap (LinMap.id A.Mod) f.toLin) =
          LinMap.comp f.toLin (LinMap.comp (tensorLid Z₁.obj.Mod) (tensorMap A.counit (LinMap.id Z₁.obj.Mod))) :=
        tensor_ext fun a v => (f.toLin.map_smul (A.counit.toFun a) v).symm
      dsimp only [RightComod.regular] at hpost
      rw [← linMap_comp_assoc, hL] at hpost
      exact hpost
    · intro hact W
      rw [rightDrinfeldComod_halfBraid_eq Z₁ W, rightDrinfeldComod_halfBraid_eq Z₂ W]
      simp only [linMap_comp_assoc]
      have h1 : LinMap.comp (tensorMap (LinMap.id Z₂.obj.Mod) W.coact) (tensorMap f.toLin (LinMap.id W.Mod)) =
          LinMap.comp (tensorMap f.toLin (LinMap.id (tensorMod W.Mod A.Mod))) (tensorMap (LinMap.id Z₁.obj.Mod) W.coact) := by
        rw [tensorMap_comp, tensorMap_comp, linMap_id_comp, linMap_comp_id, linMap_comp_id, linMap_id_comp]
      rw [h1, ← linMap_comp_assoc (tensorAssocInv Z₂.obj.Mod W.Mod A.Mod),
          ← tensorMap_id W.Mod A.Mod,
          tensorAssocInv_nat f.toLin (LinMap.id W.Mod) (LinMap.id A.Mod),
          linMap_comp_assoc,
          ← linMap_comp_assoc (tensorMap (tensorSwap Z₂.obj.Mod W.Mod) (LinMap.id A.Mod)),
          tensorMap_comp, linMap_id_comp, tensorSwap_nat]
      have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (tensorSwap Z₁.obj.Mod W.Mod)) (LinMap.id A.Mod) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) f.toLin) (LinMap.id A.Mod))
            (tensorMap (tensorSwap Z₁.obj.Mod W.Mod) (LinMap.id A.Mod)) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hsp1]
      simp only [linMap_comp_assoc]
      rw [← linMap_comp_assoc (tensorAssoc W.Mod Z₂.obj.Mod A.Mod),
          tensorAssoc_nat (LinMap.id W.Mod) f.toLin (LinMap.id A.Mod),
          linMap_comp_assoc,
          ← linMap_comp_assoc (tensorMap (LinMap.id W.Mod) (extractRightAct Z₂)),
          tensorMap_comp, linMap_id_comp, ← hact]
      have hsp2 : tensorMap (LinMap.id W.Mod) (LinMap.comp f.toLin (extractRightAct Z₁)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (tensorMap (LinMap.id W.Mod) (extractRightAct Z₁)) := by
        rw [tensorMap_comp, linMap_id_comp]
      rw [hsp2]
      simp only [linMap_comp_assoc]

lemma part3_bijectiveAntipode_equiv (k : CRing) (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    ∃ (toYDMod : LeftDrinfeldMod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDMod : YDRightRight A.toBialgebra → LeftDrinfeldMod A.toBialgebra)
      (toYDComod : RightDrinfeldComod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDComod : YDRightRight A.toBialgebra → RightDrinfeldComod A.toBialgebra),
      (∀ Z, ∃ h : (toYDMod Z).mod = Z.obj,
        h ▸ (toYDMod Z).coact = extractRightCoact Z) ∧
      (∀ V, ∃ h : (ofYDMod V).obj = V.mod,
        ∀ W, h ▸ ((ofYDMod V).halfBraid W).toLin = halfBraidOfYDRightRightMod V W) ∧
      (∀ Z, ofYDMod (toYDMod Z) = Z) ∧
      (∀ V, toYDMod (ofYDMod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
        IsZModLeftHom Z₁ Z₂ f ↔
          LinMap.comp (extractRightCoact Z₂) f.toLin =
            LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) ∧
      (∀ Z, ∃ h : (toYDComod Z).toRightComod = Z.obj,
        (congrArg RightComod.Mod h) ▸ (toYDComod Z).mod.act = extractRightAct Z) ∧
      (∀ V, ∃ h : (ofYDComod V).obj = V.toRightComod,
        ∀ W, (@Eq.trans (KMod k) (ofYDComod V).obj.Mod V.toRightComod.Mod V.mod.Mod (congrArg RightComod.Mod h) rfl) ▸
          ((ofYDComod V).halfBraid W).toLin = halfBraidOfYDRightRightComod V W) ∧
      (∀ Z, ofYDComod (toYDComod Z) = Z) ∧
      (∀ V, toYDComod (ofYDComod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
        IsZComodRightHom Z₁ Z₂ f ↔
          LinMap.comp f.toLin (extractRightAct Z₁) =
            LinMap.comp (extractRightAct Z₂) (tensorMap f.toLin (LinMap.id A.Mod))) ∧
      (∀ (V U : YDRightRight A.toBialgebra),
        halfBraidOfYDRightRightMod U V.mod =
          halfBraidOfYDRightRightComod V U.toRightComod) := by
  obtain ⟨toM, ofM, hm1, hm2, hm3, hm4, hm5⟩ := part3a_ZModLeft_equiv k A B
  obtain ⟨toC, ofC, hc1, hc2, hc3, hc4, hc5⟩ := part3b_ZComodRight_equiv k A B
  exact ⟨toM, ofM, toC, ofC, hm1, hm2, hm3, hm4, hm5, hc1, hc2, hc3, hc4, hc5, fun _ _ => rfl⟩

-- ============================================================================
-- Section 6: Infinite-Dimensional Witnesses (Z[Z], Z[N]) & Main Theorem

lemma int_beq_eq_true {a b : Int} (h : a = b) : (a == b) = true := by
  subst h
  change decide (a = a) = true
  exact decide_eq_true rfl

lemma int_beq_eq_false {a b : Int} (h : a ≠ b) : (a == b) = false := by
  change decide (a = b) = false
  exact decide_eq_false h

lemma int_bne_eq_false {a b : Int} (h : a = b) : (a != b) = false := by
  change (!(a == b)) = false
  rw [int_beq_eq_true h]
  rfl

lemma int_bne_eq_true {a b : Int} (h : a ≠ b) : (a != b) = true := by
  change (!(a == b)) = true
  rw [int_beq_eq_false h]
  rfl

lemma nat_beq_eq_true {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h
  change decide (a = a) = true
  exact decide_eq_true rfl

lemma nat_beq_eq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  change decide (a = b) = false
  exact decide_eq_false h

lemma nat_bne_eq_false {a b : Nat} (h : a = b) : (a != b) = false := by
  change (!(a == b)) = false
  rw [nat_beq_eq_true h]
  rfl

lemma nat_bne_eq_true {a b : Nat} (h : a ≠ b) : (a != b) = true := by
  change (!(a == b)) = true
  rw [nat_beq_eq_false h]
  rfl

-- ============================================================================

lemma laurentEval_foldl_shift (l : List (Int × Int)) (n init : Int) :
    l.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) init =
      init + laurentEval l n := by
  induction l generalizing init with
  | nil =>
    unfold laurentEval
    exact (Int.add_zero init).symm
  | cons p t ih =>
    unfold laurentEval
    dsimp only [List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [ih (init + p.2), ih (0 + p.2), Int.zero_add, Int.add_assoc]
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [ih init]
      rfl

lemma laurentEval_append (l₁ l₂ : List (Int × Int)) (n : Int) :
    laurentEval (l₁ ++ l₂) n = laurentEval l₁ n + laurentEval l₂ n := by
  unfold laurentEval
  rw [List.foldl_append, laurentEval_foldl_shift]
  rfl

lemma laurentEval_neg (l : List (Int × Int)) (n : Int) :
    laurentEval (l.map fun p => (p.1, -p.2)) n = -(laurentEval l n) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    unfold laurentEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [laurentEval_foldl_shift, laurentEval_foldl_shift, Int.zero_add, Int.zero_add, ih]
      exact Int.neg_add.symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

lemma laurentEval_smul (r : Int) (l : List (Int × Int)) (n : Int) :
    laurentEval (l.map fun p => (p.1, r * p.2)) n = r * laurentEval l n := by
  induction l with
  | nil => exact (Int.mul_zero r).symm
  | cons p t ih =>
    unfold laurentEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [laurentEval_foldl_shift, laurentEval_foldl_shift, Int.zero_add, Int.zero_add, ih]
      exact (Int.mul_add r p.2 (laurentEval t n)).symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

def laurentCoeff (x : IntLaurent) (n : Int) : Int :=
  Quot.lift (fun l => laurentEval l n) (fun _ _ h => h n) x

lemma intLaurent_ext {x y : IntLaurent} (h : ∀ n, laurentCoeff x n = laurentCoeff y n) :
    x = y := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact Quot.sound h

def intLaurentAdd : IntLaurent → IntLaurent → IntLaurent :=
  Quot.lift₂ (fun l₁ l₂ => Quot.mk LaurentRel (l₁ ++ l₂))
    (fun _ _ _ h => Quot.sound fun n => by rw [laurentEval_append, laurentEval_append, h n])
    (fun _ _ _ h => Quot.sound fun n => by rw [laurentEval_append, laurentEval_append, h n])

def intLaurentNeg : IntLaurent → IntLaurent :=
  Quot.lift (fun l => Quot.mk LaurentRel (l.map fun p => (p.1, -p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [laurentEval_neg, laurentEval_neg, h n])

def intLaurentSmul (r : Int) : IntLaurent → IntLaurent :=
  Quot.lift (fun l => Quot.mk LaurentRel (l.map fun p => (p.1, r * p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [laurentEval_smul, laurentEval_smul, h n])

lemma laurentCoeff_zero (n : Int) : laurentCoeff (Quot.mk LaurentRel []) n = 0 := rfl

lemma laurentCoeff_add (x y : IntLaurent) (n : Int) :
    laurentCoeff (intLaurentAdd x y) n = laurentCoeff x n + laurentCoeff y n := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact laurentEval_append l₁ l₂ n

lemma laurentCoeff_neg (x : IntLaurent) (n : Int) :
    laurentCoeff (intLaurentNeg x) n = -(laurentCoeff x n) := by
  induction x using Quot.ind with
  | _ l => exact laurentEval_neg l n

lemma laurentCoeff_smul (r : Int) (x : IntLaurent) (n : Int) :
    laurentCoeff (intLaurentSmul r x) n = r * laurentCoeff x n := by
  induction x using Quot.ind with
  | _ l => exact laurentEval_smul r l n

lemma laurentCoeff_basis (m n : Int) :
    laurentCoeff (laurentBasis m) n = if m == n then 1 else 0 := by
  change (if m == n then 0 + 1 else 0) = if m == n then 1 else 0
  rcases Decidable.em ((m == n) = true) with h | h
  · simp [h]
  · simp [h]


abbrev intLaurentMod : KMod intCRing where
  Carrier := IntLaurent
  zero := Quot.mk LaurentRel []
  add := intLaurentAdd
  neg := intLaurentNeg
  smul := intLaurentSmul
  add_assoc x y z := intLaurent_ext fun n => by
    erw [laurentCoeff_add, laurentCoeff_add, laurentCoeff_add, laurentCoeff_add]
    exact Int.add_assoc _ _ _
  zero_add x := intLaurent_ext fun n => by
    erw [laurentCoeff_add, laurentCoeff_zero]
    exact Int.zero_add _
  add_left_neg x := intLaurent_ext fun n => by
    erw [laurentCoeff_add, laurentCoeff_neg, laurentCoeff_zero]
    exact Int.add_left_neg _
  add_comm x y := intLaurent_ext fun n => by
    erw [laurentCoeff_add, laurentCoeff_add]
    exact Int.add_comm _ _
  one_smul x := intLaurent_ext fun n => by
    erw [laurentCoeff_smul]
    exact Int.one_mul _
  mul_smul r s x := intLaurent_ext fun n => by
    erw [laurentCoeff_smul, laurentCoeff_smul, laurentCoeff_smul]
    exact Int.mul_assoc _ _ _
  smul_add r x y := intLaurent_ext fun n => by
    erw [laurentCoeff_smul, laurentCoeff_add, laurentCoeff_add, laurentCoeff_smul, laurentCoeff_smul]
    exact Int.mul_add _ _ _
  add_smul r s x := intLaurent_ext fun n => by
    erw [laurentCoeff_smul, laurentCoeff_add, laurentCoeff_smul, laurentCoeff_smul]
    exact Int.add_mul _ _ _

def laurentEvalMod {M : KMod intCRing} (f : Int → M.Carrier) : List (Int × Int) → M.Carrier
  | [] => M.zero
  | (k, c) :: t => M.add (M.smul c (f k)) (laurentEvalMod f t)

lemma laurentEvalMod_append {M : KMod intCRing} (f : Int → M.Carrier)
    (l₁ l₂ : List (Int × Int)) :
    laurentEvalMod f (l₁ ++ l₂) = M.add (laurentEvalMod f l₁) (laurentEvalMod f l₂) := by
  induction l₁ with
  | nil => exact (M.zero_add _).symm
  | cons p t ih =>
    dsimp only [List.cons_append, laurentEvalMod]
    rw [ih, M.add_assoc]

lemma laurentEvalMod_smul {M : KMod intCRing} (f : Int → M.Carrier) (r : Int)
    (l : List (Int × Int)) :
    laurentEvalMod f (l.map fun p => (p.1, r * p.2)) = M.smul r (laurentEvalMod f l) := by
  induction l with
  | nil => exact (kmod_smul_zero M r).symm
  | cons p t ih =>
    dsimp only [List.map, laurentEvalMod]
    rw [ih]
    erw [M.smul_add, M.mul_smul]

def laurentFilterNe (a : Int) (l : List (Int × Int)) : List (Int × Int) :=
  l.filter (fun p => p.1 != a)

lemma laurentEval_cons (p : Int × Int) (t : List (Int × Int)) (n : Int) :
    laurentEval (p :: t) n = (if p.1 == n then p.2 else 0) + laurentEval t n := by
  unfold laurentEval
  dsimp only [List.foldl]
  rcases Decidable.em ((p.1 == n) = true) with h | h
  · simp only [h, ite_true]
    rw [laurentEval_foldl_shift, Int.zero_add]
    rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    exact (Int.zero_add _).symm

lemma laurentEval_filterNe (a n : Int) (l : List (Int × Int)) :
    laurentEval (laurentFilterNe a l) n = if n == a then 0 else laurentEval l n := by
  induction l with
  | nil =>
    cases h : (n == a) <;> rfl
  | cons p t ih =>
    unfold laurentFilterNe at ih ⊢
    dsimp only [List.filter]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hne : (p.1 != a) = false := int_bne_eq_false hpa
      rw [hne]; dsimp only
      rw [ih, laurentEval_cons]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna; rw [int_beq_eq_true rfl]; rfl
      · have hna_b : (n == a) = false := int_beq_eq_false hna
        have hpn_b : (p.1 == n) = false := int_beq_eq_false (fun h => hna (h.symm.trans hpa))
        rw [hna_b, hpn_b]
        exact (Int.zero_add _).symm
    · have hne : (p.1 != a) = true := int_bne_eq_true hpa
      rw [hne]; dsimp only
      rw [laurentEval_cons, laurentEval_cons, ih]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna
        have hpn_b : (p.1 == n) = false := int_beq_eq_false hpa
        rw [hpn_b, int_beq_eq_true rfl]
        rfl
      · have hna_b : (n == a) = false := int_beq_eq_false hna
        rw [hna_b]
        rfl

lemma laurentEvalMod_split {M : KMod intCRing} (f : Int → M.Carrier)
    (a : Int) (l : List (Int × Int)) :
    laurentEvalMod f l = M.add (M.smul (laurentEval l a) (f a)) (laurentEvalMod f (laurentFilterNe a l)) := by
  induction l with
  | nil =>
    change M.zero = M.add (M.smul (0 : Int) (f a)) M.zero
    have hz : M.smul (0 : Int) (f a) = M.zero := by
      have h0 := M.add_smul (0 : Int) (0 : Int) (f a)
      change M.smul ((0 : Int) + (0 : Int)) (f a) = M.add (M.smul (0 : Int) (f a)) (M.smul (0 : Int) (f a)) at h0
      rw [Int.add_zero] at h0
      have h1 := congrArg (M.add (M.neg (M.smul (0 : Int) (f a)))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    rw [hz, M.zero_add]
  | cons p t ih =>
    unfold laurentFilterNe at ih ⊢
    dsimp only [laurentEvalMod, List.filter]
    rw [laurentEval_cons]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hbeq : (p.1 == a) = true := int_beq_eq_true hpa
      have hbne : (p.1 != a) = false := int_bne_eq_false hpa
      rw [hbeq, hbne]; dsimp only
      erw [M.add_smul, M.add_assoc, ← ih, hpa]; rfl
    · have hbeq : (p.1 == a) = false := int_beq_eq_false hpa
      have hbne : (p.1 != a) = true := int_bne_eq_true hpa
      rw [hbeq, hbne]; dsimp only [laurentEvalMod]
      erw [Int.zero_add, ih, ← M.add_assoc, M.add_comm (M.smul p.2 (f p.1)), M.add_assoc]

lemma laurentFilterNe_length_le (a : Int) (l : List (Int × Int)) :
    (laurentFilterNe a l).length ≤ l.length :=
  List.length_filter_le _ _

lemma laurentFilterNe_length_lt (a c : Int) (t : List (Int × Int)) :
    (laurentFilterNe a ((a, c) :: t)).length < ((a, c) :: t).length := by
  unfold laurentFilterNe
  dsimp only [List.filter]
  have hb : (a != a) = false := int_bne_eq_false rfl
  rw [hb]; dsimp only
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma laurentEvalMod_eq_of_rel {M : KMod intCRing} (f : Int → M.Carrier) :
    ∀ (k : Nat) (l₁ l₂ : List (Int × Int)), l₁.length + l₂.length ≤ k →
      LaurentRel l₁ l₂ → laurentEvalMod f l₁ = laurentEvalMod f l₂
  | 0, l₁, l₂, hlen, _ => by
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | k + 1, [], [], _, _ => rfl
  | k + 1, (a, c) :: t₁, l₂, hlen, hrel => by
    rw [laurentEvalMod_split f a ((a, c) :: t₁), laurentEvalMod_split f a l₂, hrel a]
    congr 1
    apply laurentEvalMod_eq_of_rel f k
    · have h1 := laurentFilterNe_length_lt a c t₁
      have h2 := laurentFilterNe_length_le a l₂
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) hlen)
    · intro n
      rw [laurentEval_filterNe, laurentEval_filterNe]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]
  | k + 1, [], (a, c) :: t₂, hlen, hrel => by
    rw [laurentEvalMod_split f a [], laurentEvalMod_split f a ((a, c) :: t₂), hrel a]
    congr 1
    apply laurentEvalMod_eq_of_rel f k
    · have h1 := laurentFilterNe_length_lt a c t₂
      have h0 : (laurentFilterNe a []).length = 0 := rfl
      rw [h0, Nat.zero_add]
      have hlen' : ((a, c) :: t₂).length ≤ k + 1 := by
        simpa [List.length] using hlen
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hlen')
    · intro n
      rw [laurentEval_filterNe, laurentEval_filterNe]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]

def laurentLift {M : KMod intCRing} (f : Int → M.Carrier) : LinMap intLaurentMod M where
  toFun := Quot.lift (laurentEvalMod f)
    (fun l₁ l₂ h => laurentEvalMod_eq_of_rel f (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) h)
  map_add x y := by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact laurentEvalMod_append f l₁ l₂
  map_smul r x := by
    induction x using Quot.ind with
    | _ l => exact laurentEvalMod_smul f r l

lemma laurentLift_basis {M : KMod intCRing} (f : Int → M.Carrier) (n : Int) :
    (laurentLift (M := M) f).toFun (laurentBasis n) = f n := by
  change M.add (M.smul intCRing.one (f n)) M.zero = f n
  rw [M.one_smul, kmod_add_zero]

lemma laurent_linMap_ext {M : KMod intCRing} {f g : LinMap intLaurentMod M}
    (h : ∀ n : Int, f.toFun (laurentBasis n) = g.toFun (laurentBasis n)) :
    f = g := by
  apply linMap_ext
  intro x
  induction x using Quot.ind with
  | _ l =>
  induction l with
  | nil =>
    change f.toFun intLaurentMod.zero = g.toFun intLaurentMod.zero
    rw [linMap_map_zero, linMap_map_zero]
  | cons p t ih =>
    let qt : IntLaurent := Quot.mk LaurentRel t
    have hsplit : (Quot.mk LaurentRel (p :: t) : IntLaurent) =
        intLaurentMod.add (intLaurentMod.smul p.2 (laurentBasis p.1)) qt :=
      intLaurent_ext fun n => by
        change laurentEval (p :: t) n = laurentCoeff (intLaurentAdd (intLaurentSmul p.2 (laurentBasis p.1)) qt) n
        rw [laurentCoeff_add, laurentCoeff_smul, laurentCoeff_basis]
        change laurentEval (p :: t) n = p.2 * (if p.1 == n then 1 else 0) + laurentEval t n
        rw [laurentEval_cons]
        rcases Decidable.em ((p.1 == n) = true) with hpn | hpn
        · rw [hpn]; simp
        · have hpn' : (p.1 == n) = false := by
            cases h0 : (p.1 == n)
            · rfl
            · exact absurd h0 hpn
          rw [hpn']; simp
    erw [hsplit, f.map_add, g.map_add, f.map_smul, g.map_smul, h p.1, ih]

def intLaurentMul : LinMap (tensorMod intLaurentMod intLaurentMod) intLaurentMod :=
  tensorLift
    (fun x y => (laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun y)).toFun x)
    (fun x₁ x₂ y => (laurentLift (M := intLaurentMod) _).map_add x₁ x₂)
    (fun x y₁ y₂ => by
      have h : laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun (intLaurentMod.add y₁ y₂)) =
          { toFun := fun z => intLaurentMod.add
              ((laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun y₁)).toFun z)
              ((laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun y₂)).toFun z)
            map_add := fun a b => by
              rw [(laurentLift (M := intLaurentMod) _).map_add, (laurentLift (M := intLaurentMod) _).map_add]
              rw [intLaurentMod.add_assoc, intLaurentMod.add_assoc]
              congr 1
              rw [← intLaurentMod.add_assoc, intLaurentMod.add_comm ((laurentLift (M := intLaurentMod) _).toFun b), intLaurentMod.add_assoc]
            map_smul := fun r a => by
              rw [(laurentLift (M := intLaurentMod) _).map_smul, (laurentLift (M := intLaurentMod) _).map_smul, intLaurentMod.smul_add] } :=
        laurent_linMap_ext fun m => by
          dsimp only
          erw [laurentLift_basis, laurentLift_basis, laurentLift_basis, (laurentLift (M := intLaurentMod) _).map_add]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun r x y => (laurentLift (M := intLaurentMod) _).map_smul r x)
    (fun r x y => by
      have h : laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun (intLaurentMod.smul r y)) =
          { toFun := fun z => intLaurentMod.smul r
              ((laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun y)).toFun z)
            map_add := fun a b => by rw [(laurentLift (M := intLaurentMod) _).map_add, intLaurentMod.smul_add]
            map_smul := fun s a => by
              rw [(laurentLift (M := intLaurentMod) _).map_smul, ← intLaurentMod.mul_smul, ← intLaurentMod.mul_smul]
              rw [intCRing.mul_comm r s] } :=
        laurent_linMap_ext fun m => by
          dsimp only
          erw [laurentLift_basis, laurentLift_basis, (laurentLift (M := intLaurentMod) _).map_smul]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun y => linMap_map_zero _)
    (fun x => by
      have h : laurentLift (M := intLaurentMod) (fun m => (laurentLift (M := intLaurentMod) (fun n => laurentBasis (m + n))).toFun intLaurentMod.zero) =
          { toFun := fun _ => intLaurentMod.zero
            map_add := fun _ _ => (intLaurentMod.zero_add _).symm
            map_smul := fun r _ => (kmod_smul_zero intLaurentMod r).symm } :=
        laurent_linMap_ext fun m => by
          erw [laurentLift_basis, linMap_map_zero]
      exact congrArg (fun φ => φ.toFun x) h)

lemma intLaurentMul_basis (m n : Int) :
    intLaurentMul.toFun (tmul (laurentBasis m) (laurentBasis n)) = laurentBasis (m + n) := by
  change (laurentLift (M := intLaurentMod) (fun m' => (laurentLift (M := intLaurentMod) (fun n' => laurentBasis (m' + n'))).toFun (laurentBasis n))).toFun (laurentBasis m) = _
  rw [laurentLift_basis, laurentLift_basis]

def intLaurentUnit : LinMap (KMod.self intCRing) intLaurentMod where
  toFun r := intLaurentMod.smul r (laurentBasis 0)
  map_add r s := intLaurentMod.add_smul r s (laurentBasis 0)
  map_smul r s := intLaurentMod.mul_smul r s (laurentBasis 0)

def intLaurentComul : LinMap intLaurentMod (tensorMod intLaurentMod intLaurentMod) :=
  laurentLift (M := tensorMod intLaurentMod intLaurentMod) fun n => tmul (laurentBasis n) (laurentBasis n)

def intLaurentCounit : LinMap intLaurentMod (KMod.self intCRing) :=
  laurentLift (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))

lemma intLaurentCounit_basis (n : Int) :
    intLaurentCounit.toFun (laurentBasis n) = intCRing.one :=
  laurentLift_basis (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier)) n

def intLaurentAntipode : LinMap intLaurentMod intLaurentMod :=
  laurentLift (M := intLaurentMod) fun n => laurentBasis (-n)

lemma laurent_tensor_ext {M : KMod intCRing}
    {f g : LinMap (tensorMod intLaurentMod intLaurentMod) M}
    (h : ∀ m n : Int, f.toFun (tmul (laurentBasis m) (laurentBasis n)) =
      g.toFun (tmul (laurentBasis m) (laurentBasis n))) :
    f = g :=
  tensor_ext fun x y =>
    congrArg (fun φ => φ.toFun x)
      (laurent_linMap_ext (f := fixRightLin f y) (g := fixRightLin g y) fun m =>
        congrArg (fun ψ => ψ.toFun y)
          (laurent_linMap_ext (f := fixLeftLin f (laurentBasis m)) (g := fixLeftLin g (laurentBasis m)) fun n => h m n))

lemma laurent_tensor_ext3_l {M : KMod intCRing}
    {f g : LinMap (tensorMod (tensorMod intLaurentMod intLaurentMod) intLaurentMod) M}
    (h : ∀ a b c : Int,
      f.toFun (tmul (tmul (laurentBasis a) (laurentBasis b)) (laurentBasis c)) =
      g.toFun (tmul (tmul (laurentBasis a) (laurentBasis b)) (laurentBasis c))) :
    f = g :=
  tensor_ext fun xy z =>
    congrArg (fun φ => φ.toFun xy)
      (laurent_tensor_ext (f := fixRightLin f z) (g := fixRightLin g z) fun a b =>
        congrArg (fun ψ => ψ.toFun z)
          (laurent_linMap_ext (f := fixLeftLin f (tmul (laurentBasis a) (laurentBasis b)))
                              (g := fixLeftLin g (tmul (laurentBasis a) (laurentBasis b))) fun c => h a b c))

def intLaurentHopf : HopfAlgebra intCRing where
  Mod := intLaurentMod
  mul := intLaurentMul
  unit := intLaurentUnit
  comul := intLaurentComul
  counit := intLaurentCounit
  mul_assoc := laurent_tensor_ext3_l fun a b c => by
    change intLaurentMul.toFun (tmul (intLaurentMul.toFun (tmul (laurentBasis a) (laurentBasis b))) (laurentBasis c)) =
      intLaurentMul.toFun (tmul (laurentBasis a) (intLaurentMul.toFun (tmul (laurentBasis b) (laurentBasis c))))
    rw [intLaurentMul_basis, intLaurentMul_basis, intLaurentMul_basis, intLaurentMul_basis, Int.add_assoc]
  one_mul := laurent_linMap_ext fun n => by
    change intLaurentMul.toFun (tmul (intLaurentMod.smul intCRing.one (laurentBasis 0)) (laurentBasis n)) = laurentBasis n
    rw [intLaurentMod.one_smul, intLaurentMul_basis, Int.zero_add]
  mul_one := laurent_linMap_ext fun n => by
    change intLaurentMul.toFun (tmul (laurentBasis n) (intLaurentMod.smul intCRing.one (laurentBasis 0))) = laurentBasis n
    rw [intLaurentMod.one_smul, intLaurentMul_basis, Int.add_zero]
  comul_coassoc := laurent_linMap_ext fun n => by
    change (tensorMap (LinMap.id intLaurentMod) intLaurentComul).toFun (intLaurentComul.toFun (laurentBasis n)) =
      (tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun
        ((tensorMap intLaurentComul (LinMap.id intLaurentMod)).toFun (intLaurentComul.toFun (laurentBasis n)))
    unfold intLaurentComul
    rw [laurentLift_basis]
    change tmul (laurentBasis n) ((laurentLift (M := tensorMod intLaurentMod intLaurentMod) _).toFun (laurentBasis n)) =
      (tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun (tmul ((laurentLift (M := tensorMod intLaurentMod intLaurentMod) _).toFun (laurentBasis n)) (laurentBasis n))
    rw [laurentLift_basis]
    rfl
  counit_left := laurent_linMap_ext fun n => by
    change (tensorLid intLaurentMod).toFun ((tensorMap intLaurentCounit (LinMap.id intLaurentMod)).toFun (intLaurentComul.toFun (laurentBasis n))) = laurentBasis n
    unfold intLaurentComul
    rw [laurentLift_basis]
    change intLaurentMod.smul (intLaurentCounit.toFun (laurentBasis n)) (laurentBasis n) = laurentBasis n
    rw [intLaurentCounit_basis]
    exact intLaurentMod.one_smul _
  counit_right := laurent_linMap_ext fun n => by
    change (tensorRid intLaurentMod).toFun ((tensorMap (LinMap.id intLaurentMod) intLaurentCounit).toFun (intLaurentComul.toFun (laurentBasis n))) = laurentBasis n
    unfold intLaurentComul
    rw [laurentLift_basis]
    change intLaurentMod.smul (intLaurentCounit.toFun (laurentBasis n)) (laurentBasis n) = laurentBasis n
    rw [intLaurentCounit_basis]
    exact intLaurentMod.one_smul _
  comul_mul := laurent_tensor_ext fun m n => by
    change intLaurentComul.toFun (intLaurentMul.toFun (tmul (laurentBasis m) (laurentBasis n))) =
      (tensorMap intLaurentMul intLaurentMul).toFun
        ((tensorInterchange intLaurentMod intLaurentMod intLaurentMod intLaurentMod).toFun
          ((tensorMap intLaurentComul intLaurentComul).toFun (tmul (laurentBasis m) (laurentBasis n))))
    unfold intLaurentComul
    rw [intLaurentMul_basis, laurentLift_basis]
    change tmul (laurentBasis (m + n)) (laurentBasis (m + n)) =
      (tensorMap intLaurentMul intLaurentMul).toFun
        ((tensorInterchange intLaurentMod intLaurentMod intLaurentMod intLaurentMod).toFun
          (tmul ((laurentLift (M := tensorMod intLaurentMod intLaurentMod) _).toFun (laurentBasis m))
                ((laurentLift (M := tensorMod intLaurentMod intLaurentMod) _).toFun (laurentBasis n))))
    rw [laurentLift_basis, laurentLift_basis]
    change tmul (laurentBasis (m + n)) (laurentBasis (m + n)) =
      tmul (intLaurentMul.toFun (tmul (laurentBasis m) (laurentBasis n)))
           (intLaurentMul.toFun (tmul (laurentBasis m) (laurentBasis n)))
    rw [intLaurentMul_basis]
  comul_unit := linMap_ext fun r => by
    change intLaurentComul.toFun (intLaurentMod.smul r (laurentBasis 0)) =
      tmul (intLaurentMod.smul intCRing.one (laurentBasis 0)) (intLaurentMod.smul r (laurentBasis 0))
    erw [intLaurentComul.map_smul, intLaurentMod.one_smul]
    unfold intLaurentComul
    erw [laurentLift_basis, tensor_tmul_smul_right]
  counit_mul := laurent_tensor_ext fun m n => by
    change intLaurentCounit.toFun (intLaurentMul.toFun (tmul (laurentBasis m) (laurentBasis n))) =
      intCRing.mul (intLaurentCounit.toFun (laurentBasis m)) (intLaurentCounit.toFun (laurentBasis n))
    rw [intLaurentMul_basis, intLaurentCounit_basis, intLaurentCounit_basis, intLaurentCounit_basis]
    rfl
  counit_unit := linMap_ext fun r => by
    change intLaurentCounit.toFun (intLaurentMod.smul r (laurentBasis 0)) = r
    erw [intLaurentCounit.map_smul]
    unfold intLaurentCounit
    erw [laurentLift_basis]
    exact Int.mul_one r
  antipode := intLaurentAntipode
  antipode_left := laurent_linMap_ext fun n => by
    change intLaurentMul.toFun ((tensorMap intLaurentAntipode (LinMap.id intLaurentMod)).toFun (intLaurentComul.toFun (laurentBasis n))) =
      intLaurentUnit.toFun (intLaurentCounit.toFun (laurentBasis n))
    unfold intLaurentComul intLaurentAntipode
    rw [laurentLift_basis, intLaurentCounit_basis]
    change intLaurentMul.toFun (tmul ((laurentLift (M := intLaurentMod) _).toFun (laurentBasis n)) (laurentBasis n)) =
      intLaurentMod.smul intCRing.one (laurentBasis 0)
    rw [laurentLift_basis, intLaurentMul_basis, Int.add_left_neg, intLaurentMod.one_smul]
  antipode_right := laurent_linMap_ext fun n => by
    change intLaurentMul.toFun ((tensorMap (LinMap.id intLaurentMod) intLaurentAntipode).toFun (intLaurentComul.toFun (laurentBasis n))) =
      intLaurentUnit.toFun (intLaurentCounit.toFun (laurentBasis n))
    unfold intLaurentComul intLaurentAntipode
    rw [laurentLift_basis, intLaurentCounit_basis]
    change intLaurentMul.toFun (tmul (laurentBasis n) ((laurentLift (M := intLaurentMod) _).toFun (laurentBasis n))) =
      intLaurentMod.smul intCRing.one (laurentBasis 0)
    rw [laurentLift_basis, intLaurentMul_basis, Int.add_right_neg, intLaurentMod.one_smul]

def intLaurentBijectiveAntipode : BijectiveAntipode intLaurentHopf where
  antipodeInv := intLaurentAntipode
  left_inv := laurent_linMap_ext fun n => by
    change intLaurentAntipode.toFun (intLaurentAntipode.toFun (laurentBasis n)) = laurentBasis n
    unfold intLaurentAntipode
    rw [laurentLift_basis, laurentLift_basis, Int.neg_neg]
  right_inv := laurent_linMap_ext fun n => by
    change intLaurentAntipode.toFun (intLaurentAntipode.toFun (laurentBasis n)) = laurentBasis n
    unfold intLaurentAntipode
    rw [laurentLift_basis, laurentLift_basis, Int.neg_neg]

lemma laurentEval_zero_gt (l : List (Int × Int)) :
    ∃ N : Int, ∀ n : Int, N < n → laurentEval l n = 0 := by
  induction l with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons p t ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨if p.1 < N then N else p.1, fun n hn => ?_⟩
    have h1 : p.1 < n := by
      rcases Decidable.em (p.1 < N) with h | h
      · simp only [h, ite_true] at hn; exact Int.lt_trans h hn
      · simp only [h, ite_false] at hn; exact hn
    have h2 : N < n := by
      rcases Decidable.em (p.1 < N) with h | h
      · simp only [h, ite_true] at hn; exact hn
      · simp only [h, ite_false] at hn; exact Int.lt_of_le_of_lt (Int.not_lt.mp h) hn
    have hne : (p.1 == n) = false := int_beq_eq_false (Int.ne_of_lt h1)
    rw [laurentEval_cons, hne]
    simp only [Bool.false_eq_true, ite_false, Int.zero_add]
    exact hN n h2

lemma intLaurent_list_bound (B : List IntLaurent) :
    ∃ N : Int, ∀ b ∈ B, ∀ n : Int, N < n → laurentCoeff b n = 0 := by
  induction B with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons b bs ih =>
    obtain ⟨N₂, hN₂⟩ := ih
    have h1 : ∃ N₁ : Int, ∀ n : Int, N₁ < n → laurentCoeff b n = 0 := by
      induction b using Quot.ind with
      | _ l => exact laurentEval_zero_gt l
    obtain ⟨N₁, hN₁⟩ := h1
    refine ⟨if N₁ < N₂ then N₂ else N₁, fun x hx n hn => ?_⟩
    have hn1 : N₁ < n := by
      rcases Decidable.em (N₁ < N₂) with h | h
      · simp only [h, ite_true] at hn; exact Int.lt_trans h hn
      · simp only [h, ite_false] at hn; exact hn
    have hn2 : N₂ < n := by
      rcases Decidable.em (N₁ < N₂) with h | h
      · simp only [h, ite_true] at hn; exact hn
      · simp only [h, ite_false] at hn; exact Int.lt_of_le_of_lt (Int.not_lt.mp h) hn
    cases hx with
    | head => exact hN₁ n hn1
    | tail _ hmem => exact hN₂ x hmem n hn2

lemma laurentCoeff_linComb_zero (n : Int) (cs : List Int) (B : List IntLaurent)
    (hB : ∀ b ∈ B, laurentCoeff b n = 0) :
    laurentCoeff (linComb intLaurentMod cs B) n = 0 := by
  induction cs generalizing B with
  | nil => rfl
  | cons c cs ih =>
    cases B with
    | nil => rfl
    | cons b bs =>
      dsimp only [linComb]
      erw [laurentCoeff_add, laurentCoeff_smul, hB b List.mem_cons_self, Int.mul_zero, Int.zero_add]
      exact ih bs fun x hx => hB x (List.mem_cons_of_mem b hx)

lemma intLaurent_infiniteRank : IsInfiniteRank intLaurentMod := by
  intro B
  obtain ⟨N, hN⟩ := intLaurent_list_bound B
  refine ⟨laurentBasis (N + 1), fun cs heq => ?_⟩
  have h1 := congrArg (fun x => laurentCoeff x (N + 1)) heq
  rw [laurentCoeff_linComb_zero (N + 1) cs B (fun b hb => hN b hb (N + 1) (Int.lt_add_of_pos_right N (by decide : (0 : Int) < 1))),
      laurentCoeff_basis] at h1
  rw [int_beq_eq_true rfl] at h1; exact absurd h1 (by decide)

def signOfInt (n : Int) : Int :=
  if n % 2 == 0 then 1 else -1

lemma signOfInt_zero : signOfInt 0 = 1 := rfl

lemma signOfInt_one : signOfInt 1 = -1 := rfl

lemma signOfInt_add (m n : Int) : signOfInt (m + n) = signOfInt m * signOfInt n := by
  unfold signOfInt
  have emod2 : ∀ x : Int, x % 2 = 0 ∨ x % 2 = 1 := fun x =>
    match h : x % 2, Int.emod_nonneg x (by decide : (2 : Int) ≠ 0), Int.emod_lt_of_pos x (by decide : (0 : Int) < 2) with
    | Int.ofNat 0, _, _ => Or.inl rfl
    | Int.ofNat 1, _, _ => Or.inr rfl
    | Int.ofNat (k + 2), _, hlt =>
      absurd (Int.ofNat_lt.mp hlt) (Nat.not_lt.mpr (Nat.le_add_left 2 k))
    | Int.negSucc _, hge, _ => nomatch hge
  have hm : m % 2 = 0 ∨ m % 2 = 1 := emod2 m
  have hn : n % 2 = 0 ∨ n % 2 = 1 := emod2 n
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    have hmn : (m + n) % 2 = (m % 2 + n % 2) % 2 := Int.add_emod m n 2
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide

def signOfIntMod (n : Int) : (KMod.self intCRing).Carrier := signOfInt n

def signAct : LinMap (tensorMod (KMod.self intCRing) intLaurentMod) (KMod.self intCRing) :=
  tensorLift
    (fun (r : Int) x => Int.mul r ((laurentLift (M := KMod.self intCRing) signOfIntMod).toFun x))
    (fun (r₁ r₂ : Int) x => Int.add_mul r₁ r₂ _)
    (fun (r : Int) x₁ x₂ => by
      erw [(laurentLift (M := KMod.self intCRing) signOfIntMod).map_add]
      exact Int.mul_add r _ _)
    (fun (s r : Int) x => Int.mul_assoc s r _)
    (fun (s r : Int) x => by
      erw [(laurentLift (M := KMod.self intCRing) signOfIntMod).map_smul]
      let z : Int := (laurentLift (M := KMod.self intCRing) signOfIntMod).toFun x
      change r * (s * z) = s * (r * z)
      rw [← Int.mul_assoc, Int.mul_comm r s, Int.mul_assoc])
    (fun x => Int.zero_mul _)
    (fun (r : Int) => by
      erw [linMap_map_zero (laurentLift (M := KMod.self intCRing) signOfIntMod)]
      exact Int.mul_zero r)

lemma signAct_basis (r n : Int) :
    signAct.toFun (tmul (M := KMod.self intCRing) (N := intLaurentMod) r (laurentBasis n)) = r * signOfInt n := by
  change Int.mul r ((laurentLift (M := KMod.self intCRing) signOfIntMod).toFun (laurentBasis n)) = _
  rw [laurentLift_basis]
  rfl

def signRightMod : RightMod intLaurentHopf.toBialgebra where
  Mod := KMod.self intCRing
  act := signAct
  act_assoc := tensor_ext fun p y => by
    have hp : fixRightLin (LinMap.comp signAct (tensorMap signAct (LinMap.id intLaurentMod))) y =
        fixRightLin (LinMap.comp signAct (LinMap.comp (tensorMap (LinMap.id (KMod.self intCRing)) intLaurentMul)
          (tensorAssoc (KMod.self intCRing) intLaurentMod intLaurentMod))) y :=
      tensor_ext fun r x =>
        congrArg (fun φ => φ.toFun x)
          (laurent_linMap_ext
            (f := fixLeftLin (fixRightLin (LinMap.comp signAct (tensorMap signAct (LinMap.id intLaurentMod))) y) r)
            (g := fixLeftLin (fixRightLin (LinMap.comp signAct (LinMap.comp (tensorMap (LinMap.id (KMod.self intCRing)) intLaurentMul)
              (tensorAssoc (KMod.self intCRing) intLaurentMod intLaurentMod))) y) r)
            fun m =>
              congrArg (fun ψ => ψ.toFun y)
                (laurent_linMap_ext
                  (f := fixLeftLin (LinMap.comp signAct (tensorMap signAct (LinMap.id intLaurentMod))) (tmul r (laurentBasis m)))
                  (g := fixLeftLin (LinMap.comp signAct (LinMap.comp (tensorMap (LinMap.id (KMod.self intCRing)) intLaurentMul)
                    (tensorAssoc (KMod.self intCRing) intLaurentMod intLaurentMod))) (tmul r (laurentBasis m)))
                  fun n => by
                    change signAct.toFun (tmul (signAct.toFun (tmul r (laurentBasis m))) (laurentBasis n)) =
                      signAct.toFun (tmul r (intLaurentMul.toFun (tmul (laurentBasis m) (laurentBasis n))))
                    erw [signAct_basis, signAct_basis, intLaurentMul_basis, signAct_basis,
                         signOfInt_add, Int.mul_assoc]))
    exact congrArg (fun φ => φ.toFun p) hp
  act_unit := linMap_ext fun r => by
    change signAct.toFun (tmul r (intLaurentMod.smul intCRing.one (laurentBasis 0))) = r
    erw [intLaurentMod.one_smul, signAct_basis, signOfInt_zero, Int.mul_one]

def signCoact : LinMap (KMod.self intCRing) (tensorMod (KMod.self intCRing) intLaurentMod) where
  toFun r := tmul (M := KMod.self intCRing) (N := intLaurentMod) r (laurentBasis 1)
  map_add r s := tensor_tmul_add_left (M := KMod.self intCRing) (N := intLaurentMod) r s (laurentBasis 1)
  map_smul r s := tensor_tmul_smul_left (M := KMod.self intCRing) (N := intLaurentMod) r s (laurentBasis 1)

def signYDRightRight : YDRightRight intLaurentHopf.toBialgebra where
  mod := signRightMod
  coact := signCoact
  coact_coassoc := linMap_ext fun r => by
    change tmul r (intLaurentComul.toFun (laurentBasis 1)) =
      tmul r (tmul (laurentBasis 1) (laurentBasis 1))
    unfold intLaurentComul
    rw [laurentLift_basis]
  coact_counit := linMap_ext fun r => by
    change intCRing.mul (intLaurentCounit.toFun (laurentBasis 1)) r = r
    rw [intLaurentCounit_basis]
    exact intCRing.one_mul r
  yd_compat := tensor_ext fun r x =>
    congrArg (fun φ => φ.toFun x)
      (laurent_linMap_ext
        (f := fixLeftLin (ydRightRightLHS signRightMod signCoact) r)
        (g := fixLeftLin (ydRightRightRHS signRightMod signCoact) r)
        fun n => by
          unfold ydRightRightLHS ydRightRightRHS
          dsimp only [signRightMod, signCoact, intLaurentHopf]
          change (tensorMap (LinMap.id (KMod.self intCRing)) intLaurentMul).toFun
            ((tensorAssoc (KMod.self intCRing) intLaurentMod intLaurentMod).toFun
              ((tensorMap (tensorSwap intLaurentMod (KMod.self intCRing)) (LinMap.id intLaurentMod)).toFun
                ((tensorAssocInv intLaurentMod (KMod.self intCRing) intLaurentMod).toFun
                  ((tensorMap (LinMap.id intLaurentMod) (LinMap.comp signCoact signAct)).toFun
                    ((tensorAssoc intLaurentMod (KMod.self intCRing) intLaurentMod).toFun
                      ((tensorMap (tensorSwap (KMod.self intCRing) intLaurentMod) (LinMap.id intLaurentMod)).toFun
                        ((tensorAssocInv (KMod.self intCRing) intLaurentMod intLaurentMod).toFun
                          (tmul r (intLaurentComul.toFun (laurentBasis n)))))))))) =
            (tensorMap signAct intLaurentMul).toFun
              ((tensorInterchange (KMod.self intCRing) intLaurentMod intLaurentMod intLaurentMod).toFun
                (tmul (tmul r (laurentBasis 1)) (intLaurentComul.toFun (laurentBasis n))))
          unfold intLaurentComul
          rw [laurentLift_basis]
          change tmul (signAct.toFun (tmul r (laurentBasis n))) (intLaurentMul.toFun (tmul (laurentBasis n) (laurentBasis 1))) =
            tmul (signAct.toFun (tmul r (laurentBasis n))) (intLaurentMul.toFun (tmul (laurentBasis 1) (laurentBasis n)))
          rw [intLaurentMul_basis, intLaurentMul_basis, Int.add_comm n 1])

lemma part4_positive_witness :
    ∃ (A : HopfAlgebra intCRing) (_ : BijectiveAntipode A),
      A.Mod.Carrier = IntLaurent ∧
      IsInfiniteRank A.Mod ∧
      ∃ (V : YDRightRight A.toBialgebra),
        halfBraidOfYDRightRightMod V V.mod ≠ tensorSwap V.mod.Mod V.mod.Mod := by
  refine ⟨intLaurentHopf, intLaurentBijectiveAntipode, rfl, intLaurent_infiniteRank, signYDRightRight, ?_⟩
  intro heq
  have hpt := congrArg (fun φ => (tensorLid (KMod.self intCRing)).toFun (φ.toFun (tmul (1 : Int) (1 : Int)))) heq
  change Int.mul (1 : Int) (signAct.toFun (tmul (M := KMod.self intCRing) (N := intLaurentMod) (1 : Int) (laurentBasis 1))) = Int.mul (1 : Int) (1 : Int) at hpt
  erw [signAct_basis, signOfInt_one] at hpt
  exact absurd hpt (by decide)

lemma part5_negative_witness_yd :
    ∃ (A : HopfAlgebra intCRing),
      A.Mod.Carrier = IntLaurent ∧
      ydRightRightLHS (RightMod.regular A.toBialgebra) A.comul ≠
        ydRightRightRHS (RightMod.regular A.toBialgebra) A.comul := by
  refine ⟨intLaurentHopf, rfl, ?_⟩
  intro heq
  let probe : LinMap (tensorMod intLaurentMod intLaurentMod) (KMod.self intCRing) :=
    tensorLift
      (fun x y => laurentCoeff x 1 * laurentCoeff y 2)
      (fun x₁ x₂ y => by erw [laurentCoeff_add]; exact Int.add_mul _ _ _)
      (fun x y₁ y₂ => by erw [laurentCoeff_add]; exact Int.mul_add _ _ _)
      (fun (r : Int) x y => by erw [laurentCoeff_smul]; exact Int.mul_assoc r _ _)
      (fun (r : Int) x y => by
        erw [laurentCoeff_smul]
        change laurentCoeff x 1 * (r * laurentCoeff y 2) = r * (laurentCoeff x 1 * laurentCoeff y 2)
        rw [← Int.mul_assoc, Int.mul_comm _ r, Int.mul_assoc])
      (fun y => by erw [laurentCoeff_zero]; exact Int.zero_mul _)
      (fun x => by erw [laurentCoeff_zero]; exact Int.mul_zero _)
  have hpt := congrArg (fun φ => probe.toFun (φ.toFun (tmul (laurentBasis 0) (laurentBasis 1)))) heq
  have hL : probe.toFun ((ydRightRightLHS (RightMod.regular intLaurentHopf.toBialgebra) intLaurentHopf.comul).toFun
      (tmul (laurentBasis 0) (laurentBasis 1))) = (1 : Int) := by
    unfold ydRightRightLHS
    dsimp only [RightMod.regular, intLaurentHopf]
    change probe.toFun
      ((tensorMap (LinMap.id intLaurentMod) intLaurentMul).toFun
        ((tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun
          ((tensorMap (tensorSwap intLaurentMod intLaurentMod) (LinMap.id intLaurentMod)).toFun
            ((tensorAssocInv intLaurentMod intLaurentMod intLaurentMod).toFun
              ((tensorMap (LinMap.id intLaurentMod) (LinMap.comp intLaurentComul intLaurentMul)).toFun
                ((tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun
                  ((tensorMap (tensorSwap intLaurentMod intLaurentMod) (LinMap.id intLaurentMod)).toFun
                    ((tensorAssocInv intLaurentMod intLaurentMod intLaurentMod).toFun
                      (tmul (laurentBasis 0) (intLaurentComul.toFun (laurentBasis 1))))))))))) = (1 : Int)
    change probe.toFun
      ((tensorMap (LinMap.id intLaurentMod) intLaurentMul).toFun
        ((tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun
          ((tensorMap (tensorSwap intLaurentMod intLaurentMod) (LinMap.id intLaurentMod)).toFun
            ((tensorAssocInv intLaurentMod intLaurentMod intLaurentMod).toFun
              ((tensorMap (LinMap.id intLaurentMod) (LinMap.comp intLaurentComul intLaurentMul)).toFun
                ((tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun
                  ((tensorMap (tensorSwap intLaurentMod intLaurentMod) (LinMap.id intLaurentMod)).toFun
                    ((tensorAssocInv intLaurentMod intLaurentMod intLaurentMod).toFun
                      (tmul (laurentBasis 0) (tmul (laurentBasis 1) (laurentBasis 1))))))))))) = (1 : Int)
    change probe.toFun
      ((tensorMap (LinMap.id intLaurentMod) intLaurentMul).toFun
        ((tensorAssoc intLaurentMod intLaurentMod intLaurentMod).toFun
          ((tensorMap (tensorSwap intLaurentMod intLaurentMod) (LinMap.id intLaurentMod)).toFun
            ((tensorAssocInv intLaurentMod intLaurentMod intLaurentMod).toFun
              (tmul (laurentBasis 1) (intLaurentComul.toFun (intLaurentMul.toFun (tmul (laurentBasis 0) (laurentBasis 1))))))))) = (1 : Int)
    rw [intLaurentMul_basis, Int.zero_add]
    unfold intLaurentComul
    rw [laurentLift_basis]
    change laurentCoeff (laurentBasis 1) 1 * laurentCoeff (intLaurentMul.toFun (tmul (laurentBasis 1) (laurentBasis 1))) 2 = (1 : Int)
    rw [intLaurentMul_basis, laurentCoeff_basis, laurentCoeff_basis]
    decide
  have hR : probe.toFun ((ydRightRightRHS (RightMod.regular intLaurentHopf.toBialgebra) intLaurentHopf.comul).toFun
      (tmul (laurentBasis 0) (laurentBasis 1))) = (0 : Int) := by
    unfold ydRightRightRHS
    dsimp only [RightMod.regular, intLaurentHopf]
    change probe.toFun
      ((tensorMap intLaurentMul intLaurentMul).toFun
        ((tensorInterchange intLaurentMod intLaurentMod intLaurentMod intLaurentMod).toFun
          (tmul (intLaurentComul.toFun (laurentBasis 0)) (intLaurentComul.toFun (laurentBasis 1))))) = (0 : Int)
    unfold intLaurentComul
    rw [laurentLift_basis, laurentLift_basis]
    change laurentCoeff (intLaurentMul.toFun (tmul (laurentBasis 0) (laurentBasis 1))) 1 *
      laurentCoeff (intLaurentMul.toFun (tmul (laurentBasis 0) (laurentBasis 1))) 2 = (0 : Int)
    rw [intLaurentMul_basis, Int.zero_add, laurentCoeff_basis, laurentCoeff_basis]
    decide
  rw [hL, hR] at hpt
  change (1 : Int) = (0 : Int) at hpt
  exact absurd hpt (by decide)

-- ============================================================================
-- Part (6): Monoid Bialgebra Z[N] (`IntPoly`) & Non-Invertible Half-Braiding
-- ============================================================================

lemma polyEval_foldl_shift (l : List (Nat × Int)) (n : Nat) (init : Int) :
    l.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) init =
      init + polyEval l n := by
  induction l generalizing init with
  | nil =>
    unfold polyEval
    exact (Int.add_zero init).symm
  | cons p t ih =>
    unfold polyEval
    dsimp only [List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [ih (init + p.2), ih (0 + p.2), Int.zero_add, Int.add_assoc]
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [ih init]
      rfl

lemma polyEval_append (l₁ l₂ : List (Nat × Int)) (n : Nat) :
    polyEval (l₁ ++ l₂) n = polyEval l₁ n + polyEval l₂ n := by
  unfold polyEval
  rw [List.foldl_append, polyEval_foldl_shift]
  rfl

lemma polyEval_neg (l : List (Nat × Int)) (n : Nat) :
    polyEval (l.map fun p => (p.1, -p.2)) n = -(polyEval l n) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    unfold polyEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [polyEval_foldl_shift, polyEval_foldl_shift, Int.zero_add, Int.zero_add, ih]
      exact Int.neg_add.symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

lemma polyEval_smul (r : Int) (l : List (Nat × Int)) (n : Nat) :
    polyEval (l.map fun p => (p.1, r * p.2)) n = r * polyEval l n := by
  induction l with
  | nil => exact (Int.mul_zero r).symm
  | cons p t ih =>
    unfold polyEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [polyEval_foldl_shift, polyEval_foldl_shift, Int.zero_add, Int.zero_add, ih]
      exact (Int.mul_add r p.2 (polyEval t n)).symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

def polyCoeff (x : IntPoly) (n : Nat) : Int :=
  Quot.lift (fun l => polyEval l n) (fun _ _ h => h n) x

lemma intPoly_ext {x y : IntPoly} (h : ∀ n, polyCoeff x n = polyCoeff y n) :
    x = y := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact Quot.sound h

def intPolyAdd : IntPoly → IntPoly → IntPoly :=
  Quot.lift₂ (fun l₁ l₂ => Quot.mk PolyRel (l₁ ++ l₂))
    (fun _ _ _ h => Quot.sound fun n => by rw [polyEval_append, polyEval_append, h n])
    (fun _ _ _ h => Quot.sound fun n => by rw [polyEval_append, polyEval_append, h n])

def intPolyNeg : IntPoly → IntPoly :=
  Quot.lift (fun l => Quot.mk PolyRel (l.map fun p => (p.1, -p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [polyEval_neg, polyEval_neg, h n])

def intPolySmul (r : Int) : IntPoly → IntPoly :=
  Quot.lift (fun l => Quot.mk PolyRel (l.map fun p => (p.1, r * p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [polyEval_smul, polyEval_smul, h n])

lemma polyCoeff_zero (n : Nat) : polyCoeff (Quot.mk PolyRel []) n = 0 := rfl

lemma polyCoeff_add (x y : IntPoly) (n : Nat) :
    polyCoeff (intPolyAdd x y) n = polyCoeff x n + polyCoeff y n := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact polyEval_append l₁ l₂ n

lemma polyCoeff_neg (x : IntPoly) (n : Nat) :
    polyCoeff (intPolyNeg x) n = -(polyCoeff x n) := by
  induction x using Quot.ind with
  | _ l => exact polyEval_neg l n

lemma polyCoeff_smul (r : Int) (x : IntPoly) (n : Nat) :
    polyCoeff (intPolySmul r x) n = r * polyCoeff x n := by
  induction x using Quot.ind with
  | _ l => exact polyEval_smul r l n

lemma polyCoeff_basis (m n : Nat) :
    polyCoeff (polyBasis m) n = if m == n then 1 else 0 := by
  change (if m == n then 0 + 1 else 0) = if m == n then 1 else 0
  rcases Decidable.em ((m == n) = true) with h | h
  · simp [h]
  · simp [h]

abbrev intPolyMod : KMod intCRing where
  Carrier := IntPoly
  zero := Quot.mk PolyRel []
  add := intPolyAdd
  neg := intPolyNeg
  smul := intPolySmul
  add_assoc x y z := intPoly_ext fun n => by
    erw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add]
    exact Int.add_assoc _ _ _
  zero_add x := intPoly_ext fun n => by
    erw [polyCoeff_add, polyCoeff_zero]
    exact Int.zero_add _
  add_left_neg x := intPoly_ext fun n => by
    erw [polyCoeff_add, polyCoeff_neg, polyCoeff_zero]
    exact Int.add_left_neg _
  add_comm x y := intPoly_ext fun n => by
    erw [polyCoeff_add, polyCoeff_add]
    exact Int.add_comm _ _
  one_smul x := intPoly_ext fun n => by
    erw [polyCoeff_smul]
    exact Int.one_mul _
  mul_smul r s x := intPoly_ext fun n => by
    erw [polyCoeff_smul, polyCoeff_smul, polyCoeff_smul]
    exact Int.mul_assoc _ _ _
  smul_add r x y := intPoly_ext fun n => by
    erw [polyCoeff_smul, polyCoeff_add, polyCoeff_add, polyCoeff_smul, polyCoeff_smul]
    exact Int.mul_add _ _ _
  add_smul r s x := intPoly_ext fun n => by
    erw [polyCoeff_smul, polyCoeff_add, polyCoeff_smul, polyCoeff_smul]
    exact Int.add_mul _ _ _

def polyEvalMod {M : KMod intCRing} (f : Nat → M.Carrier) : List (Nat × Int) → M.Carrier
  | [] => M.zero
  | (k, c) :: t => M.add (M.smul c (f k)) (polyEvalMod f t)

lemma polyEvalMod_append {M : KMod intCRing} (f : Nat → M.Carrier)
    (l₁ l₂ : List (Nat × Int)) :
    polyEvalMod f (l₁ ++ l₂) = M.add (polyEvalMod f l₁) (polyEvalMod f l₂) := by
  induction l₁ with
  | nil => exact (M.zero_add _).symm
  | cons p t ih =>
    dsimp only [List.cons_append, polyEvalMod]
    rw [ih, M.add_assoc]

lemma polyEvalMod_smul {M : KMod intCRing} (f : Nat → M.Carrier) (r : Int)
    (l : List (Nat × Int)) :
    polyEvalMod f (l.map fun p => (p.1, r * p.2)) = M.smul r (polyEvalMod f l) := by
  induction l with
  | nil => exact (kmod_smul_zero M r).symm
  | cons p t ih =>
    dsimp only [List.map, polyEvalMod]
    rw [ih]
    erw [M.smul_add, M.mul_smul]

def polyFilterNe (a : Nat) (l : List (Nat × Int)) : List (Nat × Int) :=
  l.filter (fun p => p.1 != a)

lemma polyEval_cons (p : Nat × Int) (t : List (Nat × Int)) (n : Nat) :
    polyEval (p :: t) n = (if p.1 == n then p.2 else 0) + polyEval t n := by
  unfold polyEval
  dsimp only [List.foldl]
  rcases Decidable.em ((p.1 == n) = true) with h | h
  · simp only [h, ite_true]
    rw [polyEval_foldl_shift, Int.zero_add]
    rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    exact (Int.zero_add _).symm

lemma polyEval_filterNe (a n : Nat) (l : List (Nat × Int)) :
    polyEval (polyFilterNe a l) n = if n == a then 0 else polyEval l n := by
  induction l with
  | nil =>
    cases h : (n == a) <;> rfl
  | cons p t ih =>
    unfold polyFilterNe at ih ⊢
    dsimp only [List.filter]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hne : (p.1 != a) = false := nat_bne_eq_false hpa
      rw [hne]; dsimp only
      rw [ih, polyEval_cons]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna; rw [nat_beq_eq_true rfl]; rfl
      · have hna_b : (n == a) = false := nat_beq_eq_false hna
        have hpn_b : (p.1 == n) = false := nat_beq_eq_false (fun h => hna (h.symm.trans hpa))
        rw [hna_b, hpn_b]
        exact (Int.zero_add _).symm
    · have hne : (p.1 != a) = true := nat_bne_eq_true hpa
      rw [hne]; dsimp only
      rw [polyEval_cons, polyEval_cons, ih]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna
        have hpn_b : (p.1 == n) = false := nat_beq_eq_false hpa
        rw [hpn_b, nat_beq_eq_true rfl]
        rfl
      · have hna_b : (n == a) = false := nat_beq_eq_false hna
        rw [hna_b]
        rfl

lemma polyEvalMod_split {M : KMod intCRing} (f : Nat → M.Carrier)
    (a : Nat) (l : List (Nat × Int)) :
    polyEvalMod f l = M.add (M.smul (polyEval l a) (f a)) (polyEvalMod f (polyFilterNe a l)) := by
  induction l with
  | nil =>
    change M.zero = M.add (M.smul (0 : Int) (f a)) M.zero
    have hz : M.smul (0 : Int) (f a) = M.zero := by
      have h0 := M.add_smul (0 : Int) (0 : Int) (f a)
      change M.smul ((0 : Int) + (0 : Int)) (f a) = M.add (M.smul (0 : Int) (f a)) (M.smul (0 : Int) (f a)) at h0
      rw [Int.add_zero] at h0
      have h1 := congrArg (M.add (M.neg (M.smul (0 : Int) (f a)))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    rw [hz, M.zero_add]
  | cons p t ih =>
    unfold polyFilterNe at ih ⊢
    dsimp only [polyEvalMod, List.filter]
    rw [polyEval_cons]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hbeq : (p.1 == a) = true := nat_beq_eq_true hpa
      have hbne : (p.1 != a) = false := nat_bne_eq_false hpa
      rw [hbeq, hbne]; dsimp only
      erw [M.add_smul, M.add_assoc, ← ih, hpa]; rfl
    · have hbeq : (p.1 == a) = false := nat_beq_eq_false hpa
      have hbne : (p.1 != a) = true := nat_bne_eq_true hpa
      rw [hbeq, hbne]; dsimp only [polyEvalMod]
      erw [Int.zero_add, ih, ← M.add_assoc, M.add_comm (M.smul p.2 (f p.1)), M.add_assoc]

lemma polyFilterNe_length_le (a : Nat) (l : List (Nat × Int)) :
    (polyFilterNe a l).length ≤ l.length :=
  List.length_filter_le _ _

lemma polyFilterNe_length_lt (a : Nat) (c : Int) (t : List (Nat × Int)) :
    (polyFilterNe a ((a, c) :: t)).length < ((a, c) :: t).length := by
  unfold polyFilterNe
  dsimp only [List.filter]
  have hb : (a != a) = false := nat_bne_eq_false rfl
  rw [hb]; dsimp only
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma polyEvalMod_eq_of_rel {M : KMod intCRing} (f : Nat → M.Carrier) :
    ∀ (k : Nat) (l₁ l₂ : List (Nat × Int)), l₁.length + l₂.length ≤ k →
      PolyRel l₁ l₂ → polyEvalMod f l₁ = polyEvalMod f l₂
  | 0, l₁, l₂, hlen, _ => by
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | k + 1, [], [], _, _ => rfl
  | k + 1, (a, c) :: t₁, l₂, hlen, hrel => by
    rw [polyEvalMod_split f a ((a, c) :: t₁), polyEvalMod_split f a l₂, hrel a]
    congr 1
    apply polyEvalMod_eq_of_rel f k
    · have h1 := polyFilterNe_length_lt a c t₁
      have h2 := polyFilterNe_length_le a l₂
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) hlen)
    · intro n
      rw [polyEval_filterNe, polyEval_filterNe]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]
  | k + 1, [], (a, c) :: t₂, hlen, hrel => by
    rw [polyEvalMod_split f a [], polyEvalMod_split f a ((a, c) :: t₂), hrel a]
    congr 1
    apply polyEvalMod_eq_of_rel f k
    · have h1 := polyFilterNe_length_lt a c t₂
      have h0 : (polyFilterNe a []).length = 0 := rfl
      rw [h0, Nat.zero_add]
      have hlen' : ((a, c) :: t₂).length ≤ k + 1 := by
        simpa [List.length] using hlen
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hlen')
    · intro n
      rw [polyEval_filterNe, polyEval_filterNe]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]

def polyLift {M : KMod intCRing} (f : Nat → M.Carrier) : LinMap intPolyMod M where
  toFun := Quot.lift (polyEvalMod f)
    (fun l₁ l₂ h => polyEvalMod_eq_of_rel f (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) h)
  map_add x y := by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact polyEvalMod_append f l₁ l₂
  map_smul r x := by
    induction x using Quot.ind with
    | _ l => exact polyEvalMod_smul f r l

lemma polyLift_basis {M : KMod intCRing} (f : Nat → M.Carrier) (n : Nat) :
    (polyLift (M := M) f).toFun (polyBasis n) = f n := by
  change M.add (M.smul intCRing.one (f n)) M.zero = f n
  rw [M.one_smul, kmod_add_zero]

lemma poly_linMap_ext {M : KMod intCRing} {f g : LinMap intPolyMod M}
    (h : ∀ n : Nat, f.toFun (polyBasis n) = g.toFun (polyBasis n)) :
    f = g := by
  apply linMap_ext
  intro x
  induction x using Quot.ind with
  | _ l =>
  induction l with
  | nil =>
    change f.toFun intPolyMod.zero = g.toFun intPolyMod.zero
    rw [linMap_map_zero, linMap_map_zero]
  | cons p t ih =>
    let qt : IntPoly := Quot.mk PolyRel t
    have hsplit : (Quot.mk PolyRel (p :: t) : IntPoly) =
        intPolyMod.add (intPolyMod.smul p.2 (polyBasis p.1)) qt :=
      intPoly_ext fun n => by
        change polyEval (p :: t) n = polyCoeff (intPolyAdd (intPolySmul p.2 (polyBasis p.1)) qt) n
        rw [polyCoeff_add, polyCoeff_smul, polyCoeff_basis]
        change polyEval (p :: t) n = p.2 * (if p.1 == n then 1 else 0) + polyEval t n
        rw [polyEval_cons]
        rcases Decidable.em ((p.1 == n) = true) with hpn | hpn
        · rw [hpn]; simp
        · have hpn' : (p.1 == n) = false := by
            cases h0 : (p.1 == n)
            · rfl
            · exact absurd h0 hpn
          rw [hpn']; simp
    erw [hsplit, f.map_add, g.map_add, f.map_smul, g.map_smul, h p.1, ih]

def intPolyMul : LinMap (tensorMod intPolyMod intPolyMod) intPolyMod :=
  tensorLift
    (fun x y => (polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun y)).toFun x)
    (fun x₁ x₂ y => (polyLift (M := intPolyMod) _).map_add x₁ x₂)
    (fun x y₁ y₂ => by
      have h : polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun (intPolyMod.add y₁ y₂)) =
          { toFun := fun z => intPolyMod.add
              ((polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun y₁)).toFun z)
              ((polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun y₂)).toFun z)
            map_add := fun a b => by
              rw [(polyLift (M := intPolyMod) _).map_add, (polyLift (M := intPolyMod) _).map_add]
              rw [intPolyMod.add_assoc, intPolyMod.add_assoc]
              congr 1
              rw [← intPolyMod.add_assoc, intPolyMod.add_comm ((polyLift (M := intPolyMod) _).toFun b), intPolyMod.add_assoc]
            map_smul := fun r a => by
              rw [(polyLift (M := intPolyMod) _).map_smul, (polyLift (M := intPolyMod) _).map_smul, intPolyMod.smul_add] } :=
        poly_linMap_ext fun m => by
          dsimp only
          erw [polyLift_basis, polyLift_basis, polyLift_basis, (polyLift (M := intPolyMod) _).map_add]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun r x y => (polyLift (M := intPolyMod) _).map_smul r x)
    (fun r x y => by
      have h : polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun (intPolyMod.smul r y)) =
          { toFun := fun z => intPolyMod.smul r
              ((polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun y)).toFun z)
            map_add := fun a b => by rw [(polyLift (M := intPolyMod) _).map_add, intPolyMod.smul_add]
            map_smul := fun s a => by
              rw [(polyLift (M := intPolyMod) _).map_smul, ← intPolyMod.mul_smul, ← intPolyMod.mul_smul]
              rw [intCRing.mul_comm r s] } :=
        poly_linMap_ext fun m => by
          dsimp only
          erw [polyLift_basis, polyLift_basis, (polyLift (M := intPolyMod) _).map_smul]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun y => linMap_map_zero _)
    (fun x => by
      have h : polyLift (M := intPolyMod) (fun m => (polyLift (M := intPolyMod) (fun n => polyBasis (m + n))).toFun intPolyMod.zero) =
          { toFun := fun _ => intPolyMod.zero
            map_add := fun _ _ => (intPolyMod.zero_add _).symm
            map_smul := fun r _ => (kmod_smul_zero intPolyMod r).symm } :=
        poly_linMap_ext fun m => by
          erw [polyLift_basis, linMap_map_zero]
      exact congrArg (fun φ => φ.toFun x) h)

lemma intPolyMul_basis (m n : Nat) :
    intPolyMul.toFun (tmul (polyBasis m) (polyBasis n)) = polyBasis (m + n) := by
  change (polyLift (M := intPolyMod) (fun m' => (polyLift (M := intPolyMod) (fun n' => polyBasis (m' + n'))).toFun (polyBasis n))).toFun (polyBasis m) = _
  rw [polyLift_basis, polyLift_basis]

def intPolyUnit : LinMap (KMod.self intCRing) intPolyMod where
  toFun r := intPolyMod.smul r (polyBasis 0)
  map_add r s := intPolyMod.add_smul r s (polyBasis 0)
  map_smul r s := intPolyMod.mul_smul r s (polyBasis 0)

def intPolyComul : LinMap intPolyMod (tensorMod intPolyMod intPolyMod) :=
  polyLift (M := tensorMod intPolyMod intPolyMod) fun n => tmul (polyBasis n) (polyBasis n)

def intPolyCounit : LinMap intPolyMod (KMod.self intCRing) :=
  polyLift (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))

lemma intPolyCounit_basis (n : Nat) :
    intPolyCounit.toFun (polyBasis n) = intCRing.one :=
  polyLift_basis (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier)) n

lemma poly_tensor_ext {M : KMod intCRing}
    {f g : LinMap (tensorMod intPolyMod intPolyMod) M}
    (h : ∀ m n : Nat, f.toFun (tmul (polyBasis m) (polyBasis n)) =
      g.toFun (tmul (polyBasis m) (polyBasis n))) :
    f = g :=
  tensor_ext fun x y =>
    congrArg (fun φ => φ.toFun x)
      (poly_linMap_ext (f := fixRightLin f y) (g := fixRightLin g y) fun m =>
        congrArg (fun ψ => ψ.toFun y)
          (poly_linMap_ext (f := fixLeftLin f (polyBasis m)) (g := fixLeftLin g (polyBasis m)) fun n => h m n))

lemma poly_tensor_ext3_l {M : KMod intCRing}
    {f g : LinMap (tensorMod (tensorMod intPolyMod intPolyMod) intPolyMod) M}
    (h : ∀ a b c : Nat,
      f.toFun (tmul (tmul (polyBasis a) (polyBasis b)) (polyBasis c)) =
      g.toFun (tmul (tmul (polyBasis a) (polyBasis b)) (polyBasis c))) :
    f = g :=
  tensor_ext fun xy z =>
    congrArg (fun φ => φ.toFun xy)
      (poly_tensor_ext (f := fixRightLin f z) (g := fixRightLin g z) fun a b =>
        congrArg (fun ψ => ψ.toFun z)
          (poly_linMap_ext (f := fixLeftLin f (tmul (polyBasis a) (polyBasis b)))
                           (g := fixLeftLin g (tmul (polyBasis a) (polyBasis b))) fun c => h a b c))

def intPolyBialgebra : Bialgebra intCRing where
  Mod := intPolyMod
  mul := intPolyMul
  unit := intPolyUnit
  comul := intPolyComul
  counit := intPolyCounit
  mul_assoc := poly_tensor_ext3_l fun a b c => by
    change intPolyMul.toFun (tmul (intPolyMul.toFun (tmul (polyBasis a) (polyBasis b))) (polyBasis c)) =
      intPolyMul.toFun (tmul (polyBasis a) (intPolyMul.toFun (tmul (polyBasis b) (polyBasis c))))
    rw [intPolyMul_basis, intPolyMul_basis, intPolyMul_basis, intPolyMul_basis, Nat.add_assoc]
  one_mul := poly_linMap_ext fun n => by
    change intPolyMul.toFun (tmul (intPolyMod.smul intCRing.one (polyBasis 0)) (polyBasis n)) = polyBasis n
    rw [intPolyMod.one_smul, intPolyMul_basis, Nat.zero_add]
  mul_one := poly_linMap_ext fun n => by
    change intPolyMul.toFun (tmul (polyBasis n) (intPolyMod.smul intCRing.one (polyBasis 0))) = polyBasis n
    rw [intPolyMod.one_smul, intPolyMul_basis, Nat.add_zero]
  comul_coassoc := poly_linMap_ext fun n => by
    change (tensorMap (LinMap.id intPolyMod) intPolyComul).toFun (intPolyComul.toFun (polyBasis n)) =
      (tensorAssoc intPolyMod intPolyMod intPolyMod).toFun
        ((tensorMap intPolyComul (LinMap.id intPolyMod)).toFun (intPolyComul.toFun (polyBasis n)))
    unfold intPolyComul
    rw [polyLift_basis]
    change tmul (polyBasis n) ((polyLift (M := tensorMod intPolyMod intPolyMod) _).toFun (polyBasis n)) =
      (tensorAssoc intPolyMod intPolyMod intPolyMod).toFun (tmul ((polyLift (M := tensorMod intPolyMod intPolyMod) _).toFun (polyBasis n)) (polyBasis n))
    rw [polyLift_basis]
    rfl
  counit_left := poly_linMap_ext fun n => by
    change (tensorLid intPolyMod).toFun ((tensorMap intPolyCounit (LinMap.id intPolyMod)).toFun (intPolyComul.toFun (polyBasis n))) = polyBasis n
    unfold intPolyComul
    rw [polyLift_basis]
    change intPolyMod.smul (intPolyCounit.toFun (polyBasis n)) (polyBasis n) = polyBasis n
    rw [intPolyCounit_basis]
    exact intPolyMod.one_smul _
  counit_right := poly_linMap_ext fun n => by
    change (tensorRid intPolyMod).toFun ((tensorMap (LinMap.id intPolyMod) intPolyCounit).toFun (intPolyComul.toFun (polyBasis n))) = polyBasis n
    unfold intPolyComul
    rw [polyLift_basis]
    change intPolyMod.smul (intPolyCounit.toFun (polyBasis n)) (polyBasis n) = polyBasis n
    rw [intPolyCounit_basis]
    exact intPolyMod.one_smul _
  comul_mul := poly_tensor_ext fun m n => by
    change intPolyComul.toFun (intPolyMul.toFun (tmul (polyBasis m) (polyBasis n))) =
      (tensorMap intPolyMul intPolyMul).toFun
        ((tensorInterchange intPolyMod intPolyMod intPolyMod intPolyMod).toFun
          ((tensorMap intPolyComul intPolyComul).toFun (tmul (polyBasis m) (polyBasis n))))
    unfold intPolyComul
    rw [intPolyMul_basis, polyLift_basis]
    change tmul (polyBasis (m + n)) (polyBasis (m + n)) =
      (tensorMap intPolyMul intPolyMul).toFun
        ((tensorInterchange intPolyMod intPolyMod intPolyMod intPolyMod).toFun
          (tmul ((polyLift (M := tensorMod intPolyMod intPolyMod) _).toFun (polyBasis m))
                ((polyLift (M := tensorMod intPolyMod intPolyMod) _).toFun (polyBasis n))))
    rw [polyLift_basis, polyLift_basis]
    change tmul (polyBasis (m + n)) (polyBasis (m + n)) =
      tmul (intPolyMul.toFun (tmul (polyBasis m) (polyBasis n)))
           (intPolyMul.toFun (tmul (polyBasis m) (polyBasis n)))
    rw [intPolyMul_basis]
  comul_unit := linMap_ext fun r => by
    change intPolyComul.toFun (intPolyMod.smul r (polyBasis 0)) =
      tmul (intPolyMod.smul intCRing.one (polyBasis 0)) (intPolyMod.smul r (polyBasis 0))
    erw [intPolyComul.map_smul, intPolyMod.one_smul]
    unfold intPolyComul
    erw [polyLift_basis, tensor_tmul_smul_right]
  counit_mul := poly_tensor_ext fun m n => by
    change intPolyCounit.toFun (intPolyMul.toFun (tmul (polyBasis m) (polyBasis n))) =
      intCRing.mul (intPolyCounit.toFun (polyBasis m)) (intPolyCounit.toFun (polyBasis n))
    rw [intPolyMul_basis, intPolyCounit_basis, intPolyCounit_basis, intPolyCounit_basis]
    rfl
  counit_unit := linMap_ext fun r => by
    change intPolyCounit.toFun (intPolyMod.smul r (polyBasis 0)) = r
    erw [intPolyCounit.map_smul]
    unfold intPolyCounit
    erw [polyLift_basis]
    exact Int.mul_one r

def polyShiftCoact : LinMap (KMod.self intCRing) (tensorMod intPolyMod (KMod.self intCRing)) where
  toFun r := tmul (M := intPolyMod) (N := KMod.self intCRing) (polyBasis 1) r
  map_add r s := tensor_tmul_add_right (M := intPolyMod) (N := KMod.self intCRing) (polyBasis 1) r s
  map_smul r s := tensor_tmul_smul_right (M := intPolyMod) (N := KMod.self intCRing) r (polyBasis 1) s

def polyShiftYD : YDLeftRight intPolyBialgebra where
  mod := RightMod.unit intPolyBialgebra
  coact := polyShiftCoact
  coact_coassoc := linMap_ext fun r => by
    change tmul (intPolyComul.toFun (polyBasis 1)) r = tmul (tmul (polyBasis 1) (polyBasis 1)) r
    unfold intPolyComul
    rw [polyLift_basis]
  coact_counit := linMap_ext fun r => by
    change intCRing.mul (intPolyCounit.toFun (polyBasis 1)) r = r
    rw [intPolyCounit_basis]
    exact intCRing.one_mul r
  yd_compat := tensor_ext fun r x =>
    congrArg (fun φ => φ.toFun x)
      (poly_linMap_ext
        (f := fixLeftLin (ydLeftRightLHS (RightMod.unit intPolyBialgebra) polyShiftCoact) r)
        (g := fixLeftLin (ydLeftRightRHS (RightMod.unit intPolyBialgebra) polyShiftCoact) r)
        fun n => by
          unfold ydLeftRightLHS ydLeftRightRHS
          dsimp only [RightMod.unit, trivRightAct, polyShiftCoact, intPolyBialgebra]
          change (tensorMap intPolyMul (LinMap.id (KMod.self intCRing))).toFun
            ((tensorAssocInv intPolyMod intPolyMod (KMod.self intCRing)).toFun
              ((tensorSwap (tensorMod intPolyMod (KMod.self intCRing)) intPolyMod).toFun
                ((tensorMap (LinMap.comp polyShiftCoact (LinMap.comp (tensorRid (KMod.self intCRing)) (tensorMap (LinMap.id (KMod.self intCRing)) intPolyCounit))) (LinMap.id intPolyMod)).toFun
                  ((tensorAssocInv (KMod.self intCRing) intPolyMod intPolyMod).toFun
                    (tmul r (intPolyComul.toFun (polyBasis n))))))) =
            (tensorMap intPolyMul (LinMap.comp (tensorRid (KMod.self intCRing)) (tensorMap (LinMap.id (KMod.self intCRing)) intPolyCounit))).toFun
              ((tensorInterchange intPolyMod (KMod.self intCRing) intPolyMod intPolyMod).toFun
                (tmul (tmul (polyBasis 1) r) (intPolyComul.toFun (polyBasis n))))
          unfold intPolyComul intPolyCounit
          rw [polyLift_basis]
          change tmul (M := intPolyMod) (N := KMod.self intCRing) (intPolyMul.toFun (tmul (polyBasis n) (polyBasis 1))) ((KMod.self intCRing).smul ((polyLift (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))).toFun (polyBasis n)) r) =
            tmul (M := intPolyMod) (N := KMod.self intCRing) (intPolyMul.toFun (tmul (polyBasis 1) (polyBasis n))) ((KMod.self intCRing).smul ((polyLift (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))).toFun (polyBasis n)) r)
          rw [intPolyMul_basis, intPolyMul_basis, Nat.add_comm n 1])

lemma part6_negative_witness_bialgebra :
    ∃ (B : Bialgebra intCRing) (V : YDLeftRight B),
      B.Mod.Carrier = IntPoly ∧
      ¬ ∃ inv : LinMap (tensorMod B.Mod V.mod.Mod) (tensorMod V.mod.Mod B.Mod),
          LinMap.comp (halfBraidOfYDLeftRight V (RightMod.regular B)) inv =
            LinMap.id (tensorMod B.Mod V.mod.Mod) := by
  refine ⟨intPolyBialgebra, polyShiftYD, rfl, ?_⟩
  rintro ⟨inv, hinv⟩
  let constEval : LinMap (tensorMod intPolyMod (KMod.self intCRing)) (KMod.self intCRing) :=
    tensorLift
      (fun p (r : Int) => polyCoeff p 0 * r)
      (fun p₁ p₂ (r : Int) => by erw [polyCoeff_add]; exact Int.add_mul _ _ r)
      (fun p (r₁ r₂ : Int) => Int.mul_add _ r₁ r₂)
      (fun (s : Int) p (r : Int) => by erw [polyCoeff_smul]; exact Int.mul_assoc s _ r)
      (fun (s : Int) p (r : Int) => by
        change polyCoeff p 0 * (s * r) = s * (polyCoeff p 0 * r)
        rw [← Int.mul_assoc, Int.mul_comm _ s, Int.mul_assoc])
      (fun (r : Int) => by erw [polyCoeff_zero]; exact Int.zero_mul r)
      (fun p => Int.mul_zero _)
  let zeroMap : LinMap (tensorMod (KMod.self intCRing) intPolyMod) (KMod.self intCRing) :=
    { toFun := fun _ => (0 : Int)
      map_add := fun _ _ => rfl
      map_smul := fun (r : Int) _ => (Int.mul_zero r).symm }
  have hzero : LinMap.comp constEval (halfBraidOfYDLeftRight polyShiftYD (RightMod.regular intPolyBialgebra)) = zeroMap :=
    tensor_ext fun r x =>
      congrArg (fun φ => φ.toFun x)
        (poly_linMap_ext
          (f := fixLeftLin (LinMap.comp constEval (halfBraidOfYDLeftRight polyShiftYD (RightMod.regular intPolyBialgebra))) r)
          (g := fixLeftLin zeroMap r)
          fun n => by
            unfold halfBraidOfYDLeftRight
            dsimp only [polyShiftYD, RightMod.regular, RightMod.unit, polyShiftCoact, intPolyBialgebra]
            change Int.mul (polyCoeff (intPolyMul.toFun (tmul (polyBasis n) (polyBasis 1))) 0) r = (0 : Int)
            rw [intPolyMul_basis, polyCoeff_basis]
            have hne : (n + 1 == 0) = false := nat_beq_eq_false (Nat.succ_ne_zero n)
            simp [hne]
            exact Int.zero_mul r)
  have hpt := congrArg (fun φ => (LinMap.comp constEval φ).toFun (tmul (polyBasis 0) (1 : Int))) hinv
  erw [← linMap_comp_assoc, hzero] at hpt
  change (0 : Int) = polyCoeff (polyBasis 0) 0 * (1 : Int) at hpt
  rw [polyCoeff_basis] at hpt
  exact absurd hpt (by decide)

end OMA.S_mo_498672.Proof

theorem OMA.solution : type_of% @OMA.S_mo_498672.main :=
  ⟨OMA.S_mo_498672.Proof.part1_ZModRight_equiv,
   OMA.S_mo_498672.Proof.part2_ZComodLeft_equiv,
   OMA.S_mo_498672.Proof.part3_bijectiveAntipode_equiv,
   OMA.S_mo_498672.Proof.part4_positive_witness,
   OMA.S_mo_498672.Proof.part5_negative_witness_yd,
   OMA.S_mo_498672.Proof.part6_negative_witness_bialgebra⟩
