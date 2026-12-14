import Mathlib.Logic.Basic

namespace OMA.S_mo_330836

-- ============================================================================
-- 1. Fields, Vector Spaces, and Linear Maps
-- ============================================================================

structure FieldStruct where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

structure VecSpace (K : FieldStruct) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul K.one x = x

structure LinearMap (K : FieldStruct) (V W : VecSpace K) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)

def idLM (K : FieldStruct) (V : VecSpace K) : LinearMap K V V where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def compLM {K : FieldStruct} {U V W : VecSpace K}
    (g : LinearMap K V W) (f : LinearMap K U V) : LinearMap K U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul]

def linearMapVecSpace (K : FieldStruct) (V W : VecSpace K) : VecSpace K :=
  have add_zero : ∀ x : W.Carrier, W.add x W.zero = x := fun x => by
    rw [W.add_comm, W.zero_add]
  have add_rcancel : ∀ {x y z : W.Carrier}, W.add x z = W.add y z → x = y := fun {x y z} h => by
    have h1 := congrArg (fun t => W.add t (W.neg z)) h
    rw [W.add_assoc, W.add_neg_cancel, add_zero, W.add_assoc, W.add_neg_cancel, add_zero] at h1
    exact h1
  have neg_add : ∀ x y : W.Carrier, W.neg (W.add x y) = W.add (W.neg x) (W.neg y) := fun x y => by
    apply add_rcancel (z := W.add x y)
    rw [W.add_comm (W.neg (W.add x y)), W.add_neg_cancel]
    rw [W.add_assoc (W.neg x) (W.neg y), ← W.add_assoc (W.neg y) x y,
        W.add_comm (W.neg y) x, W.add_assoc x (W.neg y) y, W.add_comm (W.neg y) y,
        W.add_neg_cancel, add_zero, W.add_comm (W.neg x) x, W.add_neg_cancel]
  have smul_zero : ∀ c : K.Carrier, W.smul c W.zero = W.zero := fun c => by
    apply add_rcancel (z := W.smul c W.zero)
    rw [← W.smul_add, W.zero_add, W.zero_add]
  have neg_smul : ∀ (c : K.Carrier) (x : W.Carrier), W.neg (W.smul c x) = W.smul c (W.neg x) :=
    fun c x => by
      apply add_rcancel (z := W.smul c x)
      rw [W.add_comm (W.neg _), W.add_neg_cancel, ← W.smul_add, W.add_comm (W.neg x),
          W.add_neg_cancel, smul_zero]
  have lm_ext : ∀ {f g : LinearMap K V W}, (∀ x, f.toFun x = g.toFun x) → f = g := by
    intro f g h; cases f; cases g; simp only [LinearMap.mk.injEq]; exact funext h
  {
    Carrier := LinearMap K V W
    zero := {
      toFun := fun _ => W.zero
      map_add := fun _ _ => (W.zero_add W.zero).symm
      map_smul := fun c _ => (smul_zero c).symm
    }
    add := fun f g => {
      toFun := fun x => W.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add, W.add_assoc, ← W.add_assoc (f.toFun y),
            W.add_comm (f.toFun y) (g.toFun x), W.add_assoc (g.toFun x), W.add_assoc]
      map_smul := fun c x => by rw [f.map_smul, g.map_smul, W.smul_add]
    }
    neg := fun f => {
      toFun := fun x => W.neg (f.toFun x)
      map_add := fun x y => by rw [f.map_add, neg_add]
      map_smul := fun c x => by rw [f.map_smul, neg_smul]
    }
    smul := fun c f => {
      toFun := fun x => W.smul c (f.toFun x)
      map_add := fun x y => by rw [f.map_add, W.smul_add]
      map_smul := fun d x => by
        rw [f.map_smul, ← W.mul_smul, K.mul_comm c d, W.mul_smul]
    }
    add_assoc := fun f g h => lm_ext (fun x => W.add_assoc (f.toFun x) (g.toFun x) (h.toFun x))
    add_comm := fun f g => lm_ext (fun x => W.add_comm (f.toFun x) (g.toFun x))
    zero_add := fun f => lm_ext (fun x => W.zero_add (f.toFun x))
    add_neg_cancel := fun f => lm_ext (fun x => W.add_neg_cancel (f.toFun x))
    smul_add := fun c f g => lm_ext (fun x => W.smul_add c (f.toFun x) (g.toFun x))
    add_smul := fun c d f => lm_ext (fun x => W.add_smul c d (f.toFun x))
    mul_smul := fun c d f => lm_ext (fun x => W.mul_smul c d (f.toFun x))
    one_smul := fun f => lm_ext (fun x => W.one_smul (f.toFun x))
  }

def kVec (K : FieldStruct) : VecSpace K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_neg_cancel := K.add_neg_cancel
  smul_add := K.left_distrib
  add_smul := fun c d x => by
    rw [K.mul_comm (K.add c d) x, K.left_distrib, K.mul_comm x c, K.mul_comm x d]
  mul_smul := K.mul_assoc
  one_smul := K.one_mul

def zeroVecSpace (K : FieldStruct) : VecSpace K where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg_cancel := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

-- ============================================================================
-- 2. Ungraded Tensor Product and Classical Hopf Algebras
-- ============================================================================

inductive PreTensor (K : FieldStruct) (V W : VecSpace K) : Type where
  | zero : PreTensor K V W
  | pure : V.Carrier → W.Carrier → PreTensor K V W
  | add : PreTensor K V W → PreTensor K V W → PreTensor K V W
  | neg : PreTensor K V W → PreTensor K V W
  | smul : K.Carrier → PreTensor K V W → PreTensor K V W

inductive TensorRel (K : FieldStruct) (V W : VecSpace K) :
    PreTensor K V W → PreTensor K V W → Prop where
  | add_assoc (x y z) : TensorRel K V W (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : TensorRel K V W (.add x y) (.add y x)
  | zero_add (x) : TensorRel K V W (.add .zero x) x
  | add_neg_cancel (x) : TensorRel K V W (.add x (.neg x)) .zero
  | smul_add (c x y) : TensorRel K V W (.smul c (.add x y)) (.add (.smul c x) (.smul c y))
  | add_smul (c d x) : TensorRel K V W (.smul (K.add c d) x) (.add (.smul c x) (.smul d x))
  | mul_smul (c d x) : TensorRel K V W (.smul (K.mul c d) x) (.smul c (.smul d x))
  | one_smul (x) : TensorRel K V W (.smul K.one x) x
  | pure_add_left (v1 v2 w) :
      TensorRel K V W (.pure (V.add v1 v2) w) (.add (.pure v1 w) (.pure v2 w))
  | pure_add_right (v w1 w2) :
      TensorRel K V W (.pure v (W.add w1 w2)) (.add (.pure v w1) (.pure v w2))
  | pure_smul_left (c v w) :
      TensorRel K V W (.pure (V.smul c v) w) (.smul c (.pure v w))
  | pure_smul_right (c v w) :
      TensorRel K V W (.pure v (W.smul c w)) (.smul c (.pure v w))
  | add_congr {x1 x2 y1 y2} :
      TensorRel K V W x1 x2 → TensorRel K V W y1 y2 →
      TensorRel K V W (.add x1 y1) (.add x2 y2)
  | neg_congr {x1 x2} : TensorRel K V W x1 x2 → TensorRel K V W (.neg x1) (.neg x2)
  | smul_congr (c) {x1 x2} :
      TensorRel K V W x1 x2 → TensorRel K V W (.smul c x1) (.smul c x2)
  | refl (x) : TensorRel K V W x x

abbrev TensorProd (K : FieldStruct) (V W : VecSpace K) : Type :=
  Quot (TensorRel K V W)

abbrev tensorVecSpace (K : FieldStruct) (V W : VecSpace K) : VecSpace K where
  Carrier := TensorProd K V W
  zero := Quot.mk _ .zero
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
      (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl x) h)))
    (fun _ _ h => funext (fun q => by induction q using Quot.ind with | _ b => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl b))))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
  smul := fun c => Quot.lift (fun x => Quot.mk _ (.smul c x))
    (fun _ _ h => Quot.sound (TensorRel.smul_congr c h))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (TensorRel.add_assoc a b c)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (TensorRel.add_comm a b)
  zero_add := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (TensorRel.zero_add a)
  add_neg_cancel := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (TensorRel.add_neg_cancel a)
  smul_add := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (TensorRel.smul_add c a b)
  add_smul := fun c d x => by induction x using Quot.ind with | _ a => exact Quot.sound (TensorRel.add_smul c d a)
  mul_smul := fun c d x => by induction x using Quot.ind with | _ a => exact Quot.sound (TensorRel.mul_smul c d a)
  one_smul := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (TensorRel.one_smul a)

abbrev tPure {K : FieldStruct} {V W : VecSpace K}
    (v : V.Carrier) (w : W.Carrier) : (tensorVecSpace K V W).Carrier :=
  Quot.mk _ (.pure v w)

def tensorLiftPre {K : FieldStruct} {V W U : VecSpace K}
    (f : V.Carrier → W.Carrier → U.Carrier) : PreTensor K V W → U.Carrier
  | .zero => U.zero
  | .pure v w => f v w
  | .add x y => U.add (tensorLiftPre f x) (tensorLiftPre f y)
  | .neg x => U.neg (tensorLiftPre f x)
  | .smul c x => U.smul c (tensorLiftPre f x)

def tensorLift {K : FieldStruct} {V W U : VecSpace K}
    (f : V.Carrier → W.Carrier → U.Carrier)
    (h_add_l : ∀ v1 v2 w, f (V.add v1 v2) w = U.add (f v1 w) (f v2 w))
    (h_add_r : ∀ v w1 w2, f v (W.add w1 w2) = U.add (f v w1) (f v w2))
    (h_smul_l : ∀ c v w, f (V.smul c v) w = U.smul c (f v w))
    (h_smul_r : ∀ c v w, f v (W.smul c w) = U.smul c (f v w)) :
    LinearMap K (tensorVecSpace K V W) U where
  toFun := Quot.lift (tensorLiftPre f) (by
    intro x y h
    induction h with
    | add_assoc a b c => exact U.add_assoc _ _ _
    | add_comm a b => exact U.add_comm _ _
    | zero_add a => exact U.zero_add _
    | add_neg_cancel a => exact U.add_neg_cancel _
    | smul_add c a b => exact U.smul_add c _ _
    | add_smul c d a => exact U.add_smul c d _
    | mul_smul c d a => exact U.mul_smul c d _
    | one_smul a => exact U.one_smul _
    | pure_add_left v1 v2 w => exact h_add_l v1 v2 w
    | pure_add_right v w1 w2 => exact h_add_r v w1 w2
    | pure_smul_left c v w => exact h_smul_l c v w
    | pure_smul_right c v w => exact h_smul_r c v w
    | add_congr _ _ ih1 ih2 => exact congrArg₂ U.add ih1 ih2
    | neg_congr _ ih => exact congrArg U.neg ih
    | smul_congr c _ ih => exact congrArg (U.smul c) ih
    | refl _ => rfl)
  map_add := fun x y => by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
  map_smul := fun _ x => by induction x using Quot.ind with | _ _ => rfl

def tensorUncurry {K : FieldStruct} {V W U : VecSpace K}
    (f : LinearMap K V (linearMapVecSpace K W U)) :
    LinearMap K (tensorVecSpace K V W) U :=
  tensorLift (fun v w => (f.toFun v).toFun w)
    (fun v1 v2 w => congrArg (fun g => g.toFun w) (f.map_add v1 v2))
    (fun v w1 w2 => (f.toFun v).map_add w1 w2)
    (fun c v w => congrArg (fun g => g.toFun w) (f.map_smul c v))
    (fun c v w => (f.toFun v).map_smul c w)

def tPureLM (K : FieldStruct) (V W : VecSpace K) :
    LinearMap K V (linearMapVecSpace K W (tensorVecSpace K V W)) where
  toFun := fun v => {
    toFun := fun w => tPure v w
    map_add := fun w1 w2 => Quot.sound (.pure_add_right v w1 w2)
    map_smul := fun c w => Quot.sound (.pure_smul_right c v w)
  }
  map_add := fun v1 v2 => by
    simp only [linearMapVecSpace, LinearMap.mk.injEq]
    exact funext (fun w => Quot.sound (.pure_add_left v1 v2 w))
  map_smul := fun c v => by
    simp only [linearMapVecSpace, LinearMap.mk.injEq]
    exact funext (fun w => Quot.sound (.pure_smul_left c v w))

def tMap {K : FieldStruct} {V1 V2 W1 W2 : VecSpace K}
    (f : LinearMap K V1 V2) (g : LinearMap K W1 W2) :
    LinearMap K (tensorVecSpace K V1 W1) (tensorVecSpace K V2 W2) :=
  tensorLift (fun v w => tPure (f.toFun v) (g.toFun w))
    (fun v1 v2 w => by rw [f.map_add]; exact Quot.sound (.pure_add_left _ _ _))
    (fun v w1 w2 => by rw [g.map_add]; exact Quot.sound (.pure_add_right _ _ _))
    (fun c v w => by rw [f.map_smul]; exact Quot.sound (.pure_smul_left _ _ _))
    (fun c v w => by rw [g.map_smul]; exact Quot.sound (.pure_smul_right _ _ _))

def tAssoc {K : FieldStruct} (U V W : VecSpace K) :
    LinearMap K (tensorVecSpace K (tensorVecSpace K U V) W)
      (tensorVecSpace K U (tensorVecSpace K V W)) :=
  tensorUncurry (tensorLift
    (fun u v => compLM ((tPureLM K U (tensorVecSpace K V W)).toFun u)
      ((tPureLM K V W).toFun v))
    (fun u1 u2 v => by
      simp only [linearMapVecSpace, compLM, tPureLM, LinearMap.mk.injEq]
      exact funext (fun w => Quot.sound (.pure_add_left u1 u2 (tPure v w))))
    (fun u v1 v2 => by
      simp only [linearMapVecSpace, compLM, tPureLM, LinearMap.mk.injEq]
      exact funext (fun w => Eq.trans
        (congrArg (tPure u) (Quot.sound (.pure_add_left v1 v2 w)))
        (Quot.sound (.pure_add_right u (tPure v1 w) (tPure v2 w)))))
    (fun c u v => by
      simp only [linearMapVecSpace, compLM, tPureLM, LinearMap.mk.injEq]
      exact funext (fun w => Quot.sound (.pure_smul_left c u (tPure v w))))
    (fun c u v => by
      simp only [linearMapVecSpace, compLM, tPureLM, LinearMap.mk.injEq]
      exact funext (fun w => Eq.trans
        (congrArg (tPure u) (Quot.sound (.pure_smul_left c v w)))
        (Quot.sound (.pure_smul_right c u (tPure v w))))))
def tMiddleSwap {K : FieldStruct} (A B C D : VecSpace K) :
    LinearMap K
      (tensorVecSpace K (tensorVecSpace K A B) (tensorVecSpace K C D))
      (tensorVecSpace K (tensorVecSpace K A C) (tensorVecSpace K B D)) :=
  let T := tensorVecSpace K (tensorVecSpace K A C) (tensorVecSpace K B D)
  have lm_ext : ∀ {U V : VecSpace K} {f g : LinearMap K U V}, (∀ x, f.toFun x = g.toFun x) → f = g :=
    fun {U V f g} h => by cases f; cases g; simp only [LinearMap.mk.injEq]; exact funext h
  have hz : ∀ t : T.Carrier, T.add t T.zero = t := fun t => by rw [T.add_comm, T.zero_add]
  have hrc : ∀ {p q z : T.Carrier}, T.add p z = T.add q z → p = q := fun {p q z} h => by
    have h1 := congrArg (fun t => T.add t (T.neg z)) h
    rw [T.add_assoc, T.add_neg_cancel, hz, T.add_assoc, T.add_neg_cancel, hz] at h1
    exact h1
  have hneg : ∀ u v : T.Carrier, T.neg (T.add u v) = T.add (T.neg u) (T.neg v) := fun u v => by
    apply hrc (z := T.add u v)
    rw [T.add_comm (T.neg _), T.add_neg_cancel, T.add_assoc (T.neg u) (T.neg v),
        ← T.add_assoc (T.neg v) u v, T.add_comm (T.neg v) u, T.add_assoc u (T.neg v) v,
        T.add_comm (T.neg v) v, T.add_neg_cancel, hz, T.add_comm (T.neg u) u, T.add_neg_cancel]
  have hsz : ∀ r : K.Carrier, T.smul r T.zero = T.zero := fun r => by
    apply hrc (z := T.smul r T.zero); rw [← T.smul_add, T.zero_add, T.zero_add]
  have hadd4 : ∀ a b c d : T.Carrier, T.add (T.add a b) (T.add c d) = T.add (T.add a c) (T.add b d) :=
    fun a b c d => by rw [T.add_assoc, ← T.add_assoc b c d, T.add_comm b c, T.add_assoc c b d, ← T.add_assoc]
  have hns : ∀ (r : K.Carrier) (u : T.Carrier), T.neg (T.smul r u) = T.smul r (T.neg u) :=
    fun r u => by
      apply hrc (z := T.smul r u)
      rw [T.add_comm (T.neg _), T.add_neg_cancel, ← T.smul_add, T.add_comm (T.neg u),
          T.add_neg_cancel, hsz]
  let mk4 : LinearMap K A (linearMapVecSpace K B
      (linearMapVecSpace K C (linearMapVecSpace K D T))) := {
    toFun := fun a => {
      toFun := fun b => {
        toFun := fun c => {
          toFun := fun d => tPure (tPure a c) (tPure b d)
          map_add := fun d1 d2 => Eq.trans
            (congrArg (tPure (tPure a c)) (Quot.sound (.pure_add_right b d1 d2)))
            (Quot.sound (.pure_add_right (tPure a c) (tPure b d1) (tPure b d2)))
          map_smul := fun r d => Eq.trans
            (congrArg (tPure (tPure a c)) (Quot.sound (.pure_smul_right r b d)))
            (Quot.sound (.pure_smul_right r (tPure a c) (tPure b d)))
        }
        map_add := fun c1 c2 => lm_ext (fun d => Eq.trans
          (congrArg (fun x => tPure x (tPure b d)) (Quot.sound (.pure_add_right a c1 c2)))
          (Quot.sound (.pure_add_left (tPure a c1) (tPure a c2) (tPure b d))))
        map_smul := fun r c => lm_ext (fun d => Eq.trans
          (congrArg (fun x => tPure x (tPure b d)) (Quot.sound (.pure_smul_right r a c)))
          (Quot.sound (.pure_smul_left r (tPure a c) (tPure b d))))
      }
      map_add := fun b1 b2 => lm_ext (fun c => lm_ext (fun d => Eq.trans
        (congrArg (tPure (tPure a c)) (Quot.sound (.pure_add_left b1 b2 d)))
        (Quot.sound (.pure_add_right (tPure a c) (tPure b1 d) (tPure b2 d)))))
      map_smul := fun r b => lm_ext (fun c => lm_ext (fun d => Eq.trans
        (congrArg (tPure (tPure a c)) (Quot.sound (.pure_smul_left r b d)))
        (Quot.sound (.pure_smul_right r (tPure a c) (tPure b d)))))
    }
    map_add := fun a1 a2 => lm_ext (fun b => lm_ext (fun c => lm_ext (fun d => Eq.trans
      (congrArg (fun x => tPure x (tPure b d)) (Quot.sound (.pure_add_left a1 a2 c)))
      (Quot.sound (.pure_add_left (tPure a1 c) (tPure a2 c) (tPure b d))))))
    map_smul := fun r a => lm_ext (fun b => lm_ext (fun c => lm_ext (fun d => Eq.trans
      (congrArg (fun x => tPure x (tPure b d)) (Quot.sound (.pure_smul_left r a c)))
      (Quot.sound (.pure_smul_left r (tPure a c) (tPure b d))))))
  }
  let uncurryCD : LinearMap K (linearMapVecSpace K C (linearMapVecSpace K D T))
      (linearMapVecSpace K (tensorVecSpace K C D) T) := {
    toFun := tensorUncurry
    map_add := fun f g => lm_ext (U := tensorVecSpace K C D) (V := T) (fun cd => by
      induction cd using Quot.ind with | _ p =>
      dsimp only [tensorUncurry, tensorLift, linearMapVecSpace]
      induction p with
      | zero => exact (T.zero_add _).symm
      | pure c d => rfl
      | add x y ihx ihy => dsimp only [tensorLiftPre]; rw [ihx, ihy, hadd4]
      | neg x ihx => dsimp only [tensorLiftPre]; rw [ihx, hneg]
      | smul r x ihx => dsimp only [tensorLiftPre]; rw [ihx, T.smul_add])
    map_smul := fun r f => lm_ext (U := tensorVecSpace K C D) (V := T) (fun cd => by
      induction cd using Quot.ind with | _ p =>
      dsimp only [tensorUncurry, tensorLift, linearMapVecSpace]
      induction p with
      | zero => exact (hsz r).symm
      | pure c d => rfl
      | add x y ihx ihy => dsimp only [tensorLiftPre]; rw [ihx, ihy, T.smul_add]
      | neg x ihx => dsimp only [tensorLiftPre]; rw [ihx, hns]
      | smul s x ihx => dsimp only [tensorLiftPre]; rw [ihx, ← T.mul_smul, K.mul_comm s r, T.mul_smul])
  }
  let postCD : LinearMap K (linearMapVecSpace K B (linearMapVecSpace K C (linearMapVecSpace K D T)))
      (linearMapVecSpace K B (linearMapVecSpace K (tensorVecSpace K C D) T)) := {
    toFun := fun h => compLM uncurryCD h
    map_add := fun h1 h2 => lm_ext (fun b => uncurryCD.map_add (h1.toFun b) (h2.toFun b))
    map_smul := fun r h => lm_ext (fun b => uncurryCD.map_smul r (h.toFun b))
  }
  tensorUncurry (tensorUncurry (compLM postCD mk4))
def tLUnit (K : FieldStruct) (V : VecSpace K) :
    LinearMap K (tensorVecSpace K (kVec K) V) V :=
  tensorLift (fun c v => V.smul c v)
    (fun c1 c2 v => V.add_smul c1 c2 v)
    (fun c v1 v2 => V.smul_add c v1 v2)
    (fun r c v => V.mul_smul r c v)
    (fun r c v => Eq.trans (V.mul_smul c r v).symm (Eq.trans (congrArg (fun s => V.smul s v) (K.mul_comm c r)) (V.mul_smul r c v)))

def tRUnit (K : FieldStruct) (V : VecSpace K) :
    LinearMap K (tensorVecSpace K V (kVec K)) V :=
  tensorLift (fun v c => V.smul c v)
    (fun v1 v2 c => V.smul_add c v1 v2)
    (fun v c1 c2 => V.add_smul c1 c2 v)
    (fun r v c => Eq.trans (V.mul_smul c r v).symm (Eq.trans (congrArg (fun s => V.smul s v) (K.mul_comm c r)) (V.mul_smul r c v)))
    (fun r v c => V.mul_smul r c v)

structure ClassicalHopfAlgebra (K : FieldStruct) (V : VecSpace K) where
  m : LinearMap K (tensorVecSpace K V V) V
  u : LinearMap K (kVec K) V
  Δ : LinearMap K V (tensorVecSpace K V V)
  ε : LinearMap K V (kVec K)
  S : LinearMap K V V
  mul_assoc : compLM m (tMap m (idLM K V)) = compLM m (compLM (tMap (idLM K V) m) (tAssoc V V V))
  one_mul : compLM m (tMap u (idLM K V)) = tLUnit K V
  mul_one : compLM m (tMap (idLM K V) u) = tRUnit K V
  coassoc : compLM (tAssoc V V V) (compLM (tMap Δ (idLM K V)) Δ) = compLM (tMap (idLM K V) Δ) Δ
  counit_left : compLM (tLUnit K V) (compLM (tMap ε (idLM K V)) Δ) = idLM K V
  counit_right : compLM (tRUnit K V) (compLM (tMap (idLM K V) ε) Δ) = idLM K V
  bialgebra_mul :
    compLM Δ m = compLM (tMap m m) (compLM (tMiddleSwap V V V V) (tMap Δ Δ))
  bialgebra_one :
    Δ.toFun (u.toFun K.one) = tPure (u.toFun K.one) (u.toFun K.one)
  counit_mul :
    ∀ x y, ε.toFun (m.toFun (tPure x y)) = K.mul (ε.toFun x) (ε.toFun y)
  counit_one : ε.toFun (u.toFun K.one) = K.one
  antipode_left : compLM m (compLM (tMap S (idLM K V)) Δ) = compLM u ε
  antipode_right : compLM m (compLM (tMap (idLM K V) S) Δ) = compLM u ε

-- ============================================================================
-- 3. Graded Vector Spaces, Graded Tensor Product with Koszul Sign, and Graded Hopf Algebras
-- ============================================================================

abbrev GrVecSpace (K : FieldStruct) : Type 1 := Int → VecSpace K

def koszulSign (K : FieldStruct) (i j : Int) : K.Carrier :=
  if (i * j) % 2 = 0 then K.one else K.neg K.one

def kGrVec (K : FieldStruct) : GrVecSpace K
  | Int.ofNat 0 => kVec K
  | _ => zeroVecSpace K

inductive PreGrTensor (K : FieldStruct) (A B : GrVecSpace K) (n : Int) : Type where
  | zero : PreGrTensor K A B n
  | pure : (i j : Int) → i + j = n → (A i).Carrier → (B j).Carrier → PreGrTensor K A B n
  | add : PreGrTensor K A B n → PreGrTensor K A B n → PreGrTensor K A B n
  | neg : PreGrTensor K A B n → PreGrTensor K A B n
  | smul : K.Carrier → PreGrTensor K A B n → PreGrTensor K A B n

inductive GrTensorRel (K : FieldStruct) (A B : GrVecSpace K) (n : Int) :
    PreGrTensor K A B n → PreGrTensor K A B n → Prop where
  | add_assoc (x y z) : GrTensorRel K A B n (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : GrTensorRel K A B n (.add x y) (.add y x)
  | zero_add (x) : GrTensorRel K A B n (.add .zero x) x
  | add_neg_cancel (x) : GrTensorRel K A B n (.add x (.neg x)) .zero
  | smul_add (c x y) : GrTensorRel K A B n (.smul c (.add x y)) (.add (.smul c x) (.smul c y))
  | add_smul (c d x) : GrTensorRel K A B n (.smul (K.add c d) x) (.add (.smul c x) (.smul d x))
  | mul_smul (c d x) : GrTensorRel K A B n (.smul (K.mul c d) x) (.smul c (.smul d x))
  | one_smul (x) : GrTensorRel K A B n (.smul K.one x) x
  | pure_add_left (i j h a1 a2 b) :
      GrTensorRel K A B n (.pure i j h ((A i).add a1 a2) b)
        (.add (.pure i j h a1 b) (.pure i j h a2 b))
  | pure_add_right (i j h a b1 b2) :
      GrTensorRel K A B n (.pure i j h a ((B j).add b1 b2))
        (.add (.pure i j h a b1) (.pure i j h a b2))
  | pure_smul_left (i j h c a b) :
      GrTensorRel K A B n (.pure i j h ((A i).smul c a) b) (.smul c (.pure i j h a b))
  | pure_smul_right (i j h c a b) :
      GrTensorRel K A B n (.pure i j h a ((B j).smul c b)) (.smul c (.pure i j h a b))
  | add_congr {x1 x2 y1 y2} :
      GrTensorRel K A B n x1 x2 → GrTensorRel K A B n y1 y2 →
      GrTensorRel K A B n (.add x1 y1) (.add x2 y2)
  | neg_congr {x1 x2} : GrTensorRel K A B n x1 x2 → GrTensorRel K A B n (.neg x1) (.neg x2)
  | smul_congr (c) {x1 x2} :
      GrTensorRel K A B n x1 x2 → GrTensorRel K A B n (.smul c x1) (.smul c x2)
  | refl (x) : GrTensorRel K A B n x x

abbrev GrTensor (K : FieldStruct) (A B : GrVecSpace K) (n : Int) : Type :=
  Quot (GrTensorRel K A B n)

abbrev grTensorVecSpace (K : FieldStruct) (A B : GrVecSpace K) (n : Int) : VecSpace K where
  Carrier := GrTensor K A B n
  zero := Quot.mk _ .zero
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
      (fun _ _ h => Quot.sound (GrTensorRel.add_congr (GrTensorRel.refl x) h)))
    (fun _ _ h => funext (fun q => by induction q using Quot.ind with | _ b => exact Quot.sound (GrTensorRel.add_congr h (GrTensorRel.refl b))))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun _ _ h => Quot.sound (GrTensorRel.neg_congr h))
  smul := fun c => Quot.lift (fun x => Quot.mk _ (.smul c x))
    (fun _ _ h => Quot.sound (GrTensorRel.smul_congr c h))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (GrTensorRel.add_assoc a b c)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (GrTensorRel.add_comm a b)
  zero_add := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (GrTensorRel.zero_add a)
  add_neg_cancel := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (GrTensorRel.add_neg_cancel a)
  smul_add := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (GrTensorRel.smul_add c a b)
  add_smul := fun c d x => by induction x using Quot.ind with | _ a => exact Quot.sound (GrTensorRel.add_smul c d a)
  mul_smul := fun c d x => by induction x using Quot.ind with | _ a => exact Quot.sound (GrTensorRel.mul_smul c d a)
  one_smul := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (GrTensorRel.one_smul a)

abbrev gtPure {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (a : (A i).Carrier) (b : (B j).Carrier) :
    (grTensorVecSpace K A B n).Carrier :=
  Quot.mk _ (.pure i j h a b)

def grTensorLiftPre {K : FieldStruct} {A B : GrVecSpace K} {n : Int} {U : VecSpace K}
    (f : ∀ i j, i + j = n → (A i).Carrier → (B j).Carrier → U.Carrier) :
    PreGrTensor K A B n → U.Carrier
  | .zero => U.zero
  | .pure i j h a b => f i j h a b
  | .add x y => U.add (grTensorLiftPre f x) (grTensorLiftPre f y)
  | .neg x => U.neg (grTensorLiftPre f x)
  | .smul c x => U.smul c (grTensorLiftPre f x)

def grTensorLift {K : FieldStruct} {A B : GrVecSpace K} {n : Int} {U : VecSpace K}
    (f : ∀ i j, i + j = n → (A i).Carrier → (B j).Carrier → U.Carrier)
    (h_add_l : ∀ i j h a1 a2 b, f i j h ((A i).add a1 a2) b = U.add (f i j h a1 b) (f i j h a2 b))
    (h_add_r : ∀ i j h a b1 b2, f i j h a ((B j).add b1 b2) = U.add (f i j h a b1) (f i j h a b2))
    (h_smul_l : ∀ i j h c a b, f i j h ((A i).smul c a) b = U.smul c (f i j h a b))
    (h_smul_r : ∀ i j h c a b, f i j h a ((B j).smul c b) = U.smul c (f i j h a b)) :
    LinearMap K (grTensorVecSpace K A B n) U where
  toFun := Quot.lift (grTensorLiftPre f) (by
    intro x y h
    induction h with
    | add_assoc a b c => exact U.add_assoc _ _ _
    | add_comm a b => exact U.add_comm _ _
    | zero_add a => exact U.zero_add _
    | add_neg_cancel a => exact U.add_neg_cancel _
    | smul_add c a b => exact U.smul_add c _ _
    | add_smul c d a => exact U.add_smul c d _
    | mul_smul c d a => exact U.mul_smul c d _
    | one_smul a => exact U.one_smul _
    | pure_add_left i j h a1 a2 b => exact h_add_l i j h a1 a2 b
    | pure_add_right i j h a b1 b2 => exact h_add_r i j h a b1 b2
    | pure_smul_left i j h c a b => exact h_smul_l i j h c a b
    | pure_smul_right i j h c a b => exact h_smul_r i j h c a b
    | add_congr _ _ ih1 ih2 => exact congrArg₂ U.add ih1 ih2
    | neg_congr _ ih => exact congrArg U.neg ih
    | smul_congr c _ ih => exact congrArg (U.smul c) ih
    | refl _ => rfl)
  map_add := fun x y => by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
  map_smul := fun _ x => by induction x using Quot.ind with | _ _ => rfl

def grTensorUncurry {K : FieldStruct} {A B : GrVecSpace K} {n : Int} {U : VecSpace K}
    (f : ∀ i j, i + j = n → LinearMap K (A i) (linearMapVecSpace K (B j) U)) :
    LinearMap K (grTensorVecSpace K A B n) U :=
  grTensorLift (fun i j h a b => ((f i j h).toFun a).toFun b)
    (fun i j h a1 a2 b => congrArg (fun g => g.toFun b) ((f i j h).map_add a1 a2))
    (fun i j h a b1 b2 => ((f i j h).toFun a).map_add b1 b2)
    (fun i j h c a b => congrArg (fun g => g.toFun b) ((f i j h).map_smul c a))
    (fun i j h c a b => ((f i j h).toFun a).map_smul c b)

def gtPureLM {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) :
    LinearMap K (A i) (linearMapVecSpace K (B j) (grTensorVecSpace K A B n)) where
  toFun := fun a => {
    toFun := fun b => gtPure i j h a b
    map_add := fun b1 b2 => Quot.sound (GrTensorRel.pure_add_right i j h a b1 b2)
    map_smul := fun c b => Quot.sound (GrTensorRel.pure_smul_right i j h c a b)
  }
  map_add := fun a1 a2 => by
    simp only [linearMapVecSpace, LinearMap.mk.injEq]
    exact funext (fun b => Quot.sound (GrTensorRel.pure_add_left i j h a1 a2 b))
  map_smul := fun c a => by
    simp only [linearMapVecSpace, LinearMap.mk.injEq]
    exact funext (fun b => Quot.sound (GrTensorRel.pure_smul_left i j h c a b))

def gtMap {K : FieldStruct} {A1 A2 B1 B2 : GrVecSpace K}
    (f : ∀ n, LinearMap K (A1 n) (A2 n)) (g : ∀ n, LinearMap K (B1 n) (B2 n)) (n : Int) :
    LinearMap K (grTensorVecSpace K A1 B1 n) (grTensorVecSpace K A2 B2 n) :=
  grTensorLift (fun i j h a b => gtPure i j h ((f i).toFun a) ((g j).toFun b))
    (fun i j h a1 a2 b => by rw [(f i).map_add]; exact Quot.sound (GrTensorRel.pure_add_left i j h _ _ _))
    (fun i j h a b1 b2 => by rw [(g j).map_add]; exact Quot.sound (GrTensorRel.pure_add_right i j h _ _ _))
    (fun i j h c a b => by rw [(f i).map_smul]; exact Quot.sound (GrTensorRel.pure_smul_left i j h _ _ _))
    (fun i j h c a b => by rw [(g j).map_smul]; exact Quot.sound (GrTensorRel.pure_smul_right i j h _ _ _))

def gtAssoc {K : FieldStruct} (A B C : GrVecSpace K) (n : Int) :
    LinearMap K (grTensorVecSpace K (grTensorVecSpace K A B) C n)
      (grTensorVecSpace K A (grTensorVecSpace K B C) n) :=
  grTensorUncurry (fun k l hkl =>
    grTensorLift
      (fun i j hij a b =>
        compLM ((gtPureLM i (j + l) (by omega)).toFun a) ((gtPureLM j l rfl).toFun b))
      (fun i j hij a1 a2 b => by
        have hijl : i + (j + l) = n := by omega
        simp only [linearMapVecSpace, compLM, LinearMap.mk.injEq]
        exact funext (fun c =>
          congrArg (fun g => g.toFun (gtPure j l rfl b c))
            ((gtPureLM (A := A) (B := grTensorVecSpace K B C) i (j + l) hijl).map_add a1 a2)))
      (fun i j hij a b1 b2 => by
        have hijl : i + (j + l) = n := by omega
        simp only [linearMapVecSpace, compLM, LinearMap.mk.injEq]
        exact funext (fun c => Eq.trans
          (congrArg ((gtPureLM (A := A) (B := grTensorVecSpace K B C) i (j + l) hijl).toFun a).toFun
            (congrArg (fun g => g.toFun c) ((gtPureLM (A := B) (B := C) j l rfl).map_add b1 b2)))
          (((gtPureLM (A := A) (B := grTensorVecSpace K B C) i (j + l) hijl).toFun a).map_add (gtPure j l rfl b1 c) (gtPure j l rfl b2 c))))
      (fun i j hij r a b => by
        have hijl : i + (j + l) = n := by omega
        simp only [linearMapVecSpace, compLM, LinearMap.mk.injEq]
        exact funext (fun c =>
          congrArg (fun g => g.toFun (gtPure j l rfl b c))
            ((gtPureLM (A := A) (B := grTensorVecSpace K B C) i (j + l) hijl).map_smul r a)))
      (fun i j hij r a b => by
        have hijl : i + (j + l) = n := by omega
        simp only [linearMapVecSpace, compLM, LinearMap.mk.injEq]
        exact funext (fun c => Eq.trans
          (congrArg ((gtPureLM (A := A) (B := grTensorVecSpace K B C) i (j + l) hijl).toFun a).toFun
            (congrArg (fun g => g.toFun c) ((gtPureLM (A := B) (B := C) j l rfl).map_smul r b)))
          (((gtPureLM (A := A) (B := grTensorVecSpace K B C) i (j + l) hijl).toFun a).map_smul r (gtPure j l rfl b c)))))
def gtMiddleSwap {K : FieldStruct} (A B C D : GrVecSpace K) (n : Int) :
    LinearMap K
      (grTensorVecSpace K (grTensorVecSpace K A B) (grTensorVecSpace K C D) n)
      (grTensorVecSpace K (grTensorVecSpace K A C) (grTensorVecSpace K B D) n) :=
  let T := grTensorVecSpace K (grTensorVecSpace K A C) (grTensorVecSpace K B D) n
  have hz : ∀ t : T.Carrier, T.add t T.zero = t := fun t => by rw [T.add_comm, T.zero_add]
  have hrc : ∀ {p q z : T.Carrier}, T.add p z = T.add q z → p = q := fun {p q z} h => by
    have h1 := congrArg (fun t => T.add t (T.neg z)) h
    rw [T.add_assoc, T.add_neg_cancel, hz, T.add_assoc, T.add_neg_cancel, hz] at h1
    exact h1
  have hneg : ∀ u v : T.Carrier, T.neg (T.add u v) = T.add (T.neg u) (T.neg v) := fun u v => by
    apply hrc (z := T.add u v)
    rw [T.add_comm (T.neg _), T.add_neg_cancel, T.add_assoc (T.neg u) (T.neg v),
        ← T.add_assoc (T.neg v) u v, T.add_comm (T.neg v) u, T.add_assoc u (T.neg v) v,
        T.add_comm (T.neg v) v, T.add_neg_cancel, hz, T.add_comm (T.neg u) u, T.add_neg_cancel]
  have hsz : ∀ r : K.Carrier, T.smul r T.zero = T.zero := fun r => by
    apply hrc (z := T.smul r T.zero); rw [← T.smul_add, T.zero_add, T.zero_add]
  have hadd4 : ∀ a b c d : T.Carrier, T.add (T.add a b) (T.add c d) = T.add (T.add a c) (T.add b d) :=
    fun a b c d => by rw [T.add_assoc, ← T.add_assoc b c d, T.add_comm b c, T.add_assoc c b d, ← T.add_assoc]
  have hns : ∀ (r : K.Carrier) (u : T.Carrier), T.neg (T.smul r u) = T.smul r (T.neg u) :=
    fun r u => by
      apply hrc (z := T.smul r u)
      rw [T.add_comm (T.neg _), T.add_neg_cancel, ← T.smul_add, T.add_comm (T.neg u),
          T.add_neg_cancel, hsz]
  have lm_ext : ∀ {U V : VecSpace K} {f g : LinearMap K U V}, (∀ x, f.toFun x = g.toFun x) → f = g :=
    fun {U V f g} h => by cases f; cases g; simp only [LinearMap.mk.injEq]; exact funext h
  have pure_add_l : ∀ {U V : GrVecSpace K} {m : Int} (i j : Int) (h : i + j = m)
      (u1 u2 : (U i).Carrier) (v : (V j).Carrier),
      gtPure i j h ((U i).add u1 u2) v =
        (grTensorVecSpace K U V m).add (gtPure i j h u1 v) (gtPure i j h u2 v) :=
    fun i j h u1 u2 v => congrArg (fun g => g.toFun v) ((gtPureLM i j h).map_add u1 u2)
  have pure_add_r : ∀ {U V : GrVecSpace K} {m : Int} (i j : Int) (h : i + j = m)
      (u : (U i).Carrier) (v1 v2 : (V j).Carrier),
      gtPure i j h u ((V j).add v1 v2) =
        (grTensorVecSpace K U V m).add (gtPure i j h u v1) (gtPure i j h u v2) :=
    fun i j h u v1 v2 => ((gtPureLM i j h).toFun u).map_add v1 v2
  have pure_smul_l : ∀ {U V : GrVecSpace K} {m : Int} (i j : Int) (h : i + j = m)
      (r : K.Carrier) (u : (U i).Carrier) (v : (V j).Carrier),
      gtPure i j h ((U i).smul r u) v =
        (grTensorVecSpace K U V m).smul r (gtPure i j h u v) :=
    fun i j h r u v => congrArg (fun g => g.toFun v) ((gtPureLM i j h).map_smul r u)
  have pure_smul_r : ∀ {U V : GrVecSpace K} {m : Int} (i j : Int) (h : i + j = m)
      (r : K.Carrier) (u : (U i).Carrier) (v : (V j).Carrier),
      gtPure i j h u ((V j).smul r v) =
        (grTensorVecSpace K U V m).smul r (gtPure i j h u v) :=
    fun i j h r u v => ((gtPureLM i j h).toFun u).map_smul r v
  grTensorUncurry (fun k l hkl =>
    let mkCD : ∀ (i1 j1 : Int), i1 + j1 = k →
        LinearMap K (A i1) (linearMapVecSpace K (B j1)
          (linearMapVecSpace K (grTensorVecSpace K C D l) T)) := fun i1 j1 h1 => {
      toFun := fun a => {
        toFun := fun b =>
          grTensorLift
            (fun i2 j2 h2 c d =>
              T.smul (koszulSign K j1 i2)
                (gtPure (A := grTensorVecSpace K A C) (B := grTensorVecSpace K B D) (n := n)
                  (i1 + i2) (j1 + j2) (by omega)
                  (gtPure i1 i2 rfl a c) (gtPure j1 j2 rfl b d)))
            (fun i2 j2 h2 c1 c2 d =>
              Eq.trans
                (congrArg (T.smul (koszulSign K j1 i2))
                  (Eq.trans
                    (congrArg (fun x => gtPure (A := grTensorVecSpace K A C) (B := grTensorVecSpace K B D) (n := n)
                      (i1 + i2) (j1 + j2) (by omega) x (gtPure j1 j2 rfl b d))
                      (pure_add_r i1 i2 rfl a c1 c2))
                    (pure_add_l (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D)
                      (i1 + i2) (j1 + j2) (by omega) _ _ _)))
                (T.smul_add _ _ _))
            (fun i2 j2 h2 c d1 d2 =>
              Eq.trans
                (congrArg (T.smul (koszulSign K j1 i2))
                  (Eq.trans
                    (congrArg (gtPure (A := grTensorVecSpace K A C) (B := grTensorVecSpace K B D) (n := n)
                      (i1 + i2) (j1 + j2) (by omega) (gtPure i1 i2 rfl a c))
                      (pure_add_r j1 j2 rfl b d1 d2))
                    (pure_add_r (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D)
                      (i1 + i2) (j1 + j2) (by omega) _ _ _)))
                (T.smul_add _ _ _))
            (fun i2 j2 h2 r c d =>
              Eq.trans
                (congrArg (T.smul (koszulSign K j1 i2))
                  (Eq.trans
                    (congrArg (fun x => gtPure (A := grTensorVecSpace K A C) (B := grTensorVecSpace K B D) (n := n)
                      (i1 + i2) (j1 + j2) (by omega) x (gtPure j1 j2 rfl b d))
                      (pure_smul_r i1 i2 rfl r a c))
                    (pure_smul_l (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D)
                      (i1 + i2) (j1 + j2) (by omega) r _ _)))
                (Eq.trans (T.mul_smul (koszulSign K j1 i2) r _).symm
                  (Eq.trans (congrArg (fun s => T.smul s _) (K.mul_comm (koszulSign K j1 i2) r))
                    (T.mul_smul r (koszulSign K j1 i2) _))))
            (fun i2 j2 h2 r c d =>
              Eq.trans
                (congrArg (T.smul (koszulSign K j1 i2))
                  (Eq.trans
                    (congrArg (gtPure (A := grTensorVecSpace K A C) (B := grTensorVecSpace K B D) (n := n)
                      (i1 + i2) (j1 + j2) (by omega) (gtPure i1 i2 rfl a c))
                      (pure_smul_r j1 j2 rfl r b d))
                    (pure_smul_r (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D)
                      (i1 + i2) (j1 + j2) (by omega) r _ _)))
                (Eq.trans (T.mul_smul (koszulSign K j1 i2) r _).symm
                  (Eq.trans (congrArg (fun s => T.smul s _) (K.mul_comm (koszulSign K j1 i2) r))
                    (T.mul_smul r (koszulSign K j1 i2) _))))
        map_add := fun b1 b2 => lm_ext (U := grTensorVecSpace K C D l) (V := T) (fun cd => by
          induction cd using Quot.ind with | _ p =>
          dsimp only [grTensorLift, linearMapVecSpace]
          induction p with
          | zero => exact (T.zero_add _).symm
          | pure i2 j2 h2 c d =>
            change T.smul (koszulSign K j1 i2) _ = T.add (T.smul _ _) (T.smul _ _)
            rw [pure_add_l j1 j2 rfl b1 b2 d,
                pure_add_r (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D) (i1 + i2) (j1 + j2) (by omega),
                T.smul_add]
          | add x y ihx ihy => dsimp only [grTensorLiftPre]; rw [ihx, ihy, hadd4]
          | neg x ihx => dsimp only [grTensorLiftPre]; rw [ihx, hneg]
          | smul r x ihx => dsimp only [grTensorLiftPre]; rw [ihx, T.smul_add])
        map_smul := fun r b => lm_ext (U := grTensorVecSpace K C D l) (V := T) (fun cd => by
          induction cd using Quot.ind with | _ p =>
          dsimp only [grTensorLift, linearMapVecSpace]
          induction p with
          | zero => exact (hsz r).symm
          | pure i2 j2 h2 c d =>
            change T.smul (koszulSign K j1 i2) _ = T.smul r (T.smul _ _)
            rw [pure_smul_l j1 j2 rfl r b d,
                pure_smul_r (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D) (i1 + i2) (j1 + j2) (by omega),
                ← T.mul_smul, ← T.mul_smul, K.mul_comm (koszulSign K j1 i2) r]
          | add x y ihx ihy => dsimp only [grTensorLiftPre]; rw [ihx, ihy, T.smul_add]
          | neg x ihx => dsimp only [grTensorLiftPre]; rw [ihx, hns]
          | smul s x ihx => dsimp only [grTensorLiftPre]; rw [ihx, ← T.mul_smul, K.mul_comm s r, T.mul_smul])
      }
      map_add := fun a1 a2 => lm_ext (fun b => lm_ext (U := grTensorVecSpace K C D l) (V := T) (fun cd => by
        induction cd using Quot.ind with | _ p =>
        dsimp only [grTensorLift, linearMapVecSpace]
        induction p with
        | zero => exact (T.zero_add _).symm
        | pure i2 j2 h2 c d =>
          change T.smul (koszulSign K j1 i2) _ = T.add (T.smul _ _) (T.smul _ _)
          rw [pure_add_l i1 i2 rfl a1 a2 c,
              pure_add_l (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D) (i1 + i2) (j1 + j2) (by omega),
              T.smul_add]
        | add x y ihx ihy => dsimp only [grTensorLiftPre]; rw [ihx, ihy, hadd4]
        | neg x ihx => dsimp only [grTensorLiftPre]; rw [ihx, hneg]
        | smul r x ihx => dsimp only [grTensorLiftPre]; rw [ihx, T.smul_add]))
      map_smul := fun r a => lm_ext (fun b => lm_ext (U := grTensorVecSpace K C D l) (V := T) (fun cd => by
        induction cd using Quot.ind with | _ p =>
        dsimp only [grTensorLift, linearMapVecSpace]
        induction p with
        | zero => exact (hsz r).symm
        | pure i2 j2 h2 c d =>
          change T.smul (koszulSign K j1 i2) _ = T.smul r (T.smul _ _)
          rw [pure_smul_l i1 i2 rfl r a c,
              pure_smul_l (U := grTensorVecSpace K A C) (V := grTensorVecSpace K B D) (i1 + i2) (j1 + j2) (by omega),
              ← T.mul_smul, ← T.mul_smul, K.mul_comm (koszulSign K j1 i2) r]
        | add x y ihx ihy => dsimp only [grTensorLiftPre]; rw [ihx, ihy, T.smul_add]
        | neg x ihx => dsimp only [grTensorLiftPre]; rw [ihx, hns]
        | smul s x ihx => dsimp only [grTensorLiftPre]; rw [ihx, ← T.mul_smul, K.mul_comm s r, T.mul_smul]))
    }
    grTensorUncurry mkCD)
def kGrEval (K : FieldStruct) : ∀ (i : Int), (kGrVec K i).Carrier → K.Carrier
  | Int.ofNat 0, x => x
  | _, _ => K.zero

def gtLUnit (K : FieldStruct) (A : GrVecSpace K) (n : Int) :
    LinearMap K (grTensorVecSpace K (kGrVec K) A n) (A n) :=
  have hsz : ∀ r : K.Carrier, (A n).smul r (A n).zero = (A n).zero := fun r => by
    have hz : ∀ t : (A n).Carrier, (A n).add t (A n).zero = t := fun t => by
      rw [(A n).add_comm, (A n).zero_add]
    have h1 := congrArg (fun t => (A n).add t ((A n).neg ((A n).smul r (A n).zero)))
      (show (A n).add ((A n).smul r (A n).zero) ((A n).smul r (A n).zero) =
            (A n).add (A n).zero ((A n).smul r (A n).zero) by
        rw [← (A n).smul_add, (A n).zero_add, (A n).zero_add])
    rw [(A n).add_assoc, (A n).add_neg_cancel, hz, (A n).add_assoc, (A n).add_neg_cancel, hz] at h1
    exact h1
  have hke_add : ∀ i x y, kGrEval K i ((kGrVec K i).add x y) = K.add (kGrEval K i x) (kGrEval K i y) :=
    fun i x y => match i with
      | Int.ofNat 0 => rfl
      | Int.ofNat (_ + 1) => (K.zero_add K.zero).symm
      | Int.negSucc _ => (K.zero_add K.zero).symm
  have hke_smul : ∀ i r x, kGrEval K i ((kGrVec K i).smul r x) = K.mul r (kGrEval K i x) :=
    fun i r x =>
      have hk0 : K.mul r K.zero = K.zero := by
        have hz : ∀ t : K.Carrier, K.add t K.zero = t := fun t => by rw [K.add_comm, K.zero_add]
        have h1 := congrArg (fun t => K.add t (K.neg (K.mul r K.zero)))
          (show K.add (K.mul r K.zero) (K.mul r K.zero) = K.add K.zero (K.mul r K.zero) by
            rw [← K.left_distrib, K.zero_add, K.zero_add])
        rw [K.add_assoc, K.add_neg_cancel, hz, K.add_assoc, K.add_neg_cancel, hz] at h1
        exact h1
      match i with
      | Int.ofNat 0 => rfl
      | Int.ofNat (_ + 1) => hk0.symm
      | Int.negSucc _ => hk0.symm
  grTensorLift
    (fun i j _ c a =>
      if hj : j = n then (A n).smul (kGrEval K i c) (hj ▸ a) else (A n).zero)
    (fun i j _ c1 c2 a => by
      split
      · rw [hke_add, (A n).add_smul]
      · exact ((A n).zero_add _).symm)
    (fun i j _ c a1 a2 => by
      split
      · rename_i hj; subst hj; exact (A j).smul_add _ a1 a2
      · exact ((A n).zero_add _).symm)
    (fun i j _ r c a => by
      split
      · rw [hke_smul, (A n).mul_smul]
      · exact (hsz r).symm)
    (fun i j _ r c a => by
      split
      · rename_i hj; subst hj; rw [← (A j).mul_smul, K.mul_comm _ r, (A j).mul_smul]
      · exact (hsz r).symm)

def gtRUnit (K : FieldStruct) (A : GrVecSpace K) (n : Int) :
    LinearMap K (grTensorVecSpace K A (kGrVec K) n) (A n) :=
  have hsz : ∀ r : K.Carrier, (A n).smul r (A n).zero = (A n).zero := fun r => by
    have hz : ∀ t : (A n).Carrier, (A n).add t (A n).zero = t := fun t => by
      rw [(A n).add_comm, (A n).zero_add]
    have h1 := congrArg (fun t => (A n).add t ((A n).neg ((A n).smul r (A n).zero)))
      (show (A n).add ((A n).smul r (A n).zero) ((A n).smul r (A n).zero) =
            (A n).add (A n).zero ((A n).smul r (A n).zero) by
        rw [← (A n).smul_add, (A n).zero_add, (A n).zero_add])
    rw [(A n).add_assoc, (A n).add_neg_cancel, hz, (A n).add_assoc, (A n).add_neg_cancel, hz] at h1
    exact h1
  have hke_add : ∀ j x y, kGrEval K j ((kGrVec K j).add x y) = K.add (kGrEval K j x) (kGrEval K j y) :=
    fun j x y => match j with
      | Int.ofNat 0 => rfl
      | Int.ofNat (_ + 1) => (K.zero_add K.zero).symm
      | Int.negSucc _ => (K.zero_add K.zero).symm
  have hke_smul : ∀ j r x, kGrEval K j ((kGrVec K j).smul r x) = K.mul r (kGrEval K j x) :=
    fun j r x =>
      have hk0 : K.mul r K.zero = K.zero := by
        have hz : ∀ t : K.Carrier, K.add t K.zero = t := fun t => by rw [K.add_comm, K.zero_add]
        have h1 := congrArg (fun t => K.add t (K.neg (K.mul r K.zero)))
          (show K.add (K.mul r K.zero) (K.mul r K.zero) = K.add K.zero (K.mul r K.zero) by
            rw [← K.left_distrib, K.zero_add, K.zero_add])
        rw [K.add_assoc, K.add_neg_cancel, hz, K.add_assoc, K.add_neg_cancel, hz] at h1
        exact h1
      match j with
      | Int.ofNat 0 => rfl
      | Int.ofNat (_ + 1) => hk0.symm
      | Int.negSucc _ => hk0.symm
  grTensorLift
    (fun i j _ a c =>
      if hi : i = n then (A n).smul (kGrEval K j c) (hi ▸ a) else (A n).zero)
    (fun i j _ a1 a2 c => by
      split
      · rename_i hi; subst hi; exact (A i).smul_add _ a1 a2
      · exact ((A n).zero_add _).symm)
    (fun i j _ a c1 c2 => by
      split
      · rw [hke_add, (A n).add_smul]
      · exact ((A n).zero_add _).symm)
    (fun i j _ r a c => by
      split
      · rename_i hi; subst hi; rw [← (A i).mul_smul, K.mul_comm _ r, (A i).mul_smul]
      · exact (hsz r).symm)
    (fun i j _ r a c => by
      split
      · rw [hke_smul, (A n).mul_smul]
      · exact (hsz r).symm)

structure GradedHopfAlgebra (K : FieldStruct) (A : GrVecSpace K) where
  m : ∀ n, LinearMap K (grTensorVecSpace K A A n) (A n)
  u : ∀ n, LinearMap K (kGrVec K n) (A n)
  Δ : ∀ n, LinearMap K (A n) (grTensorVecSpace K A A n)
  ε : ∀ n, LinearMap K (A n) (kGrVec K n)
  S : ∀ n, LinearMap K (A n) (A n)
  mul_assoc : ∀ n,
    compLM (m n) (gtMap m (fun k => idLM K (A k)) n) =
    compLM (m n) (compLM (gtMap (fun k => idLM K (A k)) m n) (gtAssoc A A A n))
  one_mul : ∀ n,
    compLM (m n) (gtMap u (fun k => idLM K (A k)) n) = gtLUnit K A n
  mul_one : ∀ n,
    compLM (m n) (gtMap (fun k => idLM K (A k)) u n) = gtRUnit K A n
  coassoc : ∀ n,
    compLM (gtAssoc A A A n) (compLM (gtMap Δ (fun k => idLM K (A k)) n) (Δ n)) =
    compLM (gtMap (fun k => idLM K (A k)) Δ n) (Δ n)
  counit_left : ∀ n,
    compLM (gtLUnit K A n) (compLM (gtMap ε (fun k => idLM K (A k)) n) (Δ n)) = idLM K (A n)
  counit_right : ∀ n,
    compLM (gtRUnit K A n) (compLM (gtMap (fun k => idLM K (A k)) ε n) (Δ n)) = idLM K (A n)
  bialgebra_mul : ∀ n,
    compLM (Δ n) (m n) =
    compLM (gtMap m m n) (compLM (gtMiddleSwap A A A A n) (gtMap Δ Δ n))
  bialgebra_one :
    (Δ 0).toFun ((u 0).toFun K.one) = gtPure (n := 0) 0 0 rfl ((u 0).toFun K.one) ((u 0).toFun K.one)
  counit_mul : ∀ i j n (h : i + j = n) (a : (A i).Carrier) (b : (A j).Carrier),
    kGrEval K n ((ε n).toFun ((m n).toFun (gtPure i j h a b))) =
    K.mul (kGrEval K i ((ε i).toFun a)) (kGrEval K j ((ε j).toFun b))
  counit_one : (ε 0).toFun ((u 0).toFun K.one) = K.one
  antipode_left : ∀ n,
    compLM (m n) (compLM (gtMap S (fun k => idLM K (A k)) n) (Δ n)) = compLM (u n) (ε n)
  antipode_right : ∀ n,
    compLM (m n) (compLM (gtMap (fun k => idLM K (A k)) S n) (Δ n)) = compLM (u n) (ε n)

def IsNonNegConcentrated (K : FieldStruct) (A : GrVecSpace K) : Prop :=
  ∀ i : Int, i < 0 → ∀ x : (A i).Carrier, x = (A i).zero

def IsNonPosConcentrated (K : FieldStruct) (A : GrVecSpace K) : Prop :=
  ∀ i : Int, 0 < i → ∀ x : (A i).Carrier, x = (A i).zero

-- ============================================================================
-- 4. Cochain Complexes and Cohomology (Kunneth Bridge)
-- ============================================================================

structure CochainComplex (K : FieldStruct) where
  obj : GrVecSpace K
  d : ∀ n : Int, LinearMap K (obj n) (obj (n + 1))
  d_comp : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

def Cocycle (K : FieldStruct) (C : CochainComplex K) (n : Int) : Type :=
  { x : (C.obj n).Carrier // (C.d n).toFun x = (C.obj (n + 1)).zero }

def CohomRel (K : FieldStruct) (C : CochainComplex K) (n : Int)
    (x y : Cocycle K C n) : Prop :=
  ∃ b : (C.obj (n - 1)).Carrier,
    (C.obj n).add x.1 ((C.obj n).neg y.1) =
      cast (congrArg (fun m => (C.obj m).Carrier) (Int.sub_add_cancel n 1)) ((C.d (n - 1)).toFun b)

def Cohom (K : FieldStruct) (C : CochainComplex K) (n : Int) : Type :=
  Quot (CohomRel K C n)

def cohomMk {K : FieldStruct} {C : CochainComplex K} {n : Int}
    (x : Cocycle K C n) : Cohom K C n :=
  Quot.mk _ x

-- ============================================================================
-- 5. Concrete Witness Spaces over F_3
-- ============================================================================

def f3Field : FieldStruct where
  Carrier := Fin 3
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.1 + b.1) % 3, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(3 - a.1) % 3, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.1 * b.1) % 3, Nat.mod_lt _ (by omega)⟩
  inv := fun a => a
  add_assoc := fun a b c => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext; dsimp; omega
  add_comm := fun a b => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext; dsimp; omega
  zero_add := fun a => by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp; omega
  add_neg_cancel := fun a => by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp; omega
  mul_assoc := fun a b c => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext; dsimp
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases ‹a = 0 ∨ a = 1 ∨ a = 2› with rfl | rfl | rfl <;>
    rcases ‹b = 0 ∨ b = 1 ∨ b = 2› with rfl | rfl | rfl <;>
    rcases ‹c = 0 ∨ c = 1 ∨ c = 2› with rfl | rfl | rfl <;> rfl
  mul_comm := fun a b => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext; dsimp; rw [Nat.mul_comm]
  one_mul := fun a => by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp; omega
  left_distrib := fun a b c => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext; dsimp
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases ‹a = 0 ∨ a = 1 ∨ a = 2› with rfl | rfl | rfl <;>
    rcases ‹b = 0 ∨ b = 1 ∨ b = 2› with rfl | rfl | rfl <;>
    rcases ‹c = 0 ∨ c = 1 ∨ c = 2› with rfl | rfl | rfl <;> rfl
  one_ne_zero := by intro h; cases h
  mul_inv_cancel := fun a ha => by
    rcases a with ⟨a, hlt⟩
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact False.elim (ha (Fin.ext rfl))
    · apply Fin.ext; change (1 * 1) % 3 = 1; rfl
    · apply Fin.ext; change (2 * 2) % 3 = 1; rfl

def prodVecSpace (K : FieldStruct) (V W : VecSpace K) : VecSpace K where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun p q => (V.add p.1 q.1, W.add p.2 q.2)
  neg := fun p => (V.neg p.1, W.neg p.2)
  smul := fun c p => (V.smul c p.1, W.smul c p.2)
  add_assoc := fun p q r => Prod.ext (V.add_assoc p.1 q.1 r.1) (W.add_assoc p.2 q.2 r.2)
  add_comm := fun p q => Prod.ext (V.add_comm p.1 q.1) (W.add_comm p.2 q.2)
  zero_add := fun p => Prod.ext (V.zero_add p.1) (W.zero_add p.2)
  add_neg_cancel := fun p => Prod.ext (V.add_neg_cancel p.1) (W.add_neg_cancel p.2)
  smul_add := fun c p q => Prod.ext (V.smul_add c p.1 q.1) (W.smul_add c p.2 q.2)
  add_smul := fun c d p => Prod.ext (V.add_smul c d p.1) (W.add_smul c d p.2)
  mul_smul := fun c d p => Prod.ext (V.mul_smul c d p.1) (W.mul_smul c d p.2)
  one_smul := fun p => Prod.ext (V.one_smul p.1) (W.one_smul p.2)

def extCounterexampleSpace : GrVecSpace f3Field
  | Int.ofNat 0 => prodVecSpace f3Field (kVec f3Field) (kVec f3Field)
  | Int.ofNat 1 => kVec f3Field
  | Int.negSucc 0 => kVec f3Field
  | _ => zeroVecSpace f3Field

def posWitnessSpace : GrVecSpace f3Field
  | Int.ofNat 0 => prodVecSpace f3Field (kVec f3Field) (kVec f3Field)
  | Int.ofNat 1 => prodVecSpace f3Field (kVec f3Field) (kVec f3Field)
  | _ => zeroVecSpace f3Field

-- ============================================================================
-- 6. Main Theorem
-- ============================================================================

theorem main :
    -- Part 1: Degree-0 Classical Hopf Algebra Theorem under non-negative or non-positive concentration
    (∀ (K : FieldStruct) (A : GrVecSpace K) (H : GradedHopfAlgebra K A),
      (IsNonNegConcentrated K A ∨ IsNonPosConcentrated K A) →
      ∃ (ι0 : LinearMap K (tensorVecSpace K (A 0) (A 0)) (grTensorVecSpace K A A 0))
        (π0 : LinearMap K (grTensorVecSpace K A A 0) (tensorVecSpace K (A 0) (A 0))),
        (∀ a b, ι0.toFun (tPure a b) = gtPure (n := 0) 0 0 rfl a b) ∧
        (∀ x, π0.toFun (ι0.toFun x) = x) ∧
        (∀ y, ι0.toFun (π0.toFun y) = y) ∧
        ∃ H0 : ClassicalHopfAlgebra K (A 0),
          (∀ x, H0.m.toFun x = (H.m 0).toFun (ι0.toFun x)) ∧
          (∀ c, H0.u.toFun c = (H.u 0).toFun c) ∧
          (∀ a, H0.Δ.toFun a = π0.toFun ((H.Δ 0).toFun a)) ∧
          (∀ a, H0.ε.toFun a = (H.ε 0).toFun a) ∧
          (∀ a, H0.S.toFun a = (H.S 0).toFun a)) ∧
    -- Part 2: Cochain Complex & Kunneth Bridge (exact canonical isomorphism when d = 0)
    (∀ (K : FieldStruct) (C : CochainComplex K),
      (∀ n x, (C.d n).toFun x = (C.obj (n + 1)).zero) →
      ∃ (CD : CochainComplex K)
        (cohC : GrVecSpace K)
        (cohCD : GrVecSpace K)
        (hCD_obj : ∀ n, CD.obj n = grTensorVecSpace K C.obj C.obj n)
        (hC : ∀ n, (cohC n).Carrier = Cohom K C n)
        (hCD : ∀ n, (cohCD n).Carrier = Cohom K CD n)
        (κ : ∀ n, LinearMap K (grTensorVecSpace K cohC cohC n) (cohCD n)),
        (∀ n x, (CD.d n).toFun x = (CD.obj (n + 1)).zero) ∧
        (∀ n i j (h : i + j = n) (a : Cocycle K C i) (b : Cocycle K C j)
          (hab : (CD.d n).toFun (cast (congrArg VecSpace.Carrier (hCD_obj n).symm)
            (gtPure i j h a.1 b.1)) = (CD.obj (n + 1)).zero),
          cast (hCD n) ((κ n).toFun (gtPure i j h
            (cast (hC i).symm (cohomMk a)) (cast (hC j).symm (cohomMk b)))) =
          cohomMk ⟨cast (congrArg VecSpace.Carrier (hCD_obj n).symm) (gtPure i j h a.1 b.1), hab⟩) ∧
        (∀ n, (∀ x y, (κ n).toFun x = (κ n).toFun y → x = y) ∧
          (∀ y, ∃ x, (κ n).toFun x = y))) ∧
    -- Part 3a: Concrete Negative Witness over F_3 (Lambda(x, y), deg x = 1, deg y = -1)
    (∃ H : GradedHopfAlgebra f3Field extCounterexampleSpace,
      ¬ IsNonNegConcentrated f3Field extCounterexampleSpace ∧
      ¬ IsNonPosConcentrated f3Field extCounterexampleSpace ∧
      ∀ (ι0 : LinearMap f3Field
            (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0))
            (grTensorVecSpace f3Field extCounterexampleSpace extCounterexampleSpace 0))
        (π0 : LinearMap f3Field
            (grTensorVecSpace f3Field extCounterexampleSpace extCounterexampleSpace 0)
            (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0))),
        (∀ a b, ι0.toFun (tPure a b) = gtPure (n := 0) 0 0 rfl a b) →
        (∀ i j (h : i + j = 0) a b,
          π0.toFun (gtPure i j h a b) =
            if hi : i = 0 then
              if hj : j = 0 then
                tPure (cast (congrArg (fun m => (extCounterexampleSpace m).Carrier) hi) a)
                  (cast (congrArg (fun m => (extCounterexampleSpace m).Carrier) hj) b)
              else (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0)).zero
            else (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0)).zero) →
        (∃ a : (extCounterexampleSpace 0).Carrier,
          ι0.toFun (π0.toFun ((H.Δ 0).toFun a)) ≠ (H.Δ 0).toFun a) ∧
        ¬ ∃ H0 : ClassicalHopfAlgebra f3Field (extCounterexampleSpace 0),
            (∀ x, H0.m.toFun x = (H.m 0).toFun (ι0.toFun x)) ∧
            (∀ c, H0.u.toFun c = (H.u 0).toFun c) ∧
            (∀ a, H0.Δ.toFun a = π0.toFun ((H.Δ 0).toFun a)) ∧
            (∀ a, H0.ε.toFun a = (H.ε 0).toFun a) ∧
            (∀ a, H0.S.toFun a = (H.S 0).toFun a)) ∧
    -- Part 3b: Concrete Positive Non-Trivial Witness over F_3 (F_3[Z/2] tensor Lambda(x), degs {0, 1})
    (∃ H : GradedHopfAlgebra f3Field posWitnessSpace,
      IsNonNegConcentrated f3Field posWitnessSpace ∧
      (∃ x : (posWitnessSpace 1).Carrier, x ≠ (posWitnessSpace 1).zero) ∧
      ∃ g : (posWitnessSpace 0).Carrier,
        g ≠ (H.u 0).toFun f3Field.one ∧
        (H.m 0).toFun (gtPure (n := 0) 0 0 rfl g g) = (H.u 0).toFun f3Field.one) := by
  sorry

end OMA.S_mo_330836
