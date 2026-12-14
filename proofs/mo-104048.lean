import OMAStatements.S_mo_104048
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

-- Crux.
-- ∀ (K : CRing) (R : HopfAlg K) (res : FreeRRes R),
-- (∀ t : (tensorComplexObj res 0).mod.Carrier, (tensorAug res).hom.toFun t = K.zero →
--   ∃ u : (tensorComplexObj res 1).mod.Carrier, (tensorComplexDiff res 0).hom.toFun u = t)
-- ∧ (∀ (n : Nat) (t : (tensorComplexObj res (n + 1)).mod.Carrier),
--   (tensorComplexDiff res n).hom.toFun t = (tensorComplexObj res n).mod.zero →
--   ∃ u : (tensorComplexObj res (n + 2)).mod.Carrier,
--     (tensorComplexDiff res (n + 1)).hom.toFun u = t).

open OMA.S_mo_104048
open private km_add_zero km_add_right_neg km_neg_add km_add_four km_smul_zero km_smul_neg
  khom_map_zero khom_map_neg tensorHom_eq_of_tmul tensorMulTrivial from OMAStatements.S_mo_104048

namespace OMA.Mo104048

variable {K : CRing} {R : HopfAlg K} {res : FreeRRes R}

private theorem add_zero (M : KMod K) (x : M.Carrier) : M.add x M.zero = x :=
  (km_add_zero M x).down

private theorem add_neg (M : KMod K) (x : M.Carrier) : M.add x (M.neg x) = M.zero :=
  (km_add_right_neg M x).down

private theorem neg_zero (M : KMod K) : M.neg M.zero = M.zero :=
  (add_zero M _).symm.trans (M.add_left_neg _)

private theorem neg_neg (M : KMod K) (x : M.Carrier) : M.neg (M.neg x) = x := by
  have h := congrArg (fun z => M.add z x) (M.add_left_neg (M.neg x))
  rwa [M.add_assoc, M.add_left_neg, add_zero, M.zero_add] at h

private theorem neg_add (M : KMod K) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) :=
  (km_neg_add M x y).down

private theorem add_four (M : KMod K) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) :=
  (km_add_four M a b c d).down

private theorem hzero {M N : KMod K} (f : KHom M N) : f.toFun M.zero = N.zero :=
  (khom_map_zero f).down

private theorem hneg {M N : KMod K} (f : KHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) :=
  (khom_map_neg f x).down

private theorem map_sign {M N : KMod K} (f : KHom M N) (p : Nat) (x : M.Carrier) :
    f.toFun (signSmul M p x) = signSmul N p (f.toFun x) := by
  unfold signSmul
  split <;> simp only [hneg]

private theorem sign_zero (M : KMod K) (p : Nat) :
    signSmul M p M.zero = M.zero := by
  unfold signSmul
  split <;> simp only [neg_zero]

private theorem sign_add (M : KMod K) (p : Nat) (x y : M.Carrier) :
    signSmul M p (M.add x y) = M.add (signSmul M p x) (signSmul M p y) := by
  unfold signSmul
  split <;> simp only [neg_add]

private theorem sign_succ (M : KMod K) (p : Nat) (x : M.Carrier) :
    signSmul M (p + 1) x = M.neg (signSmul M p x) := by
  have h : (p + 1) % 2 = 0 ↔ ¬ p % 2 = 0 := by omega
  simp only [signSmul, h]
  by_cases hp : p % 2 = 0 <;> simp [hp, neg_neg]

private def kid (M : KMod K) : KHom M M :=
  ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

private def kc {A B C : KMod K} (g : KHom B C) (f : KHom A B) : KHom A C :=
  ⟨fun x => g.toFun (f.toFun x), fun x y => by erw [f.map_add, g.map_add],
    fun c x => by erw [f.map_smul, g.map_smul]⟩

private def kzero (A B : KMod K) : KHom A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm,
    fun c _ => (km_smul_zero B c).down.symm⟩

private def kadd {A B : KMod K} (f g : KHom A B) : KHom A B :=
  ⟨fun x => B.add (f.toFun x) (g.toFun x),
    fun x y => by erw [f.map_add, g.map_add, add_four],
    fun c x => by erw [f.map_smul, g.map_smul, B.smul_add]⟩

private def kneg {A B : KMod K} (f : KHom A B) : KHom A B :=
  ⟨fun x => B.neg (f.toFun x),
    fun x y => by erw [f.map_add, neg_add],
    fun c x => by erw [f.map_smul, (km_smul_neg B c _).down]⟩

private theorem tensor_ext {A B C : KMod K} (f g : KHom (tensorKMod A B) C)
    (h : ∀ a b, f.toFun (@tmul K A B a b) = g.toFun (@tmul K A B a b))
    (t : TensorProd K A B) : f.toFun t = g.toFun t :=
  (tensorHom_eq_of_tmul f g h).down t

private theorem tmap_pure {A B C D : KMod K} (f : KHom A C) (g : KHom B D)
    (a : A.Carrier) (b : B.Carrier) :
    (tensorMap f g).toFun (@tmul K A B a b) = @tmul K C D (f.toFun a) (g.toFun b) := rfl

private theorem tmul_zero_left {A B : KMod K} (b : B.Carrier) :
    @tmul K A B A.zero b = (tensorKMod A B).zero := by
  let f : KHom A (tensorKMod A B) :=
    ⟨fun a => tmul a b, fun _ _ => Quot.sound (.tmul_add_left _ _ _),
      fun _ _ => Quot.sound (.tmul_smul_left _ _ _)⟩
  exact hzero f

private theorem tmul_zero_right {A B : KMod K} (a : A.Carrier) :
    @tmul K A B a B.zero = (tensorKMod A B).zero := by
  let f : KHom B (tensorKMod A B) :=
    ⟨fun b => tmul a b, fun _ _ => Quot.sound (.tmul_add_right _ _ _),
      fun _ _ => Quot.sound (.tmul_smul_right _ _ _)⟩
  exact hzero f

private theorem tmap_comp {A B C D E F : KMod K}
    (f : KHom A C) (g : KHom B D) (f' : KHom C E) (g' : KHom D F)
    (t : TensorProd K A B) :
    (tensorMap f' g').toFun ((tensorMap f g).toFun t) =
      (tensorMap (kc f' f) (kc g' g)).toFun t :=
  tensor_ext (kc (tensorMap f' g') (tensorMap f g)) (tensorMap (kc f' f) (kc g' g)) (fun _ _ => rfl) t

private theorem tmap_congr {A B C D : KMod K} {f f' : KHom A C} {g g' : KHom B D}
    (hf : ∀ x, f.toFun x = f'.toFun x) (hg : ∀ y, g.toFun y = g'.toFun y)
    (t : TensorProd K A B) : (tensorMap f g).toFun t = (tensorMap f' g').toFun t :=
  tensor_ext _ _ (fun x y => by erw [tmap_pure, tmap_pure, hf, hg]) t

private theorem tmap_zero_left {A B C D : KMod K} (f : KHom A C) (g : KHom B D)
    (h : ∀ x, f.toFun x = C.zero) (t : TensorProd K A B) :
    (tensorMap f g).toFun t = (tensorKMod C D).zero :=
  tensor_ext (tensorMap f g) (kzero _ _) (fun x y => by
    erw [tmap_pure, h, tmul_zero_left]; rfl) t

private theorem tmap_zero_right {A B C D : KMod K} (f : KHom A C) (g : KHom B D)
    (h : ∀ y, g.toFun y = D.zero) (t : TensorProd K A B) :
    (tensorMap f g).toFun t = (tensorKMod C D).zero :=
  tensor_ext (tensorMap f g) (kzero _ _) (fun x y => by
    erw [tmap_pure, h, tmul_zero_right]; rfl) t

private theorem tmap_id {A B : KMod K} (t : TensorProd K A B) :
    (tensorMap (kid A) (kid B)).toFun t = t :=
  tensor_ext (tensorMap (kid A) (kid B)) (kid (tensorKMod A B)) (fun _ _ => rfl) t

private abbrev C (res : FreeRRes R) (p : Nat) := (res.C p).mod
private abbrev T (res : FreeRRes R) (p q : Nat) := tensorKMod (C res p) (C res q)
private abbrev U (res : FreeRRes R) (n : Nat) := (tensorComplexObj res n).mod
private abbrev D (res : FreeRRes R) (n : Nat) := (tensorComplexDiff res n).hom

private def tcast (res : FreeRRes R) {p q q' : Nat} (h : q = q') :
    (T res p q).Carrier → (T res p q').Carrier :=
  cast (congrArg (fun j => (T res p j).Carrier) h)

private def get {n : Nat} (t : (U res n).Carrier) (p q : Nat) (h : p + q = n := by omega) :
    (T res p q).Carrier :=
  tcast res (by omega : n - p = q) (t ⟨p, by omega⟩)

private def assemble {n : Nat}
    (f : ∀ p q, p + q = n → (T res p q).Carrier) : (U res n).Carrier :=
  fun p => f p.val (n - p.val) (by omega)

private theorem get_assemble {n : Nat}
    (f : ∀ p q, p + q = n → (T res p q).Carrier) (p q : Nat) (h : p + q = n) :
    get (assemble f) p q h = f p q h := by
  obtain rfl : q = n - p := by omega
  rfl

private theorem get_ext {n : Nat} {t u : (U res n).Carrier}
    (h : ∀ p q (e : p + q = n), get t p q e = get u p q e) : t = u := by
  funext p
  exact h p.val (n - p.val) (by omega)

private theorem get_zero {n p q : Nat} (h : p + q = n) :
    get (res := res) (U res n).zero p q h = (T res p q).zero := by
  obtain rfl : q = n - p := by omega
  rfl

private theorem get_add {n p q : Nat} (h : p + q = n) (x y : (U res n).Carrier) :
    get ((U res n).add x y) p q h = (T res p q).add (get x p q h) (get y p q h) := by
  obtain rfl : q = n - p := by omega
  rfl

private theorem get_cast {n m p q : Nat} (hn : n = m) (h : p + q = n)
    (t : (U res n).Carrier) :
    get (cast (congrArg (fun j => (U res j).Carrier) hn) t) p q (h.trans hn) = get t p q h := by
  subst m
  rfl

private abbrev ld (res : FreeRRes R) (p q : Nat) :=
  tensorMap (res.d p).hom (kid (C res q))
private abbrev rd (res : FreeRRes R) (p q : Nat) :=
  tensorMap (kid (C res p)) (res.d q).hom

private theorem diff_coordinate (res : FreeRRes R) (p q k a b : Nat)
    (hk : k = q) (ha : a = k) (hb : b = k + 1)
    (x : (T res (p+1) a).Carrier) (y : (T res p b).Carrier) :
    tcast res hk
      ((T res p k).add ((tensorMap (res.d p).hom (resCastRHom res ha).hom).toFun x)
        (signSmul (T res p k) p
          ((tensorMap (idRHom (res.C p)).hom
            (RHom.comp (res.d k) (resCastRHom res hb)).hom).toFun y))) =
      (T res p q).add ((ld res p q).toFun (tcast res (ha.trans hk) x))
        (signSmul (T res p q) p
          ((rd res p q).toFun (tcast res (hb.trans (congrArg Nat.succ hk)) y))) := by
  subst k
  subst a
  subst b
  rfl

private theorem get_diff {n p q : Nat} (h : p + q = n) (t : (U res (n+1)).Carrier) :
    get ((D res n).toFun t) p q h =
      (T res p q).add ((ld res p q).toFun (get t (p+1) q (by omega)))
        (signSmul (T res p q) p ((rd res p q).toFun (get t p (q+1) (by omega)))) :=
  diff_coordinate res p q (n-p) (n+1-(p+1)) (n+1-p) (by omega) (by omega) (by omega)
    (t ⟨p+1, by omega⟩) (t ⟨p, by omega⟩)

private theorem tadd_left {A B C D : KMod K} (f g : KHom A C) (h : KHom B D)
    (t : TensorProd K A B) :
    (tensorKMod C D).add ((tensorMap f h).toFun t) ((tensorMap g h).toFun t) =
      (tensorMap (kadd f g) h).toFun t :=
  tensor_ext (kadd (tensorMap f h) (tensorMap g h)) (tensorMap (kadd f g) h)
    (fun _ _ => (Quot.sound (.tmul_add_left _ _ _)).symm) t

private theorem tadd_right {A B C D : KMod K} (f : KHom A C) (g h : KHom B D)
    (t : TensorProd K A B) :
    (tensorKMod C D).add ((tensorMap f g).toFun t) ((tensorMap f h).toFun t) =
      (tensorMap f (kadd g h)).toFun t :=
  tensor_ext (kadd (tensorMap f g) (tensorMap f h)) (tensorMap f (kadd g h))
    (fun _ _ => (Quot.sound (.tmul_add_right _ _ _)).symm) t

private theorem commute_middle (M : KMod K) (a b c : M.Carrier) :
    M.add (M.add a (M.neg b)) (M.add c b) = M.add a c := by
  erw [add_four, M.add_left_neg, add_zero]

private theorem tensor_d_sq (res : FreeRRes R) (n : Nat) (t : (U res (n+2)).Carrier) :
    (D res n).toFun ((D res (n+1)).toFun t) = (U res n).zero := by
  apply get_ext
  intro p q e
  simp only [get_diff, get_zero, KHom.map_add, map_sign, sign_add, ld, rd]
  erw [tmap_comp, tmap_comp, tmap_comp, tmap_comp]
  erw [tmap_zero_left (kc (res.d p).hom (res.d (p+1)).hom) _ (res.d_sq p),
    tmap_zero_right _ (kc (res.d q).hom (res.d (q+1)).hom) (res.d_sq q)]
  erw [(T res p q).zero_add, sign_zero, sign_zero, add_zero, sign_succ]
  exact (T res p q).add_left_neg _

private abbrev ls (res : FreeRRes R) (p q : Nat) :=
  tensorMap (res.s p) (kid (C res q))

private abbrev projZero (res : FreeRRes R) := kc res.eta res.aug.hom

private abbrev rs (res : FreeRRes R) (q : Nat) :=
  tensorMap (projZero res) (res.s q)

-- The contraction applies s on the left, plus eta-augmentation tensor s in left degree zero.
private def tensorS (res : FreeRRes R) (n : Nat) (t : (U res n).Carrier) :
    (U res (n+1)).Carrier :=
  assemble (fun
    | 0, 0, _ => (T res 0 0).zero
    | 0, q+1, h => (rs res q).toFun (get t 0 q (by omega))
    | p+1, q, h => (ls res p q).toFun (get t p q (by omega)))

private theorem get_s_left {n p q : Nat} (h : p + 1 + q = n + 1) (t : (U res n).Carrier) :
    get (tensorS res n t) (p+1) q h = (ls res p q).toFun (get t p q (by omega)) := by
  erw [tensorS, get_assemble]

private theorem get_s_right {n q : Nat} (h : 0 + (q+1) = n + 1) (t : (U res n).Carrier) :
    get (tensorS res n t) 0 (q+1) h = (rs res q).toFun (get t 0 q (by omega)) := by
  erw [tensorS, get_assemble]

private theorem contract_left (res : FreeRRes R) (p q : Nat)
    (t : (T res (p+1) q).Carrier) :
    (T res (p+1) q).add ((ld res (p+1) q).toFun ((ls res (p+1) q).toFun t))
      ((ls res p q).toFun ((ld res p q).toFun t)) = t := by
  erw [tmap_comp, tmap_comp, tadd_left]
  exact (tmap_congr (fun x => res.contract_succ p x) (fun _ => rfl) t).trans (tmap_id t)

private theorem contract_left_zero (res : FreeRRes R) (q : Nat) (t : (T res 0 q).Carrier) :
    (T res 0 q).add ((ld res 0 q).toFun ((ls res 0 q).toFun t))
      ((tensorMap (projZero res) (kid (C res q))).toFun t) = t := by
  erw [tmap_comp, tadd_left]
  exact (tmap_congr (fun x => res.contract_zero x) (fun _ => rfl) t).trans (tmap_id t)

private theorem contract_right (res : FreeRRes R) (q : Nat) (t : (T res 0 (q+1)).Carrier) :
    (T res 0 (q+1)).add ((rd res 0 (q+1)).toFun ((rs res (q+1)).toFun t))
      ((rs res q).toFun ((rd res 0 q).toFun t)) =
    (tensorMap (projZero res) (kid (C res (q+1)))).toFun t := by
  erw [tmap_comp, tmap_comp, tadd_right]
  exact tmap_congr (fun _ => rfl) (res.contract_succ q) t

private theorem rs_ld_zero (res : FreeRRes R) (q : Nat) (t : (T res 1 q).Carrier) :
    (rs res q).toFun ((ld res 0 q).toFun t) = (T res 0 (q+1)).zero := by
  erw [tmap_comp]
  apply tmap_zero_left
  intro x
  change res.eta.toFun (res.aug.hom.toFun ((res.d 0).hom.toFun x)) = _
  erw [res.aug_d]
  exact hzero res.eta

private theorem tensor_contract_pos (res : FreeRRes R) (n : Nat) (t : (U res (n+1)).Carrier) :
    (U res (n+1)).add ((D res (n+1)).toFun (tensorS res (n+1) t))
      (tensorS res n ((D res n).toFun t)) = t := by
  apply get_ext
  intro p q h
  cases p with
  | succ p =>
    simp only [get_add, get_diff, get_s_left, KHom.map_add, map_sign]
    erw [sign_succ]
    have cross :
        (rd res (p+1) q).toFun ((ls res p (q+1)).toFun (get t p (q+1) (by omega))) =
          (ls res p q).toFun ((rd res p q).toFun (get t p (q+1) (by omega))) := by
      erw [tmap_comp, tmap_comp]
      exact tmap_congr (fun _ => rfl) (fun _ => rfl) _
    erw [cross, commute_middle]
    exact contract_left res p q _
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ k, q = k+1 := ⟨n, by omega⟩
    simp only [get_add, get_diff, get_s_left, get_s_right, signSmul, KHom.map_add]
    change (T res 0 (q+1)).add
      ((T res 0 (q+1)).add ((ld res 0 (q+1)).toFun _) ((rd res 0 (q+1)).toFun _))
      ((T res 0 (q+1)).add ((rs res q).toFun ((ld res 0 q).toFun _))
        ((rs res q).toFun ((rd res 0 q).toFun _))) = _
    erw [rs_ld_zero, (T res 0 (q+1)).zero_add, (T res 0 (q+1)).add_assoc,
      contract_right, contract_left_zero]

private theorem ring_zero_mul (R : HopfAlg K) (x : K.Carrier) : K.mul K.zero x = K.zero := by
  let M := (trivialMod R).mod
  let f : KHom M M :=
    ⟨fun y => K.mul y x, fun a b => M.add_smul a b x, fun a b => K.mul_assoc a b x⟩
  exact hzero f

private theorem ring_mul_zero (R : HopfAlg K) (x : K.Carrier) : K.mul x K.zero = K.zero :=
  (K.mul_comm x K.zero).trans (ring_zero_mul R x)

private def scaleFrom {M : KMod K} (R : HopfAlg K) (v : M.Carrier) :
    KHom (trivialMod R).mod M :=
  ⟨fun c => M.smul c v, fun a b => M.add_smul a b v, fun c d => M.mul_smul c d v⟩

private theorem tensor_proj_zero (res : FreeRRes R) (t : (T res 0 0).Carrier) :
    (tensorMap (projZero res) (projZero res)).toFun t =
      (T res 0 0).smul ((tensorMulTrivial res.aug res.aug).hom.toFun t)
        (tmul (res.eta.toFun K.one) (res.eta.toFun K.one)) := by
  apply tensor_ext (tensorMap (projZero res) (projZero res))
    (kc (scaleFrom (M := T res 0 0) R (tmul (res.eta.toFun K.one) (res.eta.toFun K.one)))
      (tensorMulTrivial res.aug res.aug).hom) _ t
  intro x y
  change tmul (res.eta.toFun (res.aug.hom.toFun x)) (res.eta.toFun (res.aug.hom.toFun y)) = _
  have h (c : K.Carrier) : res.eta.toFun c = (C res 0).smul c (res.eta.toFun K.one) := by
    have e := res.eta.map_smul c K.one
    change res.eta.toFun (K.mul c K.one) = _ at e
    rwa [K.mul_comm c K.one, K.one_mul] at e
  erw [h (res.aug.hom.toFun x), h (res.aug.hom.toFun y)]
  change @tmul K (C res 0) (C res 0) ((C res 0).smul _ _) ((C res 0).smul _ _) =
    (T res 0 0).smul (K.mul (res.aug.hom.toFun x) (res.aug.hom.toFun y))
      (tmul (res.eta.toFun K.one) (res.eta.toFun K.one))
  erw [(show ∀ c x y, @tmul K (C res 0) (C res 0) ((C res 0).smul c x) y =
      (T res 0 0).smul c (tmul x y) from fun _ _ _ => Quot.sound (.tmul_smul_left _ _ _)),
    (show ∀ c x y, @tmul K (C res 0) (C res 0) x ((C res 0).smul c y) =
      (T res 0 0).smul c (tmul x y) from fun _ _ _ => Quot.sound (.tmul_smul_right _ _ _)),
    (T res 0 0).mul_smul]

private theorem smul_zero_scalar (M : KMod K) (x : M.Carrier) :
    M.smul K.zero x = M.zero := by
  have h := M.add_smul K.zero K.zero x
  erw [K.zero_add] at h
  have e := congrArg (M.add (M.neg (M.smul K.zero x))) h
  erw [← M.add_assoc, M.add_left_neg, M.zero_add] at e
  exact e.symm

private theorem tensor_exact_zero (res : FreeRRes R) (t : (U res 0).Carrier)
    (ht : (tensorAug res).hom.toFun t = K.zero) :
    (D res 0).toFun (tensorS res 0 t) = t := by
  apply get_ext
  intro p q h
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  simp only [get_diff, get_s_left, get_s_right]
  let w := get t 0 0
  change (T res 0 0).add ((ld res 0 0).toFun ((ls res 0 0).toFun w))
    ((rd res 0 0).toFun ((rs res 0).toFun w)) = w
  have haux :
      (T res 0 0).add ((rd res 0 0).toFun ((rs res 0).toFun w))
        ((tensorMap (projZero res) (projZero res)).toFun w) =
      (tensorMap (projZero res) (kid (C res 0))).toFun w := by
    erw [tmap_comp, tadd_right]
    exact tmap_congr (fun _ => rfl) res.contract_zero w
  erw [tensor_proj_zero, show (tensorMulTrivial res.aug res.aug).hom.toFun w = K.zero from ht,
    smul_zero_scalar (T res 0 0), add_zero (T res 0 0)] at haux
  erw [haux, contract_left_zero]

private theorem tensor_exact_pos (res : FreeRRes R) (n : Nat) (t : (U res (n+1)).Carrier)
    (ht : (D res n).toFun t = (U res n).zero) :
    (D res (n+1)).toFun (tensorS res (n+1) t) = t := by
  have hz : tensorS res n (U res n).zero = (U res (n+1)).zero := by
    apply get_ext
    intro p q h
    cases p with
    | succ p => erw [get_s_left, get_zero, hzero, get_zero]
    | zero =>
      obtain ⟨q, rfl⟩ : ∃ k, q = k+1 := ⟨n, by omega⟩
      erw [get_s_right, get_zero, hzero]
  have e := tensor_contract_pos res n t
  rwa [ht, hz, add_zero] at e

private theorem tensorMul_map {A B A' B' : RMod R}
    (a : RHom A' (trivialMod R)) (b : RHom B' (trivialMod R))
    (f : RHom A A') (g : RHom B B') (t : (tensorRMod A B).mod.Carrier) :
    (tensorMulTrivial a b).hom.toFun ((tensorMap f.hom g.hom).toFun t) =
      (tensorMulTrivial (RHom.comp a f) (RHom.comp b g)).hom.toFun t :=
  tensor_ext (kc (tensorMulTrivial a b).hom (tensorMap f.hom g.hom))
    (tensorMulTrivial (RHom.comp a f) (RHom.comp b g)).hom (fun _ _ => rfl) t

private theorem tensorMul_zero_left {A B : RMod R}
    (a : RHom A (trivialMod R)) (b : RHom B (trivialMod R))
    (ha : ∀ x, a.hom.toFun x = K.zero) (t : (tensorRMod A B).mod.Carrier) :
    (tensorMulTrivial a b).hom.toFun t = K.zero := by
  apply tensor_ext (tensorMulTrivial a b).hom (kzero _ (trivialMod R).mod) _ t
  intro x y
  change K.mul (a.hom.toFun x) (b.hom.toFun y) = K.zero
  erw [ha, ring_zero_mul R]

private theorem tensorMul_zero_right {A B : RMod R}
    (a : RHom A (trivialMod R)) (b : RHom B (trivialMod R))
    (hb : ∀ y, b.hom.toFun y = K.zero) (t : (tensorRMod A B).mod.Carrier) :
    (tensorMulTrivial a b).hom.toFun t = K.zero := by
  apply tensor_ext (tensorMulTrivial a b).hom (kzero _ (trivialMod R).mod) _ t
  intro x y
  change K.mul (a.hom.toFun x) (b.hom.toFun y) = K.zero
  erw [hb, ring_mul_zero R]

private theorem tensorMul_cast {p q k : Nat} (e : k = q) (a : Cochain res p)
    (b : Cochain res q) (t : (T res p k).Carrier) :
    (tensorMulTrivial a (RHom.comp b (resCastRHom res e))).hom.toFun t =
      (tensorMulTrivial a b).hom.toFun (tcast res e t) := by
  subst k
  rfl

private theorem kp_get {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (t : (U res (p+q)).Carrier) :
    (kunnethProd a b).hom.toFun t = (tensorMulTrivial a b).hom.toFun (get t p q) :=
  tensorMul_cast _ a b _

private theorem leibniz {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (t : (U res (p+q+1)).Carrier) :
    (kunnethProd a b).hom.toFun ((D res (p+q)).toFun t) =
      K.add
        ((kunnethProd (coboundary a) b).hom.toFun
          (cast (congrArg (fun n => (U res n).Carrier) (by omega : p+q+1 = p+1+q)) t))
        (signSmul (trivialMod R).mod p ((kunnethProd a (coboundary b)).hom.toFun t)) := by
  simp only [kp_get, get_diff]
  erw [get_cast (by omega : p+q+1 = p+1+q) (by omega : p+1+q = p+q+1) t]
  erw [(tensorMulTrivial a b).hom.map_add, map_sign]
  change K.add
    ((tensorMulTrivial a b).hom.toFun ((tensorMap (res.d p).hom (idRHom (res.C q)).hom).toFun _))
    (signSmul (trivialMod R).mod p
      ((tensorMulTrivial a b).hom.toFun ((tensorMap (idRHom (res.C p)).hom (res.d q).hom).toFun _))) = _
  erw [tensorMul_map, tensorMul_map]
  rfl

private theorem kp_zero_left {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (h : ∀ x, a.hom.toFun x = K.zero) (t : (U res (p+q)).Carrier) :
    (kunnethProd a b).hom.toFun t = K.zero := by
  erw [kp_get]
  exact tensorMul_zero_left a b h _

private theorem kp_zero_right {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (h : ∀ x, b.hom.toFun x = K.zero) (t : (U res (p+q)).Carrier) :
    (kunnethProd a b).hom.toFun t = K.zero := by
  erw [kp_get]
  exact tensorMul_zero_right a b h _

private theorem kp_cycle {p q : Nat} (a : Cochain res p) (b : Cochain res q)
    (ha : IsCocycle a) (hb : IsCocycle b) (t : (U res (p+q+1)).Carrier) :
    (kunnethProd a b).hom.toFun ((D res (p+q)).toFun t) = K.zero := by
  erw [leibniz a b, kp_zero_left _ _ ha, kp_zero_right _ _ hb, K.zero_add]
  exact sign_zero (trivialMod R).mod p

private theorem tensor_aug_diff (res : FreeRRes R) (t : (U res 1).Carrier) :
    (tensorAug res).hom.toFun ((D res 0).toFun t) = K.zero :=
  kp_cycle res.aug res.aug res.aug_d res.aug_d t

private theorem tensor_aug_surj (res : FreeRRes R) (c : K.Carrier) :
    ∃ t : (U res 0).Carrier, (tensorAug res).hom.toFun t = c := by
  let v : (U res 0).Carrier := assemble (fun p q h => tcast res (by omega : 0 = q)
    (cast (congrArg (fun j => (T res j 0).Carrier) (by omega : 0 = p))
      (tmul (res.eta.toFun K.one) (res.eta.toFun c))))
  refine ⟨v, ?_⟩
  change (tensorMulTrivial res.aug res.aug).hom.toFun (get v 0 0) = c
  unfold v
  erw [get_assemble]
  change K.mul (res.aug.hom.toFun (res.eta.toFun K.one))
    (res.aug.hom.toFun (res.eta.toFun c)) = c
  erw [res.aug_eta, res.aug_eta, K.one_mul]

private def rzero (A B : RMod R) : RHom A B :=
  ⟨kzero A.mod B.mod, fun r _ => by
    change B.mod.zero = B.act r B.mod.zero
    exact (hzero ⟨B.act r, B.act_add r, B.act_smul r⟩).symm⟩

private def radd {A B : RMod R} (f g : RHom A B) : RHom A B :=
  ⟨kadd f.hom g.hom, fun r x => by
    change B.mod.add (f.hom.toFun (A.act r x)) (g.hom.toFun (A.act r x)) = _
    erw [f.map_act, g.map_act]
    exact (B.act_add r _ _).symm⟩

private def rneg {A B : RMod R} (f : RHom A B) : RHom A B :=
  ⟨kneg f.hom, fun r x => by
    change B.mod.neg (f.hom.toFun (A.act r x)) = _
    erw [f.map_act]
    exact (hneg (⟨B.act r, B.act_add r, B.act_smul r⟩ : KHom B.mod B.mod) _).symm⟩

private def rsub {A B : RMod R} (f g : RHom A B) : RHom A B := radd f (rneg g)

private def rsign {A B : RMod R} (p : Nat) (f : RHom A B) : RHom A B :=
  if p % 2 = 0 then f else rneg f

private theorem rsign_apply {A B : RMod R} (p : Nat) (f : RHom A B) (x : A.mod.Carrier) :
    (rsign p f).hom.toFun x = signSmul B.mod p (f.hom.toFun x) := by
  unfold rsign signSmul
  split <;> rfl

private theorem sub_same (M : KMod K) (x : M.Carrier) : M.sub x x = M.zero := add_neg M x

private theorem sub_cancel (M : KMod K) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  unfold KMod.sub
  erw [M.add_assoc, M.add_left_neg, add_zero M]

private theorem map_sub {A B : KMod K} (f : KHom A B) (x y : A.Carrier) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  unfold KMod.sub
  erw [f.map_add, hneg]

private theorem sub_trans (M : KMod K) (x y z : M.Carrier) :
    M.add (M.sub x y) (M.sub y z) = M.sub x z := by
  simp only [KMod.sub]
  erw [M.add_assoc, ← M.add_assoc (M.neg y), M.add_left_neg, M.zero_add]

private theorem free_through (res : FreeRRes R) {i : Nat} {A B : RMod R}
    (d : RHom A B) (f : RHom (res.C i) B)
    (h : ∀ b : res.Basis i, ∃ y, d.hom.toFun y = f.hom.toFun (res.basis i b)) :
    ∃ g : RHom (res.C i) A, ∀ x, d.hom.toFun (g.hom.toFun x) = f.hom.toFun x := by
  let g := res.freeLift (fun b => Classical.choose (h b))
  refine ⟨g, res.freeLift_uniq (RHom.comp d g) f ?_⟩
  intro b
  change d.hom.toFun ((res.freeLift _).hom.toFun (res.basis i b)) = _
  erw [res.freeLift_basis]
  exact Classical.choose_spec (h b)

private noncomputable def seqPair {A : Nat → Type} {P : ∀ n, A n → A (n+1) → Prop}
    (a : A 0) (first : ∃ x, P 0 a x)
    (step : ∀ n x y, P n x y → ∃ z, P (n+1) y z) :
    ∀ n, {pair : A n × A (n+1) // P n pair.1 pair.2}
  | 0 => ⟨(a, Classical.choose first), Classical.choose_spec first⟩
  | n+1 =>
    let p := seqPair a first step n
    let e := step n p.val.1 p.val.2 p.property
    ⟨(p.val.2, Classical.choose e), Classical.choose_spec e⟩

private theorem extend_seq {A : Nat → Type} {P : ∀ n, A n → A (n+1) → Prop}
    (a : A 0) (first : ∃ x, P 0 a x)
    (step : ∀ n x y, P n x y → ∃ z, P (n+1) y z) :
    ∃ f : ∀ n, A n, f 0 = a ∧ ∀ n, P n (f n) (f (n+1)) := by
  let pairs := seqPair a first step
  exact ⟨fun n => (pairs n).val.1, rfl, fun n => (pairs n).property⟩

-- Free sources and exact augmented targets for the comparison construction.
private structure Source (res : FreeRRes R) where
  idx : Nat → Nat
  d : ∀ n, RHom (res.C (idx (n+1))) (res.C (idx n))
  sq : ∀ n x, (d n).hom.toFun ((d (n+1)).hom.toFun x) = (C res (idx n)).zero
  aug : RHom (res.C (idx 0)) (trivialMod R)
  aug_d : ∀ x, aug.hom.toFun ((d 0).hom.toFun x) = K.zero

private structure Target (R : HopfAlg K) where
  obj : Nat → RMod R
  d : ∀ n, RHom (obj (n+1)) (obj n)
  aug : RHom (obj 0) (trivialMod R)
  aug_surj : ∀ c, ∃ x, aug.hom.toFun x = c
  exact₀ : ∀ x, aug.hom.toFun x = K.zero → ∃ y, (d 0).hom.toFun y = x
  exactₛ : ∀ n x, (d n).hom.toFun x = (obj n).mod.zero →
    ∃ y, (d (n+1)).hom.toFun y = x

private structure Comparison (S : Source res) (Y : Target R) where
  map : ∀ n, RHom (res.C (S.idx n)) (Y.obj n)
  comm : ∀ n x, (Y.d n).hom.toFun ((map (n+1)).hom.toFun x) =
    (map n).hom.toFun ((S.d n).hom.toFun x)
  aug_comm : ∀ x, Y.aug.hom.toFun ((map 0).hom.toFun x) = S.aug.hom.toFun x

private theorem comparison_exists (S : Source res) (Y : Target R) :
    Nonempty (Comparison S Y) := by
  obtain ⟨f, hf⟩ := free_through res Y.aug S.aug (fun b => Y.aug_surj _)
  let P (n : Nat) (u : RHom (res.C (S.idx n)) (Y.obj n))
      (v : RHom (res.C (S.idx (n+1))) (Y.obj (n+1))) :=
    ∀ x, (Y.d n).hom.toFun (v.hom.toFun x) = u.hom.toFun ((S.d n).hom.toFun x)
  have first : ∃ g, P 0 f g := by
    apply free_through res (Y.d 0) (RHom.comp f (S.d 0))
    intro b
    apply Y.exact₀
    exact (hf _).trans (S.aug_d _)
  have step (n : Nat) (u v) (h : P n u v) : ∃ w, P (n+1) v w := by
    apply free_through res (Y.d (n+1)) (RHom.comp v (S.d (n+1)))
    intro b
    apply Y.exactₛ n
    change (Y.d n).hom.toFun (v.hom.toFun ((S.d (n+1)).hom.toFun _)) = _
    erw [h, S.sq, hzero]
  obtain ⟨maps, hmaps, comm⟩ := extend_seq f first step
  exact ⟨⟨maps, comm, fun x => by erw [hmaps]; exact hf x⟩⟩

private theorem comparison_homotopy (S : Source res) (Y : Target R)
    (f g : Comparison S Y) :
    ∃ h : ∀ n, RHom (res.C (S.idx n)) (Y.obj (n+1)),
      (∀ x, (Y.obj 0).mod.sub ((f.map 0).hom.toFun x) ((g.map 0).hom.toFun x) =
        (Y.d 0).hom.toFun ((h 0).hom.toFun x)) ∧
      (∀ n x, (Y.obj (n+1)).mod.sub ((f.map (n+1)).hom.toFun x) ((g.map (n+1)).hom.toFun x) =
        (Y.obj (n+1)).mod.add ((Y.d (n+1)).hom.toFun ((h (n+1)).hom.toFun x))
          ((h n).hom.toFun ((S.d n).hom.toFun x))) := by
  let diff n := rsub (f.map n) (g.map n)
  obtain ⟨h₀, hh₀⟩ := free_through res (Y.d 0) (diff 0) (fun b => by
    apply Y.exact₀
    change Y.aug.hom.toFun ((Y.obj 0).mod.sub _ _) = K.zero
    erw [map_sub, f.aug_comm, g.aug_comm]
    exact sub_same (trivialMod R).mod _)
  let P (n : Nat) (u : RHom (res.C (S.idx n)) (Y.obj (n+1)))
      (v : RHom (res.C (S.idx (n+1))) (Y.obj (n+2))) :=
    ∀ x, (Y.d (n+1)).hom.toFun (v.hom.toFun x) =
      (Y.obj (n+1)).mod.sub ((diff (n+1)).hom.toFun x) (u.hom.toFun ((S.d n).hom.toFun x))
  have closed (n : Nat) (u : RHom (res.C (S.idx n)) (Y.obj (n+1)))
      (hh : ∀ x, (Y.d n).hom.toFun (u.hom.toFun ((S.d n).hom.toFun x)) =
        (diff n).hom.toFun ((S.d n).hom.toFun x)) :
      ∃ v, P n u v := by
    apply free_through res (Y.d (n+1)) (rsub (diff (n+1)) (RHom.comp u (S.d n)))
    intro b
    apply Y.exactₛ n
    change (Y.d n).hom.toFun ((Y.obj (n+1)).mod.sub ((Y.obj (n+1)).mod.sub _ _)
      (u.hom.toFun ((S.d n).hom.toFun _))) = _
    erw [map_sub, map_sub, f.comm, g.comm, hh]
    exact sub_same (Y.obj n).mod _
  have first : ∃ v, P 0 h₀ v := closed 0 h₀ (fun x => hh₀ _)
  have step (n : Nat) (u v) (hh : P n u v) : ∃ w, P (n+1) v w := by
    apply closed
    intro x
    erw [hh, S.sq, hzero]
    exact congrArg ((Y.obj (n+1)).mod.add _) (neg_zero (Y.obj (n+1)).mod) |>.trans (add_zero (Y.obj (n+1)).mod _)
  obtain ⟨h, hfirst, hstep⟩ := extend_seq h₀ first step
  refine ⟨h, ?_, ?_⟩
  · intro x
    erw [hfirst]
    exact (hh₀ x).symm
  · intro n x
    change (diff (n+1)).hom.toFun x = _
    erw [hstep]
    exact (sub_cancel (Y.obj (n+1)).mod _ _).symm

private def baseSource (res : FreeRRes R) : Source res :=
  ⟨id, res.d, res.d_sq, res.aug, res.aug_d⟩

private def tensorTarget (res : FreeRRes R) : Target R where
  obj := tensorComplexObj res
  d := tensorComplexDiff res
  aug := tensorAug res
  aug_surj := tensor_aug_surj res
  exact₀ t ht := ⟨tensorS res 0 t, tensor_exact_zero res t ht⟩
  exactₛ n t ht := ⟨tensorS res (n+1) t, tensor_exact_pos res n t ht⟩

private def asTensorComp (Δ : DiagApprox res) : Comparison (baseSource res) (tensorTarget res) :=
  ⟨Δ.chain.map, Δ.chain.comm, Δ.aug_comm⟩

private theorem diag_exists (res : FreeRRes R) : Nonempty (DiagApprox res) := by
  obtain ⟨f⟩ := comparison_exists (baseSource res) (tensorTarget res)
  exact ⟨⟨⟨f.map, f.comm⟩, f.aug_comm⟩⟩

private theorem diag_homotopy (Δ Δ' : DiagApprox res) :
    Nonempty (TensorChainHomotopy Δ.chain Δ'.chain) := by
  obtain ⟨h, h₀, hs⟩ :=
    comparison_homotopy (baseSource res) (tensorTarget res) (asTensorComp Δ) (asTensorComp Δ')
  exact ⟨⟨h, h₀, hs⟩⟩

private theorem res_d_cast (res : FreeRRes R) {i j : Nat} (e : i = j)
    (x : (C res (i+1)).Carrier) :
    resCast res e ((res.d i).hom.toFun x) =
      (res.d j).hom.toFun (resCast res (congrArg Nat.succ e) x) := by
  subst j
  rfl

private theorem shifted_sq (res : FreeRRes R) {i j : Nat} (e : j = i+1)
    (x : (C res (j+1)).Carrier) :
    (res.d i).hom.toFun (resCast res e ((res.d j).hom.toFun x)) = (C res i).zero := by
  subst j
  exact res.d_sq i x

private def shiftedSource (res : FreeRRes R) {q : Nat} (b : Cochain res q)
    (hb : IsCocycle b) : Source res where
  idx p := p + q
  d p := RHom.comp (res.d (p+q))
    (resCastRHom res (by omega : p+1+q = p+q+1))
  sq n x := shifted_sq res (by omega) _
  aug := RHom.comp b (resCastRHom res (by omega : 0+q = q))
  aug_d x := by
    change b.hom.toFun (resCast res (by omega : 0+q = q)
      ((res.d (0+q)).hom.toFun (resCast res (by omega : 1+q = 0+q+1) x))) = _
    erw [res_d_cast]
    exact hb _

private def baseTarget (res : FreeRRes R) : Target R where
  obj := res.C
  d := res.d
  aug := res.aug
  aug_surj c := ⟨res.eta.toFun c, res.aug_eta c⟩
  exact₀ x hx := ⟨(res.s 0).toFun x, by
    have h := res.contract_zero x
    erw [hx] at h
    erw [hzero res.eta, add_zero (C res 0)] at h
    exact h⟩
  exactₛ n x hx := ⟨(res.s (n+1)).toFun x, by
    have h := res.contract_succ n x
    erw [hx, hzero (res.s n), add_zero (C res (n+1))] at h
    exact h⟩

private def asLiftComp {q : Nat} {b : Cochain res q} (hb : IsCocycle b) (L : YonedaLift res b) :
    Comparison (shiftedSource res b hb) (baseTarget res) :=
  ⟨L.map, L.comm, L.aug_lift⟩

private def asYoneda {q : Nat} {b : Cochain res q} {hb : IsCocycle b}
    (f : Comparison (shiftedSource res b hb) (baseTarget res)) : YonedaLift res b :=
  ⟨f.map, f.aug_comm, f.comm⟩

private theorem lift_exists {q : Nat} (b : Cochain res q) (hb : IsCocycle b) :
    Nonempty (YonedaLift res b) := by
  obtain ⟨f⟩ := comparison_exists (shiftedSource res b hb) (baseTarget res)
  exact ⟨asYoneda f⟩

private theorem shifted_boundary {m n : Nat} (e : m = n+1) (a : Cochain res m)
    (u : Cochain res n)
    (h : ∀ x, a.hom.toFun x = u.hom.toFun ((res.d n).hom.toFun (resCast res e x))) :
    IsCoboundary res a := by
  subst m
  exact ⟨u, h⟩

private theorem zero_boundary {n : Nat} (a : Cochain res n)
    (ha : ∀ x, a.hom.toFun x = K.zero) : IsCoboundary res a := by
  cases n with
  | zero => exact ha
  | succ n => exact ⟨rzero _ _, ha⟩

private theorem lift_unique_product {p q : Nat} (a : Cochain res p) {b : Cochain res q}
    (ha : IsCocycle a) (hb : IsCocycle b) (L L' : YonedaLift res b) :
    Cohomologous res (yonedaProd a L) (yonedaProd a L') := by
  obtain ⟨h, h₀, hs⟩ := comparison_homotopy (shiftedSource res b hb) (baseTarget res)
    (asLiftComp hb L) (asLiftComp hb L')
  cases p with
  | zero =>
    apply zero_boundary
    intro x
    change (trivialMod R).mod.sub (a.hom.toFun ((L.map 0).hom.toFun x))
      (a.hom.toFun ((L'.map 0).hom.toFun x)) = _
    erw [← map_sub]
    erw [h₀]
    exact ha _
  | succ p =>
    apply shifted_boundary (by omega : p+1+q = p+q+1) _
      (RHom.comp a (h p))
    intro x
    change (trivialMod R).mod.sub (a.hom.toFun ((L.map (p+1)).hom.toFun x))
      (a.hom.toFun ((L'.map (p+1)).hom.toFun x)) = _
    erw [← map_sub]
    erw [hs, a.hom.map_add]
    exact congrArg (fun v => K.add v _) (ha ((h (p+1)).hom.toFun x)) |>.trans (K.zero_add _)

private theorem cup_cycle (Δ : DiagApprox res) {p q : Nat} (a : Cochain res p)
    (b : Cochain res q) (ha : IsCocycle a) (hb : IsCocycle b) :
    IsCocycle (cupProd Δ a b) := by
  intro x
  change (kunnethProd a b).hom.toFun
    ((Δ.chain.map (p+q)).hom.toFun ((res.d (p+q)).hom.toFun x)) = _
  erw [← Δ.chain.comm]
  exact kp_cycle a b ha hb _

private theorem comparison_cochain (Y : Target R) (f g : Comparison (baseSource res) Y)
    {n : Nat} (a : RHom (Y.obj n) (trivialMod R))
    (ha : ∀ x, a.hom.toFun ((Y.d n).hom.toFun x) = K.zero) :
    Cohomologous res (RHom.comp a (f.map n)) (RHom.comp a (g.map n)) := by
  obtain ⟨h, h₀, hs⟩ := comparison_homotopy (baseSource res) Y f g
  cases n with
  | zero =>
    intro x
    change (trivialMod R).mod.sub (a.hom.toFun _) (a.hom.toFun _) = _
    erw [← map_sub, h₀]
    exact ha _
  | succ n =>
    refine ⟨RHom.comp a (h n), fun x => ?_⟩
    change (trivialMod R).mod.sub (a.hom.toFun _) (a.hom.toFun _) = _
    erw [← map_sub, hs]
    erw [a.hom.map_add, ha]
    exact (trivialMod R).mod.zero_add _

private theorem cup_diag (Δ Δ' : DiagApprox res) {p q : Nat} (a : Cochain res p)
    (b : Cochain res q) (ha : IsCocycle a) (hb : IsCocycle b) :
    Cohomologous res (cupProd Δ a b) (cupProd Δ' a b) :=
  comparison_cochain (tensorTarget res) (asTensorComp Δ) (asTensorComp Δ')
    (kunnethProd a b) (kp_cycle a b ha hb)

private theorem rhom_ext {A B : RMod R} {a b : RHom A B}
    (h : ∀ x, a.hom.toFun x = b.hom.toFun x) : a = b := by
  cases a with | mk a ha =>
  cases b with | mk b hb =>
  obtain rfl : a = b := by
    cases a with | mk a aa sa =>
    cases b with | mk b ab sb =>
    obtain rfl : a = b := funext h
    rfl
  rfl

private theorem mul_sub_left (R : HopfAlg K) (a b c : K.Carrier) :
    K.mul (K.sub a b) c = K.sub (K.mul a c) (K.mul b c) :=
  map_sub (⟨fun x => K.mul x c, fun x y => (trivialMod R).mod.add_smul x y c,
    fun x y => K.mul_assoc x y c⟩ : KHom (trivialMod R).mod (trivialMod R).mod) a b

private theorem mul_sub_right (R : HopfAlg K) (a b c : K.Carrier) :
    K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  erw [K.mul_comm a (K.sub b c), mul_sub_left R, K.mul_comm b a, K.mul_comm c a]

private theorem kp_sub_left {p q : Nat} (a a' : Cochain res p) (b : Cochain res q)
    (t : (U res (p+q)).Carrier) :
    (kunnethProd (cochainSub a a') b).hom.toFun t =
      K.sub ((kunnethProd a b).hom.toFun t) ((kunnethProd a' b).hom.toFun t) := by
  simp only [kp_get]
  exact tensor_ext (tensorMulTrivial (cochainSub a a') b).hom
    (rsub (tensorMulTrivial a b) (tensorMulTrivial a' b)).hom
    (fun x y => mul_sub_left R (a.hom.toFun x) (a'.hom.toFun x) (b.hom.toFun y)) _

private theorem kp_sub_right {p q : Nat} (a : Cochain res p) (b b' : Cochain res q)
    (t : (U res (p+q)).Carrier) :
    (kunnethProd a (cochainSub b b')).hom.toFun t =
      K.sub ((kunnethProd a b).hom.toFun t) ((kunnethProd a b').hom.toFun t) := by
  simp only [kp_get]
  exact tensor_ext (tensorMulTrivial a (cochainSub b b')).hom
    (rsub (tensorMulTrivial a b) (tensorMulTrivial a b')).hom
    (fun x y => mul_sub_right R (a.hom.toFun x) (b.hom.toFun y) (b'.hom.toFun y)) _

private theorem diag_cast (Δ : DiagApprox res) {n m : Nat} (e : n = m)
    (x : (C res n).Carrier) :
    cast (congrArg (fun j => (U res j).Carrier) e) ((Δ.chain.map n).hom.toFun x) =
      (Δ.chain.map m).hom.toFun (resCast res e x) := by
  subst m
  rfl

private theorem cup_boundary_left (Δ : DiagApprox res) {p q : Nat} (u : Cochain res p)
    (b : Cochain res q) (hb : IsCocycle b) :
    IsCoboundary res (cupProd Δ (coboundary u) b) := by
  let e : p+1+q = p+q+1 := by omega
  apply shifted_boundary e _ (cupProd Δ u b)
  intro x
  have h := leibniz u b ((Δ.chain.map (p+q+1)).hom.toFun (resCast res e x))
  have hz (z : K.Carrier) : K.add z K.zero = z := add_zero (trivialMod R).mod z
  erw [kp_zero_right _ _ hb, sign_zero (trivialMod R).mod p, hz] at h
  erw [diag_cast Δ e.symm] at h
  have hcast : resCast res e.symm (resCast res e x) = x := by
    unfold resCast
    erw [cast_cast]
    rfl
  erw [hcast, Δ.chain.comm] at h
  exact h.symm

private theorem sign_twice (M : KMod K) (p : Nat) (x : M.Carrier) :
    signSmul M p (signSmul M p x) = x := by
  unfold signSmul
  split <;> simp only [neg_neg]

private theorem cup_boundary_right (Δ : DiagApprox res) {p q : Nat} (a : Cochain res p)
    (v : Cochain res q) (ha : IsCocycle a) :
    IsCoboundary res (cupProd Δ a (coboundary v)) := by
  refine ⟨rsign p (cupProd Δ a v), fun x => ?_⟩
  have h := leibniz a v ((Δ.chain.map (p+q+1)).hom.toFun x)
  erw [kp_zero_left _ _ ha, K.zero_add, Δ.chain.comm] at h
  change (cupProd Δ a (coboundary v)).hom.toFun x =
    (rsign p (cupProd Δ a v)).hom.toFun ((res.d (p+q)).hom.toFun x)
  erw [rsign_apply, show (cupProd Δ a v).hom.toFun ((res.d (p+q)).hom.toFun x) =
    signSmul (trivialMod R).mod p ((cupProd Δ a (coboundary v)).hom.toFun x) from h,
    sign_twice]

private theorem cohom_trans {n : Nat} {a b c : Cochain res n}
    (h₁ : Cohomologous res a b) (h₂ : Cohomologous res b c) : Cohomologous res a c := by
  cases n with
  | zero =>
    intro x
    have h := sub_trans (trivialMod R).mod (a.hom.toFun x) (b.hom.toFun x) (c.hom.toFun x)
    change K.add ((cochainSub a b).hom.toFun x) ((cochainSub b c).hom.toFun x) = _ at h
    erw [h₁ x, h₂ x, K.zero_add] at h
    exact h.symm
  | succ n =>
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    refine ⟨radd u v, fun x => ?_⟩
    have h := sub_trans (trivialMod R).mod (a.hom.toFun x) (b.hom.toFun x) (c.hom.toFun x)
    change K.add ((cochainSub a b).hom.toFun x) ((cochainSub b c).hom.toFun x) = _ at h
    erw [hu, hv] at h
    exact h.symm

private theorem cup_cohom_left (Δ : DiagApprox res) {p q : Nat} {a a' : Cochain res p}
    (b : Cochain res q) (h : Cohomologous res a' a) (hb : IsCocycle b) :
    Cohomologous res (cupProd Δ a' b) (cupProd Δ a b) := by
  have e : cochainSub (cupProd Δ a' b) (cupProd Δ a b) = cupProd Δ (cochainSub a' a) b :=
    rhom_ext (fun x => (kp_sub_left a' a b _).symm)
  unfold Cohomologous
  erw [e]
  cases p with
  | zero => exact zero_boundary _ (fun x => kp_zero_left _ _ h _)
  | succ p =>
    obtain ⟨u, hu⟩ := h
    erw [rhom_ext hu]
    exact cup_boundary_left Δ u b hb

private theorem cup_cohom_right (Δ : DiagApprox res) {p q : Nat} (a : Cochain res p)
    {b b' : Cochain res q} (h : Cohomologous res b' b) (ha : IsCocycle a) :
    Cohomologous res (cupProd Δ a b') (cupProd Δ a b) := by
  have e : cochainSub (cupProd Δ a b') (cupProd Δ a b) = cupProd Δ a (cochainSub b' b) :=
    rhom_ext (fun x => (kp_sub_right a b' b _).symm)
  unfold Cohomologous
  erw [e]
  cases q with
  | zero => exact zero_boundary _ (fun x => kp_zero_right _ _ h _)
  | succ q =>
    obtain ⟨v, hv⟩ := h
    erw [rhom_ext hv]
    exact cup_boundary_right Δ a v ha

private def actKH (A : RMod R) (r : R.alg.mod.Carrier) : KHom A.mod A.mod :=
  ⟨A.act r, A.act_add r, A.act_smul r⟩

private def orbitKH (A : RMod R) (x : A.mod.Carrier) : KHom R.alg.mod A.mod :=
  ⟨fun r => A.act r x, fun r s => A.add_act r s x, fun c r => A.smul_act c r x⟩

private def smulKH (M : KMod K) (c : K.Carrier) : KHom M M :=
  ⟨M.smul c, M.smul_add c, fun a x => by erw [← M.mul_smul, ← M.mul_smul, K.mul_comm]⟩

private def counitRight (R : HopfAlg K) : KHom (tensorKMod R.alg.mod R.alg.mod) R.alg.mod :=
  tensorLift
    { toFun := fun x y => R.alg.mod.smul (R.counit y) x
      map_add_left := fun x₁ x₂ y => R.alg.mod.smul_add (R.counit y) x₁ x₂
      map_add_right := fun x y₁ y₂ => by erw [R.counit_add, R.alg.mod.add_smul]
      map_smul_left := fun c x y => by erw [← R.alg.mod.mul_smul, K.mul_comm, R.alg.mod.mul_smul]
      map_smul_right := fun c x y => by erw [R.counit_smul, R.alg.mod.mul_smul] }

open private counitLeftBil from OMAStatements.S_mo_104048

private def evalRightBil (A : RMod R) {B : RMod R} (b : RHom B (trivialMod R)) :
    KBilin A.mod B.mod A.mod where
  toFun x y := A.mod.smul (b.hom.toFun y) x
  map_add_left x y z := A.mod.smul_add _ x y
  map_add_right x y z := by
    erw [b.hom.map_add]
    exact A.mod.add_smul _ _ x
  map_smul_left c x y := by erw [← A.mod.mul_smul, ← A.mod.mul_smul, K.mul_comm]
  map_smul_right c x y := by
    erw [b.hom.map_smul]
    exact A.mod.mul_smul _ _ _

private def evalRight (A : RMod R) {B : RMod R} (b : RHom B (trivialMod R)) :
    RHom (tensorRMod A B) A where
  hom := tensorLift (evalRightBil A b)
  map_act r t := by
    let F := tensorLift (evalRightBil A b)
    change F.toFun ((tensorLift (diagActPure A B r)).toFun t) = A.act r (F.toFun t)
    apply tensor_ext (kc F (tensorLift (diagActPure A B r))) (kc (actKH A r) F) _ t
    intro x y
    change F.toFun ((pairActHom A B x y).toFun (R.comul r)) =
      A.act r (A.mod.smul (b.hom.toFun y) x)
    let Q := kc (smulKH A.mod (b.hom.toFun y)) (orbitKH A x)
    have h := tensor_ext (kc F (pairActHom A B x y)) (kc Q (counitRight R))
      (fun r₁ r₂ => by
        change A.mod.smul (b.hom.toFun (B.act r₂ y)) (A.act r₁ x) =
          A.mod.smul (b.hom.toFun y) (A.act (R.alg.mod.smul (R.counit r₂) r₁) x)
        erw [b.map_act, A.smul_act]
        change A.mod.smul (K.mul (R.counit r₂) (b.hom.toFun y)) _ = _
        erw [K.mul_comm, A.mod.mul_smul]) (R.comul r)
    change F.toFun ((pairActHom A B x y).toFun (R.comul r)) =
      A.mod.smul (b.hom.toFun y) (A.act ((counitRight R).toFun (R.comul r)) x) at h
    erw [show (counitRight R).toFun (R.comul r) = r from R.counit_comul_right r] at h
    exact h.trans (A.act_smul r _ x).symm

private def evalLeftBil {A : RMod R} (a : RHom A (trivialMod R)) (B : RMod R) :
    KBilin A.mod B.mod B.mod where
  toFun x y := B.mod.smul (a.hom.toFun x) y
  map_add_left x y z := by
    erw [a.hom.map_add]
    exact B.mod.add_smul _ _ z
  map_add_right x y z := B.mod.smul_add _ y z
  map_smul_left c x y := by
    erw [a.hom.map_smul]
    exact B.mod.mul_smul _ _ _
  map_smul_right c x y := by erw [← B.mod.mul_smul, ← B.mod.mul_smul, K.mul_comm]

private def evalLeft {A : RMod R} (a : RHom A (trivialMod R)) (B : RMod R) :
    RHom (tensorRMod A B) B where
  hom := tensorLift (evalLeftBil a B)
  map_act r t := by
    let F := tensorLift (evalLeftBil a B)
    change F.toFun ((tensorLift (diagActPure A B r)).toFun t) = B.act r (F.toFun t)
    apply tensor_ext (kc F (tensorLift (diagActPure A B r))) (kc (actKH B r) F) _ t
    intro x y
    change F.toFun ((pairActHom A B x y).toFun (R.comul r)) =
      B.act r (B.mod.smul (a.hom.toFun x) y)
    let Q := kc (smulKH B.mod (a.hom.toFun x)) (orbitKH B y)
    have h := tensor_ext (kc F (pairActHom A B x y)) (kc Q (tensorLift (counitLeftBil R)))
      (fun r₁ r₂ => by
        change B.mod.smul (a.hom.toFun (A.act r₁ x)) (B.act r₂ y) =
          B.mod.smul (a.hom.toFun x) (B.act (R.alg.mod.smul (R.counit r₁) r₂) y)
        erw [a.map_act, B.smul_act]
        change B.mod.smul (K.mul (R.counit r₁) (a.hom.toFun x)) _ = _
        erw [K.mul_comm, B.mod.mul_smul]) (R.comul r)
    change F.toFun ((pairActHom A B x y).toFun (R.comul r)) =
      B.mod.smul (a.hom.toFun x) (B.act ((tensorLift (counitLeftBil R)).toFun (R.comul r)) y) at h
    erw [show (tensorLift (counitLeftBil R)).toFun (R.comul r) = r from R.counit_comul_left r] at h
    exact h.trans (B.act_smul r _ y).symm

private def coordHom (res : FreeRRes R) {n : Nat} (p q : Nat) (e : p+q=n) :
    RHom (tensorComplexObj res n) (tensorRMod (res.C p) (res.C q)) where
  hom := ⟨fun t => get t p q e, get_add e, fun c t => by
    obtain rfl : q = n-p := by omega
    rfl⟩
  map_act _ _ := by
    obtain rfl : q = n-p := by omega
    rfl

private theorem evalRight_ld (res : FreeRRes R) (p q : Nat) (b : Cochain res q)
    (t : (T res (p+1) q).Carrier) :
    (evalRight (res.C p) b).hom.toFun ((ld res p q).toFun t) =
      (res.d p).hom.toFun ((evalRight (res.C (p+1)) b).hom.toFun t) := by
  apply tensor_ext (kc (evalRight (res.C p) b).hom (ld res p q))
    (kc (res.d p).hom (evalRight (res.C (p+1)) b).hom) _ t
  intro x y
  exact ((res.d p).hom.map_smul (b.hom.toFun y) x).symm

private theorem evalRight_rd (res : FreeRRes R) (p q : Nat) (b : Cochain res q)
    (hb : IsCocycle b) (t : (T res p (q+1)).Carrier) :
    (evalRight (res.C p) b).hom.toFun ((rd res p q).toFun t) = (C res p).zero := by
  apply tensor_ext (kc (evalRight (res.C p) b).hom (rd res p q)) (kzero _ (C res p)) _ t
  intro x y
  change (C res p).smul ((coboundary b).hom.toFun y) x = _
  erw [hb]
  exact smul_zero_scalar (C res p) x

private theorem evalLeft_ld (res : FreeRRes R) (q : Nat) (t : (T res 1 q).Carrier) :
    (evalLeft res.aug (res.C q)).hom.toFun ((ld res 0 q).toFun t) = (C res q).zero := by
  apply tensor_ext (kc (evalLeft res.aug (res.C q)).hom (ld res 0 q)) (kzero _ (C res q)) _ t
  intro x y
  change (C res q).smul (res.aug.hom.toFun ((res.d 0).hom.toFun x)) y = _
  erw [res.aug_d]
  exact smul_zero_scalar (C res q) y

private theorem evalLeft_rd (res : FreeRRes R) (q : Nat) (t : (T res 0 (q+1)).Carrier) :
    (evalLeft res.aug (res.C q)).hom.toFun ((rd res 0 q).toFun t) =
      (res.d q).hom.toFun ((evalLeft res.aug (res.C (q+1))).hom.toFun t) := by
  apply tensor_ext (kc (evalLeft res.aug (res.C q)).hom (rd res 0 q))
    (kc (res.d q).hom (evalLeft res.aug (res.C (q+1))).hom) _ t
  intro x y
  exact ((res.d q).hom.map_smul (res.aug.hom.toFun x) y).symm

private theorem eval_commute {A B : RMod R} (a : RHom A (trivialMod R))
    (b : RHom B (trivialMod R)) (t : (tensorRMod A B).mod.Carrier) :
    a.hom.toFun ((evalRight A b).hom.toFun t) =
      b.hom.toFun ((evalLeft a B).hom.toFun t) := by
  apply tensor_ext (kc a.hom (evalRight A b).hom) (kc b.hom (evalLeft a B).hom) _ t
  intro x y
  change a.hom.toFun (A.mod.smul (b.hom.toFun y) x) = b.hom.toFun (B.mod.smul (a.hom.toFun x) y)
  erw [a.hom.map_smul, b.hom.map_smul]
  exact K.mul_comm _ _

private theorem evalRight_tensorMul {A B : RMod R} (a : RHom A (trivialMod R))
    (b : RHom B (trivialMod R)) (t : (tensorRMod A B).mod.Carrier) :
    a.hom.toFun ((evalRight A b).hom.toFun t) = (tensorMulTrivial a b).hom.toFun t := by
  apply tensor_ext (kc a.hom (evalRight A b).hom) (tensorMulTrivial a b).hom _ t
  intro x y
  change a.hom.toFun (A.mod.smul (b.hom.toFun y) x) = K.mul (a.hom.toFun x) (b.hom.toFun y)
  exact (a.hom.map_smul _ _).trans (K.mul_comm _ _)

-- Projecting the diagonal along the left augmentation gives a lift of the identity.
private def diagProj (Δ : DiagApprox res) : Comparison (baseSource res) (baseTarget res) where
  map n := RHom.comp (evalLeft res.aug (res.C n))
    (RHom.comp (coordHom res 0 n (Nat.zero_add n)) (Δ.chain.map n))
  comm n x := by
    change (res.d n).hom.toFun ((evalLeft res.aug (res.C (n+1))).hom.toFun
      (get ((Δ.chain.map (n+1)).hom.toFun x) 0 (n+1))) =
      (evalLeft res.aug (res.C n)).hom.toFun
        (get ((Δ.chain.map n).hom.toFun ((res.d n).hom.toFun x)) 0 n)
    erw [← Δ.chain.comm, get_diff]
    change _ = (evalLeft res.aug (res.C n)).hom.toFun ((T res 0 n).add
      ((ld res 0 n).toFun _) ((rd res 0 n).toFun _))
    erw [(evalLeft res.aug (res.C n)).hom.map_add, evalLeft_ld, evalLeft_rd, (C res n).zero_add]
  aug_comm x := by
    have h := Δ.aug_comm x
    let t := get ((Δ.chain.map 0).hom.toFun x) 0 0
    change res.aug.hom.toFun ((evalLeft res.aug (res.C 0)).hom.toFun t) = _
    erw [← eval_commute res.aug res.aug, evalRight_tensorMul]
    exact h

private def idComp (res : FreeRRes R) : Comparison (baseSource res) (baseTarget res) :=
  ⟨fun n => idRHom (res.C n), fun _ _ => rfl, fun _ => rfl⟩

private def projectedCochain (Δ : DiagApprox res) {q : Nat} (b : Cochain res q) : Cochain res q :=
  RHom.comp b ((diagProj Δ).map q)

private theorem projected_cycle (Δ : DiagApprox res) {q : Nat} (b : Cochain res q) (hb : IsCocycle b) :
    IsCocycle (projectedCochain Δ b) := by
  intro x
  change b.hom.toFun (((diagProj Δ).map q).hom.toFun ((res.d q).hom.toFun x)) = _
  erw [← (diagProj Δ).comm q x]
  exact hb _

private theorem proj_res_cast (Δ : DiagApprox res) {n m : Nat} (e : n = m)
    (x : (C res n).Carrier) :
    resCast res e (((diagProj Δ).map n).hom.toFun x) =
      ((diagProj Δ).map m).hom.toFun (resCast res e x) := by
  subst m
  rfl

-- These two lifts have the same augmentation, obtained by precomposing b with the projection.
private def liftProj (Δ : DiagApprox res) {q : Nat} {b : Cochain res q} (L : YonedaLift res b) :
    YonedaLift res (projectedCochain Δ b) where
  map p := RHom.comp (L.map p) ((diagProj Δ).map (p+q))
  aug_lift x := by
    change res.aug.hom.toFun ((L.map 0).hom.toFun (((diagProj Δ).map (0+q)).hom.toFun x)) = _
    erw [L.aug_lift, proj_res_cast]
    rfl
  comm p x := by
    change (res.d p).hom.toFun ((L.map (p+1)).hom.toFun (((diagProj Δ).map (p+1+q)).hom.toFun x)) =
      (L.map p).hom.toFun (((diagProj Δ).map (p+q)).hom.toFun
        ((res.d (p+q)).hom.toFun (resCast res (by omega : p+1+q=p+q+1) x)))
    erw [L.comm, proj_res_cast]
    erw [(diagProj Δ).comm]
    rfl

private def cupLift (Δ : DiagApprox res) {q : Nat} (b : Cochain res q) (hb : IsCocycle b) :
    YonedaLift res (projectedCochain Δ b) where
  map p := RHom.comp (evalRight (res.C p) b)
    (RHom.comp (coordHom res p q rfl) (Δ.chain.map (p+q)))
  aug_lift x := by
    change res.aug.hom.toFun ((evalRight (res.C 0) b).hom.toFun
      (get ((Δ.chain.map (0+q)).hom.toFun x) 0 q)) = _
    erw [eval_commute]
    change b.hom.toFun ((evalLeft res.aug (res.C q)).hom.toFun
      (get ((Δ.chain.map (0+q)).hom.toFun x) 0 q)) =
      b.hom.toFun ((evalLeft res.aug (res.C q)).hom.toFun
        (get ((Δ.chain.map q).hom.toFun (resCast res (Nat.zero_add q) x)) 0 q))
    erw [← diag_cast, get_cast (Nat.zero_add q) (rfl : 0+q=0+q)]
  comm p x := by
    let e : p+1+q = p+q+1 := by omega
    change (res.d p).hom.toFun ((evalRight (res.C (p+1)) b).hom.toFun
      (get ((Δ.chain.map (p+1+q)).hom.toFun x) (p+1) q)) =
      (evalRight (res.C p) b).hom.toFun
        (get ((Δ.chain.map (p+q)).hom.toFun ((res.d (p+q)).hom.toFun (resCast res e x))) p q)
    have hc := congrArg (fun t => get t (p+1) q e) (diag_cast Δ e x)
    change get (cast (congrArg (fun j => (U res j).Carrier) e)
      ((Δ.chain.map (p+1+q)).hom.toFun x)) (p+1) q e = _ at hc
    erw [get_cast e (rfl : p+1+q=p+1+q)] at hc
    erw [hc, ← Δ.chain.comm, get_diff]
    erw [(evalRight (res.C p) b).hom.map_add, map_sign, evalRight_rd res p q b hb,
      sign_zero (C res p), add_zero (C res p), evalRight_ld]

private theorem yoneda_cycle {p q : Nat} (a : Cochain res p) {b : Cochain res q}
    (ha : IsCocycle a) (L : YonedaLift res b) :
    IsCocycle (yonedaProd a L) := by
  intro x
  have h := L.comm p (resCast res (by omega : p+q+1 = p+1+q) x)
  have hr : resCast res (by omega : p+1+q = p+q+1)
      (resCast res (by omega : p+q+1 = p+1+q) x) = x := by
    unfold resCast
    erw [cast_cast]
    rfl
  erw [hr] at h
  change a.hom.toFun ((L.map p).hom.toFun ((res.d (p+q)).hom.toFun x)) = _
  erw [← h]
  exact ha _

private theorem cup_yoneda (Δ : DiagApprox res) {p q : Nat} (a : Cochain res p) {b : Cochain res q}
    (ha : IsCocycle a) (hb : IsCocycle b) (L : YonedaLift res b) :
    Cohomologous res (cupProd Δ a b) (yonedaProd a L) := by
  have h₁ := lift_unique_product a ha (projected_cycle Δ b hb) (cupLift Δ b hb) (liftProj Δ L)
  have h₂ := comparison_cochain (baseTarget res) (diagProj Δ) (idComp res)
    (yonedaProd a L) (yoneda_cycle a ha L)
  have e : cupProd Δ a b = yonedaProd a (cupLift Δ b hb) := by
    apply rhom_ext
    intro x
    exact (kp_get a b _).trans (evalRight_tensorMul a b _).symm
  erw [e]
  exact cohom_trans h₁ h₂

private def algMulLeft (A : KAlg K) (v : TensorProd K A.mod A.mod) :
    KHom (tensorKMod A.mod A.mod) (tensorKMod A.mod A.mod) where
  toFun t := tensorAlgMul A t v
  map_add t u := by
    unfold tensorAlgMul
    exact (tensorLift _).map_add t u
  map_smul c t := by
    unfold tensorAlgMul
    exact (tensorLift _).map_smul c t

private def algMulPure (A : KAlg K) (a b : A.mod.Carrier) :
    KHom (tensorKMod A.mod A.mod) (tensorKMod A.mod A.mod) :=
  tensorLift
    { toFun := fun x y => tmul (A.mul a x) (A.mul b y)
      map_add_left := fun x x' y => by erw [A.left_distrib]; exact Quot.sound (.tmul_add_left _ _ _)
      map_add_right := fun x y y' => by erw [A.left_distrib]; exact Quot.sound (.tmul_add_right _ _ _)
      map_smul_left := fun c x y => by erw [A.mul_smul_comm]; exact Quot.sound (.tmul_smul_left _ _ _)
      map_smul_right := fun c x y => by erw [A.mul_smul_comm]; exact Quot.sound (.tmul_smul_right _ _ _) }

private theorem algMul_add_left (A : KAlg K) (u v w : TensorProd K A.mod A.mod) :
    tensorAlgMul A ((tensorKMod A.mod A.mod).add u v) w =
      (tensorKMod A.mod A.mod).add (tensorAlgMul A u w) (tensorAlgMul A v w) :=
  (algMulLeft A w).map_add u v

private theorem algMul_smul_left (A : KAlg K) (c : K.Carrier)
    (u v : TensorProd K A.mod A.mod) :
    tensorAlgMul A ((tensorKMod A.mod A.mod).smul c u) v =
      (tensorKMod A.mod A.mod).smul c (tensorAlgMul A u v) :=
  (algMulLeft A v).map_smul c u

private theorem algMul_add_right (A : KAlg K) (u v w : TensorProd K A.mod A.mod) :
    tensorAlgMul A u ((tensorKMod A.mod A.mod).add v w) =
      (tensorKMod A.mod A.mod).add (tensorAlgMul A u v) (tensorAlgMul A u w) :=
  tensor_ext (algMulLeft A ((tensorKMod A.mod A.mod).add v w))
    (kadd (algMulLeft A v) (algMulLeft A w)) (fun a b => (algMulPure A a b).map_add v w) u

private theorem algMul_smul_right (A : KAlg K) (c : K.Carrier)
    (u v : TensorProd K A.mod A.mod) :
    tensorAlgMul A u ((tensorKMod A.mod A.mod).smul c v) =
      (tensorKMod A.mod A.mod).smul c (tensorAlgMul A u v) :=
  tensor_ext (algMulLeft A ((tensorKMod A.mod A.mod).smul c v))
    (kc (smulKH (tensorKMod A.mod A.mod) c) (algMulLeft A v))
    (fun a b => (algMulPure A a b).map_smul c v) u

private theorem algMul_pure (A : KAlg K) (a b x y : A.mod.Carrier) :
    tensorAlgMul A (tmul a b) (tmul x y) = tmul (A.mul a x) (A.mul b y) := rfl

-- The group algebra of the cyclic group of order two in characteristic two.
private abbrev F := ZMod 2

private abbrev two : CRing where
  Carrier := F
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := _root_.mul_assoc
  mul_comm := _root_.mul_comm
  one_mul := _root_.one_mul
  left_distrib := mul_add

private abbrev W := F × F

private def wAdd (x y : W) : W := (x.1+y.1, x.2+y.2)
private def wScale (c : F) (x : W) : W := (c*x.1, c*x.2)
private def wMul (x y : W) : W := (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1)
private def wCounit (x : W) : F := x.1+x.2
private def wOne : W := (1, 0)
private def wGen : W := (0, 1)
private def wZero : W := (0, 0)

private abbrev wMod : KMod two where
  Carrier := W
  zero := wZero
  add := wAdd
  neg x := (-x.1, -x.2)
  smul := wScale
  add_assoc x y z := by ext <;> simp [wAdd, _root_.add_assoc]
  add_comm x y := by ext <;> simp [wAdd, _root_.add_comm]
  zero_add x := by ext <;> simp [wAdd, wZero]
  add_left_neg x := Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  smul_add c x y := by ext <;> simp [wScale, wAdd, mul_add]
  add_smul c d x := by change wScale (c+d) x = _; ext <;> simp [wScale, wAdd, add_mul]
  mul_smul c d x := by change wScale (c*d) x = _; ext <;> simp [wScale, _root_.mul_assoc]
  one_smul x := by change wScale 1 x = _; ext <;> simp [wScale]

private theorem wMulComm (x y : W) : wMul x y = wMul y x := by
  ext <;> simp only [wMul] <;> ring

private abbrev wAlg : KAlg two where
  mod := wMod
  one := wOne
  mul := wMul
  mul_assoc x y z := by ext <;> simp only [wMul] <;> ring
  one_mul x := by ext <;> simp [wMul, wOne]
  mul_one x := by erw [wMulComm]; ext <;> simp [wMul, wOne]
  left_distrib x y z := by change wMul x (wAdd y z) = _; ext <;> simp only [wMul, wAdd, wMod] <;> ring
  right_distrib x y z := by change wMul (wAdd x y) z = _; ext <;> simp only [wMul, wAdd, wMod] <;> ring
  smul_mul_assoc c x y := by change wMul (wScale c x) y = _; ext <;> simp only [wMul, wScale, wMod] <;> ring
  mul_smul_comm c x y := by change wMul x (wScale c y) = _; ext <;> simp only [wMul, wScale, wMod] <;> ring

private abbrev wTensor := tensorKMod wMod wMod
private abbrev wPure := @tmul two wMod wMod
private def wE : wTensor.Carrier := wPure wOne wOne
private def wG : wTensor.Carrier := wPure wGen wGen

private def wComul (x : W) : wTensor.Carrier :=
  wTensor.add (wTensor.smul x.1 wE) (wTensor.smul x.2 wG)

private theorem wComul_one : wComul wOne = wE := by
  change wTensor.add (wTensor.smul two.one wE) (wTensor.smul two.zero wG) = _
  erw [wTensor.one_smul, smul_zero_scalar wTensor, add_zero wTensor]

private theorem wComul_add (x y : W) : wComul (wAdd x y) = wTensor.add (wComul x) (wComul y) := by
  change wTensor.add (wTensor.smul (two.add x.1 y.1) wE) (wTensor.smul (two.add x.2 y.2) wG) = _
  erw [wTensor.add_smul, wTensor.add_smul, add_four wTensor]
  rfl

private theorem wComul_smul (c : F) (x : W) : wComul (wScale c x) = wTensor.smul c (wComul x) := by
  change wTensor.add (wTensor.smul (two.mul c x.1) wE) (wTensor.smul (two.mul c x.2) wG) = _
  erw [wTensor.mul_smul, wTensor.mul_smul]
  exact (wTensor.smul_add c _ _).symm

private theorem wComul_mul (x y : W) : wComul (wMul x y) =
    tensorAlgMul wAlg (wComul x) (wComul y) := by
  have hEE : tensorAlgMul wAlg wE wE = wE := by
    unfold wE
    erw [algMul_pure, wAlg.one_mul]
  have hEG : tensorAlgMul wAlg wE wG = wG := by
    unfold wE wG
    erw [algMul_pure, wAlg.one_mul]
  have hGE : tensorAlgMul wAlg wG wE = wG := by
    unfold wE wG
    erw [algMul_pure, wAlg.mul_one]
  have hGG : tensorAlgMul wAlg wG wG = wE := by
    unfold wE wG
    erw [algMul_pure]
    have h : wAlg.mul wGen wGen = wOne := by ext <;> simp [wAlg, wMul, wGen, wOne]
    erw [h]
  change wTensor.add (wTensor.smul (two.add (two.mul x.1 y.1) (two.mul x.2 y.2)) wE)
    (wTensor.smul (two.add (two.mul x.1 y.2) (two.mul x.2 y.1)) wG) = _
  unfold wComul
  change _ = tensorAlgMul wAlg
    ((tensorKMod wAlg.mod wAlg.mod).add _ _) ((tensorKMod wAlg.mod wAlg.mod).add _ _)
  erw [algMul_add_left wAlg, algMul_add_right wAlg, algMul_add_right wAlg]
  repeat first | erw [algMul_smul_left wAlg] | erw [algMul_smul_right wAlg]
  simp only [hEE, hEG, hGE, hGG, ← wTensor.mul_smul, wTensor.add_smul]
  letI : Std.Associative wTensor.add := ⟨wTensor.add_assoc⟩
  letI : Std.Commutative wTensor.add := ⟨wTensor.add_comm⟩
  ac_rfl

private theorem wComul_eval {M : KMod two} (f : KHom wTensor M) (x : W) :
    f.toFun (wComul x) = M.add (M.smul x.1 (f.toFun wE)) (M.smul x.2 (f.toFun wG)) := by
  unfold wComul
  erw [f.map_add, f.map_smul, f.map_smul]

private theorem wComul_counit (f : KHom wTensor wMod) (hE : f.toFun wE = wOne)
    (hG : f.toFun wG = wGen) (x : W) : f.toFun (wComul x) = x := by
  erw [wComul_eval, hE, hG]
  ext <;> simp [wMod, wAdd, wScale, wOne, wGen]

private theorem wComul_antipode (f : KHom wTensor wMod) (hE : f.toFun wE = wOne)
    (hG : f.toFun wG = wOne) (x : W) : f.toFun (wComul x) = wScale (wCounit x) wOne := by
  erw [wComul_eval, hE, hG]
  ext <;> simp [wMod, wAdd, wScale, wOne, wCounit]

private def wHopf : HopfAlg two where
  alg := wAlg
  counit := wCounit
  counit_one := by change wCounit wOne = (1 : F); simp [wCounit, wOne]
  counit_add x y := by change wCounit (wAdd x y) = wCounit x + wCounit y; simp only [wCounit,wAdd]; ring
  counit_mul x y := by change wCounit (wMul x y) = wCounit x * wCounit y; simp only [wCounit,wMul]; ring
  counit_smul c x := by change wCounit (wScale c x) = c * wCounit x; simp only [wCounit,wScale]; ring
  comul := wComul
  comul_one := wComul_one
  comul_add := wComul_add
  comul_mul := wComul_mul
  comul_smul := wComul_smul
  counit_comul_left x := by
    apply wComul_counit _ _ _ x
    · change wScale (wCounit wOne) wOne = _
      ext <;> simp [wScale, wCounit, wOne]
    · change wScale (wCounit wGen) wGen = _
      ext <;> simp [wScale, wCounit, wGen]
  counit_comul_right x := by
    apply wComul_counit _ _ _ x
    · change wScale (wCounit wOne) wOne = _
      ext <;> simp [wScale, wCounit, wOne]
    · change wScale (wCounit wGen) wGen = _
      ext <;> simp [wScale, wCounit, wGen]
  antipode := id
  antipode_add _ _ := rfl
  antipode_smul _ _ := rfl
  antipode_left x := by
    apply wComul_antipode _ _ _ x
    · change wMul wOne wOne = _
      ext <;> simp [wMul, wOne]
    · change wMul wGen wGen = _
      ext <;> simp [wMul, wGen, wOne]
  antipode_right x := by
    apply wComul_antipode _ _ _ x
    · change wMul wOne wOne = _
      ext <;> simp [wMul, wOne]
    · change wMul wGen wGen = _
      ext <;> simp [wMul, wGen, wOne]

private abbrev wReg : RMod wHopf where
  mod := wMod
  act := wMul
  act_add := wAlg.left_distrib
  add_act := wAlg.right_distrib
  mul_act := wAlg.mul_assoc
  one_act := wAlg.one_mul
  smul_act := wAlg.smul_mul_assoc
  act_smul r c x := wAlg.mul_smul_comm c r x

private def wOrbit (M : RMod wHopf) (x : M.mod.Carrier) : RHom wReg M :=
  ⟨orbitKH M x, fun _ _ => (M.mul_act _ _ x)⟩

private theorem wOrbit_one (M : RMod wHopf) (x : M.mod.Carrier) :
    (wOrbit M x).hom.toFun wOne = x := M.one_act x

private theorem wDouble (a : F) : a + a = 0 := by
  erw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

private theorem wCancel (a b : F) : b + (a + b) = a := by
  calc
    b + (a + b) = a + (b + b) := by ring
    _ = a := by erw [wDouble, _root_.add_zero]

private def wDiff (x : W) : W := (wCounit x, wCounit x)

private def wD : RHom wReg wReg where
  hom :=
    ⟨wDiff, fun x y => by
        change wDiff (wAdd x y) = wAdd (wDiff x) (wDiff y)
        apply Prod.ext <;> simp only [wDiff, wAdd, wCounit] <;> ring,
      fun c x => by
        change wDiff (wScale c x) = wScale c (wDiff x)
        apply Prod.ext <;> simp only [wDiff, wScale, wCounit] <;> ring⟩
  map_act r x := by
    change wDiff (wMul r x) = wMul r (wDiff x)
    apply Prod.ext <;> simp only [wDiff, wMul, wCounit] <;> ring

private def wAug : RHom wReg (trivialMod wHopf) where
  hom := ⟨wCounit, wHopf.counit_add, wHopf.counit_smul⟩
  map_act := wHopf.counit_mul

private def wEta : KHom (trivialMod wHopf).mod wMod where
  toFun c := (c, 0)
  map_add _ _ := rfl
  map_smul c _ := Prod.ext rfl (mul_zero (c : F)).symm

private def wS : KHom wMod wMod where
  toFun x := (x.2, 0)
  map_add _ _ := rfl
  map_smul c x := by
    change (c*x.2, (0 : F)) = (c*x.2, c*0)
    erw [mul_zero]

private theorem wFreeUniq {M : RMod wHopf} (g h : RHom wReg M)
    (e : g.hom.toFun wOne = h.hom.toFun wOne) (x : W) :
    g.hom.toFun x = h.hom.toFun x := by
  have he : wReg.act x wOne = x := wAlg.mul_one x
  calc
    g.hom.toFun x = M.act x (g.hom.toFun wOne) := (congrArg g.hom.toFun he).symm.trans (g.map_act x wOne)
    _ = M.act x (h.hom.toFun wOne) := congrArg (M.act x) e
    _ = h.hom.toFun x := (h.map_act x wOne).symm.trans (congrArg h.hom.toFun he)

private def wRes : FreeRRes wHopf where
  C _ := wReg
  d _ := wD
  d_sq _ x := by
    change wDiff (wDiff x) = wZero
    exact Prod.ext (wDouble (wCounit x)) (wDouble (wCounit x))
  aug := wAug
  aug_d x := wDouble (wCounit x)
  Basis _ := Unit
  basis _ _ := wOne
  freeLift f := wOrbit _ (f ())
  freeLift_basis f b := by cases b; exact wOrbit_one _ _
  freeLift_uniq g h e x := wFreeUniq g h (e ()) x
  eta := wEta
  aug_eta c := by change c + (0 : F) = c; exact _root_.add_zero c
  s _ := wS
  contract_zero x := by
    change wAdd (wDiff (x.2, 0)) (wCounit x, 0) = x
    simp only [wAdd, wDiff, wCounit, _root_.add_zero]
    exact Prod.ext (wCancel x.1 x.2) rfl
  contract_succ _ x := by
    change wAdd (wDiff (x.2, 0)) (wCounit x, 0) = x
    simp only [wAdd, wDiff, wCounit, _root_.add_zero]
    exact Prod.ext (wCancel x.1 x.2) rfl

private theorem two_add_self (M : KMod two) (v : M.Carrier) : M.add v v = M.zero := by
  have h := M.add_smul two.one two.one v
  erw [M.one_smul, show two.add two.one two.one = two.zero from rfl, smul_zero_scalar M] at h
  exact h.symm

private theorem two_neg (M : KMod two) (v : M.Carrier) : M.neg v = v := by
  calc
    M.neg v = M.add (M.neg v) (M.add v v) := by erw [two_add_self M, add_zero M]
    _ = v := by erw [← M.add_assoc, M.add_left_neg, M.zero_add]

private theorem two_sign (M : KMod two) (p : Nat) (v : M.Carrier) : signSmul M p v = v := by
  unfold signSmul
  split
  · rfl
  · exact two_neg M v

private def wPow (p : Nat) : W := if p % 2 = 0 then wOne else wGen

private theorem wMulOne (x : W) : wMul wOne x = x := wAlg.one_mul x
private theorem wOneMul (x : W) : wMul x wOne = x := wAlg.mul_one x

private theorem wPow_succ (p : Nat) : wMul wGen (wPow p) = wPow (p+1) := by
  have h : (p+1) % 2 = 0 ↔ ¬ p % 2 = 0 := by omega
  by_cases hp : p % 2 = 0
  · simp [wPow, h, hp, wOneMul]
  · simp only [wPow, h, hp, if_false, not_false_eq_true, if_true]
    ext <;> simp [wMul, wGen, wOne]

private theorem wDiff_split (x : W) : wDiff x = wAdd x (wMul wGen x) := by
  ext <;> simp [wDiff, wCounit, wAdd, wMul, wGen, _root_.add_comm]

private theorem wDiff_comul : wComul (wDiff wOne) = wTensor.add wE wG := by
  change wTensor.add (wTensor.smul two.one wE) (wTensor.smul two.one wG) = _
  erw [wTensor.one_smul, wTensor.one_smul]

private theorem wDiagActDiff (p : Nat) :
    (tensorRMod wReg wReg).act (wDiff wOne) (wPure wOne (wPow p)) =
      wTensor.add (wPure wOne (wPow p)) (wPure wGen (wPow (p+1))) := by
  change (pairActHom wReg wReg wOne (wPow p)).toFun (wComul (wDiff wOne)) = _
  erw [wDiff_comul]
  erw [(pairActHom wReg wReg wOne (wPow p)).map_add]
  change wTensor.add (wPure (wMul wOne wOne) (wMul wOne (wPow p)))
    (wPure (wMul wGen wOne) (wMul wGen (wPow p))) = _
  erw [wMulOne, wMulOne, wOneMul, wPow_succ]

private theorem wDiff_diag (p : Nat) :
    wTensor.add (wPure (wDiff wOne) (wPow (p+1)))
      (signSmul wTensor p (wPure wOne (wDiff (wPow p)))) =
      (tensorRMod wReg wReg).act (wDiff wOne) (wPure wOne (wPow p)) := by
  erw [two_sign, wDiagActDiff]
  have h₁ : wPure (wDiff wOne) (wPow (p+1)) =
      wTensor.add (wPure wOne (wPow (p+1))) (wPure wGen (wPow (p+1))) :=
    Quot.sound (@TensorRel.tmul_add_left two wMod wMod wOne wGen (wPow (p+1)))
  have h₂ : wPure wOne (wDiff (wPow p)) =
      wTensor.add (wPure wOne (wPow (p+1))) (wPure wOne (wPow p)) := by
    erw [wDiff_split, wPow_succ, wTensor.add_comm]
    exact Quot.sound (.tmul_add_right _ _ _)
  erw [h₁, h₂, add_four wTensor, two_add_self wTensor, wTensor.zero_add, wTensor.add_comm]

-- In bidegree (p,q) the diagonal sends the free generator to 1 tensor g^p.
private def wDiagInput (n : Nat) : (U wRes n).Carrier :=
  fun p => wPure wOne (wPow p.val)

private def wDiagMap (n : Nat) : RHom (wRes.C n) (tensorComplexObj wRes n) :=
  wOrbit _ (wDiagInput n)

private def wDiag : DiagApprox wRes where
  chain :=
    { map := wDiagMap
      comm := fun n x => by
        apply wFreeUniq (RHom.comp (tensorComplexDiff wRes n) (wDiagMap (n+1)))
          (RHom.comp (wDiagMap n) (wRes.d n)) _ x
        change (D wRes n).toFun ((wOrbit _ (wDiagInput (n+1))).hom.toFun wOne) =
          (wDiagMap n).hom.toFun ((wRes.d n).hom.toFun wOne)
        erw [wOrbit_one]
        funext p
        exact wDiff_diag p.val }
  aug_comm x := by
    apply wFreeUniq (RHom.comp (tensorAug wRes) (wDiagMap 0)) wAug _ x
    change (tensorAug wRes).hom.toFun ((wOrbit _ (wDiagInput 0)).hom.toFun wOne) = wAug.hom.toFun wOne
    erw [wOrbit_one]
    rfl

private def wX : Cochain wRes 1 := wAug

private theorem wCycle : IsCocycle wX := wRes.aug_d

private theorem wCupAtOne : (cupProd wDiag wX wX).hom.toFun wOne = two.one := by
  change (kunnethProd wX wX).hom.toFun ((wOrbit _ (wDiagInput 2)).hom.toFun wOne) = _
  erw [wOrbit_one, kp_get]
  rfl

private theorem wCobAtOne {n : Nat} (a : Cochain wRes n) :
    (coboundary a).hom.toFun wOne = two.zero := by
  have h := a.map_act (wDiff wOne) wOne
  let v : F := a.hom.toFun wOne
  change a.hom.toFun (wMul (wDiff wOne) wOne) = 0 * v at h
  erw [wOneMul, zero_mul] at h
  exact h

private theorem wCohomAtOne {a b : Cochain wRes 2} (h : Cohomologous wRes a b) :
    a.hom.toFun wOne = b.hom.toFun wOne := by
  obtain ⟨u, hu⟩ := h
  have h₀ := (hu wOne).trans (wCobAtOne u)
  let av : F := a.hom.toFun wOne
  let bv : F := b.hom.toFun wOne
  change av + -bv = 0 at h₀
  change av = bv
  exact sub_eq_zero.mp (show av - bv = 0 by simpa only [sub_eq_add_neg] using h₀)

private theorem wCupNotBoundary : ¬ IsCoboundary wRes (cupProd wDiag wX wX) := by
  rintro ⟨u, hu⟩
  exact (one_ne_zero : (1 : F) ≠ 0) (wCupAtOne.symm.trans ((hu wOne).trans (wCobAtOne u)))

private def wBad : TensorChainMap wRes where
  map n := rzero (wRes.C n) (tensorComplexObj wRes n)
  comm n _ := hzero (D wRes n)

private theorem wBadComparison (L : YonedaLift wRes wX) :
    ¬ Cohomologous wRes (RHom.comp (kunnethProd wX wX) (wBad.map (1+1))) (yonedaProd wX L) := by
  intro h
  have hg := wCohomAtOne (cup_yoneda wDiag wX wCycle wCycle L)
  have hb := wCohomAtOne h
  have hz : (RHom.comp (kunnethProd wX wX) (wBad.map (1+1))).hom.toFun wOne = two.zero :=
    hzero (kunnethProd wX wX).hom
  exact (one_ne_zero : (1 : F) ≠ 0) (wCupAtOne.symm.trans (hg.trans (hb.symm.trans hz)))

end OMA.Mo104048

open OMA.Mo104048

theorem OMA.solution : type_of% @OMA.S_mo_104048.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R res
    exact ⟨fun _ _ a b t => leibniz a b t, diag_exists res, diag_homotopy⟩
  · intro K R res Δ Δ' p q a a' b b' ha ha' hb hb' hea heb
    exact ⟨cup_cycle Δ a b ha hb,
      cohom_trans (cup_cohom_left Δ b' hea hb') (cup_cohom_right Δ a heb ha),
      cup_diag Δ Δ' a b ha hb, lift_exists b hb, fun L => cup_yoneda Δ a ha hb L⟩
  · exact ⟨two, wHopf, wRes, wDiag, wX, wCycle, wCupNotBoundary⟩
  · exact ⟨two, wHopf, wRes, wX, wBad, wCycle, wBadComparison⟩
