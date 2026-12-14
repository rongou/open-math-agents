import OMAStatements.S_mo_146728
import Mathlib

open OMA.S_mo_146728

namespace OMA.P_mo_146728


noncomputable abbrev fld (k : KField) : Field k.Carrier := by
  classical
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  letI : Inv k.Carrier := ⟨fun a => if a = k.zero then k.zero else k.inv a⟩
  exact Field.ofMinimalAxioms _ k.add_assoc k.zero_add k.add_left_neg k.mul_assoc
    k.mul_comm k.one_mul (fun a h => by change k.mul a (if a = k.zero then k.zero else k.inv a) = k.one; rw [if_neg (show a ≠ k.zero from h)]; exact k.mul_inv_cancel a h)
    (by change (if k.zero = k.zero then k.zero else k.inv k.zero) = k.zero; simp)
    k.left_distrib ⟨k.zero, k.one, k.zero_ne_one⟩

variable {k : KField}

lemma cancel {V : KVec k} {a : V.Carrier} (h : V.add a a = a) : a = V.zero := by
  have hh := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at hh
  exact hh

@[local simp] lemma zs (V : KVec k) (v : V.Carrier) : V.smul k.zero v = V.zero :=
  cancel (by rw [← V.add_smul, k.zero_add])

@[local simp] lemma sz (V : KVec k) (r : k.Carrier) : V.smul r V.zero = V.zero :=
  cancel (by rw [← V.smul_add, V.zero_add])

@[local simp] lemma hz {V W : KVec k} (f : KHom V W) : f.toFun V.zero = W.zero :=
  cancel (by rw [← f.map_add, V.zero_add])

lemma extH {V W : KVec k} {f g : KHom V W}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g
  congr
  exact funext h

lemma extK {M N : KronRep k} {f g : KronHom M N}
    (h1 : ∀ v, f.f1.toFun v = g.f1.toFun v)
    (h0 : ∀ v, f.f0.toFun v = g.f0.toFun v) : f = g := by
  cases f; cases g
  have a := extH h1
  have b := extH h0
  cases a; cases b; rfl

lemma eval {V : KVec k} (f : KHom (kVecOne k) V) (r : k.Carrier) :
    f.toFun r = V.smul r (f.toFun k.one) := by
  have h := f.map_smul r k.one
  change f.toFun (k.mul r k.one) = _ at h
  simpa only [k.mul_one] using h

def fromOne (V : KVec k) (v : V.Carrier) : KHom (kVecOne k) V where
  toFun := fun r => V.smul r v
  map_add := fun r s => V.add_smul r s v
  map_smul := fun r s => V.mul_smul r s v

def mk0 (M : KronRep k) (v : M.V0.Carrier) : KronHom (repO k) M where
  f1 := ⟨fun _ => M.V1.zero, fun _ _ => (M.V1.zero_add _).symm, fun r _ => (sz _ r).symm⟩
  f0 := fromOne M.V0 v
  comm_alpha := fun _ => by change M.V0.smul k.zero v = M.alpha.toFun M.V1.zero; simp
  comm_beta := fun _ => by change M.V0.smul k.zero v = M.beta.toFun M.V1.zero; simp

def mk1 (M : KronRep k) (v : M.V1.Carrier) : KronHom (repO1 k) M where
  f1 := fromOne M.V1 v
  f0 := {
    toFun := fun p => M.V0.add (M.V0.smul p.1 (M.alpha.toFun v)) (M.V0.smul p.2 (M.beta.toFun v))
    map_add := fun p q => by
      dsimp only [repO1, kVecTwo]
      rw [M.V0.add_smul, M.V0.add_smul]
      rw [M.V0.add_assoc, ← M.V0.add_assoc (M.V0.smul q.1 _) _ _, M.V0.add_comm (M.V0.smul q.1 _) _, M.V0.add_assoc, ← M.V0.add_assoc]
    map_smul := fun r p => by
      dsimp only [repO1, kVecTwo]
      rw [M.V0.mul_smul, M.V0.mul_smul, M.V0.smul_add] }
  comm_alpha := fun r => by
    change M.V0.add (M.V0.smul r (M.alpha.toFun v)) (M.V0.smul k.zero (M.beta.toFun v)) = M.alpha.toFun (M.V1.smul r v)
    rw [zs, M.V0.add_zero, M.alpha.map_smul]
  comm_beta := fun r => by
    change M.V0.add (M.V0.smul k.zero (M.alpha.toFun v)) (M.V0.smul r (M.beta.toFun v)) = M.beta.toFun (M.V1.smul r v)
    rw [zs, M.V0.zero_add, M.beta.map_smul]

lemma e0 {M : KronRep k} {f g : KronHom (repO k) M}
    (h : f.f0.toFun k.one = g.f0.toFun k.one) : f = g := by
  apply extK
  · intro r; cases r; exact (hz f.f1).trans (hz g.f1).symm
  · intro r; rw [eval f.f0, eval g.f0, h]

lemma e1 {M : KronRep k} {f g : KronHom (repO1 k) M}
    (h : f.f1.toFun k.one = g.f1.toFun k.one) : f = g := by
  have h1 (r : k.Carrier) : f.f1.toFun r = g.f1.toFun r := by rw [eval f.f1, eval g.f1, h]
  apply extK h1
  intro p
  have hp : (repO1 k).V0.add ((repO1 k).alpha.toFun p.1) ((repO1 k).beta.toFun p.2) = p := by
    change (k.add p.1 k.zero, k.add k.zero p.2) = p
    rw [k.add_zero, k.zero_add]
  conv_lhs => rw [← hp, f.f0.map_add, f.comm_alpha, f.comm_beta, h1, h1]
  rw [← g.comm_alpha, ← g.comm_beta, ← g.f0.map_add, hp]

@[local simp] lemma m0 (M : KronRep k) (v : M.V0.Carrier) : (mk0 M v).f0.toFun k.one = v := M.V0.one_smul v
@[local simp] lemma m1 (M : KronRep k) (v : M.V1.Carrier) : (mk1 M v).f1.toFun k.one = v := M.V1.one_smul v

def eq0 (M : KronRep k) : Equiv (KronHom (repO k) M) M.V0.Carrier :=
  ⟨fun f => f.f0.toFun k.one, mk0 M, fun f => e0 (m0 _ _), m0 M⟩
def eq1 (M : KronRep k) : Equiv (KronHom (repO1 k) M) M.V1.Carrier :=
  ⟨fun f => f.f1.toFun k.one, mk1 M, fun f => e1 (m1 _ _), m1 M⟩

lemma nonzero0 (M : KronRep k) (v : M.V0.Carrier) (h : v ≠ M.V0.zero) :
    mk0 M v ≠ kronZeroHom (repO k) M := by
  intro e; apply h
  exact (m0 M v).symm.trans (congrArg (fun f : KronHom (repO k) M => f.f0.toFun k.one) e)

lemma nonzero1 (M : KronRep k) (v : M.V1.Carrier) (h : v ≠ M.V1.zero) :
    mk1 M v ≠ kronZeroHom (repO1 k) M := by
  intro e; apply h
  exact (m1 M v).symm.trans (congrArg (fun f : KronHom (repO1 k) M => f.f1.toFun k.one) e)

lemma exactSky (x : P1Point k) : IsShortExact (skyIncl k x) (skyProj k x) := by
  letI := fld k
  obtain ⟨a,b,hn⟩ := x
  change _ ∧ (∀ (u v : k.Carrier), (-b * u, a * u) = (-b * v, a * v) → u = v) ∧ _ ∧
    (∀ z : k.Carrier, ∃ p : k.Carrier × k.Carrier, a * p.1 + b * p.2 = z) ∧ _ ∧
    (∀ p : k.Carrier × k.Carrier, a * p.1 + b * p.2 = 0 ↔ ∃ t : k.Carrier, (-b*t,a*t) = p)
  refine ⟨fun u v _ => Subsingleton.elim u v, ?_, fun z => ⟨z,rfl⟩, ?_, ?_, ?_⟩
  · intro u v h
    rcases hn with ha|hb
    · exact mul_left_cancel₀ ha (congrArg Prod.snd h)
    · exact mul_left_cancel₀ (neg_ne_zero.mpr hb) (congrArg Prod.fst h)
  · intro z
    rcases hn with ha|hb
    · exact ⟨(a⁻¹*z,0), by change a * (a⁻¹ * z) + b * 0 = z; rw [mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]⟩
    · exact ⟨(0,b⁻¹*z), by change a * 0 + b * (b⁻¹ * z) = z; rw [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
  · intro y; change y = k.zero ↔ ∃ _ : Unit, k.zero = y
    exact ⟨fun h => ⟨(),h.symm⟩, fun ⟨_,h⟩ => h.symm⟩
  · rintro ⟨u,v⟩
    constructor
    · intro h
      rcases hn with ha|hb
      · refine ⟨a⁻¹*v, Prod.ext ?_ (by change a * (a⁻¹ * v) = v; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])⟩
        apply mul_left_cancel₀ ha
        change a * u + b * v = 0 at h
        calc
          a * (-b * (a⁻¹ * v)) = -(a * a⁻¹) * (b*v) := by ring
          _ = a*u := by rw [mul_inv_cancel₀ ha, neg_mul, one_mul]; linear_combination -h
      · refine ⟨-(b⁻¹*u), Prod.ext (by change -b * -(b⁻¹ * u) = u; rw [neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]) ?_⟩
        apply mul_left_cancel₀ hb
        change a * u + b * v = 0 at h
        calc
          b * (a * -(b⁻¹ * u)) = -(b * b⁻¹) * (a*u) := by ring
          _ = b*v := by rw [mul_inv_cancel₀ hb, neg_mul, one_mul]; linear_combination -h
    · rintro ⟨t,ht⟩
      cases ht
      ring

lemma skyHom (x y : P1Point k) :
    (∃ f : KronHom (repSkyscraper k x) (repSkyscraper k y), f ≠ kronZeroHom _ _) ↔ P1Eq x y := by
  letI := fld k
  change _ ↔ x.a * y.b = x.b * y.a
  constructor
  · rintro ⟨f,hf⟩
    let u := f.f1.toFun k.one
    let v := f.f0.toFun k.one
    have ha := f.comm_alpha k.one
    have hb := f.comm_beta k.one
    change f.f0.toFun (k.mul x.a k.one) = k.mul y.a u at ha
    change f.f0.toFun (k.mul x.b k.one) = k.mul y.b u at hb
    rw [k.mul_one, eval] at ha hb
    change x.a * v = y.a * u at ha
    change x.b * v = y.b * u at hb
    have hu : u ≠ 0 := by
      intro hu
      have hv : v = 0 := by
        rw [hu,mul_zero] at ha hb
        rcases x.nonZero with h|h
        · exact (mul_eq_zero.mp ha).resolve_left h
        · exact (mul_eq_zero.mp hb).resolve_left h
      apply hf
      apply extK
      · intro r; rw [eval]; change r * u = 0; rw [hu,mul_zero]
      · intro r; rw [eval]; change r * v = 0; rw [hv,mul_zero]
    apply mul_right_cancel₀ hu
    linear_combination x.b * ha - x.a * hb
  · intro h
    have hex : ∃ v : k.Carrier, x.a * v = y.a ∧ x.b * v = y.b := by
      rcases x.nonZero with ha|hb
      · refine ⟨x.a⁻¹*y.a, by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul], ?_⟩
        apply mul_left_cancel₀ ha
        calc
          x.a * (x.b * (x.a⁻¹ * y.a)) = x.b * ((x.a * x.a⁻¹) * y.a) := by ring
          _ = x.b * y.a := by rw [mul_inv_cancel₀ ha, one_mul]
          _ = x.a * y.b := h.symm
      · refine ⟨x.b⁻¹*y.b, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
        apply mul_left_cancel₀ hb
        calc
          x.b * (x.a * (x.b⁻¹ * y.b)) = x.a * ((x.b * x.b⁻¹) * y.b) := by ring
          _ = x.a * y.b := by rw [mul_inv_cancel₀ hb, one_mul]
          _ = x.b * y.a := h
    obtain ⟨v,ha,hb⟩ := hex
    let f : KronHom (repSkyscraper k x) (repSkyscraper k y) :=
      { f1 := fromOne _ k.one
        f0 := fromOne _ v
        comm_alpha := fun r => by change (x.a * r) * v = y.a * (r * 1); rw [mul_one, mul_right_comm,ha]
        comm_beta := fun r => by change (x.b * r) * v = y.b * (r * 1); rw [mul_one, mul_right_comm,hb] }
    refine ⟨f, fun he => k.zero_ne_one ?_⟩
    have hh := congrArg (fun g : KronHom (repSkyscraper k x) (repSkyscraper k y) => g.f1.toFun k.one) he
    change (1 : k.Carrier) * 1 = 0 at hh
    simpa using hh.symm

lemma valIncl (x y : P1Point k) (f : KronHom (repO1 k) (repSkyscraper k y)) :
    letI := fld k
    (kronComp f (skyIncl k x)).f0.toFun k.one =
      (x.a * y.b - x.b * y.a) * f.f1.toFun k.one := by
  letI := fld k
  have he : mk1 (repSkyscraper k y) (f.f1.toFun k.one) = f := e1 (m1 _ _)
  conv_lhs => rw [← he]
  change (-x.b * 1) * (y.a * f.f1.toFun k.one) + (x.a * 1) * (y.b * f.f1.toFun k.one) = _
  ring

lemma surjIncl (x y : P1Point k) :
    Function.Surjective (fun f : KronHom (repO1 k) (repSkyscraper k y) => kronComp f (skyIncl k x)) ↔ ¬ P1Eq x y := by
  letI := fld k
  change _ ↔ x.a * y.b ≠ x.b * y.a
  constructor
  · intro h he
    obtain ⟨f,hf⟩ := h (mk0 (repSkyscraper k y) k.one)
    have hh := congrArg (fun g : KronHom (repO k) (repSkyscraper k y) => g.f0.toFun k.one) hf
    rw [valIncl, m0, he, sub_self, zero_mul] at hh
    exact k.zero_ne_one hh
  · intro h g
    let d := x.a * y.b - x.b * y.a
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    refine ⟨mk1 _ (d⁻¹ * g.f0.toFun k.one), e0 ?_⟩
    rw [valIncl, m1]
    change d * (d⁻¹ * g.f0.toFun k.one) = _
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

lemma injIncl (x y : P1Point k) (h : ¬ P1Eq x y) :
    Function.Injective (fun f : KronHom (repO1 k) (repSkyscraper k y) => kronComp f (skyIncl k x)) := by
  letI := fld k
  intro f g he
  apply e1
  have hh := congrArg (fun g : KronHom (repO k) (repSkyscraper k y) => g.f0.toFun k.one) he
  rw [valIncl, valIncl] at hh
  exact mul_left_cancel₀ (sub_ne_zero.mpr h) hh

noncomputable abbrev kk : KField where
  Carrier := ZMod 3
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

end OMA.P_mo_146728

open OMA.P_mo_146728

theorem OMA.solution : type_of% @OMA.S_mo_146728.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun M => ⟨eq1 M⟩, ?_, fun f => e1 (Subsingleton.elim _ _), ⟨eq0 (repO1 k)⟩⟩
    intro L E i q h
    obtain ⟨v,hv⟩ := h.2.2.1 k.one
    refine ⟨mk1 E v, e1 ?_⟩
    change q.f1.toFun ((mk1 E v).f1.toFun k.one) = k.one
    rw [m1,hv]
  · intro k x
    refine ⟨exactSky x, ?_, ?_⟩
    · intro f g h
      apply e1
      exact congrArg (fun f : KronHom (repO1 k) (repSkyscraper k x) => f.f1.toFun k.one) h
    · intro g
      refine ⟨mk1 _ (g.f1.toFun k.one), e1 ?_⟩
      change (mk1 (repO1 k) (g.f1.toFun k.one)).f1.toFun k.one = _
      rw [m1]
  · intro k x y
    exact ⟨⟨_, nonzero1 _ k.one k.zero_ne_one.symm⟩, ⟨_, nonzero0 _ k.one k.zero_ne_one.symm⟩,
      skyHom x y, surjIncl x y⟩
  · let x : P1Point kk := ⟨1,0,Or.inl (by decide)⟩
    let y : P1Point kk := ⟨0,1,Or.inr (by decide)⟩
    have hn : ¬ P1Eq x y := by change (1 : ZMod 3) * 1 ≠ 0 * 0; decide
    refine ⟨kk,x,y,hn,?_,⟨injIncl x y hn,(surjIncl x y).2 hn⟩,⟨_,nonzero1 _ kk.one kk.zero_ne_one.symm⟩,
      ⟨_,nonzero0 _ kk.one kk.zero_ne_one.symm⟩, mk0 _ (1,0), mk0 _ (0,1), ?_, ?_, ?_⟩
    · intro f
      by_contra h
      exact hn ((skyHom x y).1 ⟨f,h⟩)
    · exact nonzero0 _ _ (by decide)
    · exact nonzero0 _ _ (by decide)
    · intro h
      have hh := congrArg (fun g : KronHom (repO kk) (repO1 kk) => g.f0.toFun kk.one) h
      rw [m0,m0] at hh
      exact (by decide : ((1,0) : ZMod 3 × ZMod 3) ≠ (0,1)) hh
