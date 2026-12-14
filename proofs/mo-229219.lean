import OMAStatements.S_mo_229219
import Mathlib

-- Problem: mo-229219
-- Upstream: https://mathoverflow.net/questions/229219
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_229219
open OMA.S_mo_229219
open scoped commutatorElement

theorem normalCentral (G : Type*) [Group G] : (centralAut G).Normal := by
  constructor
  intro a ha b x
  change b (a (b⁻¹ x)) * x⁻¹ ∈ Subgroup.center G
  have h := ha (b⁻¹ x)
  change a (b⁻¹ x) * (b⁻¹ x)⁻¹ ∈ Subgroup.center G at h
  rw [Subgroup.mem_center_iff] at h ⊢
  intro y
  have h' := congrArg b (h (b⁻¹ y))
  simpa only [map_mul, map_inv, MulAut.apply_inv_self] using h'

def delta {G : Type*} [Group G] (a : MulAut G) (ha : a ∈ centralAut G) : G →* G where
  toFun x := a x * x⁻¹
  map_one' := by simp
  map_mul' x y := by
    have hc := Subgroup.mem_center_iff.mp (ha y) x⁻¹
    change a (x * y) * (x * y)⁻¹ = (a x * x⁻¹) * (a y * y⁻¹)
    simp only [map_mul, mul_inv_rev, mul_assoc]
    rw [← mul_assoc (a y) (y⁻¹) (x⁻¹), ← hc]

theorem fixedCommutator {G : Type*} [Group G] (a : MulAut G) (ha : a ∈ centralAut G)
    (x : G) (hx : x ∈ commutator G) : a x = x := by
  have hk : commutator G ≤ (delta a ha).ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    change ⁅u, v⁆ ∈ (delta a ha).ker
    rw [MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp (ha v) (delta a ha u)
  have h := MonoidHom.mem_ker.mp (hk hx)
  change a x * x⁻¹ = 1 at h
  exact mul_inv_eq_one.mp h

theorem centralCommute {G : Type*} [Group G] (a b : MulAut G)
    (ha : a ∈ centralAut G) (hb : b ∈ centralAut G)
    (fa : ∀ z ∈ Subgroup.center G, a z = z)
    (fb : ∀ z ∈ Subgroup.center G, b z = z) : a * b = b * a := by
  apply MulEquiv.ext
  intro x
  have hax : a x = (a x * x⁻¹) * x := by group
  have hbx : b x = (b x * x⁻¹) * x := by group
  change a (b x) = b (a x)
  calc
    a (b x) = (b x * x⁻¹) * a x := by
      conv_lhs => rw [hbx, map_mul, fa _ (hb x)]
    _ = (b x * x⁻¹) * ((a x * x⁻¹) * x) := congrArg _ hax
    _ = (a x * x⁻¹) * ((b x * x⁻¹) * x) := by
      rw [← mul_assoc, Subgroup.mem_center_iff.mp (ha x), mul_assoc]
    _ = (a x * x⁻¹) * b x := congrArg _ hbx.symm
    _ = b (a x) := by
      conv_rhs => rw [hax, map_mul, fb _ (ha x)]

theorem classTwo {G : Type*} [Group G]
    (h : ∀ a b : MulAut G, a * b = b * a) : commutator G ≤ Subgroup.center G := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨u, v, rfl⟩
  change ⁅u, v⁆ ∈ Subgroup.center G
  have hc : MulAut.conj (⁅u, v⁆ : G) = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact h _ _
  rw [Subgroup.mem_center_iff]
  intro x
  have hx := congrArg (fun a : MulAut G => a x) hc
  change ⁅u, v⁆ * x * (⁅u, v⁆)⁻¹ = x at hx
  exact (mul_inv_eq_iff_eq_mul.mp hx).symm


def witEquiv : (Fin 2 × Fin 2 × Fin 2 × Fin 4 × Fin 2) ≃ Witness64 where
  toFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩
  invFun x := (x.x0,x.x1,x.x2,x.z0,x.z1)
  left_inv := by rintro ⟨_,_,_,_,_⟩; rfl
  right_inv := by rintro ⟨_,_,_,_,_⟩; rfl

local instance : Fintype Witness64 := Fintype.ofEquiv _ witEquiv

def A : Witness64 := ⟨1,0,0,0,0⟩
def B : Witness64 := ⟨0,1,0,0,0⟩
def C : Witness64 := ⟨0,0,1,0,0⟩

abbrev V := Fin 2 × Fin 2 × Fin 2

def proj (x : Witness64) : V := (x.x0,x.x1,x.x2)
def core (p : V) : Witness64 := ⟨p.1,p.2.1,p.2.2,0,0⟩
def zpart (x : Witness64) : Witness64 := ⟨0,0,0,x.z0,x.z1⟩

def P : Witness64 →* Multiplicative V where
  toFun x := Multiplicative.ofAdd (proj x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem zpart_comm (x y : Witness64) : zpart x * y = y * zpart x := by
  have h : ∀ a b c : Fin 2, cocycle0 0 0 a b c = 0 := by decide
  have h' : ∀ a b : Fin 2, cocycle0 a b 0 0 0 = 0 := by decide
  have h1 : ∀ a : Fin 2, cocycle1 0 0 0 a = 0 := by decide
  have h1' : ∀ a b c : Fin 2, cocycle1 a b c 0 = 0 := by decide
  change witnessMul (zpart x) y = witnessMul y (zpart x)
  simp [witnessMul, zpart, h, h', h1, h1', add_comm]

theorem decompose (x : Witness64) : x = core (proj x) * zpart x := by
  have h : ∀ a b : Fin 2, cocycle0 a b 0 0 0 = 0 := by decide
  have h' : ∀ a b c : Fin 2, cocycle1 a b c 0 = 0 := by decide
  change x = witnessMul (core (proj x)) (zpart x)
  cases x
  simp [witnessMul, core, proj, zpart, h, h']

theorem core_commutator (x y : Witness64) :
    ⁅x,y⁆ = ⁅core (proj x), core (proj y)⁆ := by
  have h₁ : ∀ w, Commute (zpart x) w := zpart_comm x
  have h₂ : ∀ w, Commute (zpart y) w := zpart_comm y
  calc
    ⁅x,y⁆ = ⁅core (proj x) * zpart x, core (proj y) * zpart y⁆ :=
      congrArg₂ (fun u v : Witness64 => ⁅u,v⁆) (decompose x) (decompose y)
    _ = _ := by
      rw [commutatorElement_mul_left_eq_conj_mul, (h₁ _).commutator_eq,
        mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
        (h₂ _).symm.commutator_eq, mul_one, mul_inv_cancel_right]

theorem normalForm (x : Witness64) :
    x = C ^ x.x2.val * B ^ x.x1.val * A ^ x.x0.val *
      (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val := by
  exact (by decide : ∀ x : Witness64, x = C ^ x.x2.val * B ^ x.x1.val *
    A ^ x.x0.val * (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val) x


theorem fourthCore (x : Witness64) : x ^ 4 = core (proj x) ^ 4 :=
  (by decide : ∀ x : Witness64, x ^ 4 = core (proj x) ^ 4) x

theorem squareZ1 (x : Witness64) : (x ^ 2).z1 = (core (proj x) ^ 2).z1 :=
  (by decide : ∀ x : Witness64, (x ^ 2).z1 = (core (proj x) ^ 2).z1) x

theorem fourthZ1 (x : Witness64) : (x ^ 4).z1 = 0 :=
  (by decide : ∀ x : Witness64, (x ^ 4).z1 = 0) x

theorem relAB : ⁅A,B⁆ = A ^ 4 := by decide
theorem relAC : ⁅A,C⁆ = C ^ 2 := by decide
theorem relBC : ⁅B,C⁆ = A ^ 4 * ⁅A,C⁆ := by decide
theorem relB : B ^ 2 = A ^ 4 := by decide
theorem relB4 : B ^ 4 = 1 := by decide
theorem relC4 : C ^ 4 = 1 := by decide

def coreConstraints (p q r : V) : Bool :=
  decide (core p ^ 4 ≠ 1) &&
  decide (core q ^ 4 = 1) &&
  decide (core r ^ 4 = 1) &&
  decide (⁅core p,core q⁆ = core p ^ 4) &&
  decide (⁅core q,core r⁆ = core p ^ 4 * ⁅core p,core r⁆) &&
  decide ((core q ^ 2).z1 = 0) &&
  decide ((core r ^ 2).z1 = (⁅core p,core r⁆).z1) &&
  decide (⁅core p,core r⁆ ≠ 1) &&
  decide (⁅core p,core r⁆ ≠ core p ^ 4)

theorem coreBoolTest (p q r : V) (h : coreConstraints p q r = true) :
    p = proj A ∧ q = proj B ∧ r = proj C := by
  revert h
  fin_cases p <;> fin_cases q <;> revert r <;> decide

theorem coreTest (p q r : V)
    (hp : core p ^ 4 ≠ 1)
    (hq : core q ^ 4 = 1)
    (hr : core r ^ 4 = 1)
    (hab : ⁅core p,core q⁆ = core p ^ 4)
    (hbc : ⁅core q,core r⁆ = core p ^ 4 * ⁅core p,core r⁆)
    (hb : (core q ^ 2).z1 = 0)
    (hc : (core r ^ 2).z1 = (⁅core p,core r⁆).z1)
    (hn : ⁅core p,core r⁆ ≠ 1)
    (hn' : ⁅core p,core r⁆ ≠ core p ^ 4) :
    p = proj A ∧ q = proj B ∧ r = proj C := by
  apply coreBoolTest
  simp [coreConstraints, hp, hq, hr, hab, hbc, hb, hc, hn, hn']

theorem autGen (a : MulAut Witness64) :
    proj (a A) = proj A ∧ proj (a B) = proj B ∧ proj (a C) = proj C := by
  have hp : a A ^ 4 ≠ 1 := by
    intro h
    apply (by decide : A ^ 4 ≠ 1)
    apply a.injective
    simpa only [map_pow, map_one] using h
  have hq : a B ^ 4 = 1 := by rw [← map_pow, relB4, map_one]
  have hr : a C ^ 4 = 1 := by rw [← map_pow, relC4, map_one]
  have hab : ⁅a A,a B⁆ = a A ^ 4 := by rw [← map_commutatorElement, relAB, map_pow]
  have hbc : ⁅a B,a C⁆ = a A ^ 4 * ⁅a A,a C⁆ := by
    rw [← map_commutatorElement, relBC, map_mul, map_pow, map_commutatorElement]
  have hb : a B ^ 2 = a A ^ 4 := by rw [← map_pow, ← map_pow, relB]
  have hc : ⁅a A,a C⁆ = a C ^ 2 := by rw [← map_commutatorElement, relAC, map_pow]
  have hn : ⁅a A,a C⁆ ≠ 1 := by
    intro h
    apply (by decide : ⁅A,C⁆ ≠ 1)
    apply a.injective
    simpa only [map_commutatorElement, map_one] using h
  have hn' : ⁅a A,a C⁆ ≠ a A ^ 4 := by
    intro h
    apply (by decide : ⁅A,C⁆ ≠ A ^ 4)
    apply a.injective
    simpa only [map_commutatorElement, map_pow] using h
  apply coreTest
  · rwa [← fourthCore]
  · rwa [← fourthCore]
  · rwa [← fourthCore]
  · rwa [← core_commutator, ← fourthCore]
  · rwa [← core_commutator, ← core_commutator, ← fourthCore]
  · rw [← squareZ1, hb, fourthZ1]
  · rw [← squareZ1, ← core_commutator, hc]
  · rwa [← core_commutator]
  · rwa [← core_commutator, ← fourthCore]


theorem autProj (a : MulAut Witness64) (x : Witness64) : P (a x) = P x := by
  obtain ⟨ha,hb,hc⟩ := autGen a
  have hA : P (a A) = P A := ha
  have hB : P (a B) = P B := hb
  have hC : P (a C) = P C := hc
  calc
    P (a x) = P (a (C ^ x.x2.val * B ^ x.x1.val * A ^ x.x0.val *
      (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val)) :=
      congrArg (fun y => P (a y)) (normalForm x)
    _ = P (C ^ x.x2.val * B ^ x.x1.val * A ^ x.x0.val *
      (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val) := by
      simp only [map_mul, map_pow, hA, hB, hC]
    _ = P x := congrArg P (normalForm x).symm

theorem kerCentral (x : Witness64) (h : P x = 1) : x ∈ Subgroup.center Witness64 := by
  change proj x = (0,0,0) at h
  have hx := decompose x
  rw [h] at hx
  change x = 1 * zpart x at hx
  rw [one_mul] at hx
  rw [hx]
  exact Subgroup.mem_center_iff.mpr fun y => (zpart_comm x y).symm

theorem witCentral (a : MulAut Witness64) : a ∈ centralAut Witness64 := by
  intro x
  apply kerCentral
  rw [map_mul, map_inv, autProj, mul_inv_cancel]

theorem witClassTwo : commutator Witness64 ≤ Subgroup.center Witness64 := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨u,v,rfl⟩
  apply kerCentral
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

theorem zpartForm (x : Witness64) :
    zpart x = (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val :=
  (by decide : ∀ x : Witness64, zpart x = (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val) x

theorem autA4 (a : MulAut Witness64) : a (A ^ 4) = A ^ 4 := by
  apply fixedCommutator a (witCentral a)
  rw [← relAB]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top A) (Subgroup.mem_top B)

theorem autC2 (a : MulAut Witness64) : a (C ^ 2) = C ^ 2 := by
  apply fixedCommutator a (witCentral a)
  rw [← relAC]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top A) (Subgroup.mem_top C)

theorem zpartFormB (x : Witness64) (hp : proj x = proj B) (hs : x ^ 2 = B ^ 2) :
    zpart x = (A ^ 4) ^ (x.z0.val / 2) * (C ^ 2) ^ x.z1.val :=
  (by decide : ∀ x : Witness64, proj x = proj B → x ^ 2 = B ^ 2 →
    zpart x = (A ^ 4) ^ (x.z0.val / 2) * (C ^ 2) ^ x.z1.val) x hp hs

theorem zpartFormC (x : Witness64) (hp : proj x = proj C) (hs : x ^ 2 = C ^ 2) :
    zpart x = (A ^ 4) ^ (x.z0.val / 2) * (C ^ 2) ^ x.z1.val :=
  (by decide : ∀ x : Witness64, proj x = proj C → x ^ 2 = C ^ 2 →
    zpart x = (A ^ 4) ^ (x.z0.val / 2) * (C ^ 2) ^ x.z1.val) x hp hs

theorem genDecomp (a : MulAut Witness64) (g : Witness64)
    (hp : proj (a g) = proj g) (hg : core (proj g) = g) :
    a g = g * zpart (a g) := by
  have h := decompose (a g)
  rwa [hp, hg] at h

def aShift (i : Fin 4) (j : Fin 2) : Witness64 := ⟨1,0,0,i,j⟩

theorem ashift_eq (x : Witness64) (h : proj x = proj A) :
    x = aShift x.z0 x.z1 :=
  (by decide : ∀ x : Witness64, proj x = proj A → x = aShift x.z0 x.z1) x h

theorem aCheck (u v : Witness64) (hu : proj u = proj A) (hv : proj v = proj A) :
    u * (u ^ 2) ^ v.z0.val * (C ^ 2) ^ v.z1.val =
    v * (v ^ 2) ^ u.z0.val * (C ^ 2) ^ u.z1.val := by
  have h : ∀ i k : Fin 4, ∀ j l : Fin 2,
      aShift i j * (aShift i j ^ 2) ^ k.val * (C ^ 2) ^ l.val =
      aShift k l * (aShift k l ^ 2) ^ i.val * (C ^ 2) ^ j.val := by decide
  calc
    _ = aShift u.z0 u.z1 * (aShift u.z0 u.z1 ^ 2) ^ v.z0.val * (C ^ 2) ^ v.z1.val :=
      congrArg (fun t => t * (t ^ 2) ^ v.z0.val * (C ^ 2) ^ v.z1.val) (ashift_eq u hu)
    _ = aShift v.z0 v.z1 * (aShift v.z0 v.z1 ^ 2) ^ u.z0.val * (C ^ 2) ^ u.z1.val := h _ _ _ _
    _ = _ := congrArg (fun t => t * (t ^ 2) ^ u.z0.val * (C ^ 2) ^ u.z1.val) (ashift_eq v hv).symm

theorem commuteA (a b : MulAut Witness64) : a (b A) = b (a A) := by
  have ha := (autGen a).1
  have hb := (autGen b).1
  have eval (f g : MulAut Witness64) (hg : proj (g A) = proj A) :
      f (g A) = f A * (f A ^ 2) ^ (g A).z0.val * (C ^ 2) ^ (g A).z1.val := by
    calc
      f (g A) = f (A * zpart (g A)) := congrArg f (genDecomp g A hg rfl)
      _ = _ := by
        rw [map_mul, zpartForm, map_mul, map_pow f (A ^ 2), map_pow f (C ^ 2), autC2, map_pow]
        exact (mul_assoc _ _ _).symm
  rw [eval a b hb, eval b a ha]
  exact aCheck _ _ ha hb

theorem commuteBC (g : Witness64) (hg : core (proj g) = g)
    (hproj : ∀ a : MulAut Witness64, proj (a g) = proj g)
    (hzfix : ∀ a b : MulAut Witness64, a (zpart (b g)) = zpart (b g))
    (a b : MulAut Witness64) : a (b g) = b (a g) := by
  calc
    a (b g) = a (g * zpart (b g)) := congrArg a (genDecomp b g (hproj b) hg)
    _ = a g * zpart (b g) := by rw [map_mul, hzfix]
    _ = (g * zpart (a g)) * zpart (b g) :=
      congrArg (fun x => x * zpart (b g)) (genDecomp a g (hproj a) hg)
    _ = (g * zpart (b g)) * zpart (a g) := by rw [mul_assoc, zpart_comm (a g), ← mul_assoc]
    _ = b g * zpart (a g) :=
      congrArg (fun x => x * zpart (a g)) (genDecomp b g (hproj b) hg).symm
    _ = b (g * zpart (a g)) := by rw [map_mul, hzfix]
    _ = b (a g) := congrArg b (genDecomp a g (hproj a) hg).symm

theorem commuteB (a b : MulAut Witness64) : a (b B) = b (a B) := by
  apply commuteBC B rfl (fun f => (autGen f).2.1)
  intro f g
  have hs : g B ^ 2 = B ^ 2 := by rw [← map_pow, relB, autA4]
  have he := zpartFormB (g B) (autGen g).2.1 hs
  calc
    f (zpart (g B)) = f ((A ^ 4) ^ ((g B).z0.val / 2) * (C ^ 2) ^ (g B).z1.val) :=
      congrArg f he
    _ = _ := by rw [map_mul, map_pow f (A ^ 4), map_pow f (C ^ 2), autA4, autC2, ← he]

theorem commuteC (a b : MulAut Witness64) : a (b C) = b (a C) := by
  apply commuteBC C rfl (fun f => (autGen f).2.2)
  intro f g
  have hs : g C ^ 2 = C ^ 2 := by rw [← map_pow, autC2]
  have he := zpartFormC (g C) (autGen g).2.2 hs
  calc
    f (zpart (g C)) = f ((A ^ 4) ^ ((g C).z0.val / 2) * (C ^ 2) ^ (g C).z1.val) :=
      congrArg f he
    _ = _ := by rw [map_mul, map_pow f (A ^ 4), map_pow f (C ^ 2), autA4, autC2, ← he]

theorem witAutoAbelian (a b : MulAut Witness64) : a * b = b * a := by
  apply MulEquiv.ext
  intro x
  let f := a * b
  let g := b * a
  change f x = g x
  have hA : f A = g A := commuteA a b
  have hB : f B = g B := commuteB a b
  have hC : f C = g C := commuteC a b
  calc
    f x = f (C ^ x.x2.val * B ^ x.x1.val * A ^ x.x0.val *
      (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val) := congrArg f (normalForm x)
    _ = g (C ^ x.x2.val * B ^ x.x1.val * A ^ x.x0.val *
      (A ^ 2) ^ x.z0.val * (C ^ 2) ^ x.z1.val) := by
      simp only [map_mul, map_pow, hA, hB, hC]
    _ = g x := congrArg g (normalForm x).symm

theorem witNoncomm : A * B ≠ B * A := by decide

theorem witNontriv : MulAut.conj A ≠ 1 := by
  intro h
  have hc := congrArg (fun f : MulAut Witness64 => f B) h
  change A * B * A⁻¹ = B at hc
  exact witNoncomm (mul_inv_eq_iff_eq_mul.mp hc)

theorem witExponent : ∀ x : Witness64, x ^ 8 = 1 := by decide

end OMA.Aux_mo_229219

open OMA.S_mo_229219 OMA.Aux_mo_229219 in
theorem OMA.solution : type_of% @OMA.S_mo_229219.main := by
  refine ⟨normalCentral, ?_, (fun G _ h => classTwo (G := G) h), ?_⟩
  · intro G inst h
    have hf : ∀ a ∈ centralAut G, ∀ z ∈ Subgroup.center G, a z = z :=
      fun a ha z hz => fixedCommutator a ha z (h hz)
    refine ⟨hf, ?_, ?_⟩
    · intro a ha b hb
      exact centralCommute a b ha hb (hf a ha) (hf b hb)
    · intro ht a b
      have ha : a ∈ centralAut G := by rw [ht]; exact Subgroup.mem_top a
      have hb : b ∈ centralAut G := by rw [ht]; exact Subgroup.mem_top b
      exact centralCommute a b ha hb (hf a ha) (hf b hb)
  · refine ⟨⟨A,B,witNoncomm⟩, witClassTwo, ?_, (Subgroup.eq_top_iff' _).mpr witCentral,
      witAutoAbelian, ⟨MulAut.conj A,witNontriv⟩⟩
    exact witExponent
