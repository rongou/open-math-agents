import OMAStatements.S_mo_144604
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_144604
open scoped commutatorElement

namespace OMA.P_mo_144604

def group (G : Grp) : Group G.carrier where
  one := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

def hom {G K : Grp} (f : GrpHom G K) :
    letI := group G
    letI := group K
    G.carrier →* K.carrier := by
  letI := group G
  letI := group K
  exact ⟨⟨f.fn, f.map_one⟩, f.map_mul⟩

theorem hom_ext {G K : Grp} {f g : GrpHom G K} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

section
variable (E : ThetaExtension)
local instance : Group E.G.carrier := group E.G
local instance : Group E.U.carrier := group E.U
local instance : Group E.K.carrier := group E.K

theorem comm_eq (a b : E.G.carrier) : comm E.G a b = ⁅a, b⁆ := by
  exact (mul_assoc (a * b) a⁻¹ b⁻¹).symm

theorem kernel_comm (a b : E.G.carrier) : E.pi.fn ⁅a,b⁆ = E.K.one := by
  change hom E.pi ⁅a,b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact E.K_comm _ _

theorem central_comm (a b z : E.G.carrier) : Commute ⁅a,b⁆ z := by
  rw [← E.iota_kerLift _ (kernel_comm E a b)]
  exact E.iota_central _ _

theorem comm_left (a b c : E.G.carrier) : ⁅a * b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (central_comm E b c a).symm.eq]
  simp only [mul_assoc, mul_inv_cancel_left]
  exact (central_comm E b c ⁅a,c⁆).eq

theorem comm_right (a b c : E.G.carrier) : ⁅a,b * c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  simp only [mul_assoc, (central_comm E a c b).symm.eq, mul_inv_cancel, mul_one]

theorem diff_kernel {a b : E.G.carrier} (h : E.pi.fn a = E.pi.fn b) :
    E.pi.fn (a * b⁻¹) = E.K.one := by
  change hom E.pi (a * b⁻¹) = 1
  change hom E.pi a = hom E.pi b at h
  simp [h]

def diff {a b : E.G.carrier} (h : E.pi.fn a = E.pi.fn b) : E.U.carrier :=
  E.kerLift (a * b⁻¹) (diff_kernel E h)

theorem diff_spec {a b : E.G.carrier} (h : E.pi.fn a = E.pi.fn b) :
    E.iota.fn (diff E h) * b = a := by
  unfold diff
  rw [E.iota_kerLift, mul_assoc, inv_mul_cancel, mul_one]

theorem same_comm {a b c d : E.G.carrier} (h : E.pi.fn a = E.pi.fn b)
    (k : E.pi.fn c = E.pi.fn d) : ⁅a,c⁆ = ⁅b,d⁆ := by
  calc
    ⁅a,c⁆ = ⁅E.iota.fn (diff E h) * b, E.iota.fn (diff E k) * d⁆ := by
      rw [diff_spec E h, diff_spec E k]
    _ = ⁅b,d⁆ := by
      rw [comm_left, (show Commute (E.iota.fn (diff E h)) _ from E.iota_central _ _).commutator_eq,
        one_mul, comm_right,
        (show Commute (E.iota.fn (diff E k)) b from E.iota_central _ _).symm.commutator_eq,
        one_mul]

def pairing (x y : E.K.carrier) : E.U.carrier :=
  E.kerLift _ (kernel_comm E (E.sec x) (E.sec y))

theorem pairing_spec {x y : E.K.carrier} {a b : E.G.carrier}
    (h : E.pi.fn a = x) (k : E.pi.fn b = y) : E.iota.fn (pairing E x y) = ⁅a,b⁆ := by
  unfold pairing
  rw [E.iota_kerLift]
  exact same_comm E ((E.pi_sec x).trans h.symm) ((E.pi_sec y).trans k.symm)

theorem isotropic {S : SubgroupOf E.K} (s : LevelSplitting E S)
    {x y : S.H.carrier} {a b : E.G.carrier}
    (h : E.pi.fn a = S.inc.fn x) (k : E.pi.fn b = S.inc.fn y) : comm E.G a b = E.G.one := by
  rw [comm_eq, same_comm E (h.trans (s.pi_lift x).symm) (k.trans (s.pi_lift y).symm)]
  change ⁅s.lift.fn x, s.lift.fn y⁆ = 1
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  change E.G.mul (s.lift.fn x) (s.lift.fn y) = E.G.mul (s.lift.fn y) (s.lift.fn x)
  rw [← s.lift.map_mul, ← s.lift.map_mul]
  exact congrArg s.lift.fn (S.inc_inj _ _ (by
    rw [S.inc.map_mul, S.inc.map_mul]
    exact E.K_comm _ _))

theorem twist_mul (u v : E.U.carrier) (a b : E.G.carrier) :
    E.iota.fn (u * v) * (a * b) = (E.iota.fn u * a) * (E.iota.fn v * b) := by
  change E.iota.fn (E.U.mul u v) * (a * b) = _
  rw [E.iota.map_mul]
  exact (show Commute (E.iota.fn v) a from E.iota_central _ _).mul_mul_mul_comm _ _

variable {S : SubgroupOf E.K} (s0 : LevelSplitting E S)

def twist (χ : GrpHom S.H E.U) : LevelSplitting E S where
  lift :=
    { fn := fun x => E.G.mul (E.iota.fn (χ.fn x)) (s0.lift.fn x)
      map_one := by rw [χ.map_one, E.iota.map_one, s0.lift.map_one, E.G.one_mul]
      map_mul := by
        intro a b
        rw [χ.map_mul, s0.lift.map_mul]
        exact twist_mul E _ _ _ _ }
  pi_lift := by intro x; rw [E.pi.map_mul, E.pi_iota, E.K.one_mul, s0.pi_lift]

def untwist (s : LevelSplitting E S) : GrpHom S.H E.U where
  fn x := diff E ((s.pi_lift x).trans (s0.pi_lift x).symm)
  map_one := by
    apply E.iota_inj
    simp only [diff, E.iota_kerLift, E.iota.map_one]
    change s.lift.fn S.H.one * (s0.lift.fn S.H.one)⁻¹ = 1
    rw [s.lift.map_one, s0.lift.map_one]
    exact mul_inv_cancel (1 : E.G.carrier)
  map_mul := by
    intro a b
    apply E.iota_inj
    apply mul_right_cancel (b := s0.lift.fn (S.H.mul a b))
    rw [diff_spec, s0.lift.map_mul]
    erw [twist_mul, diff_spec, diff_spec, s.lift.map_mul]
    rfl

end

abbrev signGroup : Grp where
  carrier := Bool
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

abbrev xyGroup : Grp where
  carrier := Bool × Bool
  one := (false, false)
  mul a b := (Bool.xor a.1 b.1, Bool.xor a.2 b.2)
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

abbrev matrixGroup (t : Bool) : Grp where
  carrier := Bool × Bool × Bool
  one := (false, false, false)
  mul a b := (Bool.xor (Bool.xor a.1 b.1) (t && a.2.2 && b.2.1), xyGroup.mul a.2 b.2)
  inv a := (Bool.xor a.1 (t && a.2.2 && a.2.1), a.2)
  mul_assoc := by cases t <;> decide
  one_mul := by cases t <;> decide
  mul_one := by cases t <;> decide
  inv_mul := by cases t <;> decide
  mul_inv := by cases t <;> decide

abbrev extension (t : Bool) : ThetaExtension where
  U := signGroup
  G := matrixGroup t
  K := xyGroup
  U_comm := by decide
  K_comm := by decide
  iota := ⟨fun u => (u, false, false), rfl, by cases t <;> decide⟩
  pi := ⟨Prod.snd, rfl, fun _ _ => rfl⟩
  iota_inj := fun _ _ h => congrArg Prod.fst h
  iota_central := by cases t <;> decide
  pi_iota := fun _ => rfl
  kerLift g _ := g.1
  iota_kerLift := by
    rintro ⟨u, a, b⟩ h
    change (a, b) = (false, false) at h
    cases h
    rfl
  sec x := (false, x)
  pi_sec := fun _ => rfl

abbrev line : SubgroupOf xyGroup where
  H := signGroup
  inc := ⟨fun x => (x, false), rfl, by decide⟩
  inc_inj := by decide

abbrev full : SubgroupOf xyGroup :=
  ⟨xyGroup, ⟨id, rfl, fun _ _ => rfl⟩, fun _ _ h => h⟩

abbrev split (t c : Bool) : LevelSplitting (extension t) line where
  lift := ⟨fun x => (c && x, x, false), by cases c <;> rfl, by cases t <;> cases c <;> decide⟩
  pi_lift := fun _ => rfl

abbrev heisAct (g : Bool × Bool × Bool) : Option (Bool × Bool) → Option (Bool × Bool)
  | none => none
  | some (x, s) =>
    let y := Bool.xor x g.2.2
    some (y, Bool.xor (Bool.xor s g.1) (g.2.1 && y))

abbrev heisRep : ThetaRep (extension true) :=
  ⟨Option (Bool × Bool), none, heisAct, by decide, by decide, by decide, by decide⟩

abbrev abAct (g : Bool × Bool × Bool) : Option Bool → Option Bool
  | none => none
  | some s => some (Bool.xor s g.1)

abbrev abRep : ThetaRep (extension false) :=
  ⟨Option Bool, none, abAct, by decide, by decide, by decide, by decide⟩

end OMA.P_mo_144604

open OMA.P_mo_144604

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_144604.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E
    letI := group E.G
    letI := group E.U
    letI := group E.K
    refine ⟨pairing E, fun x y a b h k => (pairing_spec E h k).trans (comm_eq E a b).symm,
      ?_, ?_, ?_, ?_⟩
    · intro x
      apply E.iota_inj
      rw [pairing_spec E (E.pi_sec x) (E.pi_sec x), commutatorElement_self, E.iota.map_one]
      rfl
    · intro x y
      apply E.iota_inj
      change E.iota.fn (pairing E y x) = hom E.iota (pairing E x y)⁻¹
      rw [map_inv, pairing_spec E (E.pi_sec y) (E.pi_sec x)]
      change _ = (E.iota.fn (pairing E x y))⁻¹
      rw [pairing_spec E (E.pi_sec x) (E.pi_sec y), commutatorElement_inv]
    · intro x y z
      apply E.iota_inj
      have h := (E.pi.map_mul (E.sec x) (E.sec y)).trans (by rw [E.pi_sec, E.pi_sec])
      rw [pairing_spec E h (E.pi_sec z), E.iota.map_mul,
        pairing_spec E (E.pi_sec x) (E.pi_sec z), pairing_spec E (E.pi_sec y) (E.pi_sec z)]
      exact comm_left E _ _ _
    · intro x y z
      apply E.iota_inj
      have h := (E.pi.map_mul (E.sec y) (E.sec z)).trans (by rw [E.pi_sec, E.pi_sec])
      rw [pairing_spec E (E.pi_sec x) h, E.iota.map_mul,
        pairing_spec E (E.pi_sec x) (E.pi_sec y), pairing_spec E (E.pi_sec x) (E.pi_sec z)]
      exact comm_right E _ _ _
  · intro E S
    refine ⟨fun ⟨s⟩ _ _ _ _ h k => isotropic E s h k, ?_, ?_⟩
    · intro s0
      letI := group E.G
      refine ⟨twist E s0, untwist E s0, ?_, ?_⟩
      · intro χ
        apply hom_ext
        intro x
        apply E.iota_inj
        apply mul_right_cancel (b := s0.lift.fn x)
        exact diff_spec E (((twist E s0 χ).pi_lift x).trans (s0.pi_lift x).symm)
      · intro s
        have h : (twist E s0 (untwist E s0 s)).lift = s.lift :=
          hom_ext fun x => diff_spec E ((s.pi_lift x).trans (s0.pi_lift x).symm)
        cases s
        generalize twist E s0 (untwist E s0 { lift := _, pi_lift := _ }) = s' at h ⊢
        cases s'
        cases h
        rfl
    · intro R s
      exact ⟨fun h v x => h x v, fun ⟨χ, h, x, hx⟩ v hv =>
        R.scalar_free _ _ ((h x v).symm.trans (hv x)) hx⟩
  · refine ⟨extension true, full, line, heisRep, split true false, split true true,
      some (false, false), some (true, false), ?_, ⟨true, by decide⟩,
      by decide, by decide, ?_, ?_, ?_, ?_⟩
    · rintro ⟨s⟩
      have h := isotropic (extension true) s (x := (true, false)) (y := (false, true))
        (a := (false, true, false)) (b := (false, false, true)) rfl rfl
      exact (by decide : comm (matrixGroup true) (false, true, false) (false, false, true) ≠
        (matrixGroup true).one) h
    · change ∀ x : Bool, heisAct (false, x, false) (some (false, false)) = some (false, false)
      decide
    · exact fun h => (by decide : heisAct (true, true, false) (some (false, false)) ≠ some (false, false)) (h true)
    · change ∀ x : Bool, heisAct (true && x, x, false) (some (true, false)) = some (true, false)
      decide
    · exact fun h => (by decide : heisAct (false, true, false) (some (true, false)) ≠ some (true, false)) (h true)
  · refine ⟨extension false, line, abRep, split false false, split false true, some false,
      by decide, ?_, ?_⟩
    · change ∀ (v : Option Bool) (x : Bool), abAct (false, x, false) v = v
      decide
    · intro v h
      have hv : abAct (true, true, false) v = v := h true
      exact (by decide : ∀ v : Option Bool, abAct (true, true, false) v = v → v = none) v hv
