import OMAStatements.S_mo_263683
import Mathlib

-- Problem: mo-263683
-- Upstream: https://mathoverflow.net/questions/263683
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_263683
open OMA.S_mo_263683

theorem left_cancel (G : Grp) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have hh := congrArg (G.mul (G.inv a)) h
  simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using hh

theorem right_cancel (G : Grp) {a b c : G.carrier}
    (h : G.mul b a = G.mul c a) : b = c := by
  have hh := congrArg (fun x => G.mul x (G.inv a)) h
  simpa only [G.mul_assoc, G.mul_inv, G.mul_one] using hh

theorem inv_unique (G : Grp) {a b : G.carrier} (h : G.mul a b = G.one) :
    G.inv a = b :=
  left_cancel G ((G.mul_inv a).trans h.symm)

theorem inv_one (G : Grp) : G.inv G.one = G.one :=
  inv_unique G (G.one_mul G.one)

theorem inv_mul_rev (G : Grp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

theorem hom_inv {G H : Grp} (f : GrpHom G H) (a : G.carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  symm
  apply inv_unique H
  rw [← f.map_mul, G.mul_inv, f.map_one]

theorem cancel_inv (G : Grp) (a b : G.carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem inv_cancel (G : Grp) (a b : G.carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

def conjug (G : Grp) (a b : G.carrier) := G.mul a (G.mul b (G.inv a))

theorem conjug_identity (G : Grp) (b : G.carrier) : conjug G G.one b = b := by
  simp only [conjug, inv_one, G.one_mul, G.mul_one]

theorem conjug_at_one (G : Grp) (a : G.carrier) : conjug G a G.one = G.one := by
  simp only [conjug, G.one_mul, G.mul_inv]

theorem conjug_mult (G : Grp) (a b c : G.carrier) :
    conjug G a (G.mul b c) = G.mul (conjug G a b) (conjug G a c) := by
  simp only [conjug, G.mul_assoc, inv_cancel]

theorem conjug_comp (G : Grp) (a b c : G.carrier) :
    conjug G (G.mul a b) c = conjug G a (conjug G b c) := by
  simp only [conjug, inv_mul_rev, G.mul_assoc]

theorem split_compatible {N G Q : Grp} (ι : GrpHom N G) (p : GrpHom G Q)
    (hex : IsShortExact ι p) (hs : HasGrpSection p) :
    IsCompatibleSemidirect ι p := by
  obtain ⟨σ, hσ⟩ := hs
  have hi : Function.Injective ι.toFun := fun _ _ h => hex.1 _ _ h
  have hker (n : N.carrier) : p.toFun (ι.toFun n) = Q.one :=
    (hex.2.2 _).2 ⟨n, rfl⟩
  have ha (q : Q.carrier) (n : N.carrier) :
      ∃ m, ι.toFun m = conjug G (σ.toFun q) (ι.toFun n) := by
    apply (hex.2.2 _).1
    simp only [conjug, p.map_mul, hom_inv, hσ, hker, Q.one_mul, Q.mul_inv]
  let a (q : Q.carrier) (n : N.carrier) : N.carrier := Classical.choose (ha q n)
  have ha' (q : Q.carrier) (n : N.carrier) :
      ι.toFun (a q n) = conjug G (σ.toFun q) (ι.toFun n) :=
    Classical.choose_spec (ha q n)
  let φ : GrpAction Q N :=
    { act := a
      act_one := by
        intro n
        apply hi
        rw [ha', σ.map_one, conjug_identity]
      act_mul := by
        intro q r n
        apply hi
        rw [ha', σ.map_mul, conjug_comp, ha', ha']
      act_map_mul := by
        intro q n m
        apply hi
        rw [ha', ι.map_mul, conjug_mult, ι.map_mul, ha', ha']
      act_map_one := by
        intro q
        apply hi
        rw [ha', ι.map_one, conjug_at_one] }
  let e : GrpHom (semidirectGrp N Q φ) G :=
    { toFun := fun x => G.mul (ι.toFun x.1) (σ.toFun x.2)
      map_one := by
        change G.mul (ι.toFun N.one) (σ.toFun Q.one) = G.one
        rw [ι.map_one, σ.map_one, G.one_mul]
      map_mul := by
        intro x y
        change G.mul (ι.toFun (N.mul x.1 (a x.2 y.1))) (σ.toFun (Q.mul x.2 y.2)) =
          G.mul (G.mul (ι.toFun x.1) (σ.toFun x.2)) (G.mul (ι.toFun y.1) (σ.toFun y.2))
        rw [ι.map_mul, ha', σ.map_mul]
        simp only [conjug, G.mul_assoc, inv_cancel] }
  have hp (x : (semidirectGrp N Q φ).carrier) : p.toFun (e.toFun x) = x.2 := by
    change p.toFun (G.mul (ι.toFun x.1) (σ.toFun x.2)) = x.2
    rw [p.map_mul, hker, hσ, Q.one_mul]
  have he : Function.Injective e.toFun := by
    intro x y h
    have hq := congrArg p.toFun h
    rw [hp, hp] at hq
    apply Prod.ext
    · apply hi
      apply right_cancel G (a := σ.toFun x.2)
      change G.mul (ι.toFun x.1) (σ.toFun x.2) =
        G.mul (ι.toFun y.1) (σ.toFun y.2) at h
      rw [hq] at h ⊢
      exact h
    · exact hq
  have hes (g : G.carrier) : ∃ x, e.toFun x = g := by
    have hpg : p.toFun (G.mul g (G.inv (σ.toFun (p.toFun g)))) = Q.one := by
      rw [p.map_mul, hom_inv, hσ, Q.mul_inv]
    obtain ⟨n, hn⟩ := (hex.2.2 _).1 hpg
    refine ⟨(n, p.toFun g), ?_⟩
    change G.mul (ι.toFun n) (σ.toFun (p.toFun g)) = g
    rw [hn, G.mul_assoc, G.inv_mul, G.mul_one]
  let ei : GrpHom G (semidirectGrp N Q φ) :=
    { toFun := fun g => Classical.choose (hes g)
      map_one := by
        apply he
        rw [e.map_one]
        exact Classical.choose_spec (hes G.one)
      map_mul := by
        intro g h
        apply he
        rw [e.map_mul]
        rw [Classical.choose_spec (hes (G.mul g h)),
          Classical.choose_spec (hes g), Classical.choose_spec (hes h)] }
  have hei (g : G.carrier) : e.toFun (ei.toFun g) = g := Classical.choose_spec (hes g)
  refine ⟨φ, ⟨e, ei, fun x => he (hei (e.toFun x)), hei⟩, ?_, hp⟩
  intro n
  change G.mul (ι.toFun n) (σ.toFun Q.one) = ι.toFun n
  rw [σ.map_one, G.mul_one]

theorem compatible_split {N G Q : Grp} {ι : GrpHom N G} {p : GrpHom G Q}
    (hs : IsCompatibleSemidirect ι p) : HasGrpSection p := by
  obtain ⟨φ, e, _, hp⟩ := hs
  refine ⟨{ toFun := fun q => e.toHom.toFun (N.one, q)
            map_one := e.toHom.map_one
            map_mul := ?_ }, fun q => hp (N.one, q)⟩
  intro q r
  have hh : (semidirectGrp N Q φ).mul (N.one, q) (N.one, r) = (N.one, Q.mul q r) := by
    change (N.mul N.one (φ.act q N.one), Q.mul q r) = (N.one, Q.mul q r)
    rw [φ.act_map_one, N.one_mul]
  calc
    _ = e.toHom.toFun ((semidirectGrp N Q φ).mul (N.one, q) (N.one, r)) :=
      congrArg e.toHom.toFun hh.symm
    _ = _ := e.toHom.map_mul (N.one, q) (N.one, r)

theorem section_splits (C : FibrationCat) (S B : C.Space) (f : C.Map S B)
    (h : HasSection f) : HasGrpSection (C.pi1Map f) ∧ HasGrpSection (C.pi2Map f) := by
  obtain ⟨s, hs⟩ := h
  constructor
  · refine ⟨C.pi1Map s, fun q => ?_⟩
    rw [← C.pi1_comp, hs, C.pi1_id]
  · refine ⟨C.pi2Map s, fun q => ?_⟩
    rw [← C.pi2_comp, hs, C.pi2_id]

theorem index_obstruction (C : FibrationCat) (S B : C.Space) (f : C.Map S B)
    (I : FibrationIntersectionData C S B f) (d : Nat)
    (hd : HasMultisectionIndexDiv I d) : ¬ HasSection f := by
  rintro ⟨s, hs⟩
  obtain ⟨k, hk⟩ := hd.2 (I.sectionClass s hs)
  rw [I.section_degF] at hk
  change (1 : Int) = (d : Int) * k at hk
  have hd' : (2 : Int) ≤ (d : Int) := by have := hd.1; omega
  by_cases hk' : k ≤ 0
  · have h := Int.mul_nonpos_of_nonneg_of_nonpos (a := (d : Int)) (by omega) hk'
    omega
  · have h := Int.mul_le_mul_of_nonneg_left (c := (d : Int))
      (show (1 : Int) ≤ k by omega) (by omega)
    rw [Int.mul_one] at h
    omega

def homComp {G H K : Grp} (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K where
  toFun := fun x => g.toFun (f.toFun x)
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]

def orderedCat (P R : Nat → Grp) : FibrationCat where
  Space := Nat
  Map := fun X Y => GrpHom (P X) (P Y) × GrpHom (R X) (R Y) × PLift (X ≤ Y)
  idMap := fun X => ⟨grpId (P X), grpId (R X), ⟨Nat.le_refl X⟩⟩
  compMap := fun g f => ⟨homComp g.1 f.1, homComp g.2.1 f.2.1,
    ⟨Nat.le_trans f.2.2.down g.2.2.down⟩⟩
  id_comp := by intro X Y f; cases f; rfl
  comp_id := by intro X Y f; cases f; rfl
  pi1Obj := P
  pi1Map := fun f => f.1
  pi1_id := fun _ _ => rfl
  pi1_comp := fun _ _ _ => rfl
  pi2Obj := R
  pi2Map := fun f => f.2.1
  pi2_id := fun _ _ => rfl
  pi2_comp := fun _ _ _ => rfl

theorem ordered_no_section (P R : Nat → Grp) (X Y : Nat) (h : X < Y)
    (f : (orderedCat P R).Map X Y) : ¬ HasSection f := by
  rintro ⟨s, _⟩
  have hs : Y ≤ X := s.2.2.down
  omega

theorem canonical_exact (N Q : Grp) (φ : GrpAction Q N) :
    IsShortExact (semidirectInl N Q φ) (semidirectProj N Q φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m h
    exact congrArg Prod.fst h
  · intro q
    exact ⟨(N.one, q), rfl⟩
  · intro g
    constructor
    · intro h
      exact ⟨g.1, Prod.ext rfl h.symm⟩
    · rintro ⟨n, rfl⟩
      rfl

theorem canonical_compatible (N Q : Grp) (φ : GrpAction Q N) :
    IsCompatibleSemidirect (semidirectInl N Q φ) (semidirectProj N Q φ) := by
  exact ⟨φ, ⟨grpId _, grpId _, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

def twistedP (n : Nat) : Grp :=
  if n = 1 then semidirectGrp intGrp intGrp signAction else intGrp

def twistedCat : FibrationCat := orderedCat twistedP (fun _ => trivialGrp)

def twistedJ : twistedCat.Map (0 : Nat) (1 : Nat) :=
  ⟨semidirectInl intGrp intGrp signAction, grpId trivialGrp, ⟨by decide⟩⟩

def twistedF : twistedCat.Map (1 : Nat) (2 : Nat) :=
  ⟨semidirectProj intGrp intGrp signAction, grpId trivialGrp, ⟨by decide⟩⟩

theorem twisted_no_section : ¬ HasSection twistedF :=
  ordered_no_section twistedP (fun _ => trivialGrp) 1 2 (by decide) twistedF

def twistedIntersection : FibrationIntersectionData twistedCat (1 : Nat) (2 : Nat) twistedF where
  NS := Unit
  degF := fun _ => 2
  sectionClass := fun _ _ => ()
  section_degF := fun s hs => False.elim (twisted_no_section ⟨s, hs⟩)

theorem twisted_exact : IsShortExact (twistedCat.pi1Map twistedJ) (twistedCat.pi1Map twistedF) :=
  canonical_exact intGrp intGrp signAction

theorem twisted_compatible :
    IsCompatibleSemidirect (twistedCat.pi1Map twistedJ) (twistedCat.pi1Map twistedF) :=
  canonical_compatible intGrp intGrp signAction

def toTrivial (G : Grp) : GrpHom G trivialGrp where
  toFun := fun _ => ()
  map_mul := fun _ _ => rfl
  map_one := rfl

def fromTrivial (G : Grp) : GrpHom trivialGrp G where
  toFun := fun _ => G.one
  map_mul := fun _ _ => (G.one_mul G.one).symm
  map_one := rfl

def int2proj : GrpHom int2Grp intGrp where
  toFun := fun x => x.1
  map_mul := fun _ _ => rfl
  map_one := rfl

def hopfP (n : Nat) : Grp :=
  if n = 0 then int2Grp else if n = 1 then intGrp else trivialGrp

def hopfR (n : Nat) : Grp := if n = 2 then intGrp else trivialGrp

def hopfCat : FibrationCat := orderedCat hopfP hopfR

def hopfJ : hopfCat.Map (0 : Nat) (1 : Nat) :=
  ⟨int2proj, grpId trivialGrp, ⟨by decide⟩⟩

def hopfF : hopfCat.Map (1 : Nat) (2 : Nat) :=
  ⟨toTrivial intGrp, fromTrivial intGrp, ⟨by decide⟩⟩

theorem hopf_exact : IsNoMultipleFiberExact (hopfCat.pi1Map hopfJ) (hopfCat.pi1Map hopfF) := by
  change IsNoMultipleFiberExact int2proj (toTrivial intGrp)
  constructor
  · intro q
    cases q
    exact ⟨intGrp.one, rfl⟩
  · intro g
    exact ⟨fun _ => ⟨(g, 0), rfl⟩, fun _ => rfl⟩

theorem hopf_compatible :
    IsCompatibleSemidirect (grpId (hopfCat.pi1Obj (1 : Nat))) (hopfCat.pi1Map hopfF) := by
  change IsCompatibleSemidirect (grpId intGrp) (toTrivial intGrp)
  apply split_compatible
  · refine ⟨fun _ _ h => h, ?_, ?_⟩
    · intro q
      cases q
      exact ⟨intGrp.one, rfl⟩
    · intro g
      exact ⟨fun _ => ⟨g, rfl⟩, fun _ => rfl⟩
  · refine ⟨fromTrivial intGrp, ?_⟩
    intro q
    cases q
    rfl

theorem hopf_pi2_no_section : ¬ HasGrpSection (hopfCat.pi2Map hopfF) := by
  change ¬ HasGrpSection (fromTrivial intGrp)
  rintro ⟨s, hs⟩
  have h := hs (1 : Int)
  change (0 : Int) = 1 at h
  omega

theorem aspherical_section (C : FibrationCat) (S B : C.Space) (f : C.Map S B)
    (V : Grp) (ι : GrpHom V (C.pi1Obj S))
    (hA : IsAsphericalTarget S B) (_hE : IsShortExact ι (C.pi1Map f))
    (hC : IsCompatibleSemidirect ι (C.pi1Map f)) : HasSection f := by
  obtain ⟨σ, hσ⟩ := compatible_split hC
  obtain ⟨s, hs⟩ := hA.1 σ
  refine ⟨s, hA.2 _ _ ?_⟩
  intro q
  rw [C.pi1_comp, hs, hσ, C.pi1_id]

end OMA.Aux_mo_263683

theorem OMA.solution : type_of% @OMA.S_mo_263683.main := by
  open OMA.S_mo_263683 OMA.Aux_mo_263683 in
  refine ⟨⟨section_splits, ?_⟩, ⟨index_obstruction, ?_⟩, ?_, aspherical_section⟩
  · intro N G Q ι p hex
    exact ⟨split_compatible ι p hex, compatible_split⟩
  · refine ⟨twistedCat, (0 : Nat), (1 : Nat), (2 : Nat), twistedJ, twistedF, twistedIntersection,
      rfl, rfl, rfl, ⟨twisted_exact.2.1, twisted_exact.2.2⟩, twisted_exact,
      twisted_compatible, ?_, twisted_no_section⟩
    exact ⟨by decide, fun _ => ⟨1, rfl⟩⟩
  · exact ⟨hopfCat, (0 : Nat), (1 : Nat), (2 : Nat), hopfJ, hopfF, rfl, rfl, rfl, rfl, rfl,
      hopf_exact, hopf_compatible, hopf_pi2_no_section,
      ordered_no_section hopfP hopfR 1 2 (by decide) hopfF⟩
