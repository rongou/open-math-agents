import Mathlib.Logic.Basic

namespace OMA.S_mo_470289

structure GroupData (G : Type) where
  mul : G -> G -> G
  one : G
  inv : G -> G
  mul_assoc : forall a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : forall a, mul one a = a
  mul_one : forall a, mul a one = a
  mul_left_inv : forall a, mul (inv a) a = one
  mul_right_inv : forall a, mul a (inv a) = one

structure AbGroupData (A : Type) extends GroupData A where
  mul_comm : forall a b, mul a b = mul b a

structure GModuleData {G A : Type} (RG : GroupData G) (RA : AbGroupData A) where
  act : G -> A -> A
  act_one : forall a, act RG.one a = a
  act_mul : forall g h a, act (RG.mul g h) a = act g (act h a)
  act_prod : forall g a b, act g (RA.mul a b) = RA.mul (act g a) (act g b)

def d2 {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (c : G -> G -> A) (g h k : G) : A :=
  RA.mul
    (RA.mul (M.act g (c h k)) (RA.inv (c (RG.mul g h) k)))
    (RA.mul (c g (RG.mul h k)) (RA.inv (c g h)))

def d3 {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (f : G -> G -> G -> A) (g h k l : G) : A :=
  RA.mul
    (RA.mul
      (RA.mul (M.act g (f h k l)) (RA.inv (f (RG.mul g h) k l)))
      (RA.mul (f g (RG.mul h k) l) (RA.inv (f g h (RG.mul k l)))))
    (f g h k)

def IsCocycle3 {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (f : G -> G -> G -> A) : Prop :=
  forall g h k l, d3 M f g h k l = RA.one

def Cohomologous3 {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (f1 f2 : G -> G -> G -> A) : Prop :=
  exists c : G -> G -> A, forall g h k, f1 g h k = RA.mul (f2 g h k) (d2 M c g h k)

structure GroupHom {G H : Type} (RG : GroupData G) (RH : GroupData H) where
  toFun : G -> H
  map_mul : forall a b, toFun (RG.mul a b) = RH.mul (toFun a) (toFun b)
  map_one : toFun RG.one = RH.one

def pullbackMod {G Q A : Type} {RG : GroupData G} {RQ : GroupData Q} {RA : AbGroupData A}
    (pi : GroupHom RG RQ) (M : GModuleData RQ RA) : GModuleData RG RA where
  act g a := M.act (pi.toFun g) a
  act_one a := by rw [pi.map_one, M.act_one]
  act_mul g h a := by rw [pi.map_mul, M.act_mul]
  act_prod g a b := M.act_prod (pi.toFun g) a b

def inf3 {G Q A : Type} {RG : GroupData G} {RQ : GroupData Q}
    (pi : GroupHom RG RQ) (f : Q -> Q -> Q -> A) (g h k : G) : A :=
  f (pi.toFun g) (pi.toFun h) (pi.toFun k)

structure TeichmullerData {G A D : Type}
    (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
    (M : GModuleData RG RA) where
  iota : A -> D
  iota_mul : forall a b, iota (RA.mul a b) = RD.mul (iota a) (iota b)
  iota_inj : forall a b, iota a = iota b -> a = b
  iota_central : forall a x, RD.mul (iota a) x = RD.mul x (iota a)
  phi : G -> D -> D
  phi_mul : forall g x y, phi g (RD.mul x y) = RD.mul (phi g x) (phi g y)
  phi_iota : forall g a, phi g (iota a) = iota (M.act g a)
  u : G -> G -> D
  phi_comp : forall g h x,
    phi g (phi h x) = RD.mul (RD.mul (u g h) (phi (RG.mul g h) x)) (RD.inv (u g h))
  t : G -> G -> G -> A
  t_spec : forall g h k,
    RD.mul (phi g (u h k)) (u g (RG.mul h k)) =
      RD.mul (RD.mul (iota (t g h k)) (u g h)) (u (RG.mul g h) k)

def z2Group : AbGroupData Bool where
  mul a b := xor a b
  one := false
  inv a := a
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_left_inv a := by cases a <;> rfl
  mul_right_inv a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

def z4Group : GroupData (Fin 4) where
  mul a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  one := ⟨0, by decide⟩
  inv a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext; dsimp only; omega
  one_mul a := by
    rcases a with ⟨a, ha⟩
    apply Fin.ext; dsimp only; omega
  mul_one a := by
    rcases a with ⟨a, ha⟩
    apply Fin.ext; dsimp only; omega
  mul_left_inv a := by
    rcases a with ⟨a, ha⟩
    apply Fin.ext; dsimp only; omega
  mul_right_inv a := by
    rcases a with ⟨a, ha⟩
    apply Fin.ext; dsimp only; omega

def z4ToZ2 : GroupHom z4Group z2Group.toGroupData where
  toFun a := a.val % 2 == 1
  map_mul a b := by
    revert a b
    decide
  map_one := rfl

def trivialZ2Mod : GModuleData z2Group.toGroupData z2Group where
  act _ a := a
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_prod _ _ _ := rfl

def z2GenCocycle3 (a b c : Bool) : Bool := a && b && c

theorem main :
    -- Part 1: Teichmuller H^3 obstruction for G-normal central simple algebras
    (forall {G A D : Type} (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
        (M : GModuleData RG RA) (TD : TeichmullerData RG RA RD M),
      -- 1a. The Teichmuller obstruction t is automatically a 3-cocycle (d^3 t = 1)
      IsCocycle3 M TD.t /\
      -- 1b. Rescaling u by any central 2-cochain c changes t by the 3-coboundary d^2 c
      (forall (c : G -> G -> A) (t' : G -> G -> G -> A),
        (forall g h k,
          RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
                 (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
          RD.mul (RD.mul (TD.iota (t' g h k))
                         (RD.mul (TD.iota (c g h)) (TD.u g h)))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) ->
        forall g h k, t' g h k = RA.mul (TD.t g h k) (d2 M c g h k)) /\
      -- 1c. [t] = 1 in H^3(G, A) iff u can be rescaled by a central 2-cochain to a strict factor set
      (Cohomologous3 M TD.t (fun _ _ _ => RA.one) <->
        exists c : G -> G -> A, forall g h k,
          RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
                 (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
          RD.mul (RD.mul (TD.iota (c g h)) (TD.u g h))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k)))) /\
    -- Part 2: Inflation H^3(Q, A) -> H^3(G, A) is well-defined on cocycles and cohomology classes
    (forall {G Q A : Type} (RG : GroupData G) (RQ : GroupData Q) (RA : AbGroupData A)
        (pi : GroupHom RG RQ) (M : GModuleData RQ RA),
      (forall f, IsCocycle3 M f -> IsCocycle3 (pullbackMod pi M) (inf3 pi f)) /\
      (forall f1 f2, Cohomologous3 M f1 f2 ->
        Cohomologous3 (pullbackMod pi M) (inf3 pi f1) (inf3 pi f2))) /\
    -- Part 3: Unlike H^2 (Br(L/K)), inflation on H^3 is NOT injective in general:
    -- the generator alpha(a,b,c) = a*b*c of H^3(Z/2, Z/2) is nontrivial, yet its inflation
    -- along Z/4 -> Z/2 is a 3-coboundary in H^3(Z/4, Z/2)
    (IsCocycle3 trivialZ2Mod z2GenCocycle3 /\
     ¬ Cohomologous3 trivialZ2Mod z2GenCocycle3 (fun _ _ _ => z2Group.one) /\
     Cohomologous3 (pullbackMod z4ToZ2 trivialZ2Mod) (inf3 z4ToZ2 z2GenCocycle3)
       (fun _ _ _ => z2Group.one)) := by
  sorry

end OMA.S_mo_470289
