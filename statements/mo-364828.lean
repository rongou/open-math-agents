import Mathlib.Logic.Basic

namespace OMA.S_mo_364828

def finSum (n : Nat) (f : Nat -> Int) : Int :=
  match n with
  | 0 => f 0
  | k + 1 => finSum k f + f (k + 1)

def PS4 : Type := Nat -> Nat -> Nat -> Nat -> Int

def add4 (f g : PS4) : PS4 := fun a b c d => f a b c d + g a b c d

def mul4 (f g : PS4) : PS4 := fun a b c d =>
  finSum a (fun a1 =>
    finSum b (fun b1 =>
      finSum c (fun c1 =>
        finSum d (fun d1 =>
          f a1 b1 c1 d1 * g (a - a1) (b - b1) (c - c1) (d - d1)))))

def one4 : PS4 := fun a b c d =>
  if a = 0 /\ b = 0 /\ c = 0 /\ d = 0 then 1 else 0

def tElem4 : PS4 := fun a b c d =>
  (if a = 1 /\ b = 0 /\ c = 0 /\ d = 1 then 1 else 0) -
  (if a = 0 /\ b = 1 /\ c = 1 /\ d = 0 then 1 else 0)

def tPow4 : Nat -> PS4
  | 0 => one4
  | n + 1 => mul4 tElem4 (tPow4 n)

def IsSegre (f : PS4) : Prop :=
  forall a b c d, a + b ≠ c + d -> f a b c d = 0

def InJ4 (f : PS4) : Prop :=
  IsSegre f /\ forall a b c d, c < 2 -> f a b c d = 0

-- A-linear functionals J -> A (where A is the Segre ring {f | IsSegre f})
structure SegreJDual where
  toFun : PS4 -> PS4
  maps_segre : forall f, InJ4 f -> IsSegre (toFun f)
  map_add : forall f g, InJ4 f -> InJ4 g -> toFun (add4 f g) = add4 (toFun f) (toFun g)
  map_smul : forall a f, IsSegre a -> InJ4 f -> toFun (mul4 a f) = mul4 a (toFun f)

-- A-linear functionals J^v -> A
structure SegreJDoubleDual where
  toFun : SegreJDual -> PS4
  maps_segre : forall phi, IsSegre (toFun phi)
  map_smul_eq : forall (a b : PS4) (phi1 phi2 : SegreJDual),
    IsSegre a -> IsSegre b ->
    (forall f, InJ4 f -> mul4 a (phi1.toFun f) = mul4 b (phi2.toFun f)) ->
    mul4 a (toFun phi1) = mul4 b (toFun phi2)

def evalJ (f : PS4) (hf : InJ4 f) : SegreJDoubleDual where
  toFun phi := phi.toFun f
  maps_segre phi := phi.maps_segre f hf
  map_smul_eq _ _ _ _ _ _ h := h f hf

-- Generic fiber localization A_K = A[t^{-1}] represented as pairs (f, n) modulo t-cancellation
def LocEquiv (p1 p2 : PS4 × Nat) : Prop :=
  mul4 (tPow4 p2.2) p1.1 = mul4 (tPow4 p1.2) p2.1

def InJK (p : PS4 × Nat) : Prop :=
  InJ4 p.1

-- A_K-linear functionals J_K -> A_K
structure LocJDual where
  toFun : PS4 × Nat -> PS4 × Nat
  maps_segre : forall p, InJK p -> IsSegre (toFun p).1
  respects_equiv : forall p1 p2, InJK p1 -> InJK p2 -> LocEquiv p1 p2 ->
    LocEquiv (toFun p1) (toFun p2)
  map_smul : forall (a : PS4) (m : Nat) (p : PS4 × Nat),
    IsSegre a -> InJK p ->
    LocEquiv (toFun (mul4 a p.1, m + p.2)) (mul4 a (toFun p).1, m + (toFun p).2)

-- A_K-linear functionals (J_K)^v -> A_K
structure LocJDoubleDual where
  toFun : LocJDual -> PS4 × Nat
  maps_segre : forall phi, IsSegre (toFun phi).1
  map_smul_eq : forall (a b : PS4) (m1 m2 : Nat) (phi1 phi2 : LocJDual),
    IsSegre a -> IsSegre b ->
    (forall p, InJK p ->
      LocEquiv (mul4 a (phi1.toFun p).1, m1 + (phi1.toFun p).2)
               (mul4 b (phi2.toFun p).1, m2 + (phi2.toFun p).2)) ->
    LocEquiv (mul4 a (toFun phi1).1, m1 + (toFun phi1).2)
             (mul4 b (toFun phi2).1, m2 + (toFun phi2).2)

def evalJK (p : PS4 × Nat) (hp : InJK p) : LocJDoubleDual where
  toFun phi := phi.toFun p
  maps_segre phi := phi.maps_segre p hp
  map_smul_eq _ _ _ _ _ _ _ _ h := h p hp

-- Special fiber A_k = A / tA = Z[[u^2, uv, v^2]] (Veronese ring)
def PS2 : Type := Nat -> Nat -> Int

def add2 (f g : PS2) : PS2 := fun p q => f p q + g p q

def mul2 (f g : PS2) : PS2 := fun p q =>
  finSum p (fun p1 =>
    finSum q (fun q1 =>
      f p1 q1 * g (p - p1) (q - q1)))

def IsVeronese (g : PS2) : Prop :=
  forall p q, (p + q) % 2 = 1 -> g p q = 0

def InMax2 (g : PS2) : Prop :=
  IsVeronese g /\ g 0 0 = 0

def shiftU2 (g : PS2) : PS2 := fun p q =>
  if p >= 2 then g (p - 2) q else 0

def specMap (f : PS4) : PS2 := fun p q =>
  finSum p (fun a => finSum q (fun b => f a b (p - a) (q - b)))

-- A_k-linear functionals m_{A_k} -> A_k
structure MaxDual where
  toFun : PS2 -> PS2
  maps_veronese : forall g, InMax2 g -> IsVeronese (toFun g)
  map_add : forall g1 g2, InMax2 g1 -> InMax2 g2 -> toFun (add2 g1 g2) = add2 (toFun g1) (toFun g2)
  map_smul : forall a g, IsVeronese a -> InMax2 g -> toFun (mul2 a g) = mul2 a (toFun g)

-- A_k-linear functionals (m_{A_k})^v -> A_k
structure MaxDoubleDual where
  toFun : MaxDual -> PS2
  maps_veronese : forall phi, IsVeronese (toFun phi)
  map_smul_eq : forall (a b : PS2) (phi1 phi2 : MaxDual),
    IsVeronese a -> IsVeronese b ->
    (forall g, InMax2 g -> mul2 a (phi1.toFun g) = mul2 b (phi2.toFun g)) ->
    mul2 a (toFun phi1) = mul2 b (toFun phi2)

def evalMax (g : PS2) (hg : InMax2 g) : MaxDoubleDual where
  toFun phi := phi.toFun g
  maps_veronese phi := phi.maps_veronese g hg
  map_smul_eq _ _ _ _ _ _ h := h g hg

theorem main :
    -- Part 1: On the total space A = Z[[xy - z(z+t)]], the rank-1 ideal J = (x^2, xz, z^2) is reflexive
    -- (canonical evaluation ev : J -> J^{vv} is bijective)
    ((forall f1 f2 (hf1 : InJ4 f1) (hf2 : InJ4 f2),
        (forall phi, (evalJ f1 hf1).toFun phi = (evalJ f2 hf2).toFun phi) -> f1 = f2) /\
     (forall Psi : SegreJDoubleDual,
        exists f, exists hf : InJ4 f, forall phi, (evalJ f hf).toFun phi = Psi.toFun phi)) /\
    -- Part 2: On the generic fiber A_K = A[t^{-1}], the localization J_K is reflexive
    -- (canonical evaluation ev_K : J_K -> (J_K)^{vv} is bijective up to LocEquiv)
    ((forall p1 p2 (hp1 : InJK p1) (hp2 : InJK p2),
        (forall phi, LocEquiv ((evalJK p1 hp1).toFun phi) ((evalJK p2 hp2).toFun phi)) ->
        LocEquiv p1 p2) /\
     (forall Psi : LocJDoubleDual,
        exists p, exists hp : InJK p,
          forall phi, LocEquiv ((evalJK p hp).toFun phi) (Psi.toFun phi))) /\
    -- Part 3: Specialization A -> A_k = A/tA kills t, satisfies J cap tA = tJ (so J/tJ = specMap(J)),
    -- and maps J onto u^2 * m_{A_k} (isomorphic to the maximal ideal m_{A_k} of the quadric cone A_k)
    ((forall f, IsSegre f -> specMap (mul4 tElem4 f) = fun _ _ => 0) /\
     (forall f, IsSegre f -> (InJ4 (mul4 tElem4 f) <-> InJ4 f)) /\
     (forall f, InJ4 f -> exists g, InMax2 g /\ specMap f = shiftU2 g) /\
     (forall g, InMax2 g -> exists f, InJ4 f /\ specMap f = shiftU2 g)) /\
    -- Part 4: On the special fiber A_k = Z[[u^2, uv, v^2]], the restriction J/tJ = m_{A_k}
    -- is NOT reflexive (canonical evaluation ev_k : m_{A_k} -> (m_{A_k})^{vv} is NOT surjective)
    (exists Psi : MaxDoubleDual,
      forall g (hg : InMax2 g), ¬ (forall phi, (evalMax g hg).toFun phi = Psi.toFun phi)) := by
  sorry

end OMA.S_mo_364828
