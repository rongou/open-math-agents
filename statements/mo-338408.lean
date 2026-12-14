import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_338408

/-!
# Formalization of MathOverflow 338408: Cohomology of sheaves on X union_Z Y

Given two closed immersions Z -> X and Z -> Y and the Ferrand/Milnor pushout W = X union_Z Y,
the structure sheaves fit into the short exact sequence
  0 -> O_W -> O_X (+) O_Y -> O_Z -> 0.
Even when X and Y are smooth, W is singular along Z, so O_X need not have finite projective
dimension over O_W. This formalization captures:
1. For any Milnor-Ferrand gluing ring R = A x_C B (exact 0 -> R -> A x B -> C -> 0) and any
   finite-rank free R-resolution P of an R-module M:
   - Ideal orthogonality I_X * I_Y = 0, I_X cap I_Y = 0, and canonical isomorphisms
     I_X ~ ker(B -> C) and I_Y ~ ker(A -> C).
   - The full Mayer-Vietoris long exact sequence for Ext^n_R(M, -) applied to
     0 -> R -> A (+) B -> C -> 0, including existence, uniqueness, and additivity of the
     connecting relation partial^n : Ext^n_R(M, C) -> Ext^{n+1}_R(M, R), and exactness at
     every position.
   - Whenever the higher derived dual vanishes (Ext^n_R(M, R) = 0 for all n >= 1), the map
     delta_*^n : Ext^n_R(M, A (+) B) -> Ext^n_R(M, C) is bijective for all n >= 1.
2. For any commutative ring R with elements x, y satisfying ann(y) = (x) and ann(x) = (y),
   the 2-periodic free R-resolution of R/(y) has derived dual concentrated in degree 0
   (Ext^0(R/(y), R) ~ (x), Ext^n(R/(y), R) = 0 for n >= 1) and 2-periodic Ext^n(R/(y), N)
   for all n >= 1 and all R-modules N.
3. Explicit non-degenerate geometric witness W = A^1_x union_{0} A^1_y over F_2
   (R = F_2[x,y]/(xy), A = F_2[x], B = F_2[y], C = F_2): A and B are integral domains
   (smooth components) while R has zero divisors x * y = 0 (singular gluing), with complete
   canonical computations of Ext^*_W(O_X, O_X), Ext^*_W(O_X, O_Y), Ext^*_W(O_X, O_W),
   and Ext^*_W(O_X, O_Z).
-/

/-- A commutative ring with 1. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring homomorphism between commutative rings. -/
structure RingHomData (R S : CommRingData) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- A module over a commutative ring R. -/
structure RMod (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An R-linear map between R-modules. -/
structure RLinMap {R : CommRingData} (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Restriction of scalars along a ring homomorphism R -> S, viewing S as an R-module. -/
abbrev restrictMod {R S : CommRingData} (f : RingHomData R S) : RMod R where
  Carrier := S.Carrier
  zero := S.zero
  add := S.add
  neg := S.neg
  smul := fun r s => S.mul (f.toFun r) s
  add_assoc := S.add_assoc
  zero_add := S.zero_add
  add_comm := S.add_comm
  add_neg := S.add_neg
  one_smul := fun s => by rw [f.map_one, S.one_mul]
  mul_smul := fun r1 r2 s => by rw [f.map_mul, S.mul_assoc]
  smul_add := fun r s1 s2 => S.left_distrib (f.toFun r) s1 s2
  add_smul := fun r1 r2 s => by
    rw [f.map_add, S.mul_comm, S.left_distrib, S.mul_comm s, S.mul_comm s]

/-- The regular R-module R over itself. -/
abbrev regMod (R : CommRingData) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_neg := R.add_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := fun r s x => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm x, R.mul_comm x]

/-- Direct sum M (+) N of two R-modules. -/
abbrev dirSumMod {R : CommRingData} (M N : RMod R) : RMod R where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add := fun p q => (M.add p.1 q.1, N.add p.2 q.2)
  neg := fun p => (M.neg p.1, N.neg p.2)
  smul := fun r p => (M.smul r p.1, N.smul r p.2)
  add_assoc := fun p q t => Prod.ext (M.add_assoc p.1 q.1 t.1) (N.add_assoc p.2 q.2 t.2)
  zero_add := fun p => Prod.ext (M.zero_add p.1) (N.zero_add p.2)
  add_comm := fun p q => Prod.ext (M.add_comm p.1 q.1) (N.add_comm p.2 q.2)
  add_neg := fun p => Prod.ext (M.add_neg p.1) (N.add_neg p.2)
  one_smul := fun p => Prod.ext (M.one_smul p.1) (N.one_smul p.2)
  mul_smul := fun r s p => Prod.ext (M.mul_smul r s p.1) (N.mul_smul r s p.2)
  smul_add := fun r p q => Prod.ext (M.smul_add r p.1 q.1) (N.smul_add r p.2 q.2)
  add_smul := fun r s p => Prod.ext (M.add_smul r s p.1) (N.add_smul r s p.2)

/-- A Milnor-Ferrand gluing square of commutative rings:
    0 -> R --(piX, piY)--> A x B --(qX - qY)--> C -> 0 is exact, with qX, qY surjective. -/
structure MilnorGluingData where
  R : CommRingData
  A : CommRingData
  B : CommRingData
  C : CommRingData
  piX : RingHomData R A
  piY : RingHomData R B
  qX : RingHomData A C
  qY : RingHomData B C
  comm : ∀ r, qX.toFun (piX.toFun r) = qY.toFun (piY.toFun r)
  qX_surj : ∀ c, ∃ a, qX.toFun a = c
  qY_surj : ∀ c, ∃ b, qY.toFun b = c
  pullback_inj : ∀ r1 r2, piX.toFun r1 = piX.toFun r2 → piY.toFun r1 = piY.toFun r2 → r1 = r2
  pullbackLift : ∀ a b, qX.toFun a = qY.toFun b → R.Carrier
  pullbackLift_piX : ∀ a b (h : qX.toFun a = qY.toFun b), piX.toFun (pullbackLift a b h) = a
  pullbackLift_piY : ∀ a b (h : qX.toFun a = qY.toFun b), piY.toFun (pullbackLift a b h) = b

/-- Finite sum in a commutative ring over Fin m. -/
def ringSumFin (R : CommRingData) : ∀ m : Nat, (Fin m → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | m + 1, f => R.add (f ⟨m, Nat.lt_succ_self m⟩) (ringSumFin R m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))

/-- Finite-rank free cochain-dual complex (chain complex of finite-rank free R-modules):
    P_{n+1} -> P_n represented by its matrix mat n : Fin (rank (n+1)) -> Fin (rank n) -> R. -/
structure FreeResData (R : CommRingData) where
  rank : Nat → Nat
  mat : ∀ n : Nat, Fin (rank (n + 1)) → Fin (rank n) → R.Carrier
  comp_zero : ∀ (n : Nat) (k : Fin (rank (n + 2))) (i : Fin (rank n)),
    ringSumFin R (rank (n + 1)) (fun j => R.mul (mat (n + 1) k j) (mat n j i)) = R.zero

/-- Finite sum in an R-module over Fin m. -/
def modSumFin {R : CommRingData} (N : RMod R) : ∀ m : Nat, (Fin m → N.Carrier) → N.Carrier
  | 0, _ => N.zero
  | m + 1, f => N.add (f ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))

/-- Cochain differential on Hom_R(P_n, N) = (Fin (P.rank n) -> N) -> (Fin (P.rank (n+1)) -> N). -/
def homDiff {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (f : Fin (P.rank n) → N.Carrier) : Fin (P.rank (n + 1)) → N.Carrier :=
  fun k => modSumFin N (P.rank n) (fun i => N.smul (P.mat n k i) (f i))

/-- Degree-n cocycles of Hom_R(P_bullet, N). -/
abbrev Cocycle {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat) : Type :=
  { f : Fin (P.rank n) → N.Carrier // homDiff P N n f = fun _ => N.zero }

/-- Coboundary predicate on Hom_R(P_n, N). -/
def IsCoboundary {R : CommRingData} (P : FreeResData R) (N : RMod R) :
    ∀ n : Nat, (Fin (P.rank n) → N.Carrier) → Prop
  | 0, f => f = fun _ => N.zero
  | n + 1, f => ∃ g : Fin (P.rank n) → N.Carrier, homDiff P N n g = f

/-- Cohomology equivalence relation on Cocycle P N n. -/
def CohomRel {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (z1 z2 : Cocycle P N n) : Prop :=
  IsCoboundary P N n (fun i => N.add (z1.1 i) (N.neg (z2.1 i)))

/-- Ext^n_R(P, N) defined as H^n(Hom_R(P_bullet, N)). -/
abbrev Ext {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat) : Type :=
  Quot (CohomRel P N n)

/-- Zero class in Ext^n_R(P, N). -/
def extZero {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat) : Ext P N n :=
  Quot.mk (CohomRel P N n) ⟨fun _ => N.zero, by
    funext k
    change modSumFin N (P.rank n) (fun i => N.smul (P.mat n k i) N.zero) = N.zero
    have hsmul0 : ∀ r : R.Carrier, N.smul r N.zero = N.zero := fun r => by
      have h1 : N.smul r N.zero = N.add (N.smul r N.zero) (N.smul r N.zero) := by
        have h0 : N.zero = N.add N.zero N.zero := (N.zero_add N.zero).symm
        conv => lhs; rw [h0]
        exact N.smul_add r N.zero N.zero
      have h2 := congrArg (fun u => N.add u (N.neg (N.smul r N.zero))) h1
      rw [N.add_neg, N.add_assoc, N.add_neg, N.add_comm, N.zero_add] at h2
      exact h2.symm
    have hsum : ∀ (m : Nat) (g : Fin m → N.Carrier), (∀ j, g j = N.zero) → modSumFin N m g = N.zero := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro g hg
        change N.add (g ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _) = N.zero
        rw [hg ⟨m, Nat.lt_succ_self m⟩, N.zero_add]
        exact ih _ (fun j => hg _)
    exact hsum (P.rank n) _ (fun i => hsmul0 (P.mat n k i))⟩

/-- Pushforward of cocycles along an R-linear map phi : M -> N. -/
def mapCocycle {R : CommRingData} (P : FreeResData R) {M N : RMod R} (phi : RLinMap M N) (n : Nat)
    (z : Cocycle P M n) : Cocycle P N n :=
  ⟨fun i => phi.toFun (z.1 i), by
    funext k
    have hmapSum : ∀ (m : Nat) (g : Fin m → M.Carrier),
        modSumFin N m (fun i => phi.toFun (g i)) = phi.toFun (modSumFin M m g) := by
      intro m
      induction m with
      | zero => intro _; exact phi.map_zero.symm
      | succ m ih =>
        intro g
        change N.add (phi.toFun (g ⟨m, Nat.lt_succ_self m⟩)) (modSumFin N m _) =
          phi.toFun (M.add (g ⟨m, Nat.lt_succ_self m⟩) (modSumFin M m _))
        rw [ih, phi.map_add]
    have hsm : (fun i => N.smul (P.mat n k i) (phi.toFun (z.1 i))) =
        (fun i => phi.toFun (M.smul (P.mat n k i) (z.1 i))) := by
      funext i; exact (phi.map_smul (P.mat n k i) (z.1 i)).symm
    change modSumFin N (P.rank n) (fun i => N.smul (P.mat n k i) (phi.toFun (z.1 i))) = N.zero
    rw [hsm, hmapSum]
    have hz : modSumFin M (P.rank n) (fun i => M.smul (P.mat n k i) (z.1 i)) = M.zero :=
      congrFun z.2 k
    rw [hz, phi.map_zero]⟩

/-- Induced map on Ext along an R-linear map phi : M -> N. -/
def extMap {R : CommRingData} (P : FreeResData R) {M N : RMod R} (phi : RLinMap M N) (n : Nat) :
    Ext P M n → Ext P N n :=
  Quot.lift (fun z => Quot.mk (CohomRel P N n) (mapCocycle P phi n z)) (by
    intro z1 z2 hrel
    apply Quot.sound
    have hneg : ∀ x : M.Carrier, phi.toFun (M.neg x) = N.neg (phi.toFun x) := fun x => by
      have h1 : N.add (phi.toFun x) (phi.toFun (M.neg x)) = N.zero := by
        rw [← phi.map_add, M.add_neg, phi.map_zero]
      have h2 := congrArg (fun u => N.add (N.neg (phi.toFun x)) u) h1
      rw [← N.add_assoc, N.add_comm (N.neg (phi.toFun x)) (phi.toFun x), N.add_neg, N.zero_add,
        N.add_comm, N.zero_add] at h2
      exact h2
    have hsub : (fun i => N.add (phi.toFun (z1.1 i)) (N.neg (phi.toFun (z2.1 i)))) =
        (fun i => phi.toFun (M.add (z1.1 i) (M.neg (z2.1 i)))) := by
      funext i; rw [phi.map_add, hneg]
    cases n with
    | zero =>
      change (fun i => N.add (phi.toFun (z1.1 i)) (N.neg (phi.toFun (z2.1 i)))) = fun _ => N.zero
      rw [hsub]
      funext i
      have h0 : M.add (z1.1 i) (M.neg (z2.1 i)) = M.zero := congrFun hrel i
      rw [h0, phi.map_zero]
    | succ m =>
      rcases hrel with ⟨g, hg⟩
      refine ⟨fun i => phi.toFun (g i), ?_⟩
      funext k
      have hmapSum : ∀ (l : Nat) (u : Fin l → M.Carrier),
          modSumFin N l (fun i => phi.toFun (u i)) = phi.toFun (modSumFin M l u) := by
        intro l
        induction l with
        | zero => intro _; exact phi.map_zero.symm
        | succ l ih =>
          intro u
          change N.add (phi.toFun (u ⟨l, Nat.lt_succ_self l⟩)) (modSumFin N l _) =
            phi.toFun (M.add (u ⟨l, Nat.lt_succ_self l⟩) (modSumFin M l _))
          rw [ih, phi.map_add]
      have hsm : (fun i => N.smul (P.mat m k i) (phi.toFun (g i))) =
          (fun i => phi.toFun (M.smul (P.mat m k i) (g i))) := by
        funext i; exact (phi.map_smul (P.mat m k i) (g i)).symm
      change modSumFin N (P.rank m) (fun i => N.smul (P.mat m k i) (phi.toFun (g i))) =
        N.add (phi.toFun (z1.1 k)) (N.neg (phi.toFun (z2.1 k)))
      have hgk : modSumFin M (P.rank m) (fun i => M.smul (P.mat m k i) (g i)) =
          M.add (z1.1 k) (M.neg (z2.1 k)) := congrFun hg k
      rw [hsm, hmapSum, hgk, phi.map_add, hneg])

/-- Canonical R-linear inclusion iota : R -> A (+) B in a Milnor gluing square. -/
def milnorIota (W : MilnorGluingData) :
    RLinMap (regMod W.R) (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) where
  toFun := fun r => (W.piX.toFun r, W.piY.toFun r)
  map_zero := Prod.ext W.piX.map_zero W.piY.map_zero
  map_add := fun r1 r2 => Prod.ext (W.piX.map_add r1 r2) (W.piY.map_add r1 r2)
  map_smul := fun r1 r2 => Prod.ext (W.piX.map_mul r1 r2) (W.piY.map_mul r1 r2)

/-- Canonical R-linear difference map delta : A (+) B -> C, (a, b) |-> qX(a) - qY(b). -/
def milnorDelta (W : MilnorGluingData) :
    RLinMap (dirSumMod (restrictMod W.piX) (restrictMod W.piY))
      (restrictMod (RingHomData.mk (fun r => W.qX.toFun (W.piX.toFun r))
        (by rw [W.piX.map_zero, W.qX.map_zero])
        (by rw [W.piX.map_one, W.qX.map_one])
        (fun a b => by rw [W.piX.map_add, W.qX.map_add])
        (fun a b => by rw [W.piX.map_mul, W.qX.map_mul]))) where
  toFun := fun p => W.C.add (W.qX.toFun p.1) (W.C.neg (W.qY.toFun p.2))
  map_zero := by
    change W.C.add (W.qX.toFun W.A.zero) (W.C.neg (W.qY.toFun W.B.zero)) = W.C.zero
    rw [W.qX.map_zero, W.qY.map_zero, W.C.add_neg]
  map_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    change W.C.add (W.qX.toFun (W.A.add a1 a2)) (W.C.neg (W.qY.toFun (W.B.add b1 b2))) =
      W.C.add (W.C.add (W.qX.toFun a1) (W.C.neg (W.qY.toFun b1)))
        (W.C.add (W.qX.toFun a2) (W.C.neg (W.qY.toFun b2)))
    rw [W.qX.map_add, W.qY.map_add]
    have hneg_add : ∀ u v : W.C.Carrier, W.C.neg (W.C.add u v) = W.C.add (W.C.neg u) (W.C.neg v) := fun u v => by
      have h1 : W.C.add (W.C.add u v) (W.C.add (W.C.neg u) (W.C.neg v)) = W.C.zero := by
        rw [W.C.add_assoc, ← W.C.add_assoc v, W.C.add_comm v (W.C.neg u), W.C.add_assoc (W.C.neg u),
          W.C.add_neg, W.C.add_comm (W.C.neg u) W.C.zero, W.C.zero_add, W.C.add_neg]
      have h2 := congrArg (fun t => W.C.add (W.C.neg (W.C.add u v)) t) h1
      rw [← W.C.add_assoc, W.C.add_comm (W.C.neg (W.C.add u v)) (W.C.add u v), W.C.add_neg,
        W.C.zero_add, W.C.add_comm (W.C.neg (W.C.add u v)) W.C.zero, W.C.zero_add] at h2
      exact h2.symm
    rw [hneg_add]
    rw [W.C.add_assoc (W.qX.toFun a1), ← W.C.add_assoc (W.qX.toFun a2),
      W.C.add_comm (W.qX.toFun a2) (W.C.neg (W.qY.toFun b1)),
      W.C.add_assoc (W.C.neg (W.qY.toFun b1)), ← W.C.add_assoc (W.qX.toFun a1)]
  map_smul := fun r ⟨a1, b1⟩ => by
    change W.C.add (W.qX.toFun (W.A.mul (W.piX.toFun r) a1))
        (W.C.neg (W.qY.toFun (W.B.mul (W.piY.toFun r) b1))) =
      W.C.mul (W.qX.toFun (W.piX.toFun r))
        (W.C.add (W.qX.toFun a1) (W.C.neg (W.qY.toFun b1)))
    rw [W.qX.map_mul, W.qY.map_mul, ← W.comm r, W.C.left_distrib]
    have hmul_neg : ∀ u v : W.C.Carrier, W.C.mul u (W.C.neg v) = W.C.neg (W.C.mul u v) := fun u v => by
      have h1 : W.C.add (W.C.mul u v) (W.C.mul u (W.C.neg v)) = W.C.zero := by
        rw [← W.C.left_distrib, W.C.add_neg]
        have h0 : W.C.mul u W.C.zero = W.C.add (W.C.mul u W.C.zero) (W.C.mul u W.C.zero) := by
          conv => lhs; rw [← W.C.zero_add W.C.zero]
          exact W.C.left_distrib u W.C.zero W.C.zero
        have h2 := congrArg (fun t => W.C.add t (W.C.neg (W.C.mul u W.C.zero))) h0
        rw [W.C.add_neg, W.C.add_assoc, W.C.add_neg, W.C.add_comm, W.C.zero_add] at h2
        exact h2.symm
      have h2 := congrArg (fun t => W.C.add (W.C.neg (W.C.mul u v)) t) h1
      rw [← W.C.add_assoc, W.C.add_comm (W.C.neg (W.C.mul u v)) (W.C.mul u v), W.C.add_neg,
        W.C.zero_add, W.C.add_comm, W.C.zero_add] at h2
      exact h2
    rw [hmul_neg]

/-- The R-module structure on C in a Milnor gluing square via qX o piX. -/
abbrev milnorCMod (W : MilnorGluingData) : RMod W.R :=
  restrictMod (RingHomData.mk (fun r => W.qX.toFun (W.piX.toFun r))
    (by rw [W.piX.map_zero, W.qX.map_zero])
    (by rw [W.piX.map_one, W.qX.map_one])
    (fun a b => by rw [W.piX.map_add, W.qX.map_add])
    (fun a b => by rw [W.piX.map_mul, W.qX.map_mul]))

/-- Connecting relation partial^n(q) = k in the Mayer-Vietoris long exact sequence
    for 0 -> R -> A (+) B -> C -> 0 applied to Hom_R(P_bullet, -). -/
def MilnorConnectingRel (W : MilnorGluingData) (P : FreeResData W.R) (n : Nat)
    (q : Ext P (milnorCMod W) n) (k : Ext P (regMod W.R) (n + 1)) : Prop :=
  ∃ (qz : Cocycle P (milnorCMod W) n)
    (e : Fin (P.rank n) → (dirSumMod (restrictMod W.piX) (restrictMod W.piY)).Carrier)
    (kz : Cocycle P (regMod W.R) (n + 1)),
    Quot.mk (CohomRel P (milnorCMod W) n) qz = q ∧
    (∀ i, (milnorDelta W).toFun (e i) = qz.1 i) ∧
    (∀ j, (milnorIota W).toFun (kz.1 j) =
      homDiff P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n e j) ∧
    Quot.mk (CohomRel P (regMod W.R) (n + 1)) kz = k

/-- The 2-periodic rank-1 free resolution ... -> R --*x--> R --*y--> R of R/(y),
    for a ring R with x * y = 0. -/
def periodicFreeRes (R : CommRingData) (x y : R.Carrier) (hxy : R.mul x y = R.zero) :
    FreeResData R where
  rank := fun _ => 1
  mat := fun n _ _ => if n % 2 = 0 then y else x
  comp_zero := fun n _ _ => by
    change R.add (R.mul (if (n + 1) % 2 = 0 then y else x) (if n % 2 = 0 then y else x)) R.zero = R.zero
    rw [R.add_comm, R.zero_add]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      rw [if_pos h, if_neg h1]
      exact hxy
    · have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h1, R.mul_comm]
      exact hxy

/-- An integral domain predicate on CommRingData. -/
def IsDomain (R : CommRingData) : Prop :=
  R.one ≠ R.zero ∧ ∀ a b, R.mul a b = R.zero → a = R.zero ∨ b = R.zero

/-- Main theorem for MathOverflow 338408:
    1. General Milnor-Ferrand gluing: ideal orthogonality, canonical ideal identifications,
       full Mayer-Vietoris long exact sequence for Ext^n_R(M, -) on 0 -> R -> A (+) B -> C -> 0,
       and bijectivity of delta_*^n (n >= 1) under derived-dual vanishing.
    2. General 2-periodic resolution of R/(y) when ann(y) = (x) and ann(x) = (y):
       derived dual concentrated in degree 0 (Ext^0 ~ (x), Ext^{>=1} = 0) and 2-periodicity
       of Ext^n(R/(y), N) for n >= 1.
    3. Non-degenerate geometric witness W = A^1_x union_{0} A^1_y over F_2: smooth domain
       components A, B glued to singular non-domain R, with complete canonical computations of
       Ext^*_W(O_X, O_X), Ext^*_W(O_X, O_Y), Ext^*_W(O_X, O_W), and Ext^*_W(O_X, O_Z). -/
theorem main :
    -- Part 1: General Milnor-Ferrand gluing ideals & Mayer-Vietoris LES
    (∀ (W : MilnorGluingData),
      -- (1a) Ideal orthogonality and trivial intersection
      (∀ r1 r2, W.piX.toFun r1 = W.A.zero → W.piY.toFun r2 = W.B.zero → W.R.mul r1 r2 = W.R.zero) ∧
      (∀ r, W.piX.toFun r = W.A.zero → W.piY.toFun r = W.B.zero → r = W.R.zero) ∧
      -- (1b) Canonical isomorphisms I_X ~ ker(qY) and I_Y ~ ker(qX)
      (∃ eX : { r : W.R.Carrier // W.piX.toFun r = W.A.zero } ≃
              { b : W.B.Carrier // W.qY.toFun b = W.C.zero },
        ∀ r, (eX r).1 = W.piY.toFun r.1) ∧
      (∃ eY : { r : W.R.Carrier // W.piY.toFun r = W.B.zero } ≃
              { a : W.A.Carrier // W.qX.toFun a = W.C.zero },
        ∀ r, (eY r).1 = W.piX.toFun r.1) ∧
      -- (1c) Full Mayer-Vietoris LES for every finite-rank free resolution P
      (∀ (P : FreeResData W.R),
        -- Injectivity at degree 0
        (∀ k : Ext P (regMod W.R) 0,
          extMap P (milnorIota W) 0 k = extZero P _ 0 → k = extZero P (regMod W.R) 0) ∧
        -- Connecting relation is total and functional, and exact at all 3 positions for every n
        (∀ n : Nat,
          (∀ q : Ext P (milnorCMod W) n,
            (∃ k, MilnorConnectingRel W P n q k) ∧
            (∀ k1 k2, MilnorConnectingRel W P n q k1 → MilnorConnectingRel W P n q k2 → k1 = k2)) ∧
          (∀ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
            extMap P (milnorDelta W) n e = extZero P (milnorCMod W) n ↔
            ∃ k : Ext P (regMod W.R) n, extMap P (milnorIota W) n k = e) ∧
          (∀ q : Ext P (milnorCMod W) n,
            MilnorConnectingRel W P n q (extZero P (regMod W.R) (n + 1)) ↔
            ∃ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
              extMap P (milnorDelta W) n e = q) ∧
          (∀ k : Ext P (regMod W.R) (n + 1),
            extMap P (milnorIota W) (n + 1) k = extZero P _ (n + 1) ↔
            ∃ q : Ext P (milnorCMod W) n, MilnorConnectingRel W P n q k)) ∧
        -- (1d) Derived-dual vanishing implies delta_*^n is bijective for all n >= 1
        ((∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod W.R) n, k = extZero P (regMod W.R) n) →
          ∀ n : Nat, 1 ≤ n →
            (∀ e1 e2, extMap P (milnorDelta W) n e1 = extMap P (milnorDelta W) n e2 → e1 = e2) ∧
            (∀ q, ∃ e, extMap P (milnorDelta W) n e = q)))) ∧
    -- Part 2: General 2-periodic hypersurface/nodal resolution of R/(y)
    (∀ (R : CommRingData) (x y : R.Carrier)
       (hxy : R.mul x y = R.zero)
       (hann_y : ∀ r, R.mul y r = R.zero → ∃ s, R.mul x s = r)
       (hann_x : ∀ r, R.mul x r = R.zero → ∃ s, R.mul y s = r),
      let P := periodicFreeRes R x y hxy
      -- (2a) Derived dual concentrated in degree 0: Ext^0 ~ ann(y), Ext^{>=1} = 0
      (∃ e0 : Ext P (regMod R) 0 ≃ { r : R.Carrier // R.mul y r = R.zero },
        ∀ z : Cocycle P (regMod R) 0, (e0 (Quot.mk _ z)).1 = z.1 ⟨0, Nat.lt_succ_self 0⟩) ∧
      (∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod R) n, k = extZero P (regMod R) n) ∧
      -- (2b) 2-periodicity of Ext^n(R/(y), N) for every R-module N and every n >= 1
      (∀ (N : RMod R) (n : Nat), 1 ≤ n →
        ∃ ePer : Ext P N (n + 2) ≃ Ext P N n,
          ∀ z : Cocycle P N (n + 2),
            ePer (Quot.mk _ z) = Quot.mk _ ⟨z.1, by
              funext k
              have hk : modSumFin N 1 (fun i => N.smul (if (n + 2) % 2 = 0 then y else x) (z.1 i)) = N.zero :=
                congrFun z.2 k
              rw [Nat.add_mod_right] at hk
              exact hk⟩)) ∧
    -- Part 3: Explicit non-degenerate witness W = A^1_x union_{0} A^1_y over F_2
    (∃ (W : MilnorGluingData) (x y : W.R.Carrier) (hxy : W.R.mul x y = W.R.zero),
      -- Smooth domain components, singular non-domain gluing
      IsDomain W.A ∧ IsDomain W.B ∧
      x ≠ W.R.zero ∧ y ≠ W.R.zero ∧ ¬ IsDomain W.R ∧
      (∀ r, W.R.mul y r = W.R.zero ↔ W.piY.toFun r = W.B.zero) ∧
      (∀ r, W.R.mul x r = W.R.zero ↔ W.piX.toFun r = W.A.zero) ∧
      (∀ r, W.R.mul y r = W.R.zero → ∃ s, W.R.mul x s = r) ∧
      (∀ r, W.R.mul x r = W.R.zero → ∃ s, W.R.mul y s = r) ∧
      let P := periodicFreeRes W.R x y hxy
      -- C is the field F_2 (2 elements, 1 != 0)
      (∃ eF2 : W.C.Carrier ≃ Bool, eF2 W.C.zero = false ∧ eF2 W.C.one = true) ∧
      -- (3a) Derived endomorphisms Ext^*_W(O_X, O_X): O_X in deg 0, 0 in odd deg, O_Z in even deg >= 2
      (∃ e0 : Ext P (restrictMod W.piX) 0 ≃ W.A.Carrier,
        ∀ z : Cocycle P (restrictMod W.piX) 0, e0 (Quot.mk _ z) = z.1 ⟨0, Nat.lt_succ_self 0⟩) ∧
      (∀ m : Nat, ∀ z : Ext P (restrictMod W.piX) (2 * m + 1),
        z = extZero P (restrictMod W.piX) (2 * m + 1)) ∧
      (∀ m : Nat, ∃ eEven : Ext P (restrictMod W.piX) (2 * m + 2) ≃ W.C.Carrier,
        ∀ z : Cocycle P (restrictMod W.piX) (2 * m + 2),
          eEven (Quot.mk _ z) = W.qX.toFun (z.1 ⟨0, Nat.lt_succ_self 0⟩)) ∧
      -- (3b) Cross-component Ext^*_W(O_X, O_Y): 0 in deg 0 and even deg >= 2, O_Z in odd deg
      (∀ z : Ext P (restrictMod W.piY) 0, z = extZero P (restrictMod W.piY) 0) ∧
      (∀ m : Nat, ∃ eOdd : Ext P (restrictMod W.piY) (2 * m + 1) ≃ W.C.Carrier,
        ∀ z : Cocycle P (restrictMod W.piY) (2 * m + 1),
          eOdd (Quot.mk _ z) = W.qY.toFun (z.1 ⟨0, Nat.lt_succ_self 0⟩)) ∧
      (∀ m : Nat, ∀ z : Ext P (restrictMod W.piY) (2 * m + 2),
        z = extZero P (restrictMod W.piY) (2 * m + 2)) ∧
      -- (3c) Derived dual Ext^*_W(O_X, O_W): non-trivial in deg 0, zero in all deg >= 1
      (∃ u0 : Ext P (regMod W.R) 0, u0 ≠ extZero P (regMod W.R) 0) ∧
      (∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod W.R) n, k = extZero P (regMod W.R) n) ∧
      -- (3d) Ext^*_W(O_X, O_Z) ~ O_Z in every degree n >= 0
      (∀ n : Nat, ∃ eC : Ext P (milnorCMod W) n ≃ W.C.Carrier,
        ∀ z : Cocycle P (milnorCMod W) n,
          eC (Quot.mk _ z) = z.1 ⟨0, Nat.lt_succ_self 0⟩)) := by
  sorry

end OMA.S_mo_338408
