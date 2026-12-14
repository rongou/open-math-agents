import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_44995

/-!
# Leray-Hirsch Theorem for Homology (MO 44995)

We formalize the homology analogue of the Leray-Hirsch theorem for a fiber bundle
F -> E -> B over a commutative ring R, together with its exact Kronecker duality
with cohomology Leray-Hirsch, H*(B)-module equivariance, fiber-inclusion
compatibility, and non-degenerate positive and negative topological witnesses
(the twisted Hirzebruch CP^1-bundle over S^2 and the Hopf fibration S^1 -> S^3 -> S^2).
-/

/-! ### Algebraic Infrastructure -/

/-- A commutative ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A left R-module over a commutative ring R. -/
structure RMod (R : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul R.one a = a

/-- An R-linear map between R-modules. -/
structure RModHom {R : CRing} (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- The base ring R viewed as an R-module over itself. -/
abbrev baseRMod (R : CRing) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_left_neg := R.add_left_neg
  add_comm := R.add_comm
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

/-- A unital associative R-algebra (modeling cohomology rings with cup product). -/
structure RAlg (R : CRing) extends RMod R where
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_mul_assoc : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  mul_smul_comm : ∀ r a b, mul a (smul r b) = smul r (mul a b)

/-- A unital R-algebra homomorphism. -/
structure RAlgHom {R : CRing} (A B : RAlg R) extends RModHom A.toRMod B.toRMod where
  map_one : toFun A.one = B.one
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)

/-- The base ring R viewed as an R-algebra. -/
abbrev baseRAlg (R : CRing) : RAlg R where
  toRMod := baseRMod R
  one := R.one
  mul := R.mul
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  smul_mul_assoc := R.mul_assoc
  mul_smul_comm := fun r a b => by rw [← R.mul_assoc, R.mul_comm a r, R.mul_assoc]

/-- Finite sum in an R-module indexed by Fin n. -/
def finSum {R : CRing} (M : RMod R) : ∀ {n : Nat}, (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (f ⟨0, Nat.zero_lt_succ _⟩)
      (finSum M (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

/-- Product R-module of n copies of M (modeling M tensor_R R^n). -/
abbrev finPowMod {R : CRing} (M : RMod R) (n : Nat) : RMod R where
  Carrier := Fin n → M.Carrier
  zero := fun _ => M.zero
  add := fun f g i => M.add (f i) (g i)
  neg := fun f i => M.neg (f i)
  smul := fun r f i => M.smul r (f i)
  add_assoc := fun a b c => funext fun i => M.add_assoc (a i) (b i) (c i)
  zero_add := fun a => funext fun i => M.zero_add (a i)
  add_zero := fun a => funext fun i => M.add_zero (a i)
  add_left_neg := fun a => funext fun i => M.add_left_neg (a i)
  add_comm := fun a b => funext fun i => M.add_comm (a i) (b i)
  smul_add := fun r a b => funext fun i => M.smul_add r (a i) (b i)
  add_smul := fun r s a => funext fun i => M.add_smul r s (a i)
  mul_smul := fun r s a => funext fun i => M.mul_smul r s (a i)
  one_smul := fun a => funext fun i => M.one_smul (a i)

/-! ### Cap-Product Modules, Kronecker Pairings, and Fiber Bundle Data -/

/-- A homology R-module H paired with a cohomology R-algebra A via a cap product
and a Kronecker evaluation pairing satisfying cap-cup adjointness
<a cup b, h> = <a, b cap h>. -/
structure CapPairing (R : CRing) (A : RAlg R) where
  H : RMod R
  cap : A.Carrier → H.Carrier → H.Carrier
  kron : A.Carrier → H.Carrier → R.Carrier
  cap_add_left : ∀ a b h, cap (A.add a b) h = H.add (cap a h) (cap b h)
  cap_add_right : ∀ a h1 h2, cap a (H.add h1 h2) = H.add (cap a h1) (cap a h2)
  cap_mul : ∀ a b h, cap (A.mul a b) h = cap a (cap b h)
  cap_one : ∀ h, cap A.one h = h
  cap_smul_left : ∀ r a h, cap (A.smul r a) h = H.smul r (cap a h)
  cap_smul_right : ∀ r a h, cap a (H.smul r h) = H.smul r (cap a h)
  kron_add_left : ∀ a b h, kron (A.add a b) h = R.add (kron a h) (kron b h)
  kron_add_right : ∀ a h1 h2, kron a (H.add h1 h2) = R.add (kron a h1) (kron a h2)
  kron_smul_left : ∀ r a h, kron (A.smul r a) h = R.mul r (kron a h)
  kron_smul_right : ∀ r a h, kron a (H.smul r h) = R.mul r (kron a h)
  kron_cap : ∀ a b h, kron (A.mul a b) h = kron a (cap b h)

/-- Homology reflexivity (Universal Coefficient duality H_* ~ Hom_R(H^*, R)). -/
structure DualReflexive {R : CRing} {A : RAlg R} (P : CapPairing R A) where
  repr : RModHom A.toRMod (baseRMod R) → P.H.Carrier
  kron_repr : ∀ (lam : RModHom A.toRMod (baseRMod R)) (a : A.Carrier),
    P.kron a (repr lam) = lam.toFun a
  kron_ext : ∀ (h1 h2 : P.H.Carrier),
    (∀ a : A.Carrier, P.kron a h1 = P.kron a h2) → h1 = h2

/-- Cohomology reflexivity (Universal Coefficient duality H^* ~ Hom_R(H_*, R)). -/
structure CohDualReflexive {R : CRing} {A : RAlg R} (P : CapPairing R A) where
  reprCoh : RModHom P.H (baseRMod R) → A.Carrier
  kron_reprCoh : ∀ (mu : RModHom P.H (baseRMod R)) (h : P.H.Carrier),
    P.kron (reprCoh mu) h = mu.toFun h
  kron_ext_left : ∀ (a1 a2 : A.Carrier),
    (∀ h : P.H.Carrier, P.kron a1 h = P.kron a2 h) → a1 = a2

/-- Cohomology and homology data of a fiber bundle F -i-> E -p-> B over R. -/
structure FiberBundleDatum (R : CRing) where
  HB : RAlg R
  HE : RAlg R
  HF : RAlg R
  hB : CapPairing R HB
  hE : CapPairing R HE
  hF : CapPairing R HF
  pStar : RAlgHom HB HE
  iStar : RAlgHom HE HF
  pLower : RModHom hE.H hB.H
  iLower : RModHom hF.H hE.H
  augB : RAlgHom HB (baseRAlg R)
  ptB : hB.H.Carrier
  proj_formula : ∀ (b : HB.Carrier) (e : hE.H.Carrier),
    pLower.toFun (hE.cap (pStar.toFun b) e) = hB.cap b (pLower.toFun e)
  fiber_cap : ∀ (a : HE.Carrier) (f : hF.H.Carrier),
    iLower.toFun (hF.cap (iStar.toFun a) f) = hE.cap a (iLower.toFun f)
  kron_p : ∀ (b : HB.Carrier) (e : hE.H.Carrier),
    hE.kron (pStar.toFun b) e = hB.kron b (pLower.toFun e)
  kron_i : ∀ (a : HE.Carrier) (f : hF.H.Carrier),
    hE.kron a (iLower.toFun f) = hF.kron (iStar.toFun a) f
  pLower_iLower : ∀ (f : hF.H.Carrier),
    pLower.toFun (iLower.toFun f) = hB.H.smul (hF.kron HF.one f) ptB
  kron_ptB : ∀ (b : HB.Carrier), hB.kron b ptB = augB.toFun b
  pStar_central : ∀ (b : HB.Carrier) (a : HE.Carrier),
    HE.mul (pStar.toFun b) a = HE.mul a (pStar.toFun b)

/-- Kronecker delta in a commutative ring R. -/
def kronDelta (R : CRing) {n : Nat} (j k : Fin n) : R.Carrier :=
  if j = k then R.one else R.zero

/-- Leray-Hirsch section hypothesis: finitely many classes c_j in H*(E) whose
restrictions i*(c_j) form a free R-basis of H*(F) with dual basis gamma_j in H_*(F). -/
structure LerayHirschSection {R : CRing} (D : FiberBundleDatum R) (n : Nat) where
  c : Fin n → D.HE.Carrier
  gamma : Fin n → D.hF.H.Carrier
  dual_basis : ∀ j k : Fin n, D.hF.kron (D.iStar.toFun (c j)) (gamma k) = kronDelta R j k
  cohom_expand : ∀ a : D.HF.Carrier,
    a = finSum D.HF.toRMod (fun j => D.HF.smul (D.hF.kron a (gamma j)) (D.iStar.toFun (c j)))
  hom_expand : ∀ f : D.hF.H.Carrier,
    f = finSum D.hF.H (fun j => D.hF.H.smul (D.hF.kron (D.iStar.toFun (c j)) f) (gamma j))

/-- Canonical cohomology Leray-Hirsch map:
Phi : H*(B)^n -> H*(E),  (b_j)_j |-> sum_j p*(b_j) cup c_j. -/
def cohomLHMap {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n) :
    (Fin n → D.HB.Carrier) → D.HE.Carrier :=
  fun b => finSum D.HE.toRMod (fun j => D.HE.mul (D.pStar.toFun (b j)) (S.c j))

/-- Canonical homology Leray-Hirsch map:
Psi : H_*(E) -> H_*(B)^n (~ H_*(B) tensor_R H_*(F)),  e |-> (p_*(c_j cap e))_j. -/
def homLHMap {R : CRing} (D : FiberBundleDatum R) {n : Nat} (S : LerayHirschSection D n) :
    D.hE.H.Carrier → (Fin n → D.hB.H.Carrier) :=
  fun e j => D.pLower.toFun (D.hE.cap (S.c j) e)

/-! ### Concrete Witnesses over Z -/

/-- The commutative ring of integers Z. -/
abbrev intCRing : CRing where
  Carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Cohomology ring Z[t]/(t^2) (e.g. H*(S^2; Z) or H*(S^1; Z)). -/
abbrev dualNumAlg : RAlg intCRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  smul := fun r p => (r * p.1, r * p.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_zero := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  add_left_neg := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  smul_add := fun r a b => Prod.ext (Int.mul_add r a.1 b.1) (Int.mul_add r a.2 b.2)
  add_smul := fun r s a => Prod.ext (Int.add_mul r s a.1) (Int.add_mul r s a.2)
  mul_smul := fun r s a => Prod.ext (Int.mul_assoc r s a.1) (Int.mul_assoc r s a.2)
  one_smul := fun a => Prod.ext (Int.one_mul a.1) (Int.one_mul a.2)
  one := (1, 0)
  mul := fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1)
  mul_assoc := fun a b c => Prod.ext (Int.mul_assoc a.1 b.1 c.1) (by
    dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc])
  one_mul := fun a => Prod.ext (Int.one_mul a.1) (by dsimp only; simp)
  mul_one := fun a => Prod.ext (Int.mul_one a.1) (by dsimp only; simp)
  left_distrib := fun a b c => Prod.ext (Int.mul_add a.1 b.1 c.1) (by
    dsimp only; simp only [Int.mul_add]; omega)
  right_distrib := fun a b c => Prod.ext (Int.add_mul a.1 b.1 c.1) (by
    dsimp only; simp only [Int.add_mul]; omega)
  smul_mul_assoc := fun r a b => Prod.ext (Int.mul_assoc r a.1 b.1) (by
    dsimp only; simp only [Int.mul_add, Int.mul_assoc])
  mul_smul_comm := fun r a b => Prod.ext (by
    dsimp only; rw [← Int.mul_assoc, Int.mul_comm a.1 r, Int.mul_assoc]) (by
    dsimp only; simp only [Int.mul_add, ← Int.mul_assoc]
    rw [Int.mul_comm a.1 r, Int.mul_comm a.2 r])

/-- Homology cap-pairing for Z[t]/(t^2). -/
abbrev dualNumCap : CapPairing intCRing dualNumAlg where
  H := dualNumAlg.toRMod
  cap := fun a x => (a.1 * x.1 + a.2 * x.2, a.1 * x.2)
  kron := fun a x => a.1 * x.1 + a.2 * x.2
  cap_add_left := fun a b x => Prod.ext (by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc (a.1 * x.1), ← Int.add_assoc (b.1 * x.1),
      Int.add_comm (b.1 * x.1), Int.add_assoc (a.2 * x.2), ← Int.add_assoc (a.1 * x.1)])
    (Int.add_mul a.1 b.1 x.2)
  cap_add_right := fun a x y => Prod.ext (by
    rw [Int.mul_add, Int.mul_add, Int.add_assoc (a.1 * x.1), ← Int.add_assoc (a.1 * y.1),
      Int.add_comm (a.1 * y.1), Int.add_assoc (a.2 * x.2), ← Int.add_assoc (a.1 * x.1)])
    (Int.mul_add a.1 x.2 y.2)
  cap_mul := fun a b x => Prod.ext (by
    rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc])
    (Int.mul_assoc a.1 b.1 x.2)
  cap_one := fun x => Prod.ext (by rw [Int.one_mul, Int.zero_mul, Int.add_zero]) (Int.one_mul x.2)
  cap_smul_left := fun r a x => Prod.ext (by
    dsimp only; rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]) (by dsimp only; exact Int.mul_assoc r a.1 x.2)
  cap_smul_right := fun r a x => Prod.ext (by
    dsimp only
    rw [Int.mul_add, ← Int.mul_assoc a.1 r, Int.mul_comm a.1 r, Int.mul_assoc,
      ← Int.mul_assoc a.2 r, Int.mul_comm a.2 r, Int.mul_assoc]) (by
    dsimp only
    rw [← Int.mul_assoc a.1 r, Int.mul_comm a.1 r, Int.mul_assoc])
  kron_add_left := fun a b x => by
    dsimp only
    rw [Int.add_mul, Int.add_mul, Int.add_assoc (a.1 * x.1), ← Int.add_assoc (b.1 * x.1),
      Int.add_comm (b.1 * x.1), Int.add_assoc (a.2 * x.2), ← Int.add_assoc (a.1 * x.1)]
  kron_add_right := fun a x y => by
    dsimp only
    rw [Int.mul_add, Int.mul_add, Int.add_assoc (a.1 * x.1), ← Int.add_assoc (a.1 * y.1),
      Int.add_comm (a.1 * y.1), Int.add_assoc (a.2 * x.2), ← Int.add_assoc (a.1 * x.1)]
  kron_smul_left := fun r a x => by dsimp only; rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  kron_smul_right := fun r a x => by
    dsimp only
    rw [Int.mul_add, ← Int.mul_assoc a.1 r, Int.mul_comm a.1 r, Int.mul_assoc,
      ← Int.mul_assoc a.2 r, Int.mul_comm a.2 r, Int.mul_assoc]
  kron_cap := fun a b x => by
    rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]

/-- Twisted cohomology ring Z[b, c]/(b^2, c^2 - bc) of the Hirzebruch surface F_1
(the non-trivial CP^1-bundle P(O + O(1)) -> S^2). Basis: (1, b, c, bc). -/
abbrev hirzAlg : RAlg intCRing where
  Carrier := (Int × Int) × (Int × Int)
  zero := ((0, 0), (0, 0))
  add := fun p q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), (p.2.1 + q.2.1, p.2.2 + q.2.2))
  neg := fun p => ((-p.1.1, -p.1.2), (-p.2.1, -p.2.2))
  smul := fun r p => ((r * p.1.1, r * p.1.2), (r * p.2.1, r * p.2.2))
  add_assoc := fun a b c => Prod.ext
    (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
    (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  zero_add := fun a => Prod.ext
    (Prod.ext (Int.zero_add _) (Int.zero_add _))
    (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_zero := fun a => Prod.ext
    (Prod.ext (Int.add_zero _) (Int.add_zero _))
    (Prod.ext (Int.add_zero _) (Int.add_zero _))
  add_left_neg := fun a => Prod.ext
    (Prod.ext (Int.add_left_neg _) (Int.add_left_neg _))
    (Prod.ext (Int.add_left_neg _) (Int.add_left_neg _))
  add_comm := fun a b => Prod.ext
    (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
    (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  smul_add := fun r a b => Prod.ext
    (Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _))
    (Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _))
  add_smul := fun r s a => Prod.ext
    (Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _))
    (Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _))
  mul_smul := fun r s a => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _))
    (Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _))
  one_smul := fun a => Prod.ext
    (Prod.ext (Int.one_mul _) (Int.one_mul _))
    (Prod.ext (Int.one_mul _) (Int.one_mul _))
  one := ((1, 0), (0, 0))
  mul := fun p q =>
    ((p.1.1 * q.1.1, p.1.1 * q.1.2 + p.1.2 * q.1.1),
     (p.1.1 * q.2.1 + p.2.1 * q.1.1,
      p.1.1 * q.2.2 + p.1.2 * q.2.1 + p.2.1 * q.1.2 + p.2.2 * q.1.1 + p.2.1 * q.2.1))
  mul_assoc := fun a b c => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _) (by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc]))
    (Prod.ext (by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc]) (by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      omega))
  one_mul := fun a => Prod.ext
    (Prod.ext (Int.one_mul _) (by simp))
    (Prod.ext (by simp) (by simp))
  mul_one := fun a => Prod.ext
    (Prod.ext (Int.mul_one _) (by simp))
    (Prod.ext (by simp) (by simp))
  left_distrib := fun a b c => Prod.ext
    (Prod.ext (Int.mul_add _ _ _) (by simp only [Int.mul_add]; omega))
    (Prod.ext (by simp only [Int.mul_add]; omega) (by simp only [Int.mul_add]; omega))
  right_distrib := fun a b c => Prod.ext
    (Prod.ext (Int.add_mul _ _ _) (by simp only [Int.add_mul]; omega))
    (Prod.ext (by simp only [Int.add_mul]; omega) (by simp only [Int.add_mul]; omega))
  smul_mul_assoc := fun r a b => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _) (by simp only [Int.mul_add, Int.mul_assoc]))
    (Prod.ext (by simp only [Int.mul_add, Int.mul_assoc]) (by simp only [Int.mul_add, Int.mul_assoc]))
  mul_smul_comm := fun r a b => Prod.ext
    (Prod.ext (by rw [← Int.mul_assoc, Int.mul_comm a.1.1 r, Int.mul_assoc]) (by
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r]))
    (Prod.ext (by
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.2.1 r]) (by
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r, Int.mul_comm a.2.1 r, Int.mul_comm a.2.2 r]))

/-- Homology cap-pairing for the Hirzebruch surface F_1. -/
abbrev hirzCap : CapPairing intCRing hirzAlg where
  H := hirzAlg.toRMod
  cap := fun d y =>
    ((d.1.1 * y.1.1 + d.1.2 * y.1.2 + d.2.1 * y.2.1 + d.2.2 * y.2.2,
      d.1.1 * y.1.2 + d.2.1 * y.2.2),
     (d.1.1 * y.2.1 + d.1.2 * y.2.2 + d.2.1 * y.2.2,
      d.1.1 * y.2.2))
  kron := fun a y => a.1.1 * y.1.1 + a.1.2 * y.1.2 + a.2.1 * y.2.1 + a.2.2 * y.2.2
  cap_add_left := fun a b y => Prod.ext
    (Prod.ext (by simp only [Int.add_mul]; omega) (by simp only [Int.add_mul]; omega))
    (Prod.ext (by simp only [Int.add_mul]; omega) (Int.add_mul _ _ _))
  cap_add_right := fun a x y => Prod.ext
    (Prod.ext (by simp only [Int.mul_add]; omega) (by simp only [Int.mul_add]; omega))
    (Prod.ext (by simp only [Int.mul_add]; omega) (Int.mul_add _ _ _))
  cap_mul := fun a b y => Prod.ext
    (Prod.ext (by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
      (by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega))
    (Prod.ext (by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
      (Int.mul_assoc _ _ _))
  cap_one := fun y => Prod.ext
    (Prod.ext (by simp) (by simp))
    (Prod.ext (by simp) (by simp))
  cap_smul_left := fun r a y => Prod.ext
    (Prod.ext (by dsimp only; simp only [Int.mul_add, Int.mul_assoc])
      (by dsimp only; simp only [Int.mul_add, Int.mul_assoc]))
    (Prod.ext (by dsimp only; simp only [Int.mul_add, Int.mul_assoc])
      (by dsimp only; exact Int.mul_assoc _ _ _))
  cap_smul_right := fun r a y => Prod.ext
    (Prod.ext (by
      dsimp only; simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r, Int.mul_comm a.2.1 r, Int.mul_comm a.2.2 r])
      (by
        dsimp only; simp only [Int.mul_add, ← Int.mul_assoc]
        rw [Int.mul_comm a.1.1 r, Int.mul_comm a.2.1 r]))
    (Prod.ext (by
      dsimp only; simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r, Int.mul_comm a.2.1 r])
      (by dsimp only; rw [← Int.mul_assoc, Int.mul_comm a.1.1 r, Int.mul_assoc]))
  kron_add_left := fun a b y => by dsimp only; simp only [Int.add_mul]; omega
  kron_add_right := fun a x y => by dsimp only; simp only [Int.mul_add]; omega
  kron_smul_left := fun r a y => by dsimp only; simp only [Int.mul_add, Int.mul_assoc]
  kron_smul_right := fun r a y => by
    dsimp only; simp only [Int.mul_add, ← Int.mul_assoc]
    rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r, Int.mul_comm a.2.1 r, Int.mul_comm a.2.2 r]
  kron_cap := fun a b y => by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega

/-- The non-trivial twisted CP^1-bundle F_1 -> S^2 over Z. -/
abbrev hirzebruchDatum : FiberBundleDatum intCRing where
  HB := dualNumAlg
  HE := hirzAlg
  HF := dualNumAlg
  hB := dualNumCap
  hE := hirzCap
  hF := dualNumCap
  pStar :=
    { toFun := fun u => ((u.1, u.2), (0, 0))
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => Prod.ext rfl (Prod.ext (Int.mul_zero _).symm (Int.mul_zero _).symm)
      map_one := rfl
      map_mul := fun _ _ => Prod.ext rfl (by simp) }
  iStar :=
    { toFun := fun a => (a.1.1, a.2.1)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_one := rfl
      map_mul := fun _ _ => rfl }
  pLower :=
    { toFun := fun y => y.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  iLower :=
    { toFun := fun z => ((z.1, 0), (z.2, 0))
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => Prod.ext (Prod.ext rfl (Int.mul_zero _).symm)
        (Prod.ext rfl (Int.mul_zero _).symm) }
  augB :=
    { toFun := fun u => u.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_one := rfl
      map_mul := fun _ _ => rfl }
  ptB := (1, 0)
  proj_formula := fun b e => Prod.ext (by simp) (by simp)
  fiber_cap := fun a f => Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  kron_p := fun b e => by simp
  kron_i := fun a f => by simp
  pLower_iLower := fun f => Prod.ext (by simp) (by simp)
  kron_ptB := fun b => by simp
  pStar_central := fun b a => Prod.ext
    (Prod.ext (Int.mul_comm _ _) (by simp only [Int.mul_comm]; omega))
    (Prod.ext (by simp only [Int.mul_comm]; omega) (by simp only [Int.mul_comm]; omega))

/-- The Hopf fibration S^1 -> S^3 -> S^2 over Z:
p* : H*(S^2) -> H*(S^3) kills the generator b, and i* : H*(S^3) -> H*(S^1) kills the generator u. -/
abbrev hopfDatum : FiberBundleDatum intCRing where
  HB := dualNumAlg
  HE := dualNumAlg
  HF := dualNumAlg
  hB := dualNumCap
  hE := dualNumCap
  hF := dualNumCap
  pStar :=
    { toFun := fun u => (u.1, 0)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => Prod.ext rfl (Int.mul_zero _).symm
      map_one := rfl
      map_mul := fun _ _ => Prod.ext rfl (by simp) }
  iStar :=
    { toFun := fun a => (a.1, 0)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => Prod.ext rfl (Int.mul_zero _).symm
      map_one := rfl
      map_mul := fun _ _ => Prod.ext rfl (by simp) }
  pLower :=
    { toFun := fun e => (e.1, 0)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => Prod.ext rfl (Int.mul_zero _).symm }
  iLower :=
    { toFun := fun f => (f.1, 0)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => Prod.ext rfl (Int.mul_zero _).symm }
  augB :=
    { toFun := fun u => u.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_one := rfl
      map_mul := fun _ _ => rfl }
  ptB := (1, 0)
  proj_formula := fun b e => Prod.ext (by simp) (by simp)
  fiber_cap := fun a f => Prod.ext (by simp) (by simp)
  kron_p := fun b e => by simp
  kron_i := fun a f => by simp
  pLower_iLower := fun f => Prod.ext (by simp) (by simp)
  kron_ptB := fun b => by simp
  pStar_central := fun b a => Prod.ext (Int.mul_comm _ _) (by simp only [Int.mul_comm]; omega)

/-- Product cohomology ring Z[b, x]/(b^2, x^2) of S^2 x S^2 (for contrasting with F_1). -/
abbrev prodS2S2Alg : RAlg intCRing where
  Carrier := (Int × Int) × (Int × Int)
  zero := ((0, 0), (0, 0))
  add := fun p q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), (p.2.1 + q.2.1, p.2.2 + q.2.2))
  neg := fun p => ((-p.1.1, -p.1.2), (-p.2.1, -p.2.2))
  smul := fun r p => ((r * p.1.1, r * p.1.2), (r * p.2.1, r * p.2.2))
  add_assoc := hirzAlg.add_assoc
  zero_add := hirzAlg.zero_add
  add_zero := hirzAlg.add_zero
  add_left_neg := hirzAlg.add_left_neg
  add_comm := hirzAlg.add_comm
  smul_add := hirzAlg.smul_add
  add_smul := hirzAlg.add_smul
  mul_smul := hirzAlg.mul_smul
  one_smul := hirzAlg.one_smul
  one := ((1, 0), (0, 0))
  mul := fun p q =>
    ((p.1.1 * q.1.1, p.1.1 * q.1.2 + p.1.2 * q.1.1),
     (p.1.1 * q.2.1 + p.2.1 * q.1.1,
      p.1.1 * q.2.2 + p.1.2 * q.2.1 + p.2.1 * q.1.2 + p.2.2 * q.1.1))
  mul_assoc := fun a b c => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _) (by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc]))
    (Prod.ext (by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc]) (by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      omega))
  one_mul := fun a => Prod.ext (Prod.ext (Int.one_mul _) (by simp)) (Prod.ext (by simp) (by simp))
  mul_one := fun a => Prod.ext (Prod.ext (Int.mul_one _) (by simp)) (Prod.ext (by simp) (by simp))
  left_distrib := fun a b c => Prod.ext
    (Prod.ext (Int.mul_add _ _ _) (by simp only [Int.mul_add]; omega))
    (Prod.ext (by simp only [Int.mul_add]; omega) (by simp only [Int.mul_add]; omega))
  right_distrib := fun a b c => Prod.ext
    (Prod.ext (Int.add_mul _ _ _) (by simp only [Int.add_mul]; omega))
    (Prod.ext (by simp only [Int.add_mul]; omega) (by simp only [Int.add_mul]; omega))
  smul_mul_assoc := fun r a b => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _) (by simp only [Int.mul_add, Int.mul_assoc]))
    (Prod.ext (by simp only [Int.mul_add, Int.mul_assoc]) (by simp only [Int.mul_add, Int.mul_assoc]))
  mul_smul_comm := fun r a b => Prod.ext
    (Prod.ext (by rw [← Int.mul_assoc, Int.mul_comm a.1.1 r, Int.mul_assoc]) (by
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r]))
    (Prod.ext (by
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.2.1 r]) (by
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm a.1.1 r, Int.mul_comm a.1.2 r, Int.mul_comm a.2.1 r, Int.mul_comm a.2.2 r]))

/-- Main Theorem (MO 44995 — Homology Leray-Hirsch Theorem):
1. H*(B)-module equivariance: the canonical homology Leray-Hirsch map
   Psi(e)_j = p_*(c_j cap e) intertwines the H*(B)-cap action p*(b) cap e
   with componentwise cap product b cap Psi(e)_j.
2. Fiber inclusion compatibility: Psi(i_*(f))_j = <i*(c_j), f>_F . [b_0],
   so on the dual fiber basis gamma_k, Psi(i_*(gamma_k))_j = delta_{jk} . [b_0].
3. Exact Kronecker duality: <Phi(b), e>_E = sum_j <b_j, Psi(e)_j>_B, showing
   Psi is the exact algebraic transpose of cohomology Leray-Hirsch Phi.
4. Homology Leray-Hirsch Isomorphism Theorem:
   (a) Under finite-rank homology reflexivity on B and E, whenever cohomology
       Leray-Hirsch Phi is an equivalence, the canonical homology map Psi is
       an equivalence H_*(E) ~ H_*(B)^n (~ H_*(B) tensor_R H_*(F)).
   (b) Conversely, under finite-rank cohomology reflexivity on B and E, whenever
       Psi is an equivalence, Phi is an equivalence.
5. Non-degenerate positive and negative witnesses:
   (a) Positive witness (twisted Hirzebruch CP^1-bundle F_1 -> S^2 over Z):
       admits a rank-2 Leray-Hirsch section for which both Phi and Psi are
       explicit equivalences, yet H*(F_1) is genuinely twisted and admits no
       Z-algebra isomorphism with the product ring H*(S^2 x S^2) preserving
       the augmentation ideal.
   (b) Negative witness (Hopf fibration S^1 -> S^3 -> S^2 over Z):
       admits no rank-2 Leray-Hirsch section, and H_*(S^3; Z) admits no
       surjective Z-linear map onto H_*(S^2; Z)^2 (~ H_*(S^2) tensor H_*(S^1)). -/
theorem main :
    -- Part 1: H*(B)-module equivariance of homology Leray-Hirsch
    (∀ (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n)
        (b : D.HB.Carrier) (e : D.hE.H.Carrier) (j : Fin n),
      homLHMap D S (D.hE.cap (D.pStar.toFun b) e) j = D.hB.cap b (homLHMap D S e j)) ∧
    -- Part 2: Fiber inclusion compatibility
    (∀ (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n)
        (f : D.hF.H.Carrier) (j : Fin n),
      homLHMap D S (D.iLower.toFun f) j =
        D.hB.H.smul (D.hF.kron (D.iStar.toFun (S.c j)) f) D.ptB) ∧
    -- Part 3: Exact Kronecker duality <Phi(b), e>_E = sum_j <b_j, Psi(e)_j>_B
    (∀ (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n)
        (b : Fin n → D.HB.Carrier) (e : D.hE.H.Carrier),
      D.hE.kron (cohomLHMap D S b) e =
        finSum (baseRMod R) (fun j => D.hB.kron (b j) (homLHMap D S e j))) ∧
    -- Part 4: Homology <-> Cohomology Leray-Hirsch Isomorphism Duality
    (∀ (R : CRing) (D : FiberBundleDatum R) (n : Nat) (S : LerayHirschSection D n),
      (DualReflexive D.hB → DualReflexive D.hE →
        (∃ eCoh : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier, ∀ b, eCoh b = cohomLHMap D S b) →
        ∃ eHom : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier),
          ∀ e, eHom e = homLHMap D S e) ∧
      (CohDualReflexive D.hB → CohDualReflexive D.hE →
        (∃ eHom : D.hE.H.Carrier ≃ (Fin n → D.hB.H.Carrier), ∀ e, eHom e = homLHMap D S e) →
        ∃ eCoh : (Fin n → D.HB.Carrier) ≃ D.HE.Carrier,
          ∀ b, eCoh b = cohomLHMap D S b)) ∧
    -- Part 5a: Positive witness (twisted Hirzebruch CP^1-bundle F_1 -> S^2)
    ((∃ S : LerayHirschSection hirzebruchDatum 2,
        (∃ eCoh : (Fin 2 → hirzebruchDatum.HB.Carrier) ≃ hirzebruchDatum.HE.Carrier,
          ∀ b, eCoh b = cohomLHMap hirzebruchDatum S b) ∧
        (∃ eHom : hirzebruchDatum.hE.H.Carrier ≃ (Fin 2 → hirzebruchDatum.hB.H.Carrier),
          ∀ e, eHom e = homLHMap hirzebruchDatum S e)) ∧
      ¬ ∃ phi : RAlgHom hirzAlg prodS2S2Alg,
          (∀ a, a.1.1 = 0 → (phi.toFun a).1.1 = 0) ∧
          ∃ inv : RAlgHom prodS2S2Alg hirzAlg,
            (∀ a, inv.toFun (phi.toFun a) = a) ∧ (∀ b, phi.toFun (inv.toFun b) = b)) ∧
    -- Part 5b: Negative witness (Hopf fibration S^1 -> S^3 -> S^2)
    ((LerayHirschSection hopfDatum 2 → False) ∧
      ¬ ∃ f : RModHom hopfDatum.hE.H (finPowMod hopfDatum.hB.H 2),
          ∀ y : Fin 2 → hopfDatum.hB.H.Carrier, ∃ x : hopfDatum.hE.H.Carrier, f.toFun x = y) := by
  sorry

end OMA.S_mo_44995
