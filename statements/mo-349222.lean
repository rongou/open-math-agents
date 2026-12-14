import Mathlib.Logic.Equiv.Defs

/-
  MO-349222: Characterization of degeneracy of spectral sequence of a fiber bundle
  at the second term.
  https://mathoverflow.net/questions/349222/

  For a fiber bundle f : E -> B of compact manifolds (or more generally a cochain
  complex C of locally constant F-sheaves / F[G]-representations where G = pi_1(B),
  with hypercohomology computed by a finite free 2-cell resolution functor Gamma),
  we formalize both directions of the question:
    1. Forward direction (Deligne's splitting criterion, TRUE):
       If C is isomorphic in the derived category D(F[G]) (via any finite zigzag of
       quasi-isomorphisms) to a complex with zero differentials (the direct sum of
       its shifted cohomology representations), then its Leray / hypercohomology
       spectral sequence degenerates at E_2.
    2. Twisted hypercohomology invariance:
       For every 1-dimensional character chi : G -> F* and every degree n,
       derived-isomorphic complexes have the same twisted hypercohomology up to
       an F-linear isomorphism zigzag.
    3. Converse (FALSE — explicit Klein bottle counterexample over every field F
       with 1 + 1 != 0):
       There exist a group G (= pi_1(K) of the Klein bottle K), a 2-cell resolution
       functor Gamma (= Gamma_K), an orientation character chi (= or_K), and a
       bounded complex C of finite-dimensional F[G]-modules whose Leray spectral
       sequence degenerates at E_2, yet C is NOT formal/split in D(F[G]), witnessed
       by twisted hypercohomology H^2(Gamma, chi tensor C) ~= F vs H^2(Gamma, chi tensor D) ~= F^2
       for the split complex D with the same cohomology representations (which also
       serves as a concrete non-degenerate positive witness with nonzero hypercohomology
       in degrees 0, 1, 2, 3).
-/

namespace OMA.S_mo_349222

/-- A field F. -/
structure FieldF where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A group G. -/
structure Grp where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one

/-- An F-vector space. -/
structure Vec (F : FieldF) where
  V : Type
  zero : V
  add : V → V → V
  neg : V → V
  smul : F.K → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (F.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (F.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul F.one x = x

/-- An F-linear map between F-vector spaces. -/
structure LinHom {F : FieldF} (U W : Vec F) where
  fn : U.V → W.V
  map_zero : fn U.zero = W.zero
  map_add : ∀ x y, fn (U.add x y) = W.add (fn x) (fn y)
  map_smul : ∀ c x, fn (U.smul c x) = W.smul c (fn x)

/-- Zigzag of F-linear bijections (constructive F-linear isomorphism equivalence). -/
inductive LinIsoEquiv {F : FieldF} : Vec F → Vec F → Prop
  | refl (U : Vec F) : LinIsoEquiv U U
  | fwd {U W : Vec F} (f : LinHom U W) (hf : Function.Bijective f.fn) : LinIsoEquiv U W
  | bwd {U W : Vec F} (f : LinHom W U) (hf : Function.Bijective f.fn) : LinIsoEquiv U W
  | trans {U V W : Vec F} : LinIsoEquiv U V → LinIsoEquiv V W → LinIsoEquiv U W

/-- The 1-dimensional vector space F^1. -/
def vecF1 (F : FieldF) : Vec F where
  V := F.K
  zero := F.zero
  add := F.add
  neg := F.neg
  smul := F.mul
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  add_zero := F.add_zero
  add_neg := F.add_neg
  smul_add := F.left_distrib
  add_smul := fun c d x => Eq.trans (F.mul_comm (F.add c d) x)
    (Eq.trans (F.left_distrib x c d) (congr (congrArg F.add (F.mul_comm x c)) (F.mul_comm x d)))
  mul_smul := F.mul_assoc
  one_smul := fun x => Eq.trans (F.mul_comm F.one x) (F.mul_one x)

/-- The 2-dimensional vector space F^2. -/
def vecF2 (F : FieldF) : Vec F where
  V := F.K × F.K
  zero := (F.zero, F.zero)
  add := fun p q => (F.add p.1 q.1, F.add p.2 q.2)
  neg := fun p => (F.neg p.1, F.neg p.2)
  smul := fun c p => (F.mul c p.1, F.mul c p.2)
  add_assoc := fun x y z => Prod.ext (F.add_assoc x.1 y.1 z.1) (F.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (F.add_comm x.1 y.1) (F.add_comm x.2 y.2)
  add_zero := fun x => Prod.ext (F.add_zero x.1) (F.add_zero x.2)
  add_neg := fun x => Prod.ext (F.add_neg x.1) (F.add_neg x.2)
  smul_add := fun c x y => Prod.ext (F.left_distrib c x.1 y.1) (F.left_distrib c x.2 y.2)
  add_smul := fun c d x => Prod.ext
    (Eq.trans (F.mul_comm (F.add c d) x.1)
      (Eq.trans (F.left_distrib x.1 c d) (congr (congrArg F.add (F.mul_comm x.1 c)) (F.mul_comm x.1 d))))
    (Eq.trans (F.mul_comm (F.add c d) x.2)
      (Eq.trans (F.left_distrib x.2 c d) (congr (congrArg F.add (F.mul_comm x.2 c)) (F.mul_comm x.2 d))))
  mul_smul := fun c d x => Prod.ext (F.mul_assoc c d x.1) (F.mul_assoc c d x.2)
  one_smul := fun x => Prod.ext
    (Eq.trans (F.mul_comm F.one x.1) (F.mul_one x.1))
    (Eq.trans (F.mul_comm F.one x.2) (F.mul_one x.2))

/-- An F-linear representation of G (a locally constant F-sheaf on BG). -/
structure Rep (F : FieldF) (G : Grp) extends Vec F where
  act : G.G → V → V
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_zero : ∀ g, act g zero = zero
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)
  act_smul : ∀ g c x, act g (smul c x) = smul c (act g x)

/-- A G-equivariant F-linear map between representations. -/
structure RepHom {F : FieldF} {G : Grp} (M N : Rep F G) extends LinHom M.toVec N.toVec where
  map_act : ∀ g x, fn (M.act g x) = N.act g (fn x)

/-- A Z-graded cochain complex of F[G]-representations. -/
structure CochainCpx (F : FieldF) (G : Grp) where
  obj : Int → Rep F G
  d : ∀ n, RepHom (obj n) (obj (n + 1))
  d_sq : ∀ n x, (d (n + 1)).fn ((d n).fn x) = (obj (n + 1 + 1)).zero

/-- A cochain map between complexes of F[G]-representations. -/
structure CochainHom {F : FieldF} {G : Grp} (A B : CochainCpx F G) where
  f : ∀ n, RepHom (A.obj n) (B.obj n)
  comm : ∀ n x, (f (n + 1)).fn ((A.d n).fn x) = (B.d n).fn ((f n).fn x)

/-- Quasi-isomorphism: induced map H^n(phi) : H^n(A) -> H^n(B) is surjective and injective
    in every degree n : Int. -/
def IsQuasiIso {F : FieldF} {G : Grp} {A B : CochainCpx F G} (φ : CochainHom A B) : Prop :=
  (∀ n (y : (B.obj n).V),
    (B.d n).fn y = (B.obj (n + 1)).zero →
    ∃ (x : (A.obj n).V) (z : (B.obj (n - 1)).V),
      (A.d n).fn x = (A.obj (n + 1)).zero ∧
      (B.obj n).add ((φ.f n).fn x)
        (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1)) ((B.d (n - 1)).fn z)) = y) ∧
  (∀ n (x : (A.obj n).V) (z : (B.obj (n - 1)).V),
    (A.d n).fn x = (A.obj (n + 1)).zero →
    (B.d (n - 1)).fn z =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1).symm) ((φ.f n).fn x) →
    ∃ w : (A.obj (n - 1)).V,
      (A.d (n - 1)).fn w =
        cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm) x)

/-- Isomorphism in the derived category D(F[G]): finite zigzag of quasi-isomorphisms. -/
inductive DerivedIso {F : FieldF} {G : Grp} : CochainCpx F G → CochainCpx F G → Prop
  | refl (A : CochainCpx F G) : DerivedIso A A
  | fwd {A B : CochainCpx F G} (φ : CochainHom A B) (hφ : IsQuasiIso φ) : DerivedIso A B
  | bwd {A B : CochainCpx F G} (φ : CochainHom B A) (hφ : IsQuasiIso φ) : DerivedIso A B
  | trans {A B C : CochainCpx F G} : DerivedIso A B → DerivedIso B C → DerivedIso A C

/-- A cochain complex is formal/split in D(F[G]) if it is derived-isomorphic to a
    complex with zero differentials (the direct sum of its shifted cohomology). -/
def IsFormalSplit {F : FieldF} {G : Grp} (C : CochainCpx F G) : Prop :=
  ∃ D : CochainCpx F G,
    (∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) ∧
    DerivedIso C D

/-- A 1-dimensional character chi : G -> F*. -/
structure Char1 (F : FieldF) (G : Grp) where
  chi : G.G → F.K
  chi_one : chi G.one = F.one
  chi_mul : ∀ g h, chi (G.mul g h) = F.mul (chi g) (chi h)

/-- Twist of a representation M by a 1-dimensional character chi. -/
def twistRep {F : FieldF} {G : Grp} (χ : Char1 F G) (M : Rep F G) : Rep F G where
  toVec := M.toVec
  act := fun g x => M.smul (χ.chi g) (M.act g x)
  act_one := fun x => Eq.trans (congrArg (fun c => M.smul c (M.act G.one x)) χ.chi_one)
    (Eq.trans (M.one_smul _) (M.act_one x))
  act_mul := fun g h x => Eq.trans (congrArg (fun c => M.smul c (M.act (G.mul g h) x)) (χ.chi_mul g h))
    (Eq.trans (congrArg (M.smul _) (M.act_mul g h x))
      (Eq.trans (M.mul_smul (χ.chi g) (χ.chi h) _)
        (congrArg (M.smul (χ.chi g)) (M.act_smul g (χ.chi h) (M.act h x)).symm)))
  act_zero := fun g => Eq.trans (congrArg (M.smul (χ.chi g)) (M.act_zero g))
    (Eq.trans (M.add_zero _).symm
      (Eq.trans (congrArg (M.add _) (M.add_neg (M.smul (χ.chi g) M.zero)).symm)
        (Eq.trans (M.add_assoc _ _ _).symm
          (Eq.trans (congrArg (fun z => M.add z _)
            (Eq.trans (M.smul_add (χ.chi g) M.zero M.zero).symm (congrArg (M.smul _) (M.add_zero M.zero))))
            (M.add_neg _)))))
  act_add := fun g x y => Eq.trans (congrArg (M.smul (χ.chi g)) (M.act_add g x y)) (M.smul_add _ _ _)
  act_smul := fun g c x => Eq.trans (congrArg (M.smul (χ.chi g)) (M.act_smul g c x))
    (Eq.trans (M.mul_smul (χ.chi g) c _).symm
      (Eq.trans (congrArg (fun k => M.smul k (M.act g x)) (F.mul_comm (χ.chi g) c))
        (M.mul_smul c (χ.chi g) _)))

/-- Twist of a cochain complex C by a 1-dimensional character chi. -/
def twistCpx {F : FieldF} {G : Grp} (χ : Char1 F G) (C : CochainCpx F G) : CochainCpx F G where
  obj := fun n => twistRep χ (C.obj n)
  d := fun n =>
    { toLinHom := (C.d n).toLinHom
      map_act := fun g x => Eq.trans ((C.d n).map_smul (χ.chi g) _)
        (congrArg ((C.obj (n + 1)).smul (χ.chi g)) ((C.d n).map_act g x)) }
  d_sq := C.d_sq

/-- A finite free 2-cell resolution functor Gamma (modeling compact 2-manifolds such as
    the Klein bottle K = K(pi_1(K), 1)): Gamma^p(M) = M^{r_p} for p = 0, 1, 2 with
    natural F-linear differentials delta^0, delta^1 satisfying delta^1 o delta^0 = 0. -/
structure CellRes2 (F : FieldF) (G : Grp) where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  d0 : ∀ M : Rep F G, (Fin r0 → M.V) → (Fin r1 → M.V)
  d1 : ∀ M : Rep F G, (Fin r1 → M.V) → (Fin r2 → M.V)
  d0_zero : ∀ M i, d0 M (fun _ => M.zero) i = M.zero
  d0_add : ∀ M x y i, d0 M (fun j => M.add (x j) (y j)) i = M.add (d0 M x i) (d0 M y i)
  d0_smul : ∀ M c x i, d0 M (fun j => M.smul c (x j)) i = M.smul c (d0 M x i)
  d0_nat : ∀ {M N : Rep F G} (f : RepHom M N) x i,
    f.fn (d0 M x i) = d0 N (fun j => f.fn (x j)) i
  d1_zero : ∀ M i, d1 M (fun _ => M.zero) i = M.zero
  d1_add : ∀ M x y i, d1 M (fun j => M.add (x j) (y j)) i = M.add (d1 M x i) (d1 M y i)
  d1_smul : ∀ M c x i, d1 M (fun j => M.smul c (x j)) i = M.smul c (d1 M x i)
  d1_nat : ∀ {M N : Rep F G} (f : RepHom M N) x i,
    f.fn (d1 M x i) = d1 N (fun j => f.fn (x j)) i
  d1_d0 : ∀ M x i, d1 M (d0 M x) i = M.zero

/-- Total cochain space Tot^n(Gamma, C) = Gamma^0(C^n) x Gamma^1(C^{n-1}) x Gamma^2(C^{n-2}). -/
def TotSpace {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int) : Type :=
  (Fin Γ.r0 → (C.obj n).V) × (Fin Γ.r1 → (C.obj (n - 1)).V) × (Fin Γ.r2 → (C.obj (n - 2)).V)

/-- Total differential D^n : Tot^n(Gamma, C) -> Tot^{n+1}(Gamma, C) with standard signs
    D(x0, x1, x2) = (d_v x0, d_h^0 x0 - d_v x1, d_h^1 x1 + d_v x2). -/
def totDiff {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (t : TotSpace Γ C n) : TotSpace Γ C (n + 1) :=
  (fun i => (C.d n).fn (t.1 i),
   fun j => (C.obj (n + 1 - 1)).add
     (cast (congrArg (fun k => (C.obj k).V) (Int.add_sub_cancel n 1).symm) (Γ.d0 (C.obj n) t.1 j))
     ((C.obj (n + 1 - 1)).neg
       (cast (congrArg (fun k => (C.obj k).V) (Eq.trans (Int.sub_add_cancel n 1) (Int.add_sub_cancel n 1).symm))
         ((C.d (n - 1)).fn (t.2.1 j)))),
   fun l => (C.obj (n + 1 - 2)).add
     (cast (congrArg (fun k => (C.obj k).V) (Int.add_sub_assoc n 1 2).symm)
       (Γ.d1 (C.obj (n - 1)) t.2.1 l))
     (cast (congrArg (fun k => (C.obj k).V)
         (Eq.trans (congrArg (· + 1) (@Int.sub_eq_add_neg n 2))
           (Eq.trans (Int.add_right_comm n (-2) 1) (@Int.sub_eq_add_neg (n + 1) 2).symm)))
       ((C.d (n - 2)).fn (t.2.2 l))))

/-- Zero element of TotSpace. -/
def totZero {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int) :
    TotSpace Γ C n :=
  (fun _ => (C.obj n).zero, fun _ => (C.obj (n - 1)).zero, fun _ => (C.obj (n - 2)).zero)

/-- Addition on TotSpace. -/
def totAdd {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a b : TotSpace Γ C n) : TotSpace Γ C n :=
  (fun i => (C.obj n).add (a.1 i) (b.1 i),
   fun j => (C.obj (n - 1)).add (a.2.1 j) (b.2.1 j),
   fun l => (C.obj (n - 2)).add (a.2.2 l) (b.2.2 l))

/-- Negation on TotSpace. -/
def totNeg {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : TotSpace Γ C n) : TotSpace Γ C n :=
  (fun i => (C.obj n).neg (a.1 i),
   fun j => (C.obj (n - 1)).neg (a.2.1 j),
   fun l => (C.obj (n - 2)).neg (a.2.2 l))

/-- Scalar multiplication on TotSpace. -/
def totSmul {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (c : F.K) (a : TotSpace Γ C n) : TotSpace Γ C n :=
  (fun i => (C.obj n).smul c (a.1 i),
   fun j => (C.obj (n - 1)).smul c (a.2.1 j),
   fun l => (C.obj (n - 2)).smul c (a.2.2 l))

/-- Hypercohomology quotient relation: coboundaries in Tot^n(Gamma, C). -/
def HyperRel {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a b : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) }) : Prop :=
  ∃ s : TotSpace Γ C (n - 1),
    totDiff Γ C (n - 1) s =
      cast (congrArg (TotSpace Γ C) (Int.sub_add_cancel n 1).symm)
        (totAdd Γ C n a.1 (totNeg Γ C n b.1))

/-- Degree-n hypercohomology H^n(Gamma, C). -/
def HyperType {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int) : Type :=
  Quot (HyperRel Γ C n)

/-- Predicate that a map H^n(Gamma, C) -> W preserves the F-vector space structure. -/
def IsHyperLinMap {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (W : Vec F) (φ : HyperType Γ C n → W.V) : Prop :=
  (∀ (a b : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) })
     (hab : totDiff Γ C n (totAdd Γ C n a.1 b.1) = totZero Γ C (n + 1)),
    φ (Quot.mk _ ⟨totAdd Γ C n a.1 b.1, hab⟩) = W.add (φ (Quot.mk _ a)) (φ (Quot.mk _ b))) ∧
  (∀ (c : F.K) (a : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) })
     (hca : totDiff Γ C n (totSmul Γ C n c a.1) = totZero Γ C (n + 1)),
    φ (Quot.mk _ ⟨totSmul Γ C n c a.1, hca⟩) = W.smul c (φ (Quot.mk _ a)))

/-- Canonical truncation predicate for tau_{<= q} C inside C. -/
def IsInTruncLe {F : FieldF} {G : Grp} (C : CochainCpx F G) (q n : Int) (x : (C.obj n).V) : Prop :=
  (n = q → (C.d n).fn x = (C.obj (n + 1)).zero) ∧
  (q < n → x = (C.obj n).zero)

/-- A cocycle in Tot^n(Gamma, C) lying in the canonical truncation filtration tau_{<= q} C. -/
def IsTruncCocycle {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G)
    (q n : Int) (t : TotSpace Γ C n) : Prop :=
  totDiff Γ C n t = totZero Γ C (n + 1) ∧
  (∀ i, IsInTruncLe C q n (t.1 i)) ∧
  (∀ j, IsInTruncLe C q (n - 1) (t.2.1 j)) ∧
  (∀ l, IsInTruncLe C q (n - 2) (t.2.2 l))

/-- Deligne's E_2-degeneration criterion for the Leray / hypercohomology spectral sequence
    of (Gamma, C): for every q and n, every cocycle in Tot^n(Gamma, tau_{<= q} C / tau_{<= q-1} C)
    lifts to a cocycle in Tot^n(Gamma, tau_{<= q} C) modulo Tot^n(Gamma, tau_{<= q-1} C). -/
def LerayDegeneratesAtE2 {F : FieldF} {G : Grp} (Γ : CellRes2 F G) (C : CochainCpx F G) : Prop :=
  ∀ (q n : Int) (t : TotSpace Γ C n),
    (∀ i, IsInTruncLe C q n (t.1 i)) →
    (∀ j, IsInTruncLe C q (n - 1) (t.2.1 j)) →
    (∀ l, IsInTruncLe C q (n - 2) (t.2.2 l)) →
    (∀ i, IsInTruncLe C (q - 1) (n + 1) ((totDiff Γ C n t).1 i)) →
    (∀ j, IsInTruncLe C (q - 1) (n + 1 - 1) ((totDiff Γ C n t).2.1 j)) →
    (∀ l, IsInTruncLe C (q - 1) (n + 1 - 2) ((totDiff Γ C n t).2.2 l)) →
    ∃ s : TotSpace Γ C n,
      IsTruncCocycle Γ C q n s ∧
      (∀ i, IsInTruncLe C (q - 1) n ((C.obj n).add (t.1 i) ((C.obj n).neg (s.1 i)))) ∧
      (∀ j, IsInTruncLe C (q - 1) (n - 1) ((C.obj (n - 1)).add (t.2.1 j) ((C.obj (n - 1)).neg (s.2.1 j)))) ∧
      (∀ l, IsInTruncLe C (q - 1) (n - 2) ((C.obj (n - 2)).add (t.2.2 l) ((C.obj (n - 2)).neg (s.2.2 l))))

/-- Main theorem for MO-349222: Deligne's splitting criterion for E_2-degeneration,
    twisted hypercohomology invariance under derived isomorphism, and the negative
    answer to the converse via the Klein bottle counterexample over every field
    with 1 + 1 != 0. -/
theorem main :
    -- Part 1 (Forward direction, Deligne): Formality / derived splitting implies
    -- E_2-degeneration of the Leray / hypercohomology spectral sequence.
    (∀ (F : FieldF) (G : Grp) (Γ : CellRes2 F G) (C : CochainCpx F G),
      IsFormalSplit C → LerayDegeneratesAtE2 Γ C) ∧
    -- Part 2 (Derived-category invariant): Derived-isomorphic complexes have the same
    -- twisted hypercohomology up to F-linear isomorphism zigzag.
    (∀ (F : FieldF) (G : Grp) (Γ : CellRes2 F G) (χ : Char1 F G)
       (A B : CochainCpx F G) (n : Int) (WA WB : Vec F)
       (φA : HyperType Γ (twistCpx χ A) n → WA.V)
       (φB : HyperType Γ (twistCpx χ B) n → WB.V),
      DerivedIso A B →
      IsHyperLinMap Γ (twistCpx χ A) n WA φA → Function.Bijective φA →
      IsHyperLinMap Γ (twistCpx χ B) n WB φB → Function.Bijective φB →
      LinIsoEquiv WA WB) ∧
    -- Part 3 (Converse is FALSE + non-degenerate positive witness):
    -- Over every field F with 1 + 1 != 0, there exist a group G (= pi_1(K) of the
    -- Klein bottle K), a 2-cell resolution functor Gamma (= Gamma_K), an orientation
    -- character chi (= or_K), and a bounded complex C whose Leray spectral sequence
    -- degenerates at E_2 yet C is NOT formal/split in D(F[G]), witnessed by
    -- H^2(Gamma, chi tensor C) ~= F vs H^2(Gamma, chi tensor D) ~= F^2 for the
    -- split complex D (which also has nonzero untwisted hypercohomology in degrees 0..3).
    (∀ (F : FieldF), F.add F.one F.one ≠ F.zero →
      ∃ (G : Grp) (Γ : CellRes2 F G) (χ : Char1 F G) (C : CochainCpx F G),
        LerayDegeneratesAtE2 Γ C ∧
        ¬ IsFormalSplit C ∧
        (∃ φ : HyperType Γ (twistCpx χ C) 2 → (vecF1 F).V,
          IsHyperLinMap Γ (twistCpx χ C) 2 (vecF1 F) φ ∧ Function.Bijective φ) ∧
        (∃ D : CochainCpx F G,
          (∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) ∧
          IsFormalSplit D ∧
          LerayDegeneratesAtE2 Γ D ∧
          (∃ ψ : HyperType Γ (twistCpx χ D) 2 → (vecF2 F).V,
            IsHyperLinMap Γ (twistCpx χ D) 2 (vecF2 F) ψ ∧ Function.Bijective ψ) ∧
          (∀ n : Int, (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) →
            ∃ η : HyperType Γ D n → (vecF1 F).V,
              IsHyperLinMap Γ D n (vecF1 F) η ∧ Function.Bijective η))) := by
  sorry

end OMA.S_mo_349222
